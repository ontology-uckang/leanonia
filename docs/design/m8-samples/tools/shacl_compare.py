import argparse
import json
import logging
import sys
import time
from pathlib import Path

import pyshacl
import rdflib
from rdflib import Graph, URIRef
from rdflib.namespace import RDF, SH

logging.getLogger("rdflib").setLevel(logging.ERROR)

BLANK = "urn:leanonia:blank:"
SHAPES = ".shapes.ttl"
VIEW = ".view.nt"
SHAPE_KINDS = (SH.NodeShape, SH.PropertyShape)


class Unusable(Exception):
    pass


def parse(path, rdf_format):
    rdflib.NORMALIZE_LITERALS = False
    try:
        return Graph().parse(source=str(path), format=rdf_format)
    except Exception as error:
        raise Unusable(f"{path}: {type(error).__name__}: {error}") from error


def read_json(path):
    try:
        return json.loads(Path(path).read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        raise Unusable(f"{path}: {type(error).__name__}: {error}") from error


def violations(path, document):
    try:
        rows = {(row["context"], row["entity"], row["rule"]) for row in document["violations"]}
        if all(isinstance(value, str) for row in rows for value in row):
            return rows
    except (KeyError, TypeError):
        pass
    raise Unusable(f"{path}: violations must be a list of objects whose context, entity and "
                   "rule are strings")


def expected_violations(path, case):
    document = read_json(path)
    if not isinstance(document, dict) or case not in document:
        raise Unusable(f"{path}: no case {case!r}")
    return violations(path, document[case])


def named_shapes(path, shapes):
    namespace = dict(shapes.namespaces()).get("shapes")
    if namespace is None:
        raise Unusable(f"{path}: no prefix shapes:")
    return {shape: str(shape)[len(namespace):] for kind in SHAPE_KINDS
            for shape in shapes.subjects(RDF.type, kind)
            if isinstance(shape, URIRef) and shape.startswith(namespace)}


def entity(node):
    if not isinstance(node, URIRef):
        return node.n3()
    return "_:" + node[len(BLANK):] if node.startswith(BLANK) else str(node)


def validate(directory, context):
    shapes_path, view_path = directory / (context + SHAPES), directory / (context + VIEW)
    if not view_path.is_file():
        raise Unusable(f"{shapes_path}: there is no {view_path.name}")
    shapes = parse(shapes_path, "turtle")
    rules = named_shapes(shapes_path, shapes)
    data = parse(view_path, "nt")
    triples = len(data)
    start = time.perf_counter()
    try:
        _, report, _ = pyshacl.validate(data, shacl_graph=shapes, inference="none")
    except Exception as error:
        raise Unusable(f"{shapes_path}: pySHACL: {type(error).__name__}: {error}") from error
    milliseconds = (time.perf_counter() - start) * 1000
    rows = set()
    for result in report.subjects(RDF.type, SH.ValidationResult):
        shape = report.value(result, SH.sourceShape)
        if shape not in rules:
            raise Unusable(f"{shapes_path}: a result comes from {shape.n3()}, which is not a "
                           "named shape")
        rows.add((context, entity(report.value(result, SH.focusNode)), rules[shape]))
    timing = {"triples": triples, "shapes": len(rules), "milliseconds": round(milliseconds, 1)}
    return rows, set(rules.values()), timing


def compare(directory, check, expected=None, case=None):
    checked = violations(check, read_json(check))
    wanted = None if expected is None else expected_violations(expected, case)
    contexts = sorted(path.name[:-len(SHAPES)] for path in directory.glob("*" + SHAPES))
    if not contexts:
        raise Unusable(f"{directory}: no *{SHAPES} file")
    found, shaped, timings = set(), set(), {}
    for context in contexts:
        rows, rules, timings[context] = validate(directory, context)
        found |= rows
        shaped |= {(context, rule) for rule in rules}
    references = {"leanonia": {row for row in checked if (row[0], row[2]) in shaped}}
    if wanted is not None:
        references["expected"] = wanted
    differences = {name: {"missing": sorted(reference - found),
                          "extra": sorted(found - reference)}
                   for name, reference in references.items()}
    return {"directory": str(directory),
            "rows": {name: sorted(rows) for name, rows in {"pyshacl": found, **references}.items()},
            "differences": differences,
            "agree": not any(diff["missing"] or diff["extra"] for diff in differences.values()),
            "timings": timings}


def show(result):
    found = len(result["rows"]["pyshacl"])
    for name, diff in result["differences"].items():
        status = "different" if diff["missing"] or diff["extra"] else "equal"
        print(f"{status}: {found} pySHACL rows against {len(result['rows'][name])} {name} rows, "
              f"{len(diff['missing'])} missing, {len(diff['extra'])} extra")
        for row in diff["missing"]:
            print(f"  only in {name}: {json.dumps(row, ensure_ascii=False)}")
        for row in diff["extra"]:
            print(f"  only in pySHACL: {json.dumps(row, ensure_ascii=False)}")


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Validate every <context>.view.nt of a leanonia shacl export against its "
                    "<context>.shapes.ttl with pySHACL and compare the violations, as rows "
                    "(context, entity, rule), with the rows of leanonia's check --json and, "
                    "with --expected, with the rows of one case. Exit 0 when every comparison "
                    "is equal, 1 when one differs, 2 when an input is unusable.")
    parser.add_argument("directory", type=Path, help="the directory the shacl command wrote")
    parser.add_argument("--check", type=Path, required=True,
                        help="the JSON that leanonia's check --json wrote for the same data")
    parser.add_argument("--expected", type=Path,
                        help="a JSON file mapping case names to expected violations")
    parser.add_argument("--case", help="the case of the expected file to compare with")
    parser.add_argument("--report", type=Path, help="also write the results to this JSON file")
    args = parser.parse_args(argv)
    if (args.expected is None) != (args.case is None):
        parser.error("give --expected and --case together")
    sys.stdout.reconfigure(encoding="utf-8")
    try:
        result = compare(args.directory, args.check, args.expected, args.case)
    except Unusable as error:
        print(error, file=sys.stderr)
        result = {"directory": str(args.directory), "agree": False, "error": str(error)}
    else:
        show(result)
    if args.report:
        args.report.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n",
                               encoding="utf-8")
    return 2 if "error" in result else 0 if result["agree"] else 1


if __name__ == "__main__":
    sys.exit(main())
