import argparse
import json
import logging
import sys
from pathlib import Path

import rdflib
from rdflib import BNode, Dataset, Graph, Literal, URIRef
from rdflib.compare import to_canonical_graph
from rdflib.namespace import XSD

rdflib.NORMALIZE_LITERALS = False
logging.getLogger("rdflib").setLevel(logging.ERROR)

RDFLIB_DEFAULT_GRAPH = URIRef("urn:x-rdflib:default")
ROLES = "urn:leanonia:rdf-compare#"
SUBJECT, PREDICATE, OBJECT, GRAPH = (URIRef(ROLES + role)
                                     for role in ("subject", "predicate", "object", "graph"))
DEFAULT_GRAPH = URIRef(ROLES + "defaultGraph")
IRI_ESCAPED = set('<>"{}|^`\\')
STRING_ESCAPES = {'"': '\\"', "\\": "\\\\", "\n": "\\n", "\r": "\\r", "\t": "\\t", "\b": "\\b",
                  "\f": "\\f"}


def plain(term):
    if isinstance(term, Literal) and term.datatype == XSD.string:
        return Literal(str(term))
    return term


def quads(dataset):
    return {(s, p, plain(o), None if g == RDFLIB_DEFAULT_GRAPH else g)
            for s, p, o, g in dataset.quads((None, None, None, None))}


def read(path, rdf_format="nquads", base=None):
    dataset = Dataset()
    try:
        dataset.parse(source=str(path), format=rdf_format, publicID=base)
    except Exception as error:
        raise ValueError(f"{path}: {type(error).__name__}: {error}") from error
    return quads(dataset)


def canonical(dataset):
    encoded = Graph()
    for s, p, o, g in dataset:
        quad = BNode()
        encoded.add((quad, SUBJECT, s))
        encoded.add((quad, PREDICATE, p))
        encoded.add((quad, OBJECT, o))
        encoded.add((quad, GRAPH, DEFAULT_GRAPH if g is None else g))
    parts = {}
    for quad, role, term in to_canonical_graph(encoded):
        parts.setdefault(quad, {})[role] = term
    return {(part[SUBJECT], part[PREDICATE], part[OBJECT],
             None if part[GRAPH] == DEFAULT_GRAPH else part[GRAPH]) for part in parts.values()}


def iri(term):
    return "<" + "".join(f"\\u{ord(c):04X}" if ord(c) <= 0x20 or c in IRI_ESCAPED else c
                         for c in term) + ">"


def string(text):
    return '"' + "".join(STRING_ESCAPES.get(c) or
                         (f"\\u{ord(c):04X}" if ord(c) < 0x20 or ord(c) == 0x7F else c)
                         for c in text) + '"'


def term_text(term, label):
    if isinstance(term, BNode):
        return "_:" + label(term)
    if isinstance(term, URIRef):
        return iri(term)
    if term.language:
        return string(term) + "@" + term.language
    return string(term) + ("" if term.datatype is None else "^^" + iri(term.datatype))


def nquad(quad, label):
    return " ".join(term_text(term, label) for term in quad if term is not None) + " ."


def nquad_lines(dataset, labels):
    def short(node):
        return labels.setdefault(node, f"b{len(labels) + 1}")

    ordered = sorted(dataset, key=lambda quad: nquad(quad, str))
    return sorted([nquad(quad, short) for quad in ordered])


def compare(expected, actual):
    result = {"expected": str(expected), "actual": str(actual)}
    try:
        wanted = canonical(read(expected))
        found = canonical(read(actual))
    except ValueError as error:
        return {**result, "status": "unreadable", "error": str(error)}
    labels = {}
    missing = nquad_lines(wanted - found, labels)
    unexpected = nquad_lines(found - wanted, labels)
    status = "different" if missing or unexpected else "equal"
    return {**result, "status": status, "missing": missing, "unexpected": unexpected}


def show(result):
    print(f"{result['status']}: {result['actual']} against {result['expected']}")
    if result["status"] == "unreadable":
        print(f"  {result['error']}")
        return
    for line in result["missing"]:
        print(f"  only in expected: {line}")
    for line in result["unexpected"]:
        print(f"  only in actual:   {line}")


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Compare N-Quads files as RDF datasets: literals by lexical form, datatype "
                    "and language, graph names included, blank nodes and blank graph names up "
                    "to isomorphism. Exit 0 when every pair is equal, 1 when a pair differs, "
                    "2 when a file cannot be read.")
    parser.add_argument("--report", type=Path, help="also write the results to this JSON file")
    parser.add_argument("files", nargs="+", type=Path, metavar="EXPECTED ACTUAL",
                        help="pairs of an expected and an actual N-Quads file")
    args = parser.parse_args(argv)
    if len(args.files) % 2:
        parser.error("give the files in pairs: EXPECTED ACTUAL [EXPECTED ACTUAL ...]")
    sys.stdout.reconfigure(encoding="utf-8")
    results = [compare(expected, actual)
               for expected, actual in zip(args.files[::2], args.files[1::2])]
    for result in results:
        show(result)
    if args.report:
        args.report.write_text(json.dumps(results, ensure_ascii=False, indent=2) + "\n",
                               encoding="utf-8")
    statuses = {result["status"] for result in results}
    return 2 if "unreadable" in statuses else 1 if "different" in statuses else 0


if __name__ == "__main__":
    sys.exit(main())
