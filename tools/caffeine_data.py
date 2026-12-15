import argparse
import csv
import sys
from pathlib import Path

import rdflib
from rdflib import BNode, Literal, Namespace, URIRef

rdflib.NORMALIZE_LITERALS = False

ROOT = Path(__file__).resolve().parent.parent
OBO = Namespace("http://purl.obolibrary.org/obo/")
CFO = Namespace("https://example.org/caffeine-ontology#")
QUDT = Namespace("http://qudt.org/schema/qudt/")
EX = "https://example.org/caffeine-kg/"
SUBJECTS = """assay_regular assay_decaf fast_run_col3_a caffeine_in_regular caffeine_in_decaf
analyte_role_regular analyte_role_decaf injection_solution_regular injection_solution_decaf
d_conc_regular d_conc_decaf calc_regular d_massfrac_regular d_massfrac_decaf
coffee_regular_portion coffee_decaf_portion coffee_regular_product coffee_decaf_product
extraction_regular extract_regular filtration_regular filtrate_regular dilution_regular
mgo_reagent ultrapure_water sample_prep_protocol p_coffee_mass p_water_volume validation_col1
validation_col2 column_1 column_2 acc_col1 acc_col2 d_lod_col1 d_loq_col1 d_lod_col2 d_loq_col2
d_precision_col1 d_accuracy_col1 d_precision_col2 d_accuracy_col2""".split()
CHOSEN = frozenset(URIRef(EX + name) for name in SUBJECTS)
VALUE_PREDICATES = {OBO.IAO_0000004, OBO.OBI_0001937}
UNIT_LABEL = OBO.IAO_0000039


def to_f20(source, keep):
    out = rdflib.Graph()
    for s, p, o in source:
        if not keep(s) or (isinstance(o, URIRef) and str(o).startswith(EX) and not keep(o)):
            continue
        units = list(source.objects(s, UNIT_LABEL))
        if p == UNIT_LABEL and any(source.objects(s, q) for q in VALUE_PREDICATES):
            continue
        if p in VALUE_PREDICATES and len(units) == 1:
            node = BNode()
            out.add((s, p, node))
            out.add((node, QUDT.numericValue, o))
            out.add((node, QUDT.unit, units[0]))
        else:
            out.add((s, p, o))
    return out


def add_runs(data, rows, chosen):
    for row in rows:
        run = URIRef(EX + row["runId"])
        if run in chosen:
            data.add((run, CFO.purpose, Literal(row["purpose"])))
            data.add((run, CFO.analyte, Literal(row["analyte"])))
    return data


def write(graph, source, path):
    for prefix, namespace in source.namespaces():
        graph.bind(prefix, namespace, override=True)
    graph.bind("qudt", QUDT)
    graph.serialize(path, format="turtle")
    print(f"{path}: {len(graph)} triples")


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Write the caffeine example's RDF data from the original sources: the 42 "
                    "objects of caffeine_kg.ttl that Caffeine.lean transcribes, with cfo:purpose "
                    "and cfo:analyte from HplcRun.csv, become <out>/caffeine.ttl, and "
                    "invalid_example.ttl becomes <out>/caffeine-invalid.ttl. Each value with "
                    "its obo:IAO_0000039 unit becomes a value node (qudt:numericValue, qudt:unit).")
    parser.add_argument("kg", type=Path, help="caffeine_kg/kg/caffeine_kg.ttl")
    parser.add_argument("runs", type=Path, help="caffeine_kg/palantir_style/datasets/HplcRun.csv")
    parser.add_argument("invalid", type=Path, help="caffeine_kg/tests/invalid_example.ttl")
    parser.add_argument("out", nargs="?", type=Path, default=ROOT / "examples/caffeine")
    args = parser.parse_args(argv)
    sys.stdout.reconfigure(encoding="utf-8")
    source = rdflib.Graph().parse(args.kg, format="turtle")
    with open(args.runs, encoding="utf-8-sig", newline="") as runs:
        data = add_runs(to_f20(source, CHOSEN.__contains__), csv.DictReader(runs), CHOSEN)
    invalid = rdflib.Graph().parse(args.invalid, format="turtle")
    write(data, source, args.out / "caffeine.ttl")
    write(to_f20(invalid, lambda s: True), invalid, args.out / "caffeine-invalid.ttl")
    return 0


if __name__ == "__main__":
    sys.exit(main())
