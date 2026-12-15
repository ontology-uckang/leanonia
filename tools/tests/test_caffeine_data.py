import csv
import io
import subprocess
import sys
from pathlib import Path

import pytest
import rdflib
from rdflib import URIRef
from rdflib.compare import isomorphic

TOOLS = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(TOOLS))
from caffeine_data import EX, OBO, add_runs, to_f20

PREFIXES = [
    "@prefix ex: <https://example.org/caffeine-kg/> .",
    "@prefix obo: <http://purl.obolibrary.org/obo/> .",
    "@prefix cfo: <https://example.org/caffeine-ontology#> .",
    "@prefix qudt: <http://qudt.org/schema/qudt/> .",
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .",
]
RUNS = "\n".join([
    "runId,name,purpose,analyte,sourceLocation",
    'assay_regular,HPLC 분석 (일반 커피),시료 분석,caffeine,"5쪽, Figure 5"',
    "rep_10_col1,10 mg/L 반복 주입 (컬럼 1),반복성 평가,caffeine,3쪽 본문",
])


def turtle(*lines):
    return rdflib.Graph().parse(data="\n".join(PREFIXES + list(lines)), format="turtle")


def ex(name):
    return URIRef(EX + name)


@pytest.mark.parametrize("predicate", ["obo:IAO_0000004", "obo:OBI_0001937"])
def test_a_value_and_unit_pair_becomes_a_value_node(predicate):
    source = turtle(f"ex:d {predicate} 5.340 ; obo:IAO_0000039 obo:UO_0000273 .")
    out = to_f20(source, lambda s: True)
    assert isomorphic(out, turtle(
        f"ex:d {predicate} [ qudt:numericValue 5.340 ; qudt:unit obo:UO_0000273 ] ."))
    assert (ex("d"), OBO.IAO_0000039, None) not in out


def test_the_selection_drops_other_subjects_and_objects_and_keeps_other_statements():
    source = turtle(
        'ex:a a obo:OBI_0000747 ; rdfs:label "a"@ko ; cfo:sourceLocation "2쪽" ;',
        '    obo:BFO_0000050 ex:b, ex:c ; obo:IAO_0000136 obo:CHEBI_27732 ;',
        '    obo:IAO_0000004 "2.3" .',
        'ex:b rdfs:label "b"@ko ; obo:BFO_0000050 ex:a .',
        'ex:c rdfs:label "c"@ko .')
    out = to_f20(source, {ex("a"), ex("c")}.__contains__)
    assert isomorphic(out, turtle(
        'ex:a a obo:OBI_0000747 ; rdfs:label "a"@ko ; cfo:sourceLocation "2쪽" ;',
        '    obo:BFO_0000050 ex:c ; obo:IAO_0000136 obo:CHEBI_27732 ;',
        '    obo:IAO_0000004 "2.3" .',
        'ex:c rdfs:label "c"@ko .'))


def test_runs_add_purpose_and_analyte_to_selected_runs_only():
    data = add_runs(rdflib.Graph(), csv.DictReader(io.StringIO(RUNS)), {ex("assay_regular")})
    assert isomorphic(data, turtle(
        'ex:assay_regular cfo:purpose "시료 분석" ; cfo:analyte "caffeine" .'))


def test_the_command_writes_both_files(tmp_path):
    kg = tmp_path / "caffeine_kg.ttl"
    kg.write_text("\n".join(PREFIXES + [
        'ex:assay_regular a obo:OBI_0002116 ; cfo:sourceLocation "5쪽" .',
        "ex:d_conc_regular obo:IAO_0000004 5.340 ; obo:IAO_0000039 obo:UO_0000273 .",
        "ex:rep_10_col1 a obo:OBI_0002116 ."]), encoding="utf-8")
    runs = tmp_path / "HplcRun.csv"
    runs.write_text(RUNS, encoding="utf-8-sig")
    invalid = tmp_path / "invalid_example.ttl"
    invalid.write_text("\n".join(PREFIXES + [
        "ex:d obo:IAO_0000004 2 ; obo:IAO_0000039 obo:UO_0000187 ."]), encoding="utf-8")
    run = subprocess.run([sys.executable, "-I", str(TOOLS / "caffeine_data.py"),
                          kg, runs, invalid, tmp_path], capture_output=True, encoding="utf-8")
    assert run.returncode == 0, run.stderr
    assert isomorphic(rdflib.Graph().parse(tmp_path / "caffeine.ttl"), turtle(
        'ex:assay_regular a obo:OBI_0002116 ; cfo:sourceLocation "5쪽" ;',
        '    cfo:purpose "시료 분석" ; cfo:analyte "caffeine" .',
        "ex:d_conc_regular obo:IAO_0000004",
        "    [ qudt:numericValue 5.340 ; qudt:unit obo:UO_0000273 ] ."))
    assert isomorphic(rdflib.Graph().parse(tmp_path / "caffeine-invalid.ttl"), turtle(
        "ex:d obo:IAO_0000004 [ qudt:numericValue 2 ; qudt:unit obo:UO_0000187 ] ."))
