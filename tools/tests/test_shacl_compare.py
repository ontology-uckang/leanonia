import json
import sys
from pathlib import Path

import pytest

TOOLS = next(folder for folder in Path(__file__).resolve().parents
             if (folder / "shacl_compare.py").is_file())
sys.path.insert(0, str(TOOLS))
from shacl_compare import main

EX = "http://example.org/ex#"
NS = "http://example.org/shapes#"
XSD = "http://www.w3.org/2001/XMLSchema#"
TYPE = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>"
PREFIXES = ["@prefix sh: <http://www.w3.org/ns/shacl#> .",
            f"@prefix xsd: <{XSD}> .",
            f"@prefix ex: <{EX}> .",
            f"@prefix shapes: <{NS}> ."]
SHAPES = [
    f"<{NS}slot(label)> a sh:PropertyShape ; sh:targetClass ex:A ; sh:path ex:label ;"
    " sh:minCount 1 .",
    "shapes:mass-range a sh:PropertyShape ; sh:targetSubjectsOf ex:mass ; sh:path ex:mass ;"
    " sh:datatype xsd:decimal .",
    f"<{NS}disjoint(A.B)> a sh:NodeShape ; sh:targetClass ex:A ; sh:not [ sh:class ex:B ] .",
]
VIEW = [
    f"<{EX}a> {TYPE} <{EX}A> .",
    f"<{EX}b> {TYPE} <{EX}A> .",
    f"<{EX}b> {TYPE} <{EX}B> .",
    f'<{EX}b> <{EX}label> "b" .',
    f'<urn:leanonia:blank:m> <{EX}mass> "2"^^<{XSD}integer> .',
    f'<{EX}c> <{EX}mass> "2.5"^^<{XSD}decimal> .',
]
LABELLED_VIEW = [f"<{EX}a> {TYPE} <{EX}A> .", f'<{EX}a> <{EX}label> "a" .']
BLANK_ROW = ["default", "_:m", "mass-range"]
FOUND = sorted([["default", EX + "a", "slot(label)"], ["default", EX + "b", "disjoint(A.B)"],
                BLANK_ROW])
DATE_PATTERN = "^-?([1-9][0-9]{4,}|[0-9]{4})-[0-9]{2}-[0-9]{2}$"
DATED_SHAPES = [f"<{NS}date(when)> a sh:PropertyShape ; sh:targetSubjectsOf ex:when ;"
                f' sh:path ex:when ; sh:datatype xsd:date ; sh:pattern "{DATE_PATTERN}" .']
DATED_VIEW = [f'<{EX}d> <{EX}when> "2026-03-01Z"^^<{XSD}date> .',
              f'<{EX}e> <{EX}when> "2026-03-02"^^<{XSD}date> .']
UNNAMED = {
    "a blank property shape of a named node shape": [
        "shapes:labelled a sh:NodeShape ; sh:targetClass ex:A ;"
        " sh:property [ sh:path ex:label ; sh:minCount 1 ] ."],
    "a property shape IRI in another namespace": [
        "shapes:labelled a sh:NodeShape ; sh:targetClass ex:A ; sh:property ex:label-shape .",
        "ex:label-shape a sh:PropertyShape ; sh:path ex:label ; sh:minCount 1 ."],
    "an untyped property shape IRI in the shapes namespace": [
        "shapes:labelled a sh:NodeShape ; sh:targetClass ex:A ; sh:property shapes:label-shape .",
        "shapes:label-shape sh:path ex:label ; sh:minCount 1 ."],
    "a shape in another namespace": [
        "ex:labelled a sh:PropertyShape ; sh:targetClass ex:A ; sh:path ex:label ;"
        " sh:minCount 1 ."],
}
BROKEN = {
    "an unreadable view": {"default": (SHAPES, [f"<{EX}a> <{EX}label> ."])},
    "an unreadable shapes file": {"default": (["shapes:r a sh:NodeShape"], VIEW)},
    "a shapes file without a view": {"default": (SHAPES, VIEW), "other": (SHAPES, None)},
    "a directory without a shapes file": {},
}


def write(path, lines):
    path.write_text("".join(line + "\n" for line in lines), encoding="utf-8")
    return path


def export(folder, contexts):
    folder.mkdir()
    for context, (shapes, view) in contexts.items():
        write(folder / f"{context}.shapes.ttl", PREFIXES + shapes)
        if view is not None:
            write(folder / f"{context}.view.nt", view)
    return folder


def objects(rows):
    return [{"context": context, "entity": entity, "rule": rule, "detail": f"{rule} fails"}
            for context, entity, rule in rows]


def leanonia(path, rows):
    document = {"read": {"quads": 6, "contexts": ["default"], "unknownGraphs": 0},
                "contexts": ["default"], "entities": 4, "violations": objects(rows),
                "pending": [], "unknown": []}
    path.write_text(json.dumps(document), encoding="utf-8")
    return path


def cases(path, **rows_by_case):
    document = {case: {"why": {"rule": "made up for the test"}, "violations": objects(rows)}
                for case, rows in rows_by_case.items()}
    path.write_text(json.dumps(document), encoding="utf-8")
    return path


def run(*args):
    try:
        return main([str(arg) for arg in args])
    except SystemExit as stop:
        return stop.code


def report_of(path):
    return json.loads(path.read_text(encoding="utf-8"))


def lines_with(printed, row):
    return [line for line in printed.splitlines() if json.dumps(row) in line]


@pytest.fixture
def out(tmp_path):
    return export(tmp_path / "out", {"default": (SHAPES, VIEW)})


def test_equal_rows_exit_0_and_the_report_holds_rows_differences_and_timings(tmp_path, out):
    report = tmp_path / "report.json"
    assert run(out, "--check", leanonia(tmp_path / "check.json", FOUND), "--report", report) == 0
    written = report_of(report)
    milliseconds = written["timings"]["default"].pop("milliseconds")
    assert isinstance(milliseconds, (int, float)) and milliseconds >= 0
    assert written == {"directory": str(out),
                       "rows": {"pyshacl": FOUND, "leanonia": FOUND},
                       "differences": {"leanonia": {"missing": [], "extra": []}},
                       "agree": True,
                       "timings": {"default": {"triples": 6, "shapes": 3}}}


def test_a_missing_and_an_extra_row_against_leanonia_exit_1(tmp_path, out, capsys):
    unseen = ["default", EX + "c", "slot(label)"]
    checked = [row for row in FOUND if row != BLANK_ROW] + [unseen]
    report = tmp_path / "report.json"
    assert run(out, "--check", leanonia(tmp_path / "check.json", checked),
               "--report", report) == 1
    written = report_of(report)
    assert written["differences"] == {"leanonia": {"missing": [unseen], "extra": [BLANK_ROW]}}
    assert written["agree"] is False
    printed = capsys.readouterr().out
    [missing] = lines_with(printed, unseen)
    [extra] = lines_with(printed, BLANK_ROW)
    assert "leanonia" in missing and "pySHACL" not in missing
    assert "pySHACL" in extra and "leanonia" not in extra


def test_expected_rows_are_compared_as_written(tmp_path, out):
    check = leanonia(tmp_path / "check.json", FOUND)
    vocabulary = ["default", EX + "a", "vocabulary"]
    expected = cases(tmp_path / "expected.json", same=FOUND, unshaped=FOUND + [vocabulary])
    report = tmp_path / "report.json"
    assert run(out, "--check", check, "--expected", expected, "--case", "same",
               "--report", report) == 0
    assert report_of(report)["rows"]["expected"] == FOUND
    assert run(out, "--check", check, "--expected", expected, "--case", "unshaped",
               "--report", report) == 1
    assert report_of(report)["differences"] == {
        "leanonia": {"missing": [], "extra": []},
        "expected": {"missing": [vocabulary], "extra": []}}


def test_rows_of_check_without_a_named_shape_of_their_context_are_left_out(tmp_path, out):
    outside = [["-", EX + "a", "slot(label)"],
               ["-", EX + "a", "event(arrive)"],
               ["default", EX + "a", "vocabulary"],
               ["default", EX + "a", "import"],
               ["default", EX + "a", "void(label)"],
               ["default", EX + "a", "slot(name)"],
               ["elsewhere", EX + "a", "slot(label)"]]
    report = tmp_path / "report.json"
    assert run(out, "--check", leanonia(tmp_path / "check.json", FOUND + outside),
               "--report", report) == 0
    assert report_of(report)["rows"]["leanonia"] == FOUND


def test_a_blank_entity_of_the_view_is_written_as_leanonia_writes_it(tmp_path, out):
    as_iri = ["default", "urn:leanonia:blank:m", "mass-range"]
    checked = [row for row in FOUND if row != BLANK_ROW] + [as_iri]
    report = tmp_path / "report.json"
    assert run(out, "--check", leanonia(tmp_path / "check.json", checked),
               "--report", report) == 1
    assert report_of(report)["differences"]["leanonia"] == {"missing": [as_iri],
                                                            "extra": [BLANK_ROW]}


def test_lexical_forms_survive_the_validation_of_an_earlier_context(tmp_path):
    out = export(tmp_path / "out", {"first": (SHAPES, VIEW), "second": (DATED_SHAPES, DATED_VIEW)})
    zoned = ["second", EX + "d", "date(when)"]
    rows = sorted([["first", *row[1:]] for row in FOUND] + [zoned])
    report = tmp_path / "report.json"
    assert run(out, "--check", leanonia(tmp_path / "check.json", rows), "--report", report) == 0
    assert report_of(report)["rows"]["pyshacl"] == rows


@pytest.mark.parametrize("name", UNNAMED)
def test_a_result_from_an_unnamed_shape_exits_2(tmp_path, name):
    check = leanonia(tmp_path / "check.json", [])
    failing = export(tmp_path / "failing", {"default": (UNNAMED[name], VIEW)})
    passing = export(tmp_path / "passing", {"default": (UNNAMED[name], LABELLED_VIEW)})
    assert run(failing, "--check", check) == 2
    assert run(passing, "--check", check) == 0


@pytest.mark.parametrize("name", BROKEN)
def test_an_unusable_export_exits_2_and_the_report_says_why(tmp_path, name):
    out = export(tmp_path / "out", BROKEN[name])
    report = tmp_path / "report.json"
    assert run(out, "--check", leanonia(tmp_path / "check.json", FOUND), "--report", report) == 2
    written = report_of(report)
    assert written["agree"] is False and written["error"]


def test_unusable_arguments_exit_2(tmp_path, out):
    check = leanonia(tmp_path / "check.json", FOUND)
    expected = cases(tmp_path / "expected.json", same=FOUND)
    rows_as_lists = tmp_path / "lists.json"
    rows_as_lists.write_text(json.dumps({"violations": FOUND}), encoding="utf-8")
    null_entity = cases(tmp_path / "null.json", same=FOUND + [["default", None, "slot(label)"]])
    assert run(out, "--check", check, "--expected", expected, "--case", "same") == 0
    assert run(out, "--check", check, "--expected", null_entity, "--case", "same") == 2
    assert run(out, "--check", check, "--expected", expected, "--case", "absent") == 2
    assert run(out, "--check", check, "--case", "same") == 2
    assert run(out, "--check", check, "--expected", expected) == 2
    assert run(out, "--check", tmp_path / "absent.json") == 2
    assert run(out, "--check", rows_as_lists) == 2
    assert run(out) == 2
