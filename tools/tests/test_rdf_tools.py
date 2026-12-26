import json
import subprocess
import sys
from pathlib import Path

import pytest
import rdflib

TOOLS = Path(__file__).resolve().parent.parent
XSD = "http://www.w3.org/2001/XMLSchema#"
DATE_TIME = "<http://www.w3.org/2001/XMLSchema#dateTime>"
DECIMAL = "<http://www.w3.org/2001/XMLSchema#decimal>"
DOUBLE = "<http://www.w3.org/2001/XMLSchema#double>"
INTEGER = "<http://www.w3.org/2001/XMLSchema#integer>"
STRING = "<http://www.w3.org/2001/XMLSchema#string>"
BASE = [
    f'<http://example.org/s> <http://example.org/p> "85.0"^^{DECIMAL} .',
    f'<http://example.org/s> <http://example.org/count> "7"^^{INTEGER} .',
    "<http://example.org/s> <http://example.org/p> _:a <http://example.org/g> .",
    '_:a <http://example.org/q> "in a named graph" <http://example.org/g> .',
    '<http://example.org/s> <http://example.org/p> "first blank graph" _:g1 .',
    '<http://example.org/s> <http://example.org/p> "second blank graph" _:g2 .',
    '<http://example.org/s> <http://example.org/label> "x" .',
]


def edited(*replacements, lines=BASE):
    for old, new in replacements:
        lines = [line.replace(old, new) for line in lines]
    return lines


PAIRS = {
    "equal datasets": (list(reversed(BASE)), "equal"),
    "renamed blank nodes": (edited(("_:a ", "_:renamed ")), "equal"),
    "renamed blank graph labels": (edited(("_:g1", "_:t"), ("_:g2", "_:g1"), ("_:t", "_:g2")),
                                   "equal"),
    "plain literal and xsd:string": (edited(('"x" .', f'"x"^^{STRING} .')), "equal"),
    "decimal scale": (edited(('"85.0"', '"85.00"')), "different"),
    "integer leading zeros": (edited(('"7"', '"007"')), "different"),
    "changed graph name": (edited(("<http://example.org/g>", "<http://example.org/h>")),
                           "different"),
    "two blank graphs merged": (edited(("_:g2", "_:g1")), "different"),
    "missing quad": (BASE[:-1], "different"),
    "language tag": (edited(('"x" .', '"x"@en .')), "different"),
    "blank node split in two": (
        edited(("_:a <http://example.org/q>", "_:b <http://example.org/q>")), "different"),
    "blank node replaced by an IRI": (edited(("_:a ", "<http://example.org/a> ")), "different"),
}
TINY_TRIG = "\n".join([
    "@prefix ex: <http://example.org/> .",
    f'ex:s ex:p "85.00"^^{DECIMAL} , [ ex:q "x"@en ] .',
    "GRAPH ex:g { ex:s ex:p 1.5E3 }",
    '_:bg { ex:s ex:p "tab\\tquote\\"" }',
])
TINY_MEANT = [
    f'<http://example.org/s> <http://example.org/p> "85.00"^^{DECIMAL} .',
    "<http://example.org/s> <http://example.org/p> _:n .",
    '_:n <http://example.org/q> "x"@en .',
    f'<http://example.org/s> <http://example.org/p> "1.5E3"^^{DOUBLE} <http://example.org/g> .',
    '<http://example.org/s> <http://example.org/p> "tab\\tquote\\"" _:graph .',
]


def tool(name, *args):
    return subprocess.run([sys.executable, "-I", str(TOOLS / name), *map(str, args)],
                          capture_output=True, encoding="utf-8")


def write(path, lines):
    path.write_text("".join(line + "\n" for line in lines), encoding="utf-8")
    return path


@pytest.fixture(scope="module")
def results(tmp_path_factory):
    folder = tmp_path_factory.mktemp("pairs")
    expected = write(folder / "expected.nq", BASE)
    files = [path for number, (lines, _) in enumerate(PAIRS.values())
             for path in (expected, write(folder / f"actual-{number}.nq", lines))]
    report = folder / "report.json"
    tool("rdf_compare.py", "--report", report, *files)
    return dict(zip(PAIRS, json.loads(report.read_text(encoding="utf-8"))))


@pytest.mark.parametrize("name", PAIRS)
def test_pair(results, name):
    assert results[name]["status"] == PAIRS[name][1]


def test_exit_codes_and_differing_quads(tmp_path):
    expected = write(tmp_path / "expected.nq", BASE)
    changed = write(tmp_path / "changed.nq", PAIRS["decimal scale"][0])
    broken = write(tmp_path / "broken.nq", ["<http://example.org/s> <http://example.org/p> ."])
    assert tool("rdf_compare.py", expected, write(tmp_path / "same.nq", BASE)).returncode == 0
    different = tool("rdf_compare.py", expected, changed)
    assert different.returncode == 1
    assert BASE[0] in different.stdout
    assert PAIRS["decimal scale"][0][0] in different.stdout
    assert BASE[1] not in different.stdout
    assert tool("rdf_compare.py", expected, broken).returncode == 2
    assert tool("rdf_compare.py", expected, tmp_path / "absent.nq").returncode == 2


def test_expected_writes_what_rdflib_reads(tmp_path):
    case = tmp_path / "cases" / "trig" / "tiny.trig"
    case.parent.mkdir(parents=True)
    case.write_text(TINY_TRIG, encoding="utf-8")
    out = tmp_path / "expected"
    assert tool("rdf_expected.py", tmp_path / "cases", out).returncode == 0
    written = out / "trig" / "tiny.nq"
    first = written.read_bytes()
    lines = first.decode("utf-8").splitlines()
    assert lines == sorted(lines)
    assert len(lines) == len(TINY_MEANT)
    assert tool("rdf_compare.py", write(tmp_path / "meant.nq", TINY_MEANT), written).returncode == 0
    rdflib.NORMALIZE_LITERALS = False
    serialized = tmp_path / "rdflib.nq"
    rdflib.Dataset().parse(case, format="trig").serialize(serialized, format="nquads")
    assert tool("rdf_compare.py", serialized, written).returncode == 0
    assert tool("rdf_expected.py", tmp_path / "cases", out).returncode == 0
    assert written.read_bytes() == first


def test_expected_refuses_relative_iris_without_a_base(tmp_path):
    case = tmp_path / "cases" / "ttl" / "relative.ttl"
    case.parent.mkdir(parents=True)
    case.write_text("<a> <http://example.org/p> <b> .\n", encoding="utf-8")
    run = tool("rdf_expected.py", tmp_path / "cases", tmp_path / "expected")
    assert run.returncode == 2
    assert "base" in run.stderr
    assert not (tmp_path / "expected" / "ttl" / "relative.nq").exists()


def jsonld_case(root, text, files=()):
    folder = root / "cases" / "jsonld"
    for name, content in [("case.jsonld", text), *files]:
        (folder / name).parent.mkdir(parents=True, exist_ok=True)
        (folder / name).write_text(content, encoding="utf-8")
    return folder / "case.jsonld"


def expected_jsonld(root):
    return tool("rdf_expected.py", root / "cases", root / "expected"), \
        root / "expected" / "jsonld" / "case.nq"


def number_document(value, datatype=None):
    term = {"@id": "http://example.org/v"} | ({} if datatype is None else {"@type": XSD + datatype})
    return ('{"@context": {"v": ' + json.dumps(term) + '}, "@id": "http://example.org/s", '
            '"v": ' + value + "}")


@pytest.fixture
def rdf_expected(monkeypatch):
    monkeypatch.syspath_prepend(str(TOOLS))
    import rdf_expected
    return rdf_expected


@pytest.fixture
def parses(monkeypatch):
    sources = []

    def parse(self, source=None, *args, **kwargs):
        sources.append(source)
        raise RuntimeError("rdflib was asked to read a case")

    monkeypatch.setattr(rdflib.Dataset, "parse", parse)
    return sources


def test_expected_reads_a_chain_of_local_contexts(tmp_path):
    jsonld_case(tmp_path, '{"@context": "contexts/terms.jsonld", "@id": "ex:kim", '
                          '"name": "Kim", "knows": "ex:lee"}', [
        ("contexts/terms.jsonld", '{"@context": ["prefixes.jsonld", {"name": "ex:name", '
                                  '"knows": {"@id": "ex:knows", "@type": "@id"}}]}'),
        ("contexts/prefixes.jsonld", '{"@context": {"ex": "http://example.org/"}}')])
    run, written = expected_jsonld(tmp_path)
    assert run.returncode == 0, run.stderr
    meant = write(tmp_path / "meant.nq", [
        '<http://example.org/kim> <http://example.org/name> "Kim" .',
        "<http://example.org/kim> <http://example.org/knows> <http://example.org/lee> ."])
    assert tool("rdf_compare.py", meant, written).returncode == 0


@pytest.mark.parametrize("subject", ["item", "../item"])
def test_expected_refuses_quads_that_depend_on_the_case_location(tmp_path, subject):
    jsonld_case(tmp_path, json.dumps({"@id": subject, "http://example.org/p": "x"}))
    run, written = expected_jsonld(tmp_path)
    assert run.returncode == 2
    assert "case.jsonld" in run.stderr and "@base" in run.stderr
    assert not written.exists()


REMOTE = "https://schema.org/"
REMOTE_PLACES = {
    "document": ('{"@context": "https://schema.org/", "name": "x"}', []),
    "context array": ('{"@context": [{"ex": "http://example.org/"}, "https://schema.org/"], '
                      '"@id": "ex:a"}', []),
    "scoped context in a chained file": (
        '{"@context": "contexts/a.jsonld", "@id": "http://example.org/a"}',
        [("contexts/a.jsonld", '{"@context": ["b.jsonld"]}'),
         ("contexts/b.jsonld", '{"@context": {"p": {"@id": "http://example.org/p", '
                               '"@context": "https://schema.org/"}}}')]),
}


@pytest.mark.parametrize("place", REMOTE_PLACES)
def test_expected_refuses_a_remote_context_before_rdflib_reads(tmp_path, capsys, parses,
                                                                rdf_expected, place):
    jsonld_case(tmp_path, *REMOTE_PLACES[place])
    assert rdf_expected.main([str(tmp_path / "cases"), str(tmp_path / "expected")]) == 2
    assert parses == []
    assert REMOTE in capsys.readouterr().err
    assert not (tmp_path / "expected" / "jsonld" / "case.nq").exists()


def test_rdflib_reads_a_case_whose_contexts_are_local(tmp_path, parses, rdf_expected):
    case = jsonld_case(tmp_path, '{"@context": "contexts/a.jsonld", "@id": "ex:a"}',
                       [("contexts/a.jsonld", '{"@context": {"ex": "http://example.org/"}}')])
    rdf_expected.main([str(tmp_path / "cases"), str(tmp_path / "expected")])
    assert parses == [str(case)]


@pytest.mark.parametrize("number, datatype", [
    ("1.10", "decimal"), ("2.5e-1", "decimal"), ("1e2", "decimal"), ("85.0", None), ("3", "double"),
    ("79.9", "integer"), ("-0", None), ("1234567890123456789012", None)])
def test_expected_refuses_a_number_that_rdflib_writes_differently(tmp_path, number, datatype):
    jsonld_case(tmp_path, number_document(number, datatype))
    run, written = expected_jsonld(tmp_path)
    assert run.returncode == 2
    assert "case.jsonld" in run.stderr and f"JSON number {number} " in run.stderr
    assert not written.exists()


def test_expected_keeps_decimal_coerced_numbers_and_integers(tmp_path):
    jsonld_case(tmp_path, '{"@context": {"v": {"@id": "http://example.org/v", "@type": '
                          '"http://www.w3.org/2001/XMLSchema#decimal"}, '
                          '"n": "http://example.org/n"}, '
                          '"@id": "http://example.org/s", "v": [85.0, 79.9, 3], "n": [12, -7]}')
    run, written = expected_jsonld(tmp_path)
    assert run.returncode == 0, run.stderr
    meant = write(tmp_path / "meant.nq", [
        f'<http://example.org/s> <http://example.org/v> "85.0"^^{DECIMAL} .',
        f'<http://example.org/s> <http://example.org/v> "79.9"^^{DECIMAL} .',
        f'<http://example.org/s> <http://example.org/v> "3"^^{DECIMAL} .',
        f'<http://example.org/s> <http://example.org/n> "12"^^{INTEGER} .',
        f'<http://example.org/s> <http://example.org/n> "-7"^^{INTEGER} .'])
    assert tool("rdf_compare.py", meant, written).returncode == 0


DATE_TIMES = [
    ("2026-12-01T09:30:00+09:00", "dateTime", "2026-12-01T00:30:00Z"),
    ("2026-12-01T00:30:00-00:00", "dateTimeStamp", "2026-12-01T00:30:00Z"),
    ("2026-12-01T09:30:00", "dateTime", "2026-12-01T09:30:00"),
    ("2026-12-01T09:30:00", "dateTimeStamp", None),
    ("2026-12-01T09:30:00+14:00", "dateTime", "2026-11-30T19:30:00Z"),
    ("2026-12-01T09:30:00-14:00", "dateTimeStamp", "2026-12-01T23:30:00Z"),
    ("2026-12-01T09:30:00+14:01", "dateTime", None),
    ("2026-12-01T09:30:00-14:01", "dateTimeStamp", None),
    ("2026-12-01T09:30:00+13:60", "dateTime", None),
    ("2026-12-01T24:00:00", "dateTime", None),
    ("2026-12-01T24:00:00Z", "dateTimeStamp", None),
    ("2026-12-31T23:59:60Z", "dateTime", None),
    ("2026-12-01T09:60:00Z", "dateTime", None),
    ("2024-02-29T12:00:00", "dateTime", "2024-02-29T12:00:00"),
    ("2000-02-29T12:00:00Z", "dateTime", "2000-02-29T12:00:00Z"),
    ("2023-02-29T12:00:00", "dateTime", None),
    ("1900-02-29T12:00:00Z", "dateTime", None),
    ("2024-03-01T05:30:00+14:00", "dateTime", "2024-02-29T15:30:00Z"),
    ("2023-03-01T05:30:00+14:00", "dateTime", "2023-02-28T15:30:00Z"),
    ("2026-12-31T23:30:00-01:00", "dateTime", "2027-01-01T00:30:00Z"),
    ("9999-12-31T23:59:59Z", "dateTime", "9999-12-31T23:59:59Z"),
    ("9999-12-31T23:30:00", "dateTime", "9999-12-31T23:30:00"),
    ("9999-12-31T23:30:00-01:00", "dateTime", None),
    ("0001-01-01T00:00:00Z", "dateTimeStamp", "0001-01-01T00:00:00Z"),
    ("0001-01-01T00:30:00+01:00", "dateTime", None),
    ("0000-01-01T00:00:00Z", "dateTime", None),
    ("10000-01-01T00:00:00Z", "dateTime", None),
    ("-0001-01-01T00:00:00Z", "dateTime", None),
    ("2026-12-01T09:30:00.1234567890+09:00", "dateTime", "2026-12-01T00:30:00.123456789Z"),
    ("2026-12-01T09:30:00.0000001Z", "dateTimeStamp", "2026-12-01T09:30:00.0000001Z"),
    ("2026-12-01T09:30:00.000", "dateTime", "2026-12-01T09:30:00"),
    ("2026-12-01T09:30:00.", "dateTime", None),
    ("2026-12-01 09:30:00Z", "dateTime", None),
    ("2026-12-1T09:30:00Z", "dateTime", None),
    ("2026-12-01T09:30:00+09:00", "string", None),
]


@pytest.mark.parametrize("lexical, datatype, written", DATE_TIMES)
def test_expected_writes_date_times_in_utc(rdf_expected, lexical, datatype, written):
    read = rdflib.Literal(lexical, datatype=XSD + datatype)
    meant = read if written is None else rdflib.Literal(written, datatype=XSD + "dateTime")
    term = rdf_expected.normalize_date_time(read)
    assert (str(term), term.datatype) == (str(meant), meant.datatype)


def test_expected_writes_one_quad_for_one_instant(tmp_path):
    case = tmp_path / "cases" / "ttl" / "times.ttl"
    case.parent.mkdir(parents=True)
    case.write_text("\n".join([
        "@prefix ex: <http://example.org/> .",
        "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .",
        'ex:s ex:at "2026-12-01T09:30:00+09:00"^^xsd:dateTime ,',
        '    "2026-12-01T00:30:00.000Z"^^xsd:dateTimeStamp ,',
        '    "2026-12-01T24:00:00"^^xsd:dateTime .']), encoding="utf-8")
    out = tmp_path / "expected"
    assert tool("rdf_expected.py", tmp_path / "cases", out).returncode == 0
    assert (out / "ttl" / "times.nq").read_text(encoding="utf-8").splitlines() == [
        f'<http://example.org/s> <http://example.org/at> "2026-12-01T00:30:00Z"^^{DATE_TIME} .',
        f'<http://example.org/s> <http://example.org/at> "2026-12-01T24:00:00"^^{DATE_TIME} .']
