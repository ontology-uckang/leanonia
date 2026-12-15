import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest
import rdflib
from rdflib.compare import isomorphic

TOOLS = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(TOOLS))
from to_jsonld import jsonld

ROOT = TOOLS.parent
EXAMPLES = [ROOT / "examples/library/library.ttl", ROOT / "examples/caffeine/caffeine.ttl"]
PREFIXES = [
    "@prefix ex: <http://example.org/library/data#> .",
    "@prefix lib: <http://example.org/library#> .",
    "@prefix item: <http://other.example/item_> .",
    "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .",
]
DATA = [
    'ex:book_1 lib:title "Dune" ; lib:branch _:branch .',
    "ex:reservation_1 lib:reservedBy _:member ; lib:branch _:branch .",
    "ex:loan_1 lib:item <http://other.example/item_7>, ex:book_1 ; lib:borrower _:member ;",
    '    lib:fee 85.0 ; lib:returned true ; lib:note "연체 없음"@ko ;',
    "    lib:copy [ lib:shelf <http://other.example/shelf/3> ] .",
    "_:member a lib:Patron, lib:Member .",
    '_:branch lib:name "Central" .',
]
EXPECTED = {
    "@context": {
        "ex": "http://example.org/library/data#",
        "item": "http://other.example/item_",
        "lib": "http://example.org/library#",
        "xsd": "http://www.w3.org/2001/XMLSchema#",
    },
    "@graph": [
        {
            "@id": "ex:loan_1",
            "lib:borrower": {"@id": "_:b1"},
            "lib:copy": {"lib:shelf": {"@id": "http://other.example/shelf/3"}},
            "lib:fee": {"@value": "85.0", "@type": "xsd:decimal"},
            "lib:item": [{"@id": "ex:book_1"}, {"@id": "http://other.example/item_7"}],
            "lib:note": {"@value": "연체 없음", "@language": "ko"},
            "lib:returned": {"@value": "true", "@type": "xsd:boolean"},
        },
        {"@id": "ex:reservation_1", "lib:branch": {"@id": "_:b2"},
         "lib:reservedBy": {"@id": "_:b1"}},
        {"@id": "ex:book_1", "lib:branch": {"@id": "_:b2"}, "lib:title": "Dune"},
        {"@id": "_:b1", "@type": ["lib:Member", "lib:Patron"]},
        {"@id": "_:b2", "lib:name": "Central"},
    ],
}


def turtle(*lines):
    return rdflib.Graph(bind_namespaces="none").parse(
        data="\n".join(PREFIXES + list(lines)), format="turtle")


def run(paths, seed):
    result = subprocess.run([sys.executable, str(TOOLS / "to_jsonld.py"), *map(str, paths)],
                            env={**os.environ, "PYTHONHASHSEED": seed},
                            capture_output=True, encoding="utf-8")
    assert result.returncode == 0, result.stderr


def test_the_command_writes_the_turtle_data_as_json_ld_next_to_it(tmp_path):
    source = tmp_path / "data.ttl"
    source.write_text("\n".join(PREFIXES + DATA), encoding="utf-8")
    run([source], "0")
    written = tmp_path / "data.jsonld"
    assert written.read_bytes() == (json.dumps(EXPECTED, ensure_ascii=False, indent=2)
                                    + "\n").encode("utf-8")
    assert isomorphic(rdflib.Graph().parse(written, format="json-ld"), turtle(*DATA))


@pytest.mark.parametrize("source", EXAMPLES, ids=lambda path: path.stem)
def test_rdflib_reads_the_example_json_ld_as_the_turtle_data(source):
    assert isomorphic(rdflib.Graph().parse(source.with_suffix(".jsonld"), format="json-ld"),
                      rdflib.Graph().parse(source, format="turtle"))


@pytest.mark.parametrize("seed", ["1", "2"])
def test_a_rerun_with_another_hash_seed_changes_no_byte_of_the_examples(tmp_path, seed):
    run([shutil.copy(source, tmp_path) for source in EXAMPLES], seed)
    for source in EXAMPLES:
        rerun = tmp_path / source.with_suffix(".jsonld").name
        assert rerun.read_bytes() == source.with_suffix(".jsonld").read_bytes()


@pytest.mark.parametrize("lines, reason", [
    (["_:a lib:next _:b .", "_:b lib:next _:a ."], "cycle"),
    (["ex:a lib:holder _:x, _:y .", "ex:b lib:holder _:x, _:y .", "_:x a lib:Member .",
      "_:y a lib:Item ."], "differ only in the shared blank nodes"),
])
def test_blank_nodes_with_no_fixed_order_or_place_are_refused(lines, reason):
    with pytest.raises(ValueError, match=reason):
        jsonld(turtle(*lines))
