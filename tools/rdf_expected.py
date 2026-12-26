import argparse
import json
import re
import sys
from datetime import date
from pathlib import Path
from urllib.parse import unquote, urlsplit

from rdflib import Literal, URIRef
from rdflib.namespace import XSD

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rdf_compare import canonical, nquad_lines, read

ROOT = Path(__file__).resolve().parent.parent
FORMATS = {"nt": "nt", "nq": "nquads", "ttl": "turtle", "trig": "trig", "jsonld": "json-ld"}
NO_BASE = "http://no-base.invalid/"
SCHEME = re.compile(r"[A-Za-z][A-Za-z0-9+.-]*:")
CANONICAL_DOUBLE = re.compile(r"-?[0-9]\.[0-9]+E-?[0-9]+")
DATE_TIME = re.compile(r"(?P<year>[0-9]{4})-(?P<month>[0-9]{2})-(?P<day>[0-9]{2})"
                       r"T(?P<hour>[0-9]{2}):(?P<minute>[0-9]{2}):(?P<second>[0-9]{2})"
                       r"(?P<fraction>\.[0-9]+)?"
                       r"(?P<zone>Z|(?P<sign>[+-])(?P<zone_hour>[0-9]{2}):"
                       r"(?P<zone_minute>[0-9]{2}))?")


def rdf_dataset(case):
    dataset = read(case, FORMATS[case.suffix[1:]], NO_BASE)
    if any(str(term).startswith(NO_BASE) for quad in dataset for term in quad):
        raise ValueError(f"{case}: a relative IRI needs @base or BASE, or the quads depend on "
                         f"where the file is")
    return dataset


def json_file(path):
    numbers = []

    def number(token):
        numbers.append(token)
        return float(token)

    try:
        text = path.read_text(encoding="utf-8")
        return json.loads(text, parse_float=number, parse_int=number), numbers
    except (OSError, ValueError) as error:
        raise ValueError(f"{path}: {error}") from error


def context_references(value):
    if isinstance(value, list):
        for item in value:
            yield from context_references(item)
    elif isinstance(value, dict):
        for key, item in value.items():
            if key == "@context":
                yield from (ref for ref in (item if isinstance(item, list) else [item])
                            if isinstance(ref, str))
            yield from context_references(item)


def refuse_remote_contexts(case, document):
    pending, seen = [(case.resolve(), document)], set()
    while pending:
        path, value = pending.pop()
        seen.add(path)
        for ref in context_references(value):
            if SCHEME.match(ref) or ref.startswith("//"):
                raise ValueError(f"{case}: {path.name} refers to the context {ref}, which rdflib "
                                 f"would fetch from the network; refer to a local file by a "
                                 f"relative path")
            target = (path.parent / unquote(urlsplit(ref).path)).resolve()
            if target not in seen:
                pending.append((target, json_file(target)[0]))


def number_problem(token):
    if "e" in token.lower():
        return "has an exponent"
    if token in ("-0", "-0.0"):
        return "is a negative zero"
    if "." not in token:
        return "has 22 digits or more" if len(token.lstrip("-")) >= 22 else None
    written = repr(float(token))
    return None if token == written else f"is not written as Python writes the float, {written}"


def term_problem(term, fractions):
    if isinstance(term, URIRef) and term.startswith("file:"):
        return (f"<{term}> was resolved against the case file, so the quads would depend on "
                f"where the repository is; give the document an absolute @base")
    if not isinstance(term, Literal):
        return None
    if term.datatype == XSD.double and not CANONICAL_DOUBLE.fullmatch(term):
        return (f"rdflib wrote the JSON number {term} as an xsd:double that JSON-LD 1.1 and "
                f"leanonia write in canonical form; coerce the number to xsd:decimal")
    if term.datatype not in (None, XSD.string, XSD.decimal) and str(term) in fractions:
        return (f"rdflib wrote the JSON number {term} as \"{term}\"^^<{term.datatype}>, which "
                f"leanonia writes differently")
    return None


def jsonld_dataset(case):
    document, numbers = json_file(case)
    refuse_remote_contexts(case, document)
    for token in numbers:
        if problem := number_problem(token):
            raise ValueError(f"{case}: the JSON number {token} {problem}, so rdflib and leanonia "
                             f"would write different literals for it")
    dataset = read(case, FORMATS["jsonld"], case.resolve().as_uri())
    fractions = {token for token in numbers if "." in token}
    for term in {term for quad in dataset for term in quad}:
        if problem := term_problem(term, fractions):
            raise ValueError(f"{case}: {problem}")
    return dataset


def normalize_date_time(term):
    if not isinstance(term, Literal) or term.datatype not in (XSD.dateTime, XSD.dateTimeStamp):
        return term
    match = DATE_TIME.fullmatch(term)
    if not match or (match["zone"] is None and term.datatype == XSD.dateTimeStamp):
        return term
    hour, minute, second = int(match["hour"]), int(match["minute"]), int(match["second"])
    zone_minute = int(match["zone_minute"] or 0)
    offset = int(match["zone_hour"] or 0) * 60 + zone_minute
    if hour > 23 or minute > 59 or second > 59 or zone_minute > 59 or offset > 14 * 60:
        return term
    try:
        day = date(int(match["year"]), int(match["month"]), int(match["day"])).toordinal()
    except ValueError:
        return term
    sign = -1 if match["sign"] == "-" else 1
    day, seconds = divmod(day * 86400 + hour * 3600 + minute * 60 + second - sign * offset * 60,
                          86400)
    if not 1 <= day <= date.max.toordinal():
        return term
    fraction = (match["fraction"] or "").rstrip("0").rstrip(".")
    clock = f"T{seconds // 3600:02}:{seconds // 60 % 60:02}:{seconds % 60:02}{fraction}"
    return Literal(date.fromordinal(day).isoformat() + clock + ("Z" if match["zone"] else ""),
                   datatype=XSD.dateTime)


def expected_lines(case):
    read = jsonld_dataset(case) if case.suffix == ".jsonld" else rdf_dataset(case)
    dataset = {(s, p, normalize_date_time(o), g) for s, p, o, g in read}
    return nquad_lines(canonical(dataset), {})


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Write the quads that rdflib reads from each RDF and JSON-LD case as sorted "
                    "N-Quads: <cases>/<format>/<case>.<format> becomes "
                    "<expected>/<format>/<case>.nq. A valid xsd:dateTime or xsd:dateTimeStamp "
                    "literal is written as an xsd:dateTime with no trailing zeros in its "
                    "fraction of a second, in UTC and ending in Z when it has a time zone.")
    parser.add_argument("cases", nargs="?", type=Path, default=ROOT / "evals/cases/import")
    parser.add_argument("expected", nargs="?", type=Path, default=ROOT / "evals/expected/import")
    args = parser.parse_args(argv)
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    for folder in FORMATS:
        for case in sorted((args.cases / folder).glob(f"*.{folder}")):
            try:
                lines = expected_lines(case)
            except ValueError as error:
                print(f"error: {error}", file=sys.stderr)
                return 2
            out = args.expected / folder / f"{case.stem}.nq"
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text("".join(line + "\n" for line in lines), encoding="utf-8", newline="\n")
            print(f"{out}: {len(lines)} quads")
    return 0


if __name__ == "__main__":
    sys.exit(main())
