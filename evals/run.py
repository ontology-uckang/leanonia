import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter, namedtuple
from dataclasses import asdict, dataclass, field
from datetime import datetime
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LAST = ROOT / "evals" / "last.json"
STATEMENTS = "evals/Statements.lean"
VENV_PYTHON = ROOT / "tools" / ".venv" / "Scripts" / "python.exe"
VENV_MISSING = ("tools/.venv is missing; run python -m venv tools/.venv, then "
                "tools/.venv/Scripts/python -m pip install -r tools/requirements.txt")
PLANT = ROOT / ".lake" / "build" / "bin" / ("plant.exe" if os.name == "nt" else "plant")
LIBRARY = ROOT / ".lake" / "build" / "bin" / ("library.exe" if os.name == "nt" else "library")
CAFFEINE = ROOT / ".lake" / "build" / "bin" / ("caffeine.exe" if os.name == "nt" else "caffeine")
BUDGET_SECONDS = 900
BUILD_TIMEOUT = BUDGET_SECONDS
STEP_TIMEOUT = 300
Q1_TARGET = 300
NO_TARGET = "대상 없음"

EXAMPLES = ("plant", "library", "caffeine")
EXPECTED = ROOT / "evals" / "expected"
COMPILE_FAIL = ROOT / "evals" / "cases" / "compile_fail"
COMPILE_FAIL_CASES = ("missing_class", "missing_property", "other_aspect_property")
INTERNAL_IMPORT = re.compile(r"\bimport\s+(?:(?:all|runtime)\s+)?(Leanonia\.\S+)")
SLOTS = ROOT / "evals" / "cases" / "slots"
SLOT_CASES = ("pending", "range", "required")
REPORT_ROWS = {
    "violation": ("violations", ("context", "entity", "rule")),
    "pending": ("pending", ("context", "entity", "void", "property")),
    "unknown": ("unknown", ("context", "iri", "usedAs")),
    "member": ("memberships", ("context", "entity", "class")),
}
NOT_A_REPORT = (ValueError, KeyError, TypeError, AttributeError)
SHOWN_PROBLEMS = 4

IMPORT_CASES = ROOT / "evals" / "cases" / "import"
IMPORT_FORMATS = {"nt": "*.nt", "nq": "*.nq", "ttl": "*.ttl", "trig": "*.trig",
                  "jsonld": "*.jsonld", "csvw": "*.csv"}
MIN_IMPORT_CASES = 2
RDF_COMPARE = "tools/rdf_compare.py"
REPORT_CASES = ROOT / "evals" / "cases" / "report"
REPORT_CASE_NAMES = ("clean", "pending", "violations")
TABLE_TITLE = re.compile(r"([a-z][a-z ]*): [\d,]+")
EDGE = ROOT / "evals" / "cases" / "edge"
EDGE_CASES = tuple(f"{number:02}" for number in range(1, 11))
EDGE_FIELDS = {"exit": 1, "error": 1, "violation": 3, "unknown": 3, "pending": 4, "member": 3}
CLASSIFY = ROOT / "evals" / "cases" / "classify"
CLASSIFY_CASES = ("acyclic", "mutual", "multiple")
ACTIONS = ROOT / "evals" / "cases" / "ac06"
ACTION_FIELDS = {"exit": 1, "step": 3, "rule": 3, "event": 6, "change": 6, "reason": 4}
BINDINGS = ROOT / "evals" / "cases" / "ac07"
BINDING_RULE = "binding(DefectCause ~ Hazard)"
EXECUTABLES = {"plant": PLANT, "library": LIBRARY, "caffeine": CAFFEINE}
SHACL_CASES = ROOT / "evals" / "cases" / "shacl"
SHACL_EXPECTED = SHACL_CASES / "expected.json"
SHACL_COMPARE = "tools/shacl_compare.py"
SHACL_FILES = ("examples/caffeine/caffeine.ttl", "examples/caffeine/caffeine.jsonld",
               "examples/caffeine/caffeine-invalid.ttl", "examples/library/library.ttl",
               "examples/library/library.jsonld", "examples/plant/line3.trig",
               "examples/plant/line3.jsonld")
README = ROOT / "README.md"
README_SECTIONS = ("Installation", "First use", "API", "Input formats", "SHACL export scope")
CONSUMER = ROOT / "evals" / "cases" / "consumer"
CONSUMER_EXE = ("lake", "exe", "lab")
COMMENTARY = ROOT / "docs" / "commentary"
SOURCE_QUOTE = re.compile(r"<!-- src: ([^#\s]+)(?:#(\S+))? -->")
ANCHOR = re.compile(r"\s*-- ANCHOR(_END)?: (\S+)\s*")

FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide)\b")
SOURCE_DIRS = (ROOT / "Leanonia", ROOT / "examples")
UNSCANNED = {ROOT / "docs", COMPILE_FAIL}

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PRINTED_AXIOMS = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
AC09_PARTS = (
    ("check soundness", ("ac09_check_sound", "ac09_check_complete", "ac09_check_settled")),
    ("classification", ("ac09_classify", "ac09_classified_fixpoint", "ac09_classified_least")),
    ("preservation", ("ac09_preservation", "ac09_preservation_rules", "ac09_local_check")),
    ("SHACL agreement", ("ac09_shacl_agreement",)),
)


@dataclass
class Result:
    passed: bool
    reason: str
    detail: list[str] = field(default_factory=list)


@dataclass
class Run:
    code: int | None
    stdout: str
    stderr: str
    seconds: float

    @property
    def text(self):
        return self.stdout + self.stderr


@dataclass
class EdgeRun:
    args: list[str]
    exit: int | None = None
    errors: list[str] = field(default_factory=list)
    rows: Counter = field(default_factory=Counter)


@dataclass
class ActionRun:
    args: list[str]
    exit: int | None = None
    rows: Counter = field(default_factory=Counter)
    rules: set = field(default_factory=set)


@dataclass
class BindingRun:
    args: list[str]
    rows: Counter = field(default_factory=Counter)


Gate = namedtuple("Gate", "name check")
Criterion = namedtuple("Criterion", "weight check")
Comparison = namedtuple("Comparison", "name command cwd data case")
Refusal = namedtuple("Refusal", "name command cwd exit rules")


def run(args, timeout, cwd=ROOT):
    start = time.perf_counter()
    try:
        proc = subprocess.Popen(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                encoding="utf-8", errors="replace")
    except FileNotFoundError:
        return Run(None, "", f"{args[0]} not found", 0.0)
    try:
        out, err = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        subprocess.run(["taskkill", "/T", "/F", "/PID", str(proc.pid)], capture_output=True)
        proc.communicate()
        return Run(None, "", f"timed out after {timeout} s", time.perf_counter() - start)
    return Run(proc.returncode, out, err, time.perf_counter() - start)


def describe(r):
    if r.code is None:
        return r.stderr
    lines = [line.strip() for line in r.text.splitlines() if line.strip()]
    errors = [line for line in lines if "error" in line.lower()]
    hint = errors[0] if errors else (lines[-1] if lines else "no output")
    return f"exit {r.code}: {hint[:160]}"


def rel(path):
    return path.relative_to(ROOT).as_posix()


class Harness:
    def __init__(self, full, tmp):
        self.full = full
        self.tmp = tmp
        self.gates = {}
        self.q1 = None

    def gate(self, gid):
        if gid not in self.gates:
            self.gates[gid] = GATES[gid].check(self)
        return self.gates[gid]


def gate_build(h):
    cleaned = False
    if h.full:
        clean = run(["lake", "clean"], STEP_TIMEOUT)
        cleaned = clean.code == 0 and not (ROOT / ".lake" / "build").exists()
    build = run(["lake", "build"], BUILD_TIMEOUT)
    if h.full:
        h.q1 = q1_metric(build, cleaned)
    if build.code != 0:
        return Result(False, f"lake build {describe(build)}")
    return Result(True, "lake build succeeded")


def q1_metric(build, cleaned):
    if build.code != 0 or not cleaned:
        reason = "lake build failed" if build.code != 0 else "lake clean did not remove .lake/build"
        return {"seconds": None, "target": Q1_TARGET, "achievement": 0.0, "reason": reason}
    seconds = round(build.seconds, 1)
    return {"seconds": seconds, "target": Q1_TARGET, "achievement": min(1.0, Q1_TARGET / seconds),
            "reason": "clean lake build"}


def scan_targets():
    found = {ROOT / "Leanonia.lean", ROOT / STATEMENTS}
    for folder, dirs, files in os.walk(ROOT):
        here = Path(folder)
        dirs[:] = [name for name in dirs if name != ".lake" and here / name not in UNSCANNED]
        source = any(here.is_relative_to(top) for top in SOURCE_DIRS)
        found.update(here / name for name in files
                     if name.endswith("Main.lean") or (source and name.endswith(".lean")))
    return sorted(path for path in found if path.is_file())


def gate_forbidden(h):
    targets = scan_targets()
    hits = [f"{rel(path)}:{number}: {word}"
            for path in targets
            for number, line in enumerate(
                path.read_text(encoding="utf-8", errors="replace").splitlines(), 1)
            for word in FORBIDDEN.findall(line)]
    if hits:
        return Result(False, f"{len(hits)} forbidden word hit(s)", hits)
    return Result(True, f"{len(targets)} files clean")


def gate_statements(h):
    if not (ROOT / STATEMENTS).is_file():
        return Result(True, NO_TARGET)
    if not h.gate("G1").passed:
        return Result(False, "G1 failed")
    r = run(["lake", "env", "lean", STATEMENTS], STEP_TIMEOUT)
    return Result(r.code == 0, f"{STATEMENTS} checks" if r.code == 0 else describe(r))


def gate_tools(h):
    if not VENV_PYTHON.is_file():
        return Result(False, VENV_MISSING)
    r = run([str(VENV_PYTHON), "-I", "-m", "pytest", "tools/tests"], STEP_TIMEOUT)
    if r.code == 5:
        return Result(True, NO_TARGET)
    return Result(r.code == 0, "pytest passed" if r.code == 0 else describe(r))


GATES = {
    "G1": Gate("build", gate_build),
    "G2": Gate("forbidden", gate_forbidden),
    "G3": Gate("statements", gate_statements),
    "G4": Gate("tools", gate_tools),
}
GATE_IDS = {gate.name: gid for gid, gate in GATES.items()}


def trimmed_lines(text):
    return [line.rstrip("\r ") for line in text.splitlines() if line.strip()]


def internal_imports():
    return [f"{rel(path)}:{number}: import {module}"
            for path in sorted((ROOT / "examples").rglob("*.lean"))
            for number, line in enumerate(
                path.read_text(encoding="utf-8", errors="replace").splitlines(), 1)
            for module in INTERNAL_IMPORT.findall(line)]


def ac_vocabulary(h):
    if not h.gate("G1").passed:
        return Result(False, "G1 failed")
    imports = internal_imports()
    detail = list(imports)
    expected_count = missing_count = 0
    for name in EXAMPLES:
        path = EXPECTED / f"ac01_{name}.txt"
        expected = trimmed_lines(path.read_text(encoding="utf-8")) if path.is_file() else []
        if not expected:
            detail.append(f"{name}: {rel(path)} is missing or empty")
            continue
        r = run(["lake", "exe", name, "vocab"], STEP_TIMEOUT)
        printed = set(trimmed_lines(r.stdout))
        missing = [line for line in expected if line not in printed]
        expected_count += len(expected)
        missing_count += len(missing)
        if missing:
            count = f"{len(missing)} of {len(expected)} expected lines missing"
            status = "" if r.code == 0 else f", {describe(r)}"
            detail.append(f"{name}: {count}{status}")
            detail += ["  " + line.replace("\t", "\\t") for line in missing[:3]]
    reason = (f"{missing_count} of {expected_count} expected vocabulary lines missing, "
              f"{len(imports)} internal imports")
    return Result(not detail, reason, detail)


def compile_fail_problem(case):
    source = case / "Case.lean"
    message = case / "expected.txt"
    expected = message.read_text(encoding="utf-8").strip() if message.is_file() else ""
    if not source.is_file() or not expected:
        return "Case.lean or expected.txt is missing or empty"
    r = run(["lake", "env", "lean", rel(source)], STEP_TIMEOUT)
    if r.code is None:
        return r.stderr
    if r.code == 0:
        return "compiled without errors"
    if expected not in r.text:
        return f"{describe(r)}; output lacks {expected}"
    return None


def ac_compile_fail(h):
    if not h.gate("G1").passed:
        return Result(False, "G1 failed")
    names = sorted({path.name for path in COMPILE_FAIL.glob("*") if path.is_dir()} |
                   set(COMPILE_FAIL_CASES))
    detail = [f"{name}: {problem}" for name in names
              if (problem := compile_fail_problem(COMPILE_FAIL / name))]
    if detail:
        return Result(False, f"{len(detail)} of {len(names)} cases did not fail as expected",
                      detail)
    return Result(True, f"{len(names)} cases fail with the expected message")


def expected_rows(expected):
    return expected["exit"], Counter((kind, *row) for kind in ("violation", "pending")
                                     for row in expected[REPORT_ROWS[kind][0]])


def printed_rows(stdout):
    report = json.loads(stdout)
    return Counter((kind, *(row[key] for key in keys))
                   for kind, (section, keys) in REPORT_ROWS.items()
                   for row in report.get(section, []))


def row_lines(label, rows):
    return [f"{label} {kind} {json.dumps(fields, ensure_ascii=False)}"
            for kind, *fields in sorted(rows.elements())]


def row_problems(expected, printed):
    return row_lines("missing", expected - printed) + row_lines("unexpected", printed - expected)


def case_lines(name, problems):
    lines = [f"{name}: {problems[0]}"] + ["  " + problem for problem in problems[1:SHOWN_PROBLEMS]]
    if len(problems) > SHOWN_PROBLEMS:
        lines.append(f"  and {len(problems) - SHOWN_PROBLEMS} more")
    return lines


def case_summary(problems):
    failed = {name: found for name, found in problems.items() if found}
    firsts = {found[0] for found in failed.values()}
    shared = f": {firsts.pop()}" if len(firsts) == 1 else ""
    reason = f"{len(problems) - len(failed)} of {len(problems)} cases match{shared}"
    return Result(not failed, reason,
                  [line for name, found in failed.items() for line in case_lines(name, found)])


def slot_case_problems(case):
    source = case / "Case.lean"
    answer = case / "expected.json"
    if not source.is_file() or not answer.is_file():
        return ["Case.lean or expected.json is missing"]
    try:
        code, rows = expected_rows(json.loads(answer.read_text(encoding="utf-8")))
    except NOT_A_REPORT as error:
        return [f"expected.json is not valid ({error!r})"]
    r = run(["lake", "env", "lean", "--run", rel(source), "check", "--json"], STEP_TIMEOUT)
    if r.code is None:
        return [r.stderr]
    if r.code == 2:
        return [f"no report, {describe(r)}"]
    try:
        printed = printed_rows(r.stdout)
    except NOT_A_REPORT as error:
        return [f"output is not a check report ({error!r}), {describe(r)}"]
    exit_problems = [] if r.code == code else [f"exit {r.code}, expected {code}"]
    return exit_problems + row_problems(rows, printed)


def ac_slots(h):
    if not h.gate("G1").passed:
        return Result(False, "G1 failed")
    names = sorted({path.name for path in SLOTS.glob("*") if path.is_dir()} | set(SLOT_CASES))
    summary = case_summary({name: slot_case_problems(SLOTS / name) for name in names})
    statements = h.gate("G3")
    reason = f"{summary.reason}, G3 {'passed' if statements.passed else 'failed'}"
    return Result(summary.passed and statements.passed, reason, summary.detail)


def plant_missing(h):
    if not h.gate("G1").passed:
        return "G1 failed"
    return None if PLANT.is_file() else f"{rel(PLANT)} is missing after lake build"


def run_plant(args, cwd=ROOT):
    return run([str(PLANT), *args], STEP_TIMEOUT, cwd)


def usage_problem(args, r):
    if r.code != 2 or not r.stderr.startswith("usage:"):
        return None
    known = f"<exe> {args[0]}" in r.stderr
    return (f"{args[0]} {'does not take these arguments' if known else 'is not a command'} "
            f"(usage printed, exit 2)")


def quad_problems(result):
    if result["status"] == "equal":
        return []
    if result["status"] != "different":
        return [result.get("error", result["status"])]
    return ([f"{len(result['missing'])} quads missing, {len(result['unexpected'])} unexpected"] +
            [f"missing {line}" for line in result["missing"]] +
            [f"unexpected {line}" for line in result["unexpected"]])


def compare_quads(h, pairs):
    report = h.tmp / "rdf_compare.json"
    files = [str(path) for _, expected, actual in pairs for path in (expected, actual)]
    r = run([str(VENV_PYTHON), "-I", RDF_COMPARE, "--report", str(report), *files], STEP_TIMEOUT)
    try:
        results = json.loads(report.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {name: [f"{RDF_COMPARE} wrote no report, {describe(r)}"] for name, _, _ in pairs}
    return {name: quad_problems(result) for (name, _, _), result in zip(pairs, results)}


def ac_import(h):
    missing = plant_missing(h) or (None if VENV_PYTHON.is_file() else VENV_MISSING)
    if missing:
        return Result(False, missing)
    cases = {fmt: sorted(path for path in (IMPORT_CASES / fmt).glob(pattern) if path.is_file())
             for fmt, pattern in IMPORT_FORMATS.items()}
    out = h.tmp / "quads"
    out.mkdir(exist_ok=True)
    problems, pairs = {}, []
    for fmt, paths in cases.items():
        for case in paths:
            name = f"{fmt}/{case.name}"
            expected = EXPECTED / "import" / fmt / f"{case.stem}.nq"
            options = case.with_suffix(".args")
            args = ["quads", rel(case)] + (
                options.read_text(encoding="utf-8").split() if options.is_file() else [])
            if not expected.is_file():
                problems[name] = [f"{rel(expected)} is missing"]
            elif (r := run_plant(args)).code != 0:
                problems[name] = [usage_problem(args, r) or describe(r)]
            else:
                actual = out / f"{fmt}-{case.stem}.nq"
                actual.write_text(r.stdout, encoding="utf-8", newline="\n")
                pairs.append((name, expected, actual))
    if pairs:
        problems.update(compare_quads(h, pairs))
    summary = case_summary(problems)
    formats = [f"{fmt} {sum(not problems[f'{fmt}/{path.name}'] for path in paths)} of {len(paths)}"
               if paths else f"{fmt} no cases yet" for fmt, paths in cases.items()]
    short = [fmt for fmt, paths in cases.items() if len(paths) < MIN_IMPORT_CASES]
    few = [f"{fmt} has {len(cases[fmt])} of the {MIN_IMPORT_CASES} cases it needs"
           for fmt in short if cases[fmt]]
    return Result(summary.passed and not short, f"{summary.reason}; {', '.join(formats)}",
                  few + summary.detail)


def printed_tables(text):
    lines = text.splitlines()
    return {match[1]: following.split() for line, following in zip(lines, lines[1:])
            if (match := TABLE_TITLE.fullmatch(line)) and following.startswith("  ")}


def report_case_problems(case):
    answer = EXPECTED / "report" / f"{case.stem}.json"
    try:
        expected = json.loads(answer.read_text(encoding="utf-8"))
        code, rows = expected_rows(expected)
        tables = expected["tables"]
    except (OSError, *NOT_A_REPORT) as error:
        return [f"{rel(answer)} is missing or not valid ({error!r})"]
    runs = [(args, run_plant(args, case.parent))
            for args in (["check", case.name], ["check", case.name, "--json"])]
    usage = [problem for args, r in runs if (problem := usage_problem(args, r))]
    if usage:
        return usage[:1]
    problems = [f"`{' '.join(args)}` exit {r.code}, expected {code}"
                for args, r in runs if r.code != code]
    shown = printed_tables(runs[0][1].stdout)
    if shown != tables:
        problems.append(f"tables {json.dumps(shown)}, expected {json.dumps(tables)}")
    json_run = runs[1][1]
    try:
        printed = printed_rows(json_run.stdout)
    except NOT_A_REPORT as error:
        return problems + [f"--json output is not a check report ({error!r}), {describe(json_run)}"]
    return problems + row_problems(rows, printed)


def ac_report(h):
    missing = plant_missing(h)
    if missing:
        return Result(False, missing)
    cases = {path.stem: path for path in sorted(REPORT_CASES.glob("*")) if path.is_file()}
    return case_summary({name: report_case_problems(cases[name]) if name in cases else
                         ["no case file"] for name in sorted(set(cases) | set(REPORT_CASE_NAMES))})


def edge_runs(text):
    runs = []
    for number, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        kind, *fields = line.split("\t")
        if kind == "run" and len(fields) == 1:
            runs.append(EdgeRun(fields[0].split()))
        elif not runs or EDGE_FIELDS.get(kind) != len(fields):
            raise ValueError(f"line {number} is not a run or an item of a run: {line!r}")
        elif kind == "exit":
            runs[-1].exit = int(fields[0])
        elif kind == "error":
            runs[-1].errors.append(fields[0])
        else:
            runs[-1].rows[(kind, *fields)] += 1
    if not runs or any(spec.exit is None for spec in runs):
        raise ValueError("every run needs an exit line")
    return runs


def edge_run_problems(case, spec, command=(str(PLANT),)):
    args = spec.args + ([] if spec.errors else ["--json"])
    r = run([*command, *args], STEP_TIMEOUT, case)
    usage = usage_problem(args, r)
    if usage:
        return [usage]
    shown = f"`{' '.join(args)}`"
    problems = [] if r.code == spec.exit else [f"{shown} exit {r.code}, expected {spec.exit}"]
    if spec.errors:
        problems += [f"{shown} stderr lacks {error}:" for error in spec.errors
                     if f"{error}:" not in r.stderr]
        if "violations" in r.stdout:
            problems.append(f"{shown} printed a violation list")
        return problems
    try:
        printed = printed_rows(r.stdout)
    except NOT_A_REPORT as error:
        return problems + [f"{shown} output is not a check report ({error!r}), {describe(r)}"]
    return problems + [f"{shown} {problem}" for problem in row_problems(spec.rows, printed)]


def edge_case_problems(case, command=(str(PLANT),)):
    try:
        runs = edge_runs((case / "expected.txt").read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        return [f"expected.txt is missing or not valid ({error})"]
    problems = [problem for spec in runs for problem in edge_run_problems(case, spec, command)]
    return list(dict.fromkeys(problems))


def ac_edge(h):
    missing = plant_missing(h)
    if missing:
        return Result(False, missing)
    absent = [name for name in EDGE_CASES if not (EDGE / name).is_dir()]
    summary = case_summary({name: edge_case_problems(EDGE / name)
                            for name in EDGE_CASES if name not in absent})
    reason = summary.reason + (f"; {', '.join(absent)} no case yet" if absent else "")
    return Result(summary.passed and not absent, reason, summary.detail)


def ac_classify(h):
    missing = plant_missing(h)
    if missing:
        return Result(False, missing)
    absent = [name for name in CLASSIFY_CASES if not (CLASSIFY / name).is_dir()]
    summary = case_summary({name: edge_case_problems(CLASSIFY / name)
                            for name in CLASSIFY_CASES if name not in absent})
    reason = summary.reason + (f"; {', '.join(absent)} no case yet" if absent else "")
    return Result(summary.passed and not absent, reason, summary.detail)


def printed_axioms(text):
    return {name: [axiom.strip() for axiom in listed.split(",") if axiom.strip()]
            for name, listed in PRINTED_AXIOMS.findall(text)}


def axiom_problem(printed, name):
    axioms = printed.get(f"Statements.{name}")
    if axioms is None:
        return f"{name}: no #print axioms output"
    extra = [axiom for axiom in axioms if axiom not in STANDARD_AXIOMS]
    return f"{name}: depends on {', '.join(extra)}" if extra else None


def ac_axioms(h):
    if not h.gate("G1").passed:
        return Result(False, "G1 failed")
    forbidden = h.gate("G2")
    source = ROOT / STATEMENTS
    if not source.is_file():
        return Result(False, f"{STATEMENTS} is missing")
    copy = h.tmp / source.name
    copy.write_text(source.read_text(encoding="utf-8") + "\n" + "".join(
        f"#print axioms Statements.{name}\n" for _, names in AC09_PARTS for name in names),
        encoding="utf-8")
    r = run(["lake", "env", "lean", str(copy)], STEP_TIMEOUT)
    printed = printed_axioms(r.text)
    detail = [] if r.code == 0 else [f"copy of {STATEMENTS}: {describe(r)}"]
    proven = 0
    for number, (title, names) in enumerate(AC09_PARTS, 1):
        problems = [problem for name in names if (problem := axiom_problem(printed, name))]
        if not names:
            detail.append(f"part {number} {title}: no theorem yet")
        elif problems:
            detail.append(f"part {number} {title}: {len(problems)} of {len(names)} theorems fail")
            detail += ["  " + problem for problem in problems]
        else:
            proven += 1
    reason = (f"{proven} of {len(AC09_PARTS)} parts use standard axioms only, "
              f"copy {'compiles' if r.code == 0 else 'does not compile'}, "
              f"G2 {'passed' if forbidden.passed else 'failed'}")
    return Result(r.code == 0 and forbidden.passed and proven == len(AC09_PARTS), reason, detail)


def library_missing(h):
    if not h.gate("G1").passed:
        return "G1 failed"
    return None if LIBRARY.is_file() else f"{rel(LIBRARY)} is missing after lake build"


def action_runs(text):
    runs = []
    for number, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        kind, *fields = line.split("\t")
        if kind == "run" and len(fields) == 1 and (args := fields[0].split()):
            if args in [spec.args for spec in runs]:
                raise ValueError(f"line {number} repeats an earlier run: {line!r}")
            runs.append(ActionRun(args))
        elif not runs or ACTION_FIELDS.get(kind) != len(fields):
            raise ValueError(f"line {number} is not a run or an item of a run: {line!r}")
        elif kind == "exit":
            runs[-1].exit = int(fields[0])
        elif kind == "rule":
            runs[-1].rules.add((kind, *fields))
        else:
            runs[-1].rows[(kind, *fields)] += 1
    if not runs or any(spec.exit is None for spec in runs):
        raise ValueError("every run needs an exit line")
    return runs


def joined(cells):
    return ", ".join(cells) or "-"


def printed_actions(stdout):
    rows, rules = Counter(), set()
    for number, step in enumerate(json.loads(stdout)["steps"], 1):
        n = str(number)
        rows[("step", n, step["step"], step["result"])] += 1
        rules.update(("rule", n, rule["context"], rule["rule"]) for rule in step["rules"])
        rows.update(("event", n, event["event"], event["status"],
                     joined(f"{fill['void']}={fill['value']}" for fill in event["fills"]),
                     joined(event["begins"]), joined(event["ends"])) for event in step["events"])
        rows.update(("change", n, change["context"], change["entity"], change["property"],
                     joined(change["before"]), joined(change["after"]))
                    for change in step["changes"])
        rows.update(("reason", n, reason["context"], reason["entity"], reason["rule"])
                    for reason in step["reasons"])
    return rows, rules


def action_problems(spec, r):
    printed_usage = r.stderr[r.stderr.find("usage:"):] if "usage:" in r.stderr else ""
    usage = usage_problem(spec.args, Run(r.code, r.stdout, printed_usage, r.seconds))
    if usage:
        return [usage]
    problems = [] if r.code == spec.exit else [f"exit {r.code}, expected {spec.exit}"]
    try:
        rows, rules = printed_actions(r.stdout)
    except NOT_A_REPORT as error:
        return problems + [f"output is not a run report ({error!r}), {describe(r)}"]
    return (problems + row_problems(spec.rows, rows) +
            row_lines("missing", Counter(spec.rules - rules)))


def statement_problems(h, name):
    source = ROOT / STATEMENTS
    if not source.is_file():
        return [f"{STATEMENTS} is missing"]
    copy = h.tmp / f"{name}_{source.name}"
    copy.write_text(source.read_text(encoding="utf-8") + f"\n#print axioms Statements.{name}\n",
                    encoding="utf-8")
    r = run(["lake", "env", "lean", str(copy)], STEP_TIMEOUT)
    problem = axiom_problem(printed_axioms(r.text), name)
    return ([] if r.code == 0 else [f"copy of {STATEMENTS}: {describe(r)}"]) + (
        [problem] if problem else [])


def ac_actions(h):
    missing = library_missing(h)
    if missing:
        return Result(False, missing)
    try:
        runs = action_runs((ACTIONS / "expected.txt").read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        return Result(False, f"{rel(ACTIONS)}/expected.txt is missing or not valid ({error})")
    summary = case_summary({
        f"`{' '.join(spec.args)}`": action_problems(
            spec, run([str(LIBRARY), *spec.args, "--json"], STEP_TIMEOUT, ACTIONS))
        for spec in runs})
    statement = statement_problems(h, "ac06_prefix")
    shown = "fails the axioms check" if statement else "uses standard axioms only"
    return Result(summary.passed and not statement, f"{summary.reason}; ac06_prefix {shown}",
                  summary.detail + statement)


def binding_runs(text):
    runs = []
    for number, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        kind, *fields = line.split("\t")
        if kind == "run" and len(fields) == 1 and (args := fields[0].split()):
            if args in [spec.args for spec in runs]:
                raise ValueError(f"line {number} repeats an earlier run: {line!r}")
            runs.append(BindingRun(args))
        elif kind == "violation" and len(fields) == 3 and runs:
            runs[-1].rows[(kind, *fields)] += 1
        else:
            raise ValueError(f"line {number} is not a run or a violation of a run: {line!r}")
    if not runs:
        raise ValueError("no run line")
    return runs


def binding_problems(spec, r):
    usage = usage_problem(spec.args, r)
    if usage:
        return [usage]
    problems = [] if r.code in (0, 1) else [f"exit {r.code}, expected 0 or 1"]
    try:
        printed = printed_rows(r.stdout)
    except NOT_A_REPORT as error:
        return problems + [f"output is not a check report ({error!r}), {describe(r)}"]
    rows = Counter(row for row in printed.elements()
                   if row[0] == "violation" and row[3] == BINDING_RULE)
    return problems + row_problems(spec.rows, rows)


def ac_bindings(h):
    missing = plant_missing(h)
    if missing:
        return Result(False, missing)
    try:
        runs = binding_runs((BINDINGS / "expected.txt").read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        return Result(False, f"{rel(BINDINGS)}/expected.txt is missing or not valid ({error})")
    summary = case_summary({
        f"`{' '.join(spec.args)}`": binding_problems(
            spec, run_plant([*spec.args, "--json"], BINDINGS))
        for spec in runs})
    statement = statement_problems(h, "ac07_activation")
    shown = "fails the axioms check" if statement else "uses standard axioms only"
    return Result(summary.passed and not statement, f"{summary.reason}; ac07_activation {shown}",
                  summary.detail + statement)


def examples_missing(h):
    if not h.gate("G1").passed:
        return "G1 failed"
    return next((f"{rel(path)} is missing after lake build"
                 for path in EXECUTABLES.values() if not path.is_file()), None)


def shacl_runs(cases):
    comparisons = [Comparison(f"{name} on its Lean data", [str(EXECUTABLES[name])], ROOT, [], None)
                   for name in EXAMPLES]
    comparisons += [Comparison(file, [str(EXECUTABLES[Path(file).parent.name])], ROOT, [file], None)
                    for file in SHACL_FILES]
    refusals = []
    for name, case in cases.items():
        program, *rest = case["run"].split()
        if program == "Cases.lean":
            command, cwd = ["lake", "env", "lean", "--run", rel(SHACL_CASES / program), *rest], ROOT
        else:
            command, cwd = [str(EXECUTABLES[program]), *rest], SHACL_CASES
        if "exit" in case:
            refusals.append(Refusal(f"case {name}", command, cwd, case["exit"], list(case["why"])))
        else:
            data = (SHACL_CASES / case["data"]).relative_to(cwd).as_posix()
            comparisons.append(Comparison(f"case {name}", command, cwd, [data], name))
    return comparisons, refusals


def printed_usage_problem(args, r):
    printed = r.stderr[r.stderr.find("usage:"):] if "usage:" in r.stderr else ""
    return usage_problem(args, Run(r.code, r.stdout, printed, r.seconds))


def differing_rows(differences):
    return [f"only in {side}: {json.dumps(row, ensure_ascii=False)}"
            for name, diff in differences.items()
            for side, rows in ((name, diff["missing"]), (f"pySHACL, not {name}", diff["extra"]))
            for row in rows]


def comparison_problems(h, spec):
    work = Path(tempfile.mkdtemp(prefix="shacl-", dir=h.tmp))
    out, check, report = work / "out", work / "check.json", work / "report.json"
    out.mkdir()
    export = ["shacl", str(out), "--view", *spec.data]
    r = run([*spec.command, *export], STEP_TIMEOUT, spec.cwd)
    if r.code != 0:
        return [printed_usage_problem(export, r) or f"shacl {describe(r)}"], None
    checked = ["check", *spec.data, "--json"]
    r = run([*spec.command, *checked], STEP_TIMEOUT, spec.cwd)
    if r.code not in (0, 1):
        return [printed_usage_problem(checked, r) or f"check {describe(r)}"], None
    check.write_text(r.stdout, encoding="utf-8")
    expected = ["--expected", rel(SHACL_EXPECTED), "--case", spec.case] if spec.case else []
    r = run([str(VENV_PYTHON), "-I", SHACL_COMPARE, str(out), "--check", str(check),
             "--report", str(report), *expected], STEP_TIMEOUT)
    try:
        result = json.loads(report.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return [f"{SHACL_COMPARE} wrote no report, {describe(r)}"], None
    if r.code == 0:
        return [], len(result["rows"]["pyshacl"])
    if r.code == 1:
        return differing_rows(result["differences"]), None
    return [result.get("error", describe(r))], None


def refusal_problems(h, spec):
    out = Path(tempfile.mkdtemp(prefix="shacl-", dir=h.tmp))
    r = run([*spec.command, "shacl", str(out)], STEP_TIMEOUT, spec.cwd)
    problems = [] if r.code == spec.exit else [f"shacl {describe(r)}, expected exit {spec.exit}"]
    written = sorted(path.name for path in out.iterdir())
    if written:
        problems.append(f"shacl wrote {', '.join(written)}")
    return problems + [f"stderr lacks rule {rule}:" for rule in spec.rules
                       if f"rule {rule}:" not in r.stderr]


def ac_shacl(h):
    missing = examples_missing(h) or (None if VENV_PYTHON.is_file() else VENV_MISSING)
    if missing:
        return Result(False, missing)
    try:
        comparisons, refusals = shacl_runs(json.loads(SHACL_EXPECTED.read_text(encoding="utf-8")))
    except (OSError, *NOT_A_REPORT) as error:
        return Result(False, f"{rel(SHACL_EXPECTED)} is missing or not valid ({error!r})")
    problems, found = {}, []
    for spec in comparisons:
        problems[spec.name], rows = comparison_problems(h, spec)
        if rows is not None:
            found.append(rows)
    problems.update({spec.name: refusal_problems(h, spec) for spec in refusals})
    summary = case_summary(problems)
    violated = sum(1 for rows in found if rows)
    clean = len(found) - violated
    reason = f"{summary.reason}; passing runs: {violated} with violations, {clean} without"
    return Result(summary.passed and violated > 0 and clean > 0, reason, summary.detail)


QUERY_TABLE = re.compile(r"ac12_([a-z]+)_(\d+)\.csv$")
QUERY_LISTED = re.compile(r"\s+(\d+)\s+\S+\s+\S+\s+(pattern|path)\s")
CSV_NUMBER = re.compile(r"-?\d+(?:\.\d+)?$")
CSV_QUANTITY = re.compile(r"(-?\d+(?:\.\d+)?) (\S+)$")
CSV_DATE = re.compile(r"-?\d{4,}-\d{2}-\d{2}$")
MIN_QUERY_TABLES = 2


def read_csv(text):
    records, record, i, n = [], [], 0, len(text)
    if not text:
        return records
    while True:
        if i < n and text[i] == '"':
            j, chars = i + 1, []
            while True:
                if j >= n:
                    raise ValueError("unterminated quoted cell")
                if text[j] == '"':
                    if text[j + 1:j + 2] == '"':
                        chars.append('"')
                        j += 2
                        continue
                    break
                chars.append(text[j])
                j += 1
            k = j + 1
            while k < n and text[k] not in ",\r\n":
                k += 1
            record.append((True, "".join(chars), text[j + 1:k]))
        else:
            k = i
            while k < n and text[k] not in ",\r\n":
                k += 1
            record.append((False, text[i:k], ""))
        if k < n and text[k] == ",":
            i = k + 1
            continue
        records.append(record)
        record = []
        k += 2 if text[k:k + 2] == "\r\n" else 1
        if k >= n:
            return records
        i = k


def csv_value(cell):
    quoted, text, suffix = cell
    if quoted:
        return ("label", text, suffix)
    if text in ("true", "false"):
        return ("boolean", text)
    if CSV_DATE.match(text):
        return ("date", text)
    if CSV_NUMBER.match(text):
        return ("number", Decimal(text))
    if m := CSV_QUANTITY.match(text):
        return ("quantity", Decimal(m[1]), m[2])
    return ("iri", text)


def csv_shown(row):
    def one(value):
        if value[0] == "label":
            return '"' + value[1].replace('"', '""') + '"' + value[2]
        return " ".join(str(part) for part in value[1:])
    return ",".join(one(value) for value in row)


def query_table(text):
    records = read_csv(text)
    if not records:
        raise ValueError("no header")
    header = [cell[1] for cell in records[0]]
    return header, Counter(tuple(csv_value(cell) for cell in record) for record in records[1:])


def query_listing_problems(exe, numbers):
    r = run([str(exe), "query"], STEP_TIMEOUT)
    usage = usage_problem(["query"], r)
    if usage:
        return [usage]
    if r.code != 0:
        return [f"query {describe(r)}"]
    kinds = {m[1]: m[2] for line in r.stdout.splitlines() if (m := QUERY_LISTED.match(line))}
    problems = [] if len(numbers) >= MIN_QUERY_TABLES else [
        f"{len(numbers)} expected tables, at least {MIN_QUERY_TABLES} needed"]
    problems += [f"query {number} is not listed" for number in numbers if number not in kinds]
    found = {kinds.get(number) for number in numbers}
    problems += [f"no {kind} query has an expected table" for kind in ("pattern", "path")
                 if kind not in found]
    return problems


def query_table_problems(exe, number, path):
    try:
        header, rows = query_table(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        return [f"{rel(path)} is not a query table ({error})"]
    r = run([str(exe), "query", number], STEP_TIMEOUT)
    usage = usage_problem(["query", number], r)
    if usage:
        return [usage]
    if r.code != 0:
        return [f"query {number} {describe(r)}"]
    try:
        printed_header, printed = query_table(r.stdout)
    except ValueError as error:
        return [f"query {number} printed no table ({error})"]
    problems = [] if printed_header == header else [
        f"columns {','.join(printed_header)}, expected {','.join(header)}"]
    problems += [f"missing {csv_shown(row)}" for row in sorted((rows - printed).elements(),
                                                                 key=csv_shown)]
    problems += [f"unexpected {csv_shown(row)}" for row in sorted((printed - rows).elements(),
                                                                    key=csv_shown)]
    return problems


def ac_queries(h):
    missing = examples_missing(h)
    if missing:
        return Result(False, missing)
    tables = {}
    for path in sorted(EXPECTED.glob("ac12_*.csv")):
        if m := QUERY_TABLE.match(path.name):
            tables.setdefault(m[1], []).append((m[2], path))
    problems = {}
    for name in EXAMPLES:
        cases = sorted(tables.get(name, []), key=lambda case: int(case[0]))
        problems[name] = query_listing_problems(EXECUTABLES[name], [number for number, _ in cases])
        for number, path in cases:
            problems[f"{name}_{number}"] = query_table_problems(EXECUTABLES[name], number, path)
    return case_summary(problems)


def anchor_regions(text):
    regions, started, problems = {}, {}, []
    for number, line in enumerate(text.splitlines(), 1):
        match = ANCHOR.fullmatch(line)
        if match is None:
            for name in started:
                regions[name].append(line.rstrip())
        elif match[1]:
            if started.pop(match[2], None) is None:
                problems.append(f"line {number}: ANCHOR_END {match[2]} has no ANCHOR before it")
        elif match[2] in regions:
            problems.append(f"line {number}: ANCHOR {match[2]} appears twice")
        else:
            started[match[2]] = number
            regions[match[2]] = []
    problems += [f"line {number}: ANCHOR {name} has no ANCHOR_END"
                 for name, number in started.items()]
    return regions, problems


def source_quotes(text):
    lines = text.splitlines()
    for number, line in enumerate(lines):
        match = SOURCE_QUOTE.fullmatch(line.strip())
        if match is None:
            continue
        fence = number + 1
        end = next((i for i in range(fence + 1, len(lines)) if lines[i].startswith("```")), None)
        if fence < len(lines) and lines[fence].startswith("```") and end is not None:
            yield number + 1, match[1], match[2], [row.rstrip() for row in lines[fence + 1:end]]
        else:
            yield number + 1, match[1], match[2], None


def quoted_lines(path, anchor, anchors):
    if path not in anchors:
        text = path.read_text(encoding="utf-8")
        anchors[path] = (text, *anchor_regions(text))
    text, regions, unbalanced = anchors[path]
    if anchor is None:
        return [line.rstrip() for line in text.splitlines()], []
    if anchor not in regions:
        return None, unbalanced + [f"no ANCHOR {anchor}"]
    return regions[anchor], unbalanced


def first_difference(source, quote):
    number = next(i for i in range(max(len(source), len(quote)))
                  if source[i:i + 1] != quote[i:i + 1])
    shown = [lines[number] if number < len(lines) else "(end)" for lines in (source, quote)]
    return f"quote line {number + 1} is {shown[1]!r}, source has {shown[0]!r}"


def quote_problems(document, anchors):
    problems = []
    for number, name, anchor, block in source_quotes(document.read_text(encoding="utf-8")):
        where = f"line {number} {name}{'#' + anchor if anchor else ''}"
        source = ROOT / name
        if block is None:
            problems.append(f"{where}: no fenced code block right after the src line")
        elif not source.is_file():
            problems.append(f"{where}: {name} is missing")
        else:
            lines, found = quoted_lines(source, anchor, anchors)
            problems += [f"{where}: {problem}" for problem in found]
            if lines is not None and lines != block:
                problems.append(f"{where}: {first_difference(lines, block)}")
    return problems


def readme_problems(anchors):
    if not README.is_file():
        return [f"{rel(README)} is missing"]
    lines = {line.rstrip() for line in README.read_text(encoding="utf-8").splitlines()}
    return ([f"no section heading ## {title}" for title in README_SECTIONS
             if f"## {title}" not in lines] + quote_problems(README, anchors))


def consumer_problems():
    if not (CONSUMER / "lakefile.toml").is_file():
        return [f"{rel(CONSUMER)}/lakefile.toml is missing"]
    build = run(["lake", "build"], STEP_TIMEOUT, CONSUMER)
    if build.code != 0:
        return [f"lake build {describe(build)}"]
    return edge_case_problems(CONSUMER, CONSUMER_EXE)


def ac_documents(h):
    if not h.gate("G1").passed:
        return Result(False, "G1 failed")
    anchors = {}
    documents = sorted(COMMENTARY.glob("*.md")) if COMMENTARY.is_dir() else []
    quotes = sum(1 for document in documents
                 for _ in source_quotes(document.read_text(encoding="utf-8")))
    problems = {"README": readme_problems(anchors), "consumer": consumer_problems(),
                "commentary": [] if quotes else [f"{rel(COMMENTARY)} has no quoted code block"]}
    problems.update({rel(document): quote_problems(document, anchors) for document in documents})
    summary = case_summary(problems)
    return Result(summary.passed, f"{summary.reason}; {len(documents)} commentary files, "
                  f"{quotes} quotes", summary.detail)


ACS = {
    "ac-01": Criterion(3, ac_vocabulary),
    "ac-02": Criterion(3, ac_compile_fail),
    "ac-03": Criterion(3, ac_import),
    "ac-04": Criterion(3, ac_report),
    "ac-05": Criterion(3, ac_slots),
    "ac-06": Criterion(3, ac_actions),
    "ac-07": Criterion(3, ac_bindings),
    "ac-08": Criterion(3, ac_shacl),
    "ac-09": Criterion(3, ac_axioms),
    "ac-10": Criterion(2, ac_edge),
    "ac-11": Criterion(2, ac_classify),
    "ac-12": Criterion(2, ac_queries),
    "ac-13": Criterion(2, ac_documents),
}
TOTAL_WEIGHT = sum(criterion.weight for criterion in ACS.values())


def show(label, result):
    print(f"{label:<15} {'pass' if result.passed else 'FAIL'}  {result.reason}")
    for line in result.detail:
        print(f"{'':22}{line}")


def show_gates(h):
    for gid, gate in GATES.items():
        if gid in h.gates:
            show(f"{gid} {gate.name}", h.gates[gid])


def show_criteria(results):
    for aid, result in results.items():
        show(f"{aid} weight {ACS[aid].weight}", result)


def q1_text(q1):
    if q1["seconds"] is None:
        measured = f"not measured ({q1['reason']})"
    else:
        measured = f"{q1['seconds']:.1f} s"
    return f"{measured}, target {q1['target']} s, achievement {q1['achievement']:.2f}"


def head_commit():
    r = run(["git", "rev-parse", "HEAD"], STEP_TIMEOUT)
    return r.stdout.strip() if r.code == 0 else None


def write_last(h, data):
    temporary = h.tmp / LAST.name
    temporary.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    os.replace(temporary, LAST)


def full_run(h, start):
    for gid in GATES:
        h.gate(gid)
    results = {aid: criterion.check(h) for aid, criterion in ACS.items()}
    passed = sum(ACS[aid].weight for aid, result in results.items() if result.passed)
    achievement = h.q1["achievement"]
    score = round(70 * passed / TOTAL_WEIGHT + 30 * achievement, 2)
    commit = head_commit()
    elapsed = round(time.perf_counter() - start, 1)
    write_last(h, {
        "gates": {gid: {"name": GATES[gid].name, **asdict(result)}
                  for gid, result in h.gates.items()},
        "ac": {aid: {"weight": ACS[aid].weight, **asdict(result)}
               for aid, result in results.items()},
        "metrics": {"Q1": h.q1},
        "score": score,
        "commit": commit,
        "elapsed_seconds": elapsed,
        "timestamp": datetime.now().astimezone().isoformat(timespec="seconds"),
    })
    show_gates(h)
    show_criteria(results)
    print(f"{'Q1':<15} {q1_text(h.q1)}")
    print(f"{'score':<15} {score:.2f} = 70 x {passed}/{TOTAL_WEIGHT} + 30 x {achievement:.2f}")
    print(f"{'elapsed':<15} {elapsed:.1f} s, wrote {rel(LAST)}")
    if elapsed > BUDGET_SECONDS:
        print(f"warning: the evaluation took {elapsed:.1f} s, over the {BUDGET_SECONDS} s budget")
    return 0 if all(result.passed for result in h.gates.values()) else 1


def only_run(h, wanted):
    h.gate("G1")
    results = {aid: criterion.check(h) for aid, criterion in ACS.items() if aid in wanted}
    show_gates(h)
    show_criteria(results)
    return 0 if all(result.passed for result in results.values()) else 1


def gate_run(h, gid):
    result = h.gate(gid)
    show_gates(h)
    return 0 if result.passed else 1


def main():
    parser = argparse.ArgumentParser(description="Evaluation harness for evals/EVAL.md")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--only", action="append", type=str.lower, choices=list(ACS), metavar="AC",
                      help="run this acceptance criterion after an incremental lake build; "
                           "repeat the option for more")
    mode.add_argument("--gate", choices=list(GATE_IDS), help="run this gate alone")
    args = parser.parse_args()
    start = time.perf_counter()
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        h = Harness(full=not (args.only or args.gate), tmp=Path(tmp))
        if args.gate:
            return gate_run(h, GATE_IDS[args.gate])
        if args.only:
            return only_run(h, set(args.only))
        return full_run(h, start)


if __name__ == "__main__":
    sys.exit(main())
