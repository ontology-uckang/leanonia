README = ROOT / "README.md"
README_SECTIONS = ("Installation", "First use", "API", "Input formats", "SHACL export scope")
CONSUMER = ROOT / "evals" / "cases" / "consumer"
CONSUMER_EXE = ("lake", "exe", "lab")
COMMENTARY = ROOT / "docs" / "commentary"
SOURCE_QUOTE = re.compile(r"<!-- src: ([^#\s]+)(?:#(\S+))? -->")
ANCHOR = re.compile(r"\s*-- ANCHOR(_END)?: (\S+)\s*")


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
