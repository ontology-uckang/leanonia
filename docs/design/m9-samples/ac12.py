from decimal import Decimal

BIN = ROOT / ".lake" / "build" / "bin"
QUERY_TABLE = re.compile(r"ac12_([a-z]+)_(\d+)\.csv$")
QUERY_LISTED = re.compile(r"\s+(\d+)\s+\S+\s+\S+\s+(pattern|path)\s")
CSV_NUMBER = re.compile(r"-?\d+(?:\.\d+)?$")
CSV_QUANTITY = re.compile(r"(-?\d+(?:\.\d+)?) (\S+)$")
CSV_DATE = re.compile(r"-?\d{4,}-\d{2}-\d{2}$")
MIN_QUERY_TABLES = 2


def binary(name):
    return BIN / (name + (".exe" if os.name == "nt" else ""))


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
    if not h.gate("G1").passed:
        return Result(False, "G1 failed")
    missing = [rel(binary(name)) for name in EXAMPLES if not binary(name).is_file()]
    if missing:
        return Result(False, f"{', '.join(missing)} missing after lake build")
    tables = {}
    for path in sorted(EXPECTED.glob("ac12_*.csv")):
        if m := QUERY_TABLE.match(path.name):
            tables.setdefault(m[1], []).append((m[2], path))
    problems = {}
    for name in EXAMPLES:
        cases = sorted(tables.get(name, []), key=lambda case: int(case[0]))
        problems[name] = query_listing_problems(binary(name), [number for number, _ in cases])
        for number, path in cases:
            problems[f"{name}_{number}"] = query_table_problems(binary(name), number, path)
    return case_summary(problems)
