import os
import statistics
import subprocess
import sys
import time
from pathlib import Path

QUERIES = {"plant": 4, "library": 3, "caffeine": 2}


def wall(args, cwd):
    start = time.perf_counter()
    proc = subprocess.run(args, capture_output=True, cwd=cwd)
    elapsed = time.perf_counter() - start
    return elapsed, proc.returncode, proc.stdout.count(b"\n") - 1


def main():
    root = Path(sys.argv[1])
    runs = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    suffix = ".exe" if os.name == "nt" else ""
    for example, count in QUERIES.items():
        exe = str(root / ".lake" / "build" / "bin" / f"{example}{suffix}")
        cases = [("vocab", [exe, "vocab"]), ("query", [exe, "query"])] + [
            (f"query {n}", [exe, "query", str(n)]) for n in range(1, count + 1)]
        times = {label: [] for label, _ in cases}
        rows = {}
        for _ in range(runs):
            for label, args in cases:
                t, code, lines = wall(args, root)
                if code != 0:
                    raise SystemExit(f"{' '.join(args)} exit {code}")
                times[label].append(t * 1000)
                rows[label] = lines
        for label, _ in cases:
            ts = sorted(times[label])
            extra = f", {rows[label]} rows" if label.startswith("query ") else ""
            print(f"{example} {label}: median {statistics.median(ts):.1f} ms, "
                  f"range {ts[0]:.1f}..{ts[-1]:.1f} ms, {runs} runs{extra}")


if __name__ == "__main__":
    main()
