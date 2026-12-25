"""From a --progress=1 log: which declarations finish long after those before them in the file?"""
import re, sys
rows = [(int(m[1]), m[3], float(m[4])) for l in open(sys.argv[1], errors="replace") if (m := re.search(r": check (\d+)/(\d+) (.*) t=([\d.]+)s", l))]
print(len(rows), "check lines"); 
if rows:
    print("first", rows[:2], "last", rows[-2:]); gaps = sorted(((b[2] - a[2], b[1], b[0]) for a, b in zip(rows, rows[1:])), reverse=True)
    print("longest pauses between two finished checks:"); [print(f"  {g:8.1f}s before {i} {n}") for g, n, i in gaps[:80]]
