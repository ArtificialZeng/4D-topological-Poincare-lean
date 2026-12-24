#!/usr/bin/env python3
"""Source changes needed to move the packaged proof from Lean/Mathlib 4.35.0 to 4.36.0. usage: port_4_36.py WORKSPACE"""
import re, sys, collections
from pathlib import Path
ws = Path(sys.argv[1]); cnt = collections.Counter(); forms = collections.Counter()
REN = {"continuousOn_finset_prod": "continuousOn_finsetProd", "continuousOn_finset_sum": "continuousOn_finsetSum",
       "continuous_finset_sum": "continuous_finsetSum"}
# ContDiffAt.hasStrict(F)DerivAt changed meaning; the one-argument form is now called ..._fderiv / ..._deriv
ONE = re.compile(r"\.hasStrict(F?)DerivAt(?=\s+(\(by [a-z_]+(?: \[[^\]]*\])?\)|one_ne_zero|two_ne_zero|\(ne_of_gt[^)]*\)|h1?n[a-z0-9_]*\b))")
HELP = "Submission.P4D.Port436"
for p in sorted((ws / "Submission").rglob("*.lean")):
    t = o = p.read_text("utf8")
    for a, b in REN.items():
        t, n = re.subn(r"(?<![\w'])" + a + r"(?![\w'])", b, t); cnt[a] += n
    def f(m):
        # two-argument calls (…  hf' hn) are not matched by ONE's argument forms unless hf' is itself such a term
        cnt["one-arg"] += 1; forms[m[2][:14]] += 1
        return ".hasStrictFDerivAt_fderiv" if m[1] else ".hasStrictDerivAt_deriv"
    t = ONE.sub(f, t)
    if "hasStrictFDerivAt_fderiv" in t or "hasStrictDerivAt_deriv" in t:
        if re.search(r"^module\b", t, re.M): print("MODULE FILE", p)
        i = re.search(r"^import ", t, re.M).start(); t = t[:i] + f"import {HELP}\n" + t[i:]; cnt["files with helper"] += 1
    if t != o: p.write_text(t, "utf8"); cnt["files changed"] += 1
(ws / "Submission/P4D/Port436.lean").write_text('''import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Names used by the 4.36.0 port: the `ContDiff` versions of the renamed `ContDiffAt` lemmas. -/

alias ContDiff.hasStrictFDerivAt_fderiv := ContDiff.hasStrictFDerivAt
alias ContDiff.hasStrictDerivAt_deriv := ContDiff.hasStrictDerivAt
''')
print(dict(cnt)); print(forms.most_common(20))
