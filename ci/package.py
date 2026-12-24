#!/usr/bin/env python3
"""Repackage the poincare4d_modern proof closure as a LeanEval workspace.

usage: package.py REPO_ROOT OUT_DIR {4.35.0|4.36.0}

* every module M becomes Submission.P4D.M (LeanEval only reads Submission.lean and Submission/**)
* imports are rewritten in file headers only
* the per-library compiler options used by verify_poincare4d.sh become set_option lines
No proof text is changed.
"""
import json, re, shutil, sys
from pathlib import Path

repo, out, ver = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3]
MATHLIB = {"4.35.0": "56a005855ea17e0b0958f73ec801ae140b0a1679",
           "4.36.0": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"}[ver]
src = repo / "poincare4d_modern"
PRE = "Submission.P4D."
ents = [l.split("\t")[:2] for l in (src / "coord_lead/W2/ROOT_BUILD_ORDER.txt").read_text("utf8").splitlines()
        if l.strip() and not l.startswith("#")]
mods = {m for m, _ in ents}
IMP = re.compile(r"((?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?)([^\s]+)")

def header(t):
    """(end of header, import matches), skipping ordinary comments"""
    i = end = 0; imps = []
    while True:
        m = re.compile(r"\s+").match(t, i)
        if m: i = m.end()
        if t.startswith("/-", i) and not t.startswith(("/-!", "/--"), i):
            d, j = 1, i + 2
            while d:
                a, b = t.find("/-", j), t.find("-/", j)
                if b < 0: raise SystemExit("unterminated comment")
                if 0 <= a < b: d, j = d + 1, a + 2
                else: d, j = d - 1, b + 2
            i = j; continue
        if t.startswith("--", i):
            j = t.find("\n", i); i = len(t) if j < 0 else j; continue
        m = re.compile(r"(module|prelude)(?=\s)").match(t, i) or IMP.match(t, i)
        if not m: return end, imps
        if "import" in m[0].split()[:-1] or m.re is IMP: imps.append(m)
        i = end = m.end()

def options(mod, rel):
    if rel.startswith("vendor/oai_smooth_sphere/"): return []
    if rel.startswith("vendor/layer_a2/"):
        r = mod.split(".")[0]
        if r == "DifferentialGeometry": return ["maxSynthPendingDepth 3"]
        if r in ("PoincareLib", "Poincare4D"): return []
        return ["autoImplicit true", "maxHeartbeats 8000000"]
    return ["maxSynthPendingDepth 3"]

if out.exists(): shutil.rmtree(out)
n_imp = 0
for mod, rel in ents:
    t = (src / rel).read_text("utf8")
    e, imps = header(t)
    head, pos = "", 0
    for m in imps:
        name = m[2]
        if name in mods:
            n_imp += 1; name = PRE + name
        elif name.split(".")[0] not in ("Mathlib", "Batteries", "Lean", "Std", "Init", "Aesop"):
            raise SystemExit(f"{rel}: unknown import {name}")
        head += t[pos:m.start(2)] + name; pos = m.end()
    head += t[pos:e]
    opts = "".join(f"\nset_option {o}" for o in options(mod, rel))
    p = out / ("Submission/P4D/" + mod.replace(".", "/") + ".lean")
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(head + (("\n" + opts + "\n") if opts else "") + t[e:], "utf8")

STMT = """theorem poincare_4d_topological {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (_h : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
"""
OPEN = "\nopen Metric (sphere)\nopen ContinuousMap\n\n"
(out / "Challenge.lean").write_text("import Mathlib\n" + OPEN + STMT + "  sorry\n", "utf8")
(out / "Solution.lean").write_text("import Mathlib\nimport Submission\n" + OPEN + STMT +
                                   "  exact Submission.poincare_4d_topological _h\n", "utf8")
(out / "Submission.lean").write_text(
    f"import Mathlib\nimport {PRE}Poincare4DModern.Final.Poincare4DTopological\n" + OPEN +
    "namespace Submission\n\n" + STMT +
    "  exact Poincare4DModern.Final.poincare_4d_topological _h\n\nend Submission\n", "utf8")
(out / "lean-toolchain").write_text(f"leanprover/lean4:v{ver}\n")
(out / "comparator.json").write_text(json.dumps({
    "challenge_module": "Challenge", "solution_module": "Solution",
    "theorem_names": ["poincare_4d_topological"],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}, indent=2) + "\n")
(out / "lakefile.toml").write_text(f'''name = "poincare_4d_topological"
defaultTargets = ["Challenge", "Solution", "Submission"]
allowNonModules = true

[leanOptions]
autoImplicit = false

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "{MATHLIB}"

[[lean_lib]]
name = "Challenge"

[[lean_lib]]
name = "Solution"

[[lean_lib]]
name = "Submission"
''')
for f in ("LICENSE", "NOTICE"): shutil.copy(repo / f, out / f)
for d in ("layer_a2", "oai_smooth_sphere"):
    q = src / "vendor" / d / "NOTICE"
    if q.exists(): shutil.copy(q, out / f"NOTICE.{d}")
q = src / "vendor/layer_a2/THIRD_PARTY_FILES.tsv"
if q.exists(): shutil.copy(q, out / "THIRD_PARTY_FILES.tsv")
print(f"{len(ents)} modules, {n_imp} imports rewritten -> {out}")
