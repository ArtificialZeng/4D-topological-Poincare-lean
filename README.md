# LeanEval submission: `poincare_4d_topological`

Lean 4.36.0 workspace for the LeanEval problem
[4D topological Poincaré conjecture (Freedman)](https://lean-lang.org/eval/problems/poincare_4d_topological/).

- Source: the proof closure of `poincare4d_modern` on `main` (commit b55fb2f83), repackaged by `ci/package.py`
  (module `M` becomes `Submission.P4D.M`) and moved from Lean/Mathlib 4.35.0 to 4.36.0 by `ci/port_4_36.py`.
- `.github/workflows/leaneval-build.yml` builds it from source and runs `lake comparator --paranoid`.
- The proof is largely AI-generated. Third-party code: see `NOTICE*` and `THIRD_PARTY_FILES.tsv`.
