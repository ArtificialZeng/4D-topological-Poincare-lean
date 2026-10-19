# Compile and axiom receipt 08 — WhiteheadSpanningDiskBoxHeight.lean (box-avoiding height, next consumer)

- Source: `research/git_claude/shrinking/WhiteheadSpanningDiskBoxHeight.lean`, 546 lines,
  sha256 `7d81170bfdf79b29c583cd6deefde2ebd27b2a83aa9b793899cab96989863e54`. Single import
  `WhiteheadSpanningDiskCollarRetained` (sha256 `2fd93ef5…9d03d92`, unchanged since receipt 07).
- Compiler and environment as in receipt 01 (official Lean 4.35.0, `-DautoImplicit=false -DmaxHeartbeats=8000000`,
  pinned stable435 caches; only this new module compiled, no existing module rebuilt). Final result: exit 0, empty
  output (no error, no warning).
- Repairs before success: the first draft imported `Mathlib.Analysis.Real.Pi.Bounds`, whose `.olean` is absent from
  the pinned cache; the import was dropped and every π-dependent bound re-derived from `pi_gt' : 2 ≤ π` and
  `pi_lt' : π ≤ 4` only (the clasp gap `20π(π/4 - 1/32) > (π + 1/8)³` holds on all of `[2, 4]`; the hatch interval
  was widened to `spanX ∈ [-19/20, -17/20]`, resp. `[17/20, 19/20]`, with `y(1 - y²) ≥ 9/100` there). Two local
  rewrite fixes (`sq_abs p.2` instead of an ambiguous `sq_abs`; rewriting the shifted clasp value first). No
  statement was weakened.
- Axioms (`AxCheckWSDBH.lean.txt`, output `axioms-run-08.txt`): all 52 theorems of the file depend on exactly
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`; no `sorry`, `admit` or `axiom` in the source.
- Revision: this receipt supersedes the first version committed with `58154b64` (530 lines, 51 theorems,
  sha256 `f4a6aead…0488c45`, same results); the revision only adds `boxLift_image_inter_tube` and its conjunct in
  `box_avoiding_height_contract`.
