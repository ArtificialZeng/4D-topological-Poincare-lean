# HalfDiskParameterMap — independent 4.35 peer review

**FINAL PASS**, 2026-10-17. Reviewed source:
`research/whitney_boundary_consumer/HalfDiskParameterMap.lean`, SHA-256
`67bdee89b20119fc9cbee0b97c855b89cd09b75f39309fd58c53495707d3a0ff`.
This review checks cell_stretching's implementation, every public declaration, and kernel dependencies. The underlying formula was suggested in this reviewer's earlier mathematical experiment; this is not an independent invention of the formula. The author's proof source was not edited, and this gate does not review this reviewer's separate Geometry source.

## Mathematical check

Read the entire 220-line source, including all seven definitions and 26 theorems. No mathematical or statement-scope defect was found.

- The actual `rootSize` vanishes exactly at `corners={-1,1}`. Its positivity off those points is proved from the sum of the two nonnegative even powers; no exceptional coordinate lines are removed.
- The actual `radicand` uses the corrected coefficient **2** on `rootSize`. The proof gives global nonnegativity and `radicand ≤ 2*rootSize`; off the corners it proves strict positivity. The height-nonpositive branch sets the transition to zero even at a zero denominator, using Lean's total division correctly. The positive-height branch handles transition equal to one and strictly less than one separately.
- Global continuity of `radicand` does not assume continuity of the singular ratio at the corners. There it squeezes the entire radicand between zero and the globally continuous `2*rootSize`, whose value is zero. Thus `continuous_phi` is genuinely global.
- The two nested square roots are smooth at every point outside the two corners because their actual arguments are nonzero/positive. `contDiffAt_phi` and `contDiffOn_phi` concern the whole plane outside that finite set, not just the disk interior.
- On the **entire closed unit disk**, `height ≥ im²`, and away from the corners `height>0`. The strict estimate `rootSize < (3/2)*height` makes the transition argument strictly greater than one. Its continuity at the point then yields an actual ambient neighborhood where the transition is identically one. Hence `phi_eventuallyEq_vertical` is an actual neighborhood equality, not merely EqOn the disk. `phi_eq_vertical_of_mem_closedBall` treats the two corners separately and includes them.

The module does not claim global injectivity, a global diffeomorphism, inverse formulas, or a closed-disk derivative theorem; those are separate consumers. In particular, the useful stronger fact that `phi` has no other corner preimages is not silently supplied by this source's final theorem.

## Independent execution

Session `66294` ended with exit code zero. A fresh output object was built in this review directory; the author's same-directory/evidence objects and every research/project/reference library path were excluded. Only cached official Mathlib/package/Lean prerequisites were used.

The complete source compiled with **zero diagnostic bytes and no warnings**. All **33 public declarations** were queried; their axioms are only `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, added axiom, unsafe implementation, or unresolved import was found. Actual recursive import traversal recorded **4736 source headers** and **4769 tracked source/config/audit hashes**, unchanged before and after the run. The frozen source SHA matches the author record exactly.

Reproduction: `python3 research/whitney_boundary_consumer/parameter-peer-review/map/verify.py` requires a new empty `objects/` output directory; the current directory preserves the completed run. Evidence: `verification.json`, `source-hashes-before.json`, `source-hashes-after.json`, `whole-source.log`, `all-public-axioms.log`, and `environment.json`.

This independent result is for official **Lean 4.35** only. The author's 4.36 test is separate and is not represented as independently rerun here. No source, original environment, canonical file, or reference file was modified.
