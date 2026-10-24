# CX-RESUME-C3-SEAM-SOURCE-TRANSITION

Author: Codex proof engineer. Scope: `actual_c3_seam_source_transition`; branch `agent/codex-3`.

## Result

`Poincare4D.ActualC3SeamSourceTransition.seamTransitionTarget_holds` proves the exact raw target frozen at `3b5224f76`. Import `SeamTransitionMain`.

For every original `m : Nat`, the original `ActualC3OutsideSeamSource.sourceMap m` and the explicit inverse `(depth m ‖z‖, angle z)` satisfy both inverse identities on the actual source box / lower-half-plane annulus. At every source point in the box with nonzero depth, both maps are C∞, differentiable and have injective real derivatives. There are no additional regularity or successful-chart premises.

The raw consumer `seamTransition_raw` repeats the complete quantified conclusion literally. `strict_side_witnesses` proves the two actual points `(-1/128,3/4)` and `(1/128,3/4)` lie in the source and have nonzero depth. This exercises both strict branches.

## Proof and original-source correspondence

The imported radius is `R-d` for nonnegative depth and `(1-d/normalRadius)*R` for negative depth. Its inverse depth uses the corresponding two affine branches split at radius R. Each function equals its actual affine branch on an open neighborhood whenever depth is nonzero / radius differs from R.

The original source map is exactly `radius m x.1 • eArg x.2`; it is not replaced by a synthetically smooth map. The original inverse angle is `1 + arg z / (2*pi)`. On the actual lower half-plane, smoothness of angle follows from the imaginary part of the complex logarithm, restricted to real scalars. The norm is smooth at these nonzero original points. The imported exact polar identities supply both local inverse equalities.

The two derivative compositions equal the identity on open neighborhoods. Injectivity follows directly by applying these identities to derivative outputs; no unproved determinant or rank hypothesis is supplied. Root's original polar result `85ec0fdb7` and the earlier actual chart result `5a692a22c35a92affe44de0aaccb1095e20a529f` are reused. The existing root native seam consumer `840292880` is not modified or reproved.

## Validation

Official Lean 4.35: Target001, Core003, Main001, Audit001 all exit 0 with zero warnings. Each receipt binds source bytes, log, environment and compiler invocation. `VERIFICATION.json` gives exact paths and hashes.

The all-owned gate checks 22 declarations (including 5 generated; 0 private), all depending at most on `propext`, `Classical.choice`, `Quot.sound`. No owned axiom, unsafe, partial or implementation override is permitted. The 30,250-constant terminal closure contains no unsafe constants; 5 existing core implementation annotations are reported. Eleven actual source/polar/differential suppliers are required in that closure. The terminal type is checked syntactically against the frozen target, and the literal raw consumer is compiled separately within Main.

The failed Core001 and warning-bearing Core002 receipts are retained. Core003 supersedes them without changing the target.

## Exact remaining scope

This is compatibility on the two STRICT sides. It does not assert that the piecewise source chart is smooth in the original complex coordinate at depth zero. A common source atlas must use the seam chart as its coordinate there and still assemble/check all other required overlap maps. This task does not build the entire global source atlas, prove a global original-disk immersion, or close Casson/DET/Freedman. It is an author-compiled candidate, not independent semantic acceptance.
