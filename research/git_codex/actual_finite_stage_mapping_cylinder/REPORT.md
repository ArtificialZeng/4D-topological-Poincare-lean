# Partial checkpoint: actual finite Stage mapping cylinder

Task CX-ACTUAL-FINITE-STAGE-MAPPING-CYLINDER. **The all-height frozen target remains OPEN.**
Author: Codex root. Original Stage, connecting spine, root marking and whole negative face are unchanged.
Source: Freedman (1982), printed p.379; the boundary layers are used at p.389 (Lemma 4.3).
This is the topological prefix, not a piecewise-smooth/Kirby-framed theorem.

## Proved

- `ActualFiniteStageMappingCylinder.isCompact_connectingSpine` and `isClosed_connectingSpine`: every original finite T,N; literal finite union of original cores/connectors.
- `successor_spine`: exact set equality in the SAME successor Stage, old spine image plus the actual new child cores and connecting cylinders.
- `ActualMappingCylinderTransport.homeomorph`: quotient transport by compatible source/core homeomorphisms, preserving every product parameter and core point.
- `finiteStageMappingCylinder_zero` / exact `heightZero_raw`: a complete relative presentation at height ZERO. Both pointwise laws, original corner, projection-edge law and WHOLE negative-face image are proved.
- `StageRayData.presentation`: conditional assembly from continuous rays with positive-time uniqueness, spine avoidance, cover, and exact relative negative-face law. This does NOT supply the rays.
- `fullTarget_of_successor`: conditional induction using the proved base case. The successor input is NOT proved or hidden.

## Actual verification

Ten final modules compiled with official Lean 4.35.0, zero warnings; final audit includes all 131 owned declarations (0 private,24 generated), transitive standard three axioms only, no owned axiom/unsafe/partial/implementedBy. Exact height-zero raw check passes. `VERIFICATION.json` binds final source/object/log bytes. Failed attempts and warning-bearing intermediate attempts are preserved. Frozen full target unchanged; the missing-namespace Raw001 failure was separately corrected in 1f97ff261 (Raw002).

This is author verification, not independent whole-project semantic acceptance. No whole-target producer or final Poincare proof is claimed.

## Next exact gap

Construct compatible positive-time rays across each WHOLE original child negative solid torus in the actual successor adjunction, with target spine exactly `successor_spine`. Prove injectivity, avoidance, cover, and relative-face laws. An arbitrary strong deformation retraction does not supply these properties. A generic presentation induction may need stronger terminal-port compatibility; do not assume that compatibility from the current existence-only induction hypothesis.

Reuse, do not duplicate: actual_kinky_block_fibered_collapse (`50123c16d`) already proves `markingTwist_contraction` and `collapse_correctedMark` for all original normal parameters. Claude corner producer `1c05fca8c` / handoff `5a99abd90` proves the literal all-height `corner_eq` without MC assumptions; usable from its independent scope, not imported by this partial checkpoint.

Still open: full finite Stage MC, piecewise-smooth structure and prescribed Kirby framing, Lemmas 4.3/4.4 and Theorem 5.1, infinite Casson standardness/controlled shrinking, embedded Whitney/DET, unconditional actual cancellation and proper SAME-W product.
