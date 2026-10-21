# Actual quarter lift onto the full original floor quadrant

Author-compiled on official Lean 4.35.0. The three final primary logs are empty; one final all-owned audit passed on their final source bindings.

## Proven result

`Poincare4D.ActualPuncturedTorusQuadrant.quarterLiftHomeomorph s : quarterLift ≃ₜ floorDomain s false false`

The underlying map is precisely the original quotient `π` (`quarterLiftHomeomorph_val`). The source `quarterLift`, `quarterMap` and every target floor definition are imported unchanged. The exact original floor image is first proved in both directions, including the full lateral band, before compactness is used to construct the inverse. Both conjugation signs are handled internally.

`mem_floorDomain_iff_exists_quarter_lift` and `range_quarterMap` give direct image APIs for the marked-cell ceiling/floor consumer, which was informed immediately after first success.

## Actual mathematical inputs

The page half uses Claude's actual `quadLift`, `surjOn_quadLift`, `floorChart_eq`, and `floorSurfHomeo`. The band half uses the actual three tube pieces and explicit `bandPt` formulas. For actual band parameters, positivity of the physical real coordinate is equivalent to `σ ≤ cA`, and positivity of its imaginary coordinate is equivalent to positivity of `Im (bconj c ζ)`. The reverse lift uses actual `bandXinv` and `ζ = bconj c (2 exp (-2π Im(w) i))`; it is not an assumed image certificate. The resulting literal image is assembled with the page half.

## Attribution and preservation

DeepSeek DS160 supplied the original half-band lift plan and draft band formulas (draft SHA-256 `027dd3f244d2c2f7bd28e10d9faaebbf8897f41b30a899a6c8477dfa844e1cc8`). Its entire draft and failed compile records remain untouched. Codex repaired those numerical/cast calculations and completed the sign equivalences, actual image and homeomorphism. Root's compiled seed is commit `28e5b535a5c6255aa312912d5726d2bd9248b94e`.

## Verification and scope

Final primaries: BandSigns-005, BandImage-002, FloorImage-001. Final gate: Audit-001; 43 owned constants, with generated/internal declarations included. Twelve explicit `#print axioms` calls are present. All transitive dependencies are within `propext`, `Classical.choice`, `Quot.sound`; no own axiom, unsafe, partial, implementedBy or sorry dependency.

This proves the original full floor quadrant image/homeomorphism. It does not establish its four outer edge markings, the full marked product Φ, global ψ, Casson standardness, DET, proper product or the Poincare theorem. The independent DeepSeek inner-circle marking task was not duplicated.
