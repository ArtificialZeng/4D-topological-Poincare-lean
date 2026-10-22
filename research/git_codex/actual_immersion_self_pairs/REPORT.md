# Actual immersion self-pairs — author checkpoint

Task: `CX-CODEX2-ACTUAL-IMMERSION-SELF-PAIRS`.

## Exact scope

The inherited raw target was actually compiled and frozen before new proofs. It remains byte-identical (`TARGET_FREEZE.json`). The target manifold retains the genuine four-dimensional half-space model. No target `Boundaryless`, global chart, local embedding cover, separation radius, pair isolation, pair finiteness, or successful final immersion is assumed.

## Proved

All names below are in `Poincare4D.ActualImmersionSelfPairs`.

- `exists_open_injOn_of_native_rank`: at an actual interior rank-two point, the original map is locally injective. Uses the actual native interior chart, an actual continuous-linear left inverse, and the inverse function theorem.
- `uniform_separation` / `uniformSeparationTarget_holds`: on compact `S`, one positive radius excludes every distinct equal-image pair near the diagonal. Empty `S` is permitted.
- `selfPairs_compact` / `compactSelfPairsTarget_holds`: the actual off-diagonal equal-image pair set is compact; it is identified with a closed subset of `S × S` beyond the derived separation radius.
- `transverse_written_self_derivatives`: equality-certified transport places the two actual tangent derivatives in one target fibre, then real chart Jacobians carry complementary ranges to the actual written derivatives.
- `selfMeetingDifference_derivative_invertible`: the derivative of the actual preferred-coordinate sheet difference is an actual continuous-linear equivalence. Reuses DS089's proved `pairedDerivativeEquiv`.
- `local_unique_transverse_self_pair`: actual inverse-function-theorem isolation of every distinct self-pair, assuming the explicitly frozen `NativeSelfTransverse` hypothesis on the same map.
- `actual_pair_swap_involution`: a literal fixed-point-free involution on the actual pair subtype, exchanging the original parameter points. This clause itself needs no transversality.
- `finiteTransverseSelfPairsTarget_holds`: actual isolation plus compactness gives finitely many actual pairs and finitely many actual image points.
- `finite_immersion_with_interior`: the previous concrete `finite_family_immersion` proof already returned final interiority; this adapter retains that clause instead of discarding it. It reuses, rather than reproves, the existing smoothing/rank induction.
- `originalRawConsumerTarget_holds` and expanded `original_map_actual_self_pair_geometry`: from the original continuous-map inputs, produce the same genuine smooth interior immersion, original support/germ/homotopy replacement, actual uniform separation and compact pair set. Finiteness is conditional only on honest actual self-transversality of the produced map.

The previous sealed `manifold_relative_completion` and `manifold_relative_immersion` sources were not changed.

## Mathematical correspondence and limitations

This is the standard local-immersion/compactness argument and the inverse-function-theorem argument for transverse double points. In the latter, the actual sheet difference has derivative `(v,w) ↦ A v - B w`; complementary rank-two derivative ranges make it invertible. Compact isolated actual pairs are finite. Native derivative complementarity is an additional geometric hypothesis, explicitly present in the frozen target; no genericity theorem is claimed.

This packet proves neither construction of self-transversality nor absence of triple points. It does not construct oriented/framed Whitney disks, identify global whisker/group-ring intersection labels, prove the Whitney trick, prove DET, or prove Freedman's theorem. Those remain separate real obligations. Formal source/target checking is not human expert certification of the full original theorem's semantics.

## Attribution

- Original stopped Codex CLI writer: frozen raw target and inherited build/environment scaffolding; stopped on provider capacity before proofs.
- Codex `bottom_carrier_cover` (CP1): `LocalSelfPairGeometry.lean`, true local injectivity, compact uniform separation and compactness.
- Codex `bottom_pball_endpoint` (CP3): `TransverseSelfPairGeometry.lean`, actual tangent/coordinate comparison, actual IFT isolation, literal involution; final finite assembly, interior endpoint retention and original raw consumers; all-owned audit and packaging.
- Reused existing suppliers retain their authorship: C2 manifold completion/relative immersion; C3 chart/derivative/IFT and compact-discreteness APIs; DeepSeek DS089 paired-derivative equivalence. None is counted again as newly proved here.

## Verification

Official Lean 4.35.0, inherited recorded `LEAN_PATH`, no dependency rebuild. Each owned source is source-bound to an actual successful receipt; failed target/Main attempts are preserved. The exact consumer is actually compiled. The all-owned logical census includes private/generated constants and rejects owned axioms, nonstandard transitive axioms, unsafe/partial declarations, and implemented-by substitutions. See `FINAL_VERIFICATION.json` for terminal status and counts.

Three harmless unused-section-variable lint warnings occur in the CP3 helper module. The final mathematical assembly and explicit consumers compile without warnings. No `sorry`, `admit`, `sorryAx`, new unproved mathematical axiom, Git mutation, public push, or foreign-source modification was used.
