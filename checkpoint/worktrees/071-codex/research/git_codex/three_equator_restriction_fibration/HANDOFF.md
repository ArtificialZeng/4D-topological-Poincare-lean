# Handoff — original three-equator second-half restrictions

Proof commit: `90fe730650941cd8c8fdec9b9e5b9ab3186424ea`. Author: Codex actual_boundary_rlp. Candidate is author-compiled; assembled milestone review remains the independent acceptance step.

Import `ThreeEquatorRestrictionFibration` from this scope's objects. Exact endpoints:
`LashofThreeEquatorRestrictionFibration.negative_restriction_fibration Q` and `.positive_restriction_fibration Q`, with only Q:Type / TopologicalSpace / T2Space.

These are the literal original `LashofRegularGermSSet.restriction` maps on original Three.Space from threeSecondNegative/threeSecondPositive to threeSubEquator, using the other worker's ThreeEquatorTargets declarations. There is no target equivalence, fibration, cofinality, compatibility or geometric filler hypothesis in the final theorems. Full horn and original germ compatibility are preserved by the underlying actual HornRestrictionLifting proofs.

`ThreeEquatorCoordinates.coordinates` is a real global homeomorphism, with exact image_negative/image_positive/image_subequator carrier equations and tail_norm_of_zero. It preserves the actual ambient topology, and the norm identity is asserted only on the actual x₀=0 locus.

Validation: official Lean 4.35.0, two modules, 17 axiom queries (including private helper proofs), zero final warnings, standard propext/Classical.choice/Quot.sound only. Source hashes, actual commands and final receipt numbers in author-verification.json. Development errors remain historical evidence, not accepted source.

Dependencies: actual original half lifts 206a3504e990c2d75c4cd904f64a874870b814c5; unchanged original carrier definitions b3f85bfa281d9ef248bfdab90b994bf3bf2abb90; ambient ball transport ee0a9503fb929e45c4e38d49cc833ef4fa5ef492. No previous source was edited.

Next consumer belongs to boundary_consumer_packet: original threeEquator differential descent after its independently proved second-half/subequator comparisons. This closes the two required regular fibration inputs; it does not independently prove whole comparison, S2 or Freedman.
