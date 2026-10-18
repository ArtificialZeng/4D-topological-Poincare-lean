# Independent review: actual corrected plumbing push-off

**FINAL PASS.** I read the complete final source, its literal composition, and all source-pair/image/distinctness proofs. The source was not edited. The final SHA-256 is `01ab3653ea811badbf96748936e63798c09eae79de93ff5ef219f73716053302`.

The corrected map is the genuine existing joint push-off evaluated on the actual bounded normal section. The normal-section range bound is supplied by its proved construction, rather than assumed here. The only extra geometric parameter condition in the four-point result is that the chosen closed-normal-disk parameter is nonzero; both plumbing signs and arbitrary complex normal directions are included.

`section_constant_on_hole` applies the actual constant-field result on each whole source-hole disk: its radius `1/4` is smaller than the proved constant neighborhood radius `3/8`. Consequently the center equations and the stronger whole-hole hypothesis for excluding coincident intersection images are both proved, rather than conflated.

`correctedPush_eq_core_iff` consumes the previously proved complete variable-section collision theorem, including all quotient seam cases, and the actual section's exact two-zero theorem. It therefore gives the full ordered source-pair classification, not merely four exhibited intersection witnesses.

`intersection_eq_four` is the corresponding image-set equality. The two new images are distinct because the old core is injective on this actual zero set and the two source zeros are distinct. The old crossing images are distinct by the existing nonzero constant-normal theorem. Whole-hole constancy proves that these two pairs are disjoint. In particular the two extra same-sheet zeros have not been counted again at an old crossing or identified by the original core's double fiber.

`intersectionPoint` is an explicit map from `Bool × Bool` into the actual quotient. The four boolean cases establish injectivity, using pairwise injectivity within each kind and the established disjointness between kinds. Its range is proved to be the whole intersection set. Thus `intersection_ncard = 4` follows from a concrete finite parametrization; the conclusion is a cardinality of distinct geometric points, not a sum of algebraic intersection signs.

No assertion is made that the entire corrected pushed-off disk is embedded or immersed. No local derivative sign, oriented intersection invariant, relative-invariance theorem, preferred longitude, parent peripheral zero, or framed Casson-handle standardness follows from this source alone.

Independent official Lean 4.35.0 check:

- All four raw dependencies (`VariablePlumbingPushOff`, `NormalSectionConstruction`, `ZeroPositions`, `SectionZeros`) were recompiled in order into this review's own objects, followed by the whole reviewed source. Every source log is empty.
- All 13 public declarations were queried, including definitions, using `evidence/AxiomAudit.lean`; only `propext`, `Classical.choice`, and `Quot.sound` occurred.
- All 4786 actual import-header source hashes and 4825 tracked source/configuration/provenance hashes were unchanged. Frozen source hashes match. Forbidden tokens and unresolved imports are both zero.
- The reviewer-authored zero proofs were rebuilt solely as dependencies, not certified as a new independent self-review. Their separate independent review is `research/normal_section_zeros_peer_review/`.

Full machine evidence: `evidence/verification.json`, the fresh-object hash manifest, source logs, all-public axiom log, and before/after source manifests.
