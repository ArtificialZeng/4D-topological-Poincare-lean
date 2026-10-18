# Root source-level review: actual formal restriction lifting

Verdict: PASS for the three listed new mathematical modules. Reviewer: Codex root, not their implementation author. Root authored earlier consumed formal-carrier/rebase primitives; those dependencies are not independently re-reviewed here. No human expert review or whole-project acceptance is claimed.

## Exact reviewed source bytes

- `AmbientPullback.lean`: `2132067a289093bffd415ca988696b87f624a5c4b83d8229ded05ca972b70854`.
- `NativeFormalHornRestriction.lean`: `d27286060c67e2237167c70c11291e4f93a5e57c2f5ba94c2e760443c435a514`.
- `FormalHornRestriction.lean`: `e9dac3ae0ed69342a19bff10e3c33ddc0d7f96049f362d53b37f839de4542182`.

The review read all three current source bodies and the existing successful adapter-01, native-05, coordinate-02 and terminal-01 build records. The final joint ActualFormalMilestone-001 reader also imports this endpoint alongside the actual simplicial carriers and differential and records exit 0 with only propext/Classical.choice/Quot.sound. These are recorded official Lean 4.35 executions, not a fresh independent rebuild.

## Mathematical checks

1. AmbientPullback.transportRepresentative pulls back the original open source through a genuine total-space homeomorphism. Its same-base and section equations give the projection and section laws, and injectivity of that homeomorphism reduces fibre injectivity to the original representative. toNested/toFlat add or remove only redundant pullback tags. Physical tangent points remain in the original ambient M; no tangent bundle of an open subtype replaces them.

2. NativeFormalHornRestriction works on the given horn representative domain, an actual open neighborhood of arbitrary K. A compatible metric on the original metrizable M supplies normality on this open subtype. Only X is closed: its inverse image C is closed on this domain, and the original UniformlyAgree witness supplies an open U containing C. The prescribed bottom representative is restricted only over that real common neighborhood. The overlap point map preserves section and physical values; hGP/hBP identify the two inputs with the original UniformlyAgree source. Thus the canonical producer receives a genuine open whole-section compatibility source, not an assumed filler.

3. The canonical extension is converted back to the same ambient pullback. Its horn source and values yield the whole-horn UniformlyAgree relation on the original domain containing K. Its spatial source and values yield agreement with the original bottom over the open image of V containing X. Both source memberships are included. Quotient.sound gives the original formal germ equalities. There is no requirement that K be closed and no global representative is assumed.

4. FormalHornRestriction uses the actual native/coordinate simplex homeomorphism and its restriction to the whole horn. Both commuting squares and inverse compositions are proved as continuous-map equalities. Pullback and restriction laws then transport both endpoints, including the same prescribed bottom b. The terminal is exactly the carrier consumed by FormalRestrictionFibration, including the lowest-dimensional horn.

Boundary: this review accepts the actual whole-horn restriction extension only. The finite-face assembler and categorical Kan/fibration have separate nonauthor reviews. None of these proves differential homotopy equivalence, full Lashof B/S2, smoothing, DET, or the final Poincare theorem.
