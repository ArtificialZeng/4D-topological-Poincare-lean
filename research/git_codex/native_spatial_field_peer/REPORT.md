# Independent semantic acceptance: actual native spatial family

Verdict: **PASS_EXACT_BOUNDED_MILESTONE**.

Reviewed terminal proof: `e1131e0240fbbe96ced3b3ee3650b8923bd6acca`.
Author handoff: `89360b24b7c8d7b6191e155551eb44777c206469`.
Reviewer: independent Codex subagent `/root/native_spatial_field_peer`; this is not an external Claude or DeepSeek review.

The accepted conclusion is the existence of the existing `Poincare4D.NativeComparisonTransport.SpatialFamilyField` on the **unchanged actual** `ProperCobordism.CappedCylinder (U : Set P)` for the actual normalized joint family. Both formerly explicit local boundary producer parameters have actually been discharged. No claim about a flow, moving-sublevel homeomorphism, handle cancellation, product structure, Casson standardness, DET, smoothing, or Poincaré is accepted here.

## Terminal input and output correspondence

`ActualUnconditionalSpatialFamilyField.exists_actual_spatial_family_field` in `actual_unconditional_spatial_family_field/ActualSpatialFamilyField.lean:27` takes the existing Euclidean4 atlas and smooth-manifold structure on P, Hausdorffness, original `JointFamily F`, original `RegularEndpoints`, `c ∈ allCriticalValues F`, positive tolerance, smooth native g, compact original g-sublevels, and the two exact original-end baseline identities.

It does **not** take a chosen rounding A, isolated band, regular moving-strip certificate, boundary-local field producer, desired spatial field, flow, homeomorphism or product certificate. Its output internally chooses positive ρ≤η and original `A : JointRoundings F c ρ`; provides the actual smooth `normalizedFamily A`, exact terminal formula `H(x,1)=g(x)-c-A.b/4`, a genuinely compact joint strip K, and `Nonempty (SpatialFamilyField U H K)`.

This is unconditional with respect to the two missing local-field producers, **relative to the existing original-F contract**. Existence of F and the smooth structure on P are retained inputs; this review does not claim to prove either from the original topological problem. The current P parameter is `Type`, matching the consumer chain; universe generalization is not asserted.

## Source-level interface audit

| Interface | Status | Actual proof evidence |
|---|---|---|
| Original bottom/top embeddings → genuine product-end chart | PASS | `NativeEndHorizontalSeed.lean:46–57` proves the actual bottom chart source and `e(x,0)=bottom x`. Lines 93–109 construct the top chart from the original U-subtype product and prove `e(x,1)=top x`. Original height is literally the product interval coordinate. |
| Noncritical original end restriction → spatial seed on a full W neighborhood | PASS | `ProductEndHorizontalSeed.lean:120` obtains a unit-speed field from the original restricted derivative and pulls its horizontal lift through a genuine partial diffeomorphism. Its open set is `e.target ∩ e.symm ⁻¹' (L ×ˢ univ)`, and point membership is proved. The end maps are not replaced by a surrogate collar or model end. |
| Seed rate and physical-height tangency | PASS | The product horizontal lift has exactly zero interval component (`horizontalLift_height_rate`, line 36). `pullback_horizontal_face_rate`, line 83, proves the original restricted-H rate by chain rule/inverse derivative. The physical-height derivative is proved zero on the entire open seed neighborhood using an eventual equality to the product height. |
| Fixed-s seed → jointly smooth spatial seed | PASS | `NativeEndHorizontalSeed.lean:58–65,110–117` extends the spatial seed over `O ×ˢ univ`; it claims rate −1 only at the original `(x,s₀)`, not throughout all parameter values. This avoids the unsupported constant-shift collar claim. |
| Parameter-dependent spatial rate ↔ product-tangent rate | PASS | `SpatialRateSmooth.lean:54` evaluates the actual joint tangent map on `(V z,0)`; the equality is the proved `NativeComparisonTransport.spatial_rate` chain rule from the existing native source. Parameter variation is not discarded: the spatial slice at each z.2 is used. |
| Pointwise nonzero rate → normalized open neighborhood | PASS | `LocalSpatialNormalization.lean:61` constructs `O' = O ∩ spatialRate⁻¹'({0}ᶜ)` and proves point membership and openness from joint smoothness. The normalized formula is `-(spatialRate H V)⁻¹ • V`; its rate is proved −1 throughout O'. No whole-neighborhood nonzero premise is supplied by the caller. |
| Normalization preserves genuine end tangency | PASS | `normalizedField_height_zero`, line 36, follows from linearity of the actual original-height differential. `ActualBoundaryLocalFields.lean` invokes it after shrinking O, so both boundary producers return the exact existing local contract. |
| Interior/end classification on the unchanged native W | PASS | `NativeSpatialFieldAssembly.lean:45` uses the actual `CappedBoundary.boundary_eq_ends`; points outside both original ends use genuine interior coordinates. No `Boundaryless` instance is placed on the whole W. |
| Local fields → compact global field with simultaneous constraints | PASS | `NativeSpatialFieldAssembly.lean:84` calls the existing `glue_compact_fields_with_constraints`. The rate is the actual spatial slice differential; its two constraints are zero parameter component everywhere and zero physical-height differential on the actual ends. Both are linear and are proved preserved termwise by the partition. |
| Partition support/rate bounds → existing `SpatialFamilyField` | PASS | The actual partition weights are locally finite, nonnegative, sum to one on K and at most one globally. The proof gives joint smoothness, compact support through an enclosing relatively compact open set, exact rate −1 on K, global rate in [-1,0], end tangency, and nonzero on K. Zero-time lift smoothness is proved through the product tangent-bundle equivalence. |
| Original F → actual A/H/K and three-stratum regularity | PASS within the stated original-F contract | `FullRegularNormalizedFamily.lean:60–85` obtains the isolated value band internally, chooses ρ=min(η,a/2), obtains actual A, proves the small-b inequality, and supplies native/bottom/top regularity. Multiple critical points at the same value c remain allowed. |
| Final consumer removes both local-producer inputs | PASS | `ActualSpatialFamilyField.lean:42–43` supplies the two proved functions `bottom_local_spatial_field U` and `top_local_spatial_field U` to the earlier conditional assembly. The independent printed terminal type confirms these are absent as hypotheses. |

## Kernel and provenance evidence

No original author source was edited by this review. The author official Lean 4.35.0 successful receipts were read for the final two mathematical sources and their all-owned gate. The final producer has four owned declarations including the private helper; their author gate rejects owned axioms, unsafe/partial/implementedBy declarations and transitive axioms outside `propext`, `Classical.choice`, `Quot.sound`. Relevant producer packages have their corresponding author all-owned gates.

Independently, `Audit.lean` imports the frozen final producer and checks 17 selected mathematical declarations spanning original-end seeds, product/spatial rate, joint normalization, constrained gluing, full normalized H producer and final field producer. It rejects nonstandard transitive axioms and unsafe/partial/implementedBy/axiomatic target declarations. It prints the exact terminal type, explicit `#print axioms` of the terminal theorem and the existing SpatialFamilyField definition. Official Lean 4.35.0 returned **exit 0, zero warnings**, in approximately 6.38 seconds. See `build/Audit.json` and `build/Audit.log`. This scoped independent gate reused the original successful dependency objects; it did not rebuild unchanged libraries.

Frozen principal producer commits:

- Original complete normalized H: `5c931b63e`.
- Actual global conditional assembly: `088aceedac1ed1a480ea1248c36818afc1ef8a8e`.
- Actual horizontal end seeds: `0c97199f4d46fa3425a627d3062e8e1c1f3b43ec`.
- Actual joint spatial normalization: `34d7587961d9971d886092c611f4affaf11cd4d7`.
- Final actual field producer: `e1131e0240fbbe96ced3b3ee3650b8923bd6acca`.

## Remaining obligations and interpretation

The accepted result provides a smooth compactly supported family of **spatial** fields, not its integrated nonautonomous flow. Its rate bound concerns spatial slice derivatives and is not by itself a suspension identity or a proof that moving sublevels are transported. Construction/completeness of the appropriate boundary-preserving suspension, equality of actual moving-sublevel endpoints, full upper crossing, later 2/3 geometric cancellation and the final product/recognition dependencies remain outside this milestone. No global completion percentage is changed by this bounded review. Human-expert validation of the original Poincaré correspondence remains separate from this formal and semantic bounded acceptance.
