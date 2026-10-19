# Actual native SpatialFamilyField: local producer parameters discharged

This package proves `Poincare4D.ActualUnconditionalSpatialFamilyField.exists_actual_spatial_family_field` for the unchanged actual capped cobordism. Both previously explicit local boundary producer parameters have been discharged by actual proved seed and normalization theorems. The word “unconditional” in the directory means **no additional local field producer hypotheses**, not that the original topological Poincaré theorem or upstream smoothing hypothesis has been discharged.

## Exact input audit

The terminal theorem has only:

- the original `P`, topology, Euclidean4 atlas, `IsManifold 𝓘(ℝ,Euclidean4) ∞ P`, `T2Space P`, and original open `U`;
- original `F : JointFamily U g f₀ f₁ u v N` and original `RegularEndpoints`;
- original critical value `c ∈ allCriticalValues F`, tolerance η>0;
- native C∞ g and actual compact sublevels of g;
- the original baseline equalities `g(bottom x)=f₀ x` and `g(top x)=f₁ x`.

It assumes no extra field, boundary-local producer, nonzero denominator on a whole neighborhood, original-H regularity certificate, chosen A or isolated band, collar constant-shift formula, globally boundaryless W model, flow, or wanted homeomorphism. Relative to the existing actual-F contract, no premise has been added. Relative to the initial purely topological Poincaré problem, the `IsManifold P` smoothness remains the existing upstream smoothing dependency; this package does not solve it.

The actual output supplies a smaller positive ρ≤η, original `A : JointRoundings F c ρ`, actual normalized H, exact terminal formula `H(x,1)=g(x)-c-A.b/4`, genuine compact joint strip K, and the **existing** `NativeComparisonTransport.SpatialFamilyField U H K`.

## Actual proof chain

`ActualBoundaryLocalFields.lean` directly consumes:

1. `NativeEndHorizontalSeed.exists_bottom_joint_horizontal_seed` / `exists_top_joint_horizontal_seed` on the original native W. These construct a smooth spatial seed on a full W×R neighborhood, original-basepoint rate −1, and physical-height derivative zero on the entire neighborhood. No collar formula for arbitrary H is assumed.
2. `LocalSpatialFieldNormalization.exists_local_normalization`, which actually shrinks to the open nonzero-rate locus and proves joint C∞ of `-(spatialRate H V)⁻¹ • V` and rate −1 throughout that locus.
3. `normalizedField_height_zero`, which proves that this scalar normalization preserves the genuine physical-height tangency.

This yields actual `bottom_local_spatial_field` and `top_local_spatial_field` of the exact existing local contract. The original end maps, original Euclidean4 end atlases, actual native W model and physical height are retained.

`ActualSpatialFamilyField.lean` supplies both actual functions to the earlier conditional assembly. That assembly internally constructs A/H/K, original ambient/bottom/top regularities, sigma compactness, actual interior local fields, zero-time lifts, and native constrained partition. The resulting field has joint smooth section, smooth zero-time lift, compact support, rate −1 on K, global rate in [-1,0], tangency on both original ends, and nonzero vectors on K. All are genuine outputs of the existing SpatialFamilyField structure.

## Frozen provenance and contributor attribution

- Conditional actual assembly: `088aceedac1ed1a480ea1248c36818afc1ef8a8e`, Codex subagent `/root/progress_deepseek`.
- Actual product/end horizontal seeds: `0c97199f4d46fa3425a627d3062e8e1c1f3b43ec`, Codex subagent `/root/progress_claude`; the task name does **not** mean external Claude authored these sources.
- Joint spatial normalization: `34d7587961d9971d886092c611f4affaf11cd4d7`, Codex subagent `/root/progress_mainline`.
- Original complete normalized H producer: `5c931b63e`, root Codex.
- Final consumer and proof: Codex subagent `/root/progress_deepseek`.

Compiler receipts for the actual seed were checked successful before final consumer compilation. The final two mathematical sources read these frozen producer modules and do not modify them. This package's environment contains exact actual object paths. Transitive axiom audit covers the whole proof chain from each owned declaration, rather than merely checking the surface proof body.

## Verification and precise limit

Official Lean 4.35.0 elaborates both saved final mathematical sources. `Audit.lean` audits all module-owned declarations, including private/generated items; rejects unsafe, partial, implementedBy and owned axioms; and permits only propext, Classical.choice, Quot.sound transitively. It also prints the complete terminal type and explicit `#print axioms` results. Source SHA-256 and exact successful receipts are in verification.json. Failed attempts remain in build/.

This is a real actual global **spatial field** producer. It does not yet construct the new actual compact suspension, integrate it, prove moving-sublevel endpoint equality, whole-upper crossing, 2/3 handle cancellation, proper h-cobordism product, Casson standardness, DET, smoothing, or the original topological Poincaré theorem. Existing native suspension completeness should be reused for the next stage.
