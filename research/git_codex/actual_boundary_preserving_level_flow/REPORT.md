# Actual boundary-preserving moving-level flow: CP1

This package proves the first native tangent producer for the unchanged actual capped cobordism. It does **not** construct a smooth family of fields, a flow, a crossing homeomorphism, handle cancellation, or a Freedman product structure.

## Actual object and proved output

`W U = ProperCobordism.CappedCylinder (U : Set P)` keeps the original native product model `Native = (𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)`, the original bottom `P`, and the original top `U`. Physical height is exactly `Poincare4D.BoundaryCompatibleSeed.height U`.

`BoundaryTangentRightInverse.lean` proves:

- `bottom_smooth` and `top_smooth`: the literal original end maps are native smooth maps, by the original open-subtype and product construction.
- `physical_height_smooth`: the literal interval coordinate is smooth in the native model.
- `bottom_tangent_rightInverse` and `top_tangent_rightInverse`: for native smooth `f`, nonzero derivative of its original end restriction produces a continuous linear map `R : ℝ →L[ℝ] TangentSpace Native (end x)` such that `df ∘ R = id` and `dheight ∘ R = 0`.

The proof chooses a vector on the original end where the restricted derivative is nonzero, rescales it, and pushes it forward by the derivative of the **actual** end map. The chain rule proves both derivative identities. In particular, end tangent-map formulas or height tangency are **not** extra hypotheses.

`NormalizedBoundaryRightInverse.lean` proves this output for the actual `ActualJointGlobalRegularFamily.normalizedFamily A (y,s)`. The input remains the original `A : JointRoundings F c η`, native smooth `g`, original baseline end identity, isolated-critical-**value** premise, band inclusion, size estimate, and actual point in the compact moving strip. The derivative of normalization is explicitly proved to equal the derivative of the original joint function on the original bottom/top. `ActualGlobalBoundaryRegularity.jointFunction_*_noncritical` supplies end regularity, rather than a new regularity certificate for H. No alteration of `A`, `F`, `g`, the native model, or original ends occurs.

## Mathematical source and dependency correspondence

The new argument is the ordinary manifold chain rule and scalar continuous-linear right inverse of a nonzero real functional. It is the local tangent input to the original moving-sublevel transport, not a use of Whitney moves or DET. Code dependencies are `mfderiv_comp`, the Mathlib actual open-subtype/interval product smoothness APIs, the original `StandardCappedCylinder`/`CappedBoundary`, root actual normalized family, and the proved global boundary criticality classification.

Relevant predecessor proofs:

- Root original three-stratum joint patch: `5f67fa59c305396f125404f65bdc7f16c5acd2b6`.
- Root normalized family: `ad8368e18` (source bytes already used before commit; no copy or modification).
- Actual global boundary regularity: `4d4b348a`.
- DS077 original boundary capture: `7fc76e2a`.

`environment.json` contains exact read-only object search paths. Import resolution initially omitted the existing DS064 object directory; the final environment includes the existing producer environment paths. No predecessor mathematical source was rebuilt or changed.

## Exact next consumer, without inflating CP1

The mature consumer is `Poincare4D.NativeComparisonTransport.SpatialFamilyField U H K` in historical `proper_joint_handles/resume-008/CappedComparisonFamilyField.lean`, with

`H := ActualJointGlobalRegularFamily.normalizedFamily A`,

`K := {z : W U × ℝ | |H z| ≤ 2 * (A.b / 200) ∧ z.2 ∈ Set.Icc 0 1}`.

It asks for a genuine spatial tangent family `V z` with joint native C∞ section, smooth zero-time lift, compact support, spatial rate −1 on K, global rate in [−1,0], physical-height tangency on the original ends, and nonzero value on K.

The precise remaining local geometry is:

For each original bottom or top point `(p,s₀) ∈ K`, construct a **full `W U × ℝ` open neighborhood** `O` and native joint smooth local spatial field `V` with

1. `(p,s₀) ∈ O` and `IsOpen O`;
2. `ContMDiffOn (Native.prod 𝓘(ℝ,ℝ)) Native.tangent ∞ (fun z ↦ ⟨z.1, V z⟩) O`;
3. `mfderiv Native 𝓘(ℝ,ℝ) (fun x ↦ H (x,z.2)) z.1 (V z) = -1` on O;
4. `mfderiv Native 𝓘(ℝ,ℝ) (height U) z.1 (V z) = 0` on `O ∩ (originalEnds ×ˢ univ)`.

A stronger fourth equality on all O would also suffice. The normalization must use a continuous nonzero denominator in a genuine parameter neighborhood. A merely pointwise choice of the CP1 inverse does **not** prove joint smoothness. A tangent field defined only on the boundary subspace is **not** a full-W neighborhood.

The interior branch already has `NativeComparisonTransport.exists_interior_family_field`. Once the new actual boundary local theorem exists, `NativeConstrainedFieldGluing.glue_compact_fields_with_constraints` glues local suspension fields using the two Bool-indexed constraints: physical height on original ends, and zero time component everywhere. Root's `normalizedFamily_compact_strip` supplies the actual compact joint K. This should produce the exact existing `SpatialFamilyField`, not a second competing field vocabulary.

## Mature flow infrastructure already present

A bounded API search first found only the autonomous native completeness and therefore provisionally described a missing nonautonomous bridge. Continued precise search corrected that description before freezing this report:

- `proper_joint_handles/resume-009/ProductCompleteness.lean` already proves `NativeSuspensionFlow.exists_product_complete_solution_family` on the **literal native `W × ℝ`**. Inputs are a genuinely smooth compactly supported suspension field and height tangency on the original ends. Its output supplies complete integral curves, flow law, both end invariances, support invariance, stationarity off support, and local joint smooth dependence on full-W neighborhoods.
- `resume-009/ComparisonSuspensionFlow.lean` builds joint continuity and actual time homeomorphisms for the older single-interior-rounding comparison suspension.
- `resume-009/OriginalUpperTransport.lean` supplies the older actual upper-sublevel consumer.

Thus no new generic ODE/completeness library is justified by this audit. Remaining obligations are to construct the correct new H-field/suspension and instantiate the existing flow and sublevel sign arguments for that field. Existing `lift_local_shift_field` cannot be used blindly: it assumes a full-collar spatial-constant parameter shift, whereas root's new H has genuine parameter-dependent corrections inside rounding kernels.

## Validation and limits

Official Lean 4.35.0 is used. Each source is actually elaborated from its saved final bytes. `Audit.lean` inspects every declaration owned by the two mathematical modules, including private/generated declarations, and rejects new axioms, unsafe/partial implementations, implemented-by replacements, and every transitive axiom other than `propext`, `Classical.choice`, and `Quot.sound`. Explicit `#print axioms` checks cover the four principal right-inverse declarations. All failed compiler attempts remain in `build/`.

The package closes CP1 only. CP2, whole moving-level transport, whole-upper attachment, 2/3 cancellation, Casson standardness, DET, smoothing, and the original four-dimensional topological Poincaré theorem are not claimed.
