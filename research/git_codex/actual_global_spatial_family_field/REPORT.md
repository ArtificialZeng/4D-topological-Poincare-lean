# Actual normalized H: native spatial-family assembly

Author: Codex subagent `/root/progress_deepseek` (the task name is historical; this is not an external DeepSeek contribution).

This is a **conditional assembly checkpoint**, not a completed boundary-local field producer, flow, upper crossing, or handle cancellation. Its only remaining geometric parameters are two explicit local boundary producer functions. The mathematical local-chart step is separately owned by root; this package does not duplicate it.

## Exact consumer and proved assembly

The output is the EXISTING `Poincare4D.NativeComparisonTransport.SpatialFamilyField U H K` from historical `proper_joint_handles/resume-008/CappedComparisonFamilyField.lean`. It uses the unchanged actual capped `W`, native product model, both original end maps, and exact physical height. There is no competing replacement definition of the global field.

`LocalSpatialFieldContract.lean` defines precisely the local data needed by that consumer: a full-W×R open neighborhood, a joint native C∞ spatial tangent section, spatial rate −1, and physical-height tangency on the two original ends. This is a Prop definition, **not** a proved existence assertion. The same module PROVES that any such parameter-dependent spatial section has a genuine smooth zero-time suspension lift, using the actual tangent-bundle product equivalence. It requires neither an autonomous field nor a parameter-dependent spatial-constant collar formula.

`NativeSpatialFieldAssembly.lean` proves:

1. `interior_local_spatial_field`: existing actual native interior coordinates produce this exact local contract. No boundaryless model is imposed on all W.
2. `local_spatial_fields_of_boundary_inputs`: actual original end/interior classification. Only bottom/top local producer functions remain explicit, each triggered by the derivative of the original end restriction being nonzero.
3. `spatial_family_field_of_local_inputs`: from actual local fields on a compact joint K, reuse the existing `glue_compact_fields_with_constraints`. The Bool-indexed constraints impose physical-height tangency on original ends and zero time everywhere. The output is a true globally smooth compactly supported SpatialFamilyField, including global rate bounds in [-1,0], rate −1 on K, and nonzero vectors on K. Compact support and global field smoothness are conclusions, not inputs.

`ActualNormalizedSpatialField.lean` proves:

- `sigmaCompactSpace_of_compact_sublevels`: actual compact sublevels of g give sigma compactness, using the natural-number sublevel covering. No extra sigma compactness assumption is added to the terminal actual result.
- `exists_actual_spatial_family_field_of_boundary_inputs`: use root's `exists_actual_full_regular_normalized_family` (proof `5c931b63e`) to construct A, H=`normalizedFamily A`, K=`{|H|≤2*(A.b/200), s∈Icc 0 1}`, its joint compactness, and all three original regularities INTERNALLY. Apply the actual original end/interior classification and partition. This retains the genuine terminal identity H(x,1)=g(x)-c-A.b/4 and produces the existing SpatialFamilyField.

## Exact remaining parameters

`bottomLocal` and `topLocal` are explicit functions in the terminal theorem type. For any jointly native smooth H and original end point with nonzero original restricted derivative, they must produce `LocalSpatialFieldAt U H (end x,s)`. They do not assume a global field, a flow, or a desired homeomorphism. They remain unproved in this checkpoint and are **not** discharged by pointwise CP1 right inverses.

Root is implementing these actual local product-chart constructions in a separate scope. A stronger result with physical-height derivative zero throughout the local full-W neighborhood immediately implies this contract. Once these two functions are proved, they can be supplied to the present theorem without changing its mathematical object or proof body.

## Sources and correspondence

- Actual native W and end maps: existing `ProperCobordism.StandardCappedCylinder` and `CappedBoundary` construction.
- Original complete normalized H producer: root `actual_full_regular_joint_family/FullRegularNormalizedFamily.lean`, proof `5c931b63e`.
- Existing full-native interior family fields: `NativeComparisonTransport.exists_interior_family_field`, historical resume-008 `NativeInteriorFamilyFields.lean`.
- Existing constrained smooth partition: `NativeComparisonTransport.glue_compact_fields_with_constraints`, historical resume-008 `NativeConstrainedFieldGluing.lean`.
- Existing exact global output: `NativeComparisonTransport.SpatialFamilyField`, historical resume-008 `CappedComparisonFamilyField.lean`.

All new reasoning is native manifold chain rule, smooth tangent-bundle product transport, actual boundary/interior classification, compact-cover/smooth-partition gluing, and natural sublevel exhaustion. No Whitney disk, embedded disk, framing, h-cobordism product, Casson standardness, or Freedman theorem is assumed or asserted. Mature resume-009 `ProductCompleteness` already supplies compactly supported native suspension integration; it was deliberately not duplicated.

## Validation

Official Lean 4.35.0 elaborates each saved final source. The all-owned audit includes private/generated declarations and rejects unsafe/partial/implementedBy replacements, owned axioms, and all transitive axioms other than propext, Classical.choice, Quot.sound. Failed compiler and linter attempts remain preserved in build/. The exact finite scope, hashes, last successful receipt, and declaration count are recorded in verification.json.

No pre-existing source, task status, branch, completion percentage, or another agent's writable scope was edited. This package alone does not discharge the actual boundary-local hypothesis and must be reported as conditional.
