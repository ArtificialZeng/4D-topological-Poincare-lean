# Original index-two attaching-circle full tube

AUTHOR_COMPILED: one new mathematical module and its all-owned audit pass official Lean 4.35.0, with zero warnings. The new module has 14 owned declarations, including generated/internal declarations. Only propext, Classical.choice, and Quot.sound occur. This supplies the original geometric tube required by the parent's separate fundamental-group argument; it does not establish the global surgery conclusion or the original theorem.

For the SAME original D : MorseChart 5 2 c I f, `attachingCircleTubeOpen D` is the existing `attachingTubeSet D`, packaged as an open subset of the existing `AttachingLevel D`. Its openness comes from the old actual inverse-chart-region theorem. Its radius is the SAME `handleRadius D`, proved positive by the existing radius theorem. No new chart, smaller radius, chosen tube, clearance certificate, complement fundamental-group law, or simple-connectivity assertion is an input.

The genuine homeomorphism

    attachingCircleTubeHomeomorph D :
      (Ball3 (handleRadius D) × Circle) ≃ₜ attachingCircleTubeOpen D

is obtained by composing the original `attachingTubeHomeomorph D` with the identity on its three-dimensional normal ball and the canonical circle-parameter homeomorphism. The dimension is literally 5-2=3. No index-three sphere product is substituted.

The circle homeomorphism is the reference `circleSphereOneHomeomorph` followed only by `Homeomorph.setCongr` for the unit-sphere/unit-norm predicates. The theorem `circleCellBoundaryHomeomorph_apply` proves its value is literally `Complex.orthonormalBasisOneI.repr z.val`.

`attachingCircleTubeHomeomorph_apply` proves the value at EVERY full-tube point is exactly the old `attachingTubeMap D (w.1,e w.2)`. `attachingCircleTubeHomeomorph_ambient` expands its ambient value to the original D.chart/attachingModelPoint formula. Thus the original attaching energy, original chart region, and full original normal-ball radius are inherited without replacing the actual geometric map.

`attachingCircleTube_zero_section` proves the all-point zero law

    T_D (0,z) = attachingSphereAt D (e z).

`zeroSection_eq_attachingSphere` states that same law using the parent's actual `TubeComplementCoordinates.zeroSection` API. `circleSet_eq_attachingSphere_range` proves the generic circleSet is EXACTLY `range (attachingSphereAt D)`, using the actual canonical circle homeomorphism's surjectivity. This is proved from the original old zero-section theorem; it is not a desired zero-section premise. `indexTwo_attaching_circle_full_tube` packages positivity, the literal open-set equality, all-point map formula, all-point zero law, and range equality from D alone.

The core tube construction and its pointwise/zero formulas remain universe-generic in X. Only the compatibility statements using the parent's `zeroSection` and `circleSet` API specialize to X : Type, matching that API's existing signature. No T2 or manifold-regularity input was needed for the adapter itself.

## Build and audit evidence

The selected successful mathematical receipt is `build/ActualIndexTwoCircleTube-002.json`; its successful log is empty. The selected all-owned audit is `build/Audit-001.json`. Both have exit code 0 and identical before/after/current source hashes. Current log, object, and frozen environment hashes match their receipts. The first unsuccessful adapter attempt remains local diagnostic history and is excluded from the frozen host manifest.

Audit enumerates constants by their owned module ID, including private/generated/internal names in any namespace. It checks all 14 owned declarations. It rejects owned axioms, unsafe declarations, partial declarations, implementedBy replacements, and every axiom outside the standard three. This is a new-module audit, not a new audit of all inherited dependency sources.

## Dependencies and ownership

The original generic actual attaching tube is imported unchanged from `actual_morse_level_spheres/ActualAttachingProductNeighborhood.lean`, current SHA256 694cc104d6e95650373ef3d952d29b69ab18676da9700dc4913bfc283fef5f15. That source matches its existing official435 successful `ActualAttachingProductNeighborhood-002.json` receipt. Its normal-coordinate source and objects are also bound in verification.json. These older actual geometric proofs are inherited Codex work, not new results authored by this adapter.

The parent's new generic complement-coordinate module is imported unchanged from `actual_attaching_circle_pi1/TubeComplementCoordinates.lean`, SHA256 919fa96370953bbffdebf1b9687c201a139988e890282d7460c6bf4371225d56. Its existing official435 first mathematical receipt matches its current source/log/environment. Its frozen environment, SHA256 12a05f5a158cc2f9ca9fd0fa983ddb261a98387074768b5e259269922d888663, is inherited with only this task's own objects directory prepended. The parent owns the generic geometric cover and subsequent union/fundamental-group proof.

The reference canonical Circle/sphere homeomorphism belongs to DifferentialGeometry.Topology.FundamentalGroup.Sphere. Its source and the exact resolved reference object are SHA256-bound in verification.json. Existing official435 dependency objects were consumed; no dependency or unchanged base module was rebuilt. The new Circle/CellBoundary adapter, original index-two consumer, explicit identities, and local audit here are Codex work.

No old mathematical source, dependency object, Git/index/state, registry, or other agent scope was modified. All new files belong to `actual_index_two_circle_tube/`. The exact manifest excludes objects, caches, .gitignore, and failed diagnostics.

## Claim boundary

This constructs a topological full attaching-circle tube at the SAME original index-two Morse chart and radius. It does not assert a level-valued smooth tube or a derivative/frame relation. It does not prove a complement fundamental-group isomorphism or simple connectivity. The parent's separate work supplies those group-theoretic steps and the original-data endpoint. No duality, Whitney disk/framing extension/move, cancellation, product, Poincare theorem, formal semantic acceptance, or original-theorem completion is claimed.

The final verification records the exact imported source/receipt/object/environment bindings. No Git access was performed; unavailable older/root host identities are explicitly reported rather than inferred. The parent owns final host integration of its live coordinate prerequisite.
