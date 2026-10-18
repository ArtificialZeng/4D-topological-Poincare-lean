# Literal protected tube with complete normal coordinates

The single proof source `ExplicitProtectedTube.lean` is frozen by `source-freeze.json`, SHA `2784b32c992c8dcb3017772096e767fa6f8788f21dc9c73542e4db6ab652fc73`, with 29 public declarations. The author gate is `evidence/verification.json`; independent review is a separate requirement and is not claimed by this author record.

## Actual construction

Namespace `Poincare4D.ExplicitProtectedTube` starts from the canonical `ExplicitPeriodicTube.tube`. That existing map already has the entire pointwise formula `periodicFamily negative (z,(Re w,Im w))`, not merely a center-circle specification.

`exists_radius_avoiding_collar` proves uniform whole-disk protection. The complete retained collar has closed range by its actual closed embedding. The inverse image of its complement under the actual continuous explicit tube is therefore open. The entire compact core circle is contained in this inverse image, using the previously proved geometric separation `BoundaryProtectedTube.coreCircle_not_mem_collar` and the exact center equation of the new explicit tube. The generalized tube lemma supplies one transverse neighborhood valid for every circle parameter. A closed complex disk of positive radius, strictly smaller than the old radius, is then chosen inside that neighborhood. The proof controls every point of the closed disk, including its boundary, not just the core.

`radius` chooses this real number only. `diskInclusion` is the literal subtype inclusion into the old disk, with no rescaling or rotation. The function `tube` is always the original explicit map composed with this inclusion. In particular:

- `tube_eq_original` gives the literal restriction for every parameter.
- `tube_apply` retains the complete `periodicFamily(z,(Re w,Im w))` formula on the whole closed normal disk.
- `isClosedEmbedding_tube` proves the boundary-valued closed embedding by restriction of the original injection and compactness.
- `tube_center` is exactly `BoundaryPeriodicFamily.coreCircle`.
- `tube_mem_boundary` holds for the entire tube. `spaceTube` and `isClosedEmbedding_spaceTube` supply the actual ambient-space continuous map and closed embedding.
- `interiorTube` is an open embedding by the actual old interior open embedding and the open smaller-disk inclusion. `isOpen_range_interiorTube` records the resulting actual open neighborhood.
- `tube_avoids_collar` and `disjoint_tube_collar` state disjointness of the entire ambient-space image from the entire retained collar range.
- `pushOff` and `pushOff_apply` keep every constant normal coordinate and the same full formula. Each such circle avoids the retained collar; if its normal coordinate is nonzero, its image is disjoint from the central circle.

All results hold for each of the actual two signed models. There is no tube, embedding, retraction, neighborhood-protection, or desired-framing field among the inputs. The original older existentially selected tube is used only through the independent geometric core-separation theorem; it is not identified with this new explicit tube.

## Intended consumer and exact scope

The new finite-generator-tube constructor can shrink this explicit protected tube once more into the proved common quotient coordinate model and transport it to an actual finite-kink block. The pointwise normal parameter contract is preserved under these literal restrictions and actual coordinate maps.

This file changes no old tube, old attaching map, finite stage, frozen source, or ZIP. It proves no isotopy between old and new tubes, no preferred longitude, no framing integer, and no zero-framing, smoothness, Casson-handle standardness or final Poincare statement. Protecting a whole tube and retaining its explicit normal parameters are prerequisites for such later comparisons, not those comparisons themselves.

## Reproduction

Run `python3 research/explicit_protected_tube/verify.py` from the workspace root. Official Lean 4.35.0 freshly compiles the whole source into its own `objects/` and checks all 29 named public declarations. The checker records the actual recursive source-header closure and installed-package configuration/checker/manifest hashes before and after, rejects proof placeholders and unresolved imports, and requires empty source diagnostics and standard-three axioms only. Frozen canonical dependencies are read only.
