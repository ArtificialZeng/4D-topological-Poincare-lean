# An actual tube with its entire periodic-coordinate contract

Author: supported_avoidance. The single proof source `ExplicitPeriodicTube.lean` has 25 public declarations and is frozen by `source-freeze.json`, SHA `4e19811152a1e62aede15acaf7dd3f5b2de353ec9f30b2c8848ec908d83b043e`. Author verification is recorded separately in `evidence/verification.json`; independent review is not substituted by this author record.

## Exact object

Namespace `Poincare4D.ExplicitPeriodicTube` defines `transverseCoordinates` of a complex closed-disk point by `(Re w, Im w)` in the previously constructed real transverse strip. The radius bound is proved using `Complex.abs_re_le_norm`. `planeCoordinates_transverseCoordinates` is its literal inverse-coordinate identity, and the coordinate map is jointly continuous and injective.

`diskMap negative hδw` is defined as the actual `BoundaryPeriodicFamily.periodicFamily negative` precomposed with these coordinates. `diskMap_apply` retains the complete `(circle, Re w, Im w)` formula. The radius-existence theorem does not choose a map with an insufficient specification: it proves closed and interior open embedding for this already defined map.

The proof uses the already established actual core injectivity and local inverse results, through `CompactCoreTube.exists_uniform_openEmbedding`. The real-to-complex transverse coordinate chart sends an open transverse neighborhood to an open complex neighborhood of zero. A positive disk of radius smaller than that neighborhood and than the strip width is chosen. The inverse-coordinate identity proves that every disk point really lies in that transverse neighborhood. Injectivity of the actual family on that neighborhood proves injectivity of this literal disk map; compactness proves closed embedding. The open-disk coordinate map is an open embedding by the same exact complex inverse, so the interior is openly embedded in the actual boundary topology.

Only `radius negative` and a proof of its width bound are selected from an existential theorem. `tube negative` itself is the explicit `diskMap` at that radius. Its 25-declaration interface includes:

- `radius_pos`, `radius_lt_width`;
- `tube_apply`, the full formula for every closed-disk parameter;
- `isClosedEmbedding_tube`;
- `tube_center`, exactly the existing actual core circle;
- `interiorTube` and `isOpenEmbedding_interiorTube`;
- `pushOff negative w`, every constant normal-coordinate circle, and its complete formula `pushOff_apply`;
- `pushOff_disjoint_core` for every nonzero constant normal-coordinate point.

Taking real or purely imaginary constants in the last formula gives the two real coordinate push-offs without a separately selected pointwise homotopy. The full parameter formula preserves the existing actual local/outside/port phase equations under direct substitution.

## Scope

This is a new tube with a strictly stronger coordinate contract. No old frozen tube, attaching map, finite stage, source, object file, or ZIP is changed. No identification with the previously existentially chosen tube up to a framing-preserving isotopy is claimed. This first refined tube has not yet been restricted to avoid the retained outer collar.

A topological disk product parametrization is not a computation of the preferred relative framing. This file defines no preferred integer, proves no global normal-displacement intersection count, and claims no zero framing, smooth compatibility, relative Casson-handle standardness, or final Poincare theorem. The specific information loss in the older chosen-tube contract and the separate primary-source obligations are recorded in `../preferred_framing_audit/REPORT.md`.

## Reproduction

From the workspace root run `python3 research/explicit_periodic_tube/verify.py`. The checker freshly compiles this whole source into its own `objects/`, runs all 25 public axiom queries, checks empty source diagnostics, forbidden tokens and unresolved imports, and compares the actual recursive import-header source and configuration/checker hashes before and after. It uses official Lean 4.35.0, not the older release candidate, and consumes only the canonical stable dependency objects.
