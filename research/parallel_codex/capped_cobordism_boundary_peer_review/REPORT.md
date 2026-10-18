# Independent review: capped-cylinder model and actual inherited boundary

**FINAL PASS — fresh four-source compilation, all 44 public declarations, official Lean 4.35.0.** All four source bodies were read in full. No correction is requested.

The three worker sources are prerequisites of the root consumer. Their broader round-three work was still in progress when this snapshot was requested; this report certifies only the exact four hashes below, not later files or revisions of that round.

| Source | SHA-256 | Public |
|---|---|---:|
| `../proper_recognition/round3/StandardCappedCylinder.lean` | `16824b12aa31f2f739e10b419c7beb206b553949c04d85430db509b3bb1ffe36` | 15 |
| `../proper_recognition/round3/StandardCapEnds.lean` | `3b24fe34f63769b4686b8c005c3ec4e7d79c821a658f8e0076a061f44d72295d` | 16 |
| `../proper_recognition/round3/CappedMaps.lean` | `f0d3b99958bda792034a6ae913917924b94a4bc804a53af1aeffec546a72a6c5` | 6 |
| `../capped_cobordism_boundary/CappedBoundary.lean` | `4d342bf3930d1ea41f97a97182414ee29b4f34818bda9dff4348dd1180ec491c` | 7 |

## Geometry and logical scope

`CappedCylinder U` is the literal subtype of `X × I` defined by `t < 1 ∨ x ∈ U`, namely `(X × [0,1)) ∪ (U × {1})`. The bottom is the actual full `X` inclusion, while the top has the actual subtype `U` as domain. No replacement cylinder or unknown ambient homeomorphism is used in this definition.

For the **Euclidean standard model** `U = ball 0 1`, `standardCapEquiv` constructs a homeomorphism to `E × I` using

`capRadial(x,t) = x / (1 - t * min(‖x‖,1))`

and inverse spatial scale `max(1-t, 1/(1+t*‖x‖))`. The denominator is proved strictly positive on every included point, including the entire retained top face. Both inverse scalar identities are proved in their actual radial regimes. Continuity, both inverse identities and membership of the inverse in the open cap are supplied. This is not a product-recognition theorem for an arbitrary original puncture. The max/min radial formula is asserted continuous, not smoothly compatible with the inherited atlas.

`StandardCapEnds` uses this genuine homeomorphism to slide only the product interval coordinate. Properness is for the **whole** `I × StandardCap → StandardCap` map: the product slide keeps its spatial coordinate and is proper using compact interval factors. Both proper inverse maps and both actual endpoint identities are verified. The cap's naive spatial projection is not substituted for the repaired inverse.

`CappedMaps` requires the exact equivalence `x ∈ U ↔ f x ∈ V` for a lifted map. Properness is proved from an exact ambient compact-preimage equality; that reverse implication excludes points at a deleted top face. The family version similarly assumes exact cap-preimage preservation for every time and properness of the **whole** input `H : I × X → X`. It proves properness of the lifted whole family using the actual product association and an embedding/compactness argument. Ordinary proper homotopy equivalence alone is not claimed to supply this exact cap control.

## Root boundary consumer

For `U : Opens X`, `isOpen_capped` proves that the same literal capped set is open in `X × I`. `cappedOpen` and `cappedChartedSpace` use its actual inherited open-subspace atlas, modeled on `ModelProd E (EuclideanHalfSpace 1)`. The declared atlas is counted in the public inventory, including its instance-reducible attribute.

`isManifold_capped` has the explicit hypothesis `[IsManifold (𝓘(ℝ,E)) ∞ X]`. Given that existing compatible smooth structure on `X`, the product and open-subspace instances supply the indicated smooth structure on the actual capped subtype. **This does not prove that the original puncture has been smoothed.**

`boundary_eq_ends` computes the native `ModelWithCorners.boundary` of this inherited atlas via the native open-subspace boundary formula, the boundaryless left factor, and `boundary_Icc`. It then checks both directions pointwise: time zero is the whole bottom, and time one forces `x ∈ U` by capped-set membership, hence is precisely the actual top. A point on the deleted part of the top face is absent from the space; no spurious side boundary is added there.

`disjoint_ends` uses the actual time-coordinate equality and `0 ≠ 1`. `side_boundary_empty` is the exact difference between this native boundary and the already proved union of ends. The final finrank calculation gives `4 + 1 = 5` for the ambient Euclidean product vector model; it does not assert a new dimension or smoothing theorem for a separately unconstructed manifold.

## Independent evidence

The root four-source author gate was personally checked `PASS`. The independent checker fixed its exact four-source snapshot against `bundle-source-freeze.json`, then used a new empty independent object prefix. Session **93388** completed with exit `0`.

- All four entire sources compiled independently in dependency order with zero diagnostic bytes and no warnings.
- All **44** public declarations were queried separately. Every reported axiom is among `propext`, `Classical.choice`, and `Quot.sound`; definitions or elementary statements may use a smaller subset. There are no private declarations or additional uncounted named instances in the four-source inventory.
- No forbidden proof tokens occur in the comment-stripped sources.
- **4817** actual recursive source headers and **4813** selected dependency objects were resolved, with no missing source/object.
- **9674** source, selected reused-object, configuration, toolchain and review-control hashes are unchanged before/after. All four source hashes match the fixed snapshot.
- All author research-object paths were removed; none of the four fresh modules has an old-object fallback. The three worker prerequisites were themselves freshly rebuilt here. Existing package/reference/canonical/toolchain objects were reused read-only, not recursively rebuilt.

Reproduction: `python3 research/parallel_codex/capped_cobordism_boundary_peer_review/verify.py` from the repository root, using a new empty `evidence/objects` prefix. Machine records include `evidence/verification.json`, the full public inventory and per-declaration axioms, environment, actual header/cache selections, before/after hashes and five logs.

Only this review directory was written. No worker/root source, freeze, canonical/reference source or configuration was changed. No agent was spawned. This review supplies no original-puncture smoothing, actual capped-space proper product recognition or Poincaré conclusion.
