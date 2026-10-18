# Independent review of the actual finite generator tubes

The seven frozen sources were read independently of their author. The last two sources, `FiniteTubeBoundaryInterior` and `FiniteTubeCoreCoordinates`, complete the semantic review on 2026-10-16. No proof source was changed. Every frozen source still matches the successful independent full-source check recorded in `evidence/verification.json`.

## Construction checked

The finite centers are `4*k+1` for false and `4*k-1` for true. Translation of each original corridor by `4*k` preserves these labels and all torus parameters. The strict real-coordinate separation proves that a translated corridor misses every other pair of holes and that different entire corridors are disjoint; the explicit norm estimate places the whole corridor inside the actual outer disk. This does not reuse the reversed labels or squeezing from the earlier two-kink construction.

Both maps from the common actual adjunction are proved open embeddings using full trace compatibility and quotient representative control. The entire old compact center circle lies in the old image. Compactness then supplies a positive transverse radius below the old tube radius, so the full closed product, including its edge, lifts into the common region. Its actual image is a closed embedding, and different whole product images are disjoint.

`actualMap_mem_boundary_iff` is proved on every representative of the common quotient. For outside points the base is strictly inside both outer radii, leaving exactly the same normal-face condition; local predicates coincide. The boundary maps are restrictions of actual open embeddings. In `FiniteTubeBoundaryInterior`, the old-boundary inclusion of each sigma component and the open transverse disk inclusion give an open embedding of the entire interior product. Composition with the actual boundary map establishes openness in the literal boundary subspace, without assuming that a center-circle neighborhood is already a boundary chart.

`FiniteTubeCoreCoordinates` reads both halves of the actual center circle by injectivity of the old common map, including the reverse parameter in the outside half. The formulas under the finite whole-space core homotopy hold for every time. The projected continuous map lands in the actual core-disk range by the already proved range theorem. These are coordinate and projection statements; no free-group basis or preferred framing is inferred.

The families are indexed by `Fin n`; no nonempty-index assumption is introduced. At zero the indexed assertions are empty, with the previously constructed zero-kink underlying model unchanged.

## Independent kernel evidence

- Seven full source compilations, each exit 0, with fresh independent objects.
- All 90 named public declarations queried, only `propext`, `Classical.choice`, and `Quot.sound` observed.
- 5080 actual recursively imported source headers, 5113 total source/configuration hashes unchanged.
- Frozen sources match; no unresolved imports or forbidden proof placeholders.

The independent checker uses its fresh object directory before canonical and external libraries, without using the author's objects for the seven reviewed modules. The exact commands and complete logs are in `evidence/`.

## Scope

Pass for these actual finite geometric tubes, boundary interiors and core-projection coordinates. This does not establish preferred zero framing, a basis correspondence, Casson-handle standardness, or the original Poincaré endpoint.
