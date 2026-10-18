# B8 independent review — FINAL PASS

The four final B8 sources pass independent semantic review and fresh official
Lean 4.35.0 kernel checking. No mathematical defect or source repair is
requested. This review covers only these four new sources; earlier research
modules are accepted dependencies, not new independent-review claims.

## Reviewed frozen sources

All 486 lines were read, including all six private helpers. The final source
hashes match the author's `source-freeze.json` and
`FINAL_ARTIFACT_FREEZE.json`:

- `FrontierSliceCharts.lean`: `e1eb39454e8c2c9a72f6566b02e2a8c02d8d8fd6c13a29ef1c549294d738079e`
- `CappedFrontierManifold.lean`: `c12b45f34724c0395d78da0bae3134543bd3cf7fac9d6889fba69963bad549ac`
- `CompactFrontierNeighborhoods.lean`: `ce393e79c5dc5b0e935238075f26cb8bdf5ce96f254504d44581ddd51d68ca16`
- `StrongRegularFrontierEnds.lean`: `a05d82a6051e4d30281cfe84011bd123fe6bb3fc4918f80f2897f7b9f0157d9e`

`semantic-read-hashes.json` records the actual reviewed source versions.
No author source, old source, old object, or canonical configuration was edited.

## Semantic findings

1. **Exact local predicates and dimension.** `FrontierImage` is the actual
   ambient inclusion range intersected with the level, not an assumed smooth
   subspace. The private range equivalence proves the full native capped
   condition: `0 ≤ t ≤ 1` and `(t < 1 ∨ x ∈ U)`. The ambient model has dimension
   five and the slice dimension is four; the source checks this finrank
   equality. All actual frontier points are covered by the three cases.

   In the middle, ambient regularity makes the scalar level differential
   surjective. Restriction to `0 < t < 1` makes the actual capped predicate
   automatic, and the positive chart coordinate excludes native boundary.
   At height zero, the full face differential and the height coordinate give
   joint surjectivity; subtracting the level does not change that derivative.
   Restriction to `t < 1` makes membership exactly `t ≥ 0`.
   At height one, the actual affine map `(u,v) ↦ (u-r,1-v)` preserves
   surjectivity. Restriction to `x ∈ U` and `0 < t` is essential and is present;
   it excludes the deleted cap and the opposite face. Membership is then
   exactly `t ≤ 1`. These are equivalences on entire chart sources, not just
   equations at the chosen points.

2. **Literal frontier and unchanged topology.** `CappedFrontier` is the actual
   subtype of `frontier D` in the given `W`, carrying its original topology.
   The proved B7 relative-frontier formula identifies its actual ambient image.
   `ambientInclusion_embedding.homeomorphImage` and set congruence give a
   genuine homeomorphism to that image. The slice producers construct the
   image atlas; `chartedSpaceOfHomeomorph` then transports that atlas back to
   the literal subtype. No alternative `TopologicalSpace` instance is inserted.
   The supplied local predicates meet the actual reference slice-atlas
   hypotheses. Its native boundary theorem, transported by the resulting
   diffeomorphism, proves exactly height zero OR height one.

3. **Smooth inclusion, actual differential, compactness.** Smoothness is the
   composition of the actual slice inclusion and transported diffeomorphism.
   The derivative proof explicitly uses the manifold chain rule, the slice
   inclusion's injective derivative, and the diffeomorphism's invertible
   derivative. This applies at native boundary points as well. Compactness
   comes from the relative frontier being closed inside the compact actual
   superlevel. The actual inclusion is an embedding, then compact-to-Hausdorff
   makes THIS frontier inclusion closed and proper. Closedness or properness
   of all `W → P × ℝ` is neither assumed nor inferred.

4. **Constructed output rather than assumed certificates.**
   `CompactFrontierManifold` and `RegularFrontierExhaustion` package conclusions.
   None is supplied as an input to manufacture the result. The neighborhood
   theorem consumes the already constructed B7 `f,r,D` and keeps their
   compactness, containment, face restrictions, regularity, and exact
   interior/closure/frontier formulas. It adds the atlas just constructed.

5. **Same original end data and all five controls.** The highest theorem calls
   `exists_actual_strong_controlled_ends h p` once. It keeps the exact `U,W,a,b`,
   id-to-retraction end-fixed `HomotopyRel` witnesses `R,S`, and exhaustion `E`.
   The generic refinement is applied to these supplied `E,R,S`, not another
   existential cap. All retraction equations and properness of bottom, top,
   `a,b`, and the whole closed-time maps `R,S` remain output. The five clauses
   of `StepControl` are unchanged: both whole-time homotopy controls and loop
   contractions in `W` and both ends. Their passage to `D` uses the proved
   B7 separated inclusions at indices `2n+1` and `2n+2`. Cofinality and nested
   interiors are genuine `CompactExhaustion` data.

## Independent kernel and provenance check

- A new object prefix was initialized with no B8 proof objects. Only read-only
  namespace-overlay symlinks to earlier selected targets were reproduced.
  The author's four `.olean` files are excluded from every loader prefix.
- All four COMPLETE sources were compiled independently into
  `evidence/objects/`, each exit 0 with zero diagnostic bytes or warnings.
- A fresh Lean environment enumerated declarations by compiled module
  ownership. The census finds exactly all 17 source-scanned public names,
  including definitions and abbreviations, with no missing or extra generated
  public declarations. Every one receives `#print axioms`.
- All 17 queries passed; the union is exactly `propext`, `Classical.choice`,
  and `Quot.sound`. No forbidden proof tokens occur in the four sources.
- Actual recursive header resolution includes implicit `Init`: 6,262 source
  files. Their hashes are unchanged. The selected old object/loader-sidecar
  manifest has 49,782 artifacts. All 38,498 local namespace-overlay targets,
  the configuration/review controls, final author artifacts, and 283 frozen
  earlier worker artifacts were also checked before and after and match.
- There are 47 reused research objects from accepted independent-review
  prefixes, including B6, B7, and strong-control outputs; no provisional
  author cache is used. Their selected source/object and peer provenance are
  recorded. No library dependency needed a new build. The strong producer's
  earlier peer evidence lacks an historical new-object hash; the exact
  independently built path and its current stable hash are recorded rather
  than inventing a historical anchor.

This is an independent fresh check of the four new sources with selected old
caches reused, not a clean rebuild of the entire transitive library. The
configuration/control manifest contains 115 entries. Full commands,
logs, source/cache provenance, declaration census, and before/after manifests
are in `evidence/`. The final driver session was `66502`, DONE0, with no live
compilation remaining. The main record is `evidence/verification.json`.

The author's preliminary gate passed proof/axiom checks but detected a changed
B6 provenance LABEL in its build helper. Its full final gate rerun and final
freeze were inspected; this was not a failed proof source. Separately, the
initial peer-driver setup encountered a local Python path-variable shadowing
before any Lean compile. Its log is preserved as
`evidence/gate_initial_peer_driver_error.log`. Only the independent driver was
fixed, then the entire final independent gate was rerun successfully; no Lean
source was changed.

## Exact limits

The original-puncture consumer explicitly retains a chosen compatible smooth
`ChartedSpace Euclidean4` and `IsManifold` on the unchanged puncture topology.
The existence of that smoothing is not proved here. The result supplies
separate actual compact regular frontiers, not a global proper Morse function,
compatible five-dimensional slab/corner atlases, handle decompositions,
exchanges, cancellation, or a proper product. There is no instantiation of a
six-dimensional smooth h-cobordism theorem at dimension five. Casson
standardness/DET, deep proper recognition, and the original Poincare theorem
remain outside the proved scope.
