# Finite chart step: actual reusable geometry and the remaining consumer

2026-10-19; bounded source inspection only. No Lean build, new axiom, proof claim, Git operation, or worker dispatch. This note supersedes my earlier overly broad suggestion that finite PL selection and ordering were missing. Root owns specification decisions. No new `HandleData` is needed.

## 1. Source locations and literal vocabulary

`C = /Users/zeng/Lean4D-worktrees/codex`; `EK = C/stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/EdwardsKirby`. Canonical modules below have the prefix `Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.`; their namespaces remain those printed below.

Let `E` have `[NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]`, with `Module.finrank ℝ E = 4`. The real finite complexes have type `Geometry.SimplicialComplex ℝ E`; their finite qualification is `Finite R.faces` or its proposition `R.faces.Finite`.

* `DifferentialGeometry.Topology.PiecewiseLinear.derivedNeighborhoodCell R s` is a **complex**, for `s : Finset E`; its physical cell is `.space : Set E`.
* `EdwardsKirbyCellSelection.cell R s` abbreviates that physical set, not an abstract handle certificate.
* `EdwardsKirbyDerivedHandlePair.lowerTrace R s` is literally the cell intersected with the union of cells of all proper nonempty subfaces of `s` (`EK/DerivedHandlePair.lean:16`).
* `derivedNeighborhood R L : Geometry.SimplicialComplex ℝ E` is the existing second-derived neighborhood construction. `iUnion_derivedNeighborhoodCell_space R L hLR` identifies its space with `⋃ s ∈ L.faces, cell R s`.
* Actual index is `s.card - 1`. Neither an arbitrary integer label nor mere compactness establishes a handle pair.

## 2. W/Y-type geometry is already produced from the original compact data

[`AmbientCellSelection.lean:20`](/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/EdwardsKirby/AmbientCellSelection.lean:20), namespace `EdwardsKirbyCellSelection`, proves `exists_ambient_protected_cell_selection`.

Inputs: `h4`, compact `C : Set E`, open `U`, closed `D`, open `V`, `C ⊆ U`, `D ⊆ V`.
It constructs `K R S L : Geometry.SimplicialComplex ℝ E` and proves:

* `K.faces.Finite`, `IsPLBall 4 K.space`, `C ⊆ interior K.space`;
* `IsSubdivision R K`, `R.faces.Finite`, `IsPLBall 4 R.space`, `IsCombinatorialManifoldWithBoundary 4 R`;
* `S.faces ⊆ R.faces`, `L.faces ⊆ S.faces`, `C ⊆ ⋃ s ∈ S.faces, cell R s`;
* selected face-stars lie in `U ∩ interior R.space`; all initial `L`-stars lie in `V`;
* every selected face outside `L` has its **whole** cell disjoint from `D`;
* each selected face is not in `(boundaryComplex 4 R).faces`, and `1 ≤ s.card ≤ 5`.

Thus use `Y := (derivedNeighborhood R L).space` and the selected carrier `Wsel := (derivedNeighborhood R S).space`. They are actual finite polyhedra, `Y ⊆ V`, `C ⊆ Wsel ⊆ U`. The theorem does **not** assert that `S` itself is a combinatorial four-manifold; cell charts use the ambient manifold `R`. Nor must the large ambient ball `K.space` lie inside `U`.

These are Euclidean inputs. For an original manifold chart, pull back the compact core inside its source and establish the displayed closed/open hypotheses there; a relatively closed subset of an open chart source is not automatically closed in all of `E`. The selection theorem does not assume or supply a global PL structure on the original manifold.

`FiniteCellSelection.exists_protected_cell_selection` supplies the subdivision/selection step from an already supplied finite ambient complex. Its proof actually generates the downward closure of faces meeting `C`, then of selected cells meeting `D`. Do not reassign this producer.

## 3. Actual ordering, previous sets, and intersections

[`RelativeFaceOrder.lean:13`](/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/EdwardsKirby/RelativeFaceOrder.lean:13) proves:

`EdwardsKirbyCellSelection.exists_relative_face_order (S L) [Finite S.faces]`

produces `n : ℕ`, `e : Fin n ≃ ↥(S.faces \ L.faces)`, and `Monotone (fun i => (e i).val.card)`. Every proper nonempty subface is in `L` or at an earlier index. The empty enumeration is allowed.

[`OrderedCellProtection.lean`](/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/EdwardsKirby/OrderedCellProtection.lean:14) defines:

* `previousFaces S L e m := L.faces ∪ {t | ∃ j : Fin n, j.val < m ∧ (e j).val = t}`;
* `protectedCarrier S L e R D m := D ∪ ⋃ t ∈ previousFaces S L e m, cell R t`.

Available exact names: `previousFaces_subset`, `previousFaces_no_coface`, `proper_faces_previous`, `protectedCarrier_zero`, `protectedCarrier_zero_subset`, `protectedCarrier_succ`, `protectedCarrier_last`, `isClosed_protectedCarrier`, `protectedCarrier_mono`, `final_protectedCarrier_covers`.

For a selected new `s = (e i).val`, the missing-looking attachment relation is already derivable from these and existing cell geometry:

`cell R s ∩ protectedCarrier S L e R D i.val = lowerTrace R s`.

This displayed equality is a source-backed derivation target, **not a newly compiled theorem**: the `D` part is empty by selection; any previous cell meeting the new one is comparable by `subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter`; `previousFaces_no_coface` forces it to be a proper subface. The reverse inclusion is exactly `proper_faces_previous` plus the definition of `lowerTrace`.

`EdwardsKirbyDerivedHandlePair.lowerTrace_eq_preceding_filtration` already identifies the trace using all lower-cardinality faces. `EK/ProtectedFaceComparison.lean` proves `EdwardsKirbyExpandedDerivedChart.expanded_carrier_fixed_faces_iff_trace` for the expanded chart's no-coface face collection.

Disjointness is available at **equal index**, via `DifferentialGeometry.Topology.PiecewiseLinear.disjoint_derivedNeighborhoodCell_of_card_eq` (`DerivedNeighborhoodEdge.lean:15`). It is not pairwise disjointness of every closed core across different indices.

The monotone cardinality order has a cut `m≤n` with `card(e i)≤4` exactly before `m`; after it all new faces have card 5. The existing cover then gives `C \ (union of remaining whole top cells) ⊆ protectedCarrier S L e R D m`. These finite consequences need their small connecting proofs, not a new selection framework. They do **not** give coverage outside smaller central holes.

## 4. Existing full consumers: reuse without changing their meaning

[`FiniteCompactDeformation.lean:43`](/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/EdwardsKirby/FiniteCompactDeformation.lean:43), namespace `EdwardsKirbyFiniteDeformation`, already proves `exists_ordered_cell_operator` with precisely `R/S/L/e`, `protectedCarrier`, actual expanded charts and indices 0–4. `exists_finite_compact_deformation` at line 124 constructs the entire finite succession from compact `C` and protected `D`.

Its output is an Edwards–Kirby `LocalDeformation` of `OriginalEmbeddings`, with controlled values. It is **not** a `RegularFamily` realizing a prescribed formal microbundle map. Do not re-prove its finite geometry, or use its name as the missing Lashof comparison.

[`DerivedCellProtectedAdjoining.lean:127`](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/derived_cell_protected_adjoining/DerivedCellProtectedAdjoining.lean:127), namespace `LashofDerivedCellAdjoining`, proves `exists_original_horn_extension` for actual `R,s`, `s.card=k+1`, `k≤3`. It consumes an original full `RegularFamily (horn m i) E Q`, old simplex family, and whole-old-domain front equality, and produces a family on `N ⊔ W`, preserving the old family on `W` and outside the carrier. It does not produce that original front from formal data.

`LashofOrderedGlobalization.exists_global_of_ordered_protected_adjoining` and `.exists_global_of_ordered_compact_cores` already construct ordered actual stages from the displayed adjoining property; their original actual front remains an input. A new generic finite induction would not close the missing edge.

For index 4, `EdwardsKirbyExpandedDerivedChart.exists_four_round_pair` and `.exists_all_index_open_chart` already produce the actual cell/boundary model. `LashofNormChartBridge.exists_round_protected_expanded_chart` also allows `k≤4`; only the subsequent Lashof local-lift consumer stops at `k≤3`.

## 5. Precise remaining consumers and the smallest independent geometry target

**Low-index realization remains:** on each actual pair `(cell R s, lowerTrace R s)`, `s.card≤4`, take the old actual regular germ and its already chosen formal comparison, plus the prescribed original formal datum on the larger region. Produce the new actual regular germ and a comparison whose restriction is the **same chosen comparison**. Then extract one common open spatial neighborhood for the whole time parameter. The root Kan theorem is only the abstract lifting step; the actual regular/formal simplicial objects, derivative equivalences, and representative extraction must be matched explicitly. `SourceContract.md §§3,5` records this boundary. I have not located a single ready Lean type bundling those exact invariants; no invented `ComparisonLifting` axiom or unfinished endpoint notation is offered here.

**Independent top-cell geometry, suitable for a separate decision:** after the lower-index stage, process actual new faces with `s.card=5`. Their entire `lowerTrace R s` lies in the obtained open domain `V`. Merely omitting whole top cells leaves more than the required small holes. A concrete next target is:

Inputs: finite ambient `R`, `h4`, `IsCombinatorialManifoldWithBoundary 4 R`, `s∈R.faces`, `s∉(boundaryComplex 4 R).faces`, `s.card=5`, open `V` containing `lowerTrace R s`, and prescribed `0<ρ<1/2`.

Outputs: an actual `c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) E` with `c.source=univ`, `c '' closedBall 0 1 = cell R s`, `c '' sphere 0 1 = lowerTrace R s`; a homeomorphism `H : E ≃ₜ E`; and an open `O` containing `lowerTrace R s`, such that:

* `B := c '' closedBall 0 ρ`, `c '' closedBall 0 (2*ρ) ⊆ interior (cell R s)`;
* `H '' (cell R s \ B) ⊆ V` and `H '' cell R s = cell R s`;
* `H` is the identity on `O` and outside `interior (cell R s)`.

This is a mathematical specification using existing types, not an elaborated Lean declaration. It assumes no desired chart, shell map, regular extension, or coverage certificate. `c` must be produced from the existing index-four chart; `RoundFactors 4` has its trivial second factor removed by `Homeomorph.prodUnique`.

Concrete route, reusing prior proof rather than rebuilding radial topology: compactness of the unit sphere and openness give `a<1` with the closed shell `a≤‖x‖≤1` in `c⁻¹'V`. Choose `ρ<a<b<1`. Apply `DifferentialGeometry.Topology.exists_radial_compression_supported` with inner fixed radius `<ρ`, target radius `ρ`, compressed radius `a`, support radius `b`, and take its inverse. Extend through `c` using the existing compact-support extension. The shell inclusion follows from injectivity and the compressed-ball inclusion. This exact supported radial theorem is already used in `original_hole_family_compression/LocalOriginalBallCompression.lean`; it is not a new radial homeomorphism task.

At equal card 5 the original cells are disjoint, so the produced doubled-hole carriers are disjoint. The finite face enumeration supplies finiteness. A concrete positive test is a maximal face of a finite affine 4-simplex complex, `V` a thin open neighborhood of its complete trace, `ρ=1/8`; an annular point outside `V` must actually move. Do not substitute a vacuous case with the whole cell in `V`.

**Remaining boundary after that target:** `g ∘ H` gives actual regular data wherever `H` lands in the old domain, but retaining the prescribed original formal datum requires compatible source-isotopy/formal-comparison data. The endpoint homeomorphism alone does not discharge this. Root should decide whether to include a supported isotopy now or consume an existing suitable one; no such whole comparison is claimed here. DS024's arbitrary compact-set `HandleList`, or `Nplus=N\holes`, does not replace either outstanding consumer.
