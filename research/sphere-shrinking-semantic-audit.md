# Semantic audit of the frozen sphere-shrinking chain

Date: 2026-10-15 UTC. Verdict: **pass for the precise explicit-hypothesis sphere theorem below; no blocking semantic issue found in the reviewed chain.** This verdict does not assert completion of the four-dimensional topological Poincare benchmark.

## Frozen statement and review provenance

The reviewed public endpoint is `Poincare4D.nearHomeomorphism_of_flat_singularValues` in `formal435/Poincare4D/AlternatingShrinking.lean:129`:

```lean
(f : DiagramSphere → DiagramSphere) (hf : Continuous f)
(hfsurj : Function.Surjective f)
(hflat : HasFlatCellNeighborhoods (SingularValues f))
(hND : IsNowhereDense (SingularValues f)) : NearHomeomorphism f
```

Here `DiagramSphere` is the unit sphere in `EuclideanSpace ℝ (Fin 5)`. Both source and target are already the standard four-sphere. `NearHomeomorphism f` means that for every positive real `ε` there is an actual `DiagramSphere ≃ₜ DiagramSphere` with `dist (f x) (e x) < ε` for every `x`.

The endpoint source SHA256 is `80293a23481718fd29a1bcba462bbaa33b00b11984d722c37af2b82eb4b68e94`, matching the author's freeze message and verification record. I independently reread the endpoint, finite induction, closed-neighborhood construction, limit proof, transpose, initialization, diameter test, protected-fiber proof, cell-cover assembly, and relevant definitions from source. I did not edit any Lean source for this review. I did not author `AlternatingShrinking`, `ClosedRelation`, `RelationLimit`, or `AdmissibleTranspose`; I did author the finite-induction helper and some earlier local interfaces. Thus this is a fresh review of the final assembly, with that authorship limitation stated explicitly, rather than an external independent review of every earlier geometric lemma.

## Exact hypotheses and scope

`HasFlatCellNeighborhoods A` is the explicit predicate in `FlatCellBasis.lean:22`. For each `p ∈ A` and ambient open neighborhood `U` of `p`, it requires an actual whole-space open embedding `φ : ℝ⁴ → X` with:

- `p ∈ φ '' ball 0 1`;
- `φ '' closedBall 0 1 ⊆ U`;
- `Disjoint A (φ '' sphere 0 1)`.

The whole chart supplies an exterior collar. This audit does not identify the predicate with a general literature definition of tame zero-dimensionality. In particular, no equivalence from a merely abstract zero-dimensional set to this chart condition is supplied by this endpoint. Nowhere density and surjectivity remain explicit inputs. Sigma-compactness of the multiple-fiber value set is proved from continuity and compactness of the source sphere through `SingularFiltration`, not assumed as a shrinking oracle.

The endpoint proves a sphere-shrinking component under these hypotheses. It does not construct a map from an arbitrary homotopy four-sphere satisfying them, identify an unknown four-manifold with `DiagramSphere`, or prove the full benchmark statement. The comments referring to Freedman's lemmas do not replace such a bridge. This review checks the formal statement and source argument; it is not a fresh literature-equivalence audit.

## Finite shrinking: actual construction and induction invariants

`FiniteAdmissibleShrinking.exists_finite_right_shrinking` calls the proved cell-cover theorem with large-fiber threshold `ε / 2`. The fixed compact set is

`K = LargeFiberValues d.r (ε / 2) ∩ (SingularValues d.r \ SingularValues d.s)`.

`AdmissibleCellCover.exists_shrinking_cell_cover` constructs a finite pairwise disjoint family of **closed** cells whose open interiors cover `K`. Each cell avoids the closure of the current target singular set, has a boundary missing both singular sets, and has its complete source/target fiber rectangle contained in the prescribed open relation neighborhood. `large_leftPart_cell_trace` proves that each fixed trace `K ∩ Bᵢ` is compact and inside the corresponding open cell.

The Finset induction at `FiniteAdmissibleShrinking.lean:45` invokes `automaticSingleCell` on these compact traces. No premise asserts the finite shrinking conclusion or a future shrinking step. The traces need not equal the changing left-only singular part. The induction preserves exactly what later steps use:

1. The source base map `r` remains unchanged during this finite run.
2. The new relation stays in the chosen relation neighborhood.
3. The left-only singular part decreases, preserving every previously cleared core.
4. The remaining cells still avoid the new target singular closure.
5. Their complete fiber rectangles remain in the same neighborhood.

The fourth item uses `ProtectedFibers` with **both** pointwise agreement on the old protected preimage and equality of the entire protected preimages. This rules out incoming new fiber points. The new target singular closure is contained in the old closure union the processed closed cell, so disjoint remaining cells remain regular. The fifth item transports the target preimage by this exact equality and the source preimage by the unchanged `r`. It does not infer complete-fiber preservation from pointwise agreement alone.

At the end, monotonicity and the fixed cover exclude all `ε / 2` large values from the final left-only singular part. `AdmissibleDiameter` then treats common singular values using the actual exact common-part homeomorphism, making their relation right fibers singletons. Outside that common part, any pair at distance at least `ε / 2` would produce a forbidden large left-only value. The resulting diameter is at most `ε / 2`, hence strictly less than `ε`. There is no per-local-step global diameter hypothesis.

## One two-sided round and the closed-neighborhood lemma

In `AlternatingShrinking.lean:43–65`, one round constructs the following actual containments:

```text
R(d₁) ⊆ O₁ ⊆ N₁ ⊆ Ω,
R(d₂) ⊆ O₂ ⊆ N₂ ⊆ O₁ ⊆ N₁.
```

The first finite run controls the right fibers of `R(d₁)`. The right-fiber closed-neighborhood theorem transfers this strict bound to `N₁`. A second finite run on the actual transposed diagram lies in `swap ⁻¹' O₁`. Transposing back produces `R(d₂) ⊆ O₁` with small **left** fibers. A left-fiber closed neighborhood gives `N₂`. Its right-fiber bound is inherited by `N₂ ⊆ O₁ ⊆ N₁`, using `diam_mono` with explicit ambient boundedness.

`ClosedRelation.lean:29–87` constructs its neighborhood rather than assuming one. Compactness turns the open pair condition

`y ≠ y' ∨ dist x x' < ε`

on `R × R` into a square-neighborhood condition; normality gives an inner open set and its closure within the prescribed `Ω`. On a fixed new right fiber, the inequality alternative must hold. Strict diameter control is obtained by the maximum of the continuous distance function on the compact square of the fiber. The proof handles an empty fiber separately and uses `ε > 0`; it does not incorrectly replace pointwise strict inequalities by a strict supremum bound without compactness. The left version is the actual coordinate-reversed theorem.

After the transposed run, the base maps may change in both orientations. The round correctly discards the per-run `r` equality when it is no longer needed. It uses actual relation containments throughout; it never asserts that the resulting source base map still equals the original `f`.

## Recursion, nesting, full projections, and metric diameter

`RelationStage` stores a current actual admissible diagram with `diagram.relation ⊆ openRel ⊆ closedRel`, and proofs that these neighborhoods are respectively open and closed. The next stage is chosen from the proved two-sided construction at positive radius `1 / (n + 1)`.

The sequence passed to the limit theorem is **the closed relation of stage `n + 1`**, not the initial `univ` seed. Its estimates therefore have precisely the required index `1 / (n + 1)`; there is no unbounded or oversized dummy first term used in the diameter bound. `R (n + 1) ⊆ R n` follows from

`closedRel(stage n+2) ⊆ openRel(stage n+1) ⊆ closedRel(stage n+1)`.

Full projection is proved separately in each direction from the actual admissible diagram at that stage, followed by its inclusion into the closed relation. It is not inferred from an unjustified preservation of projection under arbitrary intersections.

The metric-diameter convention for unbounded sets causes no loophole here. All relation fibers are subsets of the compact standard sphere. The closed-neighborhood proof and limit proof obtain compactness of each fiber as a closed preimage and explicitly use `IsCompact.isBounded` before applying `dist_le_diam_of_mem`. The two-sided inheritance step uses `isBounded_of_compactSpace`. The finite final test also derives pairwise distance bounds directly. No reviewed step deduces small pair distances solely from a diameter value on an unbounded set.

## Limit and the original-map direction

`RelationLimit.lean:65–106` proves nonempty intersections of the nested compact closed fibers for **both** projections. For two points in a limit fiber, their distance is bounded by `1 / (n + 1)` for every natural `n`, and the proved real limit makes that distance zero. Consequently the intersection relation is biunique and full. The earlier closed-biunique-relation theorem constructs the bijection, proves its graph closed, derives continuity using compactness, and obtains an actual homeomorphism, including inverse continuity. Continuity and bijectivity are conclusions, not additional limit hypotheses.

The generic final conclusion is `∀ x, (x, e x) ∈ Ω`. At `AlternatingShrinking.lean:119–120`, the graph lies in `R 0`, and the very first advance gives `R 0 ⊆ seed.openRel = Ω`. This retains the original coordinate orientation after two transpositions.

For the near-homeomorphism endpoint, the initialization is exactly `r = f`, `s = id`, `relation = {(x,y) | f x = y}`. The chosen open relation is

`Ω = {(x,y) | dist (f x) y < ε}`.

Continuity makes `Ω` open. The initial graph is contained in it because `dist (f x) (f x) = 0 < ε`. The returned graph containment then reads **exactly** `dist (f x) (e x) < ε`, which matches `NearHomeomorphism f`. Only this initial graph-containment proof unfolds `r = f`. No later stage is required to have that equality. An accidental argument using the newly changed `r` as though it were `f` is absent.

## Verification and integrity evidence

In addition to reading the existing build records, I ran the frozen endpoint source through Lean 4.35.0-rc3 independently:

```text
lake env lean Poincare4D/AlternatingShrinking.lean
```

It exited 0 with no output, warnings, or errors. A separate audit imports the endpoint, prints the axioms of both public theorems, and prints the two crucial definitions. Both theorems report only `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx` or additional theorem axiom.

The commands, exit codes, logs, and hashes of the 15 source files read for this chain are in `research/sphere_shrinking_semantic/verification.json`, `kernel.log`, `axioms.log`, and `AxiomAudit.lean`. Those source hashes were checked before and after the independent checks and are unchanged. The four direct dependency hashes also match the endpoint author's frozen verification record. The earlier finite build/audit and endpoint build/audit records remain available in `research/finite_admissible_shrinking` and `research/alternating_shrinking`.

No correction or source edit is requested by this audit. Its acceptance is restricted to the explicit sphere-shrinking statement above and the actual finite/closed-neighborhood/recursive-limit assembly that proves it.
