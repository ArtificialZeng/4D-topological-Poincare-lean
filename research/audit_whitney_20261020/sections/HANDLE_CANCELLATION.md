# Whitney moves → 2/3 handle cancellation → actual proper product

Audit scope: static dependency/statement audit by Codex `/root/actual_common_end_cut`. No original mathematical source, proof architecture, completion estimate, or task allocation was changed. No library was rebuilt. This section does not assert a new Whitney theorem or cancellation theorem.

## Decisive findings

1. The reference has a substantive smooth Whitney/cancellation chain in source, but its producers of an embedded Whitney disk/chart, reduction to one geometric intersection, middle-index cancellation, and h-cobordism strip all require **`h6 : 6 ≤ n`**. Here `n` is the dimension of the cobordism manifold, not the dimension of a handle core. The actual capped cobordism has real model rank **5**. This chain cannot be instantiated at the actual `n = 5`.
2. Algebraic cancellation and geometric cancellation are different declarations. `BlockConfig.count` is the signed Sard-zero count; `zerosCard` is the number of actual zeros. `exists_unit_count` produces algebraic absolute count one; `exists_single_zero` produces geometric cardinality one, and the latter calls `whitney_pair_removal h6`. Thus algebraic unimodularity is not a proof that a 2-handle and 3-handle meet at only one geometric point.
3. Dimension-independent cancellation code consumes a **geometrically cancelling pair**. The definition contains an actual gradient strip, a unique zero ray, and surjectivity of the derivative. These geometric hypotheses are not derived merely by supplying an algebraic count.
4. The actual-W endpoint remains explicitly conditional on `CappedCylinder U ≃ₜ P × unitInterval`. The local and ordered handle-attachment modules do not prove cancellation of those handles or this global proper product. Their own statements and proof bodies are consistent with that boundary.
5. Official-4.35 object files for the reference `MiddleWhitney`, middle `Cancellation`, and `HCobordism` were unavailable in the inspected banks. They are therefore recorded **SOURCE_ONLY**, not as freshly kernel-verified reference results. Actual endpoint and actual handle-consumer signatures did load and pass transitive axiom queries on existing objects.

## Evidence and exact signatures

All universe/typeclass/implicit arguments of the **loaded actual declarations** are printed with `#check @...`, `pp.explicit = true`, and `pp.universes = true` in:

- `../handle_cancellation_probe/build/CanonicalSignatures-002.log` — official 4.35, exit 0, zero warnings; canonical actual product endpoint, end adapter, and actual dimension 5.
- `../handle_cancellation_probe/build/LocalSignatures-002.log` — official 4.35, exit 0, zero warnings; original actual-W whole-upper consumer and ordered interior attachment declarations.

Every queried loaded declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`. This is a transitive axiom query on the imported proof objects, **not** a fresh compilation of the library source. Receipt JSON files contain exact commands, current probe-source SHA-256, elapsed time and environment. `LocalSignatures-deps.json` records direct object paths, resolved realpaths and hashes; `canonical-deps.json` records the canonical endpoint object. The canonical endpoint object resolves to the existing stable435 formal object through the accepted compatibility overlay.

The reference import failure is independently reproducible with `ReferenceImportProbe.lean`, `compile-fresh.py ReferenceImportProbe`, and `build/ReferenceImportProbe-001.json/log`. Earlier failed probes are retained as diagnostic history; they are not accepted validation receipts. In particular an initially invalid `pp.width` option was removed before the two accepted runs above.

For unavailable reference declarations, the **literal complete source statements** are preserved in `../handle_cancellation_probe/REFERENCE_STATEMENTS.md`. Section-context variables are specified below. No fake declarations, axioms, `sorry`, or stubs were introduced to make them load. Source hashes are in `reference-sources.json`; missing object status is in `verification.json`.

## Reference chain, including its uneliminated inputs

Let `DG := DifferentialGeometry.Topology`. Reference source root is:
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/`.

The manifold declarations have context `{n : ℕ} {H : Type uH} [TopologicalSpace H] {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]`. The `BlockConfig` Whitney producers additionally have `{I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] {f : M → ℝ} {a b : ℝ} {ℓ : ℕ}`. The `BlockConfig` cancellation file additionally assumes `[SigmaCompactSpace M]`. Local `GradientLikeStrip` Whitney declarations replace `ℓ` by `{crit : Finset M}` where appropriate. The general pair-cancellation theorems explicitly require `[SigmaCompactSpace M] [DecidableEq M]`. These are source contexts, not a claimed successful elaborator reconstruction of unavailable constants.

| Fully qualified declaration | Source / role | Status for actual 5D W |
|---|---|---|
| `DG.exists_whitney_isotopy` | `Morse/Handle/Middle/Geometry/MiddleWhitney.lean:40`. Builds a compactly supported smooth isotopy for the **already standardized** sets `whitneyA m r`, `whitneyB m r`; requires `1 ≤ r`, `r + 2 ≤ m`, `η > 0`. | **SOURCE_ONLY; conditional local tool.** At level dimension `m=4`, `r=2`, its numerical conditions hold. It does not produce a Whitney disk or identify arbitrary actual spheres with those standard sets. |
| `DG.dimH_whitney_bad_params_lt` | Same file `:2937`. Controls immersion failure, double-point coincidence, and intersection with a thin obstacle simultaneously. Requires `6 ≤ n` and obstacle bound `d + 3 < n`. | **SOURCE_ONLY; dimension BLOCKED.** Its double-point parameter domain is explicitly a product of two 2-dimensional domains (`hE4 = 4`); the strict bad-set estimate genuinely consumes `h6`. |
| `DG.exists_whitney_generic_position` | Same file `:4615`; relative perturbation in the same regular level, preserving a given embedded part and avoiding a thin set. | **SOURCE_ONLY; dimension BLOCKED** by `6 ≤ n`. |
| `DG.GradientLikeStrip.WhitneyDisc` | Same file `:6443`. Data include an open neighborhood of the half disk, smooth map, injective differential, injectivity on that neighborhood, actual level equation, exact intersections with the two actual spheres, transversality and specified corners. | **A data structure, not an existence theorem.** A topological disk alone does not supply its smooth-immersion fields. |
| `DG.GradientLikeStrip.exists_whitney_embedding` | Same file `:10826`; derives an injective immersed disk from collar/smoothing data by the preceding generic-position producer. | **SOURCE_ONLY; dimension BLOCKED** by `6 ≤ n`; exact remaining input list is in the source snapshot. |
| `DG.BlockConfig.exists_whitneyDisc` | Same file `:14610`. Takes actual two distinct Sard zeros, simple connectivity of the level and the two specified borderline complements, and produces the actual `WhitneyDisc`. | **SOURCE_ONLY; dimension BLOCKED** by `6 ≤ n`, plus `2 ≤ ℓ`, `ℓ+3 ≤ n`. |
| `DG.BlockConfig.exists_whitneyChart` | Same file `:14736`. Additionally takes opposite Sard signs and chart-radius inequalities; produces a full collar chart identifying both actual spheres with the standard Whitney sets. | **SOURCE_ONLY; dimension BLOCKED** by `6 ≤ n`. |
| `DG.BlockConfig.whitney_removes_pair` | Same file `:14802`. Given that actual collar chart, a supported local map removing the model intersections, a realizing vector perturbation, and a modified gradient-like strip, proves count unchanged and actual zero count decreased by two. | **SOURCE_ONLY; certificate consumer.** It lacks `h6` itself because the missing geometry is already supplied among its arguments. |
| `DG.BlockConfig.count_surjective` | `Morse/Handle/Middle/Homology/MiddleHandleHomology.lean:5695`. From relative homology vanishing obtains surjectivity of the signed-count matrix. | **SOURCE_ONLY; algebraic result.** No geometric intersection cancellation follows directly. |
| `DG.BlockConfig.exists_unit_count` | `Morse/Handle/Middle/Cancellation.lean:1812`. Actual slides yield a pair with `(B.count p q).natAbs = 1` from the gcd/row condition. Requires `2 ≤ ℓ`, `ℓ+3 ≤ n`, transverse configuration, path-connected bottom. | **SOURCE_ONLY; algebraic unit-pair producer.** It is not `zerosCard = 1`. |
| `DG.BlockConfig.whitney_pair_removal` | Same file `:1428`. Preserves signed count, removes exactly two actual zeros, calls the Whitney chart/isotopy/realization chain. | **SOURCE_ONLY; dimension BLOCKED** by `6 ≤ n`. |
| `DG.BlockConfig.exists_single_zero` | Same file `:1777`. Repeats pair removal until algebraic absolute count one becomes geometric zero cardinality one. | **SOURCE_ONLY; dimension BLOCKED** by `6 ≤ n`. This is the decisive algebraic-to-geometric bridge. |
| `DG.BlockConfig.exists_isolated` | Same file `:1536`. From transverse `zerosCard = 1`, isolates a literal cancelling pair in a smaller strip. | **SOURCE_ONLY; geometric-certificate consumer.** Its `hone` is the geometric cardinality, not an algebraic count. |
| `DG.isCancellingPair` | `Morse/Cancellation/CancellingPair.lean:18`. See exact definition below. | **Definition, not proof of existence.** |
| `DG.exists_cancel_pair` | `Morse/Cancellation/FirstCancellation.lean:12`. From an `isCancellingPair` proves a modified Morse strip with no critical points. | **SOURCE_ONLY; valid local cancellation conditional on the full geometric pair.** No `h6` is needed after that input is supplied. |
| `DG.middle_target` | `Morse/Handle/Middle/Cancellation.lean:1848`. Homology → unit count → one geometric zero → isolated pair → cancellation. | **SOURCE_ONLY; dimension BLOCKED** by `6 ≤ n`; simply connected strip/ends and relative homology hypotheses remain explicit. |
| `DG.product_of_middle_indices` | `Morse/Handle/MiddleHandles.lean:14`. Finite critical-point induction using `exists_middle_cancel_step`, followed by regular-interval transport. | **SOURCE_ONLY; dimension BLOCKED** by `6 ≤ n`. Output is a smooth ambient diffeomorphism moving sublevels/levels, not yet the noncompact boundaryful actual product. |
| `DG.hcobordism_strip`, `DG.hcobordism_strip_of_homotopyEquivInclusion` | `Cobordism/HCobordism.lean:14,67`. Compact smooth strip with simply connected strip/ends, relative homology or homotopy-equivalence inclusion. | **SOURCE_ONLY; dimension BLOCKED** by `6 ≤ n`; additionally boundaryless ambient model and compact strip. Not the actual proper 5D theorem. |

The exact `isCancellingPair` content includes: a Morse strip; precisely the two critical points; adjacent indices and ordered values; an actual gradient-like strip; positive scale and actual chart-size inequalities; regular middle level control; a Sard zero `w₀`; every other zero lying on its positive ray; and surjectivity of the Sard-map derivative at `w₀`. These are geometric data, not synonyms for an invertible boundary matrix.

### The actual 2/3 dimension check

For a 5-dimensional cobordism, index-2/index-3 handle cancellation is governed by two 2-dimensional spheres in a 4-dimensional regular level. Their isolated transverse intersections can have algebraic cancellations while still having multiple geometric points. The reference's standard-model isotopy is compatible with a supplied 4D Whitney chart, but the theorem constructing that chart uses `h6`. Its general-position double-point estimate cannot be silently specialized by replacing `6 ≤ n` with `5 ≤ n`.

Moreover the reference `WhitneyDisc` requires a **smooth** embedded disk and the final reference outputs are smooth diffeomorphisms. The original Freedman target and actual proper-product input are **topological homeomorphisms**. A future topological DET output must be matched to an appropriate topological cancellation interface; it cannot be inserted as a smooth `WhitneyDisc` by typeclass inference or renaming.

## Actual-W consumer trace (kernel-loaded)

Canonical source root:
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Proper/`.

- `Poincare4D.ActualProductConsumer.poincare_of_actual_smoothing_and_bare_proper_product` (`ActualBareProductConsumer.lean:22`) has no Whitney/cancellation producer in its body. Its explicit `product` argument is quantified over the **same** actual `U`, selected compatible puncture atlas, smooth puncture/cap/W, second countability, W simple connectivity, simple connectivity at infinity, actual proper end-equivalence data, exact native boundary identity/disjointness/no-side-boundary, and model rank 5. Its conclusion argument is `Nonempty (CappedCylinder U ≃ₜ P × unitInterval)`. The body calls `product U c ...` and restricts the resulting homeomorphism to the top end. **BLOCKED at that explicit product input**. The theorem also retains a syntactic smoothing input; newer independent smoothing producers are outside this audit and are not declared missing here.
- `Poincare4D.ActualProductConsumer.endRespectingProduct_of_unmarked` (`BoundaryEndAdapter.lean:146`) proves end matching **from a supplied bare product homeomorphism**. It does not manufacture the product or cancel handles.
- `Poincare4D.CappedBoundary.four_dimensional_model_finrank` (`CappedBoundary.lean:71`) confirms the actual model rank is 5. It supplies the dimensional datum to the endpoint, not a proof of `6 ≤ 5`.
- `Poincare4D.OrderedInteriorSlabs.exists_actual_joint_handles_and_ordered_slab_attachments` (historical `research/terminal_codex_wave_20261018/proper_joint_handles/resume-012/ActualOrderedSlabAttachments.lean:50`) proves actual smooth proper Morse / local handles / regular gaps / iterated **attachment** data, conditional on the supplied compatible smoothing. In its bounded ordered-slab property, `f₀` and `f₁` are assumed to have no end critical point in that slab. It does not assert removal of all handles, a Whitney trick, or W ≃ P×I.
- `Poincare4D.OrderedInteriorSlabs.OrderedSlabData.homeomorph` (`OrderedSlabAttachment.lean:110`) identifies a recursively built quotient of **attached cells** with the original upper sublevel. The attached cells are retained; this homeomorphism is not a cancellation statement.
- `Poincare4D.AllStrataCommonCut.CutFamily.WholeUpperComparison` (`C/research/git_codex/all_strata_common_cut_attachment/WholeUpperComparisonContract.lean:28`) stores a homeomorphism from the literal same-cut union to the entire upper sublevel, preserves both native ends setwise, and fixes an actual deep lower sublevel. Its `entireUpper` (`:41`) composes that **supplied structure** with the proved actual adjunction realization. **BLOCKED at `G : T.WholeUpperComparison η`** until the ongoing rounding/flow producer is completed. Even producing it finishes a handle crossing, not cancellation or the global proper product.

## Named missing actual producer and non-circularity check

**MISSING:** a theorem on the original actual 5D W which constructs the required 4D middle-level Whitney/DET geometry with the correct boundary/proper controls, turns the actual algebraic handle data into genuine geometrically cancelling 2/3 pairs (or supplies an independently verified topological replacement), and constructs compatible proper products along an exhaustion.

**MISSING:** an actual producer discharging the `product` parameter of the canonical endpoint. Compact regular-slab products, finite quotient realizations, and local crossing comparisons do not supply it. An assumption already containing W ≃ P×I, a structure whose field is the desired cancellation, or an invocation of the high-dimensional result using a false dimensional premise cannot count as that producer.

No imported actual declaration in the probes claimed this missing step was complete. The bounded new end-pair work preserved before this audit only concerns local crossing geometry and is not counted as Whitney cancellation.

## Build limitations retained rather than hidden

The reference high-dimensional chain has no available official-4.35 object here, so this audit does **not** certify its source currently compiles, nor does it label it mathematically invalid. The exact obstacle for reusing it at n=5 is visible already in its source statements. No attempt was made to rebuild its many-thousand-line dependency closure. The original theorem remains the established human theorem being formalized; missing library producers are not mathematical open problems.
