# DS-024 (desktop) — corrected contract after the spec feedback

Supersedes the draft in `DS-024-FORMAL-TO-PARTIAL.md`.  Reads: integration `a9700a8c`
`coord/handoffs/DS024-SPEC-FEEDBACK-20261019.md`; source
`research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt`.

## Corrections accepted (all five)

1. **Parameter space is fixed**, `A := Unit`, unchanged across every spatial stage; `Fin n` is *not*
   a parameter space and `n = 0` would be vacuous.  Spatial stages are indexed `j`, never used as the
   parameter.
2. **Holes are finite families of whole closed 4-balls**, not finite point sets: each chart stage
   produces `m : ℕ`, `c : Fin m → OpenPartialHomeomorph E4 P` with `closedBall 0 2 ⊆ (c i).source`,
   the radius-2 carriers pairwise disjoint, and the omitted set is the whole
   `⋃ i, c i '' closedBall 0 1`.  Per-stage finiteness is not global local finiteness — the union over
   all stages must be locally finite.  Holes do **not** need to avoid their own centres (the centre
   lies in its own hole); what must be avoided is the already-protected old domain/old holes/other
   prescribed sets.
3. **The domain story**: `⋃ K_n = univ` together with "U_n is the holed domain" is wrong as stated.
   The correct form is `K_n \ (已产生洞) ⊆ U_n`, or the domain covers the actual final punctured open
   space, with the guarantee that every surviving point enters the domain at a late enough stage.
   CX108 additionally needs the chart-outside **domain inclusion** and **whole-parameter value
   preservation**, not a generic "compatible on overlaps".
4. **Formal comparison is an inductive invariant**; it cannot be extracted from CX109.  The
   single-step input must carry the old partial family *and* its real formal homotopy `H₂`; the output
   must extend the comparison and preserve the old values on one common old neighbourhood.  Lashof
   305–306 uses the comparison lifting lemma (Phillips, Lemma 21.2, source lines 749–779): two
   fibrations, two vertical homotopy equivalences, and the lifted homotopy square.
5. **Literature and chart meaning**: the holes come from **Lashof pp. 304–306** — locally finite
   coordinate cover, compact shrunken cores, finite PL patches inside a chart, handles added in
   increasing index relative to the old domain, the top-index handle leaving a small disc — *not* from
   Freedman's designs/Casson handles.  p. 306 is the comparison/stable common neighbourhood; pp.
   307–309 are the rays/tubes/simultaneous source omission (already implemented in `2da3633f`).  The
   charts are the many actual local coordinate charts of the original `M`/`P`, not one puncture-end
   chart covering all of `P`.

## Narrowed task: `exists_chart_relative_partial_step` (fixed `A := Unit`)

The step is one real finite chart stage of pp. 305–306, step 3–4, relative to one actual chart
`χ : OpenPartialHomeomorph E4 P`.  Inputs (all actual, none assumed as the desired output):

* the fixed punctured source `P` (original T2, second-countable, E4-charted topology);
* `f : C(P, E4)` and its actual `F : BundleMapRepresentative (tangentMicrobundle P)
  (tangentMicrobundle E4) f`;
* the old domain `N : Opens P`, the old regular family `g₀ : RegularFamily Unit N E4`;
* the actual chart `χ : OpenPartialHomeomorph E4 P`;
* compact sets `C K : Set P` with `hC : IsCompact C`, `hK : IsCompact K`, `hCχ : C ⊆ χ.target`,
  `hKN : K ⊆ N`;
* **the old formal comparison, separately supplied**: `b₂ : C(I × N, E4)` and
  `H₂ : BundleMapRepresentative (pullback (tangentMicrobundle N) snd) (tangentMicrobundle E4) b₂`,
  with the endpoint equations `b₂ (0,x) = g₀ ((), x)`, `b₂ (1,x) = f x`, and the endpoint
  differentials agreeing with `d g₀` and `F|N` on the actual open section neighbourhoods.

Outputs (the actual finite geometry and functions):

* `m : ℕ`, `c : Fin m → OpenPartialHomeomorph E4 P` with `closedBall 0 2 ⊆ (c i).source`, the
  radius-2 carriers pairwise disjoint, and `∀ i, c i '' closedBall 0 2 ⊆ χ.target \ K`;
* `Nplus O : Opens P` with `K ⊆ O`, `O ≤ N`, `O ≤ Nplus`, and the **old-value preservation**
  `gplus ((), x) = g₀ ((), x)` for `x : O`;
* `gplus : RegularFamily Unit Nplus E4`;
* `C \ (⋃ i, c i '' closedBall 0 1) ⊆ Nplus` (the new domain covers the part of `C` outside the new
  holes);
* the **new formal comparison** `bplus : C(I × Nplus, E4)` and
  `Hplus : BundleMapRepresentative (pullback (tangentMicrobundle Nplus) snd)
  (tangentMicrobundle E4) bplus` with endpoints `d gplus` (time 0) and `F|Nplus` (time 1),
  compared on actual common section neighbourhoods, and agreeing with `b₂/H₂` on `O`;
* the **CX108 inputs**: the chart-outside domain inclusion and the whole-parameter value
  preservation (`N \ Nplus` behaviour), so a later chart can continue the induction.

No new family, no whole-collar extension, no global `g` and no desired chart is taken as an input.

## The one precise gap (to be split by the integrator)

The step's formal-comparison output requires the **comparison lifting lemma of Phillips** (quoted in
Lashof p. 306, source lines 749–779):

> Let `p : A₁ → A₂` and `p : B₁ → B₂` be fibrations and `d₁ : A₁ → B₁`, `d₂ : A₂ → B₂` homotopy
> equivalences commuting with `p`.  Given `f₂ : S^p → B₂`, `g₁ : S^p → A₁` and a homotopy `h₂` of
> `d₂ f₂` to `p g₁`, there exist `g₂ : S^p → A₂` and a homotopy `h₁` of `d₁ g₁` to `g₂` with
> `p g₂ = g₁` and `p ∘ h₁ = h₂`.

**The library contains no fibration/homotopy-lifting API**: no `IsFibration`/`SerreFibration`, no
`HomotopyLifting` structure, no comparison-lifting lemma anywhere in the shared formal trees (grep
over all `stable435/formal` and the research trees finds none).  The microbundle API has
`BundleMapRepresentative`, `Microbundle.IsTrivial`, `tangentMicrobundle`, pullbacks and germs, but no
lifting property.

Decision requested: either (a) the integrator/Codex supplies the comparison lifting as its own task
(with the exact statement above and the Lashof p. 306 citation), or (b) DS-024 states the single-step
producer **conditionally** on a comparison-lifting parameter and keeps everything else actual.  I will
not assume the lifting property as a black box inside the step, and I will not restate the desired
extension as an input.

## Nonempty calibration

The calibration must be a real one: the original Euclidean chart `χ = id` on an open ball, one compact
4-ball core `C`, an old domain `N` containing a neighbourhood of its boundary, the identity germ as the
old `g₀` (on the corresponding identity regular family) and the identity old comparison — with the
inputs checked explicitly, not asserted.

## Preserved side result: the metric-hole producer (and a genuine injectivity finding)

`research/git_deepseek/DS-024-formal-to-partial/Holes.lean` (preserved; **not** extended — the
feedback stops the arbitrary-small-ball branch):

* `exists_suitable_holes` — open thickenings `U` with pairwise disjoint closures inside prescribed
  balls `ball (f i) (ε i)`, and compact closed-ball holes `D i ⊆ U i` containing their own centre and
  avoiding the other centres, all locally finite; via the merged
  `DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings`; axioms standard.
* **Finding**: the literal contract shape without `Function.Injective f` is **false**.  Local
  finiteness of the singleton family does not force distinct centres (any family over a finite index
  is locally finite), and two indices with the same centre admit no disjoint `U`s — formalised as
  `DS024.exists_suitable_holes_without_injective_false` / `repeated_centre_not_separable`.
  So injectivity of the centre family is a genuine hypothesis of any hole producer.
* Compactness is real work: `{p}ᶜ` is open in `M`, so a large closed ball in the punctured space is
  not compact; the construction forces `r i < dist (f i) p` so each hole is closed in the compact `M`.

This is the **metric** form.  The corrected contract's holes are the **chart** form
(`c : Fin m → OpenPartialHomeomorph E4 P` with `closedBall 0 2 ⊆ (c i).source`, radius-2 carriers
pairwise disjoint, omitted set the whole `⋃ c i '' closedBall 0 1`); the metric producer is a
supporting ingredient, not the deliverable, and will not be expanded further.

## Verification of the gap against the existing lifting tasks (round 116)

Checked the registry's existing lifting-related deliverables before claiming the gap:

* `CX103-LIFTING` / `all_local_horn_lifting` — `HornExtensionOn`, `of_cubical`, `index_zero`: *cubical
  horn extension*, not fibration comparison lifting;
* `CX106-HANDLE-NEIGHBORHOOD-LIFTING` / `handle_neighborhood_lifting` — `exists_compression`,
  `cubical_extension`: handle-neighbourhood compression and cubical extension, not a fibration
  homotopy-lifting square;
* `CX114-FORMAL-DISK-COMPARISON` — representative-level formal disk contraction, not the lifting of a
  homotopy through two fibrations.

None of them states or proves Phillips' Lemma 21.2.  The gap report therefore stands: the comparison
lifting is genuinely absent, and it is the single obstruction to the formal-comparison half of
`exists_chart_relative_partial_step`.  The geometric half (finite chart holes, the new domain and the
old-value preservation) does not need it and is being implemented separately.

## CONTRACT CORRECTION 2 (round 116): the literal covering shape is FALSE

The geometric worker found a genuine counterexample to the contract shape as written.  The argument:

1. `c i '' closedBall 0 1 ⊆ c i '' closedBall 0 2`, so the radius-1 carriers are pairwise disjoint
   too; each is compact and **connected** (image of a closed ball under a homeomorphism).
2. Hence `C \ K ⊆ ⋃ i, c i '' closedBall 0 1` forces `C \ K` to be a finite union of pairwise
   disjoint compact connected sets.
3. In the intended construction (`c i = χ ∘ (affine chart)`, formalised), each carrier is
   `χ '' closedBall (y i) (s i)` — a metric ball.  In the model any metric ball containing the unit
   sphere contains the centre `0` (`-y/‖y‖` is at distance `‖y‖ + 1`).
4. Therefore for `χ = id` on `E \ {0}`, `C = sphere 0 1`, `K = ∅`, the conclusion is **false**.

**Correction**: the step must use one of

* (1) `C \ K` a finite union of compact pieces with positive pairwise separation, each contained in a
  safe chart ball — exactly the model pre-hole data the worker's transfer lemma consumes; or
* (2) the covering restricted to a **prescribed finite list of core points/handles** (one chart ball
  per point), which is what Lashof pp. 305–306 actually supplies.

The worker has implemented the transfer lemma
`exists_finite_chart_holes_of_model_holes` (model pre-holes ⇒ the four chart conjuncts) and the
domain/old-value lemma `exists_domain_and_old_values` (with the restriction regularity proved via
`RegularFamily.comap` along an open embedding, not assumed), plus the affine chart
`ballChart χ y s` with the exact carrier formula.  The corrected step's geometric input is therefore
the **model pre-hole list** (centres, radii, doubling conditions), not an arbitrary compact covering.
This correction is reported for the integrator's decision; the step contract is updated accordingly.

## Geometric half delivered (round 116, receipt `DS-024-CHART-HOLES/20261018T194401Z`)

`research/git_deepseek/DS-024-formal-to-partial/ChartHoles.lean` — **53 owned declarations**, standard
three axioms, no `sorry`:

* `affineHomeomorph`, `ballChart χ y s` and the exact carrier formula
  `ballChart χ y s '' closedBall 0 r = χ '' closedBall y (s * r)`;
* **`exists_finite_chart_holes_of_model_holes`** (+ the exact `{p}ᶜ` manifold-signature corollary):
  model pre-holes (doubled balls inside `χ.source`, `χ`-images avoiding `K`, doubled balls pairwise
  disjoint, radius-`s` images covering `C \ K`) ⇒ the four chart conjuncts
  (`closedBall 0 2 ⊆ source`, radius-2 carriers pairwise disjoint, carriers inside `χ.target \ K`,
  radius-1 carriers covering `C \ K`);
* **`exists_domain_and_old_values`**: `H = ⋃ c i '' closedBall 0 1` is closed, `Nplus = N \ H` is an
  open subdomain with `K ⊆ O`, `C \ H ⊆ Nplus`, and `gplus` restricts `g₀` with **definitionally**
  preserved values on `O` (`RegularFamily.comap` proves the restriction's regularity, not assumed);
* `calibration_model_chart_holes` — explicit identity-chart calibration with every hypothesis checked
  (`C = closedBall 0 1`, `K = ∅`, one chart ball `s = 1`);
* `isClosed_iUnion_chartBalls`.

The module's docstring records the corrected contract (the pre-hole data, not an arbitrary compact
covering).  Honest limits, all documented in the file: no producer of the model pre-holes from a finite
`C \ K` (construction known; the `Fin`-enumeration/per-point-safe-radius bookkeeping did not fit the
budget) and no fully formal no-go (needs `convex_closedBall`/sphere connectedness, absent from the
object bank).  The `DS024.RegularFamily` mirror must be replaced by the project's
`LashofHandleContract.RegularFamily` on import (identical fields; `comap` and `exists_domain_and_old_values`
should transfer by `convert`/`rfl`, not yet checked).

## Feasibility note on the comparison lifting (round 117)

The bank **does** contain the homotopy API:
`Mathlib.Topology.Homotopy.Basic` (`Homotopy`, `HomotopyEquiv`, refl/symm/trans/comp) and
`DifferentialGeometry.Topology.Homology.Relative.HomotopyInvariance`.  What it does **not** contain is
fibration theory: no `IsFibration`/`SerreFibration`, no homotopy lifting property, no comparison
lifting.

Two observations that may make the needed instance much smaller than the general Phillips lemma:

1. **The microbundle in the actual consumer is trivial**: `ActualPunctureLocalRegular` obtains
   `(actualPunctureTangent p).IsTrivial` from `actualPunctureTangent_isTrivial h p` and pulls it back
   along `snd`.  For a **trivial** microbundle the fibration is a product projection, and Phillips'
   square reduces to an elementary product homotopy-lifting statement, which the existing
   `Homotopy`/`HomotopyEquiv` API can express.
2. The handle extension only needs the lifting over the **model** handle (a product
   `D^k × E^{4-k}`-type domain inside one chart), so the fibres are Euclidean and the vertical maps
   are the derived handle maps, not arbitrary fibrations.

So the precise request to the integrator is: *either* the general Phillips comparison lifting as its
own task, *or* the **trivial-microbundle instance** (which is what the actual consumer uses), stated
over the existing homotopy API.  I am not assuming either inside the step.

## RETRACTION (round 117): the product-lifting inference is wrong

My note "Feasibility note on the comparison lifting" (commit `91b53985`) claimed that because the
microbundle is trivial, Phillips' comparison square reduces to a product homotopy lifting.  **That is
retracted.**  Per Codex's source-checked contract
(`07e4568d:research/git_codex/comparison_lifting/SourceContract.md`, primary source
`lashof_aarhus1970_pp282_355.pdf`, printed p306 = PDF page 25, internal header 21.24): the lemma is
about **Kan fibrations of formal restriction complexes** (printed p295 Theorem A) and **of
regular-family restriction complexes** (printed p296 Theorem B) — simplicial-set objects with face and
degeneracy operators, not topological mapping spaces and not product projections.  Triviality of the
tangent *microbundle* says nothing about the restriction map of the regular/formal germ complex.

The comparison lifting is accepted by Codex and is **not** my task.  I will not implement a
Hurewicz/product substitute.

## CORRECTION (round 117): the original contract is weaker than the one I strengthened

The original DS-024 contract asked for `C \ H ⊆ Nplus` — the part of the compact core outside the
**holes** is contained in the new domain — together with a **genuine extension** of the old regular
family `g₀` to the larger domain.  It never required the whole `C \ K` to be covered by holes.  I
strengthened it into "`C \ K` is entirely covered by holes", and then took `Nplus = N \ H`,
`gplus = g₀|Nplus` — which only *shrinks* the domain and does **not** perform the extension.  The
counterexample the geometric worker found refutes **my strengthened version**, not the original
contract.  Consequences:

* the phrase "geometric half closed" is withdrawn;
* `Nplus = N \ H` with the restricted `g₀` is **not** the contract's output (the extension is the
  whole point of the step);
* the pre-holes framework is **not** to be extended further.

## What the geomer half *does* give (kept, not overclaimed)

`ChartHoles.lean`'s transfer lemma and the chart machinery are usable ingredients (the chart
construction `ballChart`, the exact carrier formula, the transfer from model pre-holes to the four
chart conjuncts, the closedness of the hole union, and the calibration).  They are **not** the
step's output and do not by themselves extend `g₀`.
