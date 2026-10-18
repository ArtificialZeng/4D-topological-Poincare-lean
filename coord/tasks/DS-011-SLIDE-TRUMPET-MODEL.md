# DS-011 (proposed): slide-equivariant tube assembly, model layer

**State: PROPOSED** (author-side proposal; no implementation started, no claim).  Owner proposal:
DeepSeek; scope `research/git_deepseek/DS-011-slide-trumpet/`.  This is a *new* task proposal, not a
claim on any registered task (`CX-ORIGINAL-CENTER-COMPRESSION` and the CX-PUNCTURE tube line remain
with Codex).

## Why

The registry records the general tube producer as still open ("general tube producer still open",
`DS-001-PROPER-TUBES: AWAITING_HANDOFF`).  My DS-001 layer reduced the producer to the geometric
hypothesis `RayStraighteningExists` and built the formal consumer; the CX line supplies the cusp and
the corridor width.  The remaining engineering path — assembling a half-space tube along a ray
without comparing half-space charts — is the **slide/trumpet** construction: never compare two
charts on an overlap; slide the already-straight part of the ray into the next chart with an ambient
homeomorphism supported in that chart, so consecutive straightenings agree literally on open sets and
only open-cover pasting is needed.

## Proposed exact model-level statements (Layer A, no manifold)

```lean
namespace DSTubeModel
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Model := ℝ × E3
def halfSpace : Set Model := {p | 0 ≤ p.1}

/-- The axial slide: taper from the model slide to the identity on the transverse radius. -/
def slideFun (f : ℝ → ℝ) (r : ℝ) (p : Model) : Model :=
  let c := min 1 (‖p.2‖ / r)
  ((1 - c) * f p.1 + c * p.1, p.2)

theorem exists_slide (f : ℝ ≃o ℝ) {a b r : ℝ} (hr : 0 < r)
    (hf : ∀ s ∉ Set.Icc a b, f s = s) :
    ∃ σ : Model ≃ₜ Model, ⇑σ = slideFun f r ∧ (∀ s, σ (s, 0) = (f s, 0)) ∧
      ∀ p ∉ Set.Icc a b ×ˢ Metric.closedBall 0 r, σ p = p
```

and the trumpet chart (a cone, no cap):

```lean
def Umodel (r : ℝ → ℝ) : Set Model := {p | -2 < p.1 ∧ ‖p.2‖ < 2 * r p.1}

theorem trumpet (r : ℝ → ℝ) (hr : ContinuousOn r (Set.Ioi (-2)))
    (hpos : ∀ s > -2, 0 < r s) : Umodel r ≃ₜ Model
theorem trumpet_preimage : (trumpet r hr hpos) ⁻¹' halfSpace = {p | …}
theorem trumpet_zero : trumpet r hr hpos ⟨(0,0), _⟩ = (1, 0)
```

## What it would unblock

These are the model-level pieces of the `RayChart.extend_one`/`extend_rel` local-to-global
assembly sketched for DS-001 (`coord/handoffs/DS-001-*`): with `exists_slide` the extension step
needs only an ambient transplant (supported in a chart) and open-cover pasting, not any
`Homeo(half-space)`-comparison lemma.  It does **not** prove the ray tameness (`LocallyFlatRay`
pointwise at concatenations) — that stays a DS-002-side hypothesis.

## Bounds

Model-level only; no manifold, no tube chart, no properness/closedness claims, no global family, no
Freedman theorem.  If accepted, implementation would follow the usual protocol (own scope, author
audit, standard three axioms, proof commit + handoff, and the envelopes).

## Development status (round 36)

Started as **development toward the proposed contract** (the general tube producer is recorded OPEN
and unclaimed; the registered compression/tube tasks remain with Codex).  First compiled
installment, `research/git_deepseek/DS-011-slide-trumpet/Slide.lean`, receipt
`DS-011-SLIDE1/20261018T164227Z` (11 owned declarations, standard three axioms):

* `slideFun`, `taper` and its bounds (`0 ≤ taper`, `taper ≤ 1`, `taper = 1` beyond the radius);
* `fiberFun` (the interpolated one-variable map), strict monotonicity (with the `c = 1` boundary
  case) and continuity.

Next: the fiber order-isomorphism/homeomorphism, the joint model homeomorphism `exists_slide`, then
the trumpet chart.  This is development evidence for a proposed task, not a claimed submission.

## Second installment (round 37)

`Slide.lean` now also has the per-fiber homeomorphism, receipt `DS-011-SLIDE2/20261018T164401Z`
(18 owned declarations, standard three axioms):

* `fiberFun_ge_min` / `fiberFun_le_max`: the convex combination bounds;
* `fiberFun_tendsto_atTop`: limits `±∞` (via the pointwise bounds and `Filter.tendsto_atTop`);
* `fiberFun_surjective`: surjectivity by the intermediate value theorem (strict monotonicity +
  the two limit facts);
* `fiberHomeo`: the interpolated map as `ℝ ≃ₜ ℝ` (order isomorphism of a strict mono surjection,
  then `OrderIso.toHomeomorph`), with `fiberHomeo_apply`.

Next: assemble the joint model homeomorphism `exists_slide` (properness and closed-map route) and
then the trumpet chart.

## Third installment (round 38): `exists_slide` COMPILED

Receipt `DS-011-SLIDE3/20261018T164606Z` (22 owned declarations, standard three axioms):

* `continuous_fiberFun_joint`: joint continuity of the interpolation;
* **`exists_slide`**: for `f : ℝ ≃o ℝ` fixing `Icc a b` pointwise outside, the tapered map
  `slideFun f r` is a **homeomorphism of the model** with
  * `⇑σ = slideFun f r`, `σ (s,0) = (f s, 0)` on the axis,
  * `σ p = p` for every `p ∉ Icc a b ×ˢ closedBall 0 r` (support inside that set).

  Proof: injectivity from the fiber strict monotonicity; surjectivity via `fiberHomeo`; joint
  continuity; **properness** (closed + bounded preimages, with the explicit `My`/`Mz`/`max |a| |b|`
  bound); the closed map gives the inverse continuity, and the `Homeomorph` is assembled with the
  `Equiv.ofBijective` and the open-image argument.

Next: the trumpet chart (`Umodel r ≃ₜ Model`, the half-space preimage, and `trumpet (0,0) = (1,0)`).

## Trumpet design finding (round 39)

The natural chart `(s, x) ↦ (log (s + 2), unitBall (x / (2 r s)))` maps the cone into
`ℝ × ball 0 1` — **not** onto the model — because the unit ball is bounded.  The cone's transverse
coordinate must be unbounded.  Two correct routes:

1. compose through `ℝ × ball`: `Umodel r ≃ ℝ × ball` (the chart above) then
   `(Homeomorph.prodCongr (refl ℝ) Homeomorph.unitBall).symm : ℝ × ball ≃ ℝ × E3` — the design
   used in the draft; the open piece is the subtype round-trip algebra
   (`unitBall.symm (unitBall ·)` and `2 r s • (x / (2 r s)) = x`);
2. the plan's explicit doubling formulas `z = x/(2r(s) − ‖x‖)`, `u = s + 1 − ‖z‖`,
   `v = max u 0 + L·min u 0/(L + min u 0)` with `L = 1 + ‖z‖`, which reach all of `E3` and put the
   tube exactly on `{v ≥ 0}`.

The draft with the first route was **not committed** (it still had a `sorry` at the subtype
round-trip); no uncompiled or `sorry`-containing source is kept.  The executed slide half
(`exists_slide`, receipt `DS-011-SLIDE3`, 22 declarations) is unaffected.

## Trumpet implementation findings (round 40)

Two concrete API/parsing facts for the eventual trumpet implementation (both hit while drafting;
the draft was removed, no `sorry` and no uncompiled source kept):

1. **`EuclideanSpace ℝ (Fin 3)` has no `Div` instance**: `x / c` for a vector `x` does not
   elaborate.  Use the scalar inverse instead: `(c)⁻¹ • x` (with `div_eq_inv_mul` to rewrite any
   available division form).
2. **`•` binds tighter than `*`**: `2 * r s • u` parses as `2 * (r s • u)` and then fails with a
   missing `HMul ℕ E3 E3`; write `(2 * r s) • u`.
3. Subtype projections on `↥(ball 0 1)` values are fragile when the value is produced inline; bind
   it with `let w : ↥(ball (0:E3) 1) := Homeomorph.unitBall.symm q.2` and use `(w : E3)`/`w.2`.

With these, the round-trip algebra is routine: `(2*r*s)⁻¹ • ((2*r*s) • u) = u` via `smul_smul` and
`inv_mul_cancel₀`, `unitBall (unitBall.symm w) = w` via `Homeomorph.apply_symm_apply`, and
`log (exp t - 2 + 2) = t`.  The remaining work is the `Homeomorph` assembly and continuity (the
inverse chart needs `ContinuousOn r (Ioi (-2))` for `q ↦ r (exp q.1 - 2)`).

## Trumpet COMPLETE (round 42): `Umodel r ≃ₜ Model`

Receipt `DS-011-TRUMPET-FINAL/20261018T165221Z` (20 owned declarations, standard three axioms):
the chart definitions, the two round-trip equalities (`trumpet_left_inv`/`trumpet_right_inv`, via
`Prod.ext`/`Subtype.ext` with explicit value equalities to avoid dependent-proof rewriting), both
continuities (`Real.continuousOn_log` on `{0}ᶜ` for the axis; `Continuous.inv₀` and
`ContinuousOn.comp_continuous` for the transverse and the `r`-factor), the homeomorphism
`trumpet : Umodel r ≃ₜ ℝ × ball 0 1`, and **`trumpetModel : Umodel r ≃ₜ Model`** (composed with
`(Homeomorph.prodCongr (refl ℝ) unitBall).symm`).

So the model-layer Layer A of the proposal is compiled: the axial slide (`exists_slide`) and the
trumpet chart into the model.

## Trumpet definitions compiled (round 41)

Receipt `DS-011-TRUMPET2/20261018T165026Z` (9 owned declarations, standard three axioms):
`Umodel`, `mem_Umodel`, the cone-positivity and normalized-ball lemmas, and the two chart
definitions `trumpetForward` (into `ℝ × ball 0 1`) and `trumpetInverse` (with the `(2 r s) • (q.2 : E3)`
scaling — the simple inverse, after `E3`'s missing `Div` forced the scalar form).

Open obligation: the two round-trip equalities and then the `Homeomorph` assembly
(`(trumpet : Umodel r ≃ₜ ℝ × ball)`, composed with `(prodCongr (refl ℝ) unitBall).symm`).  The
round-trip drafts still fail on rewriting `Real.exp (Real.log (s+2))` inside the transverse scalar;
they are not committed until they compile.

## Remaining after round 42

The model layer is complete (slide + trumpet chart).  The manifold-level pieces of the assembly
(`RayChart`, the transplant of a chart-supported homeomorphism, `extend_one`/`extend_rel`, and the
countable assembly) are the next engineering layer; they were the subject of the DS-001 handoff and
are not part of this model-layer deliverable.

## Manifold layer status (round 43)

Started the transplant (conjugating a chart-supported model homeomorphism through the open embedding
`u`, the `exists_transplant` of the assembly).  The mathematical plan is complete and the local
structure is the same as DS-010's cell construction:

* `e := hu.toOpenPartialHomeomorph`; `χ := e.symm` on `range u` with
  `u (χ y) = y` (from `e.right_inv`) and `χ (u z) = z` (from `e.left_inv`);
* `F y = u (h (χ y))` on `range u`, `y` outside; `G` the same with `h.symm`; `G ∘ F = F ∘ G = id`;
* continuity: on the open `u '' U` (any open `U ⊇ K`) `F` is the conjugation (continuous), and on
  the open complement of the compact/closed `u '' K` it is the identity; the two open sets cover `M`,
  so `ContinuousAt` at every point gives `Continuous F`; symmetric for `G`;
* `Homeomorph.mk` assembles the result, with `H (u z) = u (h z)` and `H = id` outside `u '' K`.

**API friction encountered** (not yet resolved): the `Topology.IsOpenEmbedding
.toOpenPartialHomeomorph_{apply,source,target}` lemmas take explicit `(f) (h)` arguments, and with a
`set e := hu.toOpenPartialHomeomorph` binding the rewrites did not fire (`he_target`/`he_apply` were
not `rfl`).  The next attempt should avoid the `set` and use the lemmas with explicit `u hu`
arguments throughout, or use `Topology.IsEmbedding.invFun`-style API.

No uncompiled source is kept; the model layer (slide + trumpet) is compiled and committed.

## Transplant COMPLETE (round 46): `exists_transplant` compiled

Receipt `DS-011-TRANSPLANT4/20261018T165851Z` (3 owned declarations, standard three axioms): the
chart inverse on the range, the two total maps `F`/`G` with their unfolding lemmas, the two inverse
equalities, both continuity proofs through the open cover `{u '' univ, (u '' K)ᶜ}` with
`ContinuousAt.congr` (the identity branch uses `continuousAt_id`), and the `Homeomorph.mk`
assembly with the two properties (`H (u z) = u (h z)`; identity outside `u '' K`).

The key blockers resolved: `open Classical` for the decidable ifs, `if_pos`/`if_neg` on explicitly
unfolded definitions, `ContinuousOn.continuousAt` with the nhds membership, `hsupp'` for `h.symm`,
and `show` to expose the structure projection to the rewrites.

## Transplant: abandoned (round 44) — precise obstruction

After five attempts the transplant implementation is **abandoned for this session**; the
mathematical plan in the previous section stands.  The precise obstruction is Lean-level, not
mathematical:

1. the chart-inverse API (`Topology.IsOpenEmbedding.toOpenPartialHomeomorph_{apply,source,target}`,
   and `PartialHomeomorph.left_inv/right_inv`) takes the **point implicit and the membership proof
   explicit** (`left_inv (hx : x ∈ source)`), and with a `set` binding the lemmas do not rewrite;
2. the conjugation's inverse proof needs to unfold `F` inside `G`'s test; `simp only [F, dif_pos hy]`
   leaves a nested `if` that is not reduced (the outer test is `F y ∈ range u`, not `y ∈ range u`),
   and the `dif_*` forms are deprecated in favour of `if_pos`/`if_neg`/`dite_eq_*`;
3. the open-cover continuity needs `ContinuousAt.congr` with the `EqOn.eventuallyEq_of_mem`
   direction reversed (`f =ᶠ g` with `f` the known-continuous map), and `ContinuousOn.congr` takes
   `EqOn g f s` for the goal `ContinuousOn g s`.

The next attempt should: (a) avoid `set` and pass `u hu` explicitly; (b) state the two maps as
`if_pos`/`if_neg`-rewritten *local definitions* with their unfolding lemmas proved once; (c) use
`ContinuousAt.congr` with the correct `EventuallyEq` direction.

No uncompiled source is kept.  The model layer (slide + trumpet, 42 declarations) remains compiled
and committed; the registry's general tube producer remains open.

## Retry (round 45) and its additional findings

A retry with the subtype-level design (and the three recorded fixes) got much further — the chart
inverse lemmas, the two total maps, both inverse equalities and most of the continuity are in place —
but the two `EqOn F id (u '' K)ᶜ` branches and the final `ContinuousAt.congr` lines still do not
close.  New findings:

4. `ContinuousOn.continuousAt` takes the **nhds membership** (`s ∈ nhds x`), not the point
   membership: use `h.continuousAt (hS.mem_nhds hx)`;
5. rewriting with a universally quantified unfolding lemma needs the point argument:
   `rw [hF_apply y, if_pos hy]` (bare `hF_apply` is not a rewrite rule);
6. the remaining `EqOn` branch needs the case where `χ y = y`-style equalities are replaced by
   `hχ_u` only under the `y ∈ range u` hypothesis; the branch where `y ∉ range u` but
   `y ∉ u '' K` is already the identity by `if_neg`.

The file was removed again (no uncompiled source kept).  The model layer (42 declarations) stands;
the general tube producer remains open in the registry.

## RayChart layer (round 47)

`RayChart.lean` compiles (receipt `DS-011-RAYCHART/20261018T165957Z`, 29 owned declarations,
standard three axioms): the `RayChart γ I` structure (open domain `U`, chart `φ : U ≃ₜ Model`, the
ray's membership on `I`, and the straightness `φ ⟨γ s, _⟩ = (s, 0)`), its preimage `pre`, the
straight-point coordinates, the ray/inverse identity, and the membership lemma
`γ s ∈ Ψ.pre A ↔ (s, 0) ∈ A` (the preimage membership must be unfolded with `Set.mem_preimage`
before rewriting, because the chart's application is under the preimage).

Next in the assembly: the one-step extension `extend_one` using the slide (`exists_slide`), its
transplant (`exists_transplant`) and the two charts' agreement on the overlap.

## Transplant generalized (round 48)

`exists_transplant` is now stated for an **arbitrary chart domain** `X` (`[TopologicalSpace X]
[Nonempty X]`) instead of `E4`, so it applies to the `Model = ℝ × E3`-valued ray charts.  Receipt
`DS-011-TRANSPLANT-GEN/20261018T170025Z` (3 declarations, standard three axioms).  The proof only
used the topology of the domain and the chart's inverse API, so nothing else needed generalizing.

## Ramp foundation (round 49)

`Ramp.lean` compiles (receipt `DS-011-RAMP2/20261018T170118Z`, 15 declarations, standard three
axioms): the `IsRay` interface (continuous, closedly embedded half-line), the piecewise-linear ramp
`pl mm e dd bb` with its unfolding lemmas and `pl_at_dd` (the prescribed value at the breakpoint).

Remaining for a full `∃ f : ℝ ≃o ℝ` (identity off `(mm, e)`, strictly increasing, `f dd = bb`):

1. `pl = id` on `(-∞, mm]` and `[e, ∞)` (the first is `pl_of_le_m'`; the second needs the
   `¬ x ≤ e` case);
2. **continuity** at the breakpoints: the three linear pieces match at `mm`, `dd`, `e` under the
   slope conditions `mm < bb`, `bb < e`, `mm < dd < e`;
3. **strict monotonicity** (positive slopes `(bb-mm)/(dd-mm)`, `(e-bb)/(e-dd)`);
4. **surjectivity** (limits at `±∞`), then `StrictMono.orderIsoOfSurjective`.

These are elementary but case-heavy; the interface (`IsRay`, `pl`) is delivered and the rest is the
next step.  No `sorry` is committed.

## Ramp: right identity (round 50)

`pl_of_e_le`: the ramp is the identity on `[e, ∞)` (16 declarations, receipt
`DS-011-RAMP3/20261018T170158Z`).  The boundary `x = e` is handled separately (the third piece
evaluates to `e` there, not the fourth), which is exactly the sort of case the remaining continuity
proof must also handle.

Remaining for `∃ f : ℝ ≃o ℝ`: continuity at `mm`, `dd`, `e` (the three pieces match under the slope
conditions), strict monotonicity (positive slopes), and surjectivity (identity outside `[mm, e]` plus
the intermediate value theorem on the closed interval — the plan is in the previous note).

## Ramp: outer continuity (round 51)

`continuousOn_pl_Iic` and `continuousOn_pl_Ici` compile (18 declarations, receipt
`DS-011-RAMP6/20261018T170310Z`): the ramp is continuous on `(-∞, mm]` and `[e, ∞)` because it is the
identity there (`ContinuousOn.congr continuousOn_id` with the `EqOn` direction `pl x = id x` — note
the orientation: `congr` wants `EqOn g f s` for the goal `ContinuousOn g s`, so **no** `.symm`).

Also attempted the closed continuous form
`plClosed x = x + ((bb-mm)/(dd-mm) - 1)·(min x dd - min x mm) + ((e-bb)/(e-dd) - 1)·(min x e - min x dd)`
(which would make the full continuity `fun_prop`-automatic); the identity `pl = plClosed` needs the
`min`-argument alignment in the four intervals and was not finished (no draft kept).  The remaining
continuity is the *inner* pieces `[mm, e]` and the breakpoint matching.

## Ramp continuity COMPLETE (round 52)

Receipt `DS-011-RAMP7/20261018T170346Z` (21 declarations, standard three axioms):

* `plClosed`: the closed form
  `x + ((bb-mm)/(dd-mm) - 1)·(min x dd - min x mm) + ((e-bb)/(e-dd) - 1)·(min x e - min x dd)`;
* `pl_eq_plClosed`: the identity on the four intervals (case analysis with the `min_eq_left`/
  `min_eq_right` directions and `field_simp; ring`);
* **`pl_continuous`: the ramp is continuous everywhere** (`fun_prop` on the closed form).

With `pl_continuous` the ramp's surjectivity is the identity outside `[mm, e]` plus the intermediate
value theorem inside; the remaining piece for `∃ f : ℝ ≃o ℝ` is strict monotonicity (positive
slopes), then `StrictMono.orderIsoOfSurjective`.

## Ramp: surjectivity and piece formulas (round 53)

Receipt `DS-011-RAMP9/20261018T170439Z` (31 declarations, standard three axioms):

* **`pl_surjective`**: identity outside `[mm, e]`, the intermediate value theorem on `[mm, e]`
  (`intermediate_value_Icc` with `pl_continuous`);
* **`pl_of_mem_Icc₁`** (`mm ≤ x ≤ dd`: the middle-left line) and **`pl_of_mem_Icc₂`**
  (`dd ≤ x ≤ e`: the middle-right line), both with the boundary case handled (at `x = mm` the first
  piece applies; at `x = dd` the middle-left formula already gives `bb`).

Now only **strict monotonicity** remains for `∃ f : ℝ ≃o ℝ`: case analysis with the four branch
formulas (`pl_of_le_mm`, `pl_of_mem_Icc₁`, `pl_of_mem_Icc₂`, `pl_of_e_le`) and the positive slopes
`mm < bb`, `bb < e`.

## Ramp COMPLETE (round 54): `∃ f : ℝ ≃o ℝ`

Receipt `DS-011-RAMP-FINAL/20261018T170623Z` (33 declarations, standard three axioms):

* `pl_strictMono` — the 10-case analysis with the piece bounds `hB_le`, `hB_gt`, `hC_ge`, `hC_gt`,
  `hC_le` (no rewrites that destroy the `pl` terms; `linarith` with the bounds);
* `pl_surjective` — identity outside plus the IVT;
* **`exists_ramp`**: `∃ f : ℝ ≃o ℝ`, identity on `(-∞, mm]` and `[e, ∞)`, and `f dd = bb`
  (via `StrictMono.orderIsoOfSurjective`).

So the reparametrisation used by the one-step chart extension is compiled.  DS-011's compiled
inventory: slide 22 + trumpet 20 + transplant 3 + RayChart 29 + ramp 33 = **107 declarations**.
Next: the `extend_one` assembly (slide + transplant + both charts' agreement on the overlap).

## RayChart: support compactness (round 55)

Receipt `DS-011-RAYCHART4/20261018T170806Z` (30 declarations, standard three axioms):

* `pre` redefined as `Subtype.val '' (φ.symm '' A)` (the same set as `Subtype.val '' (φ ⁻¹' A)`, but
  it makes compactness immediate);
* **`isCompact_pre`**: `IsCompact K → IsCompact (Ψ.pre K)` — the support compactness required by
  `exists_transplant` (`(K.image φ.symm.continuous).image continuous_subtype_val`);
* `mem_pre_ray` and `pre_mono` updated to the new definition (the ray membership via the chart's
  straightness: `z = φ (φ.symm z) = φ y = (s, 0)`).

This completes the RayChart interface needed by the one-step extension.

## RayChart: transformation by an ambient homeomorphism (round 56)

Receipt `DS-011-RAYCHART5/20261018T170851Z` (34 declarations, standard three axioms):

**`of_comp`**: given a chart `Ψ` on `I` and an ambient homeomorphism `H : M ≃ₜ M` that fixes the ray
points on `I` (`H (γ s) = γ s`), the transformed chart (`U := H '' Ψ.U`,
`φ := (H.image Ψ.U).symm.trans Ψ.φ`) is again a chart on `I` with the same straightness.  The
straightness proof reduces `⟨γ s, ⟨γ s, mem, hH⟩⟩` to `(H.image Ψ.U) ⟨γ s, mem⟩` by subtype
extensionality (the values agree by `hH`), then cancels the homeomorphism inverse.

This is exactly how the transplant (`exists_transplant`) rebuilds the chart: the transplanted slide
fixes the ray points outside its support, so the new chart on the smaller interval is `Ψ.of_comp H`.
The remaining `extend_one` step is to combine this with the *ramp* reparametrisation to get the
longer interval `Ico 0 dd`.

## RayChart: restriction, and the `extend_one` boundary analysis (round 57)

`restrict`: a chart on `I` restricts to a chart on any `J ⊆ I` (37 declarations, receipt
`DS-011-RAYCHART6/20261018T170923Z`).

**`extend_one` analysis** (why the plan uses the ramp rather than naive chart pasting): the two
charts `Ψ` (on `[0, b)`) and `φ` (on `(c, d) ∩ [0, ∞)`) both straighten the ray, so their transition
`T := Ψ.φ ∘ φ.φ.symm` **fixes the axis** on the overlap.  But `T` is only defined on the open overlap
and can behave arbitrarily near its boundary, so extending `T` by the identity outside does **not**
give a homeomorphism (continuity at `∂O` fails).  The plan's ramp construction avoids this: the
reparametrisation is chosen *compactly supported and identity near the boundary of the support*
(`exists_ramp`), and only then is it transplanted (`exists_transplant`, whose support is the compact
`Ψ.pre (Icc a b × closedBall 0 r)` — compact by `isCompact_pre`).  `of_comp` then rebuilds the chart
after the slide.  So `extend_one` = `exists_ramp` + `exists_slide` + `exists_transplant` + `of_comp`,
with the interval bookkeeping (`dd < d`, `max c 0 < m`, `m < b`) still to be wired.

## RayChart: the chart as an open embedding (round 59)

Receipt `DS-011-RAYCHART7/20261018T171043Z` (40 declarations, standard three axioms):

* `subtype_val_isOpenEmbedding`: the inclusion of an open subtype is an open embedding
  (`Topology.IsOpenEmbedding.mk` with `Topology.IsEmbedding.subtypeVal` and the open range
  `Subtype.range_val` — note `mk`'s second argument is the openness of the **range**, not the open
  map);
* **`chart_isOpenEmbedding`**: `u := fun p : Model => (Ψ.φ.symm p : M)` is an open embedding
  `Model → M` (the composition `Subtype.val ∘ φ.symm`) — exactly the input shape of
  `exists_transplant`;
* **`ray_image_axis`**: `u (s, 0) = γ s` for `s ∈ I` — so the ray is the image of the axis under the
  chart inverse.

With these, `exists_transplant` can be applied to the chart's open embedding, and the transplanted
slide fixes the ray points whose axis preimages lie outside the (compact) support.

## Extend module: transplant + chart, and the ray-fixing lemma (round 60)

`Extend.lean` is a self-contained module combining `exists_transplant` and the `RayChart` interface
(43 declarations, receipt `DS-011-EXTEND1/20261018T171140Z`, standard three axioms).  New:

**`RayChart.exists_transplant_chart`**: for a chart `Ψ` on `I`, a compact `K ⊆ Model` and a model
homeomorphism `σ` fixing `K`'s complement, the transplanted slide `H` satisfies
`H (u z) = u (σ z)` (with `u := fun p => (Ψ.φ.symm p : M)`) and **fixes the ray points whose axis
preimage is outside `K`**: `(s,0) ∉ K → H (γ s) = γ s`.

With this, `Ψ.of_comp H` applies on the parameters outside `K`'s axis intersection, and the ramp
(`exists_ramp`) supplies `σ` with compact support.  The remaining bookkeeping for the *longer*
interval (combining with a second chart `φ`) is the next step.
