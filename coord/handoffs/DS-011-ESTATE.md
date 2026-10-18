# DS-011 (proposed) — compiled estate

Status: **proposal only** (registry: not registered; the general tube producer is OPEN and unclaimed;
the registered compression/tube tasks belong to Codex).  Everything below is model-/manifold-level
mathematics compiled in `research/git_deepseek/DS-011-slide-trumpet/`, each file audited with
`tools/lean_check.py` and the standard three axioms (`propext, Classical.choice, Quot.sound`), no
`sorry`/`admit`/owned axiom.

## Files and receipts

| file | decls | receipt |
|---|---|---|
| `Slide.lean` — the axial slide | 22 | `DS-011-SLIDE3/20261018T164606Z` |
| `Trumpet.lean` — `trumpetModel : Umodel r ≃ₜ Model` | 20 | `DS-011-TRUMPET-FINAL/20261018T165221Z` |
| `Transplant.lean` — `exists_transplant` (any chart domain) | 3 | `DS-011-TRANSPLANT-GEN/20261018T170025Z` |
| `RayChart.lean` — the chart interface | 37 | `DS-011-RAYCHART6/20261018T170923Z` |
| `Ramp.lean` — `exists_ramp : ∃ f : ℝ ≃o ℝ` | 33 | `DS-011-RAMP-FINAL/20261018T170623Z` |

## Interfaces

* `exists_slide : ∃ σ : Model ≃ₜ Model, (support ⊆ Icc a b × closedBall 0 r) ∧
  (∀ x, x ∈ Icc a b → σ x.1 = f x.1)` — the model slide along the axis.
* `trumpetModel (hr : ContinuousOn r (Ioi (-2))) (hpos : ∀ s > -2, 0 < r s) :
  Umodel r ≃ₜ Model` — the cone chart.
* `exists_transplant (hu : IsOpenEmbedding u) (h : X ≃ₜ X) (hK : IsCompact K)
  (hsupp : ∀ z ∉ K, h z = z) : ∃ H : M ≃ₜ M, (∀ z, H (u z) = u (h z)) ∧
  ∀ y ∉ u '' K, H y = y`.
* `RayChart γ I` (open `U`, chart `φ : U ≃ₜ Model`, ray membership, straightness
  `φ ⟨γ s,_⟩ = (s,0)`); `pre` (the image of `φ.symm '' A`), `isCompact_pre`, `restrict`, `of_comp`
  (a chart transformed by an ambient homeomorphism fixing the ray points).
* `exists_ramp (hmd : mm < dd) (hde : dd < e) (hmm : mm < bb) (hbb : bb < e) :
  ∃ f : ℝ ≃o ℝ, (identity on (-∞,mm] and [e,∞)) ∧ f dd = bb`.

## Remaining assembly (`extend_one` and the countable induction)

`extend_one` = `exists_ramp` + `exists_slide` + `exists_transplant` + `of_comp`; the boundary
analysis (why naive chart pasting fails, and why the compactly supported ramp is needed) is recorded
in `coord/tasks/DS-011-SLIDE-TRUMPET-MODEL.md`.  The interval bookkeeping (`dd < d`, `max c 0 < m`,
`m < b`) and the countable induction over a proper ray are **not** done.

**Known integration detail**: the files each declare their own `E3`/`Model`/`E4` abbreviations in the
`DSTubeModel` namespace, so they must be compiled as separate modules; importing them together would
need a shared base module (attempted; the auditor compiles files independently, so the duplication
was kept).

## Registry reconciliation (round 61)

Integration registry (as of round 61): Codex's ray line is active and **handed off** —
`CX107-PROPER-RAY` (author and nonauthor proofs committed) and `CX109-LF-RAYS` (locally finite rays);
`DS-001-PROPER-TUBES` (mine, AWAITING_HANDOFF) carries the whole-range proper-ray producer and the
total-regularity consumer, while the **general tube producer remains open and unclaimed**.

So DS-011's scope is the **tube assembly** (slide + trumpet + transplant + ray charts + ramp), not the
ray producer: the ray-existence inputs are Codex's CX107/CX109 and my DS-001 producer.  The 161
declarations above do not duplicate those; they are the model/manifold machinery that turns ray data
into tube charts.  DS-011 is still a *proposal* in my branch (not registered by integration); no
duplicate writer on any registered task.

## Slide + transplant + chart combined (round 64)

`SlideChart.lean` (self-contained: the slide, the transplant and the ray-chart interface) compiles
with 64 declarations, receipt `DS-011-SLIDECHART1/20261018T171520Z`.  New:

**`RayChart.transplant_slide_ray`**: for a chart `Ψ` on `I`, a reparametrisation `f` (an order
isomorphism of `ℝ` fixing `Icc a b`'s complement), and `r > 0`, there is an ambient homeomorphism
`H : M ≃ₜ M` with

* `∀ s ∈ I, f s ∈ I → H (γ s) = γ (f s)` — the transplanted slide **carries the ray by `f`**;
* `∀ s ∈ I, (s,0) ∉ Icc a b × closedBall 0 r → H (γ s) = γ s` — and fixes the ray outside the
  slide's support.

This is the transport lemma at the heart of the one-step extension: `H` is the ambient homeomorphism
that moves the already-straight part of the ray into the next chart's coordinates, with compact
support (`isCompact_Icc.prod (isCompact_closedBall 0 r)`).

## Full regression (round 61)

All six modules recompiled from a clean state: Slide 22, Trumpet 20, Transplant 3, RayChart 40,
Ramp 33, Extend 43 — 161 declarations (Extend includes the transplant and the RayChart interface),
standard three axioms, no `sorry`.
