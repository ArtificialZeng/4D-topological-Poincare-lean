# DS-011 model-layer feasibility note (finding, no proof claimed)

Status of the registered proposal `coord/tasks/DS-011-SLIDE-TRUMPET-MODEL.md` (owner proposal
DeepSeek, **PROPOSED**, not dispatched).  This note records a technical review, not an
implementation.

## The core statement

```lean
def slideFun (f : ℝ → ℝ) (r : ℝ) (p : Model) : Model :=
  let c := min 1 (‖p.2‖ / r)
  ((1 - c) * f p.1 + c * p.1, p.2)

theorem exists_slide (f : ℝ ≃o ℝ) {a b r : ℝ} (hr : 0 < r)
    (hf : ∀ s ∉ Set.Icc a b, f s = s) :
    ∃ σ : Model ≃ₜ Model, ⇑σ = slideFun f r ∧ (∀ s, σ (s, 0) = (f s, 0)) ∧
      ∀ p ∉ Set.Icc a b ×ˢ Metric.closedBall 0 r, σ p = p
```

## Feasibility analysis

* **Axis and fixing clauses are immediate** from the definitions: `‖p.2‖ = 0` gives `c = 0`, hence
  `σ (s,0) = (f s, 0)`; and `p.1 ∉ Icc a b` together with `‖p.2‖ ≥ r` gives `c = 1` and `f p.1 = p.1`
  (by `hf`), hence `σ p = p`.  Both need only `min`/`div` case splits and continuity-free rewriting.
* **The difficult part is the homeomorphism itself for a genuinely nonlinear `f`.**  The natural
  candidate inverse is the same blend built from `f.symm`, but for an arbitrary order isomorphism of
  `ℝ` (which need not be affine) one has
  `(1-c) * f u + c * u ≠ f ((1-c) * f.symm t + c * t)` in general, so the round-trip is **not**
  definitional and needs a real injectivity/surjectivity argument.
* **A workable route** exists but is heavier than the sketch: for each fixed transverse point the
  axial map `s ↦ (1-c) * f s + c * s` is a strictly increasing bijection of `ℝ` (convex combination
  of two strictly increasing bijections with the same behaviour outside `[a,b]`), so `slideFun` is a
  bijection; continuity of the inverse then follows from the monotone/bijective structure together
  with continuity in the transverse variable, and openness from the strict monotonicity in the axial
  variable.  Carrying this out needs a handful of dedicated lemmas (strict monotonicity of convex
  combinations of order isomorphisms, inverse continuity in two variables) rather than a one-step
  `toEquiv` from `f.le_iff_le`.
* **Restricting `f` to affine order isomorphisms** (i.e. `f s = α * s + β`, `α > 0`) would make the
  blend inverse `slideFun f.symm r` correct almost by `field_simp`, but that is a **stronger
  hypothesis** than the registered statement and must be contracted explicitly, not silently
  substituted.
* The trumpet statements (`trumpet`, `trumpet_preimage`, `trumpet_zero`) are independent of this
  issue and look routine (a cone parametrisation with a continuous positive radius; the preimage
  computation is by definition).

## Recommendation

Before this proposal is dispatched, the coordinator should choose:
1. keep `f : ℝ ≃o ℝ` (the honest, heavier route above), or
2. contract `f` as an affine order isomorphism (fast path), or
3. split the module: trumpet first (routine), slide second with the chosen hypothesis.

No source was written and no claim is made; this is a feasibility finding for the registry.
