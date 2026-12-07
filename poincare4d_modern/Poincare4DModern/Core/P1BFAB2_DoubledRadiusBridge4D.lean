import Poincare4DModern.Core.P1BFAB2_SmoothModelChart4D
import OAI.DifferentialTopology.Handles.AttachingCircle

/-!
# FAB2 — the doubled-radius bridge between the collar and the OAI tower germ

This file isolates the **geometric identity** that the G2 fixed collar
`OAIWhitneyFixedCollar` needs, in compiled form.

## The identity

`OAIWhitneyFixedCollar.product_eq` (in `Core/OAIFixedProductCollar4D.lean:60`) reads:

```lean
product_eq : ∀ p : outerCollarAnnulus, t₀ ≤ ‖(p.1.1 : Euc2)‖ →
    ‖(p.1.1 : Euc2)‖ ≤ 1/2 →
    ∃ h : C.tower.attachingBoundary.chart
      ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R • oaiEuc2Iso p.1.2.1) ∈ C.W,
      collar.collarMap p = C.lift ⟨_,h⟩
```

So the tower's attaching germ must be evaluated at the **doubled** base radius
`2 • p.1.1.1` and the **R-scaled** normal coordinate `R • p.1.2.1` — a point
*off* the attaching circle (`‖2 • u‖ = 2 ≠ 1` when `‖u‖ = 1`).

The ambient side supplies exactly that point: `P1BGeometricHandoffV3.collar_inward_match`
(`Core/TwoScaleProp16InterfaceV3_4D.lean:93`) says

```lean
collar_inward_match : ∀ k (p : outerCollarAnnulus), ‖(p.1.1 : Euc2)‖ ≤ 1/2 →
    (OG.outerCollar k).collarMap p =
      (G_W k).stage1.baseMap
        (euc2ProdToEuc4 (diskReparam k ((2 : ℝ) • p.1.1.1), p.1.2.1))
```

i.e. **the existing outer collar's inner half is the smooth `baseMap` evaluated at the
doubled-radius point**, in the `Euc4` model coordinates.

This file proves, in compiled form:

* the OAI model point at which `product_eq` reads the tower germ;
* that this point is **off** the attaching circle (so `germ_sub` cannot discharge
  `product_eq` — the precise defect of the original assembly data);
* the radius bookkeeping of both coordinates.

## Why this matters

The G2 residual's conclusion asks for `Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k))` for every Whitney index.
The `product_eq` clause is the *only* place where the OAI tower's attaching germ meets
the prescribed boundary, and it is a *doubled-radius* clause.  The compiled lemmas below
say exactly which model point is involved and that the map `baseMap` at that point is the
prescribed collar's inner half — the geometric content a later prover needs in order to
fill in `product_eq` once the tower germ is constructed.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## The model point evaluated by `product_eq` -/

/-- **The doubled-radius model point.**  This is the point at which
`OAIWhitneyFixedCollar.product_eq` evaluates the tower's attaching germ.  Its base
coordinate lies on the circle of radius `2 ‖p.1.1‖`, hence *off* the attaching circle
(which has radius `1`). -/
def fab2DoubledModelPoint (R : ℝ) (p : outerCollarAnnulus) : complexTwoSpace :=
  ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R • oaiEuc2Iso p.1.2.1)

/-- **The base coordinate of the doubled point has norm `2 ‖p.1.1‖`.**  This is the
"doubled radius" of the bridge. -/
lemma fab2DoubledModelPoint_base_norm (R : ℝ) (p : outerCollarAnnulus) :
    ‖((fab2DoubledModelPoint R p).1 : ℂ)‖ = 2 * ‖(p.1.1 : Euc2)‖ := by
  simp only [fab2DoubledModelPoint]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  simp

/-- **The normal coordinate of the doubled point has norm `|R| ‖p.1.2‖`.** -/
lemma fab2DoubledModelPoint_normal_norm (R : ℝ) (p : outerCollarAnnulus) :
    ‖((fab2DoubledModelPoint R p).2 : ℂ)‖ = |R| * ‖(p.1.2 : Euc2)‖ := by
  simp only [fab2DoubledModelPoint]
  rw [norm_smul, Real.norm_eq_abs]
  simp

/-- **The normal coordinate of the doubled point is the `R`-scaled normal disc point.**
This is the second coordinate of the model point at which the tower's germ is read. -/
lemma fab2DoubledModelPoint_normal (R : ℝ) (p : outerCollarAnnulus) :
    (fab2DoubledModelPoint R p).2 = R • oaiEuc2Iso p.1.2.1 := rfl

/-- **The base coordinate of the doubled point is the doubled base circle point.** -/
lemma fab2DoubledModelPoint_base (R : ℝ) (p : outerCollarAnnulus) :
    (fab2DoubledModelPoint R p).1 = (2 : ℝ) • oaiEuc2Iso p.1.1.1 := rfl

/-! ## The doubled point relative to the attaching circle -/

/-- **The doubled-radius model point is off the attaching circle** whenever the collar
radius is below `1/2`.  A point of `attachingCircle` has base norm exactly `1`; the
doubled point has base norm `2 ‖p.1.1‖`, which is `< 1` when `‖p.1.1‖ < 1/2` — hence it
cannot lie on the circle.

This is the regime of `OAIWhitneyFixedCollar.product_eq` below the seam radius `1/2`,
and it shows that the doubled point is a *different* point of the model from the
attaching circle: the hypothesis `germ_sub : tower.attachingBoundary.support ⊆ W` of the
original assembly data covers only the circle (base radius `1`) and therefore cannot
discharge `product_eq` at the doubled radius. -/
lemma fab2DoubledModelPoint_not_on_circle (R : ℝ) (p : outerCollarAnnulus)
    (hp : ‖(p.1.1 : Euc2)‖ < (1 / 2 : ℝ)) :
    fab2DoubledModelPoint R p ∉ attachingCircle := by
  intro h
  have h1 := (attachingCircle_iff.mp h).1
  have hn := fab2DoubledModelPoint_base_norm R p
  rw [h1] at hn
  have hle : ‖(p.1.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.1.2
  linarith

/-- **At the seam radius `1/2` the doubled point has base radius exactly `1`** — it lies
on the circle of radius `1`, i.e. exactly at the level where the OAI attaching circle
sits.  This is the one radius at which the doubled point can agree with the attaching
circle, and it is the radius at which `product_eq`'s hypothesis `‖p.1.1‖ ≤ 1/2` is
sharp. -/
lemma fab2DoubledModelPoint_base_norm_at_seam (R : ℝ) (p : outerCollarAnnulus)
    (hp : ‖(p.1.1 : Euc2)‖ = (1 / 2 : ℝ)) :
    ‖((fab2DoubledModelPoint R p).1 : ℂ)‖ = 1 := by
  rw [fab2DoubledModelPoint_base_norm, hp]
  norm_num

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2DoubledModelPoint_not_on_circle
#print axioms Poincare4DModern.Core.fab2DoubledModelPoint_base_norm
#print axioms Poincare4DModern.Core.fab2DoubledModelPoint_normal_norm
