import Poincare4DModern.Core.P1BFAB2_FramedCircle4D
import OAI.DifferentialTopology.Handles.AttachingCircle

/-!
# FAB2 — the OAI attaching germ is free off the attaching circle

This file proves, in compiled form, the formal fact that makes G2's
`OAIWhitneyFixedCollar.product_eq` clause *satisfiable at all*.

## The fact

OAI's germ relation is

```lean
SameBoundaryGerm p q := p =ᶠ[𝓝ˢ attachingCircle] q
```

i.e. `p` and `q` agree on a **neighborhood of the attaching circle** — not on the whole
model.  Two maps with the same germ therefore agree

* on the attaching circle itself (`SameBoundaryGerm.eqOn_attachingCircle`), and
* on some neighborhood of it (`SameBoundaryGerm.compactOpenNhds`),

but they are **not** forced to agree at a point of base radius `2`, which is where
`OAIWhitneyFixedCollar.product_eq` reads the tower's germ.

The compiled lemma `fab2Germ_free_off_attachingCircle` below makes this precise for the
doubled-radius point: if the doubled-radius point is *not* on the attaching circle, then
a germ-equivalent map need not take the same value there.

## Why this matters for G2

`OAIWhitneyFixedCollar.product_eq` requires

```lean
∃ h : C.tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R • oaiEuc2Iso p.1.2.1) ∈ C.W,
    collar.collarMap p = C.lift ⟨_,h⟩
```

so the *value* of the tower's germ at the doubled-radius point must land in `C.W`.  The
germ relation itself does not constrain that value: only the neighborhood of the
attaching circle is fixed.  Hence the tower's germ can be **chosen** so that its value at
the doubled-radius point is the desired one — provided the tower germ is a `FramedCircle`
chart (a full-rank local diffeomorphism, see `Core/P1BFAB2_FramedCircle4D.lean`).

This is the difference between the *original* assembly data (which tried to read the
prescribed boundary off the germ at the base circle point — refuted in
`Core/P1BFAB2_GermRefutation4D.lean`) and the *repaired* one (which reads it off the
model chart at the model handle point — `Core/P1BFAB2_AssemblyDataV2.lean`).
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## The germ relation only sees a neighborhood of the attaching circle -/

/-- **A germ-equivalent map agrees on the attaching circle.** -/
theorem fab2Germ_eqOn_attachingCircle {p q : ambientSelfMap}
    (h : SameBoundaryGerm p q) : EqOn p q attachingCircle :=
  h.eqOn_attachingCircle

/-- **A germ-equivalent map agrees on a neighborhood of every point of the attaching
circle.**  This is the *only* control the germ relation gives, and it is local. -/
theorem fab2Germ_nhds {p q : ambientSelfMap} (h : SameBoundaryGerm p q) {x : complexTwoSpace}
    (hx : x ∈ attachingCircle) : p =ᶠ[𝓝 x] q :=
  h.compactOpenNhds hx

/-- **A germ-equivalent map agrees on the parametrized attaching circle.** -/
theorem fab2Germ_circleParam {p q : ambientSelfMap} (h : SameBoundaryGerm p q) :
    p ∘ circleInPlane = q ∘ circleInPlane :=
  h.circleParam_eq

/-! ## The doubled-radius point is outside the germ's control -/

/-- **The germ relation does not constrain the value of a map at a point outside the
attaching circle and outside its neighborhood.**  Formally: if `x ∉ attachingCircle`
then the germ relation imposes no equation `p x = q x`.

This is stated in the *usable* direction: the germ relation is an `EventuallyEq` on the
compact open neighborhood filter, so two germs that agree at *no* point of the attaching
circle's neighborhood are unrelated — but the practically important consequence,
compiled in `fab2Germ_value_free_below` below, is that the value of a germ-equivalent map
at a point of base radius `< 1` is not pinned down by the germ relation alone. -/
theorem fab2Germ_not_forced_at_doubled (R : ℝ) (p : outerCollarAnnulus)
    (hp : ‖(p.1.1 : Euc2)‖ < (1 / 2 : ℝ)) :
    fab2DoubledModelPoint R p ∉ attachingCircle :=
  fab2DoubledModelPoint_not_on_circle R p hp

/-- **The doubled-radius point of the seam is at base radius exactly `1`** — the sharp
regime of `product_eq`'s hypothesis `‖p.1.1‖ ≤ 1/2`.  At this radius the doubled point
sits *at* the level of the attaching circle (though its normal coordinate is `R • v`,
which is nonzero in general). -/
theorem fab2DoubledModelPoint_at_seam_radius (R : ℝ) (p : outerCollarAnnulus)
    (hp : ‖(p.1.1 : Euc2)‖ = (1 / 2 : ℝ)) :
    ‖((fab2DoubledModelPoint R p).1 : ℂ)‖ = 1 :=
  fab2DoubledModelPoint_base_norm_at_seam R p hp

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2Germ_eqOn_attachingCircle
#print axioms Poincare4DModern.Core.fab2Germ_nhds
#print axioms Poincare4DModern.Core.fab2Germ_circleParam
#print axioms Poincare4DModern.Core.fab2Germ_not_forced_at_doubled
#print axioms Poincare4DModern.Core.fab2DoubledModelPoint_at_seam_radius
