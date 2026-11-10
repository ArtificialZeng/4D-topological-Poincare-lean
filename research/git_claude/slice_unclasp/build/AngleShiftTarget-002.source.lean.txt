import SliceUnclaspTarget

/-!
# The angular reparametrization of the model (frozen target)

The stage criterion `sliceStagesTarget` fixes the meridional slice of the model at the angle `locθ₀ = π - 1/4`. In
a chart of the design the disk meets the charted torus in the meridional slice of another angle `α` (the angle of a
trace disk, a "good angle" in `[π/8, 15π/8]`). The two are matched by a homeomorphism of the model which only changes
the angle, moves the slice at `locθ₀` onto the slice at `α`, and keeps the child `localTube` as a set. It exists
because, off the clasp arc `‖θ‖ ≤ 25/64`, the standard level tube consists of two straight strands.

**`angleShiftTarget`.**
1. `25/8 < π` (so that `π/8 > 25/64`: every good angle is off the clasp arc).
2. For every real `α` with `25/64 < α < 2π - 25/64` there is a homeomorphism `g` of the model with
   `(g p).2 = p.2` for all `p`, `(g p).1 = α` exactly for the points `p` of the slice, and `g '' localTube = localTube`.

Not claimed: anything about the design, Lemma 8.1, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.SliceUnclasp

open Set Real
open Poincare4D.BingShrinking.Whitehead (Ambient localTube)

/-- **The angular reparametrization of the model.** -/
def angleShiftTarget : Prop :=
  (25 : ℝ) / 8 < π ∧
  ∀ α : ℝ, 25 / 64 < α → α < 2 * π - 25 / 64 →
    ∃ g : Ambient ≃ₜ Ambient,
      (∀ p, (g p).2 = p.2) ∧ (∀ p, (g p).1 = ((α : ℝ) : Real.Angle) ↔ p ∈ slice) ∧ g '' localTube = localTube

end Poincare4D.SliceUnclasp
