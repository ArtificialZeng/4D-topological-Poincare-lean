import HalfDiskParameterMap
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The actual unit-disk to half-disk parameter map has injective derivative
at every closed-disk point except its two corners. An explicit left inverse
of its local vertical formula proves this without a Jacobian calculation. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter

open Set Filter Metric Topology
open scoped ContDiff

private def verticalInverse (w : ℂ) : ℂ :=
  ⟨w.re, 2 * w.im - Real.sqrt (height w)⟩

private theorem verticalInverse_vertical (z : ℂ) :
    verticalInverse (vertical z) = z := by
  apply Complex.ext
  · rfl
  · dsimp [verticalInverse, vertical, height]
    ring

private theorem contDiffAt_sqrt_height {z : ℂ} (hz : 0 < height z) :
    ContDiffAt ℝ ∞ (fun w : ℂ ↦ Real.sqrt (height w)) z := by
  exact contDiff_height.contDiffAt.sqrt (ne_of_gt hz)

private theorem contDiffAt_vertical_of_height_pos {z : ℂ} (hz : 0 < height z) :
    ContDiffAt ℝ ∞ vertical z := by
  have hr : ContDiffAt ℝ ∞ (fun w : ℂ ↦ w.re) z :=
    Complex.reCLM.contDiff.contDiffAt
  have hi : ContDiffAt ℝ ∞ (fun w : ℂ ↦ w.im) z :=
    Complex.imCLM.contDiff.contDiffAt
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z
    (hr.prodMk ((hi.add (contDiffAt_sqrt_height hz)).div_const 2))

private theorem contDiffAt_verticalInverse {z : ℂ} (hz : 0 < height z) :
    ContDiffAt ℝ ∞ verticalInverse z := by
  have hr : ContDiffAt ℝ ∞ (fun w : ℂ ↦ w.re) z :=
    Complex.reCLM.contDiff.contDiffAt
  have hi : ContDiffAt ℝ ∞ (fun w : ℂ ↦ w.im) z :=
    Complex.imCLM.contDiff.contDiffAt
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z
    (hr.prodMk ((contDiffAt_const.mul hi).sub (contDiffAt_sqrt_height hz)))

private theorem injective_fderiv_vertical {z : ℂ} (hz : 0 < height z) :
    Function.Injective (fderiv ℝ vertical z) := by
  have hheight : height (vertical z) = height z := by
    rfl
  have hv := (contDiffAt_vertical_of_height_pos hz).differentiableAt (by simp)
  have hi := (contDiffAt_verticalInverse (hheight.symm ▸ hz)).differentiableAt (by simp)
  have hcomp : verticalInverse ∘ vertical = id := funext verticalInverse_vertical
  have hder : (fderiv ℝ verticalInverse (vertical z)).comp (fderiv ℝ vertical z) =
      ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_comp z hi hv, hcomp, fderiv_id]
  intro u v huv
  have hh := congrArg (fun w : ℂ ↦ fderiv ℝ verticalInverse (vertical z) w) huv
  change ((fderiv ℝ verticalInverse (vertical z)).comp (fderiv ℝ vertical z)) u =
    ((fderiv ℝ verticalInverse (vertical z)).comp (fderiv ℝ vertical z)) v at hh
  simpa only [hder, ContinuousLinearMap.id_apply] using hh

/-- The literal parameter map is an immersion on the entire closed disk away
from its two corners, including every other boundary point. -/
theorem injective_fderiv_phi {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hne : z ∉ corners) : Function.Injective (fderiv ℝ phi z) := by
  rw [(phi_eventuallyEq_vertical hz hne).fderiv_eq]
  exact injective_fderiv_vertical (height_pos_of_mem_closedBall hz hne)

end Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter
