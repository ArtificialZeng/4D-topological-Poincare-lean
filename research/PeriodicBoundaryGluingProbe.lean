import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Piecewise
import Mathlib.Tactic

noncomputable section
open Set Filter Topology

namespace PeriodicBoundaryGluingProbe

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At a shared first jet, two actual formula branches have a derivative
across any partition. No local injectivity is an input. -/
theorem hasFDerivAt_piecewise_shared_jet {s : Set E} [DecidablePred (· ∈ s)] {f g : E → F}
    {D : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f D x) (hg : HasFDerivAt g D x) (hx : f x = g x) :
    HasFDerivAt (s.piecewise f g) D x := by
  classical
  have hfx : s.piecewise f g x = f x := by by_cases h : x ∈ s <;> simp [h, hx]
  have hgx : s.piecewise f g x = g x := hfx.trans hx
  have hs : HasFDerivWithinAt (s.piecewise f g) D s x :=
    hf.hasFDerivWithinAt.congr (by intro y hy; simp [hy]) hfx
  have ht : HasFDerivWithinAt (s.piecewise f g) D sᶜ x :=
    hg.hasFDerivWithinAt.congr (by intro y hy; simp only [mem_compl_iff] at hy; simp [hy]) hgx
  have h := hs.union ht
  simpa only [union_compl_self, hasFDerivWithinAt_univ] using h

/-- The checked C1-to-strict interface used after derivative-field pasting. -/
theorem strict_of_derivative_field {f : E → F} {D : E → E →L[ℝ] F} {x : E}
    (hder : ∀ᶠ y in 𝓝 x, HasFDerivAt f (D y) y) (hD : ContinuousAt D x) :
    HasStrictFDerivAt f (D x) x :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hder hD

/-- The checked inverse-theorem consequence; injectivity is produced. -/
theorem local_injective_of_strict [CompleteSpace E] {f : E → F}
    {D : E ≃L[ℝ] F} {x : E} (hf : HasStrictFDerivAt f (D : E →L[ℝ] F) x) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ InjOn f U := by
  let e := hf.toOpenPartialHomeomorph f
  exact ⟨e.source, e.open_source, hf.mem_toOpenPartialHomeomorph_source, e.injOn⟩

def baseDu (t : ℝ) : ℝ :=
  (1 / 8 : ℝ) * (-(1-t)^3 - 6*t*(1-t)^2 + 6*t^2*(1-t) + t^3)

def jacobian (t : ℝ) : ℝ :=
  (-12*t*(1-t)) * (-4*t^2*(1-t)^2) - ((3/4 : ℝ)*(1-2*t)) * baseDu t

theorem jacobian_sum_formula (t : ℝ) : jacobian t =
    48*t^3*(1-t)^3 + (3/32 : ℝ)*(2*t-1)^2*(1+5*t*(1-t)) := by
  dsimp [jacobian, baseDu]
  ring

theorem jacobian_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < jacobian t := by
  rw [jacobian_sum_formula]
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr ht1
  have hA : 0 ≤ 48*t^3*(1-t)^3 := by positivity
  have hC : 0 < 1+5*t*(1-t) := by positivity
  by_cases hm : 2*t-1 = 0
  · have he : t = 1/2 := by linarith
    rw [he]
    norm_num
  · have hB : 0 < (3/32 : ℝ)*(2*t-1)^2*(1+5*t*(1-t)) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hm)) hC
    linarith

end PeriodicBoundaryGluingProbe
