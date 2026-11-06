import TwoHalfNullCircleLiteral

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped unitInterval
open DifferentialGeometry.Topology
open Poincare4D.WhitneyBoundaryCircle

namespace Poincare4D.ActualMatchedWhitneyBoundary

/-- Identify the supplied circle pointwise before transporting nullity. -/
theorem actual_two_half_null_circle : twoHalfNullCircleTarget := by
  intro X _ x y a b e hFirst hSecond hLoop
  have he : e = pathToCircle (a.trans b.symm) := by
    apply ContinuousMap.ext
    intro θ
    obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective θ
    change e ((t:ℝ):loopCircle) = pathToCircle (a.trans b.symm) ((t:ℝ):loopCircle)
    rw [pathToCircle_coe, Path.trans_apply]
    by_cases h : (t:ℝ) ≤ 1/2
    · let s : unitInterval := ⟨2*(t:ℝ), by constructor <;> linarith [t.property.1]⟩
      have hs : firstHalf s = ((t:ℝ):loopCircle) := by
        apply congrArg (fun u : ℝ => (u:loopCircle))
        change 2*(t:ℝ)/2 = (t:ℝ)
        ring
      rw [dite_eq_left h, ← hs, hFirst]
    · let s : unitInterval := ⟨2-2*(t:ℝ), by constructor <;> linarith [t.property.2]⟩
      have hs : secondHalf s = ((t:ℝ):loopCircle) := by
        apply congrArg (fun u : ℝ => (u:loopCircle))
        change 1-(2-2*(t:ℝ))/2 = (t:ℝ)
        ring
      rw [dite_eq_right h, ← hs, hSecond]
      change b s = b (unitInterval.symm _)
      apply congrArg b
      apply Subtype.ext
      change 2-2*(t:ℝ) = 1-(2*(t:ℝ)-1)
      ring
  refine ⟨he, ?_⟩
  rw [he]
  exact (pathToCircle_nullhomotopic_iff _).mpr hLoop

end Poincare4D.ActualMatchedWhitneyBoundary
#print axioms Poincare4D.ActualMatchedWhitneyBoundary.actual_two_half_null_circle
