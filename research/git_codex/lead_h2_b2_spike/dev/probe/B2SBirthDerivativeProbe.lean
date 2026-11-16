import B2SBirthCore
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace Poincare4D.B2S

def birthD (s : ℝ) (x : E5) : E5 →L[ℝ] ℝ :=
  (3*x 0^2-s) • ContinuousLinearMap.proj 0 -
  (2*x 1) • ContinuousLinearMap.proj 1 -
  (2*x 2) • ContinuousLinearMap.proj 2 +
  (2*x 3) • ContinuousLinearMap.proj 3 +
  (2*x 4) • ContinuousLinearMap.proj 4

theorem hasFDerivAt_birth (s : ℝ) (x : E5) : HasFDerivAt (birth s) (birthD s x) x := by
  have h0 : HasFDerivAt (fun y : E5 => y 0) (ContinuousLinearMap.proj 0) x :=
    (ContinuousLinearMap.proj 0 : E5 →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun y : E5 => y 1) (ContinuousLinearMap.proj 1) x :=
    (ContinuousLinearMap.proj 1 : E5 →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E5 => y 2) (ContinuousLinearMap.proj 2) x :=
    (ContinuousLinearMap.proj 2 : E5 →L[ℝ] ℝ).hasFDerivAt
  have h3 : HasFDerivAt (fun y : E5 => y 3) (ContinuousLinearMap.proj 3) x :=
    (ContinuousLinearMap.proj 3 : E5 →L[ℝ] ℝ).hasFDerivAt
  have h4 : HasFDerivAt (fun y : E5 => y 4) (ContinuousLinearMap.proj 4) x :=
    (ContinuousLinearMap.proj 4 : E5 →L[ℝ] ℝ).hasFDerivAt
  convert (((((h0.pow 3).sub (h0.const_mul s)).sub (h1.pow 2)).sub (h2.pow 2)).add
    (h3.pow 2)).add (h4.pow 2) using 1
  all_goals first | rfl | (ext v; simp [birthD]; ring)

theorem fderiv_birth (s : ℝ) (x : E5) : fderiv ℝ (birth s) x = birthD s x :=
  (hasFDerivAt_birth s x).fderiv

theorem birthD_zero_iff (s : ℝ) (x : E5) :
    birthD s x = 0 ↔ birthVector s x = 0 := by
  constructor
  · intro h
    funext i
    have ht := congrArg (fun L : E5 →L[ℝ] ℝ => L (Pi.single i 1)) h
    fin_cases i <;> simp [birthD, birthVector] at ht ⊢ <;> linarith
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    simp [birthVector] at h0 h1 h2 h3 h4
    have hcoef : 3*x 0^2-s = 0 := by linarith
    ext v
    simp [birthD, hcoef, h1, h2, h3, h4]

theorem birth_critical_exact (r : ℝ) (x : E5) :
    fderiv ℝ (birth (3*r^2)) x = 0 ↔ x = axis r ∨ x = axis (-r) := by
  rw [fderiv_birth, birthD_zero_iff, birthVector_zero_iff]

theorem birth_smooth (s : ℝ) : ContDiff ℝ ∞ (birth s) := by
  unfold birth
  fun_prop
end Poincare4D.B2S
