import HoleFibreFormula

/-! Diagnostic for the literal unrestricted common-strip hook formula.
This does not disprove idealHoleMTarget. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign.HoleFibre
open Poincare4D.BingShrinking.Whitehead

def badHookRadius : ℝ := 64 + 8192 * spanB

theorem cA_in_hook : sW1 ≤ cA ∧ cA ≤ sW2 := by
  have hp := pi_gt'
  constructor <;> simp only [cA, sW1, sW2, LH] <;> linarith

theorem hookAS_bad : hookAS cA badHookRadius = 0 := by
  unfold hookAS badHookRadius φA
  simp only [sub_self, mul_zero, Real.cos_zero, mul_one]
  unfold wtε wtr
  ring

theorem hookAT_cA (r : ℝ) : hookAT cA r = 0 := by
  simp [hookAT, φA]

theorem badHookRadius_gt_three : 3 < badHookRadius := by
  unfold badHookRadius spanB
  linarith [Real.pi_pos]

/-- The unrestricted extension of hook A's collar formula fails in the WI strip.
At this radius its unrolled angle is zero, where WI = i/4 instead of 1/4. -/
theorem hookA_strip_failure :
    tubeChart ((cA : Real.Angle), ((badHookRadius : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) * (-1)) ≠
      strip3 (hookAS cA badHookRadius) (hookAT cA badHookRadius) (-4 * wtr * 1) := by
  rw [FF_hookA_plateau_frame cA_in_hook.1 cA_in_hook.2 badHookRadius 1,
    hookAS_bad, hookAT_cA]
  intro h
  have hi := congrArg (fun x : Real.Angle × ℂ => x.2.im) h
  have hW : WI 0 = liq := WI_of_le (by norm_num)
  norm_num [strip3, hW, lq, liq, wtr] at hi

/-- The literal all-r hook A version of (FF), with the collar extension and
normal offset -4*wtr*n', is false. -/
theorem not_unrestricted_FF_hookA :
    ¬ (∀ r n' : ℝ,
      tubeChart ((cA : Real.Angle), ((r : ℂ) + (n' : ℂ) * Complex.I) * (-1)) =
        strip3 (hookAS cA r) (hookAT cA r) (-4 * wtr * n')) := by
  intro h
  exact hookA_strip_failure (h badHookRadius 1)

theorem collarNormal_cA : collarNormal (cA : Real.Angle) = -1 := by
  have hl : sW4 < cA := by
    have h := cA_in_hook.1
    unfold sW1 at h
    unfold sW4
    linarith [pi_gt']
  have hu : cA ≤ sW4 + 2 * Real.pi := by
    have h := cA_in_hook.2
    unfold sW2 at h
    unfold sW4
    linarith [pi_gt']
  rw [collarNormal_coe hl hu, normalG_of_hookA cA_in_hook.1 cA_in_hook.2]

/-- The counterexample uses exactly the global collar normal of (FF). -/
theorem hookA_collar_strip_failure :
    tubeChart ((cA : Real.Angle),
      ((badHookRadius : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) * collarNormal (cA : Real.Angle)) ≠
      strip3 (hookAS cA badHookRadius) (hookAT cA badHookRadius) (-4 * wtr * 1) := by
  rw [collarNormal_cA]
  exact hookA_strip_failure


end Poincare4D.IdealDesign.HoleFibre
#print axioms Poincare4D.IdealDesign.HoleFibre.hookA_strip_failure
#print axioms Poincare4D.IdealDesign.HoleFibre.not_unrestricted_FF_hookA
