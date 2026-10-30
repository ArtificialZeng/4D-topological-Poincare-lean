import NormalDiskRoundContinuous

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualContinuousNormalDiskRounding
open Set Function Filter Metric Topology

/-- The actual operator family supplies literal TOP parameter transport on
every entire closed disk; the original GL2 loop and its direction are retained. -/
theorem continuousNormalDiskRoundingTarget_holds : continuousNormalDiskRoundingTarget := by
  intro B _ A hA hInv
  have hAi := continuous_inverse_family hA hInv
  have hInvInv : ∀ b,((A b).inverse).IsInvertible := fun b => inverse_invertible (hInv b)
  have hf := joint_radialized hA hInv
  have hi := joint_radialized hAi hInvInv
  refine ⟨{
    plane := fun b => planeRounding (A b) (hInv b)
    plane_apply := fun _ _ => rfl
    plane_symm_apply := fun _ _ => rfl
    zero := fun b => radialRound_zero (A b)
    norm := fun b w => radialRound_norm (hInv b) w
    joint_forward := hf
    joint_inverse := hi
    disk := fun r _hr b => diskRounding (A b) (hInv b) r
    disk_apply := fun _ _ _ _ => rfl
    disk_symm_apply := fun _ _ _ _ => rfl
    disk_joint_forward := ?_
    disk_joint_inverse := ?_ }⟩
  · intro r _hr
    have h : Continuous (fun p : B × closedBall (0:ℂ) r =>
        radialized A p.1 p.2.val) :=
      hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    exact h.subtype_mk _
  · intro r _hr
    have h : Continuous (fun p : B × closedBall (0:ℂ) r =>
        radialized (fun b => (A b).inverse) p.1 p.2.val) :=
      hi.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    exact h.subtype_mk _

end Poincare4D.ActualContinuousNormalDiskRounding
#print axioms Poincare4D.ActualContinuousNormalDiskRounding.continuousNormalDiskRoundingTarget_holds
