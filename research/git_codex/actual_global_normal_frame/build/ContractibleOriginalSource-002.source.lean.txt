import OriginalGlobalFrameTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
namespace Poincare4D.ActualGlobalNormalFrame
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge

/-- Restrict the actual real continuous-linear source equivalence to the
literal lens preimage. No smoothness is inferred from the disk comparison. -/
def sourceLensHomeomorph : (planeCoordinates⁻¹'lens) ≃ₜ Lens where
  toFun z := ⟨planeCoordinates z,z.property⟩
  invFun z := ⟨planeCoordinates.symm z,by
    change planeCoordinates (planeCoordinates.symm z)∈lens
    simpa only [planeCoordinates.apply_symm_apply] using z.property⟩
  left_inv z := Subtype.ext (planeCoordinates.symm_apply_apply z)
  right_inv z := Subtype.ext (planeCoordinates.apply_symm_apply z)
  continuous_toFun := (planeCoordinates.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (planeCoordinates.symm.continuous.comp continuous_subtype_val).subtype_mk
    (fun z=>by
      change planeCoordinates (planeCoordinates.symm z)∈lens
      simpa only [planeCoordinates.apply_symm_apply] using z.property)

/-- Actual contractibility is derived from the SAME original E and the
convex closed disk; it is never an extra original A/D input. -/
theorem contractible_original_source (E : Lens ≃ₜ ClosedDisk) :
    ContractibleSpace (planeCoordinates⁻¹'lens) := by
  letI : ContractibleSpace ClosedDisk :=
    (convex_closedBall (0 : ℂ) (1 : ℝ)).contractibleSpace ⟨0,by simp⟩
  exact (sourceLensHomeomorph.trans E).contractibleSpace

end Poincare4D.ActualGlobalNormalFrame
