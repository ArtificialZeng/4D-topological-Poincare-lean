import ClosedSeamHalfspaceTarget
import ClosedNormalSeam
import OutsideSheetRank

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualClosedSeamHalfspaceProof
open Set Metric Topology Function
open scoped ContDiff
open GlobalSelfPlumbing (Plane normalRadius portRadius Ambient Torus LocalPatch localPorts)
open ActualFiniteOutsideSheetPS (E H raw)
open PlumbingCorner BoundaryPhaseCoordinates
open ActualClosedSeamHalfspaceNext

section Chart

/-- The open seam band of base coordinates. -/
def band : Set ℂ := {z | portRadius - GlobalPlumbingSeam.width < ‖z‖ ∧ ‖z‖ < portRadius + GlobalPlumbingSeam.width}

theorem isOpen_band : IsOpen band :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isOpen_domain : IsOpen domain :=
  (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
    ((isOpen_Ioo.preimage continuous_snd.fst).inter
      (isOpen_band.preimage (Complex.equivRealProdCLM.symm.continuous.comp continuous_snd.snd)))

abbrev Source := (Deficit (normalRadius / 2) × AngleWindow) × band

/-- Root's parameter homeomorphism pattern, on the seam band. -/
def parameters : domain ≃ₜ Source where
  toFun p := ((⟨p.val.1.val, p.val.1.property, p.property.1⟩, ⟨p.val.2.1, p.property.2.1⟩),
    ⟨Complex.equivRealProdCLM.symm p.val.2.2, p.property.2.2⟩)
  invFun p := ⟨(⟨p.1.1.val, p.1.1.property.1⟩, (p.1.2.val, Complex.equivRealProdCLM p.2.val)),
    p.1.1.property.2, p.1.2.property, by
      change p.2.val ∈ band ∨ _
      sorry⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl (Complex.equivRealProdCLM.apply_symm_apply p.val.2.2))
  right_inv p := by
    exact Prod.ext rfl (Subtype.ext (Complex.equivRealProdCLM.symm_apply_apply p.2.val))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Chart
end Poincare4D.ActualClosedSeamHalfspaceProof
