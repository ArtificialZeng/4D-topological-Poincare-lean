import FootIsotopyTarget
import KIsotopyNativeMain
import KIsotopyPhysicalAssemblyCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFootProductIsotopy

/-- Actual E/K producer: every analytic input of the physical assembler is
supplied from the SAME old K and its proved actual zero jet; no free path or
successful isotopy/embedding is an original premise. -/
theorem footProductIsotopyTarget_holds : footProductIsotopyTarget := by
  intro X _ _ _ _ d S F e N center r coordRadius right E K V hV hFoot
  obtain ⟨J,⟨P⟩⟩ := ActualKIsotopyNativeZeroJet.actual_k_isotopy_native_zero_jet E K
  exact ActualKIsotopyPhysicalAssembly.kIsotopyPhysicalAssemblyTarget_holds
    X d S F e N center r coordRadius right E K J V hV hFoot
    P.joint_smooth P.zero P.invertible P.horizontal
    (fun p _ => P.start p) (fun p _ => P.finish p)

end Poincare4D.ActualFootProductIsotopy
#print axioms Poincare4D.ActualFootProductIsotopy.footProductIsotopyTarget_holds
