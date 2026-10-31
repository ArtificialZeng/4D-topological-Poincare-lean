import GammaNonlinearCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPrescribedGammaNonlinearWinding
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy
open ActualSameGAnnularJetRoom ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming

theorem prescribedGammaNonlinearTarget_holds : prescribedGammaNonlinearTarget := by
  intro X _ _ _ _ cap g C P G hfree c β a S R U Dov M D
  obtain ⟨J⟩ := sameGAnnularJetRoomTarget_holds X cap g C P G hfree c β a S R U Dov
  obtain ⟨e,he,heJ,hN⟩ := uniform_normal_nonzero J.jet.room (isCompact_sphere (0:ℂ) 1)
  let hno := fun (t : unitInterval) (θ : Circle) (w : ℂ)
      (hw : w∈ball (0:ℂ) e) (hn : w≠0) => hN t t.property θ θ.property w hw hn
  refine ⟨{
    jet := J
    radius := e
    radius_pos := he
    radius_lt := heJ
    normal_nonzero := hno
    loop := actualGammaLoop Dov J e heJ hno
    loop_value := actualGammaLoop_value Dov J e heJ hno
    true_homotopy := fun r hr hlt => ⟨actualGammaHomotopy Dov M D J e heJ hno r hr hlt⟩
    winding := actualGammaLoop_winding Dov M D J e heJ hno
    extension_iff := ?_
    prescribed_physical := ?_
    physical_in_U := ?_
  }⟩
  · intro r hr hlt
    rw [actualGammaLoop_winding Dov M D J e heJ hno r hr hlt]
    exact D.extension_iff
  · intro r hr hlt θ
    have hh := J.physical_terminal ((θ:ℂ),r • (1:ℂ))
      ⟨J.jet.room.source_contains θ.property,scalar_normal_mem Dov J e heJ hr hlt⟩
    rw [J.jet.terminal] at hh
    exact hh
  · intro r hr hlt t θ
    exact J.physical_in_U t (J.jet.room.time_contains t.property)
      ⟨J.jet.room.source_contains θ.property,scalar_normal_mem Dov J e heJ hr hlt⟩

end Poincare4D.ActualPrescribedGammaNonlinearWinding
#print axioms Poincare4D.ActualPrescribedGammaNonlinearWinding.prescribedGammaNonlinearTarget_holds
