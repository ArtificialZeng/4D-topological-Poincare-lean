import ActualFootNativeJetCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeNormalLinearization
open Set Function Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop

theorem actualFootLinearizationTarget_holds : actualFootLinearizationTarget := by
  intro X _ _ _ _ d S F e N center r coordRadius right E hN
  obtain ⟨K⟩ := actual_foot_uniform E hN
  exact ⟨{
    uniform := K
    physical_smooth := physical_foot_smooth E K
    physical_in := physical_foot_in E K
    physical_zero := fun t ht _ hz => physical_foot_zero E K t ht hz
    physical_one := fun _ hp => physical_foot_one E K hp
    physical_embedding := physical_foot_embedding E K
    physical_complete_jet := fun t ht _ hz => physical_foot_complete_jet E K t ht hz
  }⟩

end Poincare4D.ActualNativeNormalLinearization
#print axioms Poincare4D.ActualNativeNormalLinearization.actualFootLinearizationTarget_holds
