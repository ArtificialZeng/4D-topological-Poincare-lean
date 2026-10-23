import StageAnnularShadow
import StageBoundaryLayersRaw

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageBoundaryLayers
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageConnectingSpine
open ActualFiniteStageMappingCylinder ActualFiniteStageRays

/-- Every topological clause of the unchanged boundary-layer/shadow target is
proved on the literal original finite Stage and the sealed actualRay. -/
theorem stageBoundaryLayersTarget_holds : stageBoundaryLayersTarget := by
  intro T N
  refine ⟨layer_closedEmbedding T N,layers_disjoint T N,ray_negative_iff T N,?_,?_⟩
  · intro γ hγ r s hr hrs
    exact ⟨shadow_closedEmbedding T N γ r s hγ hr hrs,
      shadow_zero T N γ r s,shadow_one T N γ r s,
      shadow_away T N γ r s hr hrs.le,
      shadow_negative_iff T N γ r s hr hrs.le,
      shadow_slice T N γ r s hr hrs⟩
  · intro γ δ hγδ r s u v hr hrs hu huv
    exact shadows_disjoint T N γ r s δ hγδ u v hr hrs hu huv

example : stageBoundaryLayersTarget := exactRaw stageBoundaryLayersTarget_holds

end Poincare4D.ActualStageBoundaryLayers
#print axioms Poincare4D.ActualStageBoundaryLayers.stageBoundaryLayersTarget_holds
