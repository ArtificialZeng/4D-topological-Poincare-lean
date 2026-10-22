import UniformNativeCore
import IntegerGlobalFinal

/-! Exact raw uniform fitting / insertion propositions. Frozen before proofs.
No successful room, fitted map, frame, orientation or Euler equation is an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerUniformFitting
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualOriginalDiskIsolation ActualIntegerGlobalInsertionSpec
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Actual global all-integer maps at SAME room/τ/ε. Only the auxiliary
negative-strip width and open domains depend on m. -/
theorem originalUniformInsertionTarget_holds : originalUniformInsertionTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B U hU hc
  obtain ⟨room,Ui,τ,ε,hcenter,hread,hUi,hp,hsub,hdis,h0,h1,ht,hder,he,hall⟩ :=
    originalUniformFittingTarget_holds X r s O T Q S a b A γL γR E W F N B U hU hc
  refine ⟨room,Ui,τ,ε,hcenter,hread,hUi,hp,hsub,hdis,h0,h1,ht,hder,he,?_⟩
  intro m
  obtain ⟨V,hf⟩ := hall m
  obtain ⟨η,hη,D,hD,hrect,hK,hDV,hsource⟩ :=
    ActualIntegerGlobalInsertion.multi_extension_domain room m hUi hf
  exact ⟨η,V,D,multiPlateau η D,hf,
    ActualIntegerGlobalInsertion.actual_multi_insertion_laws room m hf hη hD hrect hK hDV hsource⟩

#print axioms originalUniformInsertionTarget_holds
end Poincare4D.ActualIntegerUniformFitting
