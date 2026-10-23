import OriginalFamilyMixedCore
import OriginalFamilyMixedConsumerTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval BigOperators
namespace Poincare4D.ActualOriginalFamilyMixedPosition
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open CleanSphereArcs WhiskeredWhitney SignedWhitneyFillings SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries DifferentialGeometry.Topology
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualNativeDualClearingNext

/-- Same original family, actual original f, and the literal fixed round
parametrizations: the full producer output supplies exactly no_triples. -/
theorem originalFamilyMixedRoundConsumerTarget_holds : originalFamilyMixedRoundConsumerTarget := by
  intro X _ _ _ _ ι _ r s O T Q S₂ a b A gammaL gammaR E W F N B hW f g hf hg harcs hdisj
  obtain ⟨V,Bfinal,hcore,havoid,hpairs,hhits,hfront,hexit,hpos,hno⟩ :=
    originalFamilyMixedPositionTarget_holds X ι r s O T Q S₂ a b A gammaL gammaR E W F N B
      hW f g hf hg harcs hdisj
  refine ⟨V,Bfinal,hcore,havoid,hpairs,hhits,hfront,hexit,hpos,hno,?_⟩
  intro τ hτ
  apply round_no_triples_of_whole_lens f (normalSlice O T a) (fun i => (Bfinal i).beta) ?_ hno τ hτ
  rintro y ⟨u,rfl⟩
  exact ⟨cellBoundary3Sphere.symm u,(hf u).symm⟩

end Poincare4D.ActualOriginalFamilyMixedPosition
