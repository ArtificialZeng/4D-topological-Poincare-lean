import NativeSheetProducerTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualNativeSheetProducerSpec
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualWhitneyCircle CleanSphereArcs
open ActualNativeStartData ActualNativeRoundPositionProducer ActualRoundMixedTransport
open ActualRoundLensSource ActualRoundLensImageTransport ActualOriginalCollarSheetIsolation
open CollarFillingInsertion
open ManifoldArcRealization.FiniteFamilyDiskClearing
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Derive the exact central fibers from the original embedded sphere,
then transfer them through the actual round/lens boundary identity. -/
theorem originalClearedBoundaryFibersTarget_holds : originalClearedBoundaryFibersTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B hRich f g hf hArc
    α hα cleared hagree
  have hboundary (p : WholeWhitneyCollar.Plane) (hp : p ∈ frontier lens) :
      B.beta (planeCoordinates.symm p) ∈
        boundaries (fun _ : Unit => roundDiskMap B.beta α) := by
    simp only [boundaries, iUnion_const]
    rw [roundBoundaryImageTarget_holds X B.beta α hα]
    refine ⟨planeCoordinates.symm p, ?_, rfl⟩
    simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hp
  have hbase (t : unitInterval) :
      originalSphereMap O T a (γL t) =
        B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t)) :=
    (hRich.1 t).trans (B.left t).symm
  have hdiam (t : unitInterval) : WholeWhitneyCollar.diam t ∈ frontier lens :=
    (lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl)
  refine ⟨cleared.continuous.isClosedMap, ?_, ?_, ?_⟩
  · intro t x
    rw [hagree.1 x _ (hboundary _ (hdiam t))]
    constructor
    · intro hx
      exact (normalSlice_closedEmbedding O T a).injective (hx.trans (hbase t).symm)
    · intro hx
      subst x
      exact hbase t
  · intro t
    apply hagree.2
    rw [hbase t]
    exact hboundary _ (hdiam t)
  · intro t ht0 ht1 hhit
    obtain ⟨x,hx⟩ := hhit
    have hu : upper t ∈ frontier lens :=
      (lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)
    exact original_upper_value_avoids W B f g hf hArc t ht0 ht1
      ⟨x,(hagree.1 x _ (hboundary _ hu)).mp hx⟩

end Poincare4D.ActualNativeSheetProducerSpec
