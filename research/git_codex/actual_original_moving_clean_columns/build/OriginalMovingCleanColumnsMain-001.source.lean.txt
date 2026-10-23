import OriginalMovingCleanColumnsCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalMovingCleanColumns
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open WhitneyBoundaryRealization CleanArcRealization ActualNativeRoundPositionProducer
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualOriginalMovingSourceChart

/-- Full original strong right chart, with every witness and formula retained,
now equipped with its actual moving clean columns. -/
theorem originalMovingCleanColumnsTarget_holds : originalMovingCleanColumnsTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B Φ hRich hsource hzero
  obtain ⟨cM,J,Uχ,hJ,hIJ,htarg,haxis,hclock,hshared,hUχ,hIUχ,hUc,hsmooth,hmaps,hvariation⟩ :=
    originalMovingSourceChartStrongTarget_holds X r s O T Q S a b A γL γR E W F N B Φ hsource hzero
  refine ⟨cM,J,Uχ,hJ,hIJ,htarg,haxis,hclock,hshared,hUχ,hIUχ,hUc,hsmooth,hmaps,hvariation,?_⟩
  apply moving_columns_of_original_chart W B hRich Φ cM J hJ hIJ htarg haxis hshared
  intro t ht
  exact hmaps (hIUχ ⟨t,ht,rfl⟩)

end Poincare4D.ActualOriginalMovingCleanColumns
