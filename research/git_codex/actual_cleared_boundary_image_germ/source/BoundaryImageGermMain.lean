import BoundaryImageGermCore
import NativeBoundaryImageGermTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
universe u v w
namespace Poincare4D.ActualClearedBoundaryImageGerm
open ActualOriginalSingleDiskClearing
open ActualNativeStartData ActualNativeRoundPositionProducer ActualRoundMixedTransport
open ActualNativeDualClearingNext
open ManifoldArcRealization.FiniteFamilyDiskClearing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualImmersionSelfPairs SameRichCollarGenericDisk
open ActualCollarImmersionBridge NormalTubeParallelTransversality ActualWhitneyCircle CleanSphereArcs
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem compactBoundaryImageGermTarget_holds : compactBoundaryImageGermTarget.{u,v} := by
  intro N M _ _ _ _ f g C hfib hgerm
  exact compact_boundary_image_germ f g C hfib hgerm

theorem boundaryAgreementImageGermTarget_holds : boundaryAgreementImageGermTarget.{u,v,w} := by
  intro N M _ _ _ _ ι _ f g δ h
  exact boundaryAgreement_ambient_germ f g δ h

/-- The same actual clearing map g gains the full ambient boundary germ. -/
theorem nativeClearingImageGermTarget_holds : nativeClearingImageGermTarget := by
  intro X _ _ _ HN Z _ _ _ _ I f δ P hclear
  obtain ⟨g, hdisj, hH, hfix, hagree, hregular⟩ := hclear
  have hV := boundaryAgreement_ambient_germ f g (fun _ : Unit => δ) hagree
  refine ⟨g, hdisj, hH, hfix, hagree, hregular, ?_⟩
  simpa only [boundaries, iUnion_const] using hV

/-- Consume the existing actual original W/B clearing producer. The original
sphere, round disk and its constructed clearing map are all retained. -/
theorem originalBoundaryImageGermTarget_holds : originalBoundaryImageGermTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨V, Bnew, hV, hfront, hVK, hVKnew, hEq, hrep, hpos, hleft, hright,
    α, hc, hs, he, ha, hδ, hefin, hδs, hregular, hhits, havoid, hposition, hq, hqe, hclear⟩ :=
    originalSingleDiskClearingTarget_holds X r s O T Q S a b A gammaL gammaR E W
      F N B hrich f g hf hg harc
  have hplus := nativeClearingImageGermTarget_holds X _ (CellBoundary 3)
    sphereComplexModel (originalSphereMap O T a) (roundDiskMap Bnew.beta α)
    ((originalSphereMap O T a) ⁻¹' (roundDiskMap Bnew.beta α '' sphere (0:ℂ) 1)) hclear
  exact ⟨V, Bnew, hV, hfront, hVK, hVKnew, hEq, hrep, hpos, hleft, hright,
    α, hc, hs, he, ha, hδ, hefin, hδs, hregular, hhits, havoid, hposition, hq, hqe, hplus⟩

end Poincare4D.ActualClearedBoundaryImageGerm
