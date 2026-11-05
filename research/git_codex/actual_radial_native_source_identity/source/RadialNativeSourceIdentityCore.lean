import RadialNativeSourceIdentityTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRadialNativeSourceIdentity

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ActualJointDeepTransport HCAllStrataCriticalValueContract NativeComparisonTransport
open ControlledAllStrataAttachment NativeJointSuspension
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead ActualOriginalCellularReadNormalization
open ActualConstructedCellLevelTrace ActualOriginalHandleBoundary ActualOriginalThreeCoreBoundaryRadial
open ActualSphereHomologyOutwardComparison
open ActualOriginalThreeCoreConnecting ActualNativeAttachingGapFlow
open RegularLevelSmoothTransport ActualOriginalSphereIdentification ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualOriginalNativeThreeBoundary ActualOriginalUpperLevelNormalProduct ActualSameBandReadExtension
open ActualRetainedCocoreFinishHomotopy ActualSmallNativeBeltBandShell ActualModelZeroCocoreAxis
open NormalTubeParallelTransversality FramedSphereTransport ActualOriginalParallelCollapseHomotopy
open ActualOriginalSameBandSmallNativeBelt ActualSuspensionChoiceIsotopy
open ActualTubeCorrection RelativeMarkedTrace ActualFreeFaceLevelIsotopy
open ActualFixedRoundingRadialComparison
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open ActualRadialReadNormalProduct

/-- Only the actual index equality cast is simplified, before any dependent
original chart is touched. The entire positive source vector is retained. -/
theorem cast_zero_negative (k : ℕ) (h : k=2) (z : CoreSphere) :
    ((handleIndexHomeomorph k h
      ((⟨0,by simp⟩:ClosedCell 2),closedPositiveSphere z)).1 :
      EuclideanSpace ℝ (Fin k))=0 := by
  subst k
  rfl

theorem radialZeroSourceIdentityTarget_holds : radialZeroSourceIdentityTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v c ρ N F A p h₂ z
  have hzero : ((selectedCellParameters F p h₂
      (closedCore zeroOpenCore,closedPositiveSphere z)).1 :
      EuclideanSpace ℝ (Fin (F.interior.k p.val)))=0 :=
    cast_zero_negative (F.interior.k p.val) h₂ z
  change (A.DI p).χ (recombine (F.interior.hk p.val)
    (Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2) •
      (selectedCellParameters F p h₂ (closedCore zeroOpenCore,closedPositiveSphere z)).1.val)
    (Real.sqrt ((2*(A.qI p).ε+(A.qI p).r^2)*
      ‖(selectedCellParameters F p h₂
        (closedCore zeroOpenCore,closedPositiveSphere z)).1.val‖^2+2*(A.qI p).ε) •
      (selectedCellParameters F p h₂
        (closedCore zeroOpenCore,closedPositiveSphere z)).2.val))=_
  rw [(A.sameI p).1,hzero]
  simp only [smul_zero,norm_zero,zero_pow (by decide : 2≠0),mul_zero,zero_add]
  rfl

theorem nativeThreeInverseSourceIdentityTarget_holds :
    nativeThreeInverseSourceIdentityTarget := by
  intro P _ _ _ _ U g hg lo hi c₃ R D₃ hOld B α hα t ht z
  let _ := bandLevelChartedSpace R hg α hα
  let _ := bandLevelChartedSpace R hg t ht
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) hOld
  change (B.maps α hα t ht).symm
    (B.maps (c₃-handleHeight D₃) hOld t ht
      (attachingSphereAt D₃ (cellBoundary3Sphere.symm z)))=
    B.maps (c₃-handleHeight D₃) hOld α hα
      (attachingSphereAt D₃ (cellBoundary3Sphere.symm z))
  rw [←B.cocycle (c₃-handleHeight D₃) hOld α hα t ht
    (attachingSphereAt D₃ (cellBoundary3Sphere.symm z))]
  exact (B.maps α hα t ht).symm_apply_apply _

#print axioms radialZeroSourceIdentityTarget_holds
#print axioms nativeThreeInverseSourceIdentityTarget_holds
end Poincare4D.ActualRadialNativeSourceIdentity
