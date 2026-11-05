import RadialNativeSourceIdentityCore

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

theorem actual_radial_zero_source_identity : radialZeroSourceIdentityTarget :=
  radialZeroSourceIdentityTarget_holds

theorem actual_native_three_inverse_source_identity : nativeThreeInverseSourceIdentityTarget :=
  nativeThreeInverseSourceIdentityTarget_holds

theorem actual_radial_zero_source_identity_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (f₀ : P→ℝ) (f₁ : U→ℝ) (u v c ρ : ℝ)
    (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₂ : F.interior.k p.val=2) (z : CoreSphere),
    radialOutgoingPoint F A p h₂ (zeroOpenCore,z)=
      (F.interior.D p.val).χ (recombine (F.interior.hk p.val) 0
        (Real.sqrt (2*(A.qI p).ε) • positiveDirection F p h₂ z)) :=
  actual_radial_zero_source_identity

theorem actual_native_three_inverse_source_identity_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (lo hi c₃ : ℝ)
    (R : RegularBand U g lo hi)
    (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (hOld : c₃-handleHeight D₃∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi R)
    (α : ℝ) (hα : α∈Icc lo hi) (t : ℝ) (ht : t∈Icc lo hi)
    (z : CoreSphere),
    let _ := bandLevelChartedSpace R hg α hα
    let _ := bandLevelChartedSpace R hg t ht
    (B.maps α hα t ht).symm (originalAttachingFamily D₃ hOld B t ht z)=
      originalAttachingFamily D₃ hOld B α hα z :=
  actual_native_three_inverse_source_identity

#print axioms actual_radial_zero_source_identity
#print axioms actual_native_three_inverse_source_identity
#print axioms actual_radial_zero_source_identity_literal
#print axioms actual_native_three_inverse_source_identity_literal
end Poincare4D.ActualRadialNativeSourceIdentity
