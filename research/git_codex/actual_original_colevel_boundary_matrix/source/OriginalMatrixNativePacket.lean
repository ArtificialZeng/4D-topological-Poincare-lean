import OriginalMatrixEntryValue

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalColevelBoundaryMatrix
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ActualJointDeepTransport HCAllStrataCriticalValueContract NativeComparisonTransport
open ControlledAllStrataAttachment NativeJointSuspension
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead ActualOriginalCellularReadNormalization
open ActualConstructedCellLevelTrace ActualOriginalHandleBoundary ActualOriginalThreeCoreBoundaryRadial
open ActualSphereHomologyOutwardComparison ActualOriginalThreeCoreConnecting ActualNativeAttachingGapFlow
open RegularLevelSmoothTransport ActualOriginalSphereIdentification ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualOriginalNativeThreeBoundary ActualOriginalUpperLevelNormalProduct ActualSameBandReadExtension
open ActualRetainedCocoreFinishHomotopy ActualOriginalSameBandSmallNativeBelt
open CountableMorseSupplier RegularMorseSphereLevels RegularChartFamilyRefinement
open FiniteCommonCriticalAttachments ActualRefinedAdjacentCountBand
open ActualNativeStageInclusionPi1
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}


open ActualOriginalAdjacentStageRead

open ActualUniformAdjacentStageWitnesses

open ActualAdjacentRadialReadClass
open ActualUniformNativeThreeRead ActualChosenColevelCoordinates ActualColevelTwoBasis
open ActualAllStrataLocalTwoPair

open ActualUniformChosenColevelCoordinates ActualAdjacentColevelBoundary ActualColevelThreeBasis
variable {c ρ c₂ ρ₂ : ℝ}

open ActualNativeThreeLowerRead ActualColevelThreeNativeColumn

/-- The actual SAME old native packet is strengthened inside its existing
source/LES/read subtree. Every old witness is returned unchanged. -/
theorem nativeThreeMatrixReadProperty_of_working
    (F : JointFamily U g f₀ f₁ u v N)
    (A₂ : JointRoundings F c₂ ρ₂) (a₂ : A₂.cut.adjunction≃ₜupperCarrier F A₂)
    (C₂ : ReadGeometry F A₂ a₂)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (h₂ : F.interior.k p₂.val=2)
    (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (lo hi : ℝ) (R : RegularBand U g lo hi)
    (hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi R) (t : ℝ) (ht : t∈Icc lo hi)
    (Q : C(A.cut.lowerSet,OnePoint OpenCore))
    (Rt : C(FullLevel U g t,OnePoint OpenCore))
    (hαβ : c₂+A₂.b/4≤c-A.cut.δ)
    (Sret : StrongSublevelRetraction g (c₂+A₂.b/4) (c-A.cut.δ) hαβ)
    (R₂ : C(upperCarrier F A₂,OnePoint OpenCore))
    (hR : upperSelectedReadSpecification A₂.cut a₂ p₂ h₂ R₂)
    (hQ : Q=R₂.comp Sret.retract)
    (h : nativeThreeWorkingReadProperty F A a hg p h₃ lo hi R hband B t ht Q Rt) :
    nativeThreeMatrixReadProperty F A₂ a₂ C₂ p₂ h₂ A a hg p h₃ lo hi R hband B t ht Q Rt hαβ Sret := by
  let D₃:=indexThreeChart (F.interior.D p.val) h₃
  let L:=transportedCutLower F A.cut a
  let _:=bandLevelChartedSpace R hg (g p.val.val-handleHeight D₃) hband
  let _:=bandLevelChartedSpace R hg t ht
  obtain ⟨Hlower,hHpoint,hHdeep,hHinverse,Rtilde,hRtilde,hReadH,hLo,K,hKpoint,hK,ℓ,hℓ,n,hn,hnLevel,bOld,bNative,hbOld,hbNative,radialH,hRadial,hgap,trajectory,hFlowZero,hFlowOne,hFlowPoint,hFlowMaps,hFlowLevel,hFlowEnds,transportedH,hTransported,hOldLES,hNativeLES,hNative,hNativePhysical,hReadNative,hReadClass,hWorking⟩:=h
  have hv:=oldWorkingRead_entry_value F A₂ a₂ C₂ A a p₂ h₂ R₂ hR p h₃ hαβ Sret
    Q hQ Hlower hHpoint Rtilde hRtilde K hK hKpoint
    (integralSingularHomologyMap 2 (Rt.comp (originalAttachingFamily D₃ hband B t ht))
      integralCanonicalSphereClass) hWorking
  exact ⟨Hlower,hHpoint,hHdeep,hHinverse,Rtilde,hRtilde,hReadH,hLo,K,hKpoint,hK,ℓ,hℓ,n,hn,hnLevel,bOld,bNative,hbOld,hbNative,radialH,hRadial,hgap,trajectory,hFlowZero,hFlowOne,hFlowPoint,hFlowMaps,hFlowLevel,hFlowEnds,transportedH,hTransported,hOldLES,hNativeLES,hNative,hNativePhysical,hReadNative,hReadClass,hWorking,hv⟩

/-- Forget just the appended entry value, preserving the entire SAME old packet. -/
theorem nativeThreeMatrixReadProperty_forget
    (F : JointFamily U g f₀ f₁ u v N)
    (A₂ : JointRoundings F c₂ ρ₂) (a₂ : A₂.cut.adjunction≃ₜupperCarrier F A₂)
    (C₂ : ReadGeometry F A₂ a₂)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (h₂ : F.interior.k p₂.val=2)
    (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (lo hi : ℝ) (R : RegularBand U g lo hi)
    (hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi R) (t : ℝ) (ht : t∈Icc lo hi)
    (Q : C(A.cut.lowerSet,OnePoint OpenCore))
    (Rt : C(FullLevel U g t,OnePoint OpenCore))
    (hαβ : c₂+A₂.b/4≤c-A.cut.δ)
    (Sret : StrongSublevelRetraction g (c₂+A₂.b/4) (c-A.cut.δ) hαβ)
    (h : nativeThreeMatrixReadProperty F A₂ a₂ C₂ p₂ h₂ A a hg p h₃ lo hi R hband B t ht Q Rt hαβ Sret) :
    nativeThreeWorkingReadProperty F A a hg p h₃ lo hi R hband B t ht Q Rt := by
  let D₃:=indexThreeChart (F.interior.D p.val) h₃
  let L:=transportedCutLower F A.cut a
  let _:=bandLevelChartedSpace R hg (g p.val.val-handleHeight D₃) hband
  let _:=bandLevelChartedSpace R hg t ht
  obtain ⟨Hlower,hHpoint,hHdeep,hHinverse,Rtilde,hRtilde,hReadH,hLo,K,hKpoint,hK,ℓ,hℓ,n,hn,hnLevel,bOld,bNative,hbOld,hbNative,radialH,hRadial,hgap,trajectory,hFlowZero,hFlowOne,hFlowPoint,hFlowMaps,hFlowLevel,hFlowEnds,transportedH,hTransported,hOldLES,hNativeLES,hNative,hNativePhysical,hReadNative,hReadClass,hWorking,_hvalue⟩:=h
  exact ⟨Hlower,hHpoint,hHdeep,hHinverse,Rtilde,hRtilde,hReadH,hLo,K,hKpoint,hK,ℓ,hℓ,n,hn,hnLevel,bOld,bNative,hbOld,hbNative,radialH,hRadial,hgap,trajectory,hFlowZero,hFlowOne,hFlowPoint,hFlowMaps,hFlowLevel,hFlowEnds,transportedH,hTransported,hOldLES,hNativeLES,hNative,hNativePhysical,hReadNative,hReadClass,hWorking⟩

#print axioms nativeThreeMatrixReadProperty_of_working
#print axioms nativeThreeMatrixReadProperty_forget
end Poincare4D.ActualOriginalColevelBoundaryMatrix
