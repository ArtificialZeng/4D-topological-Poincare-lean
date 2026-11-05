import OriginalMatrixForwardZeroAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalMatrixForwardZero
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

open ActualOriginalColevelBoundaryMatrix ActualOriginalNativeReadZero
open OriginalCountableMorseDecomposition ActualOriginalNormalTubeCollapse
open ActualOriginalHomologicalIncidence ManifoldRelativeImmersion NormalTubeParallelTransversality FramedSphereTransport

/-- Project only the already-proved actual entry value from the ENTIRE
retained native matrix packet. No source/cast/value theorem is re-proved. -/
theorem nativeThreeMatrixReadProperty_entry_value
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
    integralAbsoluteToRelative 2 targetPoint
      (integralSingularHomologyMap 2
        (Rt.comp (originalAttachingFamily (indexThreeChart (F.interior.D p.val) h₃) hband B t ht))
        integralCanonicalSphereClass)=
      adjacentBoundaryEntry F A₂ a₂ C₂ A a hαβ Sret
        ⟨.inl p₂,h₂⟩ ⟨.inl p,h₃⟩ • targetGenerator := by
  let D₃:=indexThreeChart (F.interior.D p.val) h₃
  let L:=transportedCutLower F A.cut a
  let _:=bandLevelChartedSpace R hg (g p.val.val-handleHeight D₃) hband
  let _:=bandLevelChartedSpace R hg t ht
  obtain ⟨Hlower,hHpoint,hHdeep,hHinverse,Rtilde,hRtilde,hReadH,hLo,K,hKpoint,hK,ℓ,hℓ,n,hn,hnLevel,bOld,bNative,hbOld,hbNative,radialH,hRadial,hgap,trajectory,hFlowZero,hFlowOne,hFlowPoint,hFlowMaps,hFlowLevel,hFlowEnds,transportedH,hTransported,hOldLES,hNativeLES,hNative,hNativePhysical,hReadNative,hReadClass,hWorking,hvalue⟩:=h
  exact hvalue

/-- SAME matrix entry and SAME working class are zero exactly when the
TRUE forward native tube count is zero, for ALL original parallel normals.
The original Root caller internally supplies this packet and P connectivity. -/
theorem nativeEntryForwardZeroProperty_of_matrix [SimplyConnectedSpace P]
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk₂ : F.interior.k p₂.val=2)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk₃ : F.interior.k p₃.val=3)
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (hα : c₂+W₂.A.b/4∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi)
    (R₂ : C(upperCarrier F W₂.A,OnePoint OpenCore))
    (Rt : C(FullLevel U g t,OnePoint OpenCore))
    (hradial : sameStageRadialBandReadProperty F c₂ η hg W₂ p₂ hk₂ R₂ lo hi Rband hα B t ht Rt)
    (hOld₂ : g p₂.val.val+(handleRadius (indexTwoChart (F.interior.D p₂.val) hk₂))^2/2∈Icc lo hi)
    (hOld₃ : g p₃.val.val-handleHeight (indexThreeChart (F.interior.D p₃.val) hk₃)∈Icc lo hi)
    (hαβ : c₂+W₂.A.b/4≤c₃-W₃.A.cut.δ)
    (Sret : StrongSublevelRetraction g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) hαβ)
    (Q : C(W₃.A.cut.lowerSet,OnePoint OpenCore))
    (hpacket : nativeThreeMatrixReadProperty F W₂.A W₂.a W₂.C p₂ hk₂ W₃.A W₃.a hg p₃ hk₃
      lo hi Rband hOld₃ B t ht Q Rt hαβ Sret) :
    nativeEntryForwardZeroProperty F c₂ c₃ hg p₂ hk₂ p₃ hk₃ lo hi Rband hOld₂ hOld₃
      (c₂+W₂.A.b/4) hα B t ht Rt
      (adjacentBoundaryEntry F W₂.A W₂.a W₂.C W₃.A W₃.a hαβ Sret
        ⟨.inl p₂,hk₂⟩ ⟨.inl p₃,hk₃⟩) := by
  have hv:=nativeThreeMatrixReadProperty_entry_value F W₂.A W₂.a W₂.C p₂ hk₂ W₃.A W₃.a hg p₃ hk₃
    lo hi Rband hOld₃ B t ht Q Rt hαβ Sret hpacket
  have he:=entry_zero_iff_working_class_zero _ _ hv
  have hn:=nativeOriginalReadZero_of_sameStage F c₂ c₃ η hg W₂.C.sublevels W₂
    p₂ hk₂ p₃ hk₃ lo hi Rband hα B t ht R₂ Rt hradial hOld₂ hOld₃
  dsimp only [nativeOriginalReadZeroProperty] at hn
  dsimp only [nativeEntryForwardZeroProperty]
  intro ν
  exact he.trans (hn ν)

#print axioms nativeThreeMatrixReadProperty_entry_value
#print axioms nativeEntryForwardZeroProperty_of_matrix
end Poincare4D.ActualOriginalMatrixForwardZero
