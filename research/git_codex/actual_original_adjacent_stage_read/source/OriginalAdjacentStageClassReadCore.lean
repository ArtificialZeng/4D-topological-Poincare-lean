import OriginalAdjacentStageClassReadTarget
import OriginalAdjacentStageReadMain
import NativeThreeLowerReadMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalAdjacentStageRead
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




open ActualNativeThreeLowerRead
variable {c ρ : ℝ}

/-- Reuse the entire actual lower3 packet. Pointwise restriction at the actual
working level transfers its SAME class read; no new class/geometry is assumed
by the original-data producer below. -/
theorem nativeThreeWorkingRead_of_lowerRead
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (lo hi : ℝ) (R : RegularBand U g lo hi)
    (hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi R) (t : ℝ) (ht : t∈Icc lo hi)
    (Q : C(A.cut.lowerSet,OnePoint OpenCore))
    (Rt : C(FullLevel U g t,OnePoint OpenCore))
    (hpoint : ∀x : A.cut.lowerSet,∀hx : g x.val=t,Rt ⟨x.val,hx⟩=Q x)
    (hpacket : nativeThreeLowerReadProperty F A a hg p h₃ lo hi R hband B t ht Q) :
    nativeThreeWorkingReadProperty F A a hg p h₃ lo hi R hband B t ht Q Rt := by
  obtain ⟨Hlower,hHpoint,hHdeep,hinv,Rtilde,hRtilde,hread,hLo,K,hKpoint,hK,ℓ,hℓ,n,hn,
    hnLevel,bOld,bNative,hbOld,hbNative,radialH,hRadial,hgap,trajectory,hFlowZero,hFlowOne,
    hFlowPoint,hFlowMaps,hFlowLevel,hFlowEnds,transportedH,hTransported,hOldLES,hNativeLES,
    hNative,hNativePhysical,hReadNative,hReadClass⟩ := hpacket
  have hmap : Q.comp n=Rt.comp
      (originalAttachingFamily (indexThreeChart (F.interior.D p.val) h₃) hband B t ht) := by
    apply ContinuousMap.ext
    intro z
    exact (hpoint (n z) (hnLevel z)).symm.trans (congrArg Rt (Subtype.ext (hn z)))
  have hWorkingClass := hReadClass
  rw [hmap] at hWorkingClass
  exact ⟨Hlower,hHpoint,hHdeep,hinv,Rtilde,hRtilde,hread,hLo,K,hKpoint,hK,ℓ,hℓ,n,hn,
    hnLevel,bOld,bNative,hbOld,hbNative,radialH,hRadial,hgap,trajectory,hFlowZero,hFlowOne,
    hFlowPoint,hFlowMaps,hFlowLevel,hFlowEnds,transportedH,hTransported,hOldLES,hNativeLES,
    hNative,hNativePhysical,hReadNative,hReadClass,hWorkingClass⟩

/-- Original two-stage source, actual complete read packet and SAME native3
physical/LES/working-level read junction. Every success object is constructed. -/
theorem originalAdjacentStageClassReadTarget_holds : originalAdjacentStageClassReadTarget := by
  intro P _ _ _ _ U g f₀ f₁ A₀ hg u v N F₀ hends
  dsimp only
  intro i j hadj p₂ hk₂ p₃ hk₃
  let F := refinedJointFamily A₀ F₀
  let c₂ := value F i
  let c₃ := value F j
  let η := (c₃-c₂)/8
  obtain ⟨W₂,W₃,Rband,B,hcα,hασ₂,hσ₂t,htσ₃,hσ₃β,hβc,hα,hσ₂,hσ₃,ht,hαt,htcut,
    htdeep,hα',hβ,hαβ,R₂,hchoice,Sret,readβ,hfacts⟩ :=
    actual_original_adjacent_stage_read P U g f₀ f₁ A₀ hg u v N F₀ hends i j hadj p₂ hk₂ p₃ hk₃
  let α := c₂+W₂.A.b/4
  let β := c₃-W₃.A.cut.δ
  let t := (c₂+c₃)/2
  let _ := bandLevelChartedSpace Rband hg α hα'
  let _ := bandLevelChartedSpace Rband hg t ht
  have hmem (x : FullLevel U g t) : x.val∈sublevel g β := by
    change g x.val≤β
    rw [x.property]
    exact ht.2
  let inc : C(FullLevel U g t,SublevelSpace g β) :=
    ⟨fun x=>⟨x.val,hmem x⟩,continuous_subtype_val.subtype_mk hmem⟩
  let Rt : C(FullLevel U g t,OnePoint OpenCore) := readβ.comp inc
  have hrestrict (x : FullLevel U g t) :
      Rt x=readβ ⟨x.val,by change g x.val≤β;rw [x.property];exact ht.2⟩ := rfl
  have hspec := hfacts.1
  have heq := hfacts.2.1
  have hinverse (x : FullLevel U g t) :
      Rt x=R₂ ⟨((B.maps α hα' t ht).symm x).val,
        ((B.maps α hα' t ht).symm x).property.le⟩ := by
    change readβ (inc x)=_
    rw [heq]
    apply congrArg R₂
    apply Subtype.ext
    change (Sret.retract (inc x)).val=((B.maps α hα' t ht).symm x).val
    rw [hspec.1,B.inverse_flow]
    change B.dynamics.flow x.val (max 0 (g x.val-α))=B.dynamics.flow x.val (t-α)
    rw [x.property,max_eq_right (sub_nonneg.mpr hαt)]
  have hforward (x : FullLevel U g α) :
      Rt (B.maps α hα' t ht x)=R₂ ⟨x.val,x.property.le⟩ := by
    simpa only [Diffeomorph.symm_apply_apply] using hinverse (B.maps α hα' t ht x)
  have hpoint (x : W₃.A.cut.lowerSet) (hx : g x.val=t) :
      Rt ⟨x.val,hx⟩=readβ x := rfl
  have hnative := actual_native_three_lower_read P U g f₀ f₁ u v N F c₃ W₃.ρ W₃.A W₃.a
    hg W₃.C.deep p₃ hk₃ α β Rband hσ₃ B t ht htdeep.le readβ
  have hworking := nativeThreeWorkingRead_of_lowerRead F W₃.A W₃.a hg p₃ hk₃
    α β Rband hσ₃ B t ht readβ Rt hpoint hnative
  change adjacentStageClassReadProperty F c₂ c₃ η hg p₂ hk₂ p₃ hk₃
  exact ⟨W₂,W₃,Rband,B,hcα,hασ₂,hσ₂t,htσ₃,hσ₃β,hβc,hα,hσ₂,hσ₃,ht,hαt,htcut,
    htdeep,hα',hβ,hαβ,R₂,hchoice,Sret,readβ,hfacts,hσ₃,ht,Rt,hrestrict,hinverse,hforward,hworking⟩

#print axioms nativeThreeWorkingRead_of_lowerRead
#print axioms originalAdjacentStageClassReadTarget_holds
end Poincare4D.ActualOriginalAdjacentStageRead
