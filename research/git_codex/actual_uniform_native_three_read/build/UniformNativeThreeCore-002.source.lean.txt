import UniformNativeThreeTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualUniformNativeThreeRead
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

/-- Forget only the new working/native tail, keeping the exact old stages,
retraction and both complete row families, rather than reselecting witnesses. -/
theorem uniformNativeThreeRowsProperty_forget
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (Rband : RegularBand U g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (B : SmoothTransportFamily U g hg (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband)
    (h : uniformNativeThreeRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B) :
    uniformRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B := by
  obtain ⟨hα,hβ,hαβ,Sret,hS,hspec,R₂,readβ,hrows,_htail⟩:=h
  exact ⟨hα,hβ,hαβ,Sret,hS,hspec,R₂,readβ,hrows⟩

/-- SAME complete uniform inputs from the proved preceding producer; every
working read is the literal restriction of that row's SAME readBeta, chosen
once before the original three-core columns are examined. -/
theorem uniformNativeThreeRowsProperty_of_uniformRows
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (Rband : RegularBand U g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (B : SmoothTransportFamily U g hg (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband)
    (hband : uniformBandFacts F c₂ c₃ η hg W₂ W₃)
    (hrows : uniformRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B) :
    uniformNativeThreeRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B := by
  let α:=c₂+W₂.A.b/4
  let β:=c₃-W₃.A.cut.δ
  let t:=(c₂+c₃)/2
  obtain ⟨hα,hβ,hαβ,Sret,hS,hspec,R₂,readβ,hrow⟩:=hrows
  rcases hband with ⟨_,hαt,_,_,_,_,ht,htdeep,_,hthree⟩
  let _:=bandLevelChartedSpace Rband hg α hα
  let _:=bandLevelChartedSpace Rband hg t ht
  have hmem (x : FullLevel U g t) : g x.val≤β := by
    rw [x.property]
    exact ht.2
  let inc : C(FullLevel U g t,SublevelSpace g β):=
    ⟨fun x=>⟨x.val,hmem x⟩,continuous_subtype_val.subtype_mk hmem⟩
  let Rt : ∀p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂,
      ∀_hk₂ : F.interior.k p₂.val=2,C(FullLevel U g t,OnePoint OpenCore) :=
    fun p₂ hk₂=>(readβ p₂ hk₂).comp inc
  refine ⟨hα,hβ,hαβ,Sret,hS,hspec,R₂,readβ,hrow,ht,Rt,?_⟩
  intro p₂ hk₂
  have hrestrict (x : FullLevel U g t) : Rt p₂ hk₂ x=
      readβ p₂ hk₂ ⟨x.val,by change g x.val≤β;rw [x.property];exact ht.2⟩ := rfl
  have hinverse (x : FullLevel U g t) : Rt p₂ hk₂ x=
      R₂ p₂ hk₂ ⟨((B.maps α hα t ht).symm x).val,
        ((B.maps α hα t ht).symm x).property.le⟩ := by
    change readβ p₂ hk₂ (inc x)=_
    rw [(hrow p₂ hk₂).2.1]
    apply congrArg (R₂ p₂ hk₂)
    apply Subtype.ext
    change (Sret.retract (inc x)).val=((B.maps α hα t ht).symm x).val
    rw [hspec.1,B.inverse_flow]
    change B.dynamics.flow x.val (max 0 (g x.val-α))=B.dynamics.flow x.val (t-α)
    rw [x.property,max_eq_right (sub_nonneg.mpr hαt.le)]
  have hforward (x : FullLevel U g α) : Rt p₂ hk₂ (B.maps α hα t ht x)=
      R₂ p₂ hk₂ ⟨x.val,x.property.le⟩ := by
    simpa only [Diffeomorph.symm_apply_apply] using hinverse (B.maps α hα t ht x)
  refine ⟨hrestrict,hinverse,hforward,?_⟩
  intro p₃ hk₃
  have hσ₃:= (hthree p₃ hk₃).2.2
  refine ⟨hσ₃,?_⟩
  have hpoint (x : W₃.A.cut.lowerSet) (hx : g x.val=t) :
      Rt p₂ hk₂ ⟨x.val,hx⟩=readβ p₂ hk₂ x := rfl
  have hnative:=ActualNativeThreeLowerRead.actual_native_three_lower_read P U g f₀ f₁ u v N F c₃ W₃.ρ W₃.A W₃.a
    hg W₃.C.deep p₃ hk₃ α β Rband hσ₃ B t ht htdeep.le (readβ p₂ hk₂)
  exact nativeThreeWorkingRead_of_lowerRead F W₃.A W₃.a hg p₃ hk₃
    α β Rband hσ₃ B t ht (readβ p₂ hk₂) (Rt p₂ hk₂) hpoint hnative

/-- Original data internally supplies every old uniform witness once, then
adds the entire native-three packet for every actual row/column pair. -/
theorem uniformNativeThreeReadTarget_holds : uniformNativeThreeReadTarget := by
  intro P _ _ _ _ U g f₀ f₁ A₀ hg u v N F₀ hends
  dsimp only
  intro i j hadj
  let F:=refinedJointFamily A₀ F₀
  let c₂:=value F i
  let c₃:=value F j
  let η:=(c₃-c₂)/8
  obtain ⟨W₂,W₃,Rband,B,hband,hrows⟩:=
    actual_uniform_adjacent_stage_rows P U g f₀ f₁ A₀ hg u v N F₀ hends i j hadj
  exact ⟨W₂,W₃,Rband,B,hband,
    uniformNativeThreeRowsProperty_of_uniformRows F c₂ c₃ η hg W₂ W₃ Rband B hband hrows⟩

#print axioms uniformNativeThreeRowsProperty_forget
#print axioms uniformNativeThreeRowsProperty_of_uniformRows
#print axioms uniformNativeThreeReadTarget_holds
end Poincare4D.ActualUniformNativeThreeRead
