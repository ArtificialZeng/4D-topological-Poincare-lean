import UniformAdjacentBandGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualUniformAdjacentStageWitnesses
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

/-- Congruence for the genuine induced pair map, including its MapsTo proof. -/
private theorem actualRelativeMap_congr {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (A : Set X) (D : Set Y) (f h : C(X,Y))
    (hf : MapsTo f A D) (hh : MapsTo h A D) (e : f=h) :
    integralRelativeHomologyMap n f hf=integralRelativeHomologyMap n h hh := by
  cases e
  rfl

omit [T2Space P] in
/-- Retain complete BandReadFacts for the already constructed deterministic
SAME-B strong deformation, without selecting a new deformation per row. -/
theorem fixedSameBandReadFacts
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    {lo hi : ℝ} (Rband : RegularBand U g lo hi)
    (α β : ℝ) (hα : α∈Icc lo hi) (hβ : β∈Icc lo hi) (hαβ : α≤β)
    (B : SmoothTransportFamily U g hg lo hi Rband) (d : ℝ) (hd : d≤α)
    (readα : C(SublevelSpace g α,OnePoint OpenCore))
    (hdeep : ∀x : SublevelSpace g α,g x.val≤d → readα x=OnePoint.infty) :
    let S:=actualSameBandRetraction hg α β hα hβ hαβ B
    BandReadFacts hg Rband α β hα hβ hαβ B d readα S (readα.comp S.retract) := by
  let _:=bandLevelChartedSpace Rband hg α hα
  let _:=bandLevelChartedSpace Rband hg β hβ
  let S:=actualSameBandRetraction hg α β hα hβ hαβ B
  let readβ : C(SublevelSpace g β,OnePoint OpenCore):=readα.comp S.retract
  have hspec:=actualSameBandRetraction_specification hg α β hα hβ hαβ B
  have hleft (x : SublevelSpace g α) :
      S.retract (ActualNativeStageInclusionPi1.sublevelInclusion hαβ x)=x :=
    congrArg (fun f : C(SublevelSpace g α,SublevelSpace g α)=>f x) S.left_inverse
  have hold (x : SublevelSpace g α) :
      readβ (ActualNativeStageInclusionPi1.sublevelInclusion hαβ x)=readα x :=
    congrArg readα (hleft x)
  have hdeepβ (x : SublevelSpace g β) (hx : g x.val≤d) : readβ x=OnePoint.infty := by
    let xα : SublevelSpace g α:=⟨x.val,hx.trans hd⟩
    have he : ActualNativeStageInclusionPi1.sublevelInclusion hαβ xα=x := Subtype.ext rfl
    exact (congrArg readβ he.symm).trans ((hold xα).trans (hdeep xα hx))
  have hreadα : MapsTo readα (bandDeepSubset (g:=g) α d)
      ({OnePoint.infty}:Set (OnePoint OpenCore)) := fun x hx=>hdeep x hx
  have hreadβ : MapsTo readβ (bandDeepSubset (g:=g) β d)
      ({OnePoint.infty}:Set (OnePoint OpenCore)) := fun x hx=>hdeepβ x hx
  have hfun : readβ.comp (ActualNativeStageInclusionPi1.sublevelInclusion hαβ)=readα :=
    ContinuousMap.ext hold
  refine ⟨hspec,rfl,hold,?_,hdeepβ,sameBandDeepInclusion α β d hαβ,
    hreadα,hreadβ,sameBand_relative_inclusion_bijective α β d hαβ hd S,?_⟩
  · intro x
    have hinv : S.retract
        ⟨(B.maps α hα β hβ x).val,(B.maps α hα β hβ x).property.le⟩=
        ⟨x.val,x.property.le⟩ := by
      rcases hspec with ⟨_,_,_,_,_,_,_,_,h,_⟩
      exact h x
    exact congrArg readα hinv
  · intro n
    calc
      (integralRelativeHomologyMap n readβ hreadβ).comp
          (integralRelativeHomologyMap n (ActualNativeStageInclusionPi1.sublevelInclusion hαβ)
            (sameBandDeepInclusion α β d hαβ))=
        integralRelativeHomologyMap n
          (readβ.comp (ActualNativeStageInclusionPi1.sublevelInclusion hαβ))
          (hreadβ.comp (sameBandDeepInclusion α β d hαβ)) :=
        (integralRelativeHomologyMap_comp n _ _ _ _).symm
      _=integralRelativeHomologyMap n readα hreadα :=
        actualRelativeMap_congr n _ _ _ _ _ _ hfun

/-- Construct ONE actual retraction before the whole row family; the row
choice depends only on its source point, never on a future three-core point. -/
theorem uniformRowsProperty_holds
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W₂ : StageWitness F c₂ η hg) (W₃ : StageWitness F c₃ η hg)
    (Rband : RegularBand U g (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ))
    (B : SmoothTransportFamily U g hg (c₂+W₂.A.b/4) (c₃-W₃.A.cut.δ) Rband)
    (hfacts : uniformBandFacts F c₂ c₃ η hg W₂ W₃) :
    uniformRowsProperty F c₂ c₃ η hg W₂ W₃ Rband B := by
  let α:=c₂+W₂.A.b/4
  let β:=c₃-W₃.A.cut.δ
  rcases hfacts with ⟨_,_,_,_,hα,hβ,_,_,_,_⟩
  have hαβ : α≤β:=hα.2
  let Sret:=actualSameBandRetraction hg α β hα hβ hαβ B
  let R₂ : ∀p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂,
      ∀_hk₂ : F.interior.k p₂.val=2,C(upperCarrier F W₂.A,OnePoint OpenCore) :=
    fun p₂ hk₂=>Classical.choose (stage_witness_chosen_read W₂ p₂ hk₂)
  have hR₂ (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk₂ : F.interior.k p₂.val=2) :
      ChosenStageRead F W₂.A W₂.a hg p₂ hk₂ (R₂ p₂ hk₂) :=
    Classical.choose_spec (stage_witness_chosen_read W₂ p₂ hk₂)
  let readβ : ∀p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂,
      ∀_hk₂ : F.interior.k p₂.val=2,C(SublevelSpace g β,OnePoint OpenCore) :=
    fun p₂ hk₂=>(R₂ p₂ hk₂).comp Sret.retract
  refine ⟨hα,hβ,hαβ,Sret,rfl,
    actualSameBandRetraction_specification hg α β hα hβ hαβ B,R₂,readβ,?_⟩
  intro p₂ hk₂
  refine ⟨hR₂ p₂ hk₂,rfl,?_⟩
  exact fixedSameBandReadFacts hg Rband α β hα hβ hαβ B (c₂-W₂.A.b)
    (by dsimp only [α];linarith [W₂.A.positive]) (R₂ p₂ hk₂) (hR₂ p₂ hk₂).2.1

/-- Entire original input internally supplies the two fixed stages, one band,
one retraction and all complete row reads; no successful coherence is a premise. -/
theorem uniformAdjacentStageRowsTarget_holds : uniformAdjacentStageRowsTarget := by
  intro P _ _ _ _ U g f₀ f₁ A₀ hg u v N F₀ hends
  dsimp only
  intro i j hadj
  let F:=refinedJointFamily A₀ F₀
  let c₂:=value F i
  let c₃:=value F j
  let η:=(c₃-c₂)/8
  obtain ⟨W₂,W₃,Rband,B,hfacts⟩ :=
    uniformAdjacentStageBandTarget_holds P U g f₀ f₁ A₀ hg u v N F₀ hends i j hadj
  exact ⟨W₂,W₃,Rband,B,hfacts,uniformRowsProperty_holds F c₂ c₃ η hg W₂ W₃ Rband B hfacts⟩

#print axioms fixedSameBandReadFacts
#print axioms uniformRowsProperty_holds
#print axioms uniformAdjacentStageRowsTarget_holds
end Poincare4D.ActualUniformAdjacentStageWitnesses
