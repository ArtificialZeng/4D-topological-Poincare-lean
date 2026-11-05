import OriginalAdjacentStageReadTarget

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



/-- Internally package precisely the old full original tuple, with no discarded branch. -/
theorem exists_stage_witness
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c∈allCriticalValues F) (η : ℝ) (hη : 0<η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀d : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤d})
    (hbottom : ∀x : P,g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U,g (top (U:Set P) x)=f₁ x) :
    Nonempty (StageWitness F c η hg) := by
  obtain ⟨ρ,hρ,hρη,A,S,E,hE,e,hevalue,hefix,heifix,heends,heiends,hdeep,
    a,ha,halower,halowerdeep,hacell,haends,hreg,hcommon,C,hnorm,htrace,
    hcanonical,hreads,hfinish,hsmall,hthree,hnative⟩ :=
    actual_original_same_band_small_native_belt P U g f₀ f₁ u v N F hends c hc η hη hg hsub hbottom htop
  refine ⟨⟨ρ,A,S,E,e,a,C,?_⟩⟩
  exact ⟨hρ,hρη,hE,hevalue,hefix,heifix,heends,heiends,hdeep,
    ha,halower,halowerdeep,hacell,haends,hreg,hcommon,hnorm,htrace,
    hcanonical,hreads,hfinish,hsmall,hthree,hnative⟩

theorem stage_witness_rho_le {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ}
    {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} (W : StageWitness F c η hg) : W.ρ≤η :=
  W.facts.2.1

/-- Select the ACTUAL old read from the SAME entire retained stage branch. -/
theorem stage_witness_chosen_read {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ}
    {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} (W : StageWitness F c η hg)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hk : F.interior.k p.val=2) :
    ∃R₂ : C(upperCarrier F W.A,OnePoint OpenCore),ChosenStageRead F W.A W.a hg p hk R₂ := by
  obtain ⟨hρ,hρη,hE,hevalue,hefix,heifix,heends,heiends,hdeep,
    ha,halower,halowerdeep,hacell,haends,hreg,hcommon,hnorm,htrace,
    hcanonical,hreads,hfinish,hsmall,hthree,hnative⟩ := W.facts
  exact hreads p hk

/-- Both stage constructions, true original adjacent band, strict midpoint deep
bound and SAME complete S13 retraction/read packet are generated internally. -/
theorem originalAdjacentStageReadTarget_holds : originalAdjacentStageReadTarget := by
  intro P _ _ _ _ U g f₀ f₁ A₀ hg u v N F₀ hends
  dsimp only
  intro i j hadj p₂ hk₂ p₃ hk₃
  let F := refinedJointFamily A₀ F₀
  let c₂ := value F i
  let c₃ := value F j
  let η := (c₃-c₂)/8
  have hij : i<j := by change i.val<j.val; omega
  have hc₂₃ : c₂<c₃ := value_strictMono F hij
  have hη : 0<η := div_pos (sub_pos.mpr hc₂₃) (by norm_num)
  have hbottom : ∀x : P,g (bottom (U:Set P) x)=f₀ x :=
    fun x => congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq A₀) x
  have htop : ∀x : U,g (top (U:Set P) x)=f₁ x :=
    fun x => congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq A₀) x
  obtain ⟨W₂⟩ := exists_stage_witness F hends c₂ (value_mem F i) η hη hg A₀.sublevels hbottom htop
  obtain ⟨W₃⟩ := exists_stage_witness F hends c₃ (value_mem F j) η hη hg A₀.sublevels hbottom htop
  obtain ⟨Rband,B,hcα,hασ₂,hσ₂t,htσ₃,hσ₃β,hβc,hα,hσ₂,hσ₃,ht,hαt,htcut⟩ :=
    actual_refined_adjacent_count_band P U g f₀ f₁ A₀ hg u v N F₀ hends
      i j hadj p₂ hk₂ p₃ hk₃ W₂.ρ W₃.ρ W₂.A W₃.A
  let α := c₂+W₂.A.b/4
  let β := c₃-W₃.A.cut.δ
  let t := (c₂+c₃)/2
  have hb₃ : W₃.A.b≤η := W₃.A.small.trans (stage_witness_rho_le W₃)
  have htdeep : t<c₃-W₃.A.b := by
    change W₃.A.b≤(c₃-c₂)/8 at hb₃
    dsimp [t]
    linarith
  have hβ : β∈Icc α β := ⟨hα.2,le_rfl⟩
  have hαβ : α≤β := hα.2
  obtain ⟨R₂,hchoice⟩ := stage_witness_chosen_read W₂ p₂ hk₂
  obtain ⟨Sret,hspec,readβ,heq,hreadold,hreadtop,hreaddeep,
    hinc,hreadα,hreadβ,hbij,hsquare⟩ := hchoice.2.2.2 α β Rband β hα hβ hαβ B
  change adjacentStageReadProperty F c₂ c₃ η hg p₂ hk₂ p₃ hk₃
  refine ⟨W₂,W₃,Rband,B,hcα,hασ₂,hσ₂t,htσ₃,hσ₃β,hβc,hα,hσ₂,hσ₃,ht,hαt,htcut,
    htdeep,hα,hβ,hαβ,R₂,hchoice,Sret,readβ,?_⟩
  exact ⟨hspec,heq,hreadold,hreadtop,hreaddeep,hinc,hreadα,hreadβ,hbij,hsquare⟩

#print axioms exists_stage_witness
#print axioms stage_witness_chosen_read
#print axioms originalAdjacentStageReadTarget_holds
end Poincare4D.ActualOriginalAdjacentStageRead
