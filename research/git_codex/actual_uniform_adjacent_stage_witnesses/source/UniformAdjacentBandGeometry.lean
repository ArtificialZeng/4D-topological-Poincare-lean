import UniformAdjacentStageTarget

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

omit [T2Space P] in
/-- The other actual critical value can belong to ANY of the three strata.
No eligible opposite interior source is selected or assumed nonempty. -/
theorem selected_gap_le_critical_value
    (A₀ : OriginalMorseData U g f₀ f₁)
    (F₀ F : JointFamily U g f₀ f₁ u v N)
    (p : {x : CappedCylinder (U:Set P) | g x∈Icc u v ∧ IsCriticalPointAt nativeModel g x})
    (d : ℝ) (hd : d∈allCriticalValues F) (hne : d≠g p.val) :
    (selectedSphereChart A₀ F₀ p).δ≤|d-g p.val| := by
  by_contra h
  have hlt : |d-g p.val|<(selectedSphereChart A₀ F₀ p).δ := lt_of_not_ge h
  have hreg := (selectedSphereChart A₀ F₀ p).regular d hlt hne
  rcases (exact_membership_checkpoint F d).mp hd with
    ⟨x,_hx,hcrit,hval⟩ | ⟨x,_hx,hcrit,hval⟩ | ⟨x,_hx,hcrit,hval⟩
  · exact hreg.1 x hval hcrit
  · have heq := ActualIsolatedCriticalValueGap.original_bottom_restriction_eq A₀
    have hv : g (bottom (U:Set P) x)=d := (congrFun heq x).trans hval
    have hc : IsCriticalPointAt 𝓘(ℝ,Euclidean4)
        (fun x : P=>g (bottom (U:Set P) x)) x := by
      rw [heq]
      exact hcrit
    exact hreg.2.1 x hv hc
  · have heq := ActualIsolatedCriticalValueGap.original_top_restriction_eq A₀
    have hv : g (top (U:Set P) x)=d := (congrFun heq x).trans hval
    have hc : IsCriticalPointAt 𝓘(ℝ,Euclidean4)
        (fun x : U=>g (top (U:Set P) x)) x := by
      rw [heq]
      exact hcrit
    exact hreg.2.2 x hv hc

/-- Both complete original stages and ONE real all-strata regular band/flow
are supplied before either eligible interior source family is inspected. -/
theorem uniformAdjacentStageBandTarget_holds : uniformAdjacentStageBandTarget := by
  intro P _ _ _ _ U g f₀ f₁ A₀ hg u v N F₀ hends
  dsimp only
  intro i j hadj
  let F:=refinedJointFamily A₀ F₀
  let c₂:=value F i
  let c₃:=value F j
  let η:=(c₃-c₂)/8
  have hij : i<j := by change i.val<j.val;omega
  have hc : c₂<c₃ := value_strictMono F hij
  have hη : 0<η := div_pos (sub_pos.mpr hc) (by norm_num)
  have hbottom : ∀x : P,g (bottom (U:Set P) x)=f₀ x :=
    fun x=>congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq A₀) x
  have htop : ∀x : U,g (top (U:Set P) x)=f₁ x :=
    fun x=>congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq A₀) x
  obtain ⟨W₂⟩ := exists_stage_witness F hends c₂ (value_mem F i) η hη hg A₀.sublevels hbottom htop
  obtain ⟨W₃⟩ := exists_stage_witness F hends c₃ (value_mem F j) η hη hg A₀.sublevels hbottom htop
  let α:=c₂+W₂.A.b/4
  let β:=c₃-W₃.A.cut.δ
  let t:=(c₂+c₃)/2
  have hb₂ : W₂.A.b≤η := W₂.A.small.trans (stage_witness_rho_le W₂)
  have hb₃ : W₃.A.b≤η := W₃.A.small.trans (stage_witness_rho_le W₃)
  have hcα : c₂<α := by dsimp only [α];linarith [W₂.A.positive]
  have hαt : α<t := by dsimp only [α,t,η] at *;linarith
  have htβ : t<β := by dsimp only [β,t,η] at *;linarith [W₃.A.cut_eq]
  have hβc : β<c₃ := by dsimp only [β];linarith [W₃.A.cut.δ_pos]
  have hab : α<β := hαt.trans htβ
  have hα : α∈Icc α β := ⟨le_rfl,hab.le⟩
  have hβ : β∈Icc α β := ⟨hab.le,le_rfl⟩
  have ht : t∈Icc α β := ⟨hαt.le,htβ.le⟩
  have htdeep : t<c₃-W₃.A.b := by dsimp only [t,η] at *;linarith
  have hIn (d : ℝ) (hd : d∈Icc α β) : d∈Icc u v := by
    have hi:=value_interior F hends i
    have hj:=value_interior F hends j
    change u<c₂ ∧ c₂<v at hi
    change u<c₃ ∧ c₃<v at hj
    constructor <;> linarith [hd.1,hd.2,hi.1,hj.2]
  have hnot (d : ℝ) (hd : d∈Icc α β) : d∉allCriticalValues F := by
    intro hm
    rcases adjacent_values F hadj hm with hl | hr
    · change d≤c₂ at hl
      linarith [hd.1]
    · change c₃≤d at hr
      linarith [hd.2]
  have hnative : ∀x,g x∈Icc α β → ¬IsCriticalPointAt nativeModel g x := by
    intro x hx hcrit
    exact hnot (g x) hx ((exact_membership_checkpoint F (g x)).mpr
      (Or.inl ⟨x,hIn (g x) hx,hcrit,rfl⟩))
  have hB : ∀x,f₀ x∈Icc α β → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x := by
    intro x hx hcrit
    exact hnot (f₀ x) hx ((exact_membership_checkpoint F (f₀ x)).mpr
      (Or.inr (Or.inl ⟨x,hIn (f₀ x) hx,hcrit,rfl⟩)))
  have hT : ∀x,f₁ x∈Icc α β → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x := by
    intro x hx hcrit
    exact hnot (f₁ x) hx ((exact_membership_checkpoint F (f₁ x)).mpr
      (Or.inr (Or.inr ⟨x,hIn (f₁ x) hx,hcrit,rfl⟩)))
  let Rband : RegularBand U g α β := originalRegularBand A₀ hnative hB hT
  obtain ⟨B⟩ := exists_actual_smooth_level_transport
    (U:=U) (g:=g) (hg:=hg) (a:=α) (b:=β) (R:=Rband) A₀.sublevels
  refine ⟨W₂,W₃,Rband,B,?_⟩
  change uniformBandFacts F c₂ c₃ η hg W₂ W₃
  refine ⟨hcα,hαt,htβ,hβc,hα,hβ,ht,htdeep,?_,?_⟩
  · intro p₂ hk₂
    let σ₂:=g p₂.val.val+(handleRadius (indexTwoChart (F.interior.D p₂.val) hk₂))^2/2
    let δ₂:=(selectedSphereChart A₀ F₀ p₂.val).δ
    have hd₂ : δ₂≤c₃-c₂ := by
      have h:=selected_gap_le_critical_value A₀ F₀ F p₂.val c₃ (value_mem F j)
        (by linarith [p₂.property])
      have he : |c₃-g p₂.val.val|=c₃-c₂ := by
        rw [abs_of_pos (by linarith [p₂.property])]
        linarith [p₂.property]
      exact h.trans_eq he
    have levels:=regularSphereChart_levels (selectedSphereChart A₀ F₀ p₂.val)
    have hσ : σ₂<c₂+δ₂/2 := by
      dsimp only [σ₂]
      rw [castTwo_radius]
      exact levels.2.1.trans_eq (congrArg (fun x : ℝ=>x+δ₂/2) p₂.property)
    have hσt : σ₂<t := by dsimp only [t];linarith
    have hασ : α<σ₂ := actual_small_level_lt_old F W₂.A hg.continuous p₂ hk₂
    exact ⟨hασ,hσt,hασ.le,(hσt.trans htβ).le⟩
  · intro p₃ hk₃
    let σ₃:=g p₃.val.val-handleHeight (indexThreeChart (F.interior.D p₃.val) hk₃)
    let δ₃:=(selectedSphereChart A₀ F₀ p₃.val).δ
    have hd₃ : δ₃≤c₃-c₂ := by
      have h:=selected_gap_le_critical_value A₀ F₀ F p₃.val c₂ (value_mem F i)
        (by linarith [p₃.property])
      have he : |c₂-g p₃.val.val|=c₃-c₂ := by
        rw [abs_of_neg (by linarith [p₃.property])]
        linarith [p₃.property]
      exact h.trans_eq he
    have levels:=regularSphereChart_levels (selectedSphereChart A₀ F₀ p₃.val)
    have hσ : c₃-δ₃/2<σ₃ := by
      dsimp only [σ₃]
      rw [castThree_height]
      calc
        c₃-δ₃/2=g p₃.val.val-δ₃/2 := by linarith [p₃.property]
        _<g p₃.val.val-handleHeight (F.interior.D p₃.val) := levels.2.2.1
    have htσ : t<σ₃ := by dsimp only [t];linarith
    have hσβ : σ₃<β := actual_old_three_lt_cut F W₃.A p₃ hk₃
    exact ⟨htσ,hσβ,(hαt.trans htσ).le,hσβ.le⟩

#print axioms selected_gap_le_critical_value
#print axioms uniformAdjacentStageBandTarget_holds
end Poincare4D.ActualUniformAdjacentStageWitnesses
