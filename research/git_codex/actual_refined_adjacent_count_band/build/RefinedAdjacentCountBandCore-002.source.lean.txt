import RefinedAdjacentGapGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRefinedAdjacentCountBand

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualJointRoundingContract HCAllStrataCriticalValueContract NativeComparisonTransport
open RegularLevelSmoothTransport ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open CountableMorseSupplier RegularMorseSphereLevels RegularChartFamilyRefinement
open FiniteCommonCriticalAttachments ActualModelZeroCocoreAxis
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual adjacent-stage ORIGINAL-data band. The other critical point bounds
each genuine selected punctured gap; all three strata are excluded inside the
new literal interval, and actual complete transport is constructed internally. -/
theorem refinedAdjacentCountBandTarget_holds : refinedAdjacentCountBandTarget := by
  intro P _ _ _ _ U g f₀ f₁ A₀ hg u v N F₀ hends
  dsimp only
  intro i j hadj p₂ hk₂ p₃ hk₃ ρ₂ ρ₃ A₂ A₃
  let F := refinedJointFamily A₀ F₀
  let c₂ := value F i
  let c₃ := value F j
  let D₂ := indexTwoChart (F.interior.D p₂.val) hk₂
  let D₃ := indexThreeChart (F.interior.D p₃.val) hk₃
  let α := c₂+A₂.b/4
  let β := c₃-A₃.cut.δ
  let σ₂ := g p₂.val.val+(handleRadius D₂)^2/2
  let σ₃ := g p₃.val.val-handleHeight D₃
  let t := (c₂+c₃)/2
  let δ₂ := (selectedSphereChart A₀ F₀ p₂.val).δ
  let δ₃ := (selectedSphereChart A₀ F₀ p₃.val).δ
  have hij : i<j := by change i.val<j.val; omega
  have hc : c₂<c₃ := value_strictMono F hij
  have hp₂ : g p₂.val.val=c₂ := p₂.property
  have hp₃ : g p₃.val.val=c₃ := p₃.property
  have hd₂ : δ₂≤c₃-c₂ := by
    have h := selected_gap_le_other A₀ F₀ p₂.val p₃.val (by linarith)
    have he : |g p₃.val.val-g p₂.val.val|=c₃-c₂ := by
      rw [abs_of_pos (by linarith)]
      linarith
    exact h.trans_eq he
  have hd₃ : δ₃≤c₃-c₂ := by
    have h := selected_gap_le_other A₀ F₀ p₃.val p₂.val (by linarith)
    have he : |g p₂.val.val-g p₃.val.val|=c₃-c₂ := by
      rw [abs_of_neg (by linarith)]
      linarith
    exact h.trans_eq he
  have levels₂ := regularSphereChart_levels (selectedSphereChart A₀ F₀ p₂.val)
  have levels₃ := regularSphereChart_levels (selectedSphereChart A₀ F₀ p₃.val)
  have hσ₂ : σ₂<c₂+δ₂/2 := by
    dsimp only [σ₂,D₂]
    rw [castTwo_radius]
    exact levels₂.2.1.trans_eq (congrArg (fun x : ℝ => x+δ₂/2) hp₂)
  have hσ₃ : c₃-δ₃/2<σ₃ := by
    dsimp only [σ₃,D₃]
    rw [castThree_height]
    calc
      c₃-δ₃/2=g p₃.val.val-δ₃/2 := by linarith
      _<g p₃.val.val-handleHeight (F.interior.D p₃.val) := levels₃.2.2.1
  have hσ₂t : σ₂<t := by dsimp only [t]; linarith
  have htσ₃ : t<σ₃ := by dsimp only [t]; linarith
  have hcα : c₂<α := by dsimp only [α]; linarith [A₂.positive]
  have hασ₂ : α<σ₂ := actual_small_level_lt_old F A₂ hg.continuous p₂ hk₂
  have hσ₃β : σ₃<β := actual_old_three_lt_cut F A₃ p₃ hk₃
  have hβc : β<c₃ := by dsimp only [β]; linarith [A₃.cut_eq,A₃.positive]
  have hab : α<β := lt_trans hασ₂ (lt_trans hσ₂t (lt_trans htσ₃ hσ₃β))
  have hIn (d : ℝ) (hd : d∈Icc α β) : d∈Icc u v := by
    have hi := value_interior F hends i
    have hj := value_interior F hends j
    change u<c₂ ∧ c₂<v at hi
    change u<c₃ ∧ c₃<v at hj
    constructor <;> linarith [hd.1,hd.2,hi.1,hj.2]
  have hnot (d : ℝ) (hd : d∈Icc α β) : d∉allCriticalValues F := by
    intro hm
    rcases adjacent_values F hadj hm with hleft | hright
    · change d≤c₂ at hleft
      linarith [hd.1]
    · change c₃≤d at hright
      linarith [hd.2]
  have hnative : ∀x,g x∈Icc α β → ¬IsCriticalPointAt nativeModel g x := by
    intro x hx hcrit
    exact hnot (g x) hx ((exact_membership_checkpoint F (g x)).mpr
      (Or.inl ⟨x,hIn (g x) hx,hcrit,rfl⟩))
  have hbottom : ∀x,f₀ x∈Icc α β → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x := by
    intro x hx hcrit
    exact hnot (f₀ x) hx ((exact_membership_checkpoint F (f₀ x)).mpr
      (Or.inr (Or.inl ⟨x,hIn (f₀ x) hx,hcrit,rfl⟩)))
  have htop : ∀x,f₁ x∈Icc α β → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x := by
    intro x hx hcrit
    exact hnot (f₁ x) hx ((exact_membership_checkpoint F (f₁ x)).mpr
      (Or.inr (Or.inr ⟨x,hIn (f₁ x) hx,hcrit,rfl⟩)))
  let Rband : RegularBand U g α β :=
    originalRegularBand (a:=α) (b:=β) A₀ hnative hbottom htop
  obtain ⟨B⟩ := exists_actual_smooth_level_transport
    (U:=U) (g:=g) (hg:=hg) (a:=α) (b:=β) (R:=Rband) A₀.sublevels
  refine ⟨Rband,B,hcα,hασ₂,hσ₂t,htσ₃,hσ₃β,hβc,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨le_rfl,hab.le⟩
  · change σ₂∈Icc α β
    exact ⟨hασ₂.le,(hσ₂t.trans (htσ₃.trans hσ₃β)).le⟩
  · change σ₃∈Icc α β
    exact ⟨(hασ₂.trans (hσ₂t.trans htσ₃)).le,hσ₃β.le⟩
  · change t∈Icc α β
    exact ⟨(hασ₂.trans hσ₂t).le,(htσ₃.trans hσ₃β).le⟩
  · change α≤t
    exact (hασ₂.trans hσ₂t).le
  · change t≤β
    exact (htσ₃.trans hσ₃β).le

#print axioms refinedAdjacentCountBandTarget_holds

end Poincare4D.ActualRefinedAdjacentCountBand
