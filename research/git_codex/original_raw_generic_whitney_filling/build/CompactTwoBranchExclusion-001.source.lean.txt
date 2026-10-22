import ActualPairRepresentatives

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.OriginalRawGenericWhitneyFilling
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualDoublePointNormalForm
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Compactness excludes EVERY source point outside the two actual branch
neighbourhoods. The two original-branch formulas alone do not imply this. -/
theorem compact_two_branch_exclusion (d : ℂ→X) (hd : Continuous d)
    (S : Set ℂ) (hS : IsCompact S) (hn : selfTriples d S=∅)
    (p : ℂ × ℂ) (hp : p∈selfPairs d S)
    (nf : DoublePointNormalForm d d p.1 p.2 (d p.1))
    (U : Set X) (hU : IsOpen U) (hqU : d p.1∈U) :
    ∃ (V : Set X) (L R : Set ℂ),
      IsOpen V ∧ d p.1∈V ∧ V⊆U ∧ V⊆nf.chart.source ∧
      IsOpen L ∧ IsOpen R ∧ p.1∈L ∧ p.2∈R ∧ Disjoint L R ∧
      MapsTo d L V ∧ MapsTo d R V ∧
      (∀ z∈L, z-p.1∈ball (0 : ℂ) nf.radius) ∧
      (∀ z∈R, z-p.2∈ball (0 : ℂ) nf.radius) ∧
      (∀ z∈L, nf.chart (d z)=(z-p.1,0)) ∧
      (∀ z∈R, nf.chart (d z)=(0,z-p.2)) ∧
      ∀ z∈S, d z∈V ↔ z∈L ∨ z∈R := by
  let ρ := min nf.radius (dist p.1 p.2/3)
  have hdist : 0<dist p.1 p.2 := dist_pos.mpr hp.2.2.1
  have hρ : 0<ρ := lt_min nf.radius_pos (div_pos hdist (by norm_num))
  have hρr : ρ≤nf.radius := min_le_left _ _
  have hρd : ρ≤dist p.1 p.2/3 := min_le_right _ _
  have hballs : Disjoint (ball p.1 ρ) (ball p.2 ρ) := by
    apply Set.disjoint_left.mpr
    intro z hz₁ hz₂
    have h₁ : dist p.1 z<ρ := by simpa only [mem_ball,dist_comm] using hz₁
    have h₂ : dist z p.2<ρ := hz₂
    have ht := dist_triangle p.1 z p.2
    linarith
  let B := S \ (ball p.1 ρ ∪ ball p.2 ρ)
  have hB : IsCompact B := hS.diff (isOpen_ball.union isOpen_ball)
  have hq : d p.1∉d '' B := by
    rintro ⟨z,hz,he⟩
    rcases fibre_of_actual_self_pair d S hn p hp z hz.1 he with hz₁|hz₂
    · apply hz.2
      left
      rw [hz₁]
      exact mem_ball_self hρ
    · apply hz.2
      right
      rw [hz₂]
      exact mem_ball_self hρ
  let V := U∩(nf.chart.source∩(d '' B)ᶜ)
  have hVo : IsOpen V := hU.inter (nf.chart.open_source.inter (hB.image hd).isClosed.isOpen_compl)
  have hqV : d p.1∈V := ⟨hqU,nf.center_mem,hq⟩
  let L := ball p.1 ρ∩d⁻¹'V
  let R := ball p.2 ρ∩d⁻¹'V
  have hLd : ∀ z∈L, z-p.1∈ball (0 : ℂ) nf.radius := by
    intro z hz
    have hh : dist z p.1<nf.radius := (show dist z p.1<ρ from hz.1).trans_le hρr
    simpa [mem_ball,dist_eq_norm] using hh
  have hRd : ∀ z∈R, z-p.2∈ball (0 : ℂ) nf.radius := by
    intro z hz
    have hh : dist z p.2<nf.radius := (show dist z p.2<ρ from hz.1).trans_le hρr
    simpa [mem_ball,dist_eq_norm] using hh
  refine ⟨V,L,R,hVo,hqV,inter_subset_left,fun _ hz=>hz.2.1,
    isOpen_ball.inter (hVo.preimage hd),isOpen_ball.inter (hVo.preimage hd),
    ⟨mem_ball_self hρ,hqV⟩,⟨mem_ball_self hρ,?_⟩,
    hballs.mono inter_subset_left inter_subset_left,fun _ hz=>hz.2,fun _ hz=>hz.2,
    hLd,hRd,?_,?_,?_⟩
  · change d p.2∈V
    rw [←hp.2.2.2]
    exact hqV
  · intro z hz
    have he : p.1+(z-p.1)=z := by abel
    simpa only [he] using nf.left_axis (z-p.1) (hLd z hz)
  · intro z hz
    have he : p.2+(z-p.2)=z := by abel
    simpa only [he] using nf.right_axis (z-p.2) (hRd z hz)
  · intro z hzS
    constructor
    · intro hzV
      by_cases hL : z∈ball p.1 ρ
      · exact Or.inl ⟨hL,hzV⟩
      by_cases hR : z∈ball p.2 ρ
      · exact Or.inr ⟨hR,hzV⟩
      have hzB : z∈B := ⟨hzS,fun h=>h.elim hL hR⟩
      exact False.elim (hzV.2.2 ⟨z,hzB,rfl⟩)
    · rintro (hz|hz)
      · exact hz.2
      · exact hz.2

end Poincare4D.OriginalRawGenericWhitneyFilling
