import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set Filter Function Topology
namespace Poincare4D.H1.Handle.I3MarkedAmbient

private theorem eventually_positive_short_time
    {Z : Type*} [TopologicalSpace Z] {f g : Z × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ z t, HasDerivAt (fun t => f (z,t)) (g (z,t)) t)
    (hf₀ : ∀ z, 0 ≤ f (z,0)) (hz : Z)
    (hIn : f (hz,0) = 0 → 0 < g (hz,0)) :
    ∀ᶠ a : ℝ × Z in 𝓝 (0,hz), 0 < a.1 → 0 < f (a.2,a.1) := by
  by_cases h : 0 < f (hz,0)
  · have he := ((isOpen_lt continuous_const (hf.comp continuous_swap)).mem_nhds h :
      {a : ℝ × Z | 0 < f (a.2,a.1)} ∈ 𝓝 (0,hz))
    exact Filter.mem_of_superset he (fun _ ha _ => ha)
  have hg₀ : 0 < g (hz,0) := hIn (le_antisymm (le_of_not_gt h) (hf₀ hz))
  have he : {a : ℝ × Z | 0 < g (a.2,a.1)} ∈ 𝓝 (0,hz) :=
    (isOpen_lt continuous_const (hg.comp continuous_swap)).mem_nhds
      (show ((0 : ℝ), hz) ∈ {a : ℝ × Z | 0 < g (a.2,a.1)} from hg₀)
  rw [nhds_prod_eq] at he ⊢
  obtain ⟨T,hT,B,hB,hTB⟩ := mem_prod_iff.mp he
  obtain ⟨r,hr,hrT⟩ := Metric.mem_nhds_iff.mp hT
  refine mem_prod_iff.mpr ⟨Metric.ball 0 r,Metric.ball_mem_nhds 0 hr,B,hB,?_⟩
  rintro ⟨t,z⟩ ⟨ht,hz⟩ ht₀
  have htr : t < r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht₀] at ht
    exact ht
  have hpos (u : ℝ) (hu : u ∈ Icc 0 t) : 0 < g (z,u) := by
    apply hTB (show (u,z) ∈ T ×ˢ B from ⟨hrT ?_,hz⟩)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hu.1]
    exact hu.2.trans_lt htr
  have hm : StrictMonoOn (fun u => f (z,u)) (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
    intro u hu
    change 0 < deriv (fun t => f (z,t)) u
    rw [(hd z u).deriv]
    exact hpos u (interior_subset hu)
  exact (hf₀ z).trans_lt (hm ⟨le_rfl,ht₀.le⟩ ⟨ht₀.le,le_rfl⟩ ht₀)

/-- The positive-height time is uniform over the compact marked parameter
space. Both wall signs refer to the given velocity on that same curve. -/
theorem uniform_short_height {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {f g : Z × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ z t, HasDerivAt (fun t => f (z,t)) (g (z,t)) t)
    (h₀ : ∀ z, f (z,0) ∈ Icc 0 1)
    (hLow : ∀ z, f (z,0) = 0 → 0 < g (z,0))
    (hHigh : ∀ z, f (z,0) = 1 → g (z,0) < 0) :
    ∃ ε > 0, ∀ z, ∀ t ∈ Ioc 0 ε, f (z,t) ∈ Ioo 0 1 := by
  have hLoc (z : Z) : ∀ᶠ a : ℝ × Z in 𝓝 (0,z), 0 < a.1 → f (a.2,a.1) ∈ Ioo 0 1 := by
    have h₁ := eventually_positive_short_time hf hg hd (fun z => (h₀ z).1) z (hLow z)
    let f' (p : Z × ℝ) := 1-f p
    let g' (p : Z × ℝ) := -g p
    have h₂ := eventually_positive_short_time
      (continuous_const.sub hf : Continuous f') (hg.neg : Continuous g')
      (fun z t => (hd z t).const_sub 1) (fun z => sub_nonneg.mpr (h₀ z).2) z
      (fun hz => neg_pos.mpr (hHigh z (by dsimp [f'] at hz; linarith)))
    filter_upwards [h₁,h₂] with p h₁p h₂p
    intro hp
    exact ⟨h₁p hp,sub_pos.mp (h₂p hp)⟩
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z : Z, 0 < t → f (z,t) ∈ Ioo 0 1 := by
    apply (isCompact_univ : IsCompact (univ : Set Z)).eventually_forall_of_forall_eventually
      (P := fun t z => 0 < t → f (z,t) ∈ Ioo 0 1) (fun z _ => hLoc z) |>.mono
    intro t ht z
    exact ht z (mem_univ z)
  obtain ⟨r,hr,hrt⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r/2,half_pos hr,?_⟩
  intro z t ht
  apply hrt _ z ht.1
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
  exact ht.2.trans_lt (half_lt_self hr)

end Poincare4D.H1.Handle.I3MarkedAmbient
