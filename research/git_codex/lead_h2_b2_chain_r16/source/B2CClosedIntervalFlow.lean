import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

set_option autoImplicit false
open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S

section
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x} {γ η : ℝ → M} {a b t₀ : ℝ}

/-- One-sided uniqueness also applies when the comparison trajectory starts
on the closed end of its interval or touches the boundary of the manifold. -/
private theorem closed_interval_eventuallyEq
    (hv : ContMDiff I I.tangent 1 (fun x => (⟨x,v x⟩ : TangentBundle I M)))
    (hγ : IsMIntegralCurveOn γ v (Icc a b))
    (hη : IsMIntegralCurveOn η v (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) (h₀ : γ t₀ = η t₀) :
    γ =ᶠ[𝓝[Icc a b] t₀] η := by
  let e := extChartAt I (γ t₀)
  let w : E → E := fun x =>
    tangentCoordChange I (e.symm x) (γ t₀) (e.symm x) (v (e.symm x))
  have hd := hv.contMDiffAt (x := γ t₀)
  rw [contMDiffAt_iff] at hd
  obtain ⟨K,L,hL,hlip⟩ := hd.2.snd.exists_lipschitzOnWith I.convex_range
  change L ∈ 𝓝[range I] (e (γ t₀)) at hL
  change LipschitzOnWith K w L at hlip
  have hsrc {ξ : ℝ → M} (hc : ContinuousWithinAt ξ (Icc a b) t₀)
      (hx : ξ t₀ = γ t₀) : ∀ᶠ t in 𝓝[Icc a b] t₀, ξ t ∈ e.source := by
    exact hc.preimage_mem_nhdsWithin (hx ▸ extChartAt_source_mem_nhds (I := I) (γ t₀))
  have htgt {ξ : ℝ → M} (hc : ContinuousWithinAt ξ (Icc a b) t₀)
      (hx : ξ t₀ = γ t₀) : ∀ᶠ t in 𝓝[Icc a b] t₀, ξ t ∈ e.source ∧ e (ξ t) ∈ L := by
    have hsc := hsrc hc hx
    have he : ContinuousAt e (ξ t₀) := hx.symm ▸ continuousAt_extChartAt (I := I) (γ t₀)
    have hφ : ContinuousWithinAt (e ∘ ξ) (Icc a b) t₀ := he.comp_continuousWithinAt hc
    have hφr : Tendsto (e ∘ ξ) (𝓝[Icc a b] t₀) (𝓝[range I] (e (γ t₀))) := by
      change Tendsto (e ∘ ξ) _ (𝓝 (e (γ t₀)) ⊓ 𝓟 (range I))
      rw [tendsto_inf]
      refine ⟨?_, tendsto_principal.mpr (hsc.mono (fun t ht =>
          (extChartAt_target_subset_range (I := I) (γ t₀)) (e.map_source ht)))⟩
      rw [← show (e ∘ ξ) t₀ = e (γ t₀) from congrArg e hx]
      exact hφ
    exact hsc.and (hφr hL)
  obtain ⟨s,hs,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((htgt (hγ.continuousWithinAt ht₀) rfl).and (htgt (hη.continuousWithinAt ht₀) h₀.symm))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hs
  let l := max a (t₀ - ε / 2)
  let r := min b (t₀ + ε / 2)
  have hlt : l ≤ t₀ := max_le ht₀.1 (by linarith)
  have htr : t₀ ≤ r := le_min ht₀.2 (by linarith)
  have hJ : Icc l r ⊆ Icc a b := Icc_subset_Icc (le_max_left ..) (min_le_left ..)
  have hCharts {t : ℝ} (ht : t ∈ Icc l r) :
      (γ t ∈ e.source ∧ e (γ t) ∈ L) ∧ (η t ∈ e.source ∧ e (η t) ∈ L) := by
    apply hsub
    refine ⟨hball ?_,hJ ht⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [le_max_right a (t₀ - ε / 2),ht.1],
      by linarith [min_le_right b (t₀ + ε / 2),ht.2]⟩
  have hder {ξ : ℝ → M} (hc : IsMIntegralCurveOn ξ v (Icc a b))
      (hx₀ : ξ t₀ = γ t₀) {t}
      (ht : t ∈ Icc l r) (hx : ξ t ∈ e.source) :
      HasDerivWithinAt (e ∘ ξ) (w (e (ξ t))) (Icc a b) t := by
    rw [show w (e (ξ t)) = tangentCoordChange I (ξ t) (γ t₀) (ξ t) (v (ξ t)) by
      unfold w
      rw [e.left_inv hx]]
    have hx' : ξ t ∈ (extChartAt I (ξ t₀)).source := by simpa only [hx₀] using hx
    simpa only [hx₀] using hc.hasDerivWithinAt (t₀ := t₀) (hJ ht) hx'
  have hc {ξ : ℝ → M} (hi : IsMIntegralCurveOn ξ v (Icc a b))
      (hx : MapsTo ξ (Icc l r) e.source) : ContinuousOn (e ∘ ξ) (Icc l r) :=
    (continuousOn_extChartAt (I := I) (γ t₀)).comp (hi.continuousOn.mono hJ) hx
  have hLeft : EqOn (e ∘ γ) (e ∘ η) (Icc l t₀) := by
    have hs' : Icc l t₀ ⊆ Icc l r := Icc_subset_Icc_right htr
    refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => w) (s := fun _ => L)
      (fun _ _ => hlip) ((hc hγ fun _ ht => (hCharts ht).1.1).mono hs') ?_
      ?_ ((hc hη fun _ ht => (hCharts ht).2.1).mono hs') ?_ ?_ (congrArg e h₀)
    · intro t ht
      have hj := hs' (Ioc_subset_Icc_self ht)
      exact (hder hγ rfl hj (hCharts hj).1.1).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨(le_max_left a _).trans_lt ht.1, (hJ hj).2⟩)
    · exact fun _ ht => (hCharts (hs' (Ioc_subset_Icc_self ht))).1.2
    · intro t ht
      have hj := hs' (Ioc_subset_Icc_self ht)
      exact (hder hη h₀.symm hj (hCharts hj).2.1).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨(le_max_left a _).trans_lt ht.1, (hJ hj).2⟩)
    · exact fun _ ht => (hCharts (hs' (Ioc_subset_Icc_self ht))).2.2
  have hRight : EqOn (e ∘ γ) (e ∘ η) (Icc t₀ r) := by
    have hs' : Icc t₀ r ⊆ Icc l r := Icc_subset_Icc_left hlt
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => w) (s := fun _ => L)
      (fun _ _ => hlip) ((hc hγ fun _ ht => (hCharts ht).1.1).mono hs') ?_
      ?_ ((hc hη fun _ ht => (hCharts ht).2.1).mono hs') ?_ ?_ (congrArg e h₀)
    · intro t ht
      have hj := hs' (Ico_subset_Icc_self ht)
      exact (hder hγ rfl hj (hCharts hj).1.1).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨(hJ hj).1, ht.2.trans_le (min_le_left b _)⟩)
    · exact fun _ ht => (hCharts (hs' (Ico_subset_Icc_self ht))).1.2
    · intro t ht
      have hj := hs' (Ico_subset_Icc_self ht)
      exact (hder hη h₀.symm hj (hCharts hj).2.1).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨(hJ hj).1, ht.2.trans_le (min_le_left b _)⟩)
    · exact fun _ ht => (hCharts (hs' (Ico_subset_Icc_self ht))).2.2
  have hJmem : Icc l r ∈ 𝓝[Icc a b] t₀ := by
    apply mem_of_superset (inter_mem_nhdsWithin _ (Ioo_mem_nhds (by linarith : t₀-ε/2<t₀)
      (by linarith : t₀<t₀+ε/2)))
    rintro t ⟨hj,ht⟩
    exact ⟨max_le hj.1 ht.1.le, le_min hj.2 ht.2.le⟩
  filter_upwards [hJmem] with t ht
  apply e.injOn (hCharts ht).1.1 (hCharts ht).2.1
  rcases le_total t t₀ with h | h
  · exact hLeft ⟨ht.1,h⟩
  · exact hRight ⟨h,ht.2⟩

theorem b2c_integralCurveOn_Icc_eqOn [T2Space M]
    (hv : ContMDiff I I.tangent 1 (fun x => (⟨x,v x⟩ : TangentBundle I M)))
    (hγ : IsMIntegralCurveOn γ v (Icc a b))
    (hη : IsMIntegralCurveOn η v (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) (h₀ : γ t₀ = η t₀) :
    EqOn γ η (Icc a b) := by
  let L := Icc a b
  let : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let X : Set L := {t | γ t = η t}
  have hx : (⟨t₀,ht₀⟩ : L) ∈ X := h₀
  have hc : IsClosed X := isClosed_eq
    (continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn)
    (continuousOn_iff_continuous_domRestrict.mp hη.continuousOn)
  have ho : IsOpen X := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have h := closed_interval_eventuallyEq hv hγ hη t.property ht
    rw [eventuallyEq_iff_exists_mem] at h
    obtain ⟨s,hs,hEq⟩ := h
    rw [nhdsWithin_eq_map_subtype_coe t.property] at hs
    exact mem_of_superset hs (fun z hz => hEq hz)
  rcases isClopen_iff.mp ⟨hc,ho⟩ with hempty | hall
  · rw [hempty] at hx
    exact hx.elim
  · intro t ht
    have ht' : (⟨t,ht⟩ : L) ∈ X := hall.symm ▸ mem_univ _
    exact ht'

end
end Poincare4D.B2S
