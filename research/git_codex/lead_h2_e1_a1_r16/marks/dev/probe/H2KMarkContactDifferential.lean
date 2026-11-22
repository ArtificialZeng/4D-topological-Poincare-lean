import H2KMarkPlanarRegular
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
open scoped ContDiff

namespace Poincare4D.H2K

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem value_one_of_linear_nonzero (a : E →L[ℝ] ℝ) (ha : a ≠ 0) :
    ∃ v, a v = 1 := by
  have he : ∃ v, a v ≠ 0 := by
    by_contra! h
    apply ha
    exact ContinuousLinearMap.ext h
  obtain ⟨v,hv⟩ := he
  exact ⟨(a v)⁻¹ • v,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]⟩

theorem contact_opposed_derivatives (a b : E →L[ℝ] ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hop : ∀ v, 0 < a v → b v ≤ 0) :
    ∃ m < (0 : ℝ), ∀ v, b v = m * a v := by
  obtain ⟨x,hx⟩ := value_one_of_linear_nonzero a ha
  have hker (v : E) (hv : a v = 0) : b v = 0 := by
    by_contra! hn
    let t := (1-b x)/b v
    have h := hop (x+t • v) (by rw [map_add,map_smul,hx,hv,smul_zero,add_zero]; norm_num)
    rw [map_add,map_smul,smul_eq_mul,show t*b v = 1-b x from div_mul_cancel₀ _ hn] at h
    linarith
  have hr (v : E) : b v = b x * a v := by
    have h : a (v-(a v) • x) = 0 := by rw [map_sub,map_smul,hx,smul_eq_mul,mul_one,sub_self]
    have hk := hker _ h
    rw [map_sub,map_smul,smul_eq_mul] at hk
    linarith only [hk,mul_comm (b x) (a v)]
  have hle := hop x (by rw [hx]; norm_num)
  refine ⟨b x,lt_of_le_of_ne hle (fun h => hb ?_),hr⟩
  exact ContinuousLinearMap.ext (fun v => by rw [hr,h,zero_mul]; rfl)

theorem contact_no_regular_height (a b c : E →L[ℝ] ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hop : ∀ v, 0 < a v → b v ≤ 0)
    (h₁ : ∀ v, 0 < a v → 0 ≤ c v) (h₂ : ∀ v, 0 < b v → 0 ≤ c v) :
    c = 0 := by
  obtain ⟨m,hm,hr⟩ := contact_opposed_derivatives a b ha hb hop
  have hpos (v : E) (hv : 0 < a v) : c v = 0 := by
    have hh := h₂ (-v) (by rw [hr,map_neg]; exact mul_pos_of_neg_of_neg hm (neg_neg_of_pos hv))
    rw [map_neg] at hh
    exact le_antisymm (neg_nonneg.1 hh) (h₁ v hv)
  have hnz (v : E) (hv : a v ≠ 0) : c v = 0 := by
    rcases lt_or_gt_of_ne hv with h | h
    · have he := hpos (-v) (by rw [map_neg]; exact neg_pos.2 h)
      exact neg_eq_zero.mp (by rwa [map_neg] at he)
    · exact hpos v h
  obtain ⟨x,hx⟩ := value_one_of_linear_nonzero a ha
  apply ContinuousLinearMap.ext
  intro v
  by_cases hv : a v = 0
  · have he := hpos (v+x) (by rw [map_add,hv,hx,zero_add]; norm_num)
    rw [map_add,hpos x (by rw [hx]; norm_num),add_zero] at he
    exact he
  · exact hnz v hv

private theorem mark_positive_ray {f : E → ℝ} {L : E →L[ℝ] ℝ} {x v : E}
    (hf : HasFDerivAt f L x) (h₀ : f x = 0) (hL : 0 < L v) :
    ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, 0 < f (x+t • v) := by
  let g := fun t : ℝ => f (x+t • v)
  have hline : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have h := hf.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).1 h.hasDerivWithinAt
  have hp := hs.eventually (lt_mem_nhds hL)
  filter_upwards [hp,self_mem_nhdsWithin] with t ht htp
  change 0 < slope g 0 t at ht
  have htp' : 0 < t := htp
  rw [slope_def_field,sub_zero,show g 0 = 0 by simpa [g] using h₀,sub_zero] at ht
  exact (div_pos_iff_of_pos_right htp').1 ht

/-- Two touching regular half-spaces with disjoint strict sides prevent
a regular nonnegative boundary depth of their union. -/
theorem contact_union_no_regular_depth {f g H : E → ℝ} {a b c : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f a x) (hg : HasFDerivAt g b x) (hH : HasFDerivAt H c x)
    (hf0 : f x = 0) (hg0 : g x = 0) (hH0 : H x = 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hseparate : ∀ᶠ y in 𝓝 x, 0 < f y → g y ≤ 0)
    (hcap : ∀ᶠ y in 𝓝 x, 0 < f y ∨ 0 < g y → 0 ≤ H y) :
    c = 0 := by
  have he (v : E) : Tendsto (fun t : ℝ => x+t • v) (𝓝[Ioi (0:ℝ)] 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x+t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  apply contact_no_regular_height a b c ha hb
  · intro v hv
    by_contra! hneg
    have h := (mark_positive_ray hf hf0 hv).and (mark_positive_ray hg hg0 hneg)
    obtain ⟨t,ht,ht'⟩ := (h.and ((he v).eventually hseparate)).exists
    exact (not_lt_of_ge (ht' ht.1)) ht.2
  · intro v hv
    by_contra! hneg
    have h := (mark_positive_ray hf hf0 hv).and
      (mark_positive_ray hH.neg (by simp [hH0]) (by simpa using hneg))
    obtain ⟨t,ht,ht'⟩ := (h.and ((he v).eventually hcap)).exists
    exact (not_lt_of_ge (ht' (Or.inl ht.1))) (neg_pos.1 ht.2)
  · intro v hv
    by_contra! hneg
    have h := (mark_positive_ray hg hg0 hv).and
      (mark_positive_ray hH.neg (by simp [hH0]) (by simpa using hneg))
    obtain ⟨t,ht,ht'⟩ := (h.and ((he v).eventually hcap)).exists
    exact (not_lt_of_ge (ht' (Or.inr ht.1))) (neg_pos.1 ht.2)

end Poincare4D.H2K
