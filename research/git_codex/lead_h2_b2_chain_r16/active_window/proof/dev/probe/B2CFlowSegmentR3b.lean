import B2CStatementsR3b
import Mathlib.Analysis.ODE.Gronwall

noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace Poincare4D.B2S

/-- A first departure from an open room meets its frontier, with the
preceding closed segment contained in the closure of the room. -/
theorem b2c_first_exitR3b {X : Type} [TopologicalSpace X] {O : Set X} (hO : IsOpen O)
    {c : ℝ → X} (hc : Continuous c) {s t : ℝ} (hs : c s ∈ O)
    (hst : s ≤ t) (ht : c t ∉ O) :
    ∃ k ∈ Ioc s t, c k ∈ frontier O ∧ MapsTo c (Icc s k) (closure O) := by
  let K := Icc s t ∩ c ⁻¹' Oᶜ
  have hK : IsCompact K := isCompact_Icc.inter_right (hO.isClosed_compl.preimage hc)
  obtain ⟨k,hk,hle⟩ := hK.exists_isMinOn ⟨t,⟨hst,le_rfl⟩,ht⟩ (continuous_id.continuousOn)
  have hk' : s < k := lt_of_le_of_ne hk.1.1 (fun h => hk.2 (h ▸ hs))
  have hbefore (x : ℝ) (hx : x ∈ Ico s k) : c x ∈ O := by
    by_contra hn
    exact (not_lt_of_ge (hle ⟨⟨hx.1,hx.2.le.trans hk.1.2⟩,hn⟩)) hx.2
  have hcl : c k ∈ closure O := by
    have hccl : IsClosed (c ⁻¹' closure O) := isClosed_closure.preimage hc
    have hsubset : Ico s k ⊆ c ⁻¹' closure O :=
      fun x hx => subset_closure (hbefore x hx)
    apply closure_minimal hsubset hccl
    rw [closure_Ico hk'.ne]
    exact right_mem_Icc.mpr hk'.le
  refine ⟨k,⟨hk',hk.1.2⟩,⟨hcl,by rw [hO.interior_eq]; exact hk.2⟩,?_⟩
  intro x hx
  rcases lt_or_eq_of_le hx.2 with h | rfl
  · exact subset_closure (hbefore x ⟨hx.1,h⟩)
  · exact hcl

/-- A real coordinate with a linear derivative bound cannot leave zero. -/
theorem b2c_zero_on_segmentR3b {s t L : ℝ} {f f' : ℝ → ℝ}
    (hst : s ≤ t) (hf : ContinuousOn f (Icc s t))
    (hd : ∀ u ∈ Ico s t, HasDerivWithinAt f (f' u) (Ici u) u)
    (hbound : ∀ u ∈ Ico s t, ‖f' u‖ ≤ L * ‖f u‖) (hzero : f s = 0) :
    f t = 0 := by
  exact (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hf hd hzero hbound)
    t ⟨hst,le_rfl⟩

/-- Lower/upper scalar barriers only require a signed derivative past the
barrier. The proof applies a first hit and the interval mean value lemma. -/
theorem b2c_scalar_upper_barrierR3b {f : ℝ → ℝ} {s t M : ℝ}
    (hf : ContinuousOn f (Icc s t)) (hstart : f s ≤ M) (hst : s ≤ t)
    (hd : ∀ x ∈ Ioo s t, M < f x → DifferentiableAt ℝ f x ∧ deriv f x ≤ 0) :
    f t ≤ M := by
  by_contra! ht
  have hM : M ∈ Icc (f s) (f t) := ⟨hstart,ht.le⟩
  obtain ⟨x,hx,hvalue⟩ := intermediate_value_Icc hst hf hM
  let H := Icc s t ∩ f ⁻¹' {M}
  have hH : IsCompact H := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨y,hy,hmax⟩ := hH.exists_isMaxOn ⟨x,hx,hvalue⟩ continuous_id.continuousOn
  have hyt : y < t := lt_of_le_of_ne hy.1.2 (fun h => ht.ne' (h ▸ hy.2))
  have hhigh (u : ℝ) (hu : u ∈ Ioo y t) : M < f u := by
    by_contra! hlow
    have hM : M ∈ Icc (f u) (f t) := ⟨hlow,ht.le⟩
    obtain ⟨z,hz,hv⟩ := intermediate_value_Icc hu.2.le (hf.mono (Icc_subset_Icc (hy.1.1.trans hu.1.le) le_rfl)) hM
    exact (not_lt_of_ge (hmax ⟨⟨hy.1.1.trans (hu.1.le.trans hz.1),hz.2⟩,hv⟩))
      (hu.1.trans_le hz.1)
  have hanti : AntitoneOn f (Icc y t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc y t) (hf.mono (Icc_subset_Icc hy.1.1 le_rfl))
    · intro u hu
      rw [interior_Icc] at hu
      exact (hd u ⟨hy.1.1.trans_lt hu.1,hu.2⟩ (hhigh u hu)).1.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hd u ⟨hy.1.1.trans_lt hu.1,hu.2⟩ (hhigh u hu)).2
  have hle := hanti (left_mem_Icc.mpr hyt.le) (right_mem_Icc.mpr hyt.le) hyt.le
  exact ht.not_ge (hle.trans (show f y ≤ M from le_of_eq hy.2))

end Poincare4D.B2S
