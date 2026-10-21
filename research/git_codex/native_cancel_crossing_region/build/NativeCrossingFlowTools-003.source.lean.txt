import NativeCrossingRegionGeometry

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CrossingFlowTools

/-- A vector satisfying a scalar linear decay equation stays on its initial
positive ray whenever its final value is nonzero. No lower coefficient bound
or successful orbit hypothesis is needed. -/
theorem positive_ray_of_decay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℝ→E} {A : ℝ→ℝ} {a b : ℝ} (hab : a≤b)
    (hd : ∀ t∈Icc a b,HasDerivAt v (A t • v t) t)
    (hA : ∀ t∈Icc a b,A t≤0) (hvb : v b≠0) :
    ∃ m : ℝ,0<m ∧ v b=m • v a := by
  have hnD : ∀ t∈Icc a b,HasDerivAt (fun s=>‖v s‖^2) (2*A t*‖v t‖^2) t := by
    intro t ht
    convert (hd t ht).norm_sq using 1
    rw [inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  have hnAnti : AntitoneOn (fun s=>‖v s‖^2) (Icc a b) :=
    NativeQPositiveFaceCore.antitoneOn_Icc_of_hasDerivAt_nonpos' hnD
      (fun t ht=>mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (hA t (Ioo_subset_Icc_self ht))) (sq_nonneg _))
  have hvne : ∀ t∈Icc a b,v t≠0 := by
    intro t ht hz
    have h := hnAnti ht (right_mem_Icc.2 hab) ht.2
    change ‖v b‖^2≤‖v t‖^2 at h
    rw [hz,norm_zero,zero_pow (by decide : 2≠0)] at h
    exact hvb (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))))
  have hva : v a≠0 := hvne a (left_mem_Icc.2 hab)
  have hnorm : ‖v a‖^2≠0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hva)
  let m : ℝ→ℝ := fun t=>inner ℝ (v t) (v a)/‖v a‖^2
  have hmd : ∀ t∈Icc a b,HasDerivAt m (A t*m t) t := by
    intro t ht
    convert ((hd t ht).inner ℝ (hasDerivAt_const t (v a))).div_const (‖v a‖^2) using 1
    simp only [m,inner_smul_left,conj_trivial,inner_zero_right]
    ring
  have hm0 : m a=1 := by
    dsimp [m]
    rw [real_inner_self_eq_norm_sq,div_self hnorm]
  let w : ℝ→E := fun t=>v t-m t • v a
  have hwd : ∀ t∈Icc a b,HasDerivAt w (A t • w t) t := by
    intro t ht
    convert (hd t ht).sub ((hmd t ht).smul_const (v a)) using 1
    dsimp [w]
    module
  have hwD : ∀ t∈Icc a b,HasDerivAt (fun s=>‖w s‖^2) (2*A t*‖w t‖^2) t := by
    intro t ht
    convert (hwd t ht).norm_sq using 1
    rw [inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  have hwAnti : AntitoneOn (fun s=>‖w s‖^2) (Icc a b) :=
    NativeQPositiveFaceCore.antitoneOn_Icc_of_hasDerivAt_nonpos' hwD
      (fun t ht=>mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (hA t (Ioo_subset_Icc_self ht))) (sq_nonneg _))
  have hw0 : w a=0 := by dsimp [w];rw [hm0,one_smul,sub_self]
  have heq : ∀ t∈Icc a b,v t=m t • v a := by
    intro t ht
    have h := hwAnti (left_mem_Icc.2 hab) ht ht.1
    change ‖w t‖^2≤‖w a‖^2 at h
    rw [hw0,norm_zero,zero_pow (by decide : 2≠0)] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))))
  have hmne : ∀ t∈Icc a b,m t≠0 := by
    intro t ht hm
    have h := heq t ht
    rw [hm,zero_smul] at h
    exact hvne t ht h
  have hmpos : 0<m b := by
    by_contra hn
    have hc : ContinuousOn m (Icc a b) := fun t ht=>(hmd t ht).continuousAt.continuousWithinAt
    obtain ⟨t,ht,hmt⟩ := intermediate_value_Icc' hab hc
      (show (0:ℝ)∈Icc (m b) (m a) from ⟨not_lt.mp hn,by rw [hm0];norm_num⟩)
    exact hmne t ht hmt
  exact ⟨m b,hmpos,heq b (right_mem_Icc.2 hab)⟩

/-- Scalar reference right-local monotonicity lemma; no manifold assumptions. -/
theorem antitoneOn_Icc_of_right_local {g : ℝ → ℝ} {T : ℝ} (hg : ContinuousOn g (Icc 0 T))
    (hloc : ∀ t ∈ Ico 0 T, ∃ ε > 0, ∀ s ∈ Ioc t (t + ε), s ≤ T → g s ≤ g t) :
    AntitoneOn g (Icc 0 T) := by
  intro s₁ hs₁ s₂ hs₂ h12
  set S : Set ℝ := {t | g t ≤ g s₁} with hS
  have hsub : Icc s₁ T ⊆ S := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (by simp [hS]) ?_
    · have : S ∩ Icc s₁ T = Icc s₁ T ∩ g ⁻¹' Iic (g s₁) := by
        ext t; simp only [hS, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic]; tauto
      rw [this]
      exact (hg.mono (Icc_subset_Icc_left hs₁.1)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Iic
    · rintro t ⟨htS, ht⟩
      have htS' : g t ≤ g s₁ := htS
      obtain ⟨ε, hε, hεt⟩ := hloc t ⟨hs₁.1.trans ht.1, ht.2⟩
      refine mem_nhdsGT_iff_exists_Ioc_subset.2 ⟨min (t + ε) T, lt_min (by linarith) ht.2,
        fun u hu => ?_⟩
      have hu1 : u ≤ t + ε := hu.2.trans (min_le_left _ _)
      have hu2 : u ≤ T := hu.2.trans (min_le_right _ _)
      change g u ≤ g s₁
      exact (hεt u ⟨hu.1, hu1⟩ hu2).trans htS'
  exact hsub ⟨h12, hs₂.2⟩
end Poincare4D.NativeRelativeCriticalSwap.CrossingFlowTools
