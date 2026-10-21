import NativeCancelAxisTube

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelAxisTube

/-- A compact positive axis segment has an entire sufficiently narrow closed
conical annulus in any prescribed open neighborhood. The negative-axis tail
is excluded by the produced delta; no cone-containment certificate is input. -/
theorem compact_axis_cone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖=1) {A B : ℝ} (hA : 0<A) (hAB : A≤B)
    {V : Set E} (hV : IsOpen V)
    (haxis : ∀ ρ∈Icc A B, ρ • e∈V) :
    ∃ δ τ : ℝ, 0<δ ∧ 0<τ ∧ τ^2≤1/4 ∧ δ<A/2 ∧
      ∀ x : E, A≤‖x‖ → ‖x‖≤B →
        ‖x‖^2-(inner ℝ x e)^2≤τ^2*(inner ℝ x e)^2+2*δ^2 →
        -δ ≤ inner ℝ x e → x∈V := by
  have hB : 0<B := hA.trans_le hAB
  let K : Set E := (fun ρ : ℝ => ρ • e) '' Icc A B
  have hK : IsCompact K := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hKV : K⊆V := by rintro _ ⟨ρ,hρ,rfl⟩;exact haxis ρ hρ
  obtain ⟨ε,hε,hthick⟩ := hK.exists_thickening_subset_open hV hKV
  let δ : ℝ := min (A/4) (ε/8)
  let τ : ℝ := min (1/2) (ε/(8*(B+1)))
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hτ : 0<τ := lt_min (by norm_num) (by positivity)
  have hδA : δ≤A/4 := min_le_left _ _
  have hδε : δ≤ε/8 := min_le_right _ _
  have hτh : τ≤1/2 := min_le_left _ _
  have hτ1 : τ^2≤1/4 := by nlinarith
  have hτB : τ*B≤ε/8 := by
    have h := min_le_right (1/2 : ℝ) (ε/(8*(B+1)))
    have hh : τ≤ε/(8*(B+1)) := h
    have hmul := (le_div_iff₀ (by positivity : 0<(8:ℝ)*(B+1))).mp hh
    nlinarith
  have hsum : 2*(τ*B)^2+4*δ^2<ε^2 := by
    have h1 := pow_le_pow_left₀ (mul_pos hτ hB).le hτB 2
    have h2 := pow_le_pow_left₀ hδ.le hδε 2
    nlinarith [sq_pos_of_pos hε]
  refine ⟨δ,τ,hδ,hτ,hτ1,by linarith,fun x hxA hxB hc ha => ?_⟩
  let N : ℝ := ‖x‖
  let a : ℝ := inner ℝ x e
  have hN : 0<N := hA.trans_le hxA
  have haN : |a|≤N := by simpa [a,N,he] using abs_real_inner_le_norm x e
  have hasq : a^2≤N^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) haN 2
  have hNa : a≤N := (le_abs_self a).trans haN
  have hapos : 0<a := by
    by_contra h
    have han : a≤0 := not_lt.mp h
    have had : |a|≤δ := by rw [abs_of_nonpos han];linarith
    have hasd : a^2≤δ^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) had 2
    have hδAsq := pow_le_pow_left₀ hδ.le hδA 2
    have hANsq := pow_le_pow_left₀ hA.le hxA 2
    have hτa : τ^2*a^2≤a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr (show τ^2≤1 by linarith)) (sq_nonneg a)]
    change N^2-a^2≤τ^2*a^2+2*δ^2 at hc
    nlinarith
  have hdist : ‖x-N • e‖^2=2*N^2-2*N*a := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hN,he,mul_one,real_inner_smul_right]
    dsimp [N,a]
    ring
  have hdistle : ‖x-N • e‖^2≤2*(N^2-a^2) := by
    rw [hdist]
    nlinarith [mul_nonneg hapos.le (sub_nonneg.mpr hNa)]
  have hNB : N^2≤B^2 := pow_le_pow_left₀ hN.le hxB 2
  have hmul : τ^2*a^2≤τ^2*B^2 :=
    mul_le_mul_of_nonneg_left (hasq.trans hNB) (sq_nonneg τ)
  have hnear : dist x (N • e)<ε := by
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    change N^2-a^2≤τ^2*a^2+2*δ^2 at hc
    nlinarith [hsum]
  apply hthick
  exact Metric.mem_thickening_iff.mpr ⟨N • e,⟨N,⟨hxA,hxB⟩,rfl⟩,hnear⟩

end Poincare4D.NativeRelativeCriticalSwap.CancelAxisTube
