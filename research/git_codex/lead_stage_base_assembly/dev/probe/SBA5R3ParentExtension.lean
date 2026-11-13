import SBA5R3ParentClip
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContDiff NNReal
namespace Poincare4D.SBA5.R3
open ParentCollarLead

theorem clipAt_hasDerivAt {δ r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (clipAt δ r) (deriv smoothClip ((t-δ)/r)) t := by
  have hi : HasDerivAt (fun t : ℝ => (t-δ)/r) (1/r) t :=
    ((hasDerivAt_id t).sub_const δ).div_const r
  have ho := (((smoothClip_smooth.differentiable (by simp)).differentiableAt.hasDerivAt.comp t hi).const_mul r).const_add δ
  have heq : r*(deriv smoothClip ((t-δ)/r)*(1/r)) = deriv smoothClip ((t-δ)/r) := by
    field_simp
  rw [heq] at ho
  exact ho

theorem profile_deriv_zero_left {lam : ℝ → ℝ} {δ L κ t : ℝ} (h : IsProfile lam δ L κ) (ht : t ≤ δ) :
    deriv lam t = 0 := by
  have hm : IsLocalMin lam t := by
    change ∀ᶠ s in 𝓝 t, lam t ≤ lam s
    exact Filter.Eventually.of_forall fun s => by rw [h.2.1 t ht]; exact profile_nonneg h s
  exact hm.deriv_eq_zero

/-- A profile can be localized with arbitrary positive global bounds while
retaining its values on a neighborhood of the attaching radius. -/
theorem profile_local_extension {lam : ℝ → ℝ} {δ L κ L' κ' : ℝ}
    (h : IsProfile lam δ L κ) (hL : 0 < L') (hκ : 0 < κ') :
    ∃ r : ℝ, 0 < r ∧ ∃ f : ℝ → ℝ, IsProfile f δ L' κ' ∧ ∀ t, t ≤ δ+r → f t = lam t := by
  obtain ⟨C,hC,hCb⟩ := smoothClip_deriv_bound
  have hCp : 0 < C+1 := by linarith
  have hsmall : 0 < L'/(C+1) := div_pos hL hCp
  obtain ⟨rD,hrD,hD⟩ := profile_small_deriv h hsmall
  have hU : IsOpen {t : ℝ | lam t < κ'} := isOpen_lt h.1.continuous continuous_const
  have hδ : δ ∈ {t : ℝ | lam t < κ'} := by change lam δ < κ'; rw [h.2.1 δ le_rfl]; exact hκ
  obtain ⟨rV,hrV,hV⟩ := Metric.isOpen_iff.mp hU δ hδ
  let r := min rD rV/4
  have hr : 0 < r := div_pos (lt_min hrD hrV) (by norm_num)
  have hrd : 2*r < rD := by dsimp [r]; linarith [min_le_left rD rV]
  have hrv : 2*r < rV := by dsimp [r]; linarith [min_le_right rD rV]
  let f : ℝ → ℝ := fun t => lam (clipAt δ r t)
  have hs : ContDiff ℝ ∞ f := h.1.comp (clipAt_smooth δ r)
  have hmatch : ∀ t, t ≤ δ+r → f t = lam t := fun t ht => by dsimp [f]; rw [clipAt_left hr ht]
  have hflat : ∀ t, t ≤ δ → f t = 0 := fun t ht => by rw [hmatch t (by linarith),h.2.1 t ht]
  have hnear : ∀ t, δ < t → |clipAt δ r t-δ| < rD ∧ |clipAt δ r t-δ| < rV := by
    intro t ht
    have hb := clipAt_range hr ht
    rw [abs_of_pos (sub_pos.mpr hb.1)]
    constructor <;> linarith [hb.2]
  have hd : ∀ t, deriv f t = deriv lam (clipAt δ r t)*deriv smoothClip ((t-δ)/r) := by
    intro t
    exact ((h.1.differentiable (by simp)).differentiableAt.hasDerivAt.comp t (clipAt_hasDerivAt hr t)).deriv
  have hbound : ∀ t, |deriv f t| ≤ L' := by
    intro t
    rw [hd t]
    by_cases ht : t ≤ δ
    · rw [clipAt_left hr (by linarith : t ≤ δ+r),profile_deriv_zero_left h ht,zero_mul,abs_zero]
      exact hL.le
    · rw [abs_mul]
      have ha := (hD _ (hnear t (lt_of_not_ge ht)).1).le
      have hb := hCb ((t-δ)/r)
      have hm := mul_le_mul ha hb (abs_nonneg _) hsmall.le
      have hc : L'/(C+1)*C ≤ L' := by
        have hcancel := div_mul_cancel₀ L' hCp.ne'
        nlinarith
      exact hm.trans hc
  have hnn : ∀ t, ‖deriv f t‖₊ ≤ (⟨L',hL.le⟩ : ℝ≥0) := by
    intro t
    exact_mod_cast (show ‖deriv f t‖ ≤ L' by simpa only [Real.norm_eq_abs] using hbound t)
  have hLip := lipschitzWith_of_nnnorm_deriv_le (hs.differentiable (by simp)) hnn
  refine ⟨r,hr,f,⟨hs,hflat,?_,?_,?_⟩,hmatch⟩
  · intro t ht
    exact h.2.2.1 _ (clipAt_range hr ht).1
  · intro t t'
    have hb := hLip.dist_le_mul t t'
    simpa [Real.dist_eq] using hb
  · intro t
    by_cases ht : t ≤ δ
    · rw [hflat t ht]
      exact hκ.le
    · exact (hV (by simpa only [Metric.mem_ball,Real.dist_eq] using (hnear t (lt_of_not_ge ht)).2)).le
end Poincare4D.SBA5.R3
