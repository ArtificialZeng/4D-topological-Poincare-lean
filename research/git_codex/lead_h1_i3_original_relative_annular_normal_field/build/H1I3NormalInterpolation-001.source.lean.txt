import H1I3AttachingTipUpperNormals
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Function Topology
open scoped ContDiff
namespace Poincare4D.H1.Handle.I3RelativeNormal

section VectorSpace
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_outside_both_lines (hF : 2 ≤ Module.finrank ℝ F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ w : F, w ∉ ℝ ∙ x ∧ w ∉ ℝ ∙ y := by
  let S : Submodule ℝ F := ℝ ∙ x
  let T : Submodule ℝ F := ℝ ∙ y
  have hS : S ≠ ⊤ := by
    intro h
    have hs := finrank_span_singleton (K := ℝ) hx
    change Module.finrank ℝ S = 1 at hs
    rw [h,finrank_top] at hs
    omega
  have hT : T ≠ ⊤ := by
    intro h
    have ht := finrank_span_singleton (K := ℝ) hy
    change Module.finrank ℝ T = 1 at ht
    rw [h,finrank_top] at ht
    omega
  obtain ⟨u,hu⟩ : ∃ u : F, u ∉ S := by
    by_contra! h
    exact hS (Submodule.eq_top_iff'.mpr h)
  obtain ⟨v,hv⟩ : ∃ v : F, v ∉ T := by
    by_contra! h
    exact hT (Submodule.eq_top_iff'.mpr h)
  by_cases h1 : u ∈ T
  · by_cases h2 : v ∈ S
    · refine ⟨u+v,?_,?_⟩
      · intro h
        exact hu ((S.add_mem_iff_left h2).mp h)
      · intro h
        exact hv ((T.add_mem_iff_right h1).mp h)
    · exact ⟨v,h2,hv⟩
  · exact ⟨u,hu,h1⟩

def blend (a : ℝ) (x y : F) : F := (1-a) • x + a • y

theorem blend_nonzero_of_outside_line {x y : F} (hx : x ≠ 0) (hy : y ∉ ℝ ∙ x)
    (a : ℝ) : blend a x y ≠ 0 := by
  intro h
  by_cases ha : a = 0
  · apply hx
    simpa [blend,ha] using h
  · apply hy
    have hx' : (1-a) • x ∈ ℝ ∙ x :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hy' : a • y = -((1-a) • x) := eq_neg_of_add_eq_zero_right h
    have hh : a • y ∈ ℝ ∙ x := hy' ▸ (ℝ ∙ x).neg_mem hx'
    simpa [smul_smul,inv_mul_cancel₀ ha] using (ℝ ∙ x).smul_mem a⁻¹ hh

theorem blend_reverse (a : ℝ) (x y : F) : blend a x y = blend (1-a) y x := by
  simp [blend,sub_sub_cancel,add_comm]

theorem exists_uniform_nonzero_blend {x : ℝ → F} {t₀ : ℝ}
    (hx : ContinuousAt x t₀) {w : F} (h0 : x t₀ ≠ 0) (hw : w ∉ ℝ ∙ x t₀) :
    ∀ᶠ t in 𝓝 t₀, ∀ a ∈ Icc (0:ℝ) 1, blend a (x t) w ≠ 0 := by
  apply IsCompact.eventually_forall_of_forall_eventually isCompact_Icc
  intro a ha
  have hc : ContinuousAt (fun z : ℝ × ℝ => blend z.2 (x z.1) w) (t₀,a) :=
    ((continuousAt_const.sub continuousAt_snd).smul (hx.comp continuousAt_fst)).add
      (continuousAt_snd.smul continuousAt_const)
  have hn := (isOpen_compl_singleton : IsOpen ({0}ᶜ : Set F)).mem_nhds
    (show blend a (x t₀) w ∈ ({0}ᶜ : Set F) from blend_nonzero_of_outside_line h0 hw a)
  exact hc.preimage_mem_nhds hn

/-- Two variable smooth section reads can be spliced through a third
nonzero direction in one common normal-coordinate window. -/
theorem smooth_relative_splice_nonzero (hF : 2 ≤ Module.finrank ℝ F)
    {f g : ℝ → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfn : ∀ t, f t ≠ 0) (hgn : ∀ t, g t ≠ 0) (t₀ : ℝ) :
    ∀ δ > 0, ∃ h : ℝ → F, ContDiff ℝ ∞ h ∧
      (∀ t, h t ≠ 0) ∧ EqOn h f (Iic (t₀-δ)) ∧ EqOn h g (Ici (t₀+δ)) := by
  intro δ hδ
  obtain ⟨w,hwf,hwg⟩ := exists_outside_both_lines hF (hfn t₀) (hgn t₀)
  have he := (exists_uniform_nonzero_blend hf.continuous.continuousAt (hfn t₀) hwf).and
    (exists_uniform_nonzero_blend hg.continuous.continuousAt (hgn t₀) hwg)
  obtain ⟨r,hr,hrgood⟩ := Metric.mem_nhds_iff.mp he
  let e := min (r/2) δ
  have hepos : 0 < e := lt_min (half_pos hr) hδ
  have her : e < r := (min_le_left ..).trans_lt (half_lt_self hr)
  let α (t : ℝ) := Real.smoothTransition ((t-(t₀-e))/e)
  let β (t : ℝ) := Real.smoothTransition ((t-t₀)/e)
  let h (t : ℝ) := blend (β t) (blend (α t) (f t) w) (g t)
  have hs (c : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition ((t-c)/e)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hb {a : ℝ → ℝ} {u v : ℝ → F} (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u)
      (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun t => blend (a t) (u t) (v t)) :=
    ((contDiff_const.sub ha).smul hu).add (ha.smul hv)
  have ha0 {t : ℝ} (ht : t ≤ t₀-e) : α t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hepos.le)
  have ha1 {t : ℝ} (ht : t₀ ≤ t) : α t = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hepos]; linarith)
  have hb0 {t : ℝ} (ht : t ≤ t₀) : β t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hepos.le)
  have hb1 {t : ℝ} (ht : t₀+e ≤ t) : β t = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hepos]; linarith)
  have hleft {t : ℝ} (ht : t ≤ t₀-e) : h t = f t := by
    have hbzero : β t = 0 := hb0 (by linarith)
    simp [h,hbzero,ha0 ht,blend]
  have hright {t : ℝ} (ht : t₀+e ≤ t) : h t = g t := by simp [h,hb1 ht,blend]
  refine ⟨h,hb (hs t₀) (hb (hs (t₀-e)) hf contDiff_const) hg,?_,?_,?_⟩
  · intro t
    by_cases hl : t ≤ t₀-e
    · exact hleft hl ▸ hfn t
    by_cases hh : t₀+e ≤ t
    · exact hright hh ▸ hgn t
    have ht : t ∈ Metric.ball t₀ r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith,by linarith⟩
    obtain ⟨hfw,hgw⟩ := hrgood ht
    rcases le_or_gt t t₀ with ht₀ | ht₀
    · simpa only [h,hb0 ht₀,blend,sub_zero,one_smul,zero_smul,add_zero]
        using hfw (α t) ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    · have hbmem : 1-β t ∈ Icc (0:ℝ) 1 :=
        ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),sub_le_self _ (Real.smoothTransition.nonneg _)⟩
      have hh' : h t = blend (1-β t) (g t) w := by
        dsimp only [h]
        rw [ha1 ht₀.le]
        simpa only [blend,sub_self,zero_smul,one_smul,zero_add] using blend_reverse (β t) w (g t)
      exact hh' ▸ hgw _ hbmem
  · intro t ht
    exact hleft (by have := min_le_right (r/2) δ; linarith [show t ≤ t₀-δ from ht])
  · intro t ht
    exact hright (by have := min_le_right (r/2) δ; linarith [show t₀+δ ≤ t from ht])

end VectorSpace
end Poincare4D.H1.Handle.I3RelativeNormal
