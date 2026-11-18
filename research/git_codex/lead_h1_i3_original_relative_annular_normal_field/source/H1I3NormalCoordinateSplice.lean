import H1I3NormalInterpolation

noncomputable section
open Set Filter Function Topology
open scoped ContDiff
namespace Poincare4D.H1.Handle.I3RelativeNormal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The projected normal direction is kept nonzero and the original lifts
are recovered on whole neighborhoods on both sides of the transition. -/
theorem splice_in_normal_coordinates (hF : 2 ≤ Module.finrank ℝ F)
    {O : Set ℝ} (hO : IsOpen O) {u : ℝ} (hu : u ∈ O)
    (project : ℝ → E →L[ℝ] F) (lift : ℝ → F → E)
    (hLift : ∀ w : F, ContDiffOn ℝ ∞ (fun t => lift t w) O)
    (hInv : ∀ t ∈ O, ∀ w, project t (lift t w) = w)
    {f g : ℝ → E} (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O)
    (hfc : ContinuousAt (fun t => project t (f t)) u)
    (hgc : ContinuousAt (fun t => project t (g t)) u)
    (hfn : ∀ t ∈ O, project t (f t) ≠ 0) (hgn : ∀ t ∈ O, project t (g t) ≠ 0) :
    ∀ δ > 0, ∃ h : ℝ → E, ContDiffOn ℝ ∞ h O ∧
      (∀ t ∈ O, project t (h t) ≠ 0) ∧ EqOn h f (Iic (u-δ)) ∧ EqOn h g (Ici (u+δ)) := by
  intro δ hδ
  obtain ⟨w,hwf,hwg⟩ := exists_outside_both_lines hF (hfn u hu) (hgn u hu)
  have he := (exists_uniform_nonzero_blend hfc (hfn u hu) hwf).and
    (exists_uniform_nonzero_blend hgc (hgn u hu) hwg)
  obtain ⟨r,hr,hrgood⟩ := Metric.mem_nhds_iff.mp he
  let e := min (r/2) δ
  have hepos : 0 < e := lt_min (half_pos hr) hδ
  have her : e < r := (min_le_left ..).trans_lt (half_lt_self hr)
  let rise (c t : ℝ) := Real.smoothTransition ((t-c)/e)
  let h (t : ℝ) := blend (rise u t) (blend (rise (u-e) t) (f t) (lift t w)) (g t)
  have hs (c : ℝ) : ContDiffOn ℝ ∞ (rise c) O :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const e)).contDiffOn
  have hb {a : ℝ → ℝ} {x y : ℝ → E} (ha : ContDiffOn ℝ ∞ a O)
      (hx : ContDiffOn ℝ ∞ x O) (hy : ContDiffOn ℝ ∞ y O) :
      ContDiffOn ℝ ∞ (fun t => blend (a t) (x t) (y t)) O :=
    ((contDiffOn_const.sub ha).smul hx).add (ha.smul hy)
  have h0 {t c : ℝ} (ht : t ≤ c) : rise c t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hepos.le)
  have h1 {t c : ℝ} (ht : c+e ≤ t) : rise c t = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hepos]; linarith)
  have hleft {t : ℝ} (ht : t ≤ u-e) : h t = f t := by
    have hz : rise u t = 0 := h0 (by linarith)
    simp [h,hz,h0 ht,blend]
  have hright {t : ℝ} (ht : u+e ≤ t) : h t = g t := by simp [h,h1 ht,blend]
  have hm (t c : ℝ) : rise c t ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hmap (t : ℝ) (ht : t ∈ O) :
      project t (h t) =
        blend (rise u t) (blend (rise (u-e) t) (project t (f t)) w) (project t (g t)) := by
    simp [h,blend,map_add,map_smul,hInv t ht]
  refine ⟨h,hb (hs u) (hb (hs (u-e)) hf (hLift w)) hg,?_,?_,?_⟩
  · intro t ht
    by_cases hl : t ≤ u-e
    · exact congrArg (project t) (hleft hl) ▸ hfn t ht
    by_cases hr' : u+e ≤ t
    · exact congrArg (project t) (hright hr') ▸ hgn t ht
    have hc : t ∈ Metric.ball u r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith,by linarith⟩
    obtain ⟨hw₁,hw₂⟩ := hrgood hc
    rw [hmap t ht]
    rcases le_or_gt t u with htu | htu
    · simpa only [h0 htu,blend,sub_zero,one_smul,zero_smul,add_zero]
        using hw₁ (rise (u-e) t) (hm t (u-e))
    · have ha : rise (u-e) t = 1 := h1 (by linarith)
      rw [ha]
      have hb' : blend 1 (project t (f t)) w = w := by simp [blend]
      rw [hb',blend_reverse]
      exact hw₂ _ ⟨sub_nonneg.mpr (hm t u).2,sub_le_self _ (hm t u).1⟩
  · intro t ht
    exact hleft (by have := min_le_right (r/2) δ; linarith [show t ≤ u-δ from ht])
  · intro t ht
    exact hright (by have := min_le_right (r/2) δ; linarith [show u+δ ≤ t from ht])

end Poincare4D.H1.Handle.I3RelativeNormal
