import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_05_MeridianGapCircle4D

/-! Continuous core slide along the actual five segments of the frozen
S31C meridian corridor. The parameter path is shared by the whole circle;
no pointwise invocation of path connectedness is used. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Parameters of the five legs, including the radial drops. -/
def cdx25B_meridianParameterPath (τ φ r_gap r_cross r_seam : ℝ) :
    Path (τ, φ, r_gap) (s31cMerTubeSeamAlpha, 0, r_seam) :=
  ((((Path.segment (τ, φ, r_gap) ((7 / 64 : ℝ), 0, r_gap)).trans
      (Path.segment ((7 / 64 : ℝ), 0, r_gap) ((7 / 64 : ℝ), 0, r_cross))).trans
      (Path.segment ((7 / 64 : ℝ), 0, r_cross) (Real.pi / 2, 0, r_cross))).trans
      (Path.segment (Real.pi / 2, 0, r_cross) (Real.pi / 2, 0, r_seam))).trans
      (Path.segment (Real.pi / 2, 0, r_seam) (s31cMerTubeSeamAlpha, 0, r_seam))

/-- Every parameter along the concatenated path satisfies exactly one
of the five leg constraints, allowing overlap at endpoints. -/
theorem cdx25B_meridianParameterPath_mem
    {τ φ r_gap r_cross r_seam : ℝ}
    (hτ : τ ≤ 7 / 64) (hsc : r_seam ≤ r_cross) (hcg : r_cross ≤ r_gap)
    (t : unitInterval) :
    let q := cdx25B_meridianParameterPath τ φ r_gap r_cross r_seam t
    (q.1 ∈ Icc τ (7 / 64) ∧ q.2.1 ∈ Icc (min φ 0) (max φ 0) ∧ q.2.2 = r_gap) ∨
    (q.1 = 7 / 64 ∧ q.2.1 = 0 ∧ q.2.2 ∈ Icc r_cross r_gap) ∨
    (q.1 ∈ Icc (7 / 64) (Real.pi / 2) ∧ q.2.1 = 0 ∧ q.2.2 = r_cross) ∨
    (q.1 = Real.pi / 2 ∧ q.2.1 = 0 ∧ q.2.2 ∈ Icc r_seam r_cross) ∨
    (q.1 ∈ Icc (Real.pi / 2) s31cMerTubeSeamAlpha ∧ q.2.1 = 0 ∧ q.2.2 = r_seam) := by
  intro q
  have hq : q ∈ Set.range (cdx25B_meridianParameterPath τ φ r_gap r_cross r_seam) := ⟨t, rfl⟩
  have hpi : (7 / 64 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsa : Real.pi / 2 ≤ s31cMerTubeSeamAlpha := by
    unfold s31cMerTubeSeamAlpha; linarith [s31cMerTubeSeamAngle_bounds.2, Real.pi_pos]
  have hinterp (a b v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) (hab : a ≤ b) :
      (1 - v) * a + v * b ∈ Icc a b := by
    constructor
    · nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hab)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hab)]
  have hinterp_rev (a b v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) (hab : b ≤ a) :
      (1 - v) * a + v * b ∈ Icc b a := by
    have hh := hinterp b a (1-v) (by constructor <;> linarith [hv.1,hv.2]) hab
    convert hh using 1; ring
  unfold cdx25B_meridianParameterPath at hq
  simp only [Path.trans_range] at hq
  rcases hq with ((((h | h) | h) | h) | h)
  · obtain ⟨v, hv⟩ := h
    have hv0 : 0 ≤ (v : ℝ) ∧ (v : ℝ) ≤ 1 := v.2
    rw [← hv]
    left
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    change (1 - (v : ℝ)) * τ + (v : ℝ) * (7/64) ∈ Icc τ (7/64) ∧
      (1 - (v : ℝ)) * φ + (v : ℝ) * 0 ∈ Icc (min φ 0) (max φ 0) ∧
      (1 - (v : ℝ)) * r_gap + (v : ℝ) * r_gap = r_gap
    refine ⟨hinterp _ _ _ hv0 hτ, ?_, by ring⟩
    by_cases hφ : φ ≤ 0
    · rw [min_eq_left hφ, max_eq_right hφ]
      exact hinterp _ _ _ hv0 hφ
    · have hp : 0 ≤ φ := le_of_not_ge hφ
      rw [min_eq_right hp, max_eq_left hp]
      exact hinterp_rev _ _ _ hv0 hp
  · obtain ⟨v, hv⟩ := h
    rw [← hv]
    right; left
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    change (1 - (v : ℝ)) * (7/64) + (v : ℝ) * (7/64) = (7/64) ∧
      (1 - (v : ℝ)) * 0 + (v : ℝ) * 0 = 0 ∧
      (1 - (v : ℝ)) * r_gap + (v : ℝ) * r_cross ∈ Icc r_cross r_gap
    exact ⟨by ring, by ring, hinterp_rev _ _ _ v.2 hcg⟩
  · obtain ⟨v, hv⟩ := h
    rw [← hv]
    right; right; left
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    change (1 - (v : ℝ)) * (7/64) + (v : ℝ) * (Real.pi/2) ∈ Icc (7/64) (Real.pi/2) ∧
      (1 - (v : ℝ)) * 0 + (v : ℝ) * 0 = 0 ∧
      (1 - (v : ℝ)) * r_cross + (v : ℝ) * r_cross = r_cross
    exact ⟨hinterp _ _ _ v.2 hpi, by ring, by ring⟩
  · obtain ⟨v, hv⟩ := h
    rw [← hv]
    right; right; right; left
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    change (1 - (v : ℝ)) * (Real.pi/2) + (v : ℝ) * (Real.pi/2) = Real.pi/2 ∧
      (1 - (v : ℝ)) * 0 + (v : ℝ) * 0 = 0 ∧
      (1 - (v : ℝ)) * r_cross + (v : ℝ) * r_seam ∈ Icc r_seam r_cross
    exact ⟨by ring, by ring, hinterp_rev _ _ _ v.2 hsc⟩
  · obtain ⟨v, hv⟩ := h
    rw [← hv]
    right; right; right; right
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    change (1 - (v : ℝ)) * (Real.pi/2) + (v : ℝ) * s31cMerTubeSeamAlpha ∈ Icc (Real.pi/2) s31cMerTubeSeamAlpha ∧
      (1 - (v : ℝ)) * 0 + (v : ℝ) * 0 = 0 ∧
      (1 - (v : ℝ)) * r_seam + (v : ℝ) * r_seam = r_seam
    exact ⟨hinterp _ _ _ v.2 hsa, by ring, by ring⟩

/-- Continuous family of complete meridian circles moving along the five-leg
parameter path. -/
def cdx25B_coreSlide (isB : Bool) (τ φ r_gap r_cross r_seam : ℝ)
    (p : unitInterval × BoundaryS1) : Euc4 :=
  let q := cdx25B_meridianParameterPath τ φ r_gap r_cross r_seam p.1
  torusThickMap (s31cMerTubeTorusPt isB q.1 q.2.1).1
    (s31cMerTubeTorusPt isB q.1 q.2.1).2 (q.2.2 • p.2.1)

theorem cdx25B_coreSlide_mem
    (isB : Bool) {τ φ r_gap r_cross r_seam : ℝ}
    (hτ : τ ≤ 7 / 64) (hsc : r_seam ≤ r_cross) (hcg : r_cross ≤ r_gap)
    (p : unitInterval × BoundaryS1) :
    cdx25B_coreSlide isB τ φ r_gap r_cross r_seam p ∈
      s31cMerTubeModelPath isB τ φ r_gap r_cross r_seam := by
  let q := cdx25B_meridianParameterPath τ φ r_gap r_cross r_seam p.1
  exact ⟨q.1, q.2.1, q.2.2, p.2.1, norm_eq_one_of_boundaryS1 p.2,
    rfl, cdx25B_meridianParameterPath_mem hτ hsc hcg p.1⟩

theorem cdx25B_coreSlide_source
    (isB : Bool) (τ φ r_gap r_cross r_seam : ℝ) (u : BoundaryS1) :
    cdx25B_coreSlide isB τ φ r_gap r_cross r_seam (0, u) =
      torusThickMap (s31cMerTubeTorusPt isB τ φ).1
        (s31cMerTubeTorusPt isB τ φ).2 (r_gap • u.1) := by
  simp [cdx25B_coreSlide]

theorem cdx25B_coreSlide_target
    (isB : Bool) (τ φ r_gap r_cross r_seam : ℝ) (u : BoundaryS1) :
    cdx25B_coreSlide isB τ φ r_gap r_cross r_seam (1, u) =
      torusThickMap (s31cMerTubeTorusPt isB s31cMerTubeSeamAlpha 0).1
        (s31cMerTubeTorusPt isB s31cMerTubeSeamAlpha 0).2 (r_seam • u.1) := by
  simp [cdx25B_coreSlide]

private lemma cdx25B_continuous_circle_family (isB : Bool)
    (q : unitInterval × BoundaryS1 → ℝ × ℝ × ℝ) (hq : Continuous q) :
    Continuous (fun p : unitInterval × BoundaryS1 =>
      torusThickMap (s31cMerTubeTorusPt isB (q p).1 (q p).2.1).1
        (s31cMerTubeTorusPt isB (q p).1 (q p).2.1).2 ((q p).2.2 • p.2.1)) := by
  have hα : Continuous (fun p : unitInterval × BoundaryS1 => rotAngle2D (q p).1 torusAntiE0) :=
    s2b_contDiff_rotAngle2D_anti.continuous.comp hq.fst
  have hbase : Continuous (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    have he : (fun t : ℝ => rotAngle2D t torusBaseE0) = (fun t => -rotAngle2D t torusAntiE0) := by
      funext t; ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0]
    rw [he]
    exact s2b_contDiff_rotAngle2D_anti.continuous.neg
  have hψ : Continuous (fun p : unitInterval × BoundaryS1 => rotAngle2D (q p).2.1 torusBaseE0) :=
    hbase.comp hq.snd.fst
  have hv : Continuous (fun p : unitInterval × BoundaryS1 => (q p).2.2 • p.2.1) :=
    hq.snd.snd.smul (continuous_subtype_val.comp continuous_snd)
  cases isB
  · exact s32c_torusThickMap_continuous.comp ((hα.prodMk hψ).prodMk hv)
  · exact s32c_torusThickMap_continuous.comp ((hψ.prodMk hα).prodMk hv)

theorem cdx25B_coreSlide_continuous
    (isB : Bool) (τ φ r_gap r_cross r_seam : ℝ) :
    Continuous (cdx25B_coreSlide isB τ φ r_gap r_cross r_seam) :=
  cdx25B_continuous_circle_family isB
    (fun p => cdx25B_meridianParameterPath τ φ r_gap r_cross r_seam p.1)
    ((cdx25B_meridianParameterPath τ φ r_gap r_cross r_seam).continuous.comp continuous_fst)

#print axioms cdx25B_meridianParameterPath_mem
#print axioms cdx25B_coreSlide_mem
#print axioms cdx25B_coreSlide_source
#print axioms cdx25B_coreSlide_target
#print axioms cdx25B_coreSlide_continuous
end Poincare4DModern.Core
