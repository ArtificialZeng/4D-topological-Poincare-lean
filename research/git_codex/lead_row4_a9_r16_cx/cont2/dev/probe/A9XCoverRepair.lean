import A9XAngularChart
import A9XSideRead
import A9XStripBoundary

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

private theorem capPoint_in_cartesian (p : CylinderSphere) (b : Bool)
    (h : p.val.2 = capHeight b) (hz : ‖(p.val.1 : ℂ)‖ < 1) :
    p = capCartesian b (p.val.1 : ℂ) := by
  let z : capDisk := ⟨(p.val.1 : ℂ),mem_ball_zero_iff.mpr hz⟩
  rw [capCartesian_apply b z]
  exact Subtype.ext (Prod.ext (Subtype.ext rfl) h)

private theorem cap_outer_in_rim (p : CylinderSphere) (b : Bool)
    (h : p.val.2 = capHeight b) (hr : (16 : ℝ) / 17 ≤ sourceRadius p) :
    p ∈ rimSourceOpen b := by
  have hρ : 0 < sourceRadius p := (by norm_num : (0 : ℝ) < 16 / 17).trans_le hr
  have hnorm : sourceRadius p ≤ 1 := mem_closedBall_zero_iff.mp p.val.1.property
  have hh : compressionHeight b p = 0 := by
    cases b <;> simp [compressionHeight,h,capHeight]
  have hl : (1 : ℝ) / 2 ≤ sourceRadius p := by linarith
  have hh' : compressionDepth b p = (sourceRadius p)⁻¹ - 1 := by
    change (max (sourceRadius p) (1 / 2))⁻¹ - 1 - 2 * compressionHeight b p = _
    rw [max_eq_left hl,hh,mul_zero,sub_zero]
  have hUpper : (sourceRadius p)⁻¹ ≤ (17 : ℝ) / 16 := by
    have hn := inv_anti₀ (by norm_num : (0 : ℝ) < 16 / 17) hr
    norm_num at hn ⊢
    exact hn
  have hLower : 1 ≤ (sourceRadius p)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hρ).mpr (by simpa using hnorm)
  change |compressionDepth b p| < rimWindowWidth
  rw [hh',abs_of_nonneg (by linarith)]
  unfold rimWindowWidth
  linarith

private theorem cap_rimChart (p : CylinderSphere) (b : Bool) (h : p ∈ rimSourceOpen b) :
    ∃ θ s : ℝ, |s| < rimWindowWidth ∧ p = angularRimChart b θ (0,s) := by
  let p' : rimSourceOpen b := ⟨p,h⟩
  let q := (rimSourceHomeomorph b).symm p'
  have he := congrArg Subtype.val ((rimSourceHomeomorph b).apply_symm_apply p')
  rw [rimSourceHomeomorph_apply] at he
  obtain ⟨θ,hθ⟩ := Circle.exp_surjective q.1
  refine ⟨θ,q.2.val,q.2.property,?_⟩
  rw [(angularRimChart_center b θ q.2.property).2,hθ]
  exact he.symm

/-- The certified side, the two rim charts and the strict cap collar
account for every original sphere parameter outside the inner cap disks. -/
theorem markedCompression_coverage (p : CylinderSphere) (hp : (3 : ℝ) / 4 < sourceRadius p) :
    (∃ (u : S1) (t : unitInterval), p = compressionSidePoint u t) ∨
    (∃ (b : Bool) (z : ℂ), z ∈ collarWindow ∧ p = capCartesian b z) ∨
    (∃ (b : Bool) (θ s : ℝ), |s| < rimWindowWidth ∧ p = angularRimChart b θ (0,s)) := by
  by_cases hside : sourceRadius p = 1
  · let u : S1 := ⟨(p.val.1 : ℂ),mem_sphere_zero_iff_norm.mpr hside⟩
    exact Or.inl ⟨u,p.val.2,Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)⟩
  · have hc : ∃ b : Bool, p.val.2 = capHeight b := by
      rcases p.property.resolve_left hside with h | h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    obtain ⟨b,hb⟩ := hc
    by_cases hr : sourceRadius p < 16 / 17
    · exact Or.inr (Or.inl ⟨b,(p.val.1 : ℂ),⟨hp,hr⟩,
        capPoint_in_cartesian p b hb (hr.trans (by norm_num))⟩)
    · exact Or.inr (Or.inr ⟨b,cap_rimChart p b (cap_outer_in_rim p b hb (le_of_not_gt hr))⟩)

theorem markedCompression_resident_rim {Q : LevelTree} {S : SmoothStage Q 2}
    {R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)} {a : PortIndex Q 1}
    (P : MarkedOneSidedCompression S R a) (b : Bool) :
    ∃ u : S1, ∃ x : residentDepthSource Q a,
      x.val = markedDepthPoint u (R.compression a.1 a.2).phase ∧
      (residentDepthChart Q a x).val = P.sphere (compressionMeridian u b 0) := by
  let w := (R.compression a.1 a.2).phase
  obtain ⟨u,hu⟩ := residentDepthChart_exists_at_mark Q a w
  refine ⟨u,⟨markedDepthPoint u w,hu⟩,rfl,?_⟩
  have hw : (stripBoundaryHomeomorph (markedDepthPoint u w)) = row3StripTorusPoint u w := by
    apply Subtype.ext
    change ((1 - (0 : ℝ)) • (u : ℂ),(w : ℂ)) = ((u : ℂ),(w : ℂ))
    simp
  have hs := compressionMeridian_side u b (s := 0) le_rfl
  have he := (P.fromOriginal.map_one_left (compressionMeridian u b 0)).symm.trans
    (P.fromOriginal.prop' 1 (compressionMeridian u b 0) hs)
  change row3InwardStripMap Q a (stripBoundaryHomeomorph (markedDepthPoint u w)) = _
  rw [hw,row3InwardStrip_torus_read R a,he,
    compressionMeridian_torus _ u b le_rfl (by norm_num)]
  cases b <;> simp [compressionPhase,w]

end Poincare4D.A9X
