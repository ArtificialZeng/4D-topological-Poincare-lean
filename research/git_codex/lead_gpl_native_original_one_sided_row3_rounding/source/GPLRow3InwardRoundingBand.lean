import GPLRow3InwardRoundingProfile
import GPLOriginalCollaredCompression

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.Thm51Rows34
open R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

/-- The sample in the original normalized coordinates, with the
actual signed phase and unchanged direction. -/
def inwardRoundingCoords (β : S1) {δ : ℝ} (hsmall : δ < 1) (b : Bool)
    (q : unitInterval × compressionBand δ b) : ℂ × ℂ :=
  let s := compressionDepth b q.2
  let v := inwardRoundingProfile δ q.1 s
  ((1 + v)⁻¹ • (compressionBandDirection hsmall b q.2 : ℂ),
    (compressionPhase β (roundingAngle b s v) : ℂ))

theorem inwardRoundingCoords_mem (β : S1) {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1)
    (b : Bool) (q : unitInterval × compressionBand δ b) :
    inwardRoundingCoords β hsmall b q ∈ row3InwardStrip := by
  let s := compressionDepth b q.2
  let v := inwardRoundingProfile δ q.1 s
  let u : S1 := compressionBandDirection hsmall b q.2
  let w := compressionPhase β (roundingAngle b s v)
  have hv : 0 ≤ v := inwardRoundingProfile_nonneg hδ q.1 s
  have hp : 0 < 1 + v := by linarith
  have hr : 0 < (1 + v)⁻¹ := inv_pos.mpr hp
  have hu := mem_sphere_zero_iff_norm.mp u.property
  have hw := mem_sphere_zero_iff_norm.mp w.property
  change ‖(1 + v)⁻¹ • (u : ℂ)‖ ≤ 1 ∧ ‖(w : ℂ)‖ ≤ 4 / 3 ∧
    (1 + v)⁻¹ • (u : ℂ) ≠ 0 ∧ (w : ℂ) ≠ 0
  refine ⟨?_, by rw [hw]; norm_num, ?_, norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)⟩
  · rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1) (show 1 ≤ 1 + v by linarith)
  · exact smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))

theorem inwardRoundingCoords_continuous (β : S1) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : δ < 1) (b : Bool) : Continuous (inwardRoundingCoords β hsmall b) := by
  let s : unitInterval × compressionBand δ b → ℝ := fun q => compressionDepth b q.2
  let v : unitInterval × compressionBand δ b → ℝ := fun q => inwardRoundingProfile δ q.1 (s q)
  have hs : Continuous s := (compressionDepth_continuous b).comp
    (continuous_subtype_val.comp continuous_snd)
  have hv : Continuous v := (inwardRoundingProfile_continuous δ).comp (continuous_fst.prodMk hs)
  have hr : Continuous (fun q => (1 + v q)⁻¹) := (continuous_const.add hv).inv₀ (fun q =>
    ne_of_gt (by linarith [inwardRoundingProfile_nonneg hδ q.1 (s q)] :
      0 < 1 + v q))
  have hu : Continuous (fun q : unitInterval × compressionBand δ b =>
      (compressionBandDirection hsmall b q.2 : ℂ)) :=
    continuous_subtype_val.comp ((compressionBandDirection_continuous hsmall b).comp continuous_snd)
  have hα : Continuous (fun q => roundingAngle b (s q) (v q)) :=
    continuous_const.mul ((hs.sub hv).div_const _)
  exact (hr.smul hu).prodMk (continuous_subtype_val.comp ((compressionPhase_continuous β).comp hα))

variable {Q : LevelTree} (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
variable {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1)

/-- Actual band read in the corrected finite complement. -/
def row3InwardRoundingBand (b : Bool) : C(unitInterval × compressionBand δ b, Complement Q) :=
  (row3InwardStripMap Q a).comp
    ⟨fun q => ⟨inwardRoundingCoords (R.compression a.1 a.2).phase hsmall b q,
      inwardRoundingCoords_mem _ hδ hsmall b q⟩,
      (inwardRoundingCoords_continuous _ hδ hsmall b).subtype_mk _⟩

theorem row3InwardRoundingBand_fixed_side (b : Bool) (t : unitInterval) (p : compressionBand δ b)
    (hside : p.val ∈ TorusCompression.piece true) :
    row3InwardRoundingBand R a hδ hsmall b (t,p) = (row3CollaredCompression R a).sphere p := by
  let s := compressionDepth b p
  let β := (R.compression a.1 a.2).phase
  let u := compressionBandDirection hsmall b p
  let w := compressionPhase β (roundingAngle b s 0)
  have hs : s = -2 * compressionHeight b p := compressionDepth_side b p hside
  have hh : 0 ≤ compressionHeight b p := by
    cases b
    · exact unitInterval.nonneg p.val.val.2
    · exact sub_nonneg.mpr (unitInterval.le_one p.val.val.2)
  have hs0 : s ≤ 0 := by linarith
  have hu : u = ⟨(p.val.val.1 : ℂ), mem_sphere_zero_iff_norm.mpr hside⟩ := by
    apply Subtype.ext
    change ‖(p.val.val.1 : ℂ)‖⁻¹ • (p.val.val.1 : ℂ) = (p.val.val.1 : ℂ)
    rw [show ‖(p.val.val.1 : ℂ)‖ = 1 from hside, inv_one, one_smul]
  have he : w = turn β p.val.val.2 := by
    change compressionPhase β (roundingAngle b s 0) = compressionPhase β (p.val.val.2 : ℝ)
    cases b
    · have h : roundingAngle false s 0 = (p.val.val.2 : ℝ) := by
        rw [hs]
        simp [roundingAngle, compressionHeight]
        ring
      rw [h]
    · have h : (p.val.val.2 : ℝ) = 1 + roundingAngle true s 0 := by
        rw [hs]
        simp [roundingAngle, compressionHeight]
        ring
      rw [h, compressionPhase_one_add]
  have hsample : inwardRoundingCoords β hsmall b (t,p) = (row3StripTorusPoint u w).val := by
    change ((1 + inwardRoundingProfile δ t s)⁻¹ • (u : ℂ),
      (compressionPhase β (roundingAngle b s (inwardRoundingProfile δ t s)) : ℂ)) =
      ((u : ℂ),(w : ℂ))
    rw [inwardRoundingProfile_of_nonpos hδ hs0 t, add_zero, inv_one, one_smul]
  change row3InwardStripMap Q a ⟨inwardRoundingCoords β hsmall b (t,p),_⟩ = _
  rw [show (⟨inwardRoundingCoords β hsmall b (t,p),_⟩ : row3InwardStrip) =
    row3StripTorusPoint u w from Subtype.ext hsample, row3InwardStrip_torus_read R a u w,
    compressionSphere_side _ p hside, hu, he]
  rfl

theorem row3InwardRoundingBand_initial (hwidth : δ ≤ 1 / 7) (b : Bool) (p : compressionBand δ b) :
    row3InwardRoundingBand R a hδ hsmall b (0,p) = (row3CollaredCompression R a).sphere p := by
  rcases p.val.property with hside | hcap
  · exact row3InwardRoundingBand_fixed_side R a hδ hsmall b 0 p hside
  · let s := compressionDepth b p
    let u := compressionBandDirection hsmall b p
    let z := p.val.val.1
    have hρ := compressionBand_radius hsmall b p p.property
    have hr : 0 < ‖(z : ℂ)‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans hρ
    have hr₁ : ‖(z : ℂ)‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using z.property
    have hs : s = ‖(z : ℂ)‖⁻¹ - 1 := compressionDepth_cap_band hsmall b p p.property hcap
    have hnon : 0 ≤ s := by
      rw [hs]
      exact sub_nonneg.mpr (by simpa only [inv_one] using inv_anti₀ hr hr₁)
    have hc : p.val ∈ TorusCompression.piece false := hcap
    have hrad : (1 + s)⁻¹ • (u : ℂ) = (z : ℂ) := by
      change (1 + s)⁻¹ • (‖(z : ℂ)‖⁻¹ • (z : ℂ)) = (z : ℂ)
      have ht : 1 + s = ‖(z : ℂ)‖⁻¹ := by rw [hs]; ring
      rw [ht, inv_inv, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hangle : roundingAngle b s s = 0 := by simp [roundingAngle]
    have hcapBand : |‖(z : ℂ)‖⁻¹ - 1| ≤ δ := by rw [← hs]; exact p.property
    rw [compressionSphere_cap _ p hc, row3CollaredCompression_rounding_read R a z hwidth hρ hcapBand]
    apply congrArg (row3InwardStripMap Q a)
    apply Subtype.ext
    change inwardRoundingCoords (R.compression a.1 a.2).phase hsmall b (0,p) =
      ((z : ℂ), ((R.compression a.1 a.2).phase : ℂ))
    unfold inwardRoundingCoords
    change ((1 + inwardRoundingProfile δ 0 s)⁻¹ • (u : ℂ),
      (compressionPhase _ (roundingAngle b s (inwardRoundingProfile δ 0 s)) : ℂ)) = _
    rw [inwardRoundingProfile_initial, max_eq_left hnon, hrad, hangle, compressionPhase_zero]

theorem row3InwardRoundingBand_boundary (hwidth : δ ≤ 1 / 7) (b : Bool)
    (t : unitInterval) (p : compressionBand δ b) (hp : δ ≤ |compressionDepth b p|) :
    row3InwardRoundingBand R a hδ hsmall b (t,p) = (row3CollaredCompression R a).sphere p := by
  refine Eq.trans ?_ (row3InwardRoundingBand_initial R a hδ hsmall hwidth b p)
  apply congrArg (row3InwardStripMap Q a)
  apply Subtype.ext
  change inwardRoundingCoords _ hsmall b (t,p) = inwardRoundingCoords _ hsmall b (0,p)
  dsimp only [inwardRoundingCoords]
  rw [inwardRoundingProfile_exterior hδ hp, inwardRoundingProfile_initial]

end Poincare4D.Thm51Rows34
