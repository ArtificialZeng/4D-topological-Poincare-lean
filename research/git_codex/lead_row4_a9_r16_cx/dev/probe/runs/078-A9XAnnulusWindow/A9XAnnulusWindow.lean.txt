import A9XAnnulusRead
import A9XFoldWindow

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def collarWindow : Set ℂ := (fun z : ℂ => ‖z‖) ⁻¹' Ioo (3 / 4) (16 / 17)

theorem collarWindow_open : IsOpen collarWindow := isOpen_Ioo.preimage continuous_norm

theorem foldSupport_in_collarWindow {p : CylinderSphere} (hp : p ∈ foldAnnulus) :
    (p.val.1 : ℂ) ∈ collarWindow := by
  have hr : (13 : ℝ) / 16 ≤ ‖(p.val.1 : ℂ)‖ ∧ ‖(p.val.1 : ℂ)‖ ≤ 15 / 16 := hp
  exact ⟨by linarith [hr.1],by linarith [hr.2]⟩

private theorem collarWindow_exterior {p : CylinderSphere}
    (h : (p.val.1 : ℂ) ∈ collarWindow) : p ∈ compressionExterior foldWidth := by
  have h₁ : (3 : ℝ) / 4 < sourceRadius p := h.1
  have h₂ : sourceRadius p < (16 : ℝ) / 17 := h.2
  have hr : (1 : ℝ) / 2 < sourceRadius p := by linarith
  have hlo : (17 : ℝ) / 16 ≤ (sourceRadius p)⁻¹ := by
    have hh := inv_anti₀ (by linarith : 0 < sourceRadius p) h₂.le
    norm_num at hh ⊢
    exact hh
  have hhi : (sourceRadius p)⁻¹ ≤ 2 := by
    have hh := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hr.le
    norm_num at hh
    exact hh
  have hne : sourceRadius p ≠ 1 := by linarith
  have hcap := p.property.resolve_left hne
  intro b
  change foldWidth ≤ |(max (sourceRadius p) (1 / 2))⁻¹ - 1 - 2 * compressionHeight b p|
  rw [max_eq_left hr.le]
  rcases compressionHeight_cap b p hcap with hb | hb
  · rw [hb,mul_zero,sub_zero,abs_of_nonneg (by linarith)]
    unfold foldWidth
    linarith
  · rw [hb,mul_one,abs_of_nonpos (by linarith)]
    unfold foldWidth
    linarith

theorem collarWindow_strict (β : S1) {z : ℂ} (hz : z ∈ collarWindow) :
    foldCoordinates β 1 z ∈ strictStrip := by
  have hl : (3 : ℝ) / 4 < ‖z‖ := hz.1
  have hu : ‖z‖ < (16 : ℝ) / 17 := hz.2
  have hn : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have h₁ := foldCoordinates_firstNorm β hn
  have h₂ : ‖(foldCoordinates β 1 z).2‖ = 1 := by
    change ‖(β : ℂ) * (Circle.exp _ : ℂ)‖ = _
    rw [norm_mul,mem_sphere_zero_iff_norm.mp β.property,
      mem_sphere_zero_iff_norm.mp (Circle.exp _).property,one_mul]
  have hR0 : 0 < terminalRadius ‖z‖ := by
    rw [terminalRadius_formula]
    linarith [mul_nonneg (sub_nonneg.mpr (foldBump_le_one ‖z‖)) (abs_nonneg (‖z‖ - 7 / 8))]
  have hR1 : terminalRadius ‖z‖ < 1 := by
    have hm : |‖z‖ - 7 / 8| < 1 / 8 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hh := mul_le_mul_of_nonneg_right (sub_le_self 1 (foldBump_nonneg ‖z‖))
      (abs_nonneg (‖z‖ - 7 / 8))
    rw [one_mul] at hh
    rw [terminalRadius_formula]
    linarith
  exact ⟨h₁.le.trans_lt hR1,h₂.le.trans_lt (by norm_num),
    norm_pos_iff.mp (by rw [h₁]; exact hR0),norm_pos_iff.mp (by rw [h₂]; exact one_pos)⟩

variable {Q : LevelTree}
  (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)

theorem collarWindow_native_eval (b : Bool) {z : ℂ} (hz : z ∈ collarWindow) :
    (foldRepaired R a (capCartesian b z)).val.val =
      strictNativeChart a (foldCoordinates (R.compression a.1 a.2).phase 1 z) := by
  have hr : ‖z‖ < (16 : ℝ) / 17 := hz.2
  have hs : z ∈ capDisk := mem_ball_zero_iff.mpr (by linarith)
  let p := capPoint b ⟨z,hs⟩
  have hpz : (p.val.1 : ℂ) = z := rfl
  have hm := collarWindow_strict (R.compression a.1 a.2).phase hz
  rw [capCartesian_apply b ⟨z,hs⟩,strictNativeChart_apply a ⟨_,hm⟩]
  change (foldTrack R a (1,p)).val.val = (row3InwardStripMap Q a _).val.val
  by_cases hp : p ∈ foldAnnulus
  · rw [foldTrack_annulus R a 1 _ hp]
    rfl
  · have he : p ∈ foldExterior := by
      change ¬ (13 / 16 ≤ sourceRadius p ∧ sourceRadius p ≤ 15 / 16) at hp
      change sourceRadius p ≤ 13 / 16 ∨ 15 / 16 ≤ sourceRadius p
      by_contra! hn
      exact hp ⟨hn.1.le,hn.2.le⟩
    have hc := p.property.resolve_left (show sourceRadius p ≠ 1 by
      change ‖z‖ ≠ 1
      linarith)
    have hh : baseRounded R a p = (row3CollaredCompression R a).cap p.val.1 :=
      (row3InwardRoundingTrack_exterior R a foldWidth_pos foldWidth_le 1
        (collarWindow_exterior (hpz.symm ▸ hz))).trans (compressionSphere_cap _ _ hc)
    have hb : foldBump ‖z‖ = 0 := foldBump_zero he
    have hl : (3 : ℝ) / 4 < ‖z‖ := hz.1
    rw [foldTrack_exterior R a 1 p he,hh,cap_outer_read R a _ (by change (3 : ℝ) / 4 ≤ ‖z‖; linarith)]
    apply congrArg (fun w : row3InwardStrip => (row3InwardStripMap Q a w).val.val)
    apply Subtype.ext
    simp [hpz,foldCoordinates,unfoldRadius,unfoldAngle,foldedRadius,hb]

/-- The literal native read is smooth and rank two across both
support interfaces of the repair as well as the old cutoff. -/
theorem collarWindow_native_regular (b : Bool) {z : ℂ} (hz : z ∈ collarWindow) :
    ContDiffAt ℝ ∞ (foldNativeRead R a b) z ∧
    Function.Injective (fderiv ℝ (foldNativeRead R a b) z) := by
  have he : foldNativeRead R a b =ᶠ[𝓝 z] foldCoordinates (R.compression a.1 a.2).phase 1 := by
    apply Filter.eventuallyEq_of_mem (collarWindow_open.mem_nhds hz)
    intro w hw
    unfold foldNativeRead
    rw [collarWindow_native_eval R a b hw]
    apply (strictNativeChart a).left_inv
    rw [strictNativeChart_source]
    exact collarWindow_strict _ hw
  have hl : (3 : ℝ) / 4 < ‖z‖ := hz.1
  have hn : z ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨(foldCoordinates_smooth _ hn).congr_of_eventuallyEq he,?_⟩
  have hd : fderiv ℝ (foldNativeRead R a b) z =
      fderiv ℝ (foldCoordinates (R.compression a.1 a.2).phase 1) z := he.fderiv_eq
  rw [hd]
  exact foldCoordinates_rank _ hn

end Poincare4D.A9X
