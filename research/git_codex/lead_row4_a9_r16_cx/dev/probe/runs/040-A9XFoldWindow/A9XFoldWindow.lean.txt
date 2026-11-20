import A9XFoldHomotopy
import A9XNativeChart
import A9XCapChart
import A9XCartesianModel

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def foldWindow : Set ℂ := (fun z : ℂ => ‖z‖) ⁻¹' Ioo (27 / 32) (29 / 32)

theorem foldWindow_open : IsOpen foldWindow := isOpen_Ioo.preimage continuous_norm

theorem foldWindow_center : (7 / 8 : ℂ) ∈ foldWindow := by
  change ‖(7 / 8 : ℂ)‖ ∈ Ioo (27 / 32 : ℝ) (29 / 32)
  norm_num [norm_div]

private theorem foldWindow_norm {z : ℂ} (h : z ∈ foldWindow) :
    ‖z‖ ∈ Icc (13 / 16 : ℝ) (15 / 16) :=
  ⟨by linarith [h.1],by linarith [h.2]⟩

theorem foldWindow_source {z : ℂ} (h : z ∈ foldWindow) (b : Bool) :
    z ∈ (capCartesian b).source := by
  rw [capCartesian_source]
  exact mem_ball_zero_iff.mpr (by linarith [h.2])

theorem foldCoordinates_at_window (β : S1) {z : ℂ} (h : z ∈ foldWindow) :
    foldCoordinates β 1 z = capModel β z := by
  have hb := foldBump_one h.1.le h.2.le
  have hOne : ((1 : unitInterval) : ℝ) = 1 := rfl
  simp only [foldCoordinates, capModel, capScale, capPhase, unfoldRadius, unfoldAngle,
    hOne, hb, one_mul, sub_self, zero_mul, zero_add, smul_smul]

theorem capModel_mem (β : S1) {z : ℂ} (h : z ∈ foldWindow) : capModel β z ∈ strictStrip := by
  have hr := foldWindow_norm h
  have hpos : 0 < ‖z‖ := (by norm_num : (0 : ℝ) < 13 / 16).trans_le hr.1
  rw [← foldCoordinates_at_window β h]
  have hm := foldCoordinates_mem β 1 z hr
  have hn := foldCoordinates_norm (norm_pos_iff.mp hpos) β 1 hr
  have hb := (unfoldRadius_bounds unitInterval.one_mem hr).2
  exact ⟨hn.1.le.trans_lt (hb.trans_lt (by norm_num)), hn.2.le.trans_lt (by norm_num), hm.2.2⟩

variable {Q : LevelTree}
  (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)

/-- The literal repaired cap, read in the strict arm of the original handle. -/
theorem foldWindow_native_eval (b : Bool) {z : ℂ} (hz : z ∈ foldWindow) :
    (foldRepaired R a (capCartesian b z)).val.val =
      strictNativeChart a (capModel (R.compression a.1 a.2).phase z) := by
  have hs : z ∈ capDisk := mem_ball_zero_iff.mpr (by linarith [hz.2])
  have hp : capPoint b ⟨z,hs⟩ ∈ foldAnnulus := foldWindow_norm hz
  have hw := capModel_mem (R.compression a.1 a.2).phase hz
  rw [capCartesian_apply b ⟨z,hs⟩]
  change (foldTrack R a (1,capPoint b ⟨z,hs⟩)).val.val = _
  rw [foldTrack_annulus R a 1 _ hp, strictNativeChart_apply a ⟨_,hw⟩]
  change (row3InwardStripMap Q a _).val.val = (row3InwardStripMap Q a _).val.val
  apply congrArg (fun w : row3InwardStrip => (row3InwardStripMap Q a w).val.val)
  exact Subtype.ext (foldCoordinates_at_window _ hz)

def foldNativeRead (b : Bool) (z : ℂ) : FourSpace :=
  (strictNativeChart a).symm (foldRepaired R a (capCartesian b z)).val.val

theorem foldNativeRead_eq (b : Bool) {z : ℂ} (hz : z ∈ foldWindow) :
    foldNativeRead R a b z = capModel (R.compression a.1 a.2).phase z := by
  unfold foldNativeRead
  rw [foldWindow_native_eval R a b hz]
  apply (strictNativeChart a).left_inv
  rw [strictNativeChart_source]
  exact capModel_mem _ hz

/-- In the actual marked source and strict native target charts, each cap is
smooth of rank two on the whole open annulus crossing the old cutoff. -/
theorem foldNativeRead_regular (b : Bool) {z : ℂ} (hz : z ∈ foldWindow) :
    ContDiffAt ℝ ∞ (foldNativeRead R a b) z ∧
      Function.Injective (fderiv ℝ (foldNativeRead R a b) z) := by
  have he : foldNativeRead R a b =ᶠ[𝓝 z] capModel (R.compression a.1 a.2).phase :=
    Filter.eventuallyEq_of_mem (foldWindow_open.mem_nhds hz) (fun _ hv => foldNativeRead_eq R a b hv)
  have hn : z ≠ 0 := norm_pos_iff.mp (by linarith [hz.1])
  refine ⟨(capModel_smooth _ hn).congr_of_eventuallyEq he, ?_⟩
  have hd : fderiv ℝ (foldNativeRead R a b) z =
      fderiv ℝ (capModel (R.compression a.1 a.2).phase) z := he.fderiv_eq
  rw [hd]
  exact capModel_rank _ hn

theorem foldWindow_native_target (b : Bool) {z : ℂ} (hz : z ∈ foldWindow) :
    (foldRepaired R a (capCartesian b z)).val.val ∈ (strictNativeChart a).target := by
  rw [foldWindow_native_eval R a b hz]
  apply (strictNativeChart a).map_source
  rw [strictNativeChart_source]
  exact capModel_mem _ hz

end Poincare4D.A9X
