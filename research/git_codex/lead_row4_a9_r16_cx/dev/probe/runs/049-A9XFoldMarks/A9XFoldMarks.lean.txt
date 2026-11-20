import A9XFoldHomotopy

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

variable {Q : LevelTree}
  (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)

/-- The additional fold homotopy keeps every point on the old cutoff
circle at the same point of the original inward strip. -/
theorem foldTrack_fixedCutoff (t : unitInterval) {p : CylinderSphere}
    (hp : sourceRadius p = 7 / 8) : foldTrack R a (t,p) = baseRounded R a p := by
  have hr : ‖(p.val.1 : ℂ)‖ = (7 : ℝ) / 8 := hp
  have hx : p ∈ foldAnnulus := by
    change sourceRadius p ∈ Icc _ _
    rw [hp]
    norm_num
  have hR (s : unitInterval) : unfoldRadius s (7 / 8) = 7 / 8 := by
    unfold unfoldRadius foldedRadius
    norm_num
    ring
  have hA (s : unitInterval) : unfoldAngle s (7 / 8) = 0 := by
    simp [unfoldAngle]
  have he : foldCoordinates (R.compression a.1 a.2).phase t (p.val.1 : ℂ) =
      foldCoordinates (R.compression a.1 a.2).phase 0 (p.val.1 : ℂ) := by
    unfold foldCoordinates
    rw [hr,hR t,hR 0,hA t,hA 0]
  rw [← foldTrack_initial R a p, foldTrack_annulus R a t p hx, foldTrack_annulus R a 0 p hx]
  exact congrArg (row3InwardStripMap Q a) (Subtype.ext he)

theorem foldRepaired_fixedSide {p : CylinderSphere} (hp : p ∈ TorusCompression.piece true) :
    foldRepaired R a p = (R.compression a.1 a.2).sphere p := by
  exact ((foldFromOriginal R a).map_one_left p).symm.trans ((foldFromOriginal R a).prop' 1 p hp)

end Poincare4D.A9X
