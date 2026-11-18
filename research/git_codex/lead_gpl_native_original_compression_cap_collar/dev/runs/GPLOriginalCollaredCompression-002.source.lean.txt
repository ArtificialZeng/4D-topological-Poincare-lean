import GPLOriginalCapInwardCollar

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.Thm51Rows34
open R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

variable {Q : LevelTree} (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)

def row3CapCollarTrack : C(unitInterval × UnitDisk, Complement Q) :=
  capInwardCollarTrack (R.compression a.1 a.2).cap (row3InwardCapRead R a)
    (row3InwardCapRead_boundary R a)

/-- The two ends use the explicit terminal slice of the boundary-fixed
cap track. Their original mark and the original torus are the same. -/
def row3CollaredCompression : TorusCompression (R.torus a.1 a.2) where
  phase := (R.compression a.1 a.2).phase
  cap := (row3CapCollarTrack R a).comp ⟨fun z => (1,z), continuous_const.prodMk continuous_id⟩
  cap_boundary u := (capInwardCollar_fixed_rim _ _ (row3InwardCapRead_boundary R a) 1 (rim u)
    (mem_sphere_zero_iff_norm.mp u.property)).trans ((R.compression a.1 a.2).cap_boundary u)

theorem row3CollaredCompression_read (z : UnitDisk) (hz : (7 : ℝ) / 8 ≤ ‖(z : ℂ)‖) :
    (row3CollaredCompression R a).cap z = row3InwardCapRead R a
      ⟨z.val, (by norm_num : (0 : ℝ) < 7 / 8).trans_le hz, by
        simpa only [mem_closedBall, dist_zero_right] using z.property⟩ :=
  capInwardCollar_terminal_read _ _ (row3InwardCapRead_boundary R a) z hz

/-- Exact normalized size applicable to the cap-read field of the
rounding construction. This read is of the explicitly homotoped cap. -/
theorem row3CollaredCompression_rounding_read (z : UnitDisk) {δ : ℝ}
    (hδ : δ ≤ 1 / 7) (hρ : (1 : ℝ) / 2 < ‖(z : ℂ)‖)
    (hz : |‖(z : ℂ)‖⁻¹ - 1| ≤ δ) :
    (row3CollaredCompression R a).cap z = row3InwardCapRead R a
      ⟨z.val, (by norm_num : (0 : ℝ) < 1 / 2).trans hρ, by
        simpa only [mem_closedBall, dist_zero_right] using z.property⟩ := by
  have hpos : 0 < ‖(z : ℂ)‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans hρ
  have hinv : ‖(z : ℂ)‖⁻¹ ≤ 8 / 7 := by linarith [(abs_le.mp hz).2]
  have hmul : (1 : ℝ) ≤ (8 / 7) * ‖(z : ℂ)‖ := by
    calc
      (1 : ℝ) = ‖(z : ℂ)‖⁻¹ * ‖(z : ℂ)‖ := (inv_mul_cancel₀ hpos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv hpos.le
  exact row3CollaredCompression_read R a z (by linarith)

private def sphereCollarPatch (b : Bool) : Set (unitInterval × CylinderSphere) :=
  Prod.snd ⁻¹' TorusCompression.piece b

private def sphereCollarPieceMap : ∀ b : Bool, C(sphereCollarPatch b, Complement Q)
  | false => (row3CapCollarTrack R a).comp ⟨fun p => (p.val.1, p.val.2.val.1),
      (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_fst.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val)))⟩
  | true => (R.compression a.1 a.2).sphere.comp
      ⟨fun p => p.val.2, continuous_snd.comp continuous_subtype_val⟩

private theorem sphereCollar_agree (p : unitInterval × CylinderSphere)
    (hc : p ∈ sphereCollarPatch false) (hs : p ∈ sphereCollarPatch true) :
    sphereCollarPieceMap R a false ⟨p,hc⟩ = sphereCollarPieceMap R a true ⟨p,hs⟩ := by
  change row3CapCollarTrack R a (p.1,p.2.val.1) = (R.compression a.1 a.2).sphere p.2
  exact (capInwardCollar_fixed_rim _ _ (row3InwardCapRead_boundary R a)
    p.1 p.2.val.1 hs).trans (compressionSphere_cap _ p.2 hc).symm

private theorem sphereCollar_compatible (b c : Bool) (p : unitInterval × CylinderSphere)
    (hb : p ∈ sphereCollarPatch b) (hc : p ∈ sphereCollarPatch c) :
    sphereCollarPieceMap R a b ⟨p,hb⟩ = sphereCollarPieceMap R a c ⟨p,hc⟩ := by
  cases b <;> cases c
  · rfl
  · exact sphereCollar_agree R a p hb hc
  · exact (sphereCollar_agree R a p hc hb).symm
  · rfl

private theorem sphereCollar_cover : ⋃ b, sphereCollarPatch b = univ := by
  apply eq_univ_of_forall
  intro p
  have h : p.2 ∈ ⋃ b, TorusCompression.piece b := by
    rw [TorusCompression.piece_cover]
    exact mem_univ _
  obtain ⟨b,hb⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨b,hb⟩

private def sphereCollarTrack : C(unitInterval × CylinderSphere, Complement Q) :=
  ContinuousMap.liftClosedCover sphereCollarPatch (sphereCollarPieceMap R a)
    (sphereCollar_compatible R a) sphereCollar_cover
    (fun b => (TorusCompression.isClosed_piece b).preimage continuous_snd) (locallyFinite_of_finite _)

private theorem sphereCollar_at_cap (t : unitInterval) (p : CylinderSphere)
    (hp : p ∈ TorusCompression.piece false) :
    sphereCollarTrack R a (t,p) = row3CapCollarTrack R a (t,p.val.1) :=
  ContinuousMap.liftClosedCover_coe (S := sphereCollarPatch) (i := false) ⟨(t,p),hp⟩

private theorem sphereCollar_at_side (t : unitInterval) (p : CylinderSphere)
    (hp : p ∈ TorusCompression.piece true) :
    sphereCollarTrack R a (t,p) = (R.compression a.1 a.2).sphere p :=
  ContinuousMap.liftClosedCover_coe (S := sphereCollarPatch) (i := true) ⟨(t,p),hp⟩

/-- Actual homotopy of the literal cylinder sphere with the whole
torus side fixed, hence both signed rims fixed. -/
def row3CollaredCompressionHomotopy :
    (R.compression a.1 a.2).sphere.HomotopyRel (row3CollaredCompression R a).sphere
      (TorusCompression.piece true) where
  toHomotopy := {
    toContinuousMap := sphereCollarTrack R a
    map_zero_left := fun p => by
      rcases p.property with hs | hc
      · exact sphereCollar_at_side R a 0 p hs
      · exact (sphereCollar_at_cap R a 0 p hc).trans
          ((capInwardCollar_initial _ _ (row3InwardCapRead_boundary R a) p.val.1).trans
            (compressionSphere_cap _ p hc).symm)
    map_one_left := fun p => by
      rcases p.property with hs | hc
      · exact (sphereCollar_at_side R a 1 p hs).trans
          ((compressionSphere_side (R.compression a.1 a.2) p hs).trans
            (compressionSphere_side (row3CollaredCompression R a) p hs).symm)
      · exact (sphereCollar_at_cap R a 1 p hc).trans
          (compressionSphere_cap (row3CollaredCompression R a) p hc).symm }
  prop' t p hp := sphereCollar_at_side R a t p hp

/-- The new cap can replace the frozen cap in the A9 homotopy field. -/
theorem row3Collared_from_compression :
    (R.compression a.1 a.2).sphere.Homotopic (row3CollaredCompression R a).sphere :=
  ⟨(row3CollaredCompressionHomotopy R a).toHomotopy⟩

/-- If a two-sided chart is later supplied for the collared cap, compose
the two exact relative homotopies from the frozen Row3 map. -/
theorem row3CollaredRounded_from_compression {δ : ℝ}
    (T : CompressionNormalTube (row3CollaredCompression R a) δ) :
    (R.compression a.1 a.2).sphere.Homotopic
      (roundedCompression T : C(CylinderSphere, Complement Q)) :=
  (row3Collared_from_compression R a).trans ⟨(compressionRoundedHomotopy T).toHomotopy⟩

end Poincare4D.Thm51Rows34
