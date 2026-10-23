import PlumbingCylinderTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualPlumbingMappingCylinder
open Set Metric Topology unitInterval
open GlobalSelfPlumbing
open KinkyPlumbing (closedCrossSet Ambient)

abbrev Cross := closedCrossSet normalRadius portRadius
abbrev CrossBoundary := {p : Cross // normalRadius ≤ ‖p.val.1‖ ∧ normalRadius ≤ ‖p.val.2‖}
abbrev CrossAway := {p : Cross // p.val.1 ≠ 0 ∧ p.val.2 ≠ 0}

theorem cross_norm_bounds (p : Cross) :
    ‖p.val.1‖ ≤ portRadius ∧ ‖p.val.2‖ ≤ portRadius ∧
      min ‖p.val.1‖ ‖p.val.2‖ ≤ normalRadius := by
  rcases p.property with h | h
  · exact ⟨h.1,h.2.trans (by norm_num), (min_le_right _ _).trans h.2⟩
  · exact ⟨h.1.trans (by norm_num),h.2,(min_le_left _ _).trans h.1⟩

theorem boundary_min (p : CrossBoundary) : min ‖p.val.val.1‖ ‖p.val.val.2‖ = normalRadius :=
  le_antisymm (cross_norm_bounds p.val).2.2 (le_min p.property.1 p.property.2)

def radiusForward (s a : ℝ) : ℝ := (2-s)*a - (1-s)/4

def radiusRecover (s a : ℝ) : ℝ := (a+(1-s)/4)/(2-s)

theorem radiusForward_at_inner (s : ℝ) : radiusForward s normalRadius = s*normalRadius := by
  dsimp [radiusForward,normalRadius]
  ring

theorem radiusForward_at_outer (s : ℝ) : radiusForward s portRadius = portRadius := by
  dsimp [radiusForward,portRadius]
  ring

theorem radiusForward_mono {s a b : ℝ} (hs : s ≤ 1) (hab : a ≤ b) :
    radiusForward s a ≤ radiusForward s b := by
  dsimp [radiusForward]
  nlinarith

theorem radiusForward_pos {s a : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (ha : normalRadius ≤ a) : 0 < radiusForward s a := by
  have h := radiusForward_mono hs1 ha
  rw [radiusForward_at_inner] at h
  have : 0 < s*normalRadius := mul_pos hs (by norm_num)
  exact this.trans_le h

theorem radiusForward_le_outer {s a : ℝ} (hs1 : s ≤ 1) (ha : a ≤ portRadius) :
    radiusForward s a ≤ portRadius := by
  simpa only [radiusForward_at_outer] using radiusForward_mono hs1 ha

theorem radiusForward_min {s a b : ℝ} (hs1 : s ≤ 1) :
    min (radiusForward s a) (radiusForward s b) = radiusForward s (min a b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (radiusForward_mono hs1 h)]
  · rw [min_eq_right h,min_eq_right (radiusForward_mono hs1 h)]

theorem radiusRecover_forward {s a : ℝ} (hs1 : s ≤ 1) :
    radiusRecover s (radiusForward s a) = a := by
  have hd : 2-s ≠ 0 := by linarith
  dsimp [radiusRecover,radiusForward]
  field_simp [hd]
  ring

theorem radiusForward_recover {s a : ℝ} (hs1 : s ≤ 1) :
    radiusForward s (radiusRecover s a) = a := by
  have hd : 2-s ≠ 0 := by linarith
  dsimp [radiusRecover,radiusForward]
  field_simp [hd]
  ring

theorem radiusRecover_inner {m : ℝ} (hm : m ≤ normalRadius) :
    radiusRecover (m/normalRadius) m = normalRadius := by
  have hd : 2-m/normalRadius ≠ 0 := by norm_num [normalRadius] at hm ⊢; linarith
  unfold radiusRecover
  apply (div_eq_iff hd).mpr
  norm_num [normalRadius]
  ring

theorem radiusRecover_mono {s a b : ℝ} (hs1 : s ≤ 1) (hab : a ≤ b) :
    radiusRecover s a ≤ radiusRecover s b := by
  unfold radiusRecover
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem radiusRecover_outer {s : ℝ} (hs1 : s ≤ 1) :
    radiusRecover s portRadius = portRadius := by
  calc
    radiusRecover s portRadius = radiusRecover s (radiusForward s portRadius) := by rw [radiusForward_at_outer]
    _ = portRadius := radiusRecover_forward hs1

theorem coefficient_boundary {a b : ℝ} (ha : normalRadius ≤ a) (hb : normalRadius ≤ b)
    (haR : a ≤ portRadius) (hmin : min a b = normalRadius) :
    LocalPlumbingRetraction.coefficient 2 a b = 2*(a-normalRadius)/a := by
  have hap : 0 < a := lt_of_lt_of_le (by norm_num) ha
  rcases le_total a b with hab | hba
  · have har : a = normalRadius := by simpa [min_eq_left hab] using hmin
    rw [LocalPlumbingRetraction.coefficient_eq_zero (by norm_num) hap.le hab,har]
    simp
  · have hbr : b = normalRadius := by simpa [min_eq_right hba] using hmin
    subst b
    unfold LocalPlumbingRetraction.coefficient
    have hnonneg : 0 ≤ 2*(a-normalRadius)/a := div_nonneg (by linarith) hap.le
    have hle : 2*(a-normalRadius)/a ≤ 1 := by
      rw [div_le_iff₀ hap]
      norm_num [portRadius,normalRadius] at haR ⊢
      linarith
    rw [max_eq_right hnonneg,min_eq_right hle]

end Poincare4D.ActualPlumbingMappingCylinder
