import CylSGauge

noncomputable section
namespace Poincare4D.Thm51Rows34

/-- Centre the solid cylinder at `(0,1/2)`. -/
def CylScenter (p : UnitDisk × unitInterval) : CylSVec :=
  WithLp.toLp 2 ![(p.1 : ℂ).re, (p.1 : ℂ).im, (p.2 : ℝ) - 1/2]

def CylSv (p : CylinderSphere) : CylSVec := CylScenter p.val

lemma CylScenter_N (p : UnitDisk × unitInterval) :
    CylSN (CylScenter p) = max ‖(p.1 : ℂ)‖ (2 * |(p.2 : ℝ) - 1/2|) := by
  rw [CylSN_eq]
  rfl

lemma CylS_height_le (t : unitInterval) : 2 * |(t : ℝ) - 1/2| ≤ 1 := by
  have h := abs_le.mpr (show -(1/2 : ℝ) ≤ (t : ℝ) - 1/2 ∧
    (t : ℝ) - 1/2 ≤ 1/2 by constructor <;>
      linarith [unitInterval.nonneg t, unitInterval.le_one t])
  linarith

lemma CylS_height_eq (t : unitInterval) :
    2 * |(t : ℝ) - 1/2| = 1 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    rcases le_total ((t : ℝ) - 1/2) 0 with hh | hh
    · rw [abs_of_nonpos hh] at h
      left; apply Subtype.ext; change (t : ℝ) = 0; linarith
    · rw [abs_of_nonneg hh] at h
      right; apply Subtype.ext; change (t : ℝ) = 1; linarith
  · rintro (rfl | rfl) <;> norm_num

lemma CylS_boundary_iff (p : UnitDisk × unitInterval) :
    p ∈ cylinderSphere ↔ CylSN (CylScenter p) = 1 := by
  have hz : ‖(p.1 : ℂ)‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using p.1.property
  have ht := CylS_height_le p.2
  rw [CylScenter_N]
  change (‖(p.1 : ℂ)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1) ↔ _
  rw [← CylS_height_eq]
  constructor
  · rintro (h | h)
    · rw [h, max_eq_left ht]
    · rw [h, max_eq_right hz]
  · intro h
    rcases le_total ‖(p.1 : ℂ)‖ (2 * |(p.2 : ℝ) - 1/2|) with hh | hh
    · right; rwa [max_eq_right hh] at h
    · left; rwa [max_eq_left hh] at h

lemma CylSv_N (p : CylinderSphere) : CylSN (CylSv p) = 1 :=
  (CylS_boundary_iff p.val).mp p.property

lemma CylSv_ne_zero (p : CylinderSphere) : CylSv p ≠ 0 := by
  intro h
  have := (CylSN_eq_zero_iff (CylSv p)).mpr h
  rw [CylSv_N] at this
  norm_num at this

lemma CylScenter_injective : Function.Injective CylScenter := by
  intro p q h
  have h0 := congrArg (fun u : CylSVec => u 0) h
  have h1 := congrArg (fun u : CylSVec => u 1) h
  have h2 := congrArg (fun u : CylSVec => u 2) h
  apply Prod.ext
  · apply Subtype.ext
    exact Complex.ext h0 h1
  · apply Subtype.ext
    change (p.2 : ℝ) - 1/2 = (q.2 : ℝ) - 1/2 at h2
    linarith

/-- Recover a cylinder point from a vector on the gauge unit surface. -/
def CylSbody (u : CylSVec) (h : CylSN u = 1) : UnitDisk × unitInterval := by
  have hz : ‖CylSComplex u‖ ≤ 1 := by
    rw [← h, CylSN_eq]; exact le_max_left _ _
  have ht : 2 * |u 2| ≤ 1 := by
    rw [← h, CylSN_eq]; exact le_max_right _ _
  exact (⟨CylSComplex u, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz⟩,
    ⟨u 2 + 1/2, by constructor <;> linarith [le_abs_self (u 2), neg_le_abs (u 2)]⟩)

lemma CylScenter_body (u : CylSVec) (h : CylSN u = 1) :
    CylScenter (CylSbody u h) = u := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [CylScenter, CylSbody, CylSComplex]

def CylSfrom (u : CylSVec) (h : CylSN u = 1) : CylinderSphere :=
  ⟨CylSbody u h, (CylS_boundary_iff _).mpr (by rw [CylScenter_body]; exact h)⟩

lemma CylSv_from (u : CylSVec) (h : CylSN u = 1) :
    CylSv (CylSfrom u h) = u := CylScenter_body u h

lemma CylSv_injective : Function.Injective CylSv := by
  intro p q h
  exact Subtype.ext (CylScenter_injective h)

lemma CylS_continuous_center : Continuous CylScenter := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
  · exact Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
  · exact (continuous_subtype_val.comp continuous_snd).sub continuous_const

lemma CylS_continuous_v : Continuous CylSv :=
  CylS_continuous_center.comp continuous_subtype_val

end Poincare4D.Thm51Rows34
