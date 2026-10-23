import OutsideCylinderTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOutsideNormalCylinder
open Set Metric Topology unitInterval GlobalSelfPlumbing

lemma radius_pos : 0 < normalRadius := by norm_num [normalRadius]
lemma normal_ne_zero {n : ℕ} (b : BoundaryOutside n) : (b.val.2 : Plane) ≠ 0 := by
  intro h
  have hb := b.property
  change ‖(b.val.2 : Plane)‖ = normalRadius at hb
  rw [h, norm_zero] at hb
  exact (ne_of_gt radius_pos) hb.symm

/-- Original backwards normal contraction at positive time. -/
def forward (n : ℕ) (p : BoundaryOutside n × PositiveTime) : AwayOutside n :=
  ⟨FiniteKinkRetraction.outsideHomotopy n (unitInterval.symm (unitTime p.2), p.1.val), by
    change (1 - (1 - (p.2 : ℝ))) • (p.1.val.2 : Plane) ≠ 0
    rw [sub_sub_cancel]
    exact smul_ne_zero (ne_of_gt p.2.property.1) (normal_ne_zero p.1)⟩

@[simp] theorem forward_base (n : ℕ) (b : BoundaryOutside n) (t : PositiveTime) :
    (forward n (b,t)).val.1 = b.val.1 := rfl
@[simp] theorem forward_normal (n : ℕ) (b : BoundaryOutside n) (t : PositiveTime) :
    ((forward n (b,t)).val.2 : Plane) = (t : ℝ) • (b.val.2 : Plane) := by
  change (1 - (1 - (t : ℝ))) • _ = _
  rw [sub_sub_cancel]

lemma away_norm_pos {n : ℕ} (x : AwayOutside n) : 0 < ‖(x.val.2 : Plane)‖ :=
  norm_pos_iff.mpr x.property

def normalizedVector {n : ℕ} (x : AwayOutside n) : Plane :=
  (normalRadius / ‖(x.val.2 : Plane)‖) • (x.val.2 : Plane)
lemma normalizedVector_norm {n : ℕ} (x : AwayOutside n) :
    ‖normalizedVector x‖ = normalRadius := by
  rw [normalizedVector, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos radius_pos (away_norm_pos x))]
  exact div_mul_cancel₀ normalRadius (ne_of_gt (away_norm_pos x))

def inverseBoundary {n : ℕ} (x : AwayOutside n) : BoundaryOutside n :=
  ⟨(x.val.1, ⟨normalizedVector x, mem_closedBall_zero_iff.mpr
    (normalizedVector_norm x).le⟩), normalizedVector_norm x⟩
def inverseTime {n : ℕ} (x : AwayOutside n) : PositiveTime :=
  ⟨‖(x.val.2 : Plane)‖ / normalRadius,
    div_pos (away_norm_pos x) radius_pos,
    (div_le_one radius_pos).mpr (mem_closedBall_zero_iff.mp x.val.2.property)⟩
def inverse (n : ℕ) (x : AwayOutside n) : BoundaryOutside n × PositiveTime :=
  (inverseBoundary x, inverseTime x)

lemma inverse_forward (n : ℕ) (p : BoundaryOutside n × PositiveTime) :
    inverse n (forward n p) = p := by
  rcases p with ⟨b,t⟩
  have hr := ne_of_gt radius_pos
  have ht := ne_of_gt t.property.1
  have hn : ‖((forward n (b,t)).val.2 : Plane)‖ = (t : ℝ) * normalRadius := by
    rw [forward_normal, norm_smul, Real.norm_eq_abs, abs_of_pos t.property.1]
    rw [show ‖(b.val.2 : Plane)‖ = normalRadius from b.property]
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change normalizedVector (forward n (b,t)) = (b.val.2 : Plane)
      rw [normalizedVector, hn, forward_normal, smul_smul]
      have hc : normalRadius / ((t : ℝ) * normalRadius) * (t : ℝ) = 1 := by
        field_simp
      rw [hc, one_smul]
  · apply Subtype.ext
    change ‖((forward n (b,t)).val.2 : Plane)‖ / normalRadius = (t : ℝ)
    rw [hn, mul_div_cancel_right₀ _ hr]

lemma forward_inverse (n : ℕ) (x : AwayOutside n) :
    forward n (inverse n x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change ((forward n (inverseBoundary x, inverseTime x)).val.2 : Plane) = (x.val.2 : Plane)
    rw [forward_normal]
    change (‖(x.val.2 : Plane)‖ / normalRadius) •
      ((normalRadius / ‖(x.val.2 : Plane)‖) • (x.val.2 : Plane)) = (x.val.2 : Plane)
    rw [smul_smul]
    have hr := ne_of_gt radius_pos
    have hn := ne_of_gt (away_norm_pos x)
    have hc : (‖(x.val.2 : Plane)‖ / normalRadius) *
        (normalRadius / ‖(x.val.2 : Plane)‖) = 1 := by field_simp
    rw [hc, one_smul]

lemma continuous_forward (n : ℕ) : Continuous (forward n) := by
  apply Continuous.subtype_mk
  exact (FiniteKinkRetraction.continuous_outsideHomotopy n).comp
    (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).subtype_mk _).prodMk
      (continuous_subtype_val.comp continuous_fst))

lemma continuous_normalizedVector (n : ℕ) :
    Continuous (normalizedVector (n:=n)) := by
  have hc : Continuous (fun x : AwayOutside n => (x.val.2 : Plane)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  exact (continuous_const.div hc.norm (fun x => ne_of_gt (away_norm_pos x))).smul hc
lemma continuous_inverse (n : ℕ) : Continuous (inverse n) := by
  have hc : Continuous (fun x : AwayOutside n => (x.val.2 : Plane)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hb : Continuous (inverseBoundary (n:=n)) :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_normalizedVector n).subtype_mk _)).subtype_mk _
  have ht : Continuous (inverseTime (n:=n)) :=
    ((hc.norm.div_const normalRadius).subtype_mk _)
  exact hb.prodMk ht

def outsideCylinder (n : ℕ) : (BoundaryOutside n × PositiveTime) ≃ₜ AwayOutside n where
  toFun := forward n
  invFun := inverse n
  left_inv := inverse_forward n
  right_inv := forward_inverse n
  continuous_toFun := continuous_forward n
  continuous_invFun := continuous_inverse n

theorem originalOutsideNormalCylinderTarget_holds : originalOutsideNormalCylinderTarget := by
  intro n
  exact ⟨outsideCylinder n, fun _ _ => rfl⟩

end Poincare4D.ActualOutsideNormalCylinder
