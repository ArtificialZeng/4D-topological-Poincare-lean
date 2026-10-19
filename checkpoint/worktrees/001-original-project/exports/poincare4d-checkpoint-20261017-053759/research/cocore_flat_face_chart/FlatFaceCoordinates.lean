import Poincare4D.CocoreLateralSphere

/-! Explicit coordinates on the positive-height half of the complete
co-core boundary. The entire upper face, including its corner circle,
is the literal image of a closed complex disk. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CocoreFlatFaceChart
open Set Metric Topology
open GlobalSelfPlumbing ActualParentKirbyBridge

/-- Radial corner coordinate; no choice of a boundary chart is used. -/
def gauge (δ : ℝ) (z : Plane) : ℝ := max 1 (‖z‖ / δ)

theorem one_le_gauge (δ : ℝ) (z : Plane) : 1 ≤ gauge δ z := le_max_left _ _

theorem gauge_pos (δ : ℝ) (z : Plane) : 0 < gauge δ z :=
  lt_of_lt_of_le zero_lt_one (one_le_gauge δ z)

theorem continuous_gauge (δ : ℝ) : Continuous (gauge δ) := by
  unfold gauge
  fun_prop

theorem gauge_eq_one {δ : ℝ} (hδ : 0 < δ) {z : Plane} (hz : ‖z‖ ≤ δ) :
    gauge δ z = 1 := by
  exact max_eq_left ((div_le_one hδ).mpr hz)

theorem norm_le_mul_gauge {δ : ℝ} (hδ : 0 < δ) (z : Plane) :
    ‖z‖ ≤ δ * gauge δ z := by
  have h : ‖z‖ / δ ≤ gauge δ z := le_max_right _ _
  nlinarith [(div_le_iff₀ hδ).mp h]

def height (δ : ℝ) (z : Plane) : ℝ := 3 / gauge δ z

def normal (δ : ℝ) (z : Plane) : Plane :=
  (normalRadius / δ / gauge δ z) • z

theorem height_pos (δ : ℝ) (z : Plane) : 0 < height δ z :=
  div_pos (by norm_num) (gauge_pos δ z)

theorem height_le (δ : ℝ) (z : Plane) : height δ z ≤ 3 := by
  exact (div_le_iff₀ (gauge_pos δ z)).mpr (by nlinarith [one_le_gauge δ z])

theorem continuous_height (δ : ℝ) : Continuous (height δ) := by
  exact continuous_const.div (continuous_gauge δ) (fun z => ne_of_gt (gauge_pos δ z))

theorem continuous_normal (δ : ℝ) : Continuous (normal δ) := by
  exact (continuous_const.div (continuous_gauge δ)
    (fun z => ne_of_gt (gauge_pos δ z))).smul continuous_id

theorem norm_normal {δ : ℝ} (hδ : 0 < δ) (z : Plane) :
    ‖normal δ z‖ = normalRadius * ‖z‖ / (δ * gauge δ z) := by
  rw [normal, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (div_pos (by norm_num : 0 < normalRadius) hδ) (gauge_pos δ z))]
  ring

theorem norm_normal_le {δ : ℝ} (hδ : 0 < δ) (z : Plane) :
    ‖normal δ z‖ ≤ normalRadius := by
  rw [norm_normal hδ]
  apply (div_le_iff₀ (mul_pos hδ (gauge_pos δ z))).mpr
  exact mul_le_mul_of_nonneg_left (norm_le_mul_gauge hδ z) (by norm_num)

theorem height_or_normal {δ : ℝ} (hδ : 0 < δ) (z : Plane) :
    height δ z = 3 ∨ ‖normal δ z‖ = normalRadius := by
  by_cases hz : ‖z‖ ≤ δ
  · left
    simp [height, gauge_eq_one hδ hz]
  · right
    have hg : gauge δ z = ‖z‖ / δ :=
      max_eq_right ((one_le_div hδ).mpr (le_of_not_ge hz))
    rw [norm_normal hδ, hg]
    have hz0 : ‖z‖ ≠ 0 := ne_of_gt (lt_trans hδ (lt_of_not_ge hz))
    field_simp

/-- An actual point of the complete product boundary, with the face/corner
membership proved from the explicit coordinates. -/
def boundaryPoint {δ : ℝ} (hδ : 0 < δ) (z : Plane) : CocoreBall.boundarySet :=
  ⟨(⟨height δ z, ⟨by linarith [height_pos δ z], height_le δ z⟩⟩,
      ⟨normal δ z, mem_closedBall_zero_iff.mpr (norm_normal_le hδ z)⟩),
    by
      rcases height_or_normal hδ z with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)⟩

@[simp] theorem boundaryPoint_height {δ : ℝ} (hδ : 0 < δ) (z : Plane) :
    ((boundaryPoint hδ z).val.1 : ℝ) = height δ z := rfl

@[simp] theorem boundaryPoint_normal {δ : ℝ} (hδ : 0 < δ) (z : Plane) :
    ((boundaryPoint hδ z).val.2 : Plane) = normal δ z := rfl

theorem continuous_boundaryPoint {δ : ℝ} (hδ : 0 < δ) :
    Continuous (boundaryPoint hδ) := by
  apply Continuous.subtype_mk
  exact ((continuous_height δ).subtype_mk _).prodMk ((continuous_normal δ).subtype_mk _)

/-- This is open in the *whole* co-core boundary, not just a face interior. -/
def upper : Set CocoreBall.boundarySet := {p | 0 < (p.val.1 : ℝ)}

theorem isOpen_upper : IsOpen upper := by
  exact isOpen_Ioi.preimage (show Continuous (fun p : CocoreBall.boundarySet =>
    (p.val.1 : ℝ)) by fun_prop)

def inverse (δ : ℝ) (p : upper) : Plane :=
  (δ / normalRadius * (3 / (p.val.val.1 : ℝ))) • (p.val.val.2 : Plane)

theorem continuous_inverse (δ : ℝ) : Continuous (inverse δ) := by
  have hc : Continuous (fun p : upper =>
      δ / normalRadius * (3 / (p.val.val.1 : ℝ))) := by
    apply Continuous.mul continuous_const
    exact continuous_const.div (by fun_prop) (fun p => ne_of_gt p.property)
  have hn : Continuous (fun p : upper => (p.val.val.2 : Plane)) := by fun_prop
  exact hc.smul hn

theorem inverse_norm {δ : ℝ} (hδ : 0 < δ) (p : upper) :
    ‖inverse δ p‖ = δ / normalRadius * (3 / (p.val.val.1 : ℝ)) *
      ‖(p.val.val.2 : Plane)‖ := by
  rw [inverse, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (div_pos hδ (by norm_num : 0 < normalRadius))
      (div_pos (by norm_num) p.property))]

theorem gauge_inverse {δ : ℝ} (hδ : 0 < δ) (p : upper) :
    gauge δ (inverse δ p) = 3 / (p.val.val.1 : ℝ) := by
  have hy : 0 < (p.val.val.1 : ℝ) := p.property
  have hyle : (p.val.val.1 : ℝ) ≤ 3 := p.val.val.1.property.2
  have hn : ‖(p.val.val.2 : Plane)‖ ≤ normalRadius :=
    mem_closedBall_zero_iff.mp p.val.val.2.property
  have hp := p.val.property
  change (p.val.val.1 : ℝ) = -3 ∨ (p.val.val.1 : ℝ) = 3 ∨
    ‖(p.val.val.2 : Plane)‖ = normalRadius at hp
  rcases hp with hyneg | hytop | hnedge
  · linarith
  · have hz : ‖inverse δ p‖ ≤ δ := by
      rw [inverse_norm hδ, hytop]
      norm_num
      have h := mul_le_mul_of_nonneg_left hn (le_of_lt (div_pos hδ
        (by norm_num : 0 < normalRadius)))
      norm_num [normalRadius] at h ⊢
      nlinarith
    rw [gauge_eq_one hδ hz, hytop]
    norm_num
  · rw [gauge, inverse_norm hδ, hnedge]
    have he : δ / normalRadius * (3 / (p.val.val.1 : ℝ)) * normalRadius / δ =
        3 / (p.val.val.1 : ℝ) := by field_simp
    rw [he]
    exact max_eq_right ((le_div_iff₀ hy).mpr (by linarith))

/-- Genuine full-plane coordinates on the positive-height half-boundary. -/
def coordinates {δ : ℝ} (hδ : 0 < δ) : Plane ≃ₜ upper where
  toFun z := ⟨boundaryPoint hδ z, height_pos δ z⟩
  invFun := inverse δ
  left_inv z := by
    change (δ / normalRadius * (3 / (3 / gauge δ z))) •
      ((normalRadius / δ / gauge δ z) • z) = z
    rw [smul_smul]
    have he : δ / normalRadius * (3 / (3 / gauge δ z)) *
        (normalRadius / δ / gauge δ z) = 1 := by
      have hg := ne_of_gt (gauge_pos δ z)
      have hd := ne_of_gt hδ
      norm_num [normalRadius] at *
      field_simp
    rw [he, one_smul]
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change height δ (inverse δ p) = _
      rw [height, gauge_inverse hδ]
      have hy := ne_of_gt (show 0 < (p.val.val.1 : ℝ) from p.property)
      field_simp
    · apply Subtype.ext
      change normal δ (inverse δ p) = _
      rw [normal, gauge_inverse hδ, inverse, smul_smul]
      have he : normalRadius / δ / (3 / (p.val.val.1 : ℝ)) *
          (δ / normalRadius * (3 / (p.val.val.1 : ℝ))) = 1 := by
        have hd := ne_of_gt hδ
        have hy := ne_of_gt (show 0 < (p.val.val.1 : ℝ) from p.property)
        norm_num [normalRadius] at *
        field_simp
      rw [he, one_smul]
  continuous_toFun := (continuous_boundaryPoint hδ).subtype_mk _
  continuous_invFun := continuous_inverse δ

@[simp] theorem coordinates_apply {δ : ℝ} (hδ : 0 < δ) (z : Plane) :
    (coordinates hδ z).val = boundaryPoint hδ z := rfl

theorem isOpenEmbedding_boundaryPoint {δ : ℝ} (hδ : 0 < δ) :
    IsOpenEmbedding (boundaryPoint hδ) :=
  isOpen_upper.isOpenEmbedding_subtypeVal.comp (coordinates hδ).isOpenEmbedding

/-- Literal whole upper-face parameterization, including its corner circle. -/
def upperFace {δ : ℝ} (hδ : 0 < δ) (w : closedBall (0 : Plane) δ) :
    CocoreBall.boundarySet :=
  ⟨(⟨3, by norm_num⟩, ⟨(normalRadius / δ) • (w : Plane), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (by norm_num : 0 < normalRadius) hδ)]
      apply (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.property)
        (le_of_lt (div_pos (by norm_num : 0 < normalRadius) hδ))).trans_eq
      field_simp⟩), Or.inr (Or.inl rfl)⟩

theorem boundaryPoint_closedDisk {δ : ℝ} (hδ : 0 < δ)
    (w : closedBall (0 : Plane) δ) : boundaryPoint hδ w = upperFace hδ w := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change height δ (w : Plane) = 3
    simp [height, gauge_eq_one hδ (mem_closedBall_zero_iff.mp w.property)]
  · apply Subtype.ext
    change normal δ (w : Plane) = (normalRadius / δ) • (w : Plane)
    simp [normal, gauge_eq_one hδ (mem_closedBall_zero_iff.mp w.property)]

/-- Whole chart preimage of the marked upper face, with unchanged disk parameters. -/
theorem boundaryPoint_mem_range_upperFace_iff {δ : ℝ} (hδ : 0 < δ) (z : Plane) :
    boundaryPoint hδ z ∈ range (upperFace hδ) ↔ z ∈ closedBall (0 : Plane) δ := by
  constructor
  · rintro ⟨w, hw⟩
    have he : boundaryPoint hδ (w : Plane) = boundaryPoint hδ z :=
      (boundaryPoint_closedDisk hδ w).trans hw
    exact (isOpenEmbedding_boundaryPoint hδ).injective he ▸ w.property
  · intro hz
    exact ⟨⟨z, hz⟩, (boundaryPoint_closedDisk hδ ⟨z, hz⟩).symm⟩

/-- The closed disk parameterization covers the *entire* upper face. -/
theorem range_upperFace {δ : ℝ} (hδ : 0 < δ) :
    range (upperFace hδ) = {p : CocoreBall.boundarySet | (p.val.1 : ℝ) = 3} := by
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    rfl
  · intro hp
    let q : upper := ⟨p, by change 0 < (p.val.1 : ℝ); rw [hp]; norm_num⟩
    have hz : ‖inverse δ q‖ ≤ δ := by
      rw [inverse_norm hδ]
      change δ / normalRadius * (3 / (p.val.1 : ℝ)) * ‖(p.val.2 : Plane)‖ ≤ δ
      rw [hp]
      norm_num
      have hn := mem_closedBall_zero_iff.mp p.val.2.property
      have h := mul_le_mul_of_nonneg_left hn (le_of_lt (div_pos hδ
        (by norm_num : 0 < normalRadius)))
      norm_num [normalRadius] at h ⊢
      nlinarith
    refine ⟨⟨inverse δ q, mem_closedBall_zero_iff.mpr hz⟩, ?_⟩
    rw [← boundaryPoint_closedDisk]
    exact congrArg (fun a : upper => a.val) ((coordinates hδ).apply_symm_apply q)

end Poincare4D.CocoreFlatFaceChart
