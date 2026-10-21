import ActualQuarterRayCoordinates

/-! A genuine rectangle model of the original quarter lift. The forward map
uses L1 angular ratio and radial interpolation, avoiding a choice of argument. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualQuarterLiftRectangle
open Complex Set Metric Topology
open Poincare4D.ActualPuncturedTorusQuadrant

abbrev Square := J × J

def radial (u v : ℝ) : ℝ := lower u + v * (upper u - lower u)

theorem radial_bounds (u : ℝ) (v : J) : lower u ≤ radial u v ∧ radial u v ≤ upper u := by
  have hp := lower_lt_upper u
  dsimp [radial]
  constructor <;> nlinarith [v.property.1, v.property.2]

theorem radial_pos (u : ℝ) (v : J) : 0 < radial u v :=
  (lower_pos u).trans_le (radial_bounds u v).1

def squareMap : C(Square, quarterLift) where
  toFun q := ⟨rayPoint q.1.val (radial q.1.val q.2.val),
    rayPoint_mem _ _ q.1.property (radial_bounds q.1.val q.2)⟩
  continuous_toFun := by
    have hu : Continuous (fun q : Square => q.1.val) := continuous_subtype_val.comp continuous_fst
    have hv : Continuous (fun q : Square => q.2.val) := continuous_subtype_val.comp continuous_snd
    have hl := continuous_lower.comp hu
    have hh := continuous_upper.comp hu
    have hr : Continuous (fun q : Square => radial q.1.val q.2.val) := by
      unfold radial; fun_prop
    have hd := continuous_direction.comp hu
    apply Continuous.subtype_mk
    change Continuous (fun q : Square => ((radial q.1.val q.2.val : ℝ) : ℂ) * direction q.1.val)
    fun_prop

theorem squareMap_injective : Function.Injective squareMap := by
  intro p q h
  have he := congrArg Subtype.val h
  have hu := congrArg coordinate he
  change coordinate (rayPoint p.1.val (radial p.1.val p.2.val)) =
    coordinate (rayPoint q.1.val (radial q.1.val q.2.val)) at hu
  rw [coordinate_rayPoint _ _ (radial_pos _ p.2), coordinate_rayPoint _ _ (radial_pos _ q.2)] at hu
  have ht := congrArg mass he
  change mass (rayPoint p.1.val (radial p.1.val p.2.val)) =
    mass (rayPoint q.1.val (radial q.1.val q.2.val)) at ht
  rw [mass_rayPoint, mass_rayPoint] at ht
  apply Prod.ext (Subtype.ext hu)
  apply Subtype.ext
  dsimp [radial] at ht
  rw [hu] at ht
  have hz : (p.2.val - q.2.val) * (upper q.1.val - lower q.1.val) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_pos.mpr (lower_lt_upper _)).ne')

theorem squareMap_surjective : Function.Surjective squareMap := by
  intro w
  let u : J := ⟨coordinate w.val, coordinate_mem w⟩
  have hb := mass_bounds w
  have hd : 0 < upper u.val - lower u.val := sub_pos.mpr (lower_lt_upper _)
  let v : ℝ := (mass w.val - lower u.val) / (upper u.val - lower u.val)
  have hv : v ∈ J := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hb.1) hd.le
    · apply (div_le_one hd).mpr
      exact sub_le_sub_right hb.2 _
  refine ⟨(u, ⟨v, hv⟩), ?_⟩
  apply Subtype.ext
  change rayPoint u.val (radial u.val v) = w.val
  have hr : radial u.val v = mass w.val := by
    dsimp [radial, v]
    rw [div_mul_cancel₀ _ hd.ne']
    ring
  rw [hr]
  exact rayPoint_reconstruct w

def rectangleHomeomorph : Square ≃ₜ quarterLift := by
  letI : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  exact squareMap.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective squareMap ⟨squareMap_injective, squareMap_surjective⟩)

theorem rectangleHomeomorph_val (q : Square) :
    (rectangleHomeomorph q : ℂ) = rayPoint q.1.val (radial q.1.val q.2.val) := rfl

theorem rectangle_coordinate (q : Square) : coordinate (rectangleHomeomorph q : ℂ) = q.1.val := by
  rw [rectangleHomeomorph_val, coordinate_rayPoint _ _ (radial_pos _ q.2)]

theorem rectangle_mass (q : Square) : mass (rectangleHomeomorph q : ℂ) = radial q.1.val q.2.val := by
  rw [rectangleHomeomorph_val, mass_rayPoint]

theorem rectangle_left_iff (q : Square) : (rectangleHomeomorph q : ℂ).re = 0 ↔ q.1.val = 0 := by
  rw [rectangleHomeomorph_val, rayPoint_re, mul_eq_zero]
  exact or_iff_right (radial_pos _ q.2).ne'

theorem rectangle_right_iff (q : Square) : (rectangleHomeomorph q : ℂ).im = 0 ↔ q.1.val = 1 := by
  rw [rectangleHomeomorph_val, rayPoint_im, neg_eq_zero, mul_eq_zero]
  rw [or_iff_right (radial_pos _ q.2).ne']
  constructor <;> intro h <;> linarith

theorem rectangle_inner_iff (q : Square) : ‖(rectangleHomeomorph q : ℂ)‖ = 1 / 40 ↔ q.2.val = 0 := by
  rw [rectangleHomeomorph_val, rayPoint_norm _ _ (radial_pos _ q.2).le]
  have hl : lower q.1.val * rayNorm q.1.val = 1 / 40 := div_mul_cancel₀ _ (rayNorm_pos _).ne'
  constructor
  · intro h
    have hr : radial q.1.val q.2.val = lower q.1.val :=
      (mul_left_inj' (rayNorm_pos _).ne').mp (h.trans hl.symm)
    have hz : q.2.val * (upper q.1.val - lower q.1.val) = 0 := by dsimp [radial] at hr; linarith
    exact (mul_eq_zero.mp hz).resolve_right (sub_pos.mpr (lower_lt_upper _)).ne'
  · intro h
    simpa only [radial, h, zero_mul, add_zero] using hl

theorem rectangle_outer_iff (q : Square) :
    max (rectangleHomeomorph q : ℂ).re (-(rectangleHomeomorph q : ℂ).im) = 1 / 2 ↔ q.2.val = 1 := by
  rw [rectangleHomeomorph_val]
  simp only [rayPoint_re, rayPoint_im, neg_neg]
  have ht := (radial_pos q.1.val q.2).le
  have hm : max (radial q.1.val q.2.val * q.1.val) (radial q.1.val q.2.val * (1 - q.1.val)) =
      radial q.1.val q.2.val * rayMax q.1.val := by
    rcases le_total q.1.val (1 - q.1.val) with h | h
    · rw [max_eq_right (mul_le_mul_of_nonneg_left h ht), rayMax, max_eq_right h]
    · rw [max_eq_left (mul_le_mul_of_nonneg_left h ht), rayMax, max_eq_left h]
  rw [hm]
  have hh : upper q.1.val * rayMax q.1.val = 1 / 2 := div_mul_cancel₀ _ (rayMax_pos _).ne'
  constructor
  · intro h
    have hr : radial q.1.val q.2.val = upper q.1.val :=
      (mul_left_inj' (rayMax_pos _).ne').mp (h.trans hh.symm)
    have hz : (q.2.val - 1) * (upper q.1.val - lower q.1.val) = 0 := by dsimp [radial] at hr; nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_pos.mpr (lower_lt_upper _)).ne')
  · intro h
    simpa only [radial, h, one_mul, add_sub_cancel] using hh

end Poincare4D.ActualQuarterLiftRectangle
