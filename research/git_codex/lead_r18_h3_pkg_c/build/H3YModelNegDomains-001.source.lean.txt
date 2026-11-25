import H3YModelNegHalf
import Mathlib.Analysis.Complex.Basic

/-! # H3YModelNegDomains — Parameterized complex half-annulus contraction (MODEL) -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

private theorem cont_complex_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (⟨f x, g x⟩ : ℂ)) := by
  have h : (fun x => (⟨f x, g x⟩ : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp
  rw [h]; exact (Complex.continuous_ofReal.comp hf).add ((Complex.continuous_ofReal.comp hg).mul continuous_const)

private theorem conv_ltC {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    rw [ha0, hb1]; linarith
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx hap
    have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * c + b * c = c := by linear_combination c * hab
    linarith

private theorem conv_gtC {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  have h := conv_ltC ha hb hab (neg_lt_neg hx) (neg_lt_neg hy); linarith

def complexHalfAnnulusP (r s : ℝ) : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < 2 * r ∧ 0 < s * z.im}

theorem isOpen_complexHalfAnnulusP (r s : ℝ) : IsOpen (complexHalfAnnulusP r s) :=
  (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
     (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)))

private def cSt1 (r u : ℝ) (z : ℂ) : ℂ := ((((1 - u) + u * ((3 / 2 : ℝ) * r / ‖z‖) : ℝ) : ℂ) * z)
private def cSt2 (r s u : ℝ) (z : ℂ) : ℂ :=
  ⟨(1 - u) * z.re, s * Real.sqrt (max 0 (((3 / 2 : ℝ) * r) ^ 2 - ((1 - u) * z.re) ^ 2))⟩

private def cHalfHfunP (r s : ℝ) (sp : unitInterval × complexHalfAnnulusP r s) : ℂ :=
  if sp.1.val ≤ 1 / 2 then cSt1 r (2 * sp.1.val) sp.2.val
  else cSt2 r s (2 * sp.1.val - 1) (cSt1 r 1 sp.2.val)

private theorem cSt1_norm {r s : ℝ} (hr : 0 < r) (u : ℝ) (hu0 : 0 ≤ u) (_ : u ≤ 1)
    {z : ℂ} (hz : z ∈ complexHalfAnnulusP r s) :
    ‖cSt1 r u z‖ = (1 - u) * ‖z‖ + u * ((3 / 2 : ℝ) * r) ∧ 0 < s * (cSt1 r u z).im := by
  have hRmid : 0 < (3 / 2 : ℝ) * r := by positivity
  have hzn : 0 < ‖z‖ := lt_trans hr hz.1
  have hα : 0 < (1 - u) + u * ((3 / 2 : ℝ) * r / ‖z‖) := by
    by_cases hu : u = 0
    · rw [hu]; norm_num
    · linarith [mul_pos (lt_of_le_of_ne hu0 (Ne.symm hu)) (div_pos hRmid hzn)]
  refine ⟨by unfold cSt1; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]; field_simp [hzn.ne'], ?_⟩
  have him : (cSt1 r u z).im = ((1 - u) + u * ((3 / 2 : ℝ) * r / ‖z‖)) * z.im := by simp [cSt1]
  rw [him, show s * (((1 - u) + u * ((3 / 2 : ℝ) * r / ‖z‖)) * z.im) =
      ((1 - u) + u * ((3 / 2 : ℝ) * r / ‖z‖)) * (s * z.im) by ring]
  exact mul_pos hα hz.2.2

private theorem cHalfHfunP_mem {r s : ℝ} (hr : 0 < r) (hs : s = 1 ∨ s = -1)
    (sp : unitInterval × complexHalfAnnulusP r s) : cHalfHfunP r s sp ∈ complexHalfAnnulusP r s := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hRmid : 0 < (3 / 2 : ℝ) * r := by positivity
  unfold cHalfHfunP; split_ifs with h1
  · obtain ⟨hn, hi⟩ := cSt1_norm hr (2 * sp.1.val) (by linarith [sp.1.property.1]) (by linarith) sp.2.property
    exact ⟨by rw [hn]; exact conv_gtC (by linarith) (by linarith [sp.1.property.1]) (by ring) sp.2.property.1 (by linarith),
      by rw [hn]; exact conv_ltC (by linarith) (by linarith [sp.1.property.1]) (by ring) sp.2.property.2.1 (by linarith), hi⟩
  · obtain ⟨hn1, hi1⟩ := cSt1_norm hr 1 zero_le_one le_rfl sp.2.property
    simp only [sub_self, zero_mul, one_mul, zero_add] at hn1
    let w := cSt1 r 1 sp.2.val; let u := 2 * sp.1.val - 1
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith [sp.1.property.2]
    have hre_sq : w.re ^ 2 + w.im ^ 2 = ((3 / 2 : ℝ) * r) ^ 2 := by rw [← hn1, Complex.sq_norm, Complex.normSq_apply]; ring
    have him_pos : 0 < w.im ^ 2 := by have hp := sq_pos_of_pos hi1; rw [mul_pow, hs2, one_mul] at hp; exact hp
    have h1u : (1 - u) ^ 2 ≤ 1 := by nlinarith
    have hmul : (1 - u) ^ 2 * w.re ^ 2 ≤ 1 * w.re ^ 2 := mul_le_mul_of_nonneg_right h1u (sq_nonneg _)
    have hrad_pos : 0 < ((3 / 2 : ℝ) * r) ^ 2 - ((1 - u) * w.re) ^ 2 := by rw [mul_pow]; linarith
    have hmx : max 0 (((3 / 2 : ℝ) * r) ^ 2 - ((1 - u) * w.re) ^ 2) =
        ((3 / 2 : ℝ) * r) ^ 2 - ((1 - u) * w.re) ^ 2 := max_eq_right hrad_pos.le
    have hn2 : ‖cSt2 r s u w‖ = (3 / 2 : ℝ) * r := by
      unfold cSt2; rw [hmx, Complex.norm_def, Complex.normSq_apply]; dsimp
      rw [show (s * Real.sqrt (((3 / 2 : ℝ) * r) ^ 2 - ((1 - u) * w.re) ^ 2)) *
              (s * Real.sqrt (((3 / 2 : ℝ) * r) ^ 2 - ((1 - u) * w.re) ^ 2)) =
            s ^ 2 * (Real.sqrt (((3 / 2 : ℝ) * r) ^ 2 - ((1 - u) * w.re) ^ 2)) ^ 2 by ring,
        hs2, one_mul, Real.sq_sqrt hrad_pos.le]
      rw [show (1 - u) * w.re * ((1 - u) * w.re) + (((3 / 2 : ℝ) * r) ^ 2 - ((1 - u) * w.re) ^ 2) =
          ((3 / 2 : ℝ) * r) ^ 2 by ring, Real.sqrt_sq hRmid.le]
    refine ⟨by rw [hn2]; linarith, by rw [hn2]; linarith, ?_⟩
    change 0 < s * (s * Real.sqrt (max 0 (((3 / 2 : ℝ) * r) ^ 2 - ((1 - u) * w.re) ^ 2)))
    rw [hmx, ← mul_assoc, show s * s = s ^ 2 by ring, hs2, one_mul]; exact Real.sqrt_pos.mpr hrad_pos

private theorem cHalfHfunP_cont {r s : ℝ} (hr : 0 < r) (hs : s = 1 ∨ s = -1) : Continuous (cHalfHfunP r s) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hz : Continuous (fun sp : unitInterval × complexHalfAnnulusP r s => sp.2.val) := continuous_subtype_val.comp continuous_snd
  have hc1 : Continuous (fun sp : unitInterval × complexHalfAnnulusP r s => cSt1 r (2 * sp.1.val) sp.2.val) :=
    (Complex.continuous_ofReal.comp ((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).add
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.div (continuous_norm.comp hz) (fun sp => (lt_trans hr sp.2.property.1).ne'))))).mul hz
  have hw : Continuous (fun sp : unitInterval × complexHalfAnnulusP r s => cSt1 r 1 sp.2.val) :=
    (Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
      (continuous_const.div (continuous_norm.comp hz) (fun sp => (lt_trans hr sp.2.property.1).ne'))))).mul hz
  have hc2 : Continuous (fun sp : unitInterval × complexHalfAnnulusP r s => cSt2 r s (2 * sp.1.val - 1) (cSt1 r 1 sp.2.val)) :=
    cont_complex_mk
      ((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
        (Complex.continuous_re.comp hw))
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub
        (((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
          (Complex.continuous_re.comp hw)).pow 2)))))
  refine Continuous.if_le hc1 hc2 (continuous_subtype_val.comp continuous_fst) continuous_const fun sp hsp => ?_
  have hsp' : sp.1.val = 1 / 2 := hsp
  obtain ⟨hn1, hi1⟩ := cSt1_norm hr 1 zero_le_one le_rfl sp.2.property
  simp only [sub_self, zero_mul, one_mul, zero_add] at hn1
  let w := cSt1 r 1 sp.2.val
  have hre_sq : w.re ^ 2 + w.im ^ 2 = ((3 / 2 : ℝ) * r) ^ 2 := by rw [← hn1, Complex.sq_norm, Complex.normSq_apply]; ring
  apply Complex.ext
  · simp [cSt1, cSt2, hsp']
  · have h1 : ((3 / 2 : ℝ) * r) ^ 2 - w.re ^ 2 = (s * w.im) ^ 2 := by
      rw [← hre_sq, show (s * w.im) ^ 2 = s ^ 2 * w.im ^ 2 by ring, hs2]; ring
    change (cSt1 r (2 * sp.1.val) sp.2.val).im =
      s * Real.sqrt (max 0 (((3 / 2 : ℝ) * r) ^ 2 - ((1 - (2 * sp.1.val - 1)) * w.re) ^ 2))
    rw [hsp', show (2 * (1 / 2 : ℝ)) = 1 by norm_num, show (1 - ((1 : ℝ) - 1)) * w.re = w.re by ring,
      h1, max_eq_right (sq_nonneg _), Real.sqrt_sq hi1.le]
    change w.im = s * (s * w.im); rw [← mul_assoc, show s * s = s ^ 2 by ring, hs2, one_mul]

def cHalfBaseP (r s : ℝ) : ℂ := ⟨0, s * ((3 / 2 : ℝ) * r)⟩

theorem cHalfBaseP_mem {r s : ℝ} (hr : 0 < r) (hs : s = 1 ∨ s = -1) :
    cHalfBaseP r s ∈ complexHalfAnnulusP r s := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hRmid : 0 < (3 / 2 : ℝ) * r := by positivity
  have hn : ‖cHalfBaseP r s‖ = (3 / 2 : ℝ) * r := by
    unfold cHalfBaseP; rw [Complex.norm_def, Complex.normSq_apply]; dsimp
    rw [show 0 * 0 + s * ((3 / 2 : ℝ) * r) * (s * ((3 / 2 : ℝ) * r)) = ((3 / 2 : ℝ) * r) ^ 2 by
      linear_combination ((3 / 2 : ℝ) * r) ^ 2 * hs2, Real.sqrt_sq hRmid.le]
  exact ⟨by rw [hn]; linarith, by rw [hn]; linarith,
    by change 0 < s * (s * ((3 / 2 : ℝ) * r)); rw [← mul_assoc, show s * s = s ^ 2 by ring, hs2]; linarith⟩

def cHalfHmapP {r s : ℝ} (hr : 0 < r) (hs : s = 1 ∨ s = -1) :
    C(unitInterval × complexHalfAnnulusP r s, complexHalfAnnulusP r s) :=
  ⟨fun sp => ⟨cHalfHfunP r s sp, cHalfHfunP_mem hr hs sp⟩, (cHalfHfunP_cont hr hs).subtype_mk _⟩

theorem cHalfHmapP_zero {r s : ℝ} (hr : 0 < r) (hs : s = 1 ∨ s = -1) (x : complexHalfAnnulusP r s) :
    cHalfHmapP hr hs (0, x) = x := Subtype.ext (by
  have hle : ((0, x).1 : ℝ) ≤ 1 / 2 := by simp
  have hv : cHalfHfunP r s (0, x) = cSt1 r (2 * ((0, x).1 : ℝ)) (0, x).2.val :=
    ite_eq_left_iff.mpr (fun h => absurd hle h)
  have h0v : ((0, x).1 : ℝ) = 0 := by simp
  refine hv.trans ?_; rw [h0v]; simp [cSt1])

theorem cHalfHmapP_one {r s : ℝ} (hr : 0 < r) (hs : s = 1 ∨ s = -1) (x : complexHalfAnnulusP r s) :
    cHalfHmapP hr hs (1, x) = ⟨cHalfBaseP r s, cHalfBaseP_mem hr hs⟩ := Subtype.ext (by
  have hRmid : 0 ≤ (3 / 2 : ℝ) * r := by positivity
  have hn : ¬(((1, x).1 : ℝ) ≤ 1 / 2) := by simp; norm_num
  have hv : cHalfHfunP r s (1, x) = cSt2 r s (2 * ((1, x).1 : ℝ) - 1) (cSt1 r 1 (1, x).2.val) :=
    ite_eq_right_iff.mpr (fun h => absurd h hn)
  have h1v : ((1, x).1 : ℝ) = 1 := by simp
  refine hv.trans ?_; rw [h1v]; unfold cSt2 cHalfBaseP; apply Complex.ext <;> dsimp
  · ring
  · rw [show (1 - (2 * (1 : ℝ) - 1)) * (cSt1 r 1 x.val).re = 0 by ring,
      zero_pow (by norm_num), sub_zero, max_eq_right (sq_nonneg _), Real.sqrt_sq hRmid])

end Poincare4D.H3Y.Model
