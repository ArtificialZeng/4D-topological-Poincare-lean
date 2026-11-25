import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # H3YModelNegHalf — Contractible planar half-annulus `halfAnnulus` (MODEL) -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

private theorem conv_lt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    rw [ha0, hb1]; linarith
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx hap
    have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * c + b * c = c := by linear_combination c * hab
    linarith

private theorem conv_gt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  have h := conv_lt ha hb hab (neg_lt_neg hx) (neg_lt_neg hy); linarith

def halfAnnulus (s : ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| < 2 ∧ |p.2| < 2 ∧ 0 < s * p.2 ∧ R ^ 2 < p.1 ^ 2 + p.2 ^ 2}

theorem isOpen_halfAnnulus (s R : ℝ) : IsOpen (halfAnnulus s R) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
   ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
     (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2)))))

private theorem halfRho_pos {s R : ℝ} {p : ℝ × ℝ} (hp : p ∈ halfAnnulus s R) :
    0 < max |p.1| |p.2| := by
  have hsq : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_le_of_lt (sq_nonneg R) hp.2.2.2
  by_contra h; have hle : max |p.1| |p.2| ≤ 0 := not_lt.mp h
  have h1 : p.1 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) hle) (abs_nonneg _))
  have h2 : p.2 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) hle) (abs_nonneg _))
  rw [h1, h2] at hsq; norm_num at hsq

private def hStep1 (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (((1 - u) + u * (3 / (2 * max |p.1| |p.2|))) * p.1,
   ((1 - u) + u * (3 / (2 * max |p.1| |p.2|))) * p.2)
private def hStep2 (s u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, (1 - u) * p.2 + u * (s * (3 / 2)))
private def hStep3 (s u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := ((1 - u) * p.1, s * (3 / 2))

private def halfHfun (s : ℝ) {R : ℝ} (sp : unitInterval × halfAnnulus s R) : ℝ × ℝ :=
  if sp.1.val ≤ 1 / 2 then hStep1 (2 * sp.1.val) sp.2.val
  else if sp.1.val ≤ 3 / 4 then hStep2 s (4 * sp.1.val - 2) (hStep1 1 sp.2.val)
  else hStep3 s (4 * sp.1.val - 3) (hStep1 1 sp.2.val)

private theorem hStep1_mem {s R : ℝ} (u : ℝ) (_ : 0 < R) (hR1 : R ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ halfAnnulus s R) : hStep1 u p ∈ halfAnnulus s R := by
  have hRsq : R ^ 2 ≤ 1 := by nlinarith
  have hρ := halfRho_pos hp
  have hρlt : max |p.1| |p.2| < 2 := max_lt hp.1 hp.2.1
  let α := (1 - u) + u * (3 / (2 * max |p.1| |p.2|))
  have hαpos : 0 < α := by
    have h1 : 0 < 3 / (2 * max |p.1| |p.2|) := by positivity
    by_cases hu : u = 0
    · dsimp [α]; rw [hu]; norm_num
    · dsimp [α]; linarith [mul_pos (lt_of_le_of_ne hu0 (Ne.symm hu)) h1]
  have hαρ : α * max |p.1| |p.2| = (1 - u) * max |p.1| |p.2| + u * (3 / 2) := by dsimp [α]; field_simp [hρ.ne']
  have hαρ_lt : α * max |p.1| |p.2| < 2 := by rw [hαρ]; exact conv_lt (by linarith) hu0 (by ring) hρlt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change |α * p.1| < 2; rw [abs_mul, abs_of_pos hαpos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) hαpos.le) hαρ_lt
  · change |α * p.2| < 2; rw [abs_mul, abs_of_pos hαpos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) hαpos.le) hαρ_lt
  · change 0 < s * (α * p.2); rw [show s * (α * p.2) = α * (s * p.2) by ring]; exact mul_pos hαpos hp.2.2.1
  · change R ^ 2 < (α * p.1) ^ 2 + (α * p.2) ^ 2
    by_cases hle : max |p.1| |p.2| ≤ 3 / 2
    · have h13 : 1 ≤ 3 / (2 * max |p.1| |p.2|) := (one_le_div (by positivity)).mpr (by linarith)
      have hα1 : 1 ≤ α := by dsimp [α]; linarith [mul_le_mul_of_nonneg_left h13 hu0]
      have hαsq : 1 ≤ α ^ 2 := by nlinarith
      rw [show (α * p.1) ^ 2 + (α * p.2) ^ 2 = α ^ 2 * (p.1 ^ 2 + p.2 ^ 2) by ring]
      linarith [hp.2.2.2, mul_le_mul_of_nonneg_right hαsq (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)]
    · have hgt : 3 / 2 < max |p.1| |p.2| := not_le.mp hle
      have hαρ_ge : 3 / 2 ≤ α * max |p.1| |p.2| := by rw [hαρ]; linarith [mul_le_mul_of_nonneg_left hgt.le (sub_nonneg.mpr hu1)]
      have hmax_sq : (α * max |p.1| |p.2|) ^ 2 ≤ (α * p.1) ^ 2 + (α * p.2) ^ 2 := by
        rcases le_total |p.1| |p.2| with h | h
        · rw [max_eq_right h, mul_pow, sq_abs]; linarith [sq_nonneg (α * p.1)]
        · rw [max_eq_left h, mul_pow, sq_abs]; linarith [sq_nonneg (α * p.2)]
      have h94 : (9 / 4 : ℝ) ≤ (α * max |p.1| |p.2|) ^ 2 := by have := sq_le_sq' (by linarith) hαρ_ge; linarith
      linarith

private theorem hStep1_one_max {s R : ℝ} {p : ℝ × ℝ} (hp : p ∈ halfAnnulus s R) :
    max |(hStep1 1 p).1| |(hStep1 1 p).2| = 3 / 2 := by
  have hρ := halfRho_pos hp
  have hα : (1 - (1 : ℝ)) + 1 * (3 / (2 * max |p.1| |p.2|)) = 3 / (2 * max |p.1| |p.2|) := by ring
  unfold hStep1; rw [hα, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 / (2 * max |p.1| |p.2|)),
    ← mul_max_of_nonneg _ _ (by positivity)]
  field_simp [hρ.ne']

private theorem halfHfun_mem {s R : ℝ} (hs : s = 1 ∨ s = -1) (hR0 : 0 < R) (hR1 : R ≤ 1)
    (sp : unitInterval × halfAnnulus s R) : halfHfun s sp ∈ halfAnnulus s R := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hRsq : R ^ 2 ≤ 1 := by nlinarith
  unfold halfHfun; split_ifs with h1 h2
  · exact hStep1_mem (2 * sp.1.val) hR0 hR1 (by linarith [sp.1.property.1]) (by linarith) sp.2.property
  · have hq := hStep1_mem 1 hR0 hR1 zero_le_one le_rfl sp.2.property
    have hm := hStep1_one_max sp.2.property
    let q := hStep1 1 sp.2.val; let u := 4 * sp.1.val - 2
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hq1 : |q.1| ≤ 3 / 2 := hm ▸ le_max_left _ _
    have hq2 : |q.2| ≤ 3 / 2 := hm ▸ le_max_right _ _
    have hsy_pos : 0 < s * q.2 := hq.2.2.1
    have hsy_le : s * q.2 ≤ 3 / 2 := by rcases hs with rfl | rfl <;> linarith [(abs_le.mp hq2).1, (abs_le.mp hq2).2]
    have hsy_new : s * ((1 - u) * q.2 + u * (s * (3 / 2))) = (1 - u) * (s * q.2) + u * (3 / 2) := by
      linear_combination (3 / 2 : ℝ) * u * hs2
    have hpos : 0 < s * ((1 - u) * q.2 + u * (s * (3 / 2))) := by
      rw [hsy_new]; exact conv_gt (by linarith) hu0 (by ring) hsy_pos (by norm_num)
    refine ⟨by change |q.1| < 2; linarith, ?_, hpos, ?_⟩
    · change |(1 - u) * q.2 + u * (s * (3 / 2))| < 2
      have habs : |(1 - u) * q.2 + u * (s * (3 / 2))| = s * ((1 - u) * q.2 + u * (s * (3 / 2))) := by
        rcases hs with rfl | rfl
        · rw [abs_of_pos (by linarith : 0 < (1 - u) * q.2 + u * (1 * (3 / 2)))]; ring
        · rw [abs_of_neg (by linarith : (1 - u) * q.2 + u * (-1 * (3 / 2)) < 0)]; ring
      rw [habs, hsy_new]; linarith [mul_le_mul_of_nonneg_left hsy_le (sub_nonneg.mpr hu1)]
    · change R ^ 2 < q.1 ^ 2 + ((1 - u) * q.2 + u * (s * (3 / 2))) ^ 2
      have hsq_eq : ((1 - u) * q.2 + u * (s * (3 / 2))) ^ 2 = ((1 - u) * (s * q.2) + u * (3 / 2)) ^ 2 := by
        have h := congrArg (· ^ 2) hsy_new; rw [mul_pow, hs2, one_mul] at h; exact h
      rw [hsq_eq]
      have hle2 : s * q.2 ≤ (1 - u) * (s * q.2) + u * (3 / 2) := by linarith [mul_le_mul_of_nonneg_right hsy_le hu0]
      have hq2sq : q.2 ^ 2 = (s * q.2) ^ 2 := by rw [mul_pow, hs2, one_mul]
      linarith [hq.2.2.2, sq_le_sq' (by linarith) hle2]
  · have hm := hStep1_one_max sp.2.property
    let u := 4 * sp.1.val - 3
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith [sp.1.property.2]
    have hq1 : |(hStep1 1 sp.2.val).1| ≤ 3 / 2 := hm ▸ le_max_left _ _
    refine ⟨?_, by change |s * (3 / 2)| < 2; rcases hs with rfl | rfl <;> norm_num,
      by change 0 < s * (s * (3 / 2)); rw [← mul_assoc, show s * s = s ^ 2 by ring, hs2]; norm_num, ?_⟩
    · change |(1 - u) * (hStep1 1 sp.2.val).1| < 2; rw [abs_mul, abs_of_nonneg (by linarith)]
      linarith [mul_le_mul_of_nonneg_left hq1 (sub_nonneg.mpr hu1)]
    · change R ^ 2 < ((1 - u) * (hStep1 1 sp.2.val).1) ^ 2 + (s * (3 / 2)) ^ 2
      have hnn := sq_nonneg ((1 - u) * (hStep1 1 sp.2.val).1)
      rw [show (s * (3 / 2)) ^ 2 = s ^ 2 * (9 / 4) by ring, hs2]; linarith

private theorem halfHfun_cont (s R : ℝ) : Continuous (halfHfun s (R := R)) := by
  have hp : Continuous (fun sp : unitInterval × halfAnnulus s R => sp.2.val) := continuous_subtype_val.comp continuous_snd
  have hρ : Continuous (fun sp : unitInterval × halfAnnulus s R => max |sp.2.val.1| |sp.2.val.2|) :=
    (continuous_abs.comp (continuous_fst.comp hp)).max (continuous_abs.comp (continuous_snd.comp hp))
  have hc1 : Continuous (fun sp : unitInterval × halfAnnulus s R => hStep1 (2 * sp.1.val) sp.2.val) := by
    have hα : Continuous (fun sp : unitInterval × halfAnnulus s R =>
        (1 - 2 * sp.1.val) + 2 * sp.1.val * (3 / (2 * max |sp.2.val.1| |sp.2.val.2|))) :=
      (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).add
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.div (continuous_const.mul hρ) (fun sp => (mul_pos two_pos (halfRho_pos sp.2.property)).ne')))
    exact (hα.mul (continuous_fst.comp hp)).prodMk (hα.mul (continuous_snd.comp hp))
  have hs1 : Continuous (fun sp : unitInterval × halfAnnulus s R => hStep1 1 sp.2.val) := by
    have hα : Continuous (fun sp : unitInterval × halfAnnulus s R =>
        (1 - (1 : ℝ)) + 1 * (3 / (2 * max |sp.2.val.1| |sp.2.val.2|))) :=
      continuous_const.add (continuous_const.mul
        (continuous_const.div (continuous_const.mul hρ) (fun sp => (mul_pos two_pos (halfRho_pos sp.2.property)).ne')))
    exact (hα.mul (continuous_fst.comp hp)).prodMk (hα.mul (continuous_snd.comp hp))
  have hc2 : Continuous (fun sp : unitInterval × halfAnnulus s R => hStep2 s (4 * sp.1.val - 2) (hStep1 1 sp.2.val)) :=
    (continuous_fst.comp hs1).prodMk
      (((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
        (continuous_snd.comp hs1)).add
       (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).mul continuous_const))
  have hc3 : Continuous (fun sp : unitInterval × halfAnnulus s R => hStep3 s (4 * sp.1.val - 3) (hStep1 1 sp.2.val)) :=
    ((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
      (continuous_fst.comp hs1)).prodMk continuous_const
  exact Continuous.if_le hc1 (Continuous.if_le hc2 hc3 (continuous_subtype_val.comp continuous_fst) continuous_const
    (fun sp hsp => by
      have hsp' : sp.1.val = 3 / 4 := hsp
      exact Prod.ext (by dsimp [hStep2, hStep3]; rw [hsp']; ring) (by dsimp [hStep2, hStep3]; rw [hsp']; ring)))
    (continuous_subtype_val.comp continuous_fst) continuous_const
    (fun sp hsp => by
      have hsp' : sp.1.val = 1 / 2 := hsp
      rw [ite_eq_left_iff.mpr (fun h => absurd (by linarith : sp.1.val ≤ 3 / 4) h)]
      exact Prod.ext (by dsimp [hStep1, hStep2]; rw [hsp']; ring) (by dsimp [hStep1, hStep2]; rw [hsp']; ring))

def halfBase (s : ℝ) : ℝ × ℝ := (0, s * (3 / 2))

theorem halfBase_mem {s R : ℝ} (hs : s = 1 ∨ s = -1) (_ : 0 < R) (hR1 : R ≤ 1) :
    halfBase s ∈ halfAnnulus s R := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hRsq : R ^ 2 ≤ 1 := by nlinarith
  exact ⟨by norm_num [halfBase], by dsimp [halfBase]; rcases hs with rfl | rfl <;> norm_num,
    by change 0 < s * (s * (3 / 2)); rw [← mul_assoc, show s * s = s ^ 2 by ring, hs2]; norm_num,
    by change R ^ 2 < 0 ^ 2 + (s * (3 / 2)) ^ 2; rw [mul_pow, hs2]; linarith⟩

def halfHmap {s R : ℝ} (hs : s = 1 ∨ s = -1) (hR0 : 0 < R) (hR1 : R ≤ 1) :
    C(unitInterval × halfAnnulus s R, halfAnnulus s R) :=
  ⟨fun sp => ⟨halfHfun s sp, halfHfun_mem hs hR0 hR1 sp⟩, (halfHfun_cont s R).subtype_mk _⟩

theorem halfHmap_zero {s R : ℝ} (hs : s = 1 ∨ s = -1) (hR0 : 0 < R) (hR1 : R ≤ 1) (x : halfAnnulus s R) :
    halfHmap hs hR0 hR1 (0, x) = x := Subtype.ext (by
  have hle : ((0, x).1 : ℝ) ≤ 1 / 2 := by simp
  have hv : halfHfun s (0, x) = hStep1 (2 * ((0, x).1 : ℝ)) (0, x).2.val :=
    ite_eq_left_iff.mpr (fun h => absurd hle h)
  have h0v : ((0, x).1 : ℝ) = 0 := by simp
  refine hv.trans ?_; rw [h0v]; dsimp [hStep1]; exact Prod.ext (by ring) (by ring))

theorem halfHmap_one {s R : ℝ} (hs : s = 1 ∨ s = -1) (hR0 : 0 < R) (hR1 : R ≤ 1) (x : halfAnnulus s R) :
    halfHmap hs hR0 hR1 (1, x) = ⟨halfBase s, halfBase_mem hs hR0 hR1⟩ := Subtype.ext (by
  have hn1 : ¬(((1, x).1 : ℝ) ≤ 1 / 2) := by simp; norm_num
  have hn2 : ¬(((1, x).1 : ℝ) ≤ 3 / 4) := by simp; norm_num
  have hv1 : halfHfun s (1, x) =
      (if ((1, x).1 : ℝ) ≤ 3 / 4 then hStep2 s (4 * ((1, x).1 : ℝ) - 2) (hStep1 1 (1, x).2.val)
       else hStep3 s (4 * ((1, x).1 : ℝ) - 3) (hStep1 1 (1, x).2.val)) :=
    ite_eq_right_iff.mpr (fun h => absurd h hn1)
  have hv2 : (if ((1, x).1 : ℝ) ≤ 3 / 4 then hStep2 s (4 * ((1, x).1 : ℝ) - 2) (hStep1 1 (1, x).2.val)
      else hStep3 s (4 * ((1, x).1 : ℝ) - 3) (hStep1 1 (1, x).2.val)) =
      hStep3 s (4 * ((1, x).1 : ℝ) - 3) (hStep1 1 (1, x).2.val) :=
    ite_eq_right_iff.mpr (fun h => absurd h hn2)
  have h1v : ((1, x).1 : ℝ) = 1 := by simp
  refine (hv1.trans hv2).trans ?_; rw [h1v]; dsimp [hStep3, halfBase]; exact Prod.ext (by ring) rfl)

end Poincare4D.H3Y.Model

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

/-! # H3YModelNegLift — Coordinate constructor `mk4` and planar boxes `Bbox`/`Qx2`/`Qx3`/`Qquad` (MODEL) -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

private theorem conv_ltL {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    rw [ha0, hb1]; linarith
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx hap
    have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * c + b * c = c := by linear_combination c * hab
    linarith

private theorem conv_gtL {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  have h := conv_ltL ha hb hab (neg_lt_neg hx) (neg_lt_neg hy); linarith

def mk4 (p q : ℝ × ℝ) : Fin 4 → ℝ := ![p.1, p.2, q.1, q.2]

theorem continuous_mk4 {X : Type*} [TopologicalSpace X] {f g : X → ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => mk4 (f x) (g x)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst.comp hf
  · exact continuous_snd.comp hf
  · exact continuous_fst.comp hg
  · exact continuous_snd.comp hg

theorem mk4_eq_self (x : Fin 4 → ℝ) : mk4 (x 0, x 1) (x 2, x 3) = x := by
  ext i; fin_cases i <;> rfl

def Bbox : Set (ℝ × ℝ) := {q | |q.1| < 3 / 8 ∧ |q.2| < 3 / 8}
def Qx2 (lo hi : ℝ) : Set (ℝ × ℝ) := {q | lo < q.1 ∧ q.1 < hi ∧ |q.2| < 3 / 8}
def Qx3 (lo hi : ℝ) : Set (ℝ × ℝ) := {q | |q.1| < 3 / 8 ∧ lo < q.2 ∧ q.2 < hi}
def Qquad (s2 s3 : ℝ) : Set (ℝ × ℝ) := {q | 0 < s2 * q.1 ∧ |q.1| < 3 / 8 ∧ 0 < s3 * q.2 ∧ |q.2| < 3 / 8}

theorem isOpen_Bbox : IsOpen Bbox :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)

theorem convex_Bbox : Convex ℝ Bbox := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · change |a * x.1 + b * y.1| < 3 / 8
    calc |a * x.1 + b * y.1| ≤ a * |x.1| + b * |y.1| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.1) (b * y.1)
      _ < 3 / 8 := conv_ltL ha hb hab hx.1 hy.1
  · change |a * x.2 + b * y.2| < 3 / 8
    calc |a * x.2 + b * y.2| ≤ a * |x.2| + b * |y.2| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.2) (b * y.2)
      _ < 3 / 8 := conv_ltL ha hb hab hx.2 hy.2

theorem convex_Ioo_prod {a1 b1 a2 b2 : ℝ} :
    Convex ℝ ({q : ℝ × ℝ | a1 < q.1 ∧ q.1 < b1 ∧ a2 < q.2 ∧ q.2 < b2}) := by
  intro x hx y hy a b ha hb hab
  exact ⟨conv_gtL ha hb hab hx.1 hy.1, conv_ltL ha hb hab hx.2.1 hy.2.1,
    conv_gtL ha hb hab hx.2.2.1 hy.2.2.1, conv_ltL ha hb hab hx.2.2.2 hy.2.2.2⟩

end Poincare4D.H3Y.Model

/-! # H3YModelNegligible — Planar convex domains, openness, and complex homeos (MODEL) -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

private theorem conv_ltN {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    rw [ha0, hb1]; linarith
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx hap
    have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * c + b * c = c := by linear_combination c * hab
    linarith

private theorem conv_gtN {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  have h := conv_ltN ha hb hab (neg_lt_neg hx) (neg_lt_neg hy); linarith

theorem convex_halfDisk (lo hi : ℝ) :
    Convex ℝ ({p : ℝ × ℝ | |p.1| < 2 ∧ |p.2| < 2 ∧ lo < p.2 ∧ p.2 < hi ∧ p.1 ^ 2 + p.2 ^ 2 < 1}) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, conv_gtN ha hb hab hx.2.2.1 hy.2.2.1, conv_ltN ha hb hab hx.2.2.2.1 hy.2.2.2.1, ?_⟩
  · calc |a * x.1 + b * y.1| ≤ a * |x.1| + b * |y.1| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.1) (b * y.1)
      _ < 2 := conv_ltN ha hb hab hx.1 hy.1
  · calc |a * x.2 + b * y.2| ≤ a * |x.2| + b * |y.2| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.2) (b * y.2)
      _ < 2 := conv_ltN ha hb hab hx.2.1 hy.2.1
  · change (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 < 1
    have h1 : (a * x.1 + b * y.1) ^ 2 ≤ a * x.1 ^ 2 + b * y.1 ^ 2 := by
      have hid : a * x.1 ^ 2 + b * y.1 ^ 2 - (a * x.1 + b * y.1) ^ 2 = a * b * (x.1 - y.1) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        subst ha'; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x.1 - y.1)]
    have h2 : (a * x.2 + b * y.2) ^ 2 ≤ a * x.2 ^ 2 + b * y.2 ^ 2 := by
      have hid : a * x.2 ^ 2 + b * y.2 ^ 2 - (a * x.2 + b * y.2) ^ 2 = a * b * (x.2 - y.2) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        subst ha'; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x.2 - y.2)]
    linarith [conv_ltN ha hb hab hx.2.2.2.2 hy.2.2.2.2]

def P_ni : Set (ℝ × ℝ) := {p | |p.1| < 2 ∧ |p.2| < 2 ∧ -2 < p.2 ∧ p.2 < 0 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}
def P_dp : Set (ℝ × ℝ) := {p | |p.1| < 2 ∧ |p.2| < 2 ∧ 0 < p.2 ∧ p.2 < 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}
def P_ci : Set (ℝ × ℝ) := {p | |p.1| < 2 ∧ |p.2| < 2 ∧ -2 < p.2 ∧ p.2 < 1 / 4 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}
def P_cr : Set (ℝ × ℝ) := {p | 1 < p.1 ∧ p.1 < 2 ∧ -2 < p.2 ∧ p.2 < 1 / 4}
def P_cl : Set (ℝ × ℝ) := {p | -2 < p.1 ∧ p.1 < -1 ∧ -2 < p.2 ∧ p.2 < 1 / 4}
def P_ca : Set (ℝ × ℝ) := {p | -2 < p.1 ∧ p.1 < 2 ∧ -2 < p.2 ∧ p.2 < 1 / 4}

theorem openHD (lo hi : ℝ) : IsOpen ({p : ℝ × ℝ | |p.1| < 2 ∧ |p.2| < 2 ∧ lo < p.2 ∧ p.2 < hi ∧ p.1 ^ 2 + p.2 ^ 2 < 1}) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
     ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
       (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const))))
theorem openRect (a b c d : ℝ) : IsOpen ({p : ℝ × ℝ | a < p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 < d}) :=
  (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))
theorem openQx2 (lo hi : ℝ) : IsOpen (Qx2 lo hi) :=
  (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))
theorem openQx3 (lo hi : ℝ) : IsOpen (Qx3 lo hi) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
theorem openQq (s2 s3 : ℝ) : IsOpen (Qquad s2 s3) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
    ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
     ((isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)))

theorem convQx2 (lo hi : ℝ) : Convex ℝ (Qx2 lo hi) := by
  have heq : Qx2 lo hi = {q : ℝ × ℝ | lo < q.1 ∧ q.1 < hi ∧ -(3 / 8) < q.2 ∧ q.2 < 3 / 8} := by ext q; simp [Qx2, abs_lt]
  rw [heq]; exact convex_Ioo_prod
theorem convQx3 (lo hi : ℝ) : Convex ℝ (Qx3 lo hi) := by
  have heq : Qx3 lo hi = {q : ℝ × ℝ | -(3 / 8) < q.1 ∧ q.1 < 3 / 8 ∧ lo < q.2 ∧ q.2 < hi} := by ext q; simp [Qx3, abs_lt, and_assoc]
  rw [heq]; exact convex_Ioo_prod
theorem convQq {s2 s3 : ℝ} (_ : s2 = 1 ∨ s2 = -1) (_ : s3 = 1 ∨ s3 = -1) : Convex ℝ (Qquad s2 s3) := by
  intro x hx y hy a b ha hb hab
  have hB := convex_Bbox ⟨hx.2.1, hx.2.2.2⟩ ⟨hy.2.1, hy.2.2.2⟩ ha hb hab
  refine ⟨?_, hB.1, ?_, hB.2⟩
  · change 0 < s2 * (a * x.1 + b * y.1)
    rw [show s2 * (a * x.1 + b * y.1) = a * (s2 * x.1) + b * (s2 * y.1) by ring]; exact conv_gtN ha hb hab hx.1 hy.1
  · change 0 < s3 * (a * x.2 + b * y.2)
    rw [show s3 * (a * x.2 + b * y.2) = a * (s3 * x.2) + b * (s3 * y.2) by ring]; exact conv_gtN ha hb hab hx.2.2.1 hy.2.2.1

def cToR2 : ℂ ≃ₜ (ℝ × ℝ) :=
  ⟨⟨fun z => (z.re, z.im), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩,
    Complex.continuous_re.prodMk Complex.continuous_im,
    by
      change Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ))
      have h : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
        funext p; apply Complex.ext <;> simp
      rw [h]; exact (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)⟩

def mulIHomeo : ℂ ≃ₜ ℂ :=
  ⟨⟨fun z => Complex.I * z, fun z => -Complex.I * z, fun z => by simp [← mul_assoc], fun z => by simp [← mul_assoc]⟩,
    continuous_const.mul continuous_id, continuous_const.mul continuous_id⟩

end Poincare4D.H3Y.Model

/-! # H3YModelNegChain — Model chunk counts, exchange equivalences, and heights (MODEL) -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

def homeoCM {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : C(X, Y) :=
  ⟨e, e.continuous⟩

def mB2 : ℕ → ℕ | 1 => 1 | _ => 0
def mB3 : ℕ → ℕ | 1 => 1 | _ => 0
def mX2 (_ : ℕ) : ℕ := 0
def mX3 : ℕ → ℕ | 0 => 1 | 1 => 1 | _ => 0
def mBcount : ℕ → ℕ | 1 => 1 | _ => 0

def exchEquiv : ∀ i, Fin (mX3 i) ≃ Fin (mX2 i) ⊕ (Fin (mB2 i) ⊕ Fin (mB3 (i + 1)))
  | 0 => { toFun := fun j => Sum.inr (Sum.inr j)
           invFun := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr j) => j
           left_inv := fun _ => rfl
           right_inv := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr _) => rfl }
  | 1 => { toFun := fun j => Sum.inr (Sum.inl j)
           invFun := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j | Sum.inr (Sum.inr j) => j.elim0
           left_inv := fun _ => rfl
           right_inv := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr j) => j.elim0 }
  | _ + 2 => { toFun := fun j => j.elim0
               invFun := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr j) => j.elim0
               left_inv := fun j => j.elim0
               right_inv := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr j) => j.elim0 }

def mBHeight (i : ℕ) : ℝ := 2 * (i : ℝ)
def mXHeight (i : ℕ) : ℝ := 2 * (i : ℝ) + 1

end Poincare4D.H3Y.Model

/-! # H3YModelLift — Generic level-slice homeomorphism `lvlGen` and path-connectedness (MODEL) -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

def lvlGen {X : Type*} [TopologicalSpace X] (h : ℝ) :
    X ≃ₜ ({p : ℝ × X | p.1 = h} : Set (ℝ × X)) where
  toFun x := ⟨(h, x), rfl⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext p.property.symm rfl)
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

theorem lvlGen_pathConnected {X : Type*} [TopologicalSpace X] (h : ℝ)
    (hX : IsPathConnected (univ : Set X)) :
    PathConnectedSpace {p : ℝ × X | p.1 = h} := by
  have heq : {p : ℝ × X | p.1 = h} = (fun x : X => (h, x)) '' univ := by
    ext p; exact ⟨fun hp => ⟨p.2, trivial, Prod.ext hp.symm rfl⟩, fun ⟨_, _, hx⟩ => congrArg Prod.fst hx.symm⟩
  exact isPathConnected_iff_pathConnectedSpace.mp (heq ▸ hX.image (continuous_const.prodMk continuous_id))

end Poincare4D.H3Y.Model
