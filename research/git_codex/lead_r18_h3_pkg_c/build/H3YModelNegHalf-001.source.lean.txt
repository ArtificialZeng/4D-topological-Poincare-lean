import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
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
