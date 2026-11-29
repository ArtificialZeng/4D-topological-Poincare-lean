import H3YModelNegHelper
/-! # H3YModelNegDomains — Contractible planar domains & straight-line path helpers (MODEL)
Self-contained helpers for the 23-set cover of `ModelFour \ Kmodel` used ONLY in the T2
B-active MODEL inhabitant (`bActiveModelPackageR5F`). -/
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y.Model
open Poincare4D.H3Y
/-! ## 1. Contractibility of planar half-annuli & complex half-annuli (zero trig!) -/
def halfAnnulus (s : ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| < 2 ∧ |p.2| < 2 ∧ 0 < s * p.2 ∧ R ^ 2 < p.1 ^ 2 + p.2 ^ 2}
theorem isOpen_halfAnnulus (s R : ℝ) : IsOpen (halfAnnulus s R) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
   ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
     (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2)))))
def contractible_halfAnnulus {s R : ℝ} (hs : s = 1 ∨ s = -1) (hR0 : 0 < R) (hR1 : R ≤ 1) :
    ContractibleSet (halfAnnulus s R) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hbase : ((0 : ℝ), s * (3 / 2 : ℝ)) ∈ halfAnnulus s R := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · rcases hs with rfl | rfl <;> norm_num
    · rw [← mul_assoc, show s * s = s ^ 2 by ring, hs2]; norm_num
    · rw [zero_pow (by norm_num), mul_pow, hs2]; nlinarith
  have hrho_pos : ∀ p ∈ halfAnnulus s R, 0 < max |p.1| |p.2| := fun p hp => by
    have : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_le_of_lt (sq_nonneg R) hp.2.2.2
    by_contra h; push_neg at h
    have h1 : p.1 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) h) (abs_nonneg _))
    have h2 : p.2 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) h) (abs_nonneg _))
    rw [h1, h2] at this; norm_num at this
  let step1 (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
    let ρ := max |p.1| |p.2|
    let α := (1 - u) + u * (3 / (2 * ρ))
    (α * p.1, α * p.2)
  let step2 (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
    (p.1, (1 - u) * p.2 + u * (s * (3 / 2)))
  let step3 (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
    ((1 - u) * p.1, s * (3 / 2))
  let Hfun : unitInterval × halfAnnulus s R → ℝ × ℝ := fun sp =>
    if sp.1.val ≤ 1 / 2 then step1 (2 * sp.1.val) sp.2.val
    else if sp.1.val ≤ 3 / 4 then step2 (4 * sp.1.val - 2) (step1 1 sp.2.val)
    else step3 (4 * sp.1.val - 3) (step2 1 (step1 1 sp.2.val))
  have hstep1_mem : ∀ (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (p : ℝ × ℝ) (hp : p ∈ halfAnnulus s R),
      step1 u p ∈ halfAnnulus s R := by
    intro u hu0 hu1 p hp
    have hρ := hrho_pos p hp; set ρ := max |p.1| |p.2|; set α := (1 - u) + u * (3 / (2 * ρ))
    have hρlt : ρ < 2 := max_lt hp.1 hp.2.1
    have hαpos : 0 < α := by
      have h1 : 0 < 3 / (2 * ρ) := by positivity
      by_cases hu : u = 0
      · dsimp [α]; rw [hu]; norm_num
      · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu); dsimp [α]; nlinarith
    have hαρ : α * ρ = (1 - u) * ρ + u * (3 / 2) := by dsimp [α]; field_simp [hρ.ne']
    have hαρ_lt : α * ρ < 2 := by
      rw [hαρ]; exact convex_lt (by linarith) hu0 (by ring) hρlt (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hαpos]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) hαpos.le) hαρ_lt
    · rw [abs_mul, abs_of_pos hαpos]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) hαpos.le) hαρ_lt
    · rw [show s * (α * p.2) = α * (s * p.2) by ring]; exact mul_pos hαpos hp.2.2.1
    · by_cases hle : ρ ≤ 3 / 2
      · have hα1 : 1 ≤ α := by
          have : 1 ≤ 3 / (2 * ρ) := (one_le_div (by positivity)).mpr (by linarith)
          dsimp [α]; nlinarith
        have : (α * p.1) ^ 2 + (α * p.2) ^ 2 = α ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by ring
        have hα2 : 1 ≤ α ^ 2 := by nlinarith
        rw [this]; nlinarith [hp.2.2.2, mul_le_mul_of_nonneg_right hα2 (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)]
      · push_neg at hle
        have hαρ_ge : 3 / 2 ≤ α * ρ := by rw [hαρ]; nlinarith
        have hmax_sq : (α * ρ) ^ 2 ≤ (α * p.1) ^ 2 + (α * p.2) ^ 2 := by
          rcases le_total |p.1| |p.2| with h | h
          · rw [show ρ = |p.2| from max_eq_right h]; rw [mul_pow, sq_abs]; nlinarith
          · rw [show ρ = |p.1| from max_eq_left h]; rw [mul_pow, sq_abs]; nlinarith
        nlinarith
  have hstep1_one : ∀ (p : ℝ × ℝ) (hp : p ∈ halfAnnulus s R),
      max |(step1 1 p).1| |(step1 1 p).2| = 3 / 2 := by
    intro p hp; have hρ := hrho_pos p hp
    have hα : (1 - (1 : ℝ)) + 1 * (3 / (2 * max |p.1| |p.2|)) = 3 / (2 * max |p.1| |p.2|) := by ring
    dsimp [step1]; rw [hα, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 / (2 * max |p.1| |p.2|)),
      ← mul_max_of_nonneg _ _ (by positivity)]
    field_simp [hρ.ne']
  have hmem : ∀ sp, Hfun sp ∈ halfAnnulus s R := fun sp => by
    dsimp [Hfun]; split_ifs with h1 h2
    · exact hstep1_mem _ (by linarith [sp.1.property.1]) (by linarith) _ sp.2.property
    · have hq := hstep1_mem 1 zero_le_one le_rfl _ sp.2.property
      have hm := hstep1_one _ sp.2.property
      set q := step1 1 sp.2.val
      set u := 4 * sp.1.val - 2
      have hu0 : 0 ≤ u := by linarith
      have hu1 : u ≤ 1 := by linarith
      have hq1 : |q.1| ≤ 3 / 2 := hm ▸ le_max_left _ _
      have hq2 : |q.2| ≤ 3 / 2 := hm ▸ le_max_right _ _
      have hsy_pos : 0 < s * q.2 := hq.2.2.1
      have hsy_le : s * q.2 ≤ 3 / 2 := by
        rcases hs with rfl | rfl
        · linarith [(abs_le.mp hq2).2]
        · linarith [(abs_le.mp hq2).1]
      have hsy_new : s * ((1 - u) * q.2 + u * (s * (3 / 2))) = (1 - u) * (s * q.2) + u * (3 / 2) := by
        have : s * (s * (3 / 2)) = s ^ 2 * (3 / 2) := by ring
        nlinarith [hs2]
      refine ⟨by linarith, ?_, ?_, ?_⟩
      · have : |(1 - u) * q.2 + u * (s * (3 / 2))| = s * ((1 - u) * q.2 + u * (s * (3 / 2))) := by
          have hpos : 0 < s * ((1 - u) * q.2 + u * (s * (3 / 2))) := by
            rw [hsy_new]; exact convex_gt (by linarith) hu0 (by ring) hsy_pos (by norm_num)
          rcases hs with rfl | rfl
          · rw [one_mul] at hpos; exact (abs_of_pos hpos).trans (one_mul _).symm
          · rw [neg_one_mul] at hpos; exact (abs_of_neg (by linarith)).trans (neg_one_mul _).symm
        rw [this, hsy_new]; exact convex_lt (by linarith) hu0 (by ring) (by linarith) (by norm_num)
      · rw [hsy_new]; exact convex_gt (by linarith) hu0 (by ring) hsy_pos (by norm_num)
      · have hsq_eq : ((1 - u) * q.2 + u * (s * (3 / 2))) ^ 2 = ((1 - u) * (s * q.2) + u * (3 / 2)) ^ 2 := by
          have := congrArg (· ^ 2) hsy_new; rw [mul_pow, hs2, one_mul] at this; exact this
        rw [hsq_eq]
        have hle2 : s * q.2 ≤ (1 - u) * (s * q.2) + u * (3 / 2) := by nlinarith
        have hq2sq : q.2 ^ 2 = (s * q.2) ^ 2 := by symm; rw [mul_pow, hs2, one_mul]
        nlinarith [hq.2.2.2]
    · have hq := hstep1_mem 1 zero_le_one le_rfl _ sp.2.property
      have hm := hstep1_one _ sp.2.property
      set u := 4 * sp.1.val - 3
      have hu0 : 0 ≤ u := by linarith
      have hu1 : u ≤ 1 := by linarith [sp.1.property.2]
      have hq1 : |(step1 1 sp.2.val).1| ≤ 3 / 2 := hm ▸ le_max_left _ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · change |(1 - u) * (step1 1 sp.2.val).1| < 2
        rw [abs_mul, abs_of_nonneg (by linarith)]; nlinarith
      · rcases hs with rfl | rfl <;> norm_num
      · change 0 < s * (s * (3 / 2)); rw [← mul_assoc, show s * s = s ^ 2 by ring, hs2]; norm_num
      · change R ^ 2 < ((1 - u) * (step1 1 sp.2.val).1) ^ 2 + (s * (3 / 2)) ^ 2
        rw [show (s * (3 / 2)) ^ 2 = s ^ 2 * (3 / 2) ^ 2 by ring, hs2]; nlinarith
  have hcont : Continuous Hfun := by
    have hp : Continuous (fun sp : unitInterval × halfAnnulus s R => sp.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hρ : Continuous (fun sp : unitInterval × halfAnnulus s R => max |sp.2.val.1| |sp.2.val.2|) :=
      (continuous_abs.comp (continuous_fst.comp hp)).max (continuous_abs.comp (continuous_snd.comp hp))
    have hc1 : Continuous (fun sp : unitInterval × halfAnnulus s R => step1 (2 * sp.1.val) sp.2.val) := by
      have hα : Continuous (fun sp : unitInterval × halfAnnulus s R =>
          (1 - 2 * sp.1.val) + 2 * sp.1.val * (3 / (2 * max |sp.2.val.1| |sp.2.val.2|))) :=
        (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).add
          ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_const.div (continuous_const.mul hρ) (fun sp => (mul_pos two_pos (hrho_pos _ sp.2.property)).ne')))
      exact (hα.mul (continuous_fst.comp hp)).prodMk (hα.mul (continuous_snd.comp hp))
    have hs1 : Continuous (fun sp : unitInterval × halfAnnulus s R => step1 1 sp.2.val) := by
      have hα : Continuous (fun sp : unitInterval × halfAnnulus s R =>
          (1 - (1 : ℝ)) + 1 * (3 / (2 * max |sp.2.val.1| |sp.2.val.2|))) :=
        continuous_const.add (continuous_const.mul
          (continuous_const.div (continuous_const.mul hρ) (fun sp => (mul_pos two_pos (hrho_pos _ sp.2.property)).ne')))
      exact (hα.mul (continuous_fst.comp hp)).prodMk (hα.mul (continuous_snd.comp hp))
    have hc2 : Continuous (fun sp : unitInterval × halfAnnulus s R => step2 (4 * sp.1.val - 2) (step1 1 sp.2.val)) :=
      (continuous_fst.comp hs1).prodMk
        (((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
          (continuous_snd.comp hs1)).add
         (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).mul continuous_const))
    have hc3 : Continuous (fun sp : unitInterval × halfAnnulus s R => step3 (4 * sp.1.val - 3) (step2 1 (step1 1 sp.2.val))) :=
      ((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
        (continuous_fst.comp hs1)).prodMk continuous_const
    refine Continuous.if_le hc1 (Continuous.if_le hc2 hc3 (continuous_subtype_val.comp continuous_fst) continuous_const
      (fun sp hsp => by have hsp' : sp.1.val = 3 / 4 := hsp; apply Prod.ext <;> simp [step2, step3, hsp'] <;> ring))
      (continuous_subtype_val.comp continuous_fst) continuous_const
      (fun sp hsp => by have hsp' : sp.1.val = 1 / 2 := hsp
                        rw [if_pos (by linarith)]; apply Prod.ext <;> simp [step1, step2, hsp'] <;> ring)
  exact ⟨⟨(0, s * (3 / 2)), hbase⟩, ⟨fun sp => ⟨Hfun sp, hmem sp⟩, hcont.subtype_mk hmem⟩,
    fun x => Subtype.ext (by dsimp [Hfun]; rw [if_pos (by norm_num)]; apply Prod.ext <;> simp [step1]),
    fun x => Subtype.ext (by
      dsimp [Hfun]; rw [if_neg (by norm_num), if_neg (by norm_num)]
      exact Prod.ext (by dsimp [step3]; norm_num) rfl)⟩
/-! ## 2. Contractibility of complex half-annulus `{z | r0 < ‖z‖ < 2*r0 ∧ 0 < s * z.im}` -/
def complexHalfAnnulus (s : ℝ) : Set ℂ :=
  {z | r0 < ‖z‖ ∧ ‖z‖ < 2 * r0 ∧ 0 < s * z.im}
theorem isOpen_complexHalfAnnulus (s : ℝ) : IsOpen (complexHalfAnnulus s) :=
  (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
     (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)))
def contractible_complexHalfAnnulus {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ContractibleSet (complexHalfAnnulus s) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let Rmid := (3 / 2 : ℝ) * r0
  have hRmid : 0 < Rmid := by positivity [r0_pos]
  have hbase : (⟨0, s * Rmid⟩ : ℂ) ∈ complexHalfAnnulus s := by
    have hn : ‖(⟨0, s * Rmid⟩ : ℂ)‖ = Rmid := by
      rw [Complex.norm_def, Complex.normSq_apply]; dsimp
      rw [show 0 * 0 + s * Rmid * (s * Rmid) = s ^ 2 * Rmid ^ 2 by ring, hs2, one_mul, Real.sqrt_sq hRmid.le]
    refine ⟨by rw [hn]; dsimp [Rmid]; linarith [r0_pos], by rw [hn]; dsimp [Rmid]; linarith [r0_pos], ?_⟩
    change 0 < s * (s * Rmid); rw [← mul_assoc, show s * s = s ^ 2 by ring, hs2]; linarith
  let st1 (u : ℝ) (z : ℂ) : ℂ := ((((1 - u) + u * (Rmid / ‖z‖) : ℝ) : ℂ) * z)
  let st2 (u : ℝ) (z : ℂ) : ℂ := ⟨(1 - u) * z.re, s * Real.sqrt (max 0 (Rmid ^ 2 - ((1 - u) * z.re) ^ 2))⟩
  let Hfun : unitInterval × complexHalfAnnulus s → ℂ := fun sp =>
    if sp.1.val ≤ 1 / 2 then st1 (2 * sp.1.val) sp.2.val
    else st2 (2 * sp.1.val - 1) (st1 1 sp.2.val)
  have hst1_norm : ∀ (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (z : ℂ) (hz : z ∈ complexHalfAnnulus s),
      ‖st1 u z‖ = (1 - u) * ‖z‖ + u * Rmid ∧ 0 < s * (st1 u z).im := by
    intro u hu0 hu1 z hz
    have hzn : 0 < ‖z‖ := lt_trans r0_pos hz.1
    have hα : 0 < (1 - u) + u * (Rmid / ‖z‖) := by
      have : 0 < Rmid / ‖z‖ := div_pos hRmid hzn
      by_cases hu : u = 0
      · rw [hu]; norm_num
      · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu); nlinarith
    constructor
    · dsimp [st1]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]; field_simp [hzn.ne']
    · have him : (st1 u z).im = ((1 - u) + u * (Rmid / ‖z‖)) * z.im := by simp [st1]
      rw [him, show s * (((1 - u) + u * (Rmid / ‖z‖)) * z.im) = ((1 - u) + u * (Rmid / ‖z‖)) * (s * z.im) by ring]
      exact mul_pos hα hz.2.2
  have hmem : ∀ sp, Hfun sp ∈ complexHalfAnnulus s := fun sp => by
    dsimp [Hfun]; split_ifs with h1
    · obtain ⟨hn, hi⟩ := hst1_norm (2 * sp.1.val) (by linarith [sp.1.property.1]) (by linarith) _ sp.2.property
      exact ⟨by rw [hn]; exact convex_gt (by linarith) (by linarith [sp.1.property.1]) (by ring) sp.2.property.1 (by dsimp [Rmid]; linarith [r0_pos]),
        by rw [hn]; exact convex_lt (by linarith) (by linarith [sp.1.property.1]) (by ring) sp.2.property.2.1 (by dsimp [Rmid]; linarith [r0_pos]), hi⟩
    · obtain ⟨hn1, hi1⟩ := hst1_norm 1 zero_le_one le_rfl _ sp.2.property
      simp only [sub_self, zero_mul, one_mul, zero_add] at hn1
      set w := st1 1 sp.2.val
      set u := 2 * sp.1.val - 1
      have hu0 : 0 ≤ u := by linarith
      have hu1 : u ≤ 1 := by linarith [sp.1.property.2]
      have hre_sq : w.re ^ 2 + w.im ^ 2 = Rmid ^ 2 := by
        rw [← hn1, Complex.sq_norm, Complex.normSq_apply]; ring
      have him_pos : 0 < w.im ^ 2 := by
        have : (s * w.im) ^ 2 > 0 := sq_pos_of_pos hi1
        rw [mul_pow, hs2, one_mul] at this; exact this
      have hrad_pos : 0 < Rmid ^ 2 - ((1 - u) * w.re) ^ 2 := by
        have h1u : (1 - u) ^ 2 ≤ 1 := by nlinarith
        have hre_le : ((1 - u) * w.re) ^ 2 ≤ w.re ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg w.re]
        linarith
      have hmx : max 0 (Rmid ^ 2 - ((1 - u) * w.re) ^ 2) = Rmid ^ 2 - ((1 - u) * w.re) ^ 2 :=
        max_eq_right hrad_pos.le
      have hn2 : ‖st2 u w‖ = Rmid := by
        dsimp [st2]; rw [hmx, Complex.norm_def, Complex.normSq_apply]; dsimp
        rw [show (s * Real.sqrt (Rmid ^ 2 - ((1 - u) * w.re) ^ 2)) * (s * Real.sqrt (Rmid ^ 2 - ((1 - u) * w.re) ^ 2)) =
            s ^ 2 * (Real.sqrt (Rmid ^ 2 - ((1 - u) * w.re) ^ 2)) ^ 2 by ring,
          hs2, one_mul, Real.sq_sqrt hrad_pos.le]
        have : (1 - u) * w.re * ((1 - u) * w.re) + (Rmid ^ 2 - ((1 - u) * w.re) ^ 2) = Rmid ^ 2 := by ring
        rw [this, Real.sqrt_sq hRmid.le]
      refine ⟨by rw [hn2]; dsimp [Rmid]; linarith [r0_pos], by rw [hn2]; dsimp [Rmid]; linarith [r0_pos], ?_⟩
      change 0 < s * (s * Real.sqrt (max 0 (Rmid ^ 2 - ((1 - u) * w.re) ^ 2)))
      rw [hmx, ← mul_assoc, show s * s = s ^ 2 by ring, hs2, one_mul]
      exact Real.sqrt_pos.mpr hrad_pos
  have hcont : Continuous Hfun := by
    have hz : Continuous (fun sp : unitInterval × complexHalfAnnulus s => sp.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hc1 : Continuous (fun sp : unitInterval × complexHalfAnnulus s => st1 (2 * sp.1.val) sp.2.val) :=
      (Complex.continuous_ofReal.comp ((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).add
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.div (continuous_norm.comp hz) (fun sp => (lt_trans r0_pos sp.2.property.1).ne'))))).mul hz
    have hw : Continuous (fun sp : unitInterval × complexHalfAnnulus s => st1 1 sp.2.val) :=
      (Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
        (continuous_const.div (continuous_norm.comp hz) (fun sp => (lt_trans r0_pos sp.2.property.1).ne'))))).mul hz
    have hc2 : Continuous (fun sp : unitInterval × complexHalfAnnulus s => st2 (2 * sp.1.val - 1) (st1 1 sp.2.val)) :=
      continuous_complex_mk
        ((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
          (Complex.continuous_re.comp hw))
        (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub
          (((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
            (Complex.continuous_re.comp hw)).pow 2)))))
    refine Continuous.if_le hc1 hc2 (continuous_subtype_val.comp continuous_fst) continuous_const fun sp hsp => ?_
    have hsp' : sp.1.val = 1 / 2 := hsp
    obtain ⟨hn1, hi1⟩ := hst1_norm 1 zero_le_one le_rfl _ sp.2.property
    simp only [sub_self, zero_mul, one_mul, zero_add] at hn1
    set w := st1 1 sp.2.val
    have hre_sq : w.re ^ 2 + w.im ^ 2 = Rmid ^ 2 := by rw [← hn1, Complex.sq_norm, Complex.normSq_apply]; ring
    apply Complex.ext
    · simp [st1, st2, hsp', w]
    · simp only [st2, hsp']
      have h1 : Rmid ^ 2 - w.re ^ 2 = (s * w.im) ^ 2 := by
        rw [show (s * w.im) ^ 2 = s ^ 2 * w.im ^ 2 by ring, hs2, one_mul]; linarith
      change (st1 (2 * (1 / 2 : ℝ)) sp.2.val).im =
        s * Real.sqrt (max 0 (Rmid ^ 2 - ((1 - (2 * (1 / 2 : ℝ) - 1)) * w.re) ^ 2))
      rw [show (2 * (1 / 2 : ℝ)) = 1 by norm_num, sub_self, sub_zero, one_mul, h1, max_eq_right (sq_nonneg _),
        Real.sqrt_sq hi1.le, ← mul_assoc, show s * s = s ^ 2 by ring, hs2, one_mul]
  exact ⟨⟨⟨0, s * Rmid⟩, hbase⟩, ⟨fun sp => ⟨Hfun sp, hmem sp⟩, hcont.subtype_mk hmem⟩,
    fun x => Subtype.ext (by dsimp [Hfun]; rw [if_pos (by norm_num)]; simp [st1]),
    fun x => Subtype.ext (by dsimp [Hfun]; rw [if_neg (by norm_num)]
                             apply Complex.ext
                             · dsimp [st2]; norm_num
                             · dsimp [st2]; norm_num [max_eq_right (sq_nonneg Rmid), Real.sqrt_sq hRmid.le])⟩
theorem seg_t {S : Set ModelFour} (x : Standard) (t0 t1 : ℝ)
    (hm : ∀ u : unitInterval, (x, (1 - u.val) * t0 + u.val * t1) ∈ ModelFourSet)
    (hS : ∀ u : unitInterval, (⟨(x, (1 - u.val) * t0 + u.val * t1), hm u⟩ : ModelFour) ∈ S) :
    JoinedIn S ⟨(x, t0), by simpa using hm 0⟩ ⟨(x, t1), by simpa using hm 1⟩ :=
  ⟨⟨⟨fun u => ⟨(x, (1 - u.val) * t0 + u.val * t1), hm u⟩,
     (continuous_const.prodMk (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
       (continuous_subtype_val.mul continuous_const))).subtype_mk hm⟩,
    Subtype.ext (Prod.ext rfl (by simp)), Subtype.ext (Prod.ext rfl (by simp))⟩, hS⟩
theorem seg_q {S : Set ModelFour} (p q0 q1 : ℝ × ℝ) (t : ℝ)
    (hm : ∀ u : unitInterval, (mk4 p ((1 - u.val) • q0 + u.val • q1), t) ∈ ModelFourSet)
    (hS : ∀ u : unitInterval, (⟨(mk4 p ((1 - u.val) • q0 + u.val • q1), t), hm u⟩ : ModelFour) ∈ S) :
    JoinedIn S ⟨(mk4 p q0, t), by simpa using hm 0⟩ ⟨(mk4 p q1, t), by simpa using hm 1⟩ :=
  ⟨⟨⟨fun u => ⟨(mk4 p ((1 - u.val) • q0 + u.val • q1), t), hm u⟩,
     ((continuous_pi (fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add (continuous_subtype_val.mul continuous_const)
        · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add (continuous_subtype_val.mul continuous_const))).prodMk continuous_const).subtype_mk hm⟩,
    Subtype.ext (Prod.ext (by ext i; fin_cases i <;> simp [mk4]) rfl),
    Subtype.ext (Prod.ext (by ext i; fin_cases i <;> simp [mk4]) rfl)⟩, hS⟩
end Poincare4D.H3Y.Model
