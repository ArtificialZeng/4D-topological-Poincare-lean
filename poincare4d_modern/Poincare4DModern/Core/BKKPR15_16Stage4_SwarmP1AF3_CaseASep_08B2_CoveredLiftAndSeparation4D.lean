import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B1B_Euc4EvenTransv4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_03A1_WindingAndAngleLift4D

/-!
# CaseASep Module 08B2: Universal-Cover Lifting & `Euc4` Separation of Covered vs Uncovered Wall-Crossing Certs
(`BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B2_CoveredLiftAndSeparation4D`)

Constructs the universal-cover embedding `caseASep08B_embed : caseASep08B_Wcov → Euc2 × Euc2` and
proves the exact separation theorem in `Euc4`:
- `caseASep_euc4_even_inter_separates_covered_from_uncovered`:
  On `(caseASep08B_b0, caseASep08B_b1, caseASep08B_Zopen)`,
  1. `IsEmpty (Sub25BInjGlobalWallCrossingCert caseASep08B_b0 caseASep08B_b1 caseASep08B_Zopen)`
     (excluded unconditionally by `CaseASep_08A` via the 2-point transverse caps `C₀, C₁`), AND
  2. `Nonempty (CaseASepCoveredWallCrossingCert caseASep08B_b0 caseASep08B_b1 caseASep08B_Zopen)`
     (inhabited via `SwarmV5Close.v5c_exists_rect_angle_lift` + algebraic cover embedding).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CoveredLiftAndSeparation

/-- Universal cover `ℝ × B³` of the closed solid `S¹ × B³ ⊂ Euc4`. -/
def caseASep08B_Wcov : Type :=
  {w : ℝ × ℝ × Euc 2 // w.2.1 ^ 2 + ‖w.2.2‖ ^ 2 ≤ 1}

instance : TopologicalSpace caseASep08B_Wcov := inferInstanceAs (TopologicalSpace (Subtype _))

/-- Covering projection `ℝ × B³ → Euc4`. -/
def caseASep08B_projW (w : caseASep08B_Wcov) : Euc4 :=
  caseASep08B_proj w.1.1 w.1.2.1 (w.1.2.2 0) (w.1.2.2 1)

lemma caseASep08B_projW_continuous : Continuous caseASep08B_projW := by
  have hs : Continuous (fun w : caseASep08B_Wcov => Real.pi * w.1.1) :=
    continuous_const.mul (continuous_fst.comp continuous_subtype_val)
  have hx : Continuous (fun w : caseASep08B_Wcov => 2 + w.1.2.1) :=
    continuous_const.add (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have hy (i : Fin 2) : Continuous (fun w : caseASep08B_Wcov => w.1.2.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hpi : Continuous (fun w : caseASep08B_Wcov => fun i : Fin 4 =>
      ![(2 + w.1.2.1) * Real.cos (Real.pi * w.1.1),
        (2 + w.1.2.1) * Real.sin (Real.pi * w.1.1),
        w.1.2.2 0, w.1.2.2 1] i) := by
    refine continuous_pi fun i => ?_; fin_cases i
    · exact hx.mul (Real.continuous_cos.comp hs)
    · exact hx.mul (Real.continuous_sin.comp hs)
    · exact hy 0
    · exact hy 1
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hpi

private lemma caseASep08B_Wcov_x1_bounds (w : caseASep08B_Wcov) :
    -1 ≤ w.1.2.1 ∧ w.1.2.1 ≤ 1 := by
  have h1 : w.1.2.1 ^ 2 ≤ 1 := by linarith [w.2, sq_nonneg ‖w.1.2.2‖]
  constructor <;> nlinarith

/-- Global continuous injective embedding `ℝ × B³ → Euc2 × Euc2` sending `D̃₀ ↦ (u, 0)` and
`D̃₁ ↦ (0, v)` while keeping the interior strictly inside `OpenD2 × OpenD2`. -/
def caseASep08B_embed (w : caseASep08B_Wcov) : Euc2 × Euc2 :=
  let x₁ := w.1.2.1
  let t := w.1.1 / (1 + x₁ / 3)
  let D := Real.sqrt (1 + max 0 (t ^ 2 - x₁ ^ 2))
  (WithLp.toLp 2 ![(t + x₁) / (2 * D), w.1.2.2 0 / D],
   WithLp.toLp 2 ![(t - x₁) / (2 * D), w.1.2.2 1 / D])

lemma caseASep08B_embed_continuous : Continuous caseASep08B_embed := by
  have hx : Continuous (fun w : caseASep08B_Wcov => w.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hs : Continuous (fun w : caseASep08B_Wcov => w.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hy (i : Fin 2) : Continuous (fun w : caseASep08B_Wcov => w.1.2.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hden_ne : ∀ w : caseASep08B_Wcov, 1 + w.1.2.1 / 3 ≠ 0 := fun w => by
    have := caseASep08B_Wcov_x1_bounds w; linarith
  have ht : Continuous (fun w : caseASep08B_Wcov => w.1.1 / (1 + w.1.2.1 / 3)) :=
    hs.div (continuous_const.add (hx.div_const 3)) hden_ne
  have hD : Continuous (fun w : caseASep08B_Wcov =>
      Real.sqrt (1 + max 0 ((w.1.1 / (1 + w.1.2.1 / 3)) ^ 2 - w.1.2.1 ^ 2))) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_const.max ((ht.pow 2).sub (hx.pow 2))))
  have hD_ne : ∀ w : caseASep08B_Wcov,
      Real.sqrt (1 + max 0 ((w.1.1 / (1 + w.1.2.1 / 3)) ^ 2 - w.1.2.1 ^ 2)) ≠ 0 := fun w =>
    (Real.sqrt_pos.mpr (by linarith [le_max_left (0 : ℝ) ((w.1.1 / (1 + w.1.2.1 / 3)) ^ 2 - w.1.2.1 ^ 2)])).ne'
  refine Continuous.prodMk ?_ ?_
  · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (ht.add hx).div (continuous_const.mul hD) fun w => mul_ne_zero two_ne_zero (hD_ne w)
    · exact (hy 0).div hD hD_ne
  · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (ht.sub hx).div (continuous_const.mul hD) fun w => mul_ne_zero two_ne_zero (hD_ne w)
    · exact (hy 1).div hD hD_ne

lemma caseASep08B_embed_injective : Function.Injective caseASep08B_embed := by
  intro w₁ w₂ hEq
  let x₁ := w₁.1.2.1; let x₂ := w₂.1.2.1
  let t₁ := w₁.1.1 / (1 + x₁ / 3); let t₂ := w₂.1.1 / (1 + x₂ / 3)
  let q₁ := t₁ ^ 2 - x₁ ^ 2; let q₂ := t₂ ^ 2 - x₂ ^ 2
  let D₁ := Real.sqrt (1 + max 0 q₁); let D₂ := Real.sqrt (1 + max 0 q₂)
  have hD1_pos : 0 < D₁ := Real.sqrt_pos.mpr (by linarith [le_max_left (0 : ℝ) q₁])
  have hD2_pos : 0 < D₂ := Real.sqrt_pos.mpr (by linarith [le_max_left (0 : ℝ) q₂])
  have hD1_sq : D₁ ^ 2 = 1 + max 0 q₁ := Real.sq_sqrt (by linarith [le_max_left (0 : ℝ) q₁])
  have hD2_sq : D₂ ^ 2 = 1 + max 0 q₂ := Real.sq_sqrt (by linarith [le_max_left (0 : ℝ) q₂])
  have ha0 : (t₁ + x₁) / (2 * D₁) = (t₂ + x₂) / (2 * D₂) := congrArg (fun p : Euc2 × Euc2 => p.1 0) hEq
  have ha1 : w₁.1.2.2 0 / D₁ = w₂.1.2.2 0 / D₂ := congrArg (fun p : Euc2 × Euc2 => p.1 1) hEq
  have hb0 : (t₁ - x₁) / (2 * D₁) = (t₂ - x₂) / (2 * D₂) := congrArg (fun p : Euc2 × Euc2 => p.2 0) hEq
  have hb1 : w₁.1.2.2 1 / D₁ = w₂.1.2.2 1 / D₂ := congrArg (fun p : Euc2 × Euc2 => p.2 1) hEq
  have hsum : t₁ / D₁ = t₂ / D₂ := by
    have h := congrArg₂ HAdd.hAdd ha0 hb0
    have h1 : (t₁ + x₁) / (2 * D₁) + (t₁ - x₁) / (2 * D₁) = t₁ / D₁ := by field_simp [hD1_pos.ne']; ring
    have h2 : (t₂ + x₂) / (2 * D₂) + (t₂ - x₂) / (2 * D₂) = t₂ / D₂ := by field_simp [hD2_pos.ne']; ring
    rw [h1, h2] at h; exact h
  have hdif : x₁ / D₁ = x₂ / D₂ := by
    have h := congrArg₂ HSub.hSub ha0 hb0
    have h1 : (t₁ + x₁) / (2 * D₁) - (t₁ - x₁) / (2 * D₁) = x₁ / D₁ := by field_simp [hD1_pos.ne']; ring
    have h2 : (t₂ + x₂) / (2 * D₂) - (t₂ - x₂) / (2 * D₂) = x₂ / D₂ := by field_simp [hD2_pos.ne']; ring
    rw [h1, h2] at h; exact h
  have hq_ratio : q₁ / D₁ ^ 2 = q₂ / D₂ ^ 2 := by
    have h1 : (t₁ / D₁) ^ 2 - (x₁ / D₁) ^ 2 = q₁ / D₁ ^ 2 := by dsimp [q₁]; field_simp [hD1_pos.ne']
    have h2 : (t₂ / D₂) ^ 2 - (x₂ / D₂) ^ 2 = q₂ / D₂ ^ 2 := by dsimp [q₂]; field_simp [hD2_pos.ne']
    rw [← h1, ← h2, hsum, hdif]
  have hq_eq : q₁ = q₂ := by
    rw [hD1_sq, hD2_sq] at hq_ratio
    by_cases h1 : q₁ ≤ 0 <;> by_cases h2 : q₂ ≤ 0
    · rw [max_eq_left h1, max_eq_left h2] at hq_ratio; linarith
    · push Not at h2
      rw [max_eq_left h1, max_eq_right h2.le] at hq_ratio
      have hpos : 0 < q₂ / (1 + q₂) := div_pos h2 (by linarith)
      linarith
    · push Not at h1
      rw [max_eq_right h1.le, max_eq_left h2] at hq_ratio
      have hpos : 0 < q₁ / (1 + q₁) := div_pos h1 (by linarith)
      linarith
    · push Not at h1 h2
      rw [max_eq_right h1.le, max_eq_right h2.le] at hq_ratio
      have hcross := (div_eq_div_iff (by linarith : (1 + q₁ : ℝ) ≠ 0) (by linarith : (1 + q₂ : ℝ) ≠ 0)).mp hq_ratio
      nlinarith
  have hD_eq : D₁ = D₂ := by dsimp [D₁, D₂]; rw [hq_eq]
  rw [hD_eq] at hsum hdif ha1 hb1
  have ht_eq : t₁ = t₂ := div_left_inj' hD2_pos.ne' |>.mp hsum
  have hx_eq : x₁ = x₂ := div_left_inj' hD2_pos.ne' |>.mp hdif
  have hy0_eq : w₁.1.2.2 0 = w₂.1.2.2 0 := div_left_inj' hD2_pos.ne' |>.mp ha1
  have hy1_eq : w₁.1.2.2 1 = w₂.1.2.2 1 := div_left_inj' hD2_pos.ne' |>.mp hb1
  have hden_pos : 0 < 1 + x₂ / 3 := by have := caseASep08B_Wcov_x1_bounds w₂; linarith
  have hs_eq : w₁.1.1 = w₂.1.1 := by
    dsimp [t₁, t₂] at ht_eq; rw [hx_eq] at ht_eq
    exact div_left_inj' hden_pos.ne' |>.mp ht_eq
  exact Subtype.ext (Prod.ext hs_eq (Prod.ext hx_eq (by ext i; fin_cases i <;> assumption)))

lemma caseASep08B_embed_hWall (w : caseASep08B_Wcov) (hw : caseASep08B_projW w ∉ caseASep08B_Zopen) :
    ‖(caseASep08B_embed w).1‖ < 1 ∧ ‖(caseASep08B_embed w).2‖ < 1 := by
  have hx := caseASep08B_Wcov_x1_bounds w
  have hlt1 : w.1.2.1 ^ 2 + ‖w.1.2.2‖ ^ 2 < 1 := by
    change ¬ (1 ≤ (‖euc4FstCLM (caseASep08B_projW w)‖ - 2) ^ 2 + ‖euc4SndCLM (caseASep08B_projW w)‖ ^ 2) at hw
    rw [caseASep08B_projW, caseASep08B_proj_fst_norm _ _ _ _ (by linarith), caseASep08B_proj_snd_sq] at hw
    have hy : ‖w.1.2.2‖ ^ 2 = w.1.2.2 0 ^ 2 + w.1.2.2 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    linarith
  let x₁ := w.1.2.1
  let t := w.1.1 / (1 + x₁ / 3)
  let q := t ^ 2 - x₁ ^ 2
  let D := Real.sqrt (1 + max 0 q)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by linarith [le_max_left (0 : ℝ) q])
  have hD_sq : D ^ 2 = 1 + max 0 q := Real.sq_sqrt (by linarith [le_max_left (0 : ℝ) q])
  have hy : ‖w.1.2.2‖ ^ 2 = w.1.2.2 0 ^ 2 + w.1.2.2 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hsum_sq : ‖(caseASep08B_embed w).1‖ ^ 2 + ‖(caseASep08B_embed w).2‖ ^ 2 < 1 := by
    have ha : ‖(caseASep08B_embed w).1‖ ^ 2 = ((t + x₁) / (2 * D)) ^ 2 + (w.1.2.2 0 / D) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [caseASep08B_embed, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; rfl
    have hb : ‖(caseASep08B_embed w).2‖ ^ 2 = ((t - x₁) / (2 * D)) ^ 2 + (w.1.2.2 1 / D) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [caseASep08B_embed, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; rfl
    rw [ha, hb]
    have hident : ((t + x₁) / (2 * D)) ^ 2 + (w.1.2.2 0 / D) ^ 2 +
        (((t - x₁) / (2 * D)) ^ 2 + (w.1.2.2 1 / D) ^ 2) =
        (q / 2 + (x₁ ^ 2 + ‖w.1.2.2‖ ^ 2)) / D ^ 2 := by
      rw [hy]; dsimp [q]; field_simp [hD_pos.ne']; ring
    rw [hident, div_lt_one (sq_pos_of_pos hD_pos), hD_sq]
    rcases le_or_gt q 0 with hq | hq
    · rw [max_eq_left hq]; linarith
    · rw [max_eq_right hq.le]; linarith
  constructor <;> nlinarith [norm_nonneg (caseASep08B_embed w).1, norm_nonneg (caseASep08B_embed w).2]

private lemma caseASep08B_const_of_continuous_int_valued {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hint : ∀ t : ℝ, ∃ k : ℤ, φ t = k) (t : ℝ) : φ t = φ 0 := by
  by_contra hne
  obtain ⟨k0, hk0⟩ := hint 0
  obtain ⟨kt, hkt⟩ := hint t
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : φ t < (kt : ℝ) + 1 / 2 ∧ (kt : ℝ) + 1 / 2 < φ 0 := by
      have hktlt : kt < k0 := by exact_mod_cast (by linarith : (kt : ℝ) < k0)
      have hle : (kt : ℝ) + 1 ≤ k0 := by exact_mod_cast (show kt + 1 ≤ k0 by omega)
      constructor <;> linarith
    rcases le_total 0 t with h0t | ht0
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' h0t hφ.continuousOn ⟨hstep.1.le, hstep.2.le⟩
      obtain ⟨m, hm⟩ := hint s
      have h1 : (2 * m : ℤ) = 2 * kt + 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 2 * kt + 1)
      omega
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht0 hφ.continuousOn ⟨hstep.1.le, hstep.2.le⟩
      obtain ⟨m, hm⟩ := hint s
      have h1 : (2 * m : ℤ) = 2 * kt + 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 2 * kt + 1)
      omega
  · have hstep : φ 0 < (k0 : ℝ) + 1 / 2 ∧ (k0 : ℝ) + 1 / 2 < φ t := by
      have hk0lt : k0 < kt := by exact_mod_cast (by linarith : (k0 : ℝ) < kt)
      have hle : (k0 : ℝ) + 1 ≤ kt := by exact_mod_cast (show k0 + 1 ≤ kt by omega)
      constructor <;> linarith
    rcases le_total 0 t with h0t | ht0
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc h0t hφ.continuousOn ⟨hstep.1.le, hstep.2.le⟩
      obtain ⟨m, hm⟩ := hint s
      have h1 : (2 * m : ℤ) = 2 * k0 + 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 2 * k0 + 1)
      omega
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht0 hφ.continuousOn ⟨hstep.1.le, hstep.2.le⟩
      obtain ⟨m, hm⟩ := hint s
      have h1 : (2 * m : ℤ) = 2 * k0 + 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 2 * k0 + 1)
      omega

private lemma caseASep08B_lift_disc_raw (γ : C(ClosedD2, Euc4))
    (hOpen : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → γ u ∉ caseASep08B_Zopen) :
    ∃ (f : C(ClosedD2, caseASep08B_Wcov)), ∀ u : ClosedD2, caseASep08B_projW (f u) = γ u := by
  have hSolid : ∀ u : ClosedD2, (‖euc4FstCLM (γ u)‖ - 2) ^ 2 + ‖euc4SndCLM (γ u)‖ ^ 2 ≤ 1 := by
    intro u
    by_cases hu : ‖(u : Euc 2)‖ < 1
    · have h := hOpen u (mem_ball_zero_iff.mpr hu)
      simp only [caseASep08B_Zopen, Set.mem_ofPred_eq, not_le] at h; exact h.le
    · let seq : ℕ → ClosedD2 := fun n =>
        ⟨(((n + 1 : ℝ) / (n + 2)) • u.1), mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have hle : ((n + 1 : ℝ) / (n + 2)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          nlinarith [mem_closedBall_zero_iff.mp u.2, norm_nonneg (u : Euc 2)])⟩
      have hseq_lt (n : ℕ) : (seq n : Euc 2) ∈ OpenD2 := by
        rw [mem_ball_zero_iff]; change ‖((n + 1 : ℝ) / (n + 2)) • u.1‖ < 1
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hlt : ((n + 1 : ℝ) / (n + 2)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        nlinarith [mem_closedBall_zero_iff.mp u.2, norm_nonneg (u : Euc 2)]
      have hscale : Tendsto (fun n : ℕ => ((n + 1 : ℝ) / (n + 2))) atTop (𝓝 1) := by
        have h1 : (fun n : ℕ => ((n + 1 : ℝ) / (n + 2))) = fun n : ℕ => 1 - 1 / ((n : ℝ) + 2) := by
          ext n; field_simp; ring
        rw [h1]
        have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)).congr fun n => by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
        simpa using tendsto_const_nhds.sub h0
      have hseq_lim : Tendsto seq atTop (𝓝 u) :=
        tendsto_subtype_rng.mpr (by simpa using hscale.smul_const u.1)
      let φ : ClosedD2 → ℝ := fun v => (‖euc4FstCLM (γ v)‖ - 2) ^ 2 + ‖euc4SndCLM (γ v)‖ ^ 2
      have hφ_cont : Continuous φ :=
        (((euc4FstCLM.continuous.comp γ.continuous).norm.sub continuous_const).pow 2).add
          ((euc4SndCLM.continuous.comp γ.continuous).norm.pow 2)
      exact le_of_tendsto (hφ_cont.continuousAt.tendsto.comp hseq_lim)
        (Filter.Eventually.of_forall fun n => by
          have h := hOpen (seq n) (hseq_lt n)
          simp only [caseASep08B_Zopen, Set.mem_ofPred_eq, not_le] at h
          exact h.le)
  let clamp : ℝ × ℝ → ClosedD2 := fun p =>
    let v : Euc 2 := WithLp.toLp 2 ![p.1, p.2]
    ⟨(max 1 ‖v‖)⁻¹ • v, mem_closedBall_zero_iff.mpr (by
      have h1 : 0 < max 1 ‖v‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1.le), inv_mul_le_iff₀ h1, mul_one]
      exact le_max_right 1 ‖v‖)⟩
  have hclamp_cont : Continuous clamp := by
    have hv : Continuous (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.1, p.2] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i <;> [exact continuous_fst; exact continuous_snd])
    exact Continuous.subtype_mk
      (((continuous_const.max hv.norm).inv₀ fun p =>
        (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').smul hv) _
  have hclamp_eq (u : ClosedD2) : clamp (u.1 0, u.1 1) = u := by
    apply Subtype.ext
    have hv : (WithLp.toLp 2 ![u.1 0, u.1 1] : Euc 2) = u.1 := by ext i; fin_cases i <;> rfl
    change (max 1 ‖(WithLp.toLp 2 ![u.1 0, u.1 1] : Euc 2)‖)⁻¹ • (WithLp.toLp 2 ![u.1 0, u.1 1] : Euc 2) = u.1
    rw [hv, max_eq_left (mem_closedBall_zero_iff.mp u.2), inv_one, one_smul]
  let F : ℝ × ℝ → ℂ := fun p => ⟨(γ (clamp p)) 0, (γ (clamp p)) 1⟩
  have hF_cont : Continuous F := by
    have h0 : Continuous (fun p : ℝ × ℝ => (γ (clamp p)) 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp (γ.continuous.comp hclamp_cont)
    have h1 : Continuous (fun p : ℝ × ℝ => (γ (clamp p)) 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1).comp (γ.continuous.comp hclamp_cont)
    exact Complex.continuous_ofReal.comp h0 |>.add
        ((Complex.continuous_ofReal.comp h1).mul (continuous_const (y := Complex.I))) |>.congr
      fun p => by apply Complex.ext <;> simp [F]
  have hF_norm (p : ℝ × ℝ) : ‖F p‖ = ‖euc4FstCLM (γ (clamp p))‖ := by
    have hsq : ‖F p‖ ^ 2 = ‖euc4FstCLM (γ (clamp p))‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [F, euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (F p), norm_nonneg (euc4FstCLM (γ (clamp p)))]
  have hF_ne (p : ℝ × ℝ) : F p ≠ 0 := by
    intro h0
    have h1 := hSolid (clamp p)
    have hn : ‖euc4FstCLM (γ (clamp p))‖ = 0 := by rw [← hF_norm, h0, norm_zero]
    rw [hn] at h1; nlinarith [sq_nonneg ‖euc4SndCLM (γ (clamp p))‖]
  obtain ⟨α, hα_cont, hα_exp⟩ := SwarmV5Close.v5c_exists_rect_angle_lift (a := -1) (b := 1) (c := -1) (d := 1)
    (by norm_num) (by norm_num) hF_cont.continuousOn (fun p _ => hF_ne p)
  have hu_rect (u : ClosedD2) : (u.1 0, u.1 1) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    have h0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u.1 0).trans (mem_closedBall_zero_iff.mp u.2))
    have h1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u.1 1).trans (mem_closedBall_zero_iff.mp u.2))
    exact ⟨h0, h1⟩
  let toRect : ClosedD2 → ℝ × ℝ := fun u => (u.1 0, u.1 1)
  have htoRect_cont : Continuous toRect :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val)
  let f : C(ClosedD2, caseASep08B_Wcov) :=
    ⟨fun u => ⟨(α (toRect u) / Real.pi, ‖euc4FstCLM (γ u)‖ - 2, euc4SndCLM (γ u)), hSolid u⟩,
     Continuous.subtype_mk
       (((hα_cont.comp_continuous htoRect_cont hu_rect).div_const Real.pi).prodMk
         (((euc4FstCLM.continuous.comp γ.continuous).norm.sub continuous_const).prodMk
           (euc4SndCLM.continuous.comp γ.continuous))) _⟩
  refine ⟨f, fun u => ?_⟩
  have hexp := hα_exp (toRect u) (hu_rect u)
  have hF_u : F (toRect u) = ⟨(γ u) 0, (γ u) 1⟩ := by simp [F, toRect, hclamp_eq u]
  have hnorm_u : ‖F (toRect u)‖ = ‖euc4FstCLM (γ u)‖ := by rw [hF_norm, hclamp_eq u]
  rw [hnorm_u, hF_u] at hexp
  have hnorm_pos : 0 < ‖euc4FstCLM (γ u)‖ := by
    have := hSolid u; nlinarith [sq_nonneg ‖euc4SndCLM (γ u)‖]
  have hre := congrArg Complex.re hexp
  have him := congrArg Complex.im hexp
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im] at hre him
  have hpi_mul : Real.pi * (α (toRect u) / Real.pi) = α (toRect u) := mul_div_cancel₀ _ Real.pi_ne_zero
  ext i; fin_cases i
  · change (2 + (‖euc4FstCLM (γ u)‖ - 2)) * Real.cos (Real.pi * (α (toRect u) / Real.pi)) = (γ u) 0
    rw [hpi_mul, hre]; field_simp [hnorm_pos.ne']; ring
  · change (2 + (‖euc4FstCLM (γ u)‖ - 2)) * Real.sin (Real.pi * (α (toRect u) / Real.pi)) = (γ u) 1
    rw [hpi_mul, him]; field_simp [hnorm_pos.ne']; ring
  · rfl
  · rfl

/-- **Exact Separation Theorem in `Euc4`**:
On `(caseASep08B_b0, caseASep08B_b1, caseASep08B_Zopen)`, uncovered `Sub25BInjGlobalWallCrossingCert`
is **PROVABLY EMPTY** (by `CaseASep_08A`, since `C₀, C₁` meet transversely in 2 points), while
covered `CaseASepCoveredWallCrossingCert` is **INHABITED** (forcing EVERY `Z_open`-clear pair of
caps on `b₀, b₁` to intersect!). -/
theorem caseASep_euc4_even_inter_separates_covered_from_uncovered :
    IsEmpty (Sub25BInjGlobalWallCrossingCert caseASep08B_b0 caseASep08B_b1 caseASep08B_Zopen) ∧
    Nonempty (CaseASepCoveredWallCrossingCert caseASep08B_b0 caseASep08B_b1 caseASep08B_Zopen) := by
  refine ⟨caseASep08B_no_uncovered_wallCert, ⟨{
    W_cov := caseASep08B_Wcov
    instTop := inferInstance
    proj := caseASep08B_projW
    hProj_cont := caseASep08B_projW_continuous
    embed := caseASep08B_embed
    hEmbed_cont := caseASep08B_embed_continuous
    hEmbed_proj := fun w₁ w₂ h => congrArg caseASep08B_projW (caseASep08B_embed_injective h)
    hLift1 := fun C₁ h1 => by
      obtain ⟨f₀, hf₀⟩ := caseASep08B_lift_disc_raw C₁.disc.core h1
      let s0 : ClosedD2 → ℝ := fun u => u.1 0 + u.1 0 ^ 2 / 3
      have hbdy_eq (u : ClosedD2) (hu : ‖(u : Euc 2)‖ = 1) :
          C₁.disc.core u = caseASep08B_proj (s0 u) (u.1 0) (u.1 1) 0 := by
        let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu⟩
        have h := C₁.disc.agrees_boundary q
        change C₁.disc.core u = caseASep08B_F0 (handleToEuc4 q.1) at h
        rw [h]; ext i; fin_cases i <;>
          simp [caseASep08B_F0, caseASep08B_proj, handleToEuc4, euc2ProdToEuc4, q, s0]
      have hdiff_int (u : ClosedD2) (hu : ‖(u : Euc 2)‖ = 1) :
          ∃ k : ℤ, ((f₀ u).1.1 - s0 u) / 2 = k := by
        have hEq : caseASep08B_projW (f₀ u) = caseASep08B_proj (s0 u) (u.1 0) (u.1 1) 0 :=
          (hf₀ u).trans (hbdy_eq u hu)
        have hx := caseASep08B_Wcov_x1_bounds (f₀ u)
        have hu0 : -1 ≤ u.1 0 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u.1 0).trans (by linarith))).1
        have hreq : 2 + (f₀ u).1.2.1 = 2 + u.1 0 := by
          have hn := congrArg (fun x : Euc4 => ‖euc4FstCLM x‖) hEq
          rw [caseASep08B_projW, caseASep08B_proj_fst_norm _ _ _ _ (by linarith),
            caseASep08B_proj_fst_norm _ _ _ _ (by linarith)] at hn
          exact hn
        have hrpos : 0 < 2 + u.1 0 := by linarith
        have hcos : Real.cos (Real.pi * (f₀ u).1.1) = Real.cos (Real.pi * s0 u) := by
          have h0 := congrArg (fun x : Euc4 => x 0) hEq
          simp [caseASep08B_projW, caseASep08B_proj] at h0
          rw [hreq] at h0; exact mul_left_cancel₀ hrpos.ne' h0
        have hsin : Real.sin (Real.pi * (f₀ u).1.1) = Real.sin (Real.pi * s0 u) := by
          have h1 := congrArg (fun x : Euc4 => x 1) hEq
          simp [caseASep08B_projW, caseASep08B_proj] at h1
          rw [hreq] at h1; exact mul_left_cancel₀ hrpos.ne' h1
        obtain ⟨k, hk⟩ := caseASep08B_cos_sin_eq_iff.mp ⟨hcos, hsin⟩
        exact ⟨k, by linarith⟩
      let circ : ℝ → ClosedD2 := fun t => ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t], mem_closedBall_zero_iff.mpr (by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]; exact le_rfl)⟩
      have hcirc_norm (t : ℝ) : ‖(circ t : Euc 2)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [circ, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      have hcirc_cont : Continuous circ :=
        Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i => by fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin])) _
      let φ : ℝ → ℝ := fun t => ((f₀ (circ t)).1.1 - s0 (circ t)) / 2
      have hφ_cont : Continuous φ :=
        (((continuous_fst.comp (continuous_subtype_val.comp (f₀.continuous.comp hcirc_cont))).sub
          (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp (continuous_subtype_val.comp hcirc_cont)).add
            ((((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
              (continuous_subtype_val.comp hcirc_cont)).pow 2).div_const 3))).div_const 2)
      obtain ⟨k₀, hk₀⟩ := hdiff_int (circ 0) (hcirc_norm 0)
      let f₁ : C(ClosedD2, caseASep08B_Wcov) :=
        ⟨fun u => ⟨((f₀ u).1.1 - 2 * k₀, (f₀ u).1.2), (f₀ u).2⟩,
         Continuous.subtype_mk
           (((continuous_fst.comp (continuous_subtype_val.comp f₀.continuous)).sub continuous_const).prodMk
             (continuous_snd.comp (continuous_subtype_val.comp f₀.continuous))) _⟩
      refine ⟨f₁, fun u => ?_, fun u hu => ?_⟩
      · have hcs := (caseASep08B_cos_sin_eq_iff (a := (f₀ u).1.1 - 2 * k₀) (b := (f₀ u).1.1)).mpr
          ⟨-k₀, by push_cast; ring⟩
        rw [← hf₀ u]
        change caseASep08B_proj ((f₀ u).1.1 - 2 * k₀) (f₀ u).1.2.1 ((f₀ u).1.2.2 0) ((f₀ u).1.2.2 1) =
          caseASep08B_proj (f₀ u).1.1 (f₀ u).1.2.1 ((f₀ u).1.2.2 0) ((f₀ u).1.2.2 1)
        simp only [caseASep08B_proj, hcs.1, hcs.2]
      · let z : ℂ := ⟨u.1 0, u.1 1⟩
        have hz_norm : ‖z‖ = 1 := by
          have hsq : ‖z‖ ^ 2 = 1 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            have h := EuclideanSpace.norm_sq_eq u.1; rw [hu, one_pow, Fin.sum_univ_two] at h
            simp only [Real.norm_eq_abs, sq_abs] at h; linarith
          nlinarith [norm_nonneg z]
        have hcirc_u : circ (Complex.arg z) = u := by
          apply Subtype.ext; ext i; fin_cases i
          · change Real.cos (Complex.arg z) = u.1 0
            rw [Complex.cos_arg (by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm), hz_norm, div_one]
          · change Real.sin (Complex.arg z) = u.1 1
            rw [Complex.sin_arg, hz_norm, div_one]
        have hφ_eq := caseASep08B_const_of_continuous_int_valued hφ_cont
          (fun t => hdiff_int (circ t) (hcirc_norm t)) (Complex.arg z)
        have hs_eq : (f₁ u).1.1 = s0 u := by
          have h1 : ((f₀ u).1.1 - s0 u) / 2 = k₀ := by rw [← hcirc_u]; exact hφ_eq.trans hk₀
          change (f₀ u).1.1 - 2 * k₀ = s0 u; linarith
        have hEq : caseASep08B_projW (f₁ u) = caseASep08B_proj (s0 u) (u.1 0) (u.1 1) 0 := by
          have hcs := (caseASep08B_cos_sin_eq_iff (a := (f₀ u).1.1 - 2 * k₀) (b := (f₀ u).1.1)).mpr
            ⟨-k₀, by push_cast; ring⟩
          calc caseASep08B_projW (f₁ u) = caseASep08B_projW (f₀ u) := by
                change caseASep08B_proj ((f₀ u).1.1 - 2 * k₀) (f₀ u).1.2.1 ((f₀ u).1.2.2 0) ((f₀ u).1.2.2 1) =
                  caseASep08B_proj (f₀ u).1.1 (f₀ u).1.2.1 ((f₀ u).1.2.2 0) ((f₀ u).1.2.2 1)
                simp only [caseASep08B_proj, hcs.1, hcs.2]
            _ = C₁.disc.core u := hf₀ u
            _ = caseASep08B_proj (s0 u) (u.1 0) (u.1 1) 0 := hbdy_eq u hu
        have hx := caseASep08B_Wcov_x1_bounds (f₁ u)
        have hu0 : -1 ≤ u.1 0 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u.1 0).trans (by linarith))).1
        have hx1_eq : (f₁ u).1.2.1 = u.1 0 := by
          have hn := congrArg (fun x : Euc4 => ‖euc4FstCLM x‖) hEq
          rw [caseASep08B_projW, caseASep08B_proj_fst_norm _ _ _ _ (by linarith),
            caseASep08B_proj_fst_norm _ _ _ _ (by linarith)] at hn; linarith
        have hy0_eq : (f₁ u).1.2.2 0 = u.1 1 := by
          have := congrArg (fun x : Euc4 => x 2) hEq; simpa [caseASep08B_projW, caseASep08B_proj] using this
        have hy1_eq : (f₁ u).1.2.2 1 = 0 := by
          have := congrArg (fun x : Euc4 => x 3) hEq; simpa [caseASep08B_projW, caseASep08B_proj] using this
        have hden : 1 + u.1 0 / 3 ≠ 0 := by linarith
        have ht_eq : (f₁ u).1.1 / (1 + (f₁ u).1.2.1 / 3) = u.1 0 := by
          rw [hs_eq, hx1_eq, div_eq_iff hden]; dsimp [s0]; ring
        unfold caseASep08B_embed; dsimp only
        rw [ht_eq, hx1_eq, hy0_eq, hy1_eq, sub_self, max_self, add_zero, Real.sqrt_one]
        refine Prod.ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
    hLift2 := fun C₂ h2 => by
      obtain ⟨f₀, hf₀⟩ := caseASep08B_lift_disc_raw C₂.disc.core h2
      let s1 : ClosedD2 → ℝ := fun v => v.1 0 - v.1 0 ^ 2 / 3
      have hbdy_eq (v : ClosedD2) (hv : ‖(v : Euc 2)‖ = 1) :
          C₂.disc.core v = caseASep08B_proj (s1 v) (-v.1 0) 0 (v.1 1) := by
        let q : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv⟩
        have h := C₂.disc.agrees_boundary q
        change C₂.disc.core v = caseASep08B_F1 (handleToEuc4 q.1) at h
        rw [h]; ext i; fin_cases i <;>
          simp [caseASep08B_F1, caseASep08B_proj, handleToEuc4, euc2ProdToEuc4, q, s1]
      have hdiff_int (v : ClosedD2) (hv : ‖(v : Euc 2)‖ = 1) :
          ∃ k : ℤ, ((f₀ v).1.1 - s1 v) / 2 = k := by
        have hEq : caseASep08B_projW (f₀ v) = caseASep08B_proj (s1 v) (-v.1 0) 0 (v.1 1) :=
          (hf₀ v).trans (hbdy_eq v hv)
        have hx := caseASep08B_Wcov_x1_bounds (f₀ v)
        have hv0 : v.1 0 ≤ 1 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans (by linarith))).2
        have hreq : 2 + (f₀ v).1.2.1 = 2 + (-v.1 0) := by
          have hn := congrArg (fun x : Euc4 => ‖euc4FstCLM x‖) hEq
          rw [caseASep08B_projW, caseASep08B_proj_fst_norm _ _ _ _ (by linarith),
            caseASep08B_proj_fst_norm _ _ _ _ (by linarith)] at hn
          exact hn
        have hrpos : 0 < 2 + (-v.1 0) := by linarith
        have hcos : Real.cos (Real.pi * (f₀ v).1.1) = Real.cos (Real.pi * s1 v) := by
          have h0 := congrArg (fun x : Euc4 => x 0) hEq
          simp [caseASep08B_projW, caseASep08B_proj] at h0
          rw [hreq] at h0; exact mul_left_cancel₀ hrpos.ne' h0
        have hsin : Real.sin (Real.pi * (f₀ v).1.1) = Real.sin (Real.pi * s1 v) := by
          have h1 := congrArg (fun x : Euc4 => x 1) hEq
          simp [caseASep08B_projW, caseASep08B_proj] at h1
          rw [hreq] at h1; exact mul_left_cancel₀ hrpos.ne' h1
        obtain ⟨k, hk⟩ := caseASep08B_cos_sin_eq_iff.mp ⟨hcos, hsin⟩
        exact ⟨k, by linarith⟩
      let circ : ℝ → ClosedD2 := fun t => ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t], mem_closedBall_zero_iff.mpr (by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]; exact le_rfl)⟩
      have hcirc_norm (t : ℝ) : ‖(circ t : Euc 2)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [circ, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      have hcirc_cont : Continuous circ :=
        Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i => by fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin])) _
      let φ : ℝ → ℝ := fun t => ((f₀ (circ t)).1.1 - s1 (circ t)) / 2
      have hφ_cont : Continuous φ :=
        (((continuous_fst.comp (continuous_subtype_val.comp (f₀.continuous.comp hcirc_cont))).sub
          (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp (continuous_subtype_val.comp hcirc_cont)).sub
            ((((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
              (continuous_subtype_val.comp hcirc_cont)).pow 2).div_const 3))).div_const 2)
      obtain ⟨k₀, hk₀⟩ := hdiff_int (circ 0) (hcirc_norm 0)
      let f₂ : C(ClosedD2, caseASep08B_Wcov) :=
        ⟨fun v => ⟨((f₀ v).1.1 - 2 * k₀, (f₀ v).1.2), (f₀ v).2⟩,
         Continuous.subtype_mk
           (((continuous_fst.comp (continuous_subtype_val.comp f₀.continuous)).sub continuous_const).prodMk
             (continuous_snd.comp (continuous_subtype_val.comp f₀.continuous))) _⟩
      refine ⟨f₂, fun v => ?_, fun v hv => ?_⟩
      · have hcs := (caseASep08B_cos_sin_eq_iff (a := (f₀ v).1.1 - 2 * k₀) (b := (f₀ v).1.1)).mpr
          ⟨-k₀, by push_cast; ring⟩
        rw [← hf₀ v]
        change caseASep08B_proj ((f₀ v).1.1 - 2 * k₀) (f₀ v).1.2.1 ((f₀ v).1.2.2 0) ((f₀ v).1.2.2 1) =
          caseASep08B_proj (f₀ v).1.1 (f₀ v).1.2.1 ((f₀ v).1.2.2 0) ((f₀ v).1.2.2 1)
        simp only [caseASep08B_proj, hcs.1, hcs.2]
      · let z : ℂ := ⟨v.1 0, v.1 1⟩
        have hz_norm : ‖z‖ = 1 := by
          have hsq : ‖z‖ ^ 2 = 1 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            have h := EuclideanSpace.norm_sq_eq v.1; rw [hv, one_pow, Fin.sum_univ_two] at h
            simp only [Real.norm_eq_abs, sq_abs] at h; linarith
          nlinarith [norm_nonneg z]
        have hcirc_v : circ (Complex.arg z) = v := by
          apply Subtype.ext; ext i; fin_cases i
          · change Real.cos (Complex.arg z) = v.1 0
            rw [Complex.cos_arg (by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm), hz_norm, div_one]
          · change Real.sin (Complex.arg z) = v.1 1
            rw [Complex.sin_arg, hz_norm, div_one]
        have hφ_eq := caseASep08B_const_of_continuous_int_valued hφ_cont
          (fun t => hdiff_int (circ t) (hcirc_norm t)) (Complex.arg z)
        have hs_eq : (f₂ v).1.1 = s1 v := by
          have h1 : ((f₀ v).1.1 - s1 v) / 2 = k₀ := by rw [← hcirc_v]; exact hφ_eq.trans hk₀
          change (f₀ v).1.1 - 2 * k₀ = s1 v; linarith
        have hEq : caseASep08B_projW (f₂ v) = caseASep08B_proj (s1 v) (-v.1 0) 0 (v.1 1) := by
          have hcs := (caseASep08B_cos_sin_eq_iff (a := (f₀ v).1.1 - 2 * k₀) (b := (f₀ v).1.1)).mpr
            ⟨-k₀, by push_cast; ring⟩
          calc caseASep08B_projW (f₂ v) = caseASep08B_projW (f₀ v) := by
                change caseASep08B_proj ((f₀ v).1.1 - 2 * k₀) (f₀ v).1.2.1 ((f₀ v).1.2.2 0) ((f₀ v).1.2.2 1) =
                  caseASep08B_proj (f₀ v).1.1 (f₀ v).1.2.1 ((f₀ v).1.2.2 0) ((f₀ v).1.2.2 1)
                simp only [caseASep08B_proj, hcs.1, hcs.2]
            _ = C₂.disc.core v := hf₀ v
            _ = caseASep08B_proj (s1 v) (-v.1 0) 0 (v.1 1) := hbdy_eq v hv
        have hx := caseASep08B_Wcov_x1_bounds (f₂ v)
        have hv0 : v.1 0 ≤ 1 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans (by linarith))).2
        have hx1_eq : (f₂ v).1.2.1 = -v.1 0 := by
          have hn := congrArg (fun x : Euc4 => ‖euc4FstCLM x‖) hEq
          rw [caseASep08B_projW, caseASep08B_proj_fst_norm _ _ _ _ (by linarith),
            caseASep08B_proj_fst_norm _ _ _ _ (by linarith)] at hn; linarith
        have hy0_eq : (f₂ v).1.2.2 0 = 0 := by
          have := congrArg (fun x : Euc4 => x 2) hEq; simpa [caseASep08B_projW, caseASep08B_proj] using this
        have hy1_eq : (f₂ v).1.2.2 1 = v.1 1 := by
          have := congrArg (fun x : Euc4 => x 3) hEq; simpa [caseASep08B_projW, caseASep08B_proj] using this
        have hden : 1 + (-v.1 0) / 3 ≠ 0 := by linarith
        have ht_eq : (f₂ v).1.1 / (1 + (f₂ v).1.2.1 / 3) = v.1 0 := by
          rw [hs_eq, hx1_eq, div_eq_iff hden]; dsimp [s1]; ring
        unfold caseASep08B_embed; dsimp only
        rw [ht_eq, hx1_eq, hy0_eq, hy1_eq, neg_sq, sub_self, max_self, add_zero, Real.sqrt_one]
        refine Prod.ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
    hWall := caseASep08B_embed_hWall }⟩⟩

end CoveredLiftAndSeparation

#print axioms caseASep_euc4_even_inter_separates_covered_from_uncovered

end Poincare4DModern.Core
