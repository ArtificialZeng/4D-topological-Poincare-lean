/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03B1_OpenTorSeamAndGeneralAngleBridge4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# No-Backtrack Corridor Geometry (`SwP1Wire_03C2A0`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C2A0_NoBacktrackPathGeom4D`)

Compact (`≤ 24 KB`) geometric core for `SwP1Wire_03C2A`: constructs `P_base`, `P_far`,
`K_ang`, `K_far` at height `5/8` clearing `{s_dir * (exitCoord - exitAng) ≤ 0 ∧ |otherCoord - otherAng| ≤ 1/16}`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Mid-level `φ` coordinate for `03C2A0` corridor: `-s_dir * (3/2)` when `|φ_exit| ≥ 7/4` (clears `B±` boxes
in `[-5/4, -3/4]`), else `-s_dir * (5/8)`. -/
def swP1Wire03C2A0YMid (isB sgn : Bool) (φ_exit : ℝ) : ℝ :=
  if isB then φ_exit
  else if sgn then (if φ_exit ≤ -(7 / 4 : ℝ) then -(3 / 2 : ℝ) else -(5 / 8 : ℝ))
  else (if (7 / 4 : ℝ) ≤ φ_exit then (3 / 2 : ℝ) else (5 / 8 : ℝ))

/-- Fixed polygonal angle corridor independent of `a_tgt` (`#604` §4 sibling-`Z_adapt` clearance). -/
def swP1Wire03C2A0Corridor (isB sgn : Bool) (θ_exit φ_exit : ℝ) : Set (Euc 2) :=
  {a : Euc 2 |
    (if isB then a 1 = φ_exit ∧ (if sgn then a 0 ≤ -(5 / 8 : ℝ) else -(5 / 8 : ℝ) ≤ a 0)
     else a 0 = θ_exit ∧
       (if sgn then a 1 ≤ swP1Wire03C2A0YMid false true φ_exit
        else swP1Wire03C2A0YMid false false φ_exit ≤ a 1)) ∨
    (isB = false ∧ a 1 = swP1Wire03C2A0YMid false sgn φ_exit) ∨
    (a 0 = -(5 / 8 : ℝ) ∧ |a 1| ≤ max |swP1Wire03C2A0YMid isB sgn φ_exit| (5 / 8 : ℝ)) ∨
    |a 1| ≤ 5 / 8}

/-- Fixed no-backtrack polygonal corridors `P_base`, `P_far`, and compacts `K_far ⊆ K_ang ⊆ O_good ∩ O_extra`. -/
theorem swP1Wire03C2A0_noBacktrack_pathCompacts
    (isB sgn : Bool) (θ_exit φ_exit : ℝ) (a_tgt : Euc 2) {r_turn_cap : ℝ}
    (hrturn0 : 0 < r_turn_cap)
    (hθ_lo : -Real.pi + 3 / 8 ≤ θ_exit) (hθ_hi : θ_exit ≤ 7 / 16)
    (hφ_lt : |φ_exit| < Real.pi - 1 / 4)
    (hNoBack :
      (isB = false → (sgn = true → φ_exit ≤ -(3 / 4)) ∧ (sgn = false → (3 / 4) ≤ φ_exit)) ∧
      (isB = true → (sgn = true → θ_exit ≤ -(3 / 4)) ∧ (sgn = false → -(1 / 2) ≤ θ_exit ∧ (3 / 4) ≤ |φ_exit|)))
    (ht0 : |a_tgt 0| ≤ 7 / 16) (ht1 : |a_tgt 1| ≤ 7 / 16)
    (ht_out : (1 / 16 : ℝ) < ‖rotAngle2D (a_tgt 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D (a_tgt 1) torusBaseE0 - torusBaseE0‖ ^ 2)
    (O_extra : Set (Euc 2)) (hOex_open : IsOpen O_extra)
    (hOex_cor : ∀ a ∈ swP1Wire03C2A0Corridor isB sgn θ_exit φ_exit,
      |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 → a ∈ O_extra) :
    let a_start : Euc 2 := WithLp.toLp 2 ![θ_exit, φ_exit]
    let s_dir : ℝ := if sgn then 1 else -1
    let exitAng : ℝ := if isB then θ_exit else φ_exit
    let otherAng : ℝ := if isB then φ_exit else θ_exit
    let seg : Euc 2 → Euc 2 → Set (Euc 2) := fun u v => (fun t : ℝ => (1 - t) • u + t • v) '' Icc (0 : ℝ) 1
    ∃ (r_b d_far r_far : ℝ) (p₀_far p_pre p₁ p₂ p₃ : Euc 2) (P_base P_far : Set (Euc 2)),
      let K_ang : Set (Euc 2) := Metric.cthickening (r_b / 2) P_base
      let K_far : Set (Euc 2) := Metric.cthickening r_far P_far
      0 < r_b ∧ 0 < d_far ∧ d_far ≤ r_turn_cap / 4 ∧ d_far ≤ r_b / 8 ∧ d_far ≤ 1 / 32 ∧
      0 < r_far ∧ r_far ≤ d_far / 2 ∧ r_far ≤ 1 / 32 ∧
      p₀_far = (if isB then WithLp.toLp 2 ![θ_exit + s_dir * d_far, φ_exit]
                else WithLp.toLp 2 ![θ_exit, φ_exit + s_dir * d_far]) ∧
      IsCompact P_base ∧ IsCompact P_far ∧ a_start ∈ P_base ∧
      seg p₀_far p_pre ⊆ P_far ∧ seg p_pre p₁ ⊆ P_far ∧ seg p₁ p₂ ⊆ P_far ∧ seg p₂ p₃ ⊆ P_far ∧ seg p₃ a_tgt ⊆ P_far ∧
      K_far ⊆ Metric.thickening (r_b / 2) P_base ∧
      (∀ a ∈ K_ang, |a 0| < Real.pi - 1 / 8 ∧ |a 1| < Real.pi - 1 / 8 ∧
        (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 ∧
        (⟨rotAngle2D (a 0) torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1) ∉
          s31cParTorusBadThetaCl ∧ a ∈ O_extra) ∧
      (∀ a ∈ K_far, 0 < s_dir * ((if isB then a 0 else a 1) - exitAng) ∨
        (1 / 16 : ℝ) < |(if isB then a 1 else a 0) - otherAng|) := by
  intro a_start s_dir exitAng otherAng seg
  have hpi := Real.pi_gt_three
  have hsdir_abs : |s_dir| = 1 := by dsimp only [s_dir]; cases sgn <;> norm_num
  let s_y : ℝ := if 0 ≤ a_tgt 1 then 1 else -1
  let y_mid : ℝ := swP1Wire03C2A0YMid isB sgn φ_exit
  let p_pre : Euc 2 := if isB then WithLp.toLp 2 ![-(5 / 8 : ℝ), φ_exit] else WithLp.toLp 2 ![θ_exit, y_mid]
  let p₁ : Euc 2 := WithLp.toLp 2 ![-(5 / 8 : ℝ), y_mid]
  let p₂ : Euc 2 := WithLp.toLp 2 ![-(5 / 8 : ℝ), s_y * (5 / 8 : ℝ)]
  let p₃ : Euc 2 := WithLp.toLp 2 ![a_tgt 0, s_y * (5 / 8 : ℝ)]
  let P_base : Set (Euc 2) := seg a_start p_pre ∪ seg p_pre p₁ ∪ seg p₁ p₂ ∪ seg p₂ p₃ ∪ seg p₃ a_tgt
  have hseg_cpt : ∀ u v : Euc 2, IsCompact (seg u v) := fun u v =>
    isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const))
  have hPbase_cpt : IsCompact P_base :=
    ((((hseg_cpt a_start p_pre).union (hseg_cpt p_pre p₁)).union (hseg_cpt p₁ p₂)).union (hseg_cpt p₂ p₃)).union (hseg_cpt p₃ a_tgt)
  let O_good : Set (Euc 2) :=
    {a : Euc 2 | |a 0| < Real.pi - 1 / 8 ∧ |a 1| < Real.pi - 1 / 8 ∧
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 ∧
      (⟨rotAngle2D (a 0) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1) ∉
        s31cParTorusBadThetaCl}
  have hO_open : IsOpen O_good := by
    have hc0 : Continuous (fun a : Euc 2 => a 0) := (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous
    have hc1 : Continuous (fun a : Euc 2 => a 1) := (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous
    have hrot : ∀ f : Euc 2 → ℝ, Continuous f → Continuous (fun a : Euc 2 => rotAngle2D (f a) torusBaseE0) := fun f hf => by
      have hEq : (fun a : Euc 2 => rotAngle2D (f a) torusBaseE0) =
          fun a => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (f a), Real.sin (f a)] := by
        funext a; ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0]
      rw [hEq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i; exact Real.continuous_cos.comp hf; exact Real.continuous_sin.comp hf)
    exact (isOpen_lt hc0.abs continuous_const).inter ((isOpen_lt hc1.abs continuous_const).inter
      ((isOpen_lt continuous_const ((((hrot _ hc0).sub continuous_const).norm.pow 2).add
        (((hrot _ hc1).sub continuous_const).norm.pow 2))).inter
        (isClosed_s31cParTorusBadThetaCl.isOpen_compl.preimage (Continuous.subtype_mk (hrot _ hc0) _))))
  have hsy_abs : |s_y * (5 / 8 : ℝ)| = 5 / 8 := by dsimp only [s_y]; split_ifs <;> norm_num
  have hsy58 : -(5 / 8 : ℝ) ≤ s_y * (5 / 8 : ℝ) ∧ s_y * (5 / 8 : ℝ) ≤ 5 / 8 := by dsimp only [s_y]; split_ifs <;> norm_num
  have hPbase_sub : P_base ⊆ O_good ∩ O_extra := by
    have hJ : ∀ a : Euc 2, -Real.pi + 3 / 8 ≤ a 0 → a 0 ≤ 7 / 16 → |a 1| < Real.pi - 1 / 8 →
        (1 / 2 : ℝ) ≤ |a 0| ∨ (1 / 2 : ℝ) ≤ |a 1| → a ∈ swP1Wire03C2A0Corridor isB sgn θ_exit φ_exit →
        a ∈ O_good ∩ O_extra := fun a ha0l ha0h ha1 hout' hcor => by
      have ha0 : |a 0| < Real.pi - 1 / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hna : (1 / 2 : ℝ) ≤ ‖a‖ := by
        rcases hout' with h | h
        · exact h.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a 0)
        · exact h.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a 1)
      have hq := sub24Prot_04C_jordan_outside_puncture (by linarith) (by linarith) hna
      exact ⟨⟨ha0, ha1, hq, swP1Wire02_goodTheta_of_mem_Icc ha0l ha0h⟩, hOex_cor a hcor ha0 ha1 hq⟩
    have hym_A_neg : isB = false → sgn = true → -(3 / 2 : ℝ) ≤ y_mid ∧ y_mid ≤ -(5 / 8 : ℝ) ∧ φ_exit + 1 / 8 ≤ y_mid := by
      intro hB hS; have hφ := (hNoBack.1 hB).1 hS
      dsimp only [y_mid, swP1Wire03C2A0YMid]; rw [hB, hS]; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with h74 <;> exact ⟨by linarith, by linarith, by linarith⟩
    have hym_A_pos : isB = false → sgn = false → (5 / 8 : ℝ) ≤ y_mid ∧ y_mid ≤ 3 / 2 ∧ y_mid + 1 / 8 ≤ φ_exit := by
      intro hB hS; have hφ := (hNoBack.1 hB).2 hS
      dsimp only [y_mid, swP1Wire03C2A0YMid]; rw [hB, hS]; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with h74 <;> exact ⟨by linarith, by linarith, by linarith⟩
    rintro a ((((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · cases isB
      · have ha0 : ((1 - t) • a_start + t • p_pre) 0 = θ_exit := by simp [p_pre, a_start]; ring
        have ha1 : ((1 - t) • a_start + t • p_pre) 1 = (1 - t) * φ_exit + t * y_mid := by simp [p_pre, a_start]
        have hab := abs_lt.mp hφ_lt; cases sgn
        · have hy := hym_A_pos rfl rfl
          have hge : y_mid ≤ ((1 - t) • a_start + t • p_pre) 1 := by rw [ha1]; nlinarith only [ht.1, ht.2, hy.2.2]
          have hlt : |((1 - t) • a_start + t • p_pre) 1| < Real.pi - 1 / 8 := by
            rw [abs_of_nonneg (by linarith [hy.1])]; rw [ha1]; nlinarith only [ht.1, ht.2, hab.2, hy.2.1, hpi]
          exact hJ _ (by rw [ha0]; exact hθ_lo) (by rw [ha0]; exact hθ_hi) hlt
            (Or.inr (by rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.1]))
            (Or.inl (by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨ha0, hge⟩))
        · have hy := hym_A_neg rfl rfl
          have hle : ((1 - t) • a_start + t • p_pre) 1 ≤ y_mid := by rw [ha1]; nlinarith only [ht.1, ht.2, hy.2.2]
          have hlt : |((1 - t) • a_start + t • p_pre) 1| < Real.pi - 1 / 8 := by
            rw [abs_of_neg (by linarith [hy.2.1])]; rw [ha1]; nlinarith only [ht.1, ht.2, hab.1, hy.1, hpi]
          exact hJ _ (by rw [ha0]; exact hθ_lo) (by rw [ha0]; exact hθ_hi) hlt
            (Or.inr (by rw [abs_of_neg (by linarith [hy.2.1])]; linarith [hy.2.1]))
            (Or.inl (by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨ha0, hle⟩))
      · have ha0 : ((1 - t) • a_start + t • p_pre) 0 = (1 - t) * θ_exit + t * -(5 / 8 : ℝ) := by simp [p_pre, a_start]
        have ha1 : ((1 - t) • a_start + t • p_pre) 1 = φ_exit := by simp [p_pre, a_start]; ring
        cases sgn
        · have hθ := (hNoBack.2 rfl).2 rfl
          exact hJ _ (by rw [ha0]; nlinarith only [ht.1, ht.2, hθ_lo, hpi]) (by rw [ha0]; nlinarith only [ht.1, ht.2, hθ_hi])
            (by rw [ha1]; linarith) (Or.inr (by rw [ha1]; linarith [hθ.2]))
            (Or.inl (by simp only [↓reduceIte, Bool.false_eq_true]; exact ⟨ha1, by rw [ha0]; nlinarith only [ht.1, ht.2, hθ.1]⟩))
        · have hθ := (hNoBack.2 rfl).1 rfl
          exact hJ _ (by rw [ha0]; nlinarith only [ht.1, ht.2, hθ_lo, hpi]) (by rw [ha0]; nlinarith only [ht.1, ht.2, hθ_hi])
            (by rw [ha1]; linarith) (Or.inl (by rw [ha0, abs_of_neg (by nlinarith only [ht.1, ht.2, hθ])]; nlinarith only [ht.1, ht.2, hθ]))
            (Or.inl (by simp only [↓reduceIte]; exact ⟨ha1, by rw [ha0]; nlinarith only [ht.1, ht.2, hθ]⟩))
    · cases isB
      · have ha0 : ((1 - t) • p_pre + t • p₁) 0 = (1 - t) * θ_exit + t * -(5 / 8 : ℝ) := by simp [p_pre, p₁]
        have ha1 : ((1 - t) • p_pre + t • p₁) 1 = y_mid := by simp [p_pre, p₁]; ring
        have h1b : (5 / 8 : ℝ) ≤ |y_mid| ∧ |y_mid| ≤ 3 / 2 := by
          cases sgn
          · have hy := hym_A_pos rfl rfl; rw [abs_of_nonneg (by linarith [hy.1])]; exact ⟨hy.1, hy.2.1⟩
          · have hy := hym_A_neg rfl rfl; rw [abs_of_neg (by linarith [hy.2.1])]; exact ⟨by linarith [hy.2.1], by linarith [hy.1]⟩
        exact hJ _ (by rw [ha0]; nlinarith only [ht.1, ht.2, hθ_lo, hpi]) (by rw [ha0]; nlinarith only [ht.1, ht.2, hθ_hi])
          (by rw [ha1]; linarith [h1b.2]) (Or.inr (by rw [ha1]; linarith [h1b.1])) (Or.inr (Or.inl ⟨rfl, ha1⟩))
      · have ha0 : ((1 - t) • p_pre + t • p₁) 0 = -(5 / 8 : ℝ) := by simp [p_pre, p₁]; ring
        have ha1 : ((1 - t) • p_pre + t • p₁) 1 = φ_exit := by simp [p_pre, p₁, y_mid, swP1Wire03C2A0YMid]; ring
        exact hJ _ (by rw [ha0]; linarith) (by rw [ha0]; norm_num) (by rw [ha1]; linarith)
          (Or.inl (by rw [ha0]; norm_num)) (Or.inr (Or.inr (Or.inl ⟨ha0, by rw [ha1]; exact le_max_left _ _⟩)))
    · have ha0 : ((1 - t) • p₁ + t • p₂) 0 = -(5 / 8 : ℝ) := by simp [p₁, p₂]; ring
      have ha1 : ((1 - t) • p₁ + t • p₂) 1 = (1 - t) * y_mid + t * (s_y * (5 / 8 : ℝ)) := by simp [p₁, p₂]
      have h1cor : |((1 - t) • p₁ + t • p₂) 1| ≤ max |y_mid| (5 / 8 : ℝ) := by
        rw [ha1]
        have h1 : |y_mid| ≤ max |y_mid| (5 / 8) := le_max_left _ _; have h2 : (5 / 8 : ℝ) ≤ max |y_mid| (5 / 8) := le_max_right _ _
        have hab1 := abs_le.mp h1
        exact abs_le.mpr ⟨by nlinarith only [ht.1, ht.2, hab1.1, hsy58.1, h2], by nlinarith only [ht.1, ht.2, hab1.2, hsy58.2, h2]⟩
      have h1lt : |((1 - t) • p₁ + t • p₂) 1| < Real.pi - 1 / 8 := by
        refine h1cor.trans_lt (max_lt ?_ (by linarith))
        cases isB
        · cases sgn
          · have hy := hym_A_pos rfl rfl; rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2.1]
          · have hy := hym_A_neg rfl rfl; rw [abs_of_neg (by linarith [hy.2.1])]; linarith [hy.1]
        · dsimp only [y_mid, swP1Wire03C2A0YMid]; simp only [↓reduceIte]; linarith
      exact hJ _ (by rw [ha0]; linarith) (by rw [ha0]; norm_num) h1lt (Or.inl (by rw [ha0]; norm_num))
        (Or.inr (Or.inr (Or.inl ⟨ha0, h1cor⟩)))
    · have ha0 : ((1 - t) • p₂ + t • p₃) 0 = (1 - t) * -(5 / 8 : ℝ) + t * a_tgt 0 := by simp [p₂, p₃]
      have ha1 : ((1 - t) • p₂ + t • p₃) 1 = s_y * (5 / 8 : ℝ) := by simp [p₂, p₃]; ring
      have ht0' := abs_le.mp ht0
      exact hJ _ (by rw [ha0]; nlinarith only [ht.1, ht.2, ht0'.1, hpi]) (by rw [ha0]; nlinarith only [ht.1, ht.2, ht0'.2])
        (by rw [ha1, hsy_abs]; linarith) (Or.inr (by rw [ha1, hsy_abs]; norm_num)) (Or.inr (Or.inr (Or.inr (by rw [ha1, hsy_abs]))))
    · have ha0 : ((1 - t) • p₃ + t • a_tgt) 0 = a_tgt 0 := by simp [p₃]; ring
      have ha1 : ((1 - t) • p₃ + t • a_tgt) 1 = (1 - t) * (s_y * (5 / 8 : ℝ)) + t * a_tgt 1 := by simp [p₃]
      have ht0' := abs_le.mp ht0
      have hsy_same : |a_tgt 1| ≤ |((1 - t) • p₃ + t • a_tgt) 1| ∧ |((1 - t) • p₃ + t • a_tgt) 1| ≤ 5 / 8 := by
        rw [ha1]; dsimp only [s_y]; split_ifs with h0
        · rw [one_mul, abs_of_nonneg h0, abs_of_nonneg (by nlinarith only [ht.1, ht.2, h0])]
          exact ⟨by nlinarith only [ht.1, ht.2, (abs_le.mp ht1).2], by nlinarith only [ht.1, ht.2, (abs_le.mp ht1).2]⟩
        · push Not at h0; rw [abs_of_neg h0, abs_of_nonpos (by nlinarith only [ht.1, ht.2, h0])]
          exact ⟨by nlinarith only [ht.1, ht.2, (abs_le.mp ht1).1], by nlinarith only [ht.1, ht.2, (abs_le.mp ht1).1]⟩
      have hsin_le : ‖rotAngle2D (a_tgt 1) torusBaseE0 - torusBaseE0‖ ^ 2 ≤
          ‖rotAngle2D (((1 - t) • p₃ + t • a_tgt) 1) torusBaseE0 - torusBaseE0‖ ^ 2 := by
        have hsq : ∀ x : ℝ, ‖rotAngle2D x torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos x := fun x => by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rotAngle2D_torusBaseE0]
          simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          have hsc := Real.sin_sq_add_cos_sq x; nlinarith only [hsc]
        rw [hsq, hsq, ← Real.cos_abs (a_tgt 1), ← Real.cos_abs (((1 - t) • p₃ + t • a_tgt) 1)]
        have hcos := Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, ht1.trans (by linarith)⟩ ⟨abs_nonneg _, hsy_same.2.trans (by linarith)⟩ hsy_same.1
        linarith
      have ha0lt : |((1 - t) • p₃ + t • a_tgt) 0| < Real.pi - 1 / 8 := by rw [ha0]; linarith [ht0]
      have ha1lt : |((1 - t) • p₃ + t • a_tgt) 1| < Real.pi - 1 / 8 := by linarith [hsy_same.2, hpi]
      have hq : (1 / 16 : ℝ) < ‖rotAngle2D (((1 - t) • p₃ + t • a_tgt) 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (((1 - t) • p₃ + t • a_tgt) 1) torusBaseE0 - torusBaseE0‖ ^ 2 := by rw [ha0]; linarith [ht_out]
      exact ⟨⟨ha0lt, ha1lt, hq, by rw [ha0]; exact swP1Wire02_goodTheta_of_mem_Icc (by linarith [ht0'.1]) ht0'.2⟩,
        hOex_cor _ (Or.inr (Or.inr (Or.inr hsy_same.2))) ha0lt ha1lt hq⟩
  obtain ⟨r_b, hrb0, hrb_sub⟩ := hPbase_cpt.exists_thickening_subset_open (hO_open.inter hOex_open) hPbase_sub
  let d_far : ℝ := min (r_turn_cap / 4) (min (r_b / 8) (1 / 32))
  have hdfar0 : 0 < d_far := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hdfar_rb : d_far ≤ r_b / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hdfar_32 : d_far ≤ 1 / 32 := (min_le_right _ _).trans (min_le_right _ _)
  let r_far : ℝ := min (d_far / 2) (1 / 32)
  have hrfar0 : 0 < r_far := lt_min (half_pos hdfar0) (by norm_num)
  let p₀_far : Euc 2 := if isB then WithLp.toLp 2 ![θ_exit + s_dir * d_far, φ_exit]
    else WithLp.toLp 2 ![θ_exit, φ_exit + s_dir * d_far]
  let P_far : Set (Euc 2) := seg p₀_far p_pre ∪ seg p_pre p₁ ∪ seg p₁ p₂ ∪ seg p₂ p₃ ∪ seg p₃ a_tgt
  have hPfar_cpt : IsCompact P_far :=
    ((((hseg_cpt p₀_far p_pre).union (hseg_cpt p_pre p₁)).union (hseg_cpt p₁ p₂)).union (hseg_cpt p₂ p₃)).union (hseg_cpt p₃ a_tgt)
  have hPfar_near_base : ∀ b ∈ P_far, ∃ c ∈ P_base, dist b c ≤ d_far := by
    have hnorm2 : ∀ x y : ℝ, ‖WithLp.toLp 2 ![x, y]‖ ≤ |x| + |y| := fun x y => by
      have hsq : ‖WithLp.toLp 2 ![x, y]‖ ^ 2 = x ^ 2 + y ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![x, y]), abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y]
    rintro b ((((⟨t, ht, rfl⟩ | h) | h) | h) | h)
    · refine ⟨(1 - t) • a_start + t • p_pre, Or.inl (Or.inl (Or.inl (Or.inl ⟨t, ht, rfl⟩))), ?_⟩
      rw [dist_eq_norm, show ((1 - t) • p₀_far + t • p_pre) - ((1 - t) • a_start + t • p_pre) = (1 - t) • (p₀_far - a_start) by module,
        norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
      have h0 : ‖p₀_far - a_start‖ ≤ d_far := by
        have hEq : p₀_far - a_start = if isB then WithLp.toLp 2 ![s_dir * d_far, 0] else WithLp.toLp 2 ![0, s_dir * d_far] := by
          cases isB <;> (ext i; fin_cases i <;> simp [p₀_far, a_start])
        rw [hEq]; cases isB
        · exact (hnorm2 _ _).trans (by rw [abs_zero, zero_add, abs_mul, hsdir_abs, one_mul, abs_of_pos hdfar0])
        · exact (hnorm2 _ _).trans (by rw [abs_zero, add_zero, abs_mul, hsdir_abs, one_mul, abs_of_pos hdfar0])
      nlinarith only [h0, ht.1, ht.2, norm_nonneg (p₀_far - a_start)]
    · exact ⟨b, Or.inl (Or.inl (Or.inl (Or.inr h))), by rw [dist_self]; exact hdfar0.le⟩
    · exact ⟨b, Or.inl (Or.inl (Or.inr h)), by rw [dist_self]; exact hdfar0.le⟩
    · exact ⟨b, Or.inl (Or.inr h), by rw [dist_self]; exact hdfar0.le⟩
    · exact ⟨b, Or.inr h, by rw [dist_self]; exact hdfar0.le⟩
  have hPfar_sep : ∀ b ∈ P_far, d_far ≤ s_dir * ((if isB then b 0 else b 1) - exitAng) ∨
      (1 / 8 : ℝ) ≤ |(if isB then b 1 else b 0) - otherAng| := by
    have ht0' := abs_le.mp ht0; have ht1' := abs_le.mp ht1
    have hym_sep_neg : isB = false → sgn = true → y_mid ≤ -(5 / 8 : ℝ) ∧ φ_exit + 1 / 8 ≤ y_mid := by
      intro hB hS; have hφ := (hNoBack.1 hB).1 hS
      dsimp only [y_mid, swP1Wire03C2A0YMid]; rw [hB, hS]; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hym_sep_pos : isB = false → sgn = false → (5 / 8 : ℝ) ≤ y_mid ∧ y_mid + 1 / 8 ≤ φ_exit := by
      intro hB hS; have hφ := (hNoBack.1 hB).2 hS
      dsimp only [y_mid, swP1Wire03C2A0YMid]; rw [hB, hS]; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    rintro b ((((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · left; cases isB <;> cases sgn
      · have hy := hym_sep_pos rfl rfl
        simp only [Bool.false_eq_true, ↓reduceIte, p₀_far, p_pre, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hy.2, hdfar_32]
      · have hy := hym_sep_neg rfl rfl
        simp only [Bool.false_eq_true, ↓reduceIte, p₀_far, p_pre, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hy.2, hdfar_32]
      · have hθ := (hNoBack.2 rfl).2 rfl
        simp only [Bool.false_eq_true, ↓reduceIte, p₀_far, p_pre, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hθ.1, hdfar_32]
      · have hθ := (hNoBack.2 rfl).1 rfl
        simp only [↓reduceIte, p₀_far, p_pre, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hθ, hdfar_32]
    · left; cases isB <;> cases sgn
      · have hy := hym_sep_pos rfl rfl
        simp only [Bool.false_eq_true, ↓reduceIte, p_pre, p₁, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hy.2, hdfar_32]
      · have hy := hym_sep_neg rfl rfl
        simp only [Bool.false_eq_true, ↓reduceIte, p_pre, p₁, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hy.2, hdfar_32]
      · have hθ := (hNoBack.2 rfl).2 rfl
        simp only [Bool.false_eq_true, ↓reduceIte, p_pre, p₁, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hθ.1, hdfar_32]
      · have hθ := (hNoBack.2 rfl).1 rfl
        simp only [↓reduceIte, p_pre, p₁, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hθ, hdfar_32]
    · left; cases isB <;> cases sgn
      · have hy := hym_sep_pos rfl rfl
        simp only [Bool.false_eq_true, ↓reduceIte, p₁, p₂, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hy.1, hy.2, hsy58.2, hdfar_32]
      · have hy := hym_sep_neg rfl rfl
        simp only [Bool.false_eq_true, ↓reduceIte, p₁, p₂, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hy.1, hy.2, hsy58.1, hdfar_32]
      · have hθ := (hNoBack.2 rfl).2 rfl
        simp only [Bool.false_eq_true, ↓reduceIte, p₁, p₂, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hθ.1, hdfar_32]
      · have hθ := (hNoBack.2 rfl).1 rfl
        simp only [↓reduceIte, p₁, p₂, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hθ, hdfar_32]
    · cases isB <;> cases sgn
      · left; have hφ := (hNoBack.1 rfl).2 rfl
        simp only [Bool.false_eq_true, ↓reduceIte, p₂, p₃, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hφ, hsy58.2, hdfar_32]
      · left; have hφ := (hNoBack.1 rfl).1 rfl
        simp only [Bool.false_eq_true, ↓reduceIte, p₂, p₃, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hφ, hsy58.1, hdfar_32]
      · right; have hφ := (hNoBack.2 rfl).2 rfl
        have h1 : ((1 - t) • p₂ + t • p₃) 1 = s_y * (5 / 8 : ℝ) := by simp [p₂, p₃]; ring
        simp only [↓reduceIte, otherAng]; rw [h1]
        have htri := abs_sub_abs_le_abs_sub φ_exit (s_y * (5 / 8 : ℝ)); rw [abs_sub_comm, hsy_abs] at htri; linarith [hφ.2]
      · left; have hθ := (hNoBack.2 rfl).1 rfl
        simp only [↓reduceIte, p₂, p₃, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hθ, ht0'.1, hdfar_32]
    · cases isB <;> cases sgn
      · left; have hφ := (hNoBack.1 rfl).2 rfl
        simp only [Bool.false_eq_true, ↓reduceIte, p₃, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hφ, hsy58.2, ht1'.2, hdfar_32]
      · left; have hφ := (hNoBack.1 rfl).1 rfl
        simp only [Bool.false_eq_true, ↓reduceIte, p₃, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hφ, hsy58.1, ht1'.1, hdfar_32]
      · right; have hφ := (hNoBack.2 rfl).2 rfl
        have h1 : |((1 - t) • p₃ + t • a_tgt) 1| ≤ 5 / 8 := by
          have hv : ((1 - t) • p₃ + t • a_tgt) 1 = (1 - t) * (s_y * (5 / 8 : ℝ)) + t * a_tgt 1 := by simp [p₃]
          rw [hv]; exact abs_le.mpr ⟨by nlinarith only [ht.1, ht.2, hsy58.1, ht1'.1], by nlinarith only [ht.1, ht.2, hsy58.2, ht1'.2]⟩
        simp only [↓reduceIte, otherAng]
        have htri := abs_sub_abs_le_abs_sub φ_exit (((1 - t) • p₃ + t • a_tgt) 1); rw [abs_sub_comm] at htri; linarith [hφ.2]
      · left; have hθ := (hNoBack.2 rfl).1 rfl
        simp only [↓reduceIte, p₃, s_dir, exitAng, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; nlinarith only [ht.1, ht.2, hθ, ht0'.1, hdfar_32]
  have hPfar_ne : P_far.Nonempty := ⟨p₀_far, Or.inl (Or.inl (Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩)))⟩
  have hExNear : ∀ a ∈ Metric.cthickening r_far P_far, ∃ b ∈ P_far, dist a b ≤ r_far := fun a ha => by
    obtain ⟨b, hbP, hbmin⟩ := hPfar_cpt.exists_isMinOn hPfar_ne (continuous_const.dist continuous_id).continuousOn
    have hinf : Metric.infDist a P_far ≤ r_far :=
      ENNReal.toReal_le_of_le_ofReal hrfar0.le (Metric.mem_cthickening_iff.mp ha)
    exact ⟨b, hbP, ((Metric.le_infDist hPfar_ne).mpr fun y hy => hbmin hy).trans hinf⟩
  refine ⟨r_b, d_far, r_far, p₀_far, p_pre, p₁, p₂, p₃, P_base, P_far,
    hrb0, hdfar0, min_le_left _ _, hdfar_rb, hdfar_32, hrfar0, min_le_left _ _, min_le_right _ _, rfl,
    hPbase_cpt, hPfar_cpt, Or.inl (Or.inl (Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩))),
    fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h))), fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h))),
    fun _ h => Or.inl (Or.inl (Or.inr h)), fun _ h => Or.inl (Or.inr h), fun _ h => Or.inr h, fun a ha => ?_,
    fun a ha => let h := ((Metric.cthickening_subset_thickening' hrb0 (half_lt_self hrb0) P_base).trans hrb_sub) ha;
      ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩,
    fun a ha => ?_⟩
  · obtain ⟨b, hbP, hdb⟩ := hExNear a ha
    obtain ⟨c, hcP, hdc⟩ := hPfar_near_base b hbP
    have hrf_le : r_far ≤ d_far / 2 := min_le_left _ _
    exact Metric.mem_thickening_iff.mpr ⟨c, hcP, (dist_triangle a b c).trans_lt (by linarith)⟩
  · obtain ⟨b, hbP, hdb⟩ := hExNear a ha
    rw [dist_eq_norm] at hdb
    have hd0 : |a 0 - b 0| ≤ r_far := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (a - b) 0).trans hdb
    have hd1 : |a 1 - b 1| ≤ r_far := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (a - b) 1).trans hdb
    have hrf1 : r_far ≤ d_far / 2 := min_le_left _ _; have hrf2 : r_far ≤ 1 / 32 := min_le_right _ _
    rcases hPfar_sep b hbP with h1 | h2
    · left; cases isB <;> cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte, s_dir] at h1 ⊢
      · linarith [(abs_le.mp hd1).2]
      · linarith [(abs_le.mp hd1).1]
      · linarith [(abs_le.mp hd0).2]
      · linarith [(abs_le.mp hd0).1]
    · right; cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      · have htri := abs_sub_abs_le_abs_sub (b 0 - otherAng) (b 0 - a 0)
        rw [show (b 0 - otherAng) - (b 0 - a 0) = a 0 - otherAng by ring, abs_sub_comm (b 0) (a 0)] at htri; linarith
      · have htri := abs_sub_abs_le_abs_sub (b 1 - otherAng) (b 1 - a 1)
        rw [show (b 1 - otherAng) - (b 1 - a 1) = a 1 - otherAng by ring, abs_sub_comm (b 1) (a 1)] at htri; linarith

#print axioms swP1Wire03C2A0_noBacktrack_pathCompacts

end Poincare4DModern.Core
