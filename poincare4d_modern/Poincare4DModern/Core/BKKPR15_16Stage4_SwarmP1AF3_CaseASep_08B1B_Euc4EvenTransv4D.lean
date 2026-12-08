import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B1_CoveredCertAndModelCaps4D

/-!
# CaseASep Module 08B1B: Exact 2-Point Transverse Count & Uncovered Wall-Cert Exclusion in `Euc4`
(`BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B1B_Euc4EvenTransv4D`)

Proves `caseASep08B_no_uncovered_wallCert`: `caseASep08B_C0.disc.core` and `caseASep08B_C1.disc.core`
meet transversely in EXACTLY 2 points (`u = v = 0` and `u = (u_*, 0), v = (-u_*, 0)` with
`u_* = (-3 + √21) / 2 ∈ (0, 1)`), hence by `CaseASep_08A`:
`IsEmpty (Sub25BInjGlobalWallCrossingCert caseASep08B_b0 caseASep08B_b1 caseASep08B_Zopen)`.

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

section Euc4EvenTransv

lemma caseASep08B_C0_open_disj_Zopen (u : ClosedD2) (hu : (u : Euc 2) ∈ OpenD2) :
    caseASep08B_C0.disc.core u ∉ caseASep08B_Zopen := by
  have hu1 : ‖(u : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hu
  have hu0 : |u.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u.1 0).trans hu1.le
  have hsq : u.1 0 ^ 2 + u.1 1 ^ 2 < 1 := by
    have h := EuclideanSpace.norm_sq_eq u.1
    rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    nlinarith [norm_nonneg (u : Euc 2)]
  change ¬ (1 ≤ (‖euc4FstCLM (caseASep08B_proj (u.1 0 + u.1 0 ^ 2 / 3) (u.1 0 + 0 / 8) (u.1 1) (0 / 8))‖ - 2) ^ 2 +
    ‖euc4SndCLM (caseASep08B_proj (u.1 0 + u.1 0 ^ 2 / 3) (u.1 0 + 0 / 8) (u.1 1) (0 / 8))‖ ^ 2)
  rw [caseASep08B_proj_fst_norm _ _ _ _ (by linarith [(abs_le.mp hu0).1]), caseASep08B_proj_snd_sq]
  linarith

lemma caseASep08B_C1_open_disj_Zopen (v : ClosedD2) (hv : (v : Euc 2) ∈ OpenD2) :
    caseASep08B_C1.disc.core v ∉ caseASep08B_Zopen := by
  have hv1 : ‖(v : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hv
  have hv0 : |v.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv1.le
  have hsq : v.1 0 ^ 2 + v.1 1 ^ 2 < 1 := by
    have h := EuclideanSpace.norm_sq_eq v.1
    rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    nlinarith [norm_nonneg (v : Euc 2)]
  change ¬ (1 ≤ (‖euc4FstCLM (caseASep08B_proj (v.1 0 - v.1 0 ^ 2 / 3) (-v.1 0 + 0 / 8) (0 / 8) (v.1 1))‖ - 2) ^ 2 +
    ‖euc4SndCLM (caseASep08B_proj (v.1 0 - v.1 0 ^ 2 / 3) (-v.1 0 + 0 / 8) (0 / 8) (v.1 1))‖ ^ 2)
  rw [caseASep08B_proj_fst_norm _ _ _ _ (by linarith [(abs_le.mp hv0).2]), caseASep08B_proj_snd_sq]
  linarith

/-- Second intersection coordinate `u_* = (-3 + √21) / 2 ∈ (0, 1)`. -/
def caseASep08B_uStar : ℝ := (-3 + Real.sqrt 21) / 2

lemma caseASep08B_uStar_bounds : 0 < caseASep08B_uStar ∧ caseASep08B_uStar < 1 := by
  unfold caseASep08B_uStar
  have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 21 := Real.sqrt_nonneg 21
  constructor <;> nlinarith

/-- Explicit transverse intersection count: `C₀.core` and `C₁.core` meet transversely in EXACTLY 2
points (`u = v = 0` and `u = (u_*, 0), v = (-u_*, 0)`), hence `IsEmpty (Sub25BInjGlobalWallCrossingCert)`. -/
theorem caseASep08B_no_uncovered_wallCert :
    IsEmpty (Sub25BInjGlobalWallCrossingCert caseASep08B_b0 caseASep08B_b1 caseASep08B_Zopen) := by
  have huStar := caseASep08B_uStar_bounds
  let u₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let u₁ : ClosedD2 := ⟨WithLp.toLp 2 ![caseASep08B_uStar, 0], mem_closedBall_zero_iff.mpr (by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, add_zero, Real.sqrt_sq huStar.1.le]; exact huStar.2.le)⟩
  let v₁ : ClosedD2 := ⟨WithLp.toLp 2 ![-caseASep08B_uStar, 0], mem_closedBall_zero_iff.mpr (by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, neg_sq, zero_pow two_ne_zero, add_zero, Real.sqrt_sq huStar.1.le]; exact huStar.2.le)⟩
  have hHit_iff (u v : ClosedD2) :
      caseASep08B_C0.disc.core u = caseASep08B_C1.disc.core v ↔
        (u, v) = (u₀, u₀) ∨ (u, v) = (u₁, v₁) := by
    have hu0 : |u.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u.1 0).trans (mem_closedBall_zero_iff.mp u.2)
    have hv0 : |v.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans (mem_closedBall_zero_iff.mp v.2)
    constructor
    · intro hEq
      have hu1 : u.1 1 = 0 := by
        have := congrArg (fun x : Euc4 => x 2) hEq
        change u.1 1 = (0 : ℝ) / 8 at this
        linarith
      have hv1 : v.1 1 = 0 := by
        have := congrArg (fun x : Euc4 => x 3) hEq
        change (0 : ℝ) / 8 = v.1 1 at this
        linarith
      have hr : 2 + u.1 0 = 2 - v.1 0 := by
        have hn := congrArg (fun x : Euc4 => ‖euc4FstCLM x‖) hEq
        change ‖euc4FstCLM (caseASep08B_proj (u.1 0 + u.1 0 ^ 2 / 3) (u.1 0 + 0 / 8) (u.1 1) (0 / 8))‖ =
          ‖euc4FstCLM (caseASep08B_proj (v.1 0 - v.1 0 ^ 2 / 3) (-v.1 0 + 0 / 8) (0 / 8) (v.1 1))‖ at hn
        rw [caseASep08B_proj_fst_norm _ _ _ _ (by linarith [(abs_le.mp hu0).1]),
          caseASep08B_proj_fst_norm _ _ _ _ (by linarith [(abs_le.mp hv0).2])] at hn
        linarith
      have hvu : v.1 0 = -u.1 0 := by linarith
      have hrpos : 0 < 2 + u.1 0 := by linarith [(abs_le.mp hu0).1]
      have hcos : Real.cos (Real.pi * (u.1 0 + u.1 0 ^ 2 / 3)) = Real.cos (Real.pi * (v.1 0 - v.1 0 ^ 2 / 3)) := by
        have h0 := congrArg (fun x : Euc4 => x 0) hEq
        change (2 + (u.1 0 + 0 / 8)) * Real.cos _ = (2 + (-v.1 0 + 0 / 8)) * Real.cos _ at h0
        rw [show 2 + (-v.1 0 + 0 / 8) = 2 + (u.1 0 + 0 / 8) by linarith] at h0
        exact mul_left_cancel₀ (by linarith) h0
      have hsin : Real.sin (Real.pi * (u.1 0 + u.1 0 ^ 2 / 3)) = Real.sin (Real.pi * (v.1 0 - v.1 0 ^ 2 / 3)) := by
        have h1 := congrArg (fun x : Euc4 => x 1) hEq
        change (2 + (u.1 0 + 0 / 8)) * Real.sin _ = (2 + (-v.1 0 + 0 / 8)) * Real.sin _ at h1
        rw [show 2 + (-v.1 0 + 0 / 8) = 2 + (u.1 0 + 0 / 8) by linarith] at h1
        exact mul_left_cancel₀ (by linarith) h1
      obtain ⟨k, hk⟩ := caseASep08B_cos_sin_eq_iff.mp ⟨hcos, hsin⟩
      have hdiff : 2 * u.1 0 + 2 * u.1 0 ^ 2 / 3 = 2 * (k : ℝ) := by rw [hvu] at hk; linarith
      have hk_lo : -1 < (k : ℝ) := by nlinarith [(abs_le.mp hu0).1, (abs_le.mp hu0).2]
      have hk_hi : (k : ℝ) < 2 := by nlinarith [(abs_le.mp hu0).1, (abs_le.mp hu0).2]
      have hk01 : k = 0 ∨ k = 1 := by
        have h1 : -1 < k := by exact_mod_cast hk_lo
        have h2 : k < 2 := by exact_mod_cast hk_hi
        omega
      rcases hk01 with rfl | rfl
      · left
        have hu00 : u.1 0 = 0 := by nlinarith [(abs_le.mp hu0).1]
        exact Prod.ext
          (Subtype.ext (by ext i; fin_cases i <;> simp [u₀] <;> linarith))
          (Subtype.ext (by ext i; fin_cases i <;> simp [u₀] <;> linarith))
      · right
        have hsq21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
        have hpos21 : 0 ≤ Real.sqrt 21 := Real.sqrt_nonneg 21
        have hu0s : u.1 0 = caseASep08B_uStar := by
          unfold caseASep08B_uStar; nlinarith [(abs_le.mp hu0).1]
        exact Prod.ext
          (Subtype.ext (by ext i; fin_cases i <;> simp [u₁] <;> linarith))
          (Subtype.ext (by ext i; fin_cases i <;> simp [v₁] <;> linarith))
    · rintro (h | h)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        change caseASep08B_proj (u₀.1 0 + u₀.1 0 ^ 2 / 3) (u₀.1 0 + 0 / 8) (u₀.1 1) (0 / 8) =
          caseASep08B_proj (u₀.1 0 - u₀.1 0 ^ 2 / 3) (-u₀.1 0 + 0 / 8) (0 / 8) (u₀.1 1)
        ext i; fin_cases i <;> simp [caseASep08B_proj, u₀]
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        have hsq21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
        have hcs := (caseASep08B_cos_sin_eq_iff
          (a := caseASep08B_uStar + caseASep08B_uStar ^ 2 / 3)
          (b := -caseASep08B_uStar - (-caseASep08B_uStar) ^ 2 / 3)).mpr
          ⟨1, by unfold caseASep08B_uStar; nlinarith⟩
        change caseASep08B_proj (u₁.1 0 + u₁.1 0 ^ 2 / 3) (u₁.1 0 + 0 / 8) (u₁.1 1) (0 / 8) =
          caseASep08B_proj (v₁.1 0 - v₁.1 0 ^ 2 / 3) (-v₁.1 0 + 0 / 8) (0 / 8) (v₁.1 1)
        ext i; fin_cases i <;> simp [caseASep08B_proj, u₁, v₁, hcs.1, hcs.2]
  have hS_eq : {p : ClosedD2 × ClosedD2 | caseASep08B_C0.disc.core p.1 = caseASep08B_C1.disc.core p.2} =
      {(u₀, u₀), (u₁, v₁)} := by
    ext ⟨u, v⟩; exact hHit_iff u v
  have hFin : {p : ClosedD2 × ClosedD2 | caseASep08B_C0.disc.core p.1 = caseASep08B_C1.disc.core p.2}.Finite := by
    rw [hS_eq]; exact (Set.finite_singleton _).insert _
  have hEven : Even {p : ClosedD2 × ClosedD2 | caseASep08B_C0.disc.core p.1 = caseASep08B_C1.disc.core p.2}.ncard := by
    rw [hS_eq, Set.ncard_pair (fun h => by
      have h0 := congrArg (fun p : ClosedD2 × ClosedD2 => p.1.1 0) h
      simp [u₀, u₁] at h0; linarith [huStar.1])]
    exact ⟨1, rfl⟩
  have hTransv : ∀ u v : ClosedD2, caseASep08B_C0.disc.core u = caseASep08B_C1.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D caseASep08B_C0.disc) (discCoreMap4D caseASep08B_C1.disc) u.1 v.1 := by
    intro u v hEq _
    have hcases := (hHit_iff u v).mp hEq
    have hvu : v.1 0 = -u.1 0 := by rcases hcases with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> simp [u₀, u₁, v₁]
    have hu0 : |u.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u.1 0).trans (mem_closedBall_zero_iff.mp u.2)
    have hcs_eq : Real.cos (Real.pi * (u.1 0 + u.1 0 ^ 2 / 3)) = Real.cos (Real.pi * (v.1 0 - v.1 0 ^ 2 / 3)) ∧
        Real.sin (Real.pi * (u.1 0 + u.1 0 ^ 2 / 3)) = Real.sin (Real.pi * (v.1 0 - v.1 0 ^ 2 / 3)) := by
      rcases hcases with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · simp [u₀]
      · have hsq21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
        exact caseASep08B_cos_sin_eq_iff.mpr ⟨1, by simp [u₁, v₁]; unfold caseASep08B_uStar; nlinarith⟩
    let emb0 : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod 0)
    have hfd0 := HasFDerivAt.comp u.1 (caseASep08B_F0_hasFDerivAt (emb0 u.1)) emb0.hasFDerivAt
    have hfd1 := HasFDerivAt.comp v.1 (caseASep08B_F1_hasFDerivAt (emb0 v.1)) emb0.hasFDerivAt
    rw [eq_top_iff]; intro z _
    let r := 2 + u.1 0
    let θ := Real.pi * (u.1 0 + u.1 0 ^ 2 / 3)
    let lam := Real.pi * (1 + 2 * u.1 0 / 3)
    have hrpos : 0 < r := by dsimp [r]; linarith [(abs_le.mp hu0).1]
    have hlam_pos : 0 < lam := mul_pos Real.pi_pos (by linarith [(abs_le.mp hu0).1])
    let p_val := z 0 * Real.cos θ + z 1 * Real.sin θ
    let q_val := (-z 0 * Real.sin θ + z 1 * Real.cos θ) / (r * lam)
    let a : Euc 2 := WithLp.toLp 2 ![(p_val + q_val) / 2, z 2]
    let b : Euc 2 := WithLp.toLp 2 ![(q_val - p_val) / 2, z 3]
    refine Submodule.mem_sup.mpr ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, ?_⟩
    change fderiv ℝ (caseASep08B_F0 ∘ emb0) u.1 a + fderiv ℝ (caseASep08B_F1 ∘ emb0) v.1 b = z
    rw [hfd0.fderiv, hfd1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hcs1 := Real.cos_sq_add_sin_sq θ
    have hEq_r : 2 + u.1 0 = r := rfl
    have hEq_l : Real.pi * (1 + 2 * u.1 0 / 3) = lam := rfl
    have hEq_t : Real.pi * (u.1 0 + u.1 0 ^ 2 / 3) = θ := rfl
    ext i; fin_cases i
    · simp [emb0, euc2ProdToEuc4CLM, euc2ProdToEuc4, EuclideanSpace.equiv, EuclideanSpace.proj, a, b]
      rw [← hcs_eq.1, ← hcs_eq.2, hvu]
      simp only [neg_neg, mul_neg, neg_div, sub_neg_eq_add, hEq_r, hEq_l, hEq_t]
      conv_rhs => rw [← mul_one (z 0), ← hcs1]
      dsimp only [p_val, q_val]
      field_simp [hrpos.ne', hlam_pos.ne']; ring
    · simp [emb0, euc2ProdToEuc4CLM, euc2ProdToEuc4, EuclideanSpace.equiv, EuclideanSpace.proj, a, b]
      rw [← hcs_eq.1, ← hcs_eq.2, hvu]
      simp only [neg_neg, mul_neg, neg_div, sub_neg_eq_add, hEq_r, hEq_l, hEq_t]
      conv_rhs => rw [← mul_one (z 1), ← hcs1]
      dsimp only [p_val, q_val]
      field_simp [hrpos.ne', hlam_pos.ne']; ring
    · simp [emb0, euc2ProdToEuc4CLM, euc2ProdToEuc4, EuclideanSpace.equiv, EuclideanSpace.proj, a, b]
    · simp [emb0, euc2ProdToEuc4CLM, euc2ProdToEuc4, EuclideanSpace.equiv, EuclideanSpace.proj, a, b]
  exact caseASep_no_globalWallCrossing_of_even_transverse_caps
    caseASep08B_C0 caseASep08B_C1 caseASep08B_C0_open_disj_Zopen caseASep08B_C1_open_disj_Zopen
    hFin hTransv hEven

end Euc4EvenTransv

#print axioms caseASep08B_no_uncovered_wallCert

end Poincare4DModern.Core
