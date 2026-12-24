import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1F_SingleHitRibbonFinish4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #20 v5 — Frontier #2 Stage 2 Single-Hit Open-Ball-2 Ribbon Finish (`Part6C2b_SingleHitBall2Finish4D`)

Exact open-ball refinement of `Part1F.swarmW13_singleHit_finish{B,A}` retaining the strict
`hKrib_b2 : K_rib ⊆ Metric.ball (0 : Euc4) 2` witness already returned by
`Part1C.swarmW13_exists_ribPushoff{B,A}_euc4`, yielding
`Supp_h ⊆ D.Supp01 ∪ C.scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ symRibBox{B,A})`
to match `SwarmV5FinalM1Pre.ribBox_avoid_*` verbatim without editing any frozen file.

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section SingleHitBall2Finish

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma p6c2b_neg34_norm :
    ‖(WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)‖ = 3 / 4 := by
  have hsq : ‖(WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
    rw [norm_sq_toLp2]; norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)]

private lemma p6c2b_symSphere_core_capB
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    {q : SphereS2} (hB : symRadSqB q.1 ≤ 1 / 64) :
    ∃ (u_q v_q : ClosedD2),
      ‖(u_q : Euc 2)‖ ^ 2 = 64 * symRadSqB q.1 ∧
      ‖(v_q : Euc 2)‖ = ε / η_M ∧
      S.sphere.core q = M_B.framing (u_q, v_q) := by
  obtain ⟨hz, hax0, hrad⟩ := sphereS2_of_symRadSqB_le (hB.trans (by norm_num))
  have hss : symSignSmooth (q.1 2) = symSign (q.1 2) := symSignSmooth_eq_symSign (by linarith)
  let u : Euc 2 := WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 1]
  let v : Euc 2 := WithLp.toLp 2 ![0, symSign (q.1 2) * (ε / η_M)]
  have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqB q.1 := by rw [norm_sq_toLp2, hrad]; ring
  have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
  have hv_norm : ‖v‖ = ε / η_M := by
    have hsq : ‖v‖ ^ 2 = (ε / η_M) ^ 2 := by
      rw [norm_sq_toLp2]
      have hs : symSign (q.1 2) ^ 2 = 1 := by
        rw [← sq_abs (symSign (q.1 2)), abs_symSign, one_pow]
      nlinarith
    have hdiv : 0 ≤ ε / η_M := div_nonneg hε0.le hηM.le
    nlinarith [norm_nonneg v]
  have hv_le : ‖v‖ ≤ 1 := by
    rw [hv_norm, div_le_one hηM]; linarith [S.ε_bound, S.η_pos]
  let u_q : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu_le⟩
  let v_q : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩
  refine ⟨u_q, v_q, hu_sq, hv_norm, ?_⟩
  change S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = M_B.framing (u_q, v_q)
  rw [S.capB_agree q ⟨0, mem_closedBall_self zero_le_one⟩ hB, ← M_B.extMap_eq (u_q, v_q)]
  congr 1
  have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
  ext i; fin_cases i <;> simp [symCapArgB, handleToEuc4, euc2ProdToEuc4, mkEuc4, u_q, v_q, u, v, hcl0, hax0, hss]

private lemma p6c2b_symSphere_core_capA
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    {q : SphereS2} (hA : symRadSqA q.1 ≤ 1 / 64) :
    ∃ (u_q v_q : ClosedD2),
      ‖(u_q : Euc 2)‖ ^ 2 = 64 * symRadSqA q.1 ∧
      ‖(v_q : Euc 2)‖ = ε / η_M ∧
      S.sphere.core q = M_A.framing (u_q, v_q) := by
  obtain ⟨hy, hax0, hrad⟩ := sphereS2_of_symRadSqA_le (hA.trans (by norm_num))
  have hss : symSignSmooth (q.1 1) = symSign (q.1 1) := symSignSmooth_eq_symSign (by linarith)
  let u : Euc 2 := WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 2]
  let v : Euc 2 := WithLp.toLp 2 ![0, symSign (q.1 1) * (ε / η_M)]
  have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqA q.1 := by rw [norm_sq_toLp2, hrad]; ring
  have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
  have hv_norm : ‖v‖ = ε / η_M := by
    have hsq : ‖v‖ ^ 2 = (ε / η_M) ^ 2 := by
      rw [norm_sq_toLp2]
      have hs : symSign (q.1 1) ^ 2 = 1 := by
        rw [← sq_abs (symSign (q.1 1)), abs_symSign, one_pow]
      nlinarith
    have hdiv : 0 ≤ ε / η_M := div_nonneg hε0.le hηM.le
    nlinarith [norm_nonneg v]
  have hv_le : ‖v‖ ≤ 1 := by
    rw [hv_norm, div_le_one hηM]; linarith [S.ε_bound, S.η_pos]
  let u_q : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu_le⟩
  let v_q : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩
  refine ⟨u_q, v_q, hu_sq, hv_norm, ?_⟩
  change S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = M_A.framing (u_q, v_q)
  rw [S.capA_agree q ⟨0, mem_closedBall_self zero_le_one⟩ hA, ← M_A.extMap_eq (u_q, v_q)]
  congr 1
  have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
  ext i; fin_cases i <;> simp [symCapArgA, handleToEuc4, euc2ProdToEuc4, mkEuc4, u_q, v_q, u, v, hcl0, hax0, hss]

private lemma p6c2b_symSphere_core_model_of_ge
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p))
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    {q : SphereS2} (hB : 1 / 256 ≤ symRadSqB q.1) (hA : 1 / 256 ≤ symRadSqA q.1) :
    S.sphere.core q = C.scaledEmbed (symCore ε q.1) := by
  by_cases hB1 : symRadSqB q.1 ≤ 1 / 64
  · obtain ⟨u_q, v_q, hu_sq, _, hEq⟩ := p6c2b_symSphere_core_capB hε0 hηM S hB1
    have hu_ge : 1 / 2 ≤ ‖(u_q : Euc 2)‖ := by nlinarith [norm_nonneg (u_q : Euc 2)]
    obtain ⟨hz, hax0, _⟩ := sphereS2_of_symRadSqB_le (hB1.trans (by norm_num))
    have hss : symSignSmooth (q.1 2) = symSign (q.1 2) := symSignSmooth_eq_symSign (by linarith)
    rw [hEq, hMB_col (u_q, v_q) hu_ge]
    have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
    let u : Euc 2 := WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 1]
    let v : Euc 2 := WithLp.toLp 2 ![0, symSign (q.1 2) * (ε / η_M)]
    have hu_le : ‖u‖ ≤ 1 := by
      have : ‖u‖ ^ 2 = 64 * symRadSqB q.1 := by
        rw [norm_sq_toLp2, (sphereS2_of_symRadSqB_le (hB1.trans (by norm_num))).2.2]; ring
      nlinarith [norm_nonneg u]
    have hv_le : ‖v‖ ≤ 1 := by
      have hs : symSign (q.1 2) ^ 2 = 1 := by rw [← sq_abs (symSign (q.1 2)), abs_symSign, one_pow]
      have hsq : ‖v‖ ^ 2 = (ε / η_M) ^ 2 := by rw [norm_sq_toLp2]; nlinarith
      have hdiv : ε / η_M ≤ 1 := (div_le_one hηM).mpr (by linarith [S.ε_bound, S.η_pos])
      nlinarith [norm_nonneg v, div_nonneg hε0.le hηM.le]
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)
    have hp_ge : 1 / 2 ≤ ‖(p.1 : Euc 2)‖ := by
      have : ‖u‖ ^ 2 = 64 * symRadSqB q.1 := by
        rw [norm_sq_toLp2, (sphereS2_of_symRadSqB_le (hB1.trans (by norm_num))).2.2]; ring
      nlinarith [norm_nonneg u]
    have hsc : S.sphere.core q = M_B.framing p := by
      change S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = M_B.framing p
      rw [S.capB_agree q ⟨0, mem_closedBall_self zero_le_one⟩ hB1, ← M_B.extMap_eq p]
      congr 1; ext i; fin_cases i <;> simp [symCapArgB, handleToEuc4, euc2ProdToEuc4, mkEuc4, p, u, v, hcl0, hax0, hss]
    rw [← hMB_col (u_q, v_q) hu_ge, ← hEq, hsc, hMB_col p hp_ge]
    congr 1
    rw [show symCore ε q.1 = symModel ε S.η (q.1, 0) from (symModel_zero ε S.η q.1).symm,
      symModel_eq_capB q 0 hz.le]
    ext i; fin_cases i <;> simp [symFlatMeridianB, p, u, v]; field_simp [hηM.ne']
  · push Not at hB1
    by_cases hA1 : symRadSqA q.1 ≤ 1 / 64
    · obtain ⟨hy, hax0, hrad⟩ := sphereS2_of_symRadSqA_le (hA1.trans (by norm_num))
      have hss : symSignSmooth (q.1 1) = symSign (q.1 1) := symSignSmooth_eq_symSign (by linarith)
      have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
      let u : Euc 2 := WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 2]
      let v : Euc 2 := WithLp.toLp 2 ![0, symSign (q.1 1) * (ε / η_M)]
      have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqA q.1 := by rw [norm_sq_toLp2, hrad]; ring
      have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
      have hv_le : ‖v‖ ≤ 1 := by
        have hs : symSign (q.1 1) ^ 2 = 1 := by rw [← sq_abs (symSign (q.1 1)), abs_symSign, one_pow]
        have hsq : ‖v‖ ^ 2 = (ε / η_M) ^ 2 := by rw [norm_sq_toLp2]; nlinarith
        have hdiv : ε / η_M ≤ 1 := (div_le_one hηM).mpr (by linarith [S.ε_bound, S.η_pos])
        nlinarith [norm_nonneg v, div_nonneg hε0.le hηM.le]
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)
      have hp_ge : 1 / 2 ≤ ‖(p.1 : Euc 2)‖ := by nlinarith [norm_nonneg u]
      have hsc : S.sphere.core q = M_A.framing p := by
        change S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = M_A.framing p
        rw [S.capA_agree q ⟨0, mem_closedBall_self zero_le_one⟩ hA1, ← M_A.extMap_eq p]
        congr 1; ext i; fin_cases i <;> simp [symCapArgA, handleToEuc4, euc2ProdToEuc4, mkEuc4, p, u, v, hcl0, hax0, hss]
      rw [hsc, hMA_col p hp_ge]
      congr 1
      rw [show symCore ε q.1 = symModel ε S.η (q.1, 0) from (symModel_zero ε S.η q.1).symm,
        symModel_eq_capA q 0 hy.le]
      ext i; fin_cases i <;> simp [symFlatMeridianA, p, u, v]; field_simp [hηM.ne']
    · push Not at hA1
      change S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [S.model_agree q ⟨0, mem_closedBall_self zero_le_one⟩ (by linarith) (by linarith), symModel_zero]

private lemma p6c2b_symCore_B_collar_forced_eps {ε : ℝ} (hε0 : 0 < ε) {q : SphereS2}
    {z : Euc4} (hEq : z = symCore ε q.1)
    (hz2_lo : -(5 / 64 : ℝ) < z 2) (hz2_hi : z 2 < 5 / 64) (hz3 : |z 3| < 5 / 64) :
    z 0 = -1 ∧ |z 1| = ε := by
  have hqy_le : |q.1 1| ≤ 3 / 4 := by
    by_contra hgt; push Not at hgt
    by_cases h13 : |q.1 1| ≤ 13 / 16
    · have h3 : symCore ε q.1 3 = q.1 1 := by simp [symCore, symB2_eq_zero h13]
      have hze : z 3 = q.1 1 := by rw [hEq, h3]
      rw [hze] at hz3; linarith
    · push Not at h13
      have h2 : symCore ε q.1 2 = -1 := by simp [symCore, symB1_eq_one h13.le]
      have hze : z 2 = -1 := by rw [hEq, h2]
      linarith
  have hq0_eq : q.1 0 = z 2 := by
    have h2 : symCore ε q.1 2 = q.1 0 := by simp [symCore, symB1_eq_zero hqy_le]
    rw [hEq, h2]
  have hq1_eq : q.1 1 = z 3 := by
    have h3 : symCore ε q.1 3 = q.1 1 := by
      simp [symCore, symB2_eq_zero (show |q.1 1| ≤ 13 / 16 by linarith)]
    rw [hEq, h3]
  have hq0_abs : |q.1 0| < 5 / 64 := by rw [hq0_eq, abs_lt]; exact ⟨hz2_lo, hz2_hi⟩
  have hq1_abs : |q.1 1| < 5 / 64 := by rwa [hq1_eq]
  have hq2_gt : 7 / 8 < |q.1 2| := by
    have hsq := sphereS2_coord_sq_sum q
    have s0 := sq_le_sq_of_abs_le hq0_abs.le
    have s1 := sq_le_sq_of_abs_le hq1_abs.le
    have h2sq : (7 / 8 : ℝ) ^ 2 < q.1 2 ^ 2 := by linarith
    rw [← sq_abs (q.1 2)] at h2sq; nlinarith [abs_nonneg (q.1 2)]
  have hb1 := symB1_eq_one (by linarith : (13 / 16 : ℝ) ≤ |q.1 2|)
  have hb2 := symB2_eq_one hq2_gt.le
  constructor
  · rw [hEq]; simp [symCore, hb1]
  · rw [hEq]; change |(1 - symB2 (q.1 2)) * q.1 2 + ε * (symB2 (q.1 2) * symSign (q.1 2))| = ε
    rw [hb2, sub_self, zero_mul, zero_add, one_mul, abs_mul, abs_of_pos hε0, abs_symSign, mul_one]

private lemma p6c2b_symCore_A_collar_forced_eps {ε : ℝ} (hε0 : 0 < ε) {q : SphereS2}
    {z : Euc4} (hEq : z = symCore ε q.1)
    (hz0_lo : -(5 / 64 : ℝ) < z 0) (hz0_hi : z 0 < 5 / 64) (hz1 : |z 1| < 5 / 64) :
    z 2 = -1 ∧ |z 3| = ε := by
  let q' : SphereS2 := ⟨WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
      have := sphereS2_coord_sq_sum q; linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)]⟩
  have hsw : symSwap4D z = symCore ε q'.1 := by
    rw [hEq, symSwap4D_symCore]
  exact p6c2b_symCore_B_collar_forced_eps hε0 hsw hz0_lo hz0_hi hz1

set_option maxHeartbeats 1200000 in
/-- **Open-Ball-2 B-Side Single-Hit Ribbon Finish (`swarmW09C_singleHit_finishB_ball2`)**:
Exact refinement of `Part1F.swarmW13_singleHit_finishB` keeping `K_rib ⊆ Metric.ball (0 : Euc4) 2 ∩ symRibBoxB`. -/
theorem swarmW09C_singleHit_finishB_ball2
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {b_W b_A b_B : FramedDiskBoundary M K}
    (W : CInfFramedDisc b_W) (M_A : CInfFramedDisc b_A) (M_B : CInfFramedDisc b_B)
    {x_h u_h : Euc 2} {R_cut ε η_M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M) (hηM_le1 : η_M ≤ 1)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p))
    (D : SwarmW13SingleHitStage01 W M_B x_h u_h R_cut)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (hε_cap : 4 * ε ≤ min (η_M * D.ρ_cap) (1 / 4))
    (hW_disj_ribB : Disjoint (W.core '' {x : ClosedD2 | ‖(x : Euc 2) - x_h‖ ≤ D.r_h})
      (C.scaledEmbed '' symRibBoxB))
    (hW_disj_neck : Disjoint (W.core '' {x : ClosedD2 | ‖(x : Euc 2) - x_h‖ ≤ D.r_h})
      (C.scaledEmbed '' symNeckSet ε))
    (hW_disj_MAcap : Disjoint (W.core '' {x : ClosedD2 | ‖(x : Euc 2) - x_h‖ ≤ D.r_h})
      (M_A.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M}))
    (hMB_int_disj_ribB : Disjoint
      (M_B.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (C.scaledEmbed '' symRibBoxB))
    (hMB_int_disj_neck : Disjoint
      (M_B.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (C.scaledEmbed '' symNeckSet ε))
    (hMB_core_disj_MAcap : Disjoint
      (M_B.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (M_A.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M}))
    (hMB_core_disj_out : Disjoint
      (M_B.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (M_B.framing '' {p : StandardHandle | p.1.1 ∉ D.K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / η_M}))
    (hMB_capInt_disj_ribB : Disjoint
      (M_B.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ ε / η_M})
      (C.scaledEmbed '' symRibBoxB))
    (hMA_cap_disj_ribB : Disjoint
      (M_A.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M})
      (C.scaledEmbed '' symRibBoxB))
    (hAnn_disj_ribB : ∀ u v : Euc 2, D.r_h / 2 < ‖u - x_h‖ → ‖u - x_h‖ < D.r_h → ‖v‖ < 3 / 2 →
      W.extMap (euc2ProdToEuc4 (u, D.s_thin • v)) ∉ C.scaledEmbed '' symRibBoxB) :
    ∃ (Φ_h : SmoothDiffeo4D M) (Supp_h : Set M),
      IsCompact Supp_h ∧
      Supp_h ⊆ D.Supp01 ∪ C.scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ symRibBoxB) ∧
      (∀ y : M, y ∉ Supp_h → Φ_h y = y ∧ Φ_h.toHomeomorph.symm y = y) ∧
      (∀ u v : Euc 2, D.r_h / 2 < ‖u - x_h‖ → ‖u - x_h‖ < D.r_h → ‖v‖ < 3 / 2 →
        W.extMap (euc2ProdToEuc4 (u, D.s_thin • v)) ∉ Supp_h) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - x_h‖ < D.r_h → Φ_h (W.core x) ∉ Set.range S.sphere.core) := by
  let r₁ : ℝ := min (η_M * D.ρ_cap) (1 / 4)
  have hr₁_lo : 4 * ε ≤ r₁ := hε_cap
  have hr₁_hi : r₁ ≤ 1 / 4 := min_le_right _ _
  have hr₁_pos : 0 < r₁ := by linarith
  let δ₀ : ℝ := min (1 / 32) (r₁ / 8)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le : δ₀ ≤ 1 / 32 := min_le_left _ _
  have hδ₀_r₁ : δ₀ ≤ r₁ / 8 := min_le_right _ _
  obtain ⟨δ_y0, hδy0_pos, hδy0_le, hmargin0⟩ := exists_symZ0Curve_y_margin hδ₀_pos
  let δ_y : ℝ := min δ_y0 (1 / 128)
  have hδy_pos : 0 < δ_y := lt_min hδy0_pos (by norm_num)
  have hδy_le : δ_y ≤ 1 / 128 := min_le_right _ _
  obtain ⟨K_rib, Φ_euc, hKrib_cpt, hKrib_b2, hKrib_p, hΦeuc_cd, hΦeuc_scd, hΦeuc_out, hΦeuc_cap, hΦeuc_wall⟩ :=
    swarmW13_exists_ribPushoffB_euc4 hε0 hε1 hr₁_lo hr₁_hi hδ₀_pos hδ₀_le hδ₀_r₁
      (by simp : |(0 : ℝ)| ≤ 1 / 128) hδy_pos hδy_le
      (fun q hq => hmargin0 ε q (by simpa using hq.trans (min_le_left _ _)))
  have hKrib_sub_b2box : K_rib ⊆ Metric.ball (0 : Euc4) 2 ∩ symRibBoxB := fun z hz => by
    have hb2 := mem_ball_zero_iff.mp (hKrib_b2 hz)
    have hp := hKrib_p z hz
    refine ⟨hKrib_b2 hz, hb2.le, by linarith [hp.1], by linarith [hp.2.1], ?_⟩
    have h3 : |z 3| ≤ δ_y := by simpa using hp.2.2.1
    linarith
  have hKrib_sub_b4 : K_rib ⊆ Metric.ball (0 : Euc4) 4 :=
    hKrib_b2.trans (Metric.ball_subset_ball (by norm_num))
  let oc := OpenChart4D_A4.ofSmoothChart4D C hR
  obtain ⟨Φ_rib, hΦrib_on, hΦrib_out⟩ := swarmW09B_lift_euc4_diffeo_to_manifold
    Metric.isOpen_ball hKrib_cpt hKrib_sub_b4 oc.smooth_on oc.regular oc.injective
    Φ_euc hΦeuc_cd hΦeuc_scd hΦeuc_out
  let Supp_rib : Set M := C.scaledEmbed '' K_rib
  have hSupprib_cpt : IsCompact Supp_rib :=
    hKrib_cpt.image_of_continuousOn (oc.smooth_on.continuousOn.mono hKrib_sub_b4)
  have hSupprib_sub_b2box : Supp_rib ⊆ C.scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ symRibBoxB) :=
    Set.image_mono hKrib_sub_b2box
  have hSupprib_sub_box : Supp_rib ⊆ C.scaledEmbed '' symRibBoxB :=
    hSupprib_sub_b2box.trans (Set.image_mono Set.inter_subset_right)
  let Φ_h : SmoothDiffeo4D M := D.Φ01.trans Φ_rib
  let Supp_h : Set M := D.Supp01 ∪ Supp_rib
  have hε_div_lt : ε / η_M < D.ρ_cap := by
    rw [div_lt_iff₀ hηM]
    have h1 : 4 * ε ≤ η_M * D.ρ_cap := hε_cap.trans (min_le_left _ _)
    linarith
  have hε_div_le_tube : ε / η_M ≤ D.ρ_tube := le_trans hε_div_lt.le (by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos])
  refine ⟨Φ_h, Supp_h, D.Supp01_cpt.union hSupprib_cpt,
    Set.union_subset_union_right _ hSupprib_sub_b2box,
    fun y hy => ⟨by
      change Φ_rib (D.Φ01 y) = y
      rw [(D.Φ01_out y (fun h => hy (Or.inl h))).1, (hΦrib_out y (fun h => hy (Or.inr h))).1],
      by
      change D.Φ01.toHomeomorph.symm (Φ_rib.toHomeomorph.symm y) = y
      rw [(hΦrib_out y (fun h => hy (Or.inr h))).2, (D.Φ01_out y (fun h => hy (Or.inl h))).2]⟩,
    fun u v hlo hhi hv hmem => hmem.elim (D.ann_outside u v hlo hhi hv)
      (fun h => hAnn_disj_ribB u v hlo hhi hv (hSupprib_sub_box h)),
    fun x hx hHit => ?_⟩
  obtain ⟨q, hEq_q⟩ := hHit
  change S.sphere.core q = Φ_rib (D.Φ01 (W.core x)) at hEq_q
  have hEq : Φ_rib (D.Φ01 (W.core x)) = S.sphere.core q := hEq_q.symm
  set y : M := D.Φ01 (W.core x)
  have htri := D.core_trichotomy x hx
  have hy_in_core : (∃ v : ClosedD2, ‖(v : Euc 2)‖ ≤ D.ρ_cap ∧
      y = M_B.framing (⟨WithLp.toLp 2 ![-(3 / 4 : ℝ), 0],
        mem_closedBall_zero_iff.mpr (by rw [p6c2b_neg34_norm]; norm_num)⟩, v) ∧
      (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2) ∈ D.K_u_core) ∨
      (∃ (u₀ : ℝ) (v : ClosedD2) (hu0l : -(3 / 4 : ℝ) ≤ u₀) (hu0h : u₀ ≤ -(9 / 16 : ℝ)),
        D.ρ_cap ≤ ‖(v : Euc 2)‖ ∧ ‖(v : Euc 2)‖ ≤ 2 * D.ρ_cap ∧
        y = M_B.framing (⟨WithLp.toLp 2 ![u₀, 0],
          mem_closedBall_zero_iff.mpr (by
            have hsq : ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 ≤ 1 := by rw [norm_sq_toLp2]; nlinarith [hu0l, hu0h]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![u₀, 0] : Euc 2)])⟩, v) ∧
        (WithLp.toLp 2 ![u₀, 0] : Euc 2) ∈ D.K_u_core) ∨
      (∃ (u : ClosedD2) (v : ClosedD2), u.1 ∈ D.K_u_core ∧ ‖(u : Euc 2)‖ < 19 / 32 ∧
        D.ρ_cap ≤ ‖(v : Euc 2)‖ ∧ ‖(v : Euc 2)‖ ≤ D.ρ_tube ∧
        y = M_B.framing (u, v)) →
      y ∈ M_B.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube} := by
    rintro (⟨v, hv, hy, huc⟩ | ⟨u₀, v, h1, h2, h3, h4, hy, huc⟩ | ⟨u, v, huc, _, _, hv, hy⟩)
    · exact ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
    · exact ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
    · exact ⟨(u, v), ⟨huc, hv⟩, hy.symm⟩
  have hno_MB_cap : ∀ (u_q v_q : ClosedD2), ‖(v_q : Euc 2)‖ = ε / η_M → y = M_B.framing (u_q, v_q) →
      (‖(u_q : Euc 2)‖ ≤ 1 / 2 ∨
        (∃ (u : ClosedD2) (v : ClosedD2), u.1 ∈ D.K_u_core ∧ D.ρ_cap ≤ ‖(v : Euc 2)‖ ∧
          ‖(v : Euc 2)‖ ≤ D.ρ_tube ∧ y = M_B.framing (u, v)) ∨
        (y = W.core x ∧ ∀ (u v : ClosedD2), ‖(v : Euc 2)‖ ≤ D.ρ_cap → W.core x ≠ M_B.framing (u, v))) →
      False := by
    intro u_q v_q hvq hyEq hcase
    rcases hcase with huq_half | ⟨u, v, huc, hvlo, hvhi, hyuv⟩ | ⟨hyW, hnoW⟩
    · rcases htri with ⟨v, hv, hy, huc⟩ | ⟨u₀, v, hu0l, hu0h, hvlo, hvhi, hy, huc⟩ |
          ⟨u, v, huc, _, hvlo, hvhi, hy⟩ | ⟨hyW, _, hnoW⟩
      · by_cases huq_big : u_q.1 ∈ D.K_u_big
        · have hpEq := D.M_inj (_, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
            (by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]) (by linarith) (hy.symm.trans hyEq)
          have h1 : (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2) = u_q.1 := congrArg (fun p : StandardHandle => p.1.1) hpEq
          have hnorm : ‖(WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)‖ = 3 / 4 := p6c2b_neg34_norm
          rw [h1] at hnorm; linarith
        · exact Set.disjoint_left.mp hMB_core_disj_out
            ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
            ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
      · by_cases huq_big : u_q.1 ∈ D.K_u_big
        · have hpEq := D.M_inj (_, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
            (by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]) (by linarith) (hy.symm.trans hyEq)
          have h1 : (WithLp.toLp 2 ![u₀, 0] : Euc 2) = u_q.1 := congrArg (fun p : StandardHandle => p.1.1) hpEq
          have hsq : ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 = u₀ ^ 2 := by rw [norm_sq_toLp2]; ring
          rw [h1] at hsq; nlinarith [norm_nonneg (u_q : Euc 2)]
        · exact Set.disjoint_left.mp hMB_core_disj_out
            ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
            ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
      · by_cases huq_big : u_q.1 ∈ D.K_u_big
        · have hpEq := D.M_inj (u, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
            hvhi (by linarith) (hy.symm.trans hyEq)
          have h2 : v.1 = v_q.1 := congrArg (fun p : StandardHandle => p.2.1) hpEq
          rw [h2, hvq] at hvlo; linarith
        · exact Set.disjoint_left.mp hMB_core_disj_out ⟨(u, v), ⟨huc, hvhi⟩, hy.symm⟩
            ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
      · exact hnoW u_q v_q (by rw [hvq]; exact hε_div_lt.le) (hyW.symm.trans hyEq)
    · by_cases huq_big : u_q.1 ∈ D.K_u_big
      · have hpEq := D.M_inj (u, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
          hvhi (by linarith) (hyuv.symm.trans hyEq)
        have h2 : v.1 = v_q.1 := congrArg (fun p : StandardHandle => p.2.1) hpEq
        rw [h2, hvq] at hvlo; linarith
      · exact Set.disjoint_left.mp hMB_core_disj_out ⟨(u, v), ⟨huc, hvhi⟩, hyuv.symm⟩
          ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
    · exact hnoW u_q v_q (by rw [hvq]; exact hε_div_lt.le) (hyW.symm.trans hyEq)
  by_cases hB_int : symRadSqB q.1 < 1 / 256
  · obtain ⟨u_q, v_q, hu_sq, hv_norm, hSq⟩ := p6c2b_symSphere_core_capB hε0 hηM S (hB_int.le.trans (by norm_num))
    have hu_le_half : ‖(u_q : Euc 2)‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (u_q : Euc 2)]
    have hnot_rib : S.sphere.core q ∉ Supp_rib := fun h =>
      Set.disjoint_left.mp hMB_capInt_disj_ribB ⟨(u_q, v_q), ⟨hu_le_half, hv_norm.le⟩, hSq.symm⟩ (hSupprib_sub_box h)
    have hy_eq : y = M_B.framing (u_q, v_q) := by
      have h1 := congrArg Φ_rib.toHomeomorph.symm hEq
      rw [Φ_rib.toHomeomorph.symm_apply_apply, (hΦrib_out _ hnot_rib).2, hSq] at h1
      exact h1
    exact hno_MB_cap u_q v_q hv_norm hy_eq (Or.inl hu_le_half)
  · push Not at hB_int
    by_cases hA_cap : symRadSqA q.1 ≤ 1 / 64
    · obtain ⟨u_q, v_q, _, hv_norm, hSq⟩ := p6c2b_symSphere_core_capA hε0 hηM S hA_cap
      have hnot_rib : S.sphere.core q ∉ Supp_rib := fun h =>
        Set.disjoint_left.mp hMA_cap_disj_ribB ⟨(u_q, v_q), hv_norm.le, hSq.symm⟩ (hSupprib_sub_box h)
      have hy_eq : y = M_A.framing (u_q, v_q) := by
        have h1 := congrArg Φ_rib.toHomeomorph.symm hEq
        rw [Φ_rib.toHomeomorph.symm_apply_apply, (hΦrib_out _ hnot_rib).2, hSq] at h1
        exact h1
      rcases htri with h1 | h2 | h3 | ⟨hyW, _, _⟩
      · exact Set.disjoint_left.mp hMB_core_disj_MAcap (hy_in_core (Or.inl h1)) ⟨(u_q, v_q), hv_norm.le, hy_eq.symm⟩
      · exact Set.disjoint_left.mp hMB_core_disj_MAcap (hy_in_core (Or.inr (Or.inl h2))) ⟨(u_q, v_q), hv_norm.le, hy_eq.symm⟩
      · exact Set.disjoint_left.mp hMB_core_disj_MAcap (hy_in_core (Or.inr (Or.inr h3))) ⟨(u_q, v_q), hv_norm.le, hy_eq.symm⟩
      · exact Set.disjoint_left.mp hW_disj_MAcap ⟨x, hx.le, rfl⟩ ⟨(u_q, v_q), hv_norm.le, (hyW.symm.trans hy_eq).symm⟩
    · push Not at hA_cap
      have hSq : S.sphere.core q = C.scaledEmbed (symCore ε q.1) :=
        p6c2b_symSphere_core_model_of_ge hε0 hηM hMA_col hMB_col S hB_int (by linarith)
      have hsc_b4 : symCore ε q.1 ∈ Metric.ball (0 : Euc4) 4 :=
        Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (symCore_mem_ball3 hε0.le hε1 q)
      rcases htri with ⟨v, hv, hy, _⟩ | ⟨u₀, v, hu0l, hu0h, hvlo, hvhi, hy, _⟩ |
          ⟨u, v, huc, hult19, hvlo, hvhi, hy⟩ | ⟨hyW, _, hnoW⟩
      · let u_cap : ClosedD2 := ⟨WithLp.toLp 2 ![-(3 / 4 : ℝ), 0],
          mem_closedBall_zero_iff.mpr (by rw [p6c2b_neg34_norm]; norm_num)⟩
        have hu_ge : 1 / 2 ≤ ‖(u_cap : Euc 2)‖ := by
          change 1 / 2 ≤ ‖(WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)‖
          rw [p6c2b_neg34_norm]; norm_num
        let z : Euc4 := symFlatMeridianB η_M (u_cap, v)
        have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 := by
          rw [mem_ball_zero_iff]
          have hv0 : |v.1 0| ≤ 1 := (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have hv1 : |v.1 1| ≤ 1 := (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have h0 : (-1 + η_M * v.1 0) ^ 2 ≤ 4 := by
            have ha : |-1 + η_M * v.1 0| ≤ 2 := by
              calc |-1 + η_M * v.1 0| ≤ |-1| + |η_M * v.1 0| := abs_add_le _ _
                _ = 1 + η_M * |v.1 0| := by rw [abs_neg, abs_one, abs_mul, abs_of_pos hηM]
                _ ≤ 2 := by nlinarith
            exact (sq_le_sq_of_abs_le ha).trans (by norm_num)
          have h1 : (η_M * v.1 1) ^ 2 ≤ 1 := by
            have ha : |η_M * v.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos hηM]; nlinarith
            simpa using sq_le_sq_of_abs_le ha
          have hnsq : ‖z‖ ^ 2 < 16 := by
            simp only [z, symFlatMeridianB, u_cap, norm_sq_toLp4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            nlinarith
          nlinarith [norm_nonneg z]
        have hΦz_b4 : Φ_euc z ∈ Metric.ball (0 : Euc4) 4 := by
          by_cases hK : Φ_euc z ∈ K_rib
          · exact hKrib_sub_b4 hK
          · have := (hΦeuc_out (Φ_euc z) hK).2; rw [Φ_euc.symm_apply_apply] at this; rwa [← this]
        have hΦz_eq : Φ_euc z = symCore ε q.1 := by
          apply oc.injective hΦz_b4 hsc_b4
          rw [← (hΦrib_on z hz_b4).1]
          change Φ_rib (C.scaledEmbed z) = C.scaledEmbed (symCore ε q.1)
          rw [← hMB_col (u_cap, v) hu_ge, ← hy, hEq, hSq]
        have hz2 : z 2 = -3 / 32 := by simp [z, symFlatMeridianB, u_cap]; norm_num
        have hz3 : |z 3 - 0| ≤ δ_y / 2 := by simp [z, symFlatMeridianB, u_cap]; positivity
        by_cases hz0 : |z 0 + 1| ≤ 3 * δ₀
        · exact hΦeuc_cap z hz0 hz2 hz3 q hΦz_eq
        · push Not at hz0
          have hz_notK : z ∉ K_rib := fun hK => by
            have h3 := (hKrib_p z hK).2.2.2
            rw [hz2, symZ0Curve_eq_neg_one (by norm_num)] at h3
            have : z 0 - (-1) = z 0 + 1 := by ring
            rw [this] at h3; linarith
          have hEqz : z = symCore ε q.1 := by rw [← (hΦeuc_out z hz_notK).1, hΦz_eq]
          have hqy_le : |q.1 1| ≤ 3 / 4 := by
            by_contra hgt; push Not at hgt
            by_cases h13 : |q.1 1| ≤ 13 / 16
            · have h3 : symCore ε q.1 3 = q.1 1 := by simp [symCore, symB2_eq_zero h13]
              have hz3' : z 3 = 0 := by simp [z, symFlatMeridianB, u_cap]
              have := congrArg (fun w : Euc4 => w 3) hEqz; rw [hz3', h3] at this
              rw [← this, abs_zero] at hgt; linarith
            · push Not at h13
              have h2 : symCore ε q.1 2 = -1 := by simp [symCore, symB1_eq_one h13.le]
              have := congrArg (fun w : Euc4 => w 2) hEqz; rw [hz2, h2] at this; linarith
          have hq0_eq : q.1 0 = -3 / 32 := by
            have h2 : symCore ε q.1 2 = q.1 0 := by simp [symCore, symB1_eq_zero hqy_le]
            have := congrArg (fun w : Euc4 => w 2) hEqz; rw [hz2, h2] at this; exact this.symm
          have hq1_eq : q.1 1 = 0 := by
            have h3 : symCore ε q.1 3 = q.1 1 := by
              simp [symCore, symB2_eq_zero (show |q.1 1| ≤ 13 / 16 by linarith)]
            have hz3' : z 3 = 0 := by simp [z, symFlatMeridianB, u_cap]
            have := congrArg (fun w : Euc4 => w 3) hEqz; rw [hz3', h3] at this; exact this.symm
          have hm := hmargin0 ε q (by rw [hq1_eq, abs_zero]; exact hδy0_pos.le)
          rw [hq0_eq, symZ0Curve_eq_neg_one (by norm_num)] at hm
          have hz0_eq : symCore ε q.1 0 = z 0 := (congrArg (fun w : Euc4 => w 0) hEqz).symm
          rw [hz0_eq] at hm
          have : z 0 - (-1) = z 0 + 1 := by ring
          rw [this] at hm; linarith
      · let u_w : ClosedD2 := ⟨WithLp.toLp 2 ![u₀, 0],
          mem_closedBall_zero_iff.mpr (by
            have hsq : ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 ≤ 1 := by rw [norm_sq_toLp2]; nlinarith
            nlinarith [norm_nonneg (WithLp.toLp 2 ![u₀, 0] : Euc 2)])⟩
        have hu_ge : 1 / 2 ≤ ‖(u_w : Euc 2)‖ := by
          have hsq : ‖(u_w : Euc 2)‖ ^ 2 = u₀ ^ 2 := by
            change ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 = _; rw [norm_sq_toLp2]; ring
          nlinarith [norm_nonneg (u_w : Euc 2)]
        let z : Euc4 := symFlatMeridianB η_M (u_w, v)
        have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 := by
          rw [mem_ball_zero_iff]
          have hv0 : |v.1 0| ≤ 1 := (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have hv1 : |v.1 1| ≤ 1 := (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have h0 : (-1 + η_M * v.1 0) ^ 2 ≤ 4 := by
            have ha : |-1 + η_M * v.1 0| ≤ 2 := by
              calc |-1 + η_M * v.1 0| ≤ |-1| + |η_M * v.1 0| := abs_add_le _ _
                _ = 1 + η_M * |v.1 0| := by rw [abs_neg, abs_one, abs_mul, abs_of_pos hηM]
                _ ≤ 2 := by nlinarith
            exact (sq_le_sq_of_abs_le ha).trans (by norm_num)
          have h1 : (η_M * v.1 1) ^ 2 ≤ 1 := by
            have ha : |η_M * v.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos hηM]; nlinarith
            simpa using sq_le_sq_of_abs_le ha
          have hnsq : ‖z‖ ^ 2 < 16 := by
            simp only [z, symFlatMeridianB, u_w, norm_sq_toLp4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            nlinarith
          nlinarith [norm_nonneg z]
        have hΦz_b4 : Φ_euc z ∈ Metric.ball (0 : Euc4) 4 := by
          by_cases hK : Φ_euc z ∈ K_rib
          · exact hKrib_sub_b4 hK
          · have := (hΦeuc_out (Φ_euc z) hK).2; rw [Φ_euc.symm_apply_apply] at this; rwa [← this]
        have hΦz_eq : Φ_euc z = symCore ε q.1 := by
          apply oc.injective hΦz_b4 hsc_b4
          rw [← (hΦrib_on z hz_b4).1]
          change Φ_rib (C.scaledEmbed z) = C.scaledEmbed (symCore ε q.1)
          rw [← hMB_col (u_w, v) hu_ge, ← hy, hEq, hSq]
        have hwall : r₁ ^ 2 ≤ (z 0 + 1) ^ 2 + z 1 ^ 2 := by
          have hv_sq : ‖(v : Euc 2)‖ ^ 2 = v.1 0 ^ 2 + v.1 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have hsum : (z 0 + 1) ^ 2 + z 1 ^ 2 = (η_M * ‖(v : Euc 2)‖) ^ 2 := by
            have h0 : z 0 + 1 = η_M * v.1 0 := by simp [z, symFlatMeridianB]
            have h1 : z 1 = η_M * v.1 1 := by simp [z, symFlatMeridianB]
            rw [h0, h1, mul_pow, mul_pow, mul_pow, hv_sq]; ring
          rw [hsum]
          have hle : r₁ ≤ η_M * ‖(v : Euc 2)‖ :=
            (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hvlo hηM.le)
          nlinarith
        by_cases hu_cut : u₀ ≤ -(5 / 8 : ℝ)
        · exact hΦeuc_wall z (by simp [z, symFlatMeridianB, u_w]; linarith)
            (by simp [z, symFlatMeridianB, u_w]; linarith)
            (by simp [z, symFlatMeridianB, u_w]; positivity) hwall q hΦz_eq
        · push Not at hu_cut
          have hz_notK : z ∉ K_rib := fun hK => by
            have h2 := (hKrib_p z hK).2.1
            have hz2 : z 2 = (1 / 8 : ℝ) * u₀ := by simp [z, symFlatMeridianB, u_w]
            linarith
          have hEqz : z = symCore ε q.1 := by rw [← (hΦeuc_out z hz_notK).1, hΦz_eq]
          have hfc := p6c2b_symCore_B_collar_forced_eps hε0 hEqz
            (by simp [z, symFlatMeridianB, u_w]; linarith)
            (by simp [z, symFlatMeridianB, u_w]; linarith)
            (by simp [z, symFlatMeridianB, u_w])
          have hsq_eps : (z 0 + 1) ^ 2 + z 1 ^ 2 = ε ^ 2 := by
            rw [hfc.1, ← sq_abs (z 1), hfc.2]; ring
          nlinarith [hr₁_lo, hε0]
      · by_cases hu_half : ‖(u : Euc 2)‖ ≤ 1 / 2
        · have hy_not_rib : y ∉ Supp_rib := fun h =>
            Set.disjoint_left.mp hMB_int_disj_ribB ⟨(u, v), ⟨huc, hu_half, hvhi⟩, hy.symm⟩ (hSupprib_sub_box h)
          have hy_eq : y = S.sphere.core q := by
            rw [← hEq, (hΦrib_out y hy_not_rib).1]
          by_cases hBq : symRadSqB q.1 ≤ 1 / 64
          · obtain ⟨u_q, v_q, _, hv_norm, hSqB⟩ := p6c2b_symSphere_core_capB hε0 hηM S hBq
            exact hno_MB_cap u_q v_q hv_norm (hy_eq.trans hSqB) (Or.inr (Or.inl ⟨u, v, huc, hvlo, hvhi, hy⟩))
          · push Not at hBq
            exact Set.disjoint_left.mp hMB_int_disj_neck ⟨(u, v), ⟨huc, hu_half, hvhi⟩, hy.symm⟩
              ⟨symCore ε q.1, ⟨q, ⟨hBq.le, hA_cap.le⟩, rfl⟩, (hy_eq.trans hSq).symm⟩
        · push Not at hu_half
          let z : Euc4 := symFlatMeridianB η_M (u, v)
          have hy_z : y = C.scaledEmbed z := by
            change D.Φ01 (W.core x) = _; rw [hy, hMB_col (u, v) hu_half.le]
          have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 := by
            rw [mem_ball_zero_iff]
            have hv0 : |v.1 0| ≤ 1 := (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 v)
            have hv1 : |v.1 1| ≤ 1 := (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 v)
            have hu0 : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 u)
            have hu1 : |u.1 1| ≤ 1 := (PiLp.norm_apply_le u.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 u)
            have h0 : (-1 + η_M * v.1 0) ^ 2 ≤ 4 := by
              have ha : |-1 + η_M * v.1 0| ≤ 2 := by
                calc |-1 + η_M * v.1 0| ≤ |-1| + |η_M * v.1 0| := abs_add_le _ _
                  _ = 1 + η_M * |v.1 0| := by rw [abs_neg, abs_one, abs_mul, abs_of_pos hηM]
                  _ ≤ 2 := by nlinarith
              exact (sq_le_sq_of_abs_le ha).trans (by norm_num)
            have h1 : (η_M * v.1 1) ^ 2 ≤ 1 := by
              have ha : |η_M * v.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos hηM]; nlinarith
              simpa using sq_le_sq_of_abs_le ha
            have h2 : ((1 / 8 : ℝ) * u.1 0) ^ 2 ≤ 1 := by
              have ha : |(1 / 8 : ℝ) * u.1 0| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
              simpa using sq_le_sq_of_abs_le ha
            have h3 : ((1 / 8 : ℝ) * u.1 1) ^ 2 ≤ 1 := by
              have ha : |(1 / 8 : ℝ) * u.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
              simpa using sq_le_sq_of_abs_le ha
            have hnsq : ‖z‖ ^ 2 < 16 := by dsimp only [z, symFlatMeridianB]; rw [norm_sq_toLp4]; linarith
            nlinarith [norm_nonneg z]
          have hu0_lt : |u.1 0| < 19 / 32 := lt_of_le_of_lt (PiLp.norm_apply_le u.1 (0 : Fin 2)) hult19
          have hu1_lt : |u.1 1| < 19 / 32 := lt_of_le_of_lt (PiLp.norm_apply_le u.1 (1 : Fin 2)) hult19
          have hz_notK : z ∉ K_rib := fun hK => by
            have h2 := (hKrib_p z hK).2.1
            have hz2 : z 2 = (1 / 8 : ℝ) * u.1 0 := by simp [z, symFlatMeridianB]
            have hab := abs_lt.mp hu0_lt
            linarith
          have hEqz : z = symCore ε q.1 := by
            apply oc.injective hz_b4 hsc_b4
            rw [← (hΦeuc_out z hz_notK).1, ← (hΦrib_on z hz_b4).1]
            change Φ_rib (C.scaledEmbed z) = C.scaledEmbed (symCore ε q.1)
            rw [← hy_z, hEq, hSq]
          have hfc := p6c2b_symCore_B_collar_forced_eps hε0 hEqz
            (by simp [z, symFlatMeridianB]; linarith [(abs_lt.mp hu0_lt).1])
            (by simp [z, symFlatMeridianB]; linarith [(abs_lt.mp hu0_lt).2])
            (by simp [z, symFlatMeridianB, abs_mul]; linarith)
          have hv_sq : ‖(v : Euc 2)‖ ^ 2 = v.1 0 ^ 2 + v.1 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have hsum : (η_M * ‖(v : Euc 2)‖) ^ 2 = ε ^ 2 := by
            have h0 : z 0 + 1 = η_M * v.1 0 := by simp [z, symFlatMeridianB]
            have h1 : z 1 = η_M * v.1 1 := by simp [z, symFlatMeridianB]
            have he : (z 0 + 1) ^ 2 + z 1 ^ 2 = ε ^ 2 := by rw [hfc.1, ← sq_abs (z 1), hfc.2]; ring
            rw [h0, h1] at he; rw [mul_pow, hv_sq]; linarith
          have hle : r₁ ≤ η_M * ‖(v : Euc 2)‖ :=
            (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hvlo hηM.le)
          nlinarith [hr₁_lo, hε0]
      · have hy_not_rib : y ∉ Supp_rib := fun h =>
          Set.disjoint_left.mp hW_disj_ribB ⟨x, hx.le, hyW.symm⟩ (hSupprib_sub_box h)
        have hy_eq : y = S.sphere.core q := by rw [← hEq, (hΦrib_out y hy_not_rib).1]
        by_cases hBq : symRadSqB q.1 ≤ 1 / 64
        · obtain ⟨u_q, v_q, _, hv_norm, hSqB⟩ := p6c2b_symSphere_core_capB hε0 hηM S hBq
          exact hno_MB_cap u_q v_q hv_norm (hy_eq.trans hSqB) (Or.inr (Or.inr ⟨hyW, hnoW⟩))
        · push Not at hBq
          exact Set.disjoint_left.mp hW_disj_neck ⟨x, hx.le, hyW.symm⟩
            ⟨symCore ε q.1, ⟨q, ⟨hBq.le, hA_cap.le⟩, rfl⟩, (hy_eq.trans hSq).symm⟩

set_option maxHeartbeats 1200000 in
/-- **Open-Ball-2 A-Side Single-Hit Ribbon Finish (`swarmW09C_singleHit_finishA_ball2`)**:
Exact refinement of `Part1F.swarmW13_singleHit_finishA` keeping `K_rib ⊆ Metric.ball (0 : Euc4) 2 ∩ symRibBoxA`. -/
theorem swarmW09C_singleHit_finishA_ball2
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {b_W b_A b_B : FramedDiskBoundary M K}
    (W : CInfFramedDisc b_W) (M_A : CInfFramedDisc b_A) (M_B : CInfFramedDisc b_B)
    {x_h u_h : Euc 2} {R_cut ε η_M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M) (hηM_le1 : η_M ≤ 1)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p))
    (D : SwarmW13SingleHitStage01 W M_A x_h u_h R_cut)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (hε_cap : 4 * ε ≤ min (η_M * D.ρ_cap) (1 / 4))
    (hW_disj_ribA : Disjoint (W.core '' {x : ClosedD2 | ‖(x : Euc 2) - x_h‖ ≤ D.r_h})
      (C.scaledEmbed '' symRibBoxA))
    (hW_disj_neck : Disjoint (W.core '' {x : ClosedD2 | ‖(x : Euc 2) - x_h‖ ≤ D.r_h})
      (C.scaledEmbed '' symNeckSet ε))
    (hW_disj_MBcap : Disjoint (W.core '' {x : ClosedD2 | ‖(x : Euc 2) - x_h‖ ≤ D.r_h})
      (M_B.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M}))
    (hMA_int_disj_ribA : Disjoint
      (M_A.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (C.scaledEmbed '' symRibBoxA))
    (hMA_int_disj_neck : Disjoint
      (M_A.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (C.scaledEmbed '' symNeckSet ε))
    (hMA_core_disj_MBcap : Disjoint
      (M_A.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (M_B.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M}))
    (hMA_core_disj_out : Disjoint
      (M_A.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
      (M_A.framing '' {p : StandardHandle | p.1.1 ∉ D.K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / η_M}))
    (hMA_capInt_disj_ribA : Disjoint
      (M_A.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ ε / η_M})
      (C.scaledEmbed '' symRibBoxA))
    (hMB_cap_disj_ribA : Disjoint
      (M_B.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M})
      (C.scaledEmbed '' symRibBoxA))
    (hAnn_disj_ribA : ∀ u v : Euc 2, D.r_h / 2 < ‖u - x_h‖ → ‖u - x_h‖ < D.r_h → ‖v‖ < 3 / 2 →
      W.extMap (euc2ProdToEuc4 (u, D.s_thin • v)) ∉ C.scaledEmbed '' symRibBoxA) :
    ∃ (Φ_h : SmoothDiffeo4D M) (Supp_h : Set M),
      IsCompact Supp_h ∧
      Supp_h ⊆ D.Supp01 ∪ C.scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ symRibBoxA) ∧
      (∀ y : M, y ∉ Supp_h → Φ_h y = y ∧ Φ_h.toHomeomorph.symm y = y) ∧
      (∀ u v : Euc 2, D.r_h / 2 < ‖u - x_h‖ → ‖u - x_h‖ < D.r_h → ‖v‖ < 3 / 2 →
        W.extMap (euc2ProdToEuc4 (u, D.s_thin • v)) ∉ Supp_h) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - x_h‖ < D.r_h → Φ_h (W.core x) ∉ Set.range S.sphere.core) := by
  let r₁ : ℝ := min (η_M * D.ρ_cap) (1 / 4)
  have hr₁_lo : 4 * ε ≤ r₁ := hε_cap
  have hr₁_hi : r₁ ≤ 1 / 4 := min_le_right _ _
  have hr₁_pos : 0 < r₁ := by linarith
  let δ₀ : ℝ := min (1 / 32) (r₁ / 8)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le : δ₀ ≤ 1 / 32 := min_le_left _ _
  have hδ₀_r₁ : δ₀ ≤ r₁ / 8 := min_le_right _ _
  obtain ⟨δ_z0, hδz0_pos, hδz0_le, hmargin0⟩ := exists_symZ0Curve_y_margin hδ₀_pos
  have hmarginA : ∀ q : SphereS2, |q.1 2| ≤ δ_z0 → |symCore ε q.1 2 - symZ0Curve (q.1 0)| < δ₀ / 2 := by
    intro q hq
    let q' : SphereS2 := ⟨WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
        have := sphereS2_coord_sq_sum q; linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)]⟩
    have hm := hmargin0 ε q' (by simpa [q'] using hq)
    have hEq0 : symCore ε q'.1 0 = symCore ε q.1 2 := by simp [symCore, q']
    simpa [q', hEq0] using hm
  let δ_z : ℝ := min δ_z0 (1 / 128)
  have hδz_pos : 0 < δ_z := lt_min hδz0_pos (by norm_num)
  have hδz_le : δ_z ≤ 1 / 128 := min_le_right _ _
  obtain ⟨K_rib, Φ_euc, hKrib_cpt, hKrib_b2, hKrib_p, hΦeuc_cd, hΦeuc_scd, hΦeuc_out, hΦeuc_cap, hΦeuc_wall⟩ :=
    swarmW13_exists_ribPushoffA_euc4 hε0 hε1 hr₁_lo hr₁_hi hδ₀_pos hδ₀_le hδ₀_r₁
      (by simp : |(0 : ℝ)| ≤ 1 / 128) hδz_pos hδz_le
      (fun q hq => hmarginA q (by simpa using hq.trans (min_le_left _ _)))
  have hKrib_sub_b2box : K_rib ⊆ Metric.ball (0 : Euc4) 2 ∩ symRibBoxA := fun z hz => by
    have hb2 := mem_ball_zero_iff.mp (hKrib_b2 hz)
    have hp := hKrib_p z hz
    refine ⟨hKrib_b2 hz, hb2.le, by linarith [hp.1], by linarith [hp.2.1], ?_⟩
    have h1 : |z 1| ≤ δ_z := by simpa using hp.2.2.1
    linarith
  have hKrib_sub_b4 : K_rib ⊆ Metric.ball (0 : Euc4) 4 :=
    hKrib_b2.trans (Metric.ball_subset_ball (by norm_num))
  let oc := OpenChart4D_A4.ofSmoothChart4D C hR
  obtain ⟨Φ_rib, hΦrib_on, hΦrib_out⟩ := swarmW09B_lift_euc4_diffeo_to_manifold
    Metric.isOpen_ball hKrib_cpt hKrib_sub_b4 oc.smooth_on oc.regular oc.injective
    Φ_euc hΦeuc_cd hΦeuc_scd hΦeuc_out
  let Supp_rib : Set M := C.scaledEmbed '' K_rib
  have hSupprib_cpt : IsCompact Supp_rib :=
    hKrib_cpt.image_of_continuousOn (oc.smooth_on.continuousOn.mono hKrib_sub_b4)
  have hSupprib_sub_b2box : Supp_rib ⊆ C.scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ symRibBoxA) :=
    Set.image_mono hKrib_sub_b2box
  have hSupprib_sub_box : Supp_rib ⊆ C.scaledEmbed '' symRibBoxA :=
    hSupprib_sub_b2box.trans (Set.image_mono Set.inter_subset_right)
  let Φ_h : SmoothDiffeo4D M := D.Φ01.trans Φ_rib
  let Supp_h : Set M := D.Supp01 ∪ Supp_rib
  have hε_div_lt : ε / η_M < D.ρ_cap := by
    rw [div_lt_iff₀ hηM]
    have h1 : 4 * ε ≤ η_M * D.ρ_cap := hε_cap.trans (min_le_left _ _)
    linarith
  have hε_div_le_tube : ε / η_M ≤ D.ρ_tube := le_trans hε_div_lt.le (by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos])
  refine ⟨Φ_h, Supp_h, D.Supp01_cpt.union hSupprib_cpt,
    Set.union_subset_union_right _ hSupprib_sub_b2box,
    fun y hy => ⟨by
      change Φ_rib (D.Φ01 y) = y
      rw [(D.Φ01_out y (fun h => hy (Or.inl h))).1, (hΦrib_out y (fun h => hy (Or.inr h))).1],
      by
      change D.Φ01.toHomeomorph.symm (Φ_rib.toHomeomorph.symm y) = y
      rw [(hΦrib_out y (fun h => hy (Or.inr h))).2, (D.Φ01_out y (fun h => hy (Or.inl h))).2]⟩,
    fun u v hlo hhi hv hmem => hmem.elim (D.ann_outside u v hlo hhi hv)
      (fun h => hAnn_disj_ribA u v hlo hhi hv (hSupprib_sub_box h)),
    fun x hx hHit => ?_⟩
  obtain ⟨q, hEq_q⟩ := hHit
  change S.sphere.core q = Φ_rib (D.Φ01 (W.core x)) at hEq_q
  have hEq : Φ_rib (D.Φ01 (W.core x)) = S.sphere.core q := hEq_q.symm
  set y : M := D.Φ01 (W.core x)
  have htri := D.core_trichotomy x hx
  have hy_in_core : (∃ v : ClosedD2, ‖(v : Euc 2)‖ ≤ D.ρ_cap ∧
      y = M_A.framing (⟨WithLp.toLp 2 ![-(3 / 4 : ℝ), 0],
        mem_closedBall_zero_iff.mpr (by rw [p6c2b_neg34_norm]; norm_num)⟩, v) ∧
      (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2) ∈ D.K_u_core) ∨
      (∃ (u₀ : ℝ) (v : ClosedD2) (hu0l : -(3 / 4 : ℝ) ≤ u₀) (hu0h : u₀ ≤ -(9 / 16 : ℝ)),
        D.ρ_cap ≤ ‖(v : Euc 2)‖ ∧ ‖(v : Euc 2)‖ ≤ 2 * D.ρ_cap ∧
        y = M_A.framing (⟨WithLp.toLp 2 ![u₀, 0],
          mem_closedBall_zero_iff.mpr (by
            have hsq : ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 ≤ 1 := by rw [norm_sq_toLp2]; nlinarith [hu0l, hu0h]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![u₀, 0] : Euc 2)])⟩, v) ∧
        (WithLp.toLp 2 ![u₀, 0] : Euc 2) ∈ D.K_u_core) ∨
      (∃ (u : ClosedD2) (v : ClosedD2), u.1 ∈ D.K_u_core ∧ ‖(u : Euc 2)‖ < 19 / 32 ∧
        D.ρ_cap ≤ ‖(v : Euc 2)‖ ∧ ‖(v : Euc 2)‖ ≤ D.ρ_tube ∧
        y = M_A.framing (u, v)) →
      y ∈ M_A.framing '' {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube} := by
    rintro (⟨v, hv, hy, huc⟩ | ⟨u₀, v, h1, h2, h3, h4, hy, huc⟩ | ⟨u, v, huc, _, _, hv, hy⟩)
    · exact ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
    · exact ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
    · exact ⟨(u, v), ⟨huc, hv⟩, hy.symm⟩
  have hno_MA_cap : ∀ (u_q v_q : ClosedD2), ‖(v_q : Euc 2)‖ = ε / η_M → y = M_A.framing (u_q, v_q) →
      (‖(u_q : Euc 2)‖ ≤ 1 / 2 ∨
        (∃ (u : ClosedD2) (v : ClosedD2), u.1 ∈ D.K_u_core ∧ D.ρ_cap ≤ ‖(v : Euc 2)‖ ∧
          ‖(v : Euc 2)‖ ≤ D.ρ_tube ∧ y = M_A.framing (u, v)) ∨
        (y = W.core x ∧ ∀ (u v : ClosedD2), ‖(v : Euc 2)‖ ≤ D.ρ_cap → W.core x ≠ M_A.framing (u, v))) →
      False := by
    intro u_q v_q hvq hyEq hcase
    rcases hcase with huq_half | ⟨u, v, huc, hvlo, hvhi, hyuv⟩ | ⟨hyW, hnoW⟩
    · rcases htri with ⟨v, hv, hy, huc⟩ | ⟨u₀, v, hu0l, hu0h, hvlo, hvhi, hy, huc⟩ |
          ⟨u, v, huc, _, hvlo, hvhi, hy⟩ | ⟨hyW, _, hnoW⟩
      · by_cases huq_big : u_q.1 ∈ D.K_u_big
        · have hpEq := D.M_inj (_, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
            (by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]) (by linarith) (hy.symm.trans hyEq)
          have h1 : (WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2) = u_q.1 := congrArg (fun p : StandardHandle => p.1.1) hpEq
          have hnorm : ‖(WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)‖ = 3 / 4 := p6c2b_neg34_norm
          rw [h1] at hnorm; linarith
        · exact Set.disjoint_left.mp hMA_core_disj_out
            ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
            ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
      · by_cases huq_big : u_q.1 ∈ D.K_u_big
        · have hpEq := D.M_inj (_, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
            (by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]) (by linarith) (hy.symm.trans hyEq)
          have h1 : (WithLp.toLp 2 ![u₀, 0] : Euc 2) = u_q.1 := congrArg (fun p : StandardHandle => p.1.1) hpEq
          have hsq : ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 = u₀ ^ 2 := by rw [norm_sq_toLp2]; ring
          rw [h1] at hsq; nlinarith [norm_nonneg (u_q : Euc 2)]
        · exact Set.disjoint_left.mp hMA_core_disj_out
            ⟨(_, v), ⟨huc, by linarith [D.ρ_cap_lt_tube, D.ρ_cap_pos]⟩, hy.symm⟩
            ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
      · by_cases huq_big : u_q.1 ∈ D.K_u_big
        · have hpEq := D.M_inj (u, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
            hvhi (by linarith) (hy.symm.trans hyEq)
          have h2 : v.1 = v_q.1 := congrArg (fun p : StandardHandle => p.2.1) hpEq
          rw [h2, hvq] at hvlo; linarith
        · exact Set.disjoint_left.mp hMA_core_disj_out ⟨(u, v), ⟨huc, hvhi⟩, hy.symm⟩
            ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
      · exact hnoW u_q v_q (by rw [hvq]; exact hε_div_lt.le) (hyW.symm.trans hyEq)
    · by_cases huq_big : u_q.1 ∈ D.K_u_big
      · have hpEq := D.M_inj (u, v) (u_q, v_q) (D.K_u_open_sub_big (D.K_u_core_sub_open huc)) huq_big
          hvhi (by linarith) (hyuv.symm.trans hyEq)
        have h2 : v.1 = v_q.1 := congrArg (fun p : StandardHandle => p.2.1) hpEq
        rw [h2, hvq] at hvlo; linarith
      · exact Set.disjoint_left.mp hMA_core_disj_out ⟨(u, v), ⟨huc, hvhi⟩, hyuv.symm⟩
          ⟨(u_q, v_q), ⟨huq_big, hvq.le⟩, hyEq.symm⟩
    · exact hnoW u_q v_q (by rw [hvq]; exact hε_div_lt.le) (hyW.symm.trans hyEq)
  by_cases hA_int : symRadSqA q.1 < 1 / 256
  · obtain ⟨u_q, v_q, hu_sq, hv_norm, hSq⟩ := p6c2b_symSphere_core_capA hε0 hηM S (hA_int.le.trans (by norm_num))
    have hu_le_half : ‖(u_q : Euc 2)‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (u_q : Euc 2)]
    have hnot_rib : S.sphere.core q ∉ Supp_rib := fun h =>
      Set.disjoint_left.mp hMA_capInt_disj_ribA ⟨(u_q, v_q), ⟨hu_le_half, hv_norm.le⟩, hSq.symm⟩ (hSupprib_sub_box h)
    have hy_eq : y = M_A.framing (u_q, v_q) := by
      have h1 := congrArg Φ_rib.toHomeomorph.symm hEq
      rw [Φ_rib.toHomeomorph.symm_apply_apply, (hΦrib_out _ hnot_rib).2, hSq] at h1
      exact h1
    exact hno_MA_cap u_q v_q hv_norm hy_eq (Or.inl hu_le_half)
  · push Not at hA_int
    by_cases hB_cap : symRadSqB q.1 ≤ 1 / 64
    · obtain ⟨u_q, v_q, _, hv_norm, hSq⟩ := p6c2b_symSphere_core_capB hε0 hηM S hB_cap
      have hnot_rib : S.sphere.core q ∉ Supp_rib := fun h =>
        Set.disjoint_left.mp hMB_cap_disj_ribA ⟨(u_q, v_q), hv_norm.le, hSq.symm⟩ (hSupprib_sub_box h)
      have hy_eq : y = M_B.framing (u_q, v_q) := by
        have h1 := congrArg Φ_rib.toHomeomorph.symm hEq
        rw [Φ_rib.toHomeomorph.symm_apply_apply, (hΦrib_out _ hnot_rib).2, hSq] at h1
        exact h1
      rcases htri with h1 | h2 | h3 | ⟨hyW, _, _⟩
      · exact Set.disjoint_left.mp hMA_core_disj_MBcap (hy_in_core (Or.inl h1)) ⟨(u_q, v_q), hv_norm.le, hy_eq.symm⟩
      · exact Set.disjoint_left.mp hMA_core_disj_MBcap (hy_in_core (Or.inr (Or.inl h2))) ⟨(u_q, v_q), hv_norm.le, hy_eq.symm⟩
      · exact Set.disjoint_left.mp hMA_core_disj_MBcap (hy_in_core (Or.inr (Or.inr h3))) ⟨(u_q, v_q), hv_norm.le, hy_eq.symm⟩
      · exact Set.disjoint_left.mp hW_disj_MBcap ⟨x, hx.le, rfl⟩ ⟨(u_q, v_q), hv_norm.le, (hyW.symm.trans hy_eq).symm⟩
    · push Not at hB_cap
      have hSq : S.sphere.core q = C.scaledEmbed (symCore ε q.1) :=
        p6c2b_symSphere_core_model_of_ge hε0 hηM hMA_col hMB_col S (by linarith) hA_int
      have hsc_b4 : symCore ε q.1 ∈ Metric.ball (0 : Euc4) 4 :=
        Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (symCore_mem_ball3 hε0.le hε1 q)
      rcases htri with ⟨v, hv, hy, _⟩ | ⟨u₀, v, hu0l, hu0h, hvlo, hvhi, hy, _⟩ |
          ⟨u, v, huc, hult19, hvlo, hvhi, hy⟩ | ⟨hyW, _, hnoW⟩
      · let u_cap : ClosedD2 := ⟨WithLp.toLp 2 ![-(3 / 4 : ℝ), 0],
          mem_closedBall_zero_iff.mpr (by rw [p6c2b_neg34_norm]; norm_num)⟩
        have hu_ge : 1 / 2 ≤ ‖(u_cap : Euc 2)‖ := by
          change 1 / 2 ≤ ‖(WithLp.toLp 2 ![-(3 / 4 : ℝ), 0] : Euc 2)‖
          rw [p6c2b_neg34_norm]; norm_num
        let z : Euc4 := symFlatMeridianA η_M (u_cap, v)
        have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 := by
          rw [mem_ball_zero_iff]
          have hv0 : |v.1 0| ≤ 1 := (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have hv1 : |v.1 1| ≤ 1 := (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have h2 : (-1 + η_M * v.1 0) ^ 2 ≤ 4 := by
            have ha : |-1 + η_M * v.1 0| ≤ 2 := by
              calc |-1 + η_M * v.1 0| ≤ |-1| + |η_M * v.1 0| := abs_add_le _ _
                _ = 1 + η_M * |v.1 0| := by rw [abs_neg, abs_one, abs_mul, abs_of_pos hηM]
                _ ≤ 2 := by nlinarith
            exact (sq_le_sq_of_abs_le ha).trans (by norm_num)
          have h3 : (η_M * v.1 1) ^ 2 ≤ 1 := by
            have ha : |η_M * v.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos hηM]; nlinarith
            simpa using sq_le_sq_of_abs_le ha
          have hnsq : ‖z‖ ^ 2 < 16 := by
            simp only [z, symFlatMeridianA, u_cap, norm_sq_toLp4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            nlinarith
          nlinarith [norm_nonneg z]
        have hΦz_b4 : Φ_euc z ∈ Metric.ball (0 : Euc4) 4 := by
          by_cases hK : Φ_euc z ∈ K_rib
          · exact hKrib_sub_b4 hK
          · have := (hΦeuc_out (Φ_euc z) hK).2; rw [Φ_euc.symm_apply_apply] at this; rwa [← this]
        have hΦz_eq : Φ_euc z = symCore ε q.1 := by
          apply oc.injective hΦz_b4 hsc_b4
          rw [← (hΦrib_on z hz_b4).1]
          change Φ_rib (C.scaledEmbed z) = C.scaledEmbed (symCore ε q.1)
          rw [← hMA_col (u_cap, v) hu_ge, ← hy, hEq, hSq]
        have hz0 : z 0 = -3 / 32 := by simp [z, symFlatMeridianA, u_cap]; norm_num
        have hz1 : |z 1 - 0| ≤ δ_z / 2 := by simp [z, symFlatMeridianA, u_cap]; positivity
        by_cases hz2 : |z 2 + 1| ≤ 3 * δ₀
        · exact hΦeuc_cap z hz2 hz0 hz1 q hΦz_eq
        · push Not at hz2
          have hz_notK : z ∉ K_rib := fun hK => by
            have h3 := (hKrib_p z hK).2.2.2
            rw [hz0, symZ0Curve_eq_neg_one (by norm_num)] at h3
            have : z 2 - (-1) = z 2 + 1 := by ring
            rw [this] at h3; linarith
          have hEqz : z = symCore ε q.1 := by rw [← (hΦeuc_out z hz_notK).1, hΦz_eq]
          have hqz_le : |q.1 2| ≤ 3 / 4 := by
            by_contra hgt; push Not at hgt
            by_cases h13 : |q.1 2| ≤ 13 / 16
            · have h1 : symCore ε q.1 1 = q.1 2 := by simp [symCore, symB2_eq_zero h13]
              have hz1' : z 1 = 0 := by simp [z, symFlatMeridianA, u_cap]
              have := congrArg (fun w : Euc4 => w 1) hEqz; rw [hz1', h1] at this
              rw [← this, abs_zero] at hgt; linarith
            · push Not at h13
              have h0 : symCore ε q.1 0 = -1 := by simp [symCore, symB1_eq_one h13.le]
              have := congrArg (fun w : Euc4 => w 0) hEqz; rw [hz0, h0] at this; linarith
          have hq0_eq : q.1 0 = -3 / 32 := by
            have h0 : symCore ε q.1 0 = q.1 0 := by simp [symCore, symB1_eq_zero hqz_le]
            have := congrArg (fun w : Euc4 => w 0) hEqz; rw [hz0, h0] at this; exact this.symm
          have hq2_eq : q.1 2 = 0 := by
            have h1 : symCore ε q.1 1 = q.1 2 := by
              simp [symCore, symB2_eq_zero (show |q.1 2| ≤ 13 / 16 by linarith)]
            have hz1' : z 1 = 0 := by simp [z, symFlatMeridianA, u_cap]
            have := congrArg (fun w : Euc4 => w 1) hEqz; rw [hz1', h1] at this; exact this.symm
          have hm := hmarginA q (by rw [hq2_eq, abs_zero]; exact hδz0_pos.le)
          rw [hq0_eq, symZ0Curve_eq_neg_one (by norm_num)] at hm
          have hz2_eq : symCore ε q.1 2 = z 2 := (congrArg (fun w : Euc4 => w 2) hEqz).symm
          rw [hz2_eq] at hm
          have : z 2 - (-1) = z 2 + 1 := by ring
          rw [this] at hm; linarith
      · let u_w : ClosedD2 := ⟨WithLp.toLp 2 ![u₀, 0],
          mem_closedBall_zero_iff.mpr (by
            have hsq : ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 ≤ 1 := by rw [norm_sq_toLp2]; nlinarith
            nlinarith [norm_nonneg (WithLp.toLp 2 ![u₀, 0] : Euc 2)])⟩
        have hu_ge : 1 / 2 ≤ ‖(u_w : Euc 2)‖ := by
          have hsq : ‖(u_w : Euc 2)‖ ^ 2 = u₀ ^ 2 := by
            change ‖(WithLp.toLp 2 ![u₀, 0] : Euc 2)‖ ^ 2 = _; rw [norm_sq_toLp2]; ring
          nlinarith [norm_nonneg (u_w : Euc 2)]
        let z : Euc4 := symFlatMeridianA η_M (u_w, v)
        have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 := by
          rw [mem_ball_zero_iff]
          have hv0 : |v.1 0| ≤ 1 := (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have hv1 : |v.1 1| ≤ 1 := (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 v)
          have h2 : (-1 + η_M * v.1 0) ^ 2 ≤ 4 := by
            have ha : |-1 + η_M * v.1 0| ≤ 2 := by
              calc |-1 + η_M * v.1 0| ≤ |-1| + |η_M * v.1 0| := abs_add_le _ _
                _ = 1 + η_M * |v.1 0| := by rw [abs_neg, abs_one, abs_mul, abs_of_pos hηM]
                _ ≤ 2 := by nlinarith
            exact (sq_le_sq_of_abs_le ha).trans (by norm_num)
          have h3 : (η_M * v.1 1) ^ 2 ≤ 1 := by
            have ha : |η_M * v.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos hηM]; nlinarith
            simpa using sq_le_sq_of_abs_le ha
          have hnsq : ‖z‖ ^ 2 < 16 := by
            simp only [z, symFlatMeridianA, u_w, norm_sq_toLp4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            nlinarith
          nlinarith [norm_nonneg z]
        have hΦz_b4 : Φ_euc z ∈ Metric.ball (0 : Euc4) 4 := by
          by_cases hK : Φ_euc z ∈ K_rib
          · exact hKrib_sub_b4 hK
          · have := (hΦeuc_out (Φ_euc z) hK).2; rw [Φ_euc.symm_apply_apply] at this; rwa [← this]
        have hΦz_eq : Φ_euc z = symCore ε q.1 := by
          apply oc.injective hΦz_b4 hsc_b4
          rw [← (hΦrib_on z hz_b4).1]
          change Φ_rib (C.scaledEmbed z) = C.scaledEmbed (symCore ε q.1)
          rw [← hMA_col (u_w, v) hu_ge, ← hy, hEq, hSq]
        have hwall : r₁ ^ 2 ≤ (z 2 + 1) ^ 2 + z 3 ^ 2 := by
          have hv_sq : ‖(v : Euc 2)‖ ^ 2 = v.1 0 ^ 2 + v.1 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have hsum : (z 2 + 1) ^ 2 + z 3 ^ 2 = (η_M * ‖(v : Euc 2)‖) ^ 2 := by
            have h2 : z 2 + 1 = η_M * v.1 0 := by simp [z, symFlatMeridianA]
            have h3 : z 3 = η_M * v.1 1 := by simp [z, symFlatMeridianA]
            rw [h2, h3, mul_pow, mul_pow, mul_pow, hv_sq]; ring
          rw [hsum]
          have hle : r₁ ≤ η_M * ‖(v : Euc 2)‖ :=
            (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hvlo hηM.le)
          nlinarith
        by_cases hu_cut : u₀ ≤ -(5 / 8 : ℝ)
        · exact hΦeuc_wall z (by simp [z, symFlatMeridianA, u_w]; linarith)
            (by simp [z, symFlatMeridianA, u_w]; linarith)
            (by simp [z, symFlatMeridianA, u_w]; positivity) hwall q hΦz_eq
        · push Not at hu_cut
          have hz_notK : z ∉ K_rib := fun hK => by
            have h0 := (hKrib_p z hK).2.1
            have hz0 : z 0 = (1 / 8 : ℝ) * u₀ := by simp [z, symFlatMeridianA, u_w]
            linarith
          have hEqz : z = symCore ε q.1 := by rw [← (hΦeuc_out z hz_notK).1, hΦz_eq]
          have hfc := p6c2b_symCore_A_collar_forced_eps hε0 hEqz
            (by simp [z, symFlatMeridianA, u_w]; linarith)
            (by simp [z, symFlatMeridianA, u_w]; linarith)
            (by simp [z, symFlatMeridianA, u_w])
          have hsq_eps : (z 2 + 1) ^ 2 + z 3 ^ 2 = ε ^ 2 := by
            rw [hfc.1, ← sq_abs (z 3), hfc.2]; ring
          nlinarith [hr₁_lo, hε0]
      · by_cases hu_half : ‖(u : Euc 2)‖ ≤ 1 / 2
        · have hy_not_rib : y ∉ Supp_rib := fun h =>
            Set.disjoint_left.mp hMA_int_disj_ribA ⟨(u, v), ⟨huc, hu_half, hvhi⟩, hy.symm⟩ (hSupprib_sub_box h)
          have hy_eq : y = S.sphere.core q := by rw [← hEq, (hΦrib_out y hy_not_rib).1]
          by_cases hAq : symRadSqA q.1 ≤ 1 / 64
          · obtain ⟨u_q, v_q, _, hv_norm, hSqA⟩ := p6c2b_symSphere_core_capA hε0 hηM S hAq
            exact hno_MA_cap u_q v_q hv_norm (hy_eq.trans hSqA) (Or.inr (Or.inl ⟨u, v, huc, hvlo, hvhi, hy⟩))
          · push Not at hAq
            exact Set.disjoint_left.mp hMA_int_disj_neck ⟨(u, v), ⟨huc, hu_half, hvhi⟩, hy.symm⟩
              ⟨symCore ε q.1, ⟨q, ⟨hB_cap.le, hAq.le⟩, rfl⟩, (hy_eq.trans hSq).symm⟩
        · push Not at hu_half
          let z : Euc4 := symFlatMeridianA η_M (u, v)
          have hy_z : y = C.scaledEmbed z := by
            change D.Φ01 (W.core x) = _; rw [hy, hMA_col (u, v) hu_half.le]
          have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 := by
            rw [mem_ball_zero_iff]
            have hv0 : |v.1 0| ≤ 1 := (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 v)
            have hv1 : |v.1 1| ≤ 1 := (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 v)
            have hu0 : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 u)
            have hu1 : |u.1 1| ≤ 1 := (PiLp.norm_apply_le u.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 u)
            have h2 : (-1 + η_M * v.1 0) ^ 2 ≤ 4 := by
              have ha : |-1 + η_M * v.1 0| ≤ 2 := by
                calc |-1 + η_M * v.1 0| ≤ |-1| + |η_M * v.1 0| := abs_add_le _ _
                  _ = 1 + η_M * |v.1 0| := by rw [abs_neg, abs_one, abs_mul, abs_of_pos hηM]
                  _ ≤ 2 := by nlinarith
              exact (sq_le_sq_of_abs_le ha).trans (by norm_num)
            have h3 : (η_M * v.1 1) ^ 2 ≤ 1 := by
              have ha : |η_M * v.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos hηM]; nlinarith
              simpa using sq_le_sq_of_abs_le ha
            have h0 : ((1 / 8 : ℝ) * u.1 0) ^ 2 ≤ 1 := by
              have ha : |(1 / 8 : ℝ) * u.1 0| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
              simpa using sq_le_sq_of_abs_le ha
            have h1 : ((1 / 8 : ℝ) * u.1 1) ^ 2 ≤ 1 := by
              have ha : |(1 / 8 : ℝ) * u.1 1| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
              simpa using sq_le_sq_of_abs_le ha
            have hnsq : ‖z‖ ^ 2 < 16 := by dsimp only [z, symFlatMeridianA]; rw [norm_sq_toLp4]; linarith
            nlinarith [norm_nonneg z]
          have hu0_lt : |u.1 0| < 19 / 32 := lt_of_le_of_lt (PiLp.norm_apply_le u.1 (0 : Fin 2)) hult19
          have hu1_lt : |u.1 1| < 19 / 32 := lt_of_le_of_lt (PiLp.norm_apply_le u.1 (1 : Fin 2)) hult19
          have hz_notK : z ∉ K_rib := fun hK => by
            have h0 := (hKrib_p z hK).2.1
            have hz0 : z 0 = (1 / 8 : ℝ) * u.1 0 := by simp [z, symFlatMeridianA]
            have hab := abs_lt.mp hu0_lt
            linarith
          have hEqz : z = symCore ε q.1 := by
            apply oc.injective hz_b4 hsc_b4
            rw [← (hΦeuc_out z hz_notK).1, ← (hΦrib_on z hz_b4).1]
            change Φ_rib (C.scaledEmbed z) = C.scaledEmbed (symCore ε q.1)
            rw [← hy_z, hEq, hSq]
          have hfc := p6c2b_symCore_A_collar_forced_eps hε0 hEqz
            (by simp [z, symFlatMeridianA]; linarith [(abs_lt.mp hu0_lt).1])
            (by simp [z, symFlatMeridianA]; linarith [(abs_lt.mp hu0_lt).2])
            (by simp [z, symFlatMeridianA, abs_mul]; linarith)
          have hv_sq : ‖(v : Euc 2)‖ ^ 2 = v.1 0 ^ 2 + v.1 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have hsum : (η_M * ‖(v : Euc 2)‖) ^ 2 = ε ^ 2 := by
            have h2 : z 2 + 1 = η_M * v.1 0 := by simp [z, symFlatMeridianA]
            have h3 : z 3 = η_M * v.1 1 := by simp [z, symFlatMeridianA]
            have he : (z 2 + 1) ^ 2 + z 3 ^ 2 = ε ^ 2 := by rw [hfc.1, ← sq_abs (z 3), hfc.2]; ring
            rw [h2, h3] at he; rw [mul_pow, hv_sq]; linarith
          have hle : r₁ ≤ η_M * ‖(v : Euc 2)‖ :=
            (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hvlo hηM.le)
          nlinarith [hr₁_lo, hε0]
      · have hy_not_rib : y ∉ Supp_rib := fun h =>
          Set.disjoint_left.mp hW_disj_ribA ⟨x, hx.le, hyW.symm⟩ (hSupprib_sub_box h)
        have hy_eq : y = S.sphere.core q := by rw [← hEq, (hΦrib_out y hy_not_rib).1]
        by_cases hAq : symRadSqA q.1 ≤ 1 / 64
        · obtain ⟨u_q, v_q, _, hv_norm, hSqA⟩ := p6c2b_symSphere_core_capA hε0 hηM S hAq
          exact hno_MA_cap u_q v_q hv_norm (hy_eq.trans hSqA) (Or.inr (Or.inr ⟨hyW, hnoW⟩))
        · push Not at hAq
          exact Set.disjoint_left.mp hW_disj_neck ⟨x, hx.le, hyW.symm⟩
            ⟨symCore ε q.1, ⟨q, ⟨hB_cap.le, hAq.le⟩, rfl⟩, (hy_eq.trans hSq).symm⟩

end SingleHitBall2Finish

#print axioms swarmW09C_singleHit_finishB_ball2
#print axioms swarmW09C_singleHit_finishA_ball2

end Poincare4DModern.Core
