import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04A2_ShellThresholdAndPinch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.5` — Formal Obstruction 16 (`s2b_obstruction16_shellPinched_hits_bB`)
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2A_Obstruction16_4D`)

Proves unconditionally (zero `sorry`, standard three axioms `[propext, Classical.choice, Quot.sound]`):
under `V0Stage1ExtClear S1`, EVERY `s2bShellPinched` shell around a `.parallelTorus` Stage-1 torus
`(k, j)` targeting Clifford torus `m` (`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`, `|τ_star| ≤ 1/16`,
`ε_s < ε_ext`) — in **BOTH** Case A (`isB = false`) AND Case B (`isB = true`) — genuinely intersects
the full `‖w‖ ≤ 1` 3D solid torus `Set.range (b_B m).map` at an explicit IVT root `ψ₀ ∈ [π/2, π]`
of `(1 + ε_s) * cos ψ * stripDeriv ((1 + ε_s) * sin ψ) = -1`.

In Case A (`isB = false`), the hit point even lies in `modelPuncturedTorus4D` with
`1 < ‖torusThickInvTheta z - torusBaseE0‖^2 + ‖torusThickInvPhi z - torusBaseE0‖^2`, directly
certifying that `Extra05ESub25PuncturedBody` (requiring `hShell_away_eq` AND full `‖w‖ ≤ 1`
`hOpenBody_clear_bB` simultaneously) is **uninhabited** whenever `g ≥ 1` and `V0Stage1ExtClear S1` holds!

Contrast with `S2B_04B2A_GenericCapsAndVoronoi4D.s2b_exists_bB_thin_rho`: replacing full `‖w‖ ≤ 1`
`b_B m` by the thinned 3D attaching collar `s2bThinCapBdyB Qv ρ_B` (`0 < ρ_B m ≤ 1 / 2`, which
strictly contains `∂(M_B1 m).core`) eliminates Obstruction 16 completely!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Obstruction16

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Formal Obstruction 16 (`s2b_obstruction16_shellPinched_hits_bB`)**. -/
theorem s2b_obstruction16_shellPinched_hits_bB
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    {isB : Bool} {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    (hExt_lt : ∀ ε_ext : ℝ, 0 < ε_ext →
      (∀ (θ φ : BoundaryS1) (v : Euc 2),
        (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
        ‖v‖ < 1 + ε_ext →
        torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
          (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap (torusThickMap θ.1 φ.1 v)) →
      ε_s < ε_ext) :
    ∃ z ∈ swarmFullThickTorus4D,
      (isB = false → z ∈ modelPuncturedTorus4D ∧
        1 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2) ∧
      (S1.t k).torusMap j (s2bShellPinched isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z) ∈
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  have hKd := hKind k j; rw [hk] at hKd; obtain ⟨hα0, hα200, hρ8, _, _⟩ := hKd
  have hEx := hExt k j; rw [hk] at hEx; obtain ⟨ε_ext, hεext0, hEq_ext⟩ := hEx
  have hεs_ext : ε_s < ε_ext := hExt_lt ε_ext hεext0 hEq_ext
  -- Step 1: IVT root `ψ₀ ∈ [π/2, π]` of `g(ψ) = (1 + ε_s) * cos ψ * stripDeriv ((1 + ε_s) * sin ψ) = -1`.
  let g : ℝ → ℝ := fun ψ => (1 + ε_s) * Real.cos ψ * stripDeriv ((1 + ε_s) * Real.sin ψ)
  have hg_cont : ContinuousOn g (Set.Icc (Real.pi / 2) Real.pi) :=
    ((continuous_const.mul Real.continuous_cos).mul
      (contDiff_stripDeriv.continuous.comp (continuous_const.mul Real.continuous_sin))).continuousOn
  have hg_lo : g (Real.pi / 2) = 0 := by dsimp only [g]; rw [Real.cos_pi_div_two, mul_zero, zero_mul]
  have hg_hi : g Real.pi = -(1 + ε_s) := by
    dsimp only [g]; rw [Real.cos_pi, Real.sin_pi, mul_zero]
    have hsd0 : stripDeriv 0 = 1 := by
      rw [stripDeriv_eq_arcsin_deriv (by norm_num : |(0 : ℝ)| ≤ 1 / 2)]; norm_num
    rw [hsd0]; ring
  have hIVT : (-1 : ℝ) ∈ g '' Set.Icc (Real.pi / 2) Real.pi :=
    intermediate_value_Icc' (by linarith [Real.pi_pos]) hg_cont ⟨by linarith [hp.hεs0], by linarith⟩
  rcases hIVT with ⟨ψ₀, _, hgψ₀⟩
  set u_v : Euc 2 := rotAngle2D ψ₀ torusBaseE0
  have huv_n : ‖u_v‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  set v_out : Euc 2 := (1 + ε_s) • u_v
  have hv_norm : ‖v_out‖ = 1 + ε_s := by
    dsimp only [v_out]; rw [norm_smul, Real.norm_of_nonneg (by linarith [hp.hεs0]), huv_n, mul_one]
  have hv0_eq : v_out 0 = (1 + ε_s) * Real.cos ψ₀ := by
    dsimp only [v_out, u_v]; simp [rotAngle2D_torusBaseE0]
  have hv1_eq : v_out 1 = (1 + ε_s) * Real.sin ψ₀ := by
    dsimp only [v_out, u_v]; simp [rotAngle2D_torusBaseE0]
  have hv0_lt : |v_out 0| < 5 / 4 := by
    have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_out (0 : Fin 2)).trans_eq hv_norm
    linarith only [h1, hp.hεs_le]
  have hv1_lt : |v_out 1| < 5 / 4 := by
    have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_out (1 : Fin 2)).trans_eq hv_norm
    linarith only [h1, hp.hεs_le]
  -- Step 2: Build `(Θ, Φ)` with `Θ = rotAngle2D τ_0 (-e₀)` (`|τ_0| ≤ 1/16`) and preimage `z`.
  let τ_0 : ℝ := if isB then 0 else τ_star
  let Θ : Euc 2 := rotAngle2D τ_0 torusAntiE0
  let Φ : Euc 2 := if isB then rotAngle2D τ_star torusAntiE0 else rotAngle2D φ_star (-torusAntiE0)
  have hΘ_n : ‖Θ‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hΦ_n : ‖Φ‖ = 1 := by cases isB <;> simp [Φ, norm_rotAngle2D, norm_torusAntiE0]
  have hτ0_le : |τ_0| ≤ 1 / 16 := by
    cases isB
    · simpa [τ_0] using hp.hτ_abs
    · simp [τ_0]
  have hQ_gt : (7 / 16 : ℝ) ^ 2 < ‖Θ - torusBaseE0‖ ^ 2 + ‖Φ - torusBaseE0‖ ^ 2 := by
    have hanti (t : ℝ) (ht : |t| ≤ 1 / 16) : (1 : ℝ) ≤ ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [(abs_le.mp ht).1, Real.two_le_pi], by linarith [(abs_le.mp ht).2, Real.two_le_pi]⟩
      nlinarith [Real.cos_sq_add_sin_sq t]
    nlinarith [hanti τ_0 hτ0_le, sq_nonneg ‖Φ - torusBaseE0‖]
  have hrot_add (a b : ℝ) (u : Euc 2) : rotAngle2D a (rotAngle2D b u) = rotAngle2D (a + b) u := by
    ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring
  let θ_in : Euc 2 := if isB then rotAngle2D (-φ_star) torusBaseE0 else torusAntiE0
  let φ_mid : Euc 2 := if isB then rotAngle2D (ψ₀ - Real.pi - s_star) torusBaseE0
    else rotAngle2D (ψ₀ - s_star) torusBaseE0
  have hθin_n : ‖θ_in‖ = 1 := by cases isB <;> simp [θ_in, norm_rotAngle2D, norm_torusBaseE0, norm_torusAntiE0]
  have hφmid_n : ‖φ_mid‖ = 1 := by cases isB <;> simp [φ_mid, norm_rotAngle2D, norm_torusBaseE0]
  obtain ⟨φ_in, hφin_n, hφin_eq⟩ := s2bPinch2D_surj_sphere hφmid_n
  let z : Euc4 := torusThickMap θ_in φ_in 0
  have hz_full : z ∈ swarmFullThickTorus4D := ⟨θ_in, φ_in, 0, hθin_n, hφin_n, by simp, rfl⟩
  have hS_eq : s2bShellPinched isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z = torusThickMap Θ Φ v_out := by
    unfold s2bShellPinched
    have hpz : s2bPinchTorus z = torusThickMap θ_in φ_mid 0 := by
      dsimp only [z]; rw [s2bPinchTorus_on_thick (by simp : |(0 : Euc 2) 1| < 2), hφin_eq]
    rw [hpz]
    have hrefl0 : tgReflY2D (!sgn) (0 : Euc 2) = 0 := by cases sgn <;> ext i <;> fin_cases i <;> simp [tgReflY2D]
    cases isB
    · change s2bShellMidA τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusThickMap θ_in φ_mid 0) = _
      rw [s2bShellMidA_on_thick τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn hθin_n hφmid_n (by simp) (by simp), hrefl0]
      simp only [PiLp.zero_apply, mul_zero, add_zero, Θ, Φ, τ_0, θ_in, φ_mid, v_out, u_v, Bool.false_eq_true, ↓reduceIte]
      rw [hrot_add, add_sub_cancel]
    · change s2bShellMidB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusThickMap θ_in φ_mid 0) = _
      rw [s2bShellMidB_on_thick τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn hθin_n hφmid_n (by simp) (by simp), hrefl0]
      simp only [PiLp.zero_apply, mul_zero, add_zero, Θ, Φ, τ_0, θ_in, φ_mid, v_out, u_v, ↓reduceIte]
      have hrot_neg (t : ℝ) (u : Euc 2) : rotAngle2D t (-u) = -rotAngle2D t u := by
        ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
      have h1 : rotAngle2D φ_star (-rotAngle2D (-φ_star) torusBaseE0) = rotAngle2D 0 torusAntiE0 := by
        rw [hrot_neg, hrot_add, add_neg_cancel, rotAngle2D_zero, rotAngle2D_zero]
        ext i; fin_cases i <;> simp [torusBaseE0, torusAntiE0]
      have h2 : -(1 + ε_s) • rotAngle2D s_star (rotAngle2D (ψ₀ - Real.pi - s_star) torusBaseE0) =
          (1 + ε_s) • rotAngle2D ψ₀ torusBaseE0 := by
        have hr : -rotAngle2D s_star (rotAngle2D (ψ₀ - Real.pi - s_star) torusBaseE0) = rotAngle2D ψ₀ torusBaseE0 := by
          rw [hrot_add, show s_star + (ψ₀ - Real.pi - s_star) = ψ₀ - Real.pi by ring]
          ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, Real.cos_sub, Real.sin_sub, Real.cos_pi, Real.sin_pi]
        rw [neg_smul, ← smul_neg, hr]
      rw [h1, h2]
  refine ⟨z, hz_full, ?_, ?_⟩
  · intro hA_case; subst hA_case
    have hinv := torusThickInv_leftInverse hθin_n hφin_n (by simp : ‖(0 : Euc 2)‖ ≤ 1)
    have hanti4 : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0, torusBaseE0]; norm_num
    refine ⟨⟨((⟨θ_in, mem_sphere_zero_iff_norm.mpr hθin_n⟩, ⟨φ_in, mem_sphere_zero_iff_norm.mpr hφin_n⟩),
      ⟨0, mem_closedBall_self zero_le_one⟩), ⟨?_, trivial⟩, rfl⟩, ?_⟩
    · change (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖φ_in - torusBaseE0‖ ^ 2
      rw [hanti4]; nlinarith only [sq_nonneg ‖φ_in - torusBaseE0‖]
    · rw [hinv.1, hinv.2.1]; dsimp only [θ_in]; rw [ite_eq_right (fun h => Bool.false_ne_true h), hanti4]
      nlinarith only [sq_nonneg ‖φ_in - torusBaseE0‖]
  · -- Step 3: Evaluate via `V0Stage1ExtClear` and match `swarmModelMeridianB.framing p_att.1`!
    rw [hS_eq, (hEq_ext ⟨Θ, mem_sphere_zero_iff_norm.mpr hΘ_n⟩ ⟨Φ, mem_sphere_zero_iff_norm.mpr hΦ_n⟩ v_out
      hQ_gt (by rw [hv_norm]; linarith only [hεs_ext])).2,
      (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap_eq]
    set vf := swarmParFlipV1 sgnV1 v_out
    set vn := normalStripMap α ρ vf
    set lam := thetaPinchScale ρ vf
    set Φ'' := swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv Φ)
    have hΦ''_n : ‖Φ''‖ = 1 := by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hΦ_n]
    have hsd_even : stripDeriv (vf 1) = stripDeriv (v_out 1) := by
      have hsq : (vf 1) ^ 2 = (v_out 1) ^ 2 := by
        dsimp only [vf]; rw [swarmParFlipV1_apply1]; split_ifs <;> ring
      unfold stripDeriv; rw [hsq]
    have hvn_prod : vf 0 * stripDeriv (vf 1) = -1 := by
      have h0 : vf 0 = v_out 0 := swarmParFlipV1_apply0 sgnV1 v_out
      rw [h0, hsd_even, hv0_eq, hv1_eq]; exact hgψ₀
    let β : ℝ := α + ρ * stripAngle (vf 1)
    have hβ_abs : |β| < 1 / 16 := by
      have hvf1 : |vf 1| < 5 / 4 := by
        dsimp only [vf]; rw [swarmParFlipV1_apply1]; split_ifs <;> simp [hv1_lt]
      have hsq2 : Real.sqrt 2 < 3 / 2 := by
        have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
      have hsa : |stripAngle (vf 1)| ≤ 2 := by
        have h1 := abs_stripAngle_le (vf 1)
        nlinarith only [h1, hsq2, hvf1, Real.sqrt_nonneg 2, abs_nonneg (vf 1)]
      have htri : |β| ≤ |α| + |ρ * stripAngle (vf 1)| := abs_add_le α (ρ * stripAngle (vf 1))
      rw [abs_mul, abs_of_pos hρ0, abs_of_pos hα0] at htri
      nlinarith only [htri, hsa, hα0, hα200, hρ8, abs_nonneg (stripAngle (vf 1))]
    have hvn0 : vn 0 = -Real.cos β := by
      change vf 0 * Real.cos β * stripDeriv (vf 1) = -Real.cos β
      linear_combination Real.cos β * hvn_prod
    have hvn1 : vn 1 = Real.sin β := rfl
    have hΘ'' : swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D.toEquiv Θ) = rotAngle2D (lam * τ_0) torusAntiE0 := by
      dsimp only [Θ]
      rw [swarmPuncDiskDiffeo2D_eq_id_near_anti (hτ0_le.trans (by norm_num)),
        swarmNarrowPinchMap_rotAntiE0 lam (hτ0_le.trans (by norm_num))]
    have hlam_b : 0 < lam ∧ lam ≤ 1 := by
      have := thetaPinchScale_bounds hρ0 (by linarith only [hρ]) vf
      exact ⟨hρ0.trans_le this.1, this.2⟩
    let w_att : Euc 2 := WithLp.toLp 2 ![8 * (lam * τ_0), -8 * β]
    have hw_att : ‖w_att‖ ≤ 1 := by
      have hsq : ‖w_att‖ ^ 2 = (8 * (lam * τ_0)) ^ 2 + (-8 * β) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [w_att, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have h1 : |lam * τ_0| ≤ 1 / 16 := by
        rw [abs_mul, abs_of_pos hlam_b.1]; nlinarith only [hlam_b.2, hτ0_le, abs_nonneg τ_0]
      have h1s : (8 * (lam * τ_0)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        have : |8 * (lam * τ_0)| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [h1]
        rw [← sq_abs]; nlinarith only [this, abs_nonneg (8 * (lam * τ_0))]
      have h2s : (-8 * β) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        have : |-8 * β| ≤ 1 / 2 := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hβ_abs]
        rw [← sq_abs]; nlinarith only [this, abs_nonneg (-8 * β)]
      nlinarith only [hsq, h1s, h2s, norm_nonneg w_att]
    let p_att : attachingRegion :=
      ⟨(⟨Φ'', mem_closedBall_zero_iff.mpr hΦ''_n.le⟩, ⟨w_att, mem_closedBall_zero_iff.mpr hw_att⟩),
        mem_sphere_zero_iff_norm.mpr hΦ''_n⟩
    refine ⟨p_att, ?_⟩
    rw [hLift.basisB_map_eq m p_att, ← swarmModelMeridianB.agrees_boundary p_att]
    congr 1
    have hinv_in := torusThickInv_leftInverse_open hΘ_n hΦ_n (hv0_lt.trans (by norm_num)) (hv1_lt.trans (by norm_num))
    have hvf0_lt : |vf 0| < 2 := by
      have : vf 0 = v_out 0 := swarmParFlipV1_apply0 sgnV1 v_out; rw [this]; linarith only [hv0_lt]
    have hvf1_lt : |vf 1| < 2 := by
      dsimp only [vf]; rw [swarmParFlipV1_apply1]; split_ifs <;> simp <;> linarith only [hv1_lt]
    have hinv_pre := torusThickInv_leftInverse_open
      (by rw [norm_swarmPuncDiskDiffeo2D, hΘ_n]) (by rw [norm_swarmPuncDiskDiffeo2D, hΦ_n]) hvf0_lt hvf1_lt
    have hstrip : swarmParStrip4D sgnV1 α ρ (torusThickMap Θ Φ v_out) =
        torusThickMap (rotAngle2D (lam * τ_0) torusAntiE0) Φ'' vn := by
      unfold swarmParStrip4D swarmNarrowStrip4D swarmParPreMap
      rw [hinv_in.1, hinv_in.2.1, hinv_in.2.2.1, hinv_pre.1, hinv_pre.2.1, hinv_pre.2.2.1]
      dsimp only
      rw [hΘ'']
    unfold swarmParTorusMap
    rw [hstrip]
    have hΘ''_n : ‖rotAngle2D (lam * τ_0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hvn0_abs : |vn 0| < 2 := by rw [hvn0, abs_neg]; exact (Real.abs_cos_le_one β).trans_lt (by norm_num)
    have hvn1_abs : |vn 1| < 2 := by rw [hvn1]; exact (Real.abs_sin_le_one β).trans_lt (by norm_num)
    rw [a4CliffordTwist_torusThickMap hΘ''_n hΦ''_n hvn0_abs hvn1_abs]
    have hnegΘ : -rotAngle2D (lam * τ_0) torusAntiE0 = rotAngle2D (lam * τ_0) torusBaseE0 := by
      ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, torusBaseE0]
    rw [hnegΘ, hvn0, hvn1]
    have hr1_eq : 1 + (-Real.cos β + Real.sin β) / 64 = 1 - (Real.cos (-β) + Real.sin (-β)) / 64 := by
      rw [Real.cos_neg, Real.sin_neg]; ring
    have hr2_eq : 1 + (-Real.cos β - Real.sin β) / 64 = 1 - (Real.cos (-β) - Real.sin (-β)) / 64 := by
      rw [Real.cos_neg, Real.sin_neg]; ring
    have hr1_pos : 0 < 1 - (Real.cos (-β) + Real.sin (-β)) / 64 := by
      linarith [(abs_le.mp (Real.abs_cos_le_one (-β))).2, (abs_le.mp (Real.abs_sin_le_one (-β))).2]
    have hr2_pos : 0 < 1 - (Real.cos (-β) - Real.sin (-β)) / 64 := by
      linarith [(abs_le.mp (Real.abs_cos_le_one (-β))).2, (abs_le.mp (Real.abs_sin_le_one (-β))).1]
    rw [hr1_eq, hr2_eq]
    change swarmMeridianBExt (handleToEuc4 p_att.1) = _
    unfold swarmMeridianBExt swarmPsiShift
    dsimp only
    have hp0 : (euc4SndCLM (handleToEuc4 p_att.1)) 0 / 8 = lam * τ_0 := by
      simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_att, w_att]
    have hp1 : (euc4SndCLM (handleToEuc4 p_att.1)) 1 / 8 = -β := by
      simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_att, w_att]; ring
    have hpf : euc4FstCLM (handleToEuc4 p_att.1) = Φ'' := by
      simp [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_att]
    rw [hp0, hp1, hpf, swarmDiskShift2D_on_sphere (by rw [norm_neg, hΦ''_n])]
    congr 1; apply Prod.ext
    · simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (swarmAngleShift2D_smul_rotBase hr1_pos _).symm
    · simp only [euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (swarmAngleShift2D_smul_pos hr2_pos _).symm

/-- **Obstruction 16B (`s2b_obstruction16_stage1_parTorus_hits_bB`)**:
Even the Stage-1 `.parallelTorus` torus `(S1.t k).torusMap j '' modelPuncturedTorus4D` itself
intersects full `‖w‖ ≤ 1` `b_B m` at `z = torusThickMap torusAntiE0 torusAntiE0 (-torusBaseE0)`
(corresponding to `w_att = (0, -8 * α)` with `‖w_att‖ = 8 * α ≤ 1 / 25 ≤ 1`), whereas
`s2b_exists_bB_thin_rho` proves BOTH Stage-1 tori and all `s2bShellPinched` shells are 100%
disjoint from the thinned B-cap boundary `s2bThinCapBdyB Qv ρ_B` (`‖w‖ ≤ ρ_B m`)! -/
theorem s2b_obstruction16_stage1_parTorus_hits_bB
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (m : Qv.Q.S.κ) (sgnV1 : Bool) (α ρ : ℝ)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hA hB)
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB) :
    ∃ z ∈ modelPuncturedTorus4D,
      (S1.t k).torusMap j z ∈
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  have hExt_k := hExt k j; rw [hk] at hExt_k
  obtain ⟨ε_ext, hεext0, hEq_ext⟩ := hExt_k
  let v_out : Euc 2 := -torusBaseE0
  have hv_norm : ‖v_out‖ = 1 := by dsimp only [v_out]; rw [norm_neg, norm_torusBaseE0]
  have hQ_gt : (7 / 16 : ℝ) ^ 2 < ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have h4 : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [torusAntiE0, torusBaseE0]; norm_num
    rw [h4]; norm_num
  let z : Euc4 := torusThickMap torusAntiE0 torusAntiE0 v_out
  have hz_mod : z ∈ modelPuncturedTorus4D := by
    refine ⟨((⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩,
              ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩),
             ⟨v_out, mem_closedBall_zero_iff.mpr hv_norm.le⟩), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2
    nlinarith only [hQ_gt]
  refine ⟨z, hz_mod, ?_⟩
  have hEq_lift := (hEq_ext ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
    ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩ v_out hQ_gt
    (by rw [hv_norm]; linarith only [hεext0])).2
  change (S1.t k).torusMap j z = _ at hEq_lift
  rw [hEq_lift]
  change (Qv.Q.cornerChart m).chart.scaledEmbed
    (swarmParTorusMap sgnV1 α ρ (torusThickMap torusAntiE0 torusAntiE0 v_out)) ∈ _
  let vf : Euc 2 := swarmParFlipV1 sgnV1 v_out
  have hvf_eq : vf = -torusBaseE0 := by
    ext i; fin_cases i
    · change (swarmParFlipV1 sgnV1 v_out) 0 = (-torusBaseE0) 0
      rw [swarmParFlipV1_apply0]
    · change (swarmParFlipV1 sgnV1 v_out) 1 = (-torusBaseE0) 1
      rw [swarmParFlipV1_apply1]; split_ifs <;> simp [v_out, torusBaseE0]
  have hvn_eq : normalStripMap α ρ vf = WithLp.toLp 2 ![-Real.cos α, Real.sin α] := by
    have hsd0 : stripDeriv 0 = 1 := by
      rw [stripDeriv_eq_arcsin_deriv (by simp)]; norm_num
    have hsa0 : stripAngle 0 = 0 := stripAngle_zero
    ext i; fin_cases i
    · change vf 0 * Real.cos (α + ρ * stripAngle (vf 1)) * stripDeriv (vf 1) = -Real.cos α
      rw [hvf_eq]; simp only [PiLp.neg_apply, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_zero, hsa0, hsd0, mul_zero, add_zero]; ring
    · change Real.sin (α + ρ * stripAngle (vf 1)) = Real.sin α
      rw [hvf_eq]
      have h1 : (-torusBaseE0 : Euc 2) 1 = 0 := by simp [torusBaseE0]
      rw [h1, hsa0, mul_zero, add_zero]
  let Φ'' : Euc 2 := swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv torusAntiE0)
  have hΦ''_n : ‖Φ''‖ = 1 := by
    dsimp only [Φ'']; rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, norm_torusAntiE0]
  have hΘ'' : swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv torusAntiE0) =
      torusAntiE0 := by
    have h0 : torusAntiE0 = rotAngle2D 0 torusAntiE0 := (rotAngle2D_zero _).symm
    rw [h0, swarmPuncDiskDiffeo2D_eq_id_near_anti (by norm_num),
      swarmNarrowPinchMap_rotAntiE0 _ (by norm_num), mul_zero, rotAngle2D_zero]
  let w_att : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), -8 * α]
  have hw_att : ‖w_att‖ ≤ 1 := by
    have hsq : ‖w_att‖ ^ 2 = (-8 * α) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [w_att, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs, sq_abs]
    have hab : |-8 * α| ≤ 1 / 2 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hα]
    have h2 : (-8 * α) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hab, abs_nonneg (-8 * α)]
    nlinarith only [hsq, h2, norm_nonneg w_att]
  let p_att : attachingRegion :=
    ⟨(⟨Φ'', mem_closedBall_zero_iff.mpr hΦ''_n.le⟩, ⟨w_att, mem_closedBall_zero_iff.mpr hw_att⟩),
      mem_sphere_zero_iff_norm.mpr hΦ''_n⟩
  refine ⟨p_att, ?_⟩
  rw [hLift.basisB_map_eq m p_att, ← swarmModelMeridianB.agrees_boundary p_att]
  congr 1
  have hv0_lt : |v_out 0| < 2 := by simp [v_out, torusBaseE0]
  have hv1_lt : |v_out 1| < 2 := by simp [v_out, torusBaseE0]
  have hinv_in := torusThickInv_leftInverse_open norm_torusAntiE0 norm_torusAntiE0 hv0_lt hv1_lt
  have hvf0_lt : |vf 0| < 2 := by rw [hvf_eq]; simp [torusBaseE0]
  have hvf1_lt : |vf 1| < 2 := by rw [hvf_eq]; simp [torusBaseE0]
  have hinv_pre := torusThickInv_leftInverse_open
    (by rw [norm_swarmPuncDiskDiffeo2D, norm_torusAntiE0])
    (by rw [norm_swarmPuncDiskDiffeo2D, norm_torusAntiE0]) hvf0_lt hvf1_lt
  have hstrip : swarmParStrip4D sgnV1 α ρ (torusThickMap torusAntiE0 torusAntiE0 v_out) =
      torusThickMap torusAntiE0 Φ'' (WithLp.toLp 2 ![-Real.cos α, Real.sin α]) := by
    unfold swarmParStrip4D swarmNarrowStrip4D swarmParPreMap
    rw [hinv_in.1, hinv_in.2.1, hinv_in.2.2.1, hinv_pre.1, hinv_pre.2.1, hinv_pre.2.2.1]
    dsimp only; rw [hΘ'', hvn_eq]
  unfold swarmParTorusMap
  rw [hstrip]
  have hvn0_abs : |(WithLp.toLp 2 ![-Real.cos α, Real.sin α] : Euc 2) 0| < 2 := by
    simp only [Matrix.cons_val_zero, abs_neg]; exact (Real.abs_cos_le_one α).trans_lt (by norm_num)
  have hvn1_abs : |(WithLp.toLp 2 ![-Real.cos α, Real.sin α] : Euc 2) 1| < 2 := by
    simp only [Matrix.cons_val_one]; exact (Real.abs_sin_le_one α).trans_lt (by norm_num)
  rw [a4CliffordTwist_torusThickMap norm_torusAntiE0 hΦ''_n hvn0_abs hvn1_abs]
  have hnegA : -torusAntiE0 = torusBaseE0 := by ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
  rw [hnegA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hr1_eq : 1 + (-Real.cos α + Real.sin α) / 64 = 1 - (Real.cos (-α) + Real.sin (-α)) / 64 := by
    rw [Real.cos_neg, Real.sin_neg]; ring
  have hr2_eq : 1 + (-Real.cos α - Real.sin α) / 64 = 1 - (Real.cos (-α) - Real.sin (-α)) / 64 := by
    rw [Real.cos_neg, Real.sin_neg]; ring
  have hr1_pos : 0 < 1 - (Real.cos (-α) + Real.sin (-α)) / 64 := by
    linarith [(abs_le.mp (Real.abs_cos_le_one (-α))).2, (abs_le.mp (Real.abs_sin_le_one (-α))).2]
  have hr2_pos : 0 < 1 - (Real.cos (-α) - Real.sin (-α)) / 64 := by
    linarith [(abs_le.mp (Real.abs_cos_le_one (-α))).2, (abs_le.mp (Real.abs_sin_le_one (-α))).1]
  rw [hr1_eq, hr2_eq]
  change swarmMeridianBExt (handleToEuc4 p_att.1) = _
  unfold swarmMeridianBExt swarmPsiShift
  dsimp only
  have hp0 : (euc4SndCLM (handleToEuc4 p_att.1)) 0 / 8 = 0 := by
    simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_att, w_att]
  have hp1 : (euc4SndCLM (handleToEuc4 p_att.1)) 1 / 8 = -α := by
    simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_att, w_att]; ring
  have hpf : euc4FstCLM (handleToEuc4 p_att.1) = Φ'' := by
    simp [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_att]
  rw [hp0, hp1, hpf, swarmDiskShift2D_on_sphere (by rw [norm_neg, hΦ''_n])]
  congr 1; apply Prod.ext
  · simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    simpa [rotAngle2D_zero] using (swarmAngleShift2D_smul_rotBase hr1_pos 0).symm
  · simp only [euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    exact (swarmAngleShift2D_smul_pos hr2_pos _).symm

end Obstruction16

#print axioms s2b_obstruction16_shellPinched_hits_bB
#print axioms s2b_obstruction16_stage1_parTorus_hits_bB

end Poincare4DModern.Core
