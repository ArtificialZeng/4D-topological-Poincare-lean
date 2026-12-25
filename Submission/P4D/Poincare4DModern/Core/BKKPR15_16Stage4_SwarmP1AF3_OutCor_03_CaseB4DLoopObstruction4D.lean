import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_03A_Winding2D4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_03`: Unrestricted 4D Case-B Linking Obstruction
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_03_CaseB4DLoopObstruction4D`)

Proves the genuine **unrestricted 4D Case-B topological obstruction** that survives leaving
`swarmParTorusMap`'s extension collar (`CdxUltra25_09`) AND survives arbitrary second-angle `Φ`
variation AND survives arbitrary Case-A-style first-angle bumps `ϑ ↦ ϑ + g(ψ)` AND survives
leaving `Metric.ball 0 2`!

Key mechanism: in the 3D open half-hyperplane slice
`outCorHalfHyperplaneB := {z : Euc4 | ∃ r₁ > 0, euc4FstCLM z = r₁ • rotAngle2D (1 / 16) torusBaseE0}`,
the 2D radial profile `outCorRadialProfile z = (‖euc4FstCLM z‖, ‖euc4SndCLM z‖)` maps the 3D barriers
`T₁`, `full b_B m`, `v0ModelOuterSlab ⊆ exactNeckAndSlab Qv m`, and `M_B.core` **surjectively over
ALL second-factor directions `Φ ∈ S¹`** onto a continuous barrier arc from `outCorT1Center α` to
`(63/64, 63/128)` (outer slab) and `(63/64, 0)` (full `M_B.core`):
1. `outCor_caseB_4d_slice_loop_hits_T1_bB_or_neckSlab`: any continuous closed 4D loop `γ` in
   `outCorHalfHyperplaneB` with `63/128 < ‖euc4SndCLM (γ t)‖` (arbitrary `Φ(t)`, arbitrary `r₁(t) > 0`,
   NO upper bound on `‖γ t‖`) whose radial profile winds nontrivially around `outCorT1Center α` MUST hit
   `T₁ ∪ full b_B m ∪ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m` (independent of any push of
   `sep.M_B1 m` inside `‖u‖ < 1/2`!).
2. `outCor_caseB_4d_slice_loop_hits_T1_bB_or_MBcore`: drops the lower bound on `‖euc4SndCLM (γ t)‖`
   completely — any winding loop in `outCorHalfHyperplaneB` hits `T₁ ∪ full b_B m ∪ scaledEmbed '' M_B.core`.
3. `outCor_caseB_4d_bumped_torus_obstruction`: any continuous 4D torus `F (ϑ, ψ)` with
   `euc4FstCLM (F (ϑ, ψ)) = r₁ (ϑ, ψ) • rotAngle2D (ϑ + g ψ) torusBaseE0` for ANY continuous bump
   `g` (`g (2π) = g 0`) restricts along `ϑ = 1/16 - g ψ` to `outCorHalfHyperplaneB`, proving the
   Case-A angular-bump strategy (`CdxUltra25_08`, `OutCor_02` §2) cannot rescue Case B.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: 3D Half-Hyperplane Slice, Radial Profile, and Continuous Barrier Arc -/

section HalfHyperplaneAndBarrier

/-- 3D open half-hyperplane slice `H_+ ⊂ Euc4`: fixed shifted first-factor direction
`rotAngle2D (1 / 16) torusBaseE0` with positive radius, completely unrestricted `euc4SndCLM z`. -/
def outCorHalfHyperplaneB : Set Euc4 :=
  {z : Euc4 | ∃ r₁ : ℝ, 0 < r₁ ∧ euc4FstCLM z = r₁ • rotAngle2D (1 / 16) torusBaseE0}

/-- 2D radial-norm profile `z ↦ (‖euc4FstCLM z‖, ‖euc4SndCLM z‖)` on `Euc4`. -/
def outCorRadialProfile (z : Euc4) : Euc 2 :=
  WithLp.toLp 2 ![‖euc4FstCLM z‖, ‖euc4SndCLM z‖]

/-- Radial-profile center `(1 + sin α / 64, 1 - sin α / 64)` corresponding to `(x, y) = (0, sin α)` (`T₁` core). -/
def outCorT1Center (α : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![1 + Real.sin α / 64, 1 - Real.sin α / 64]

/-- 4-segment continuous barrier arc `c : [0, 4] → Euc 2` in the `(r₁, r₂)` plane:
`[0, 1]` (`T₁`), `[1, 2]` (`full b_B m`), `[2, 5/2]` (`v0ModelOuterSlab`), `[2, 3]` (`M_B.core`),
`[3, 4]` (negative-`r₂` ray to `(63/64, -1)`). -/
def outCorBarrierCurve (α s : ℝ) : Euc 2 :=
  if s ≤ 1 then
    WithLp.toLp 2 ![1 + (-s * Real.cos α + Real.sin α) / 64, 1 + (-s * Real.cos α - Real.sin α) / 64]
  else if s ≤ 2 then
    WithLp.toLp 2 ![1 + (-Real.cos ((2 - s) * α) + Real.sin ((2 - s) * α)) / 64,
      1 + (-Real.cos ((2 - s) * α) - Real.sin ((2 - s) * α)) / 64]
  else if s ≤ 3 then
    WithLp.toLp 2 ![63 / 64, (3 - s) * (63 / 64)]
  else
    WithLp.toLp 2 ![63 / 64, -(s - 3)]

lemma outCor_halfHyperplaneB_fst {z : Euc4} (hz : z ∈ outCorHalfHyperplaneB) :
    0 < ‖euc4FstCLM z‖ ∧ euc4FstCLM z = ‖euc4FstCLM z‖ • rotAngle2D (1 / 16) torusBaseE0 := by
  rcases hz with ⟨r₁, hr₁, hEq⟩
  have hn : ‖euc4FstCLM z‖ = r₁ := by
    rw [hEq, norm_smul, Real.norm_of_nonneg hr₁.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
  exact ⟨hn ▸ hr₁, hn ▸ hEq⟩

lemma outCor_radialProfile_cliffMap {θ φ : Euc 2} {x y α : ℝ}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (h1 : 0 ≤ 1 + (x + y) / 64) (h2 : 0 ≤ 1 + (x - y) / 64) :
    outCorRadialProfile (outCorCliffMap θ φ x y) - outCorT1Center α =
      WithLp.toLp 2 ![(x + (y - Real.sin α)) / 64, (x - (y - Real.sin α)) / 64] := by
  obtain ⟨hn1, hn2⟩ := outCorCliffMap_norms hθ hφ h1 h2
  ext i; fin_cases i
  · change ‖euc4FstCLM (outCorCliffMap θ φ x y)‖ - (1 + Real.sin α / 64) = (x + (y - Real.sin α)) / 64
    rw [hn1]; ring
  · change ‖euc4SndCLM (outCorCliffMap θ φ x y)‖ - (1 - Real.sin α / 64) = (x - (y - Real.sin α)) / 64
    rw [hn2]; ring

lemma continuous_outCorRadialProfile : Continuous outCorRadialProfile :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
    fin_cases i
    · exact euc4FstCLM.continuous.norm
    · exact euc4SndCLM.continuous.norm)

lemma outCor_continuousOn_barrierCurve (α : ℝ) : ContinuousOn (outCorBarrierCurve α) (Icc 0 4) := by
  have hc01 : ContinuousOn (fun s : ℝ => (WithLp.toLp 2 ![1 + (-s * Real.cos α + Real.sin α) / 64,
      1 + (-s * Real.cos α - Real.sin α) / 64] : Euc 2)) (Icc 0 1) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_const.add (((continuous_id.neg.mul continuous_const).add continuous_const).div_const 64)
      · exact continuous_const.add (((continuous_id.neg.mul continuous_const).sub continuous_const).div_const 64))).continuousOn
  have hc12 : ContinuousOn (fun s : ℝ => (WithLp.toLp 2 ![1 + (-Real.cos ((2 - s) * α) + Real.sin ((2 - s) * α)) / 64,
      1 + (-Real.cos ((2 - s) * α) - Real.sin ((2 - s) * α)) / 64] : Euc 2)) (Icc 1 2) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_const.add ((((Real.continuous_cos.comp ((continuous_const.sub continuous_id).mul continuous_const)).neg).add
          (Real.continuous_sin.comp ((continuous_const.sub continuous_id).mul continuous_const))).div_const 64)
      · exact continuous_const.add ((((Real.continuous_cos.comp ((continuous_const.sub continuous_id).mul continuous_const)).neg).sub
          (Real.continuous_sin.comp ((continuous_const.sub continuous_id).mul continuous_const))).div_const 64))).continuousOn
  have hc23 : ContinuousOn (fun s : ℝ => (WithLp.toLp 2 ![63 / 64, (3 - s) * (63 / 64)] : Euc 2)) (Icc 2 3) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i; exact continuous_const; exact (continuous_const.sub continuous_id).mul continuous_const)).continuousOn
  have hc34 : ContinuousOn (fun s : ℝ => (WithLp.toLp 2 ![63 / 64, -(s - 3)] : Euc 2)) (Icc 3 4) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i; exact continuous_const; exact (continuous_id.sub continuous_const).neg)).continuousOn
  have h1 : ContinuousOn (outCorBarrierCurve α) (Icc 0 1) := hc01.congr fun s hs => by
    unfold outCorBarrierCurve; exact ite_eq_left hs.2
  have h2 : ContinuousOn (outCorBarrierCurve α) (Icc 1 2) := hc12.congr fun s hs => by
    unfold outCorBarrierCurve; split_ifs with hle1 hle2
    · have hs1 : s = 1 := le_antisymm hle1 hs.1; rw [hs1]; ext i; fin_cases i <;> simp <;> ring_nf
    · rfl
    all_goals exact (hle2 hs.2).elim
  have h3 : ContinuousOn (outCorBarrierCurve α) (Icc 2 3) := hc23.congr fun s hs => by
    unfold outCorBarrierCurve; split_ifs with hle1 hle2 hle3
    · linarith [hs.1]
    · have hs2 : s = 2 := le_antisymm hle2 hs.1; rw [hs2]; ext i; fin_cases i <;> simp <;> norm_num
    · rfl
    · exact (hle3 hs.2).elim
  have h4 : ContinuousOn (outCorBarrierCurve α) (Icc 3 4) := hc34.congr fun s hs => by
    unfold outCorBarrierCurve; split_ifs with hle1 hle2 hle3
    · linarith [hs.1]
    · linarith [hs.1]
    · have hs3 : s = 3 := le_antisymm hle3 hs.1; rw [hs3]; ext i; fin_cases i <;> simp
    · rfl
  have hcov02 : Icc (0 : ℝ) 2 = Icc 0 1 ∪ Icc 1 2 := by
    ext s; constructor; · intro h; rcases le_total s 1 with h' | h'; exact Or.inl ⟨h.1, h'⟩; exact Or.inr ⟨h', h.2⟩
    · rintro (h | h); exact ⟨h.1, by linarith [h.2]⟩; exact ⟨by linarith [h.1], h.2⟩
  have hcov03 : Icc (0 : ℝ) 3 = Icc 0 2 ∪ Icc 2 3 := by
    ext s; constructor; · intro h; rcases le_total s 2 with h' | h'; exact Or.inl ⟨h.1, h'⟩; exact Or.inr ⟨h', h.2⟩
    · rintro (h | h); exact ⟨h.1, by linarith [h.2]⟩; exact ⟨by linarith [h.1], h.2⟩
  have hcov04 : Icc (0 : ℝ) 4 = Icc 0 3 ∪ Icc 3 4 := by
    ext s; constructor; · intro h; rcases le_total s 3 with h' | h'; exact Or.inl ⟨h.1, h'⟩; exact Or.inr ⟨h', h.2⟩
    · rintro (h | h); exact ⟨h.1, by linarith [h.2]⟩; exact ⟨by linarith [h.1], h.2⟩
  have h02 : ContinuousOn (outCorBarrierCurve α) (Icc 0 2) := by
    rw [hcov02]; exact outCor_continuousOn_union_closed isClosed_Icc isClosed_Icc h1 h2
  have h03 : ContinuousOn (outCorBarrierCurve α) (Icc 0 3) := by
    rw [hcov03]; exact outCor_continuousOn_union_closed isClosed_Icc isClosed_Icc h02 h3
  rw [hcov04]; exact outCor_continuousOn_union_closed isClosed_Icc isClosed_Icc h03 h4

end HalfHyperplaneAndBarrier

/-! ## Section 2: All-`Φ` Surjective 3D Barrier Membership Lemmas on `outCorHalfHyperplaneB` -/

section AllPhiBarrierMembership

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **All-`Φ` Barrier 1 (`T₁`)**: EVERY point `z ∈ outCorHalfHyperplaneB` matching segment `[0, 1]`
lifts into `(S1.t k).torusMap j '' modelPuncturedTorus4D`, regardless of `euc4SndCLM z`'s direction `Φ`! -/
lemma outCor_Hplus_T1_mem
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    {z : Euc4} (hzH : z ∈ outCorHalfHyperplaneB) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hprof : outCorRadialProfile z = outCorBarrierCurve α s) :
    (Qv.Q.cornerChart m).chart.scaledEmbed z ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D := by
  obtain ⟨_, hfst_eq⟩ := outCor_halfHyperplaneB_fst hzH
  have hr1 : ‖euc4FstCLM z‖ = 1 + (-s * Real.cos α + Real.sin α) / 64 := by
    have h := congrArg (fun u : Euc 2 => u 0) hprof
    simpa [outCorRadialProfile, outCorBarrierCurve, hs.2] using h
  have hr2 : ‖euc4SndCLM z‖ = 1 + (-s * Real.cos α - Real.sin α) / 64 := by
    have h := congrArg (fun u : Euc 2 => u 1) hprof
    simpa [outCorRadialProfile, outCorBarrierCurve, hs.2] using h
  have hcos_abs : |Real.cos α| ≤ 1 := Real.abs_cos_le_one α
  have hsin_abs : |Real.sin α| ≤ 1 := Real.abs_sin_le_one α
  have hr1_pos : 0 < ‖euc4FstCLM z‖ := by rw [hr1]; nlinarith [(abs_le.mp hcos_abs).1, (abs_le.mp hcos_abs).2, (abs_le.mp hsin_abs).1, hs.1, hs.2]
  have hr2_pos : 0 < ‖euc4SndCLM z‖ := by rw [hr2]; nlinarith [(abs_le.mp hcos_abs).1, (abs_le.mp hcos_abs).2, (abs_le.mp hsin_abs).2, hs.1, hs.2]
  obtain ⟨u₂, _, hu₂⟩ := swarmAngleShift2D_surjOn (norm_pos_iff.mp hr2_pos)
  have hu₂_norm : ‖u₂‖ = ‖euc4SndCLM z‖ := by rw [← norm_swarmAngleShift2D u₂, hu₂]
  let φ_raw : Euc 2 := -(‖euc4SndCLM z‖⁻¹ • u₂)
  have hφ_raw_norm : ‖φ_raw‖ = 1 := by
    dsimp only [φ_raw]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr2_pos.le), hu₂_norm, inv_mul_cancel₀ hr2_pos.ne']
  let φ₀ : Euc 2 := swarmPuncDiskDiffeo2D.toEquiv.symm φ_raw
  have hφ₀_norm : ‖φ₀‖ = 1 := by
    have h := norm_swarmPuncDiskDiffeo2D φ₀
    simp only [φ₀, Equiv.apply_symm_apply] at h; rw [← h, hφ_raw_norm]
  let v_in : Euc 2 := WithLp.toLp 2 ![-s, (0 : ℝ)]
  have hv_norm : ‖v_in‖ ≤ 1 := by
    have hsq : ‖v_in‖ ^ 2 = s ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v_in, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg v_in, hs.1, hs.2]
  have hQ_gt : (7 / 16 : ℝ) ^ 2 < ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖φ₀ - torusBaseE0‖ ^ 2 := by
    have h4 : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0, torusBaseE0]; norm_num
    nlinarith [sq_nonneg ‖φ₀ - torusBaseE0‖]
  let z_in : Euc4 := torusThickMap torusAntiE0 φ₀ v_in
  have hz_mod : z_in ∈ modelPuncturedTorus4D := by
    refine ⟨((⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩,
              ⟨φ₀, mem_sphere_zero_iff_norm.mpr hφ₀_norm⟩),
             ⟨v_in, mem_closedBall_zero_iff.mpr hv_norm⟩), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖φ₀ - torusBaseE0‖ ^ 2; nlinarith only [hQ_gt]
  have hExt_k := hExt k j; rw [hk] at hExt_k; obtain ⟨ε_ext, hεext0, hEq_ext⟩ := hExt_k
  refine ⟨z_in, hz_mod, ?_⟩
  have hEq_lift := (hEq_ext ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
    ⟨φ₀, mem_sphere_zero_iff_norm.mpr hφ₀_norm⟩ v_in hQ_gt (by linarith)).2
  change (S1.t k).torusMap j z_in = _ at hEq_lift; rw [hEq_lift]
  change (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgnV1 α ρ z_in) = _
  congr 1
  have hvf_eq : swarmParFlipV1 sgnV1 v_in = v_in := by
    ext i; fin_cases i
    · exact swarmParFlipV1_apply0 sgnV1 v_in
    · change (swarmParFlipV1 sgnV1 v_in) 1 = v_in 1; rw [swarmParFlipV1_apply1]; split_ifs <;> simp [v_in]
  have hvn_eq : normalStripMap α ρ v_in = WithLp.toLp 2 ![-s * Real.cos α, Real.sin α] := by
    have hsd0 : stripDeriv 0 = 1 := by rw [stripDeriv_eq_arcsin_deriv (by simp)]; norm_num
    ext i; fin_cases i
    · change (-s) * Real.cos (α + ρ * stripAngle 0) * stripDeriv 0 = -s * Real.cos α
      rw [stripAngle_zero, hsd0, mul_zero, add_zero, mul_one]
    · change Real.sin (α + ρ * stripAngle 0) = Real.sin α; rw [stripAngle_zero, mul_zero, add_zero]
  have hanti_fix (lam : ℝ) : swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D.toEquiv torusAntiE0) = torusAntiE0 := by
    have h0 : torusAntiE0 = rotAngle2D 0 torusAntiE0 := (rotAngle2D_zero _).symm
    rw [h0, swarmPuncDiskDiffeo2D_eq_id_near_anti (by norm_num),
      swarmNarrowPinchMap_rotAntiE0 lam (by norm_num), mul_zero, rotAngle2D_zero]
  have hphi_fix : swarmNarrowPinchMap (phiPinchScale ρ v_in) (swarmPuncDiskDiffeo2D.toEquiv φ₀) = φ_raw := by
    rw [phiPinchScale_eq_one (show v_in 0 ≤ 0 by change -s ≤ 0; linarith [hs.1]), swarmNarrowPinchMap_one]
    exact Equiv.apply_symm_apply _ _
  have hv0_lt : |v_in 0| < 2 := by change |-s| < 2; rw [abs_neg, abs_of_nonneg hs.1]; linarith [hs.2]
  have hv1_lt : |v_in 1| < 2 := by change |(0 : ℝ)| < 2; norm_num
  have hinv_in := torusThickInv_leftInverse_open norm_torusAntiE0 hφ₀_norm hv0_lt hv1_lt
  have hinv_pre := torusThickInv_leftInverse_open
    (by rw [norm_swarmPuncDiskDiffeo2D, norm_torusAntiE0]) (by rw [norm_swarmPuncDiskDiffeo2D, hφ₀_norm]) hv0_lt hv1_lt
  have hstrip : swarmParStrip4D sgnV1 α ρ z_in =
      torusThickMap torusAntiE0 φ_raw (WithLp.toLp 2 ![-s * Real.cos α, Real.sin α]) := by
    unfold swarmParStrip4D swarmNarrowStrip4D swarmParPreMap z_in
    rw [hinv_in.1, hinv_in.2.1, hinv_in.2.2.1, hvf_eq, hinv_pre.1, hinv_pre.2.1, hinv_pre.2.2.1]
    dsimp only; rw [hanti_fix, hphi_fix, hvn_eq]
  have hx_lt2 : |(WithLp.toLp 2 ![-s * Real.cos α, Real.sin α] : Euc 2) 0| < 2 := by
    simp only [Matrix.cons_val_zero, abs_mul, abs_neg, abs_of_nonneg hs.1]; nlinarith [hs.1, hs.2, hcos_abs, abs_nonneg (Real.cos α)]
  have hy_lt2 : |(WithLp.toLp 2 ![-s * Real.cos α, Real.sin α] : Euc 2) 1| < 2 := by
    simp only [Matrix.cons_val_one]; exact hsin_abs.trans_lt (by norm_num)
  have hneg_anti : -torusAntiE0 = torusBaseE0 := by ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
  unfold swarmParTorusMap; rw [hstrip, a4CliffordTwist_torusThickMap norm_torusAntiE0 hφ_raw_norm hx_lt2 hy_lt2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hneg_anti]
  rw [← hr1, ← hr2]
  have h1_eq : swarmAngleShift2D (‖euc4FstCLM z‖ • torusBaseE0) = euc4FstCLM z :=
    (show swarmAngleShift2D (‖euc4FstCLM z‖ • torusBaseE0) = ‖euc4FstCLM z‖ • rotAngle2D (1 / 16) torusBaseE0 by
      simpa [rotAngle2D_zero, swarmShiftAngle_zero] using swarmAngleShift2D_smul_rotBase hr1_pos 0).trans hfst_eq.symm
  have h2_eq : swarmAngleShift2D (‖euc4SndCLM z‖ • (-φ_raw)) = euc4SndCLM z := by
    dsimp only [φ_raw]; rw [neg_neg, smul_smul, mul_inv_cancel₀ hr2_pos.ne', one_smul, hu₂]
  unfold swarmPsiShift
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4] at h1_eq h2_eq ⊢
  rw [h1_eq, h2_eq]; exact euc2ProdToEuc4_euc4ToEuc2Prod z

/-- **All-`Φ` Barrier 2 (`full b_B m`)**: EVERY point `z ∈ outCorHalfHyperplaneB` matching segment
`[1, 2]` lifts into full `‖w‖ ≤ 1` `b_B m`, regardless of `euc4SndCLM z`'s direction `Φ`! -/
lemma outCor_Hplus_fullBB_mem
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) (m : Qv.Q.S.κ)
    {α : ℝ} (hα0 : 0 < α) (hα8 : α ≤ 1 / 8)
    {z : Euc4} (hzH : z ∈ outCorHalfHyperplaneB) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2)
    (hprof : outCorRadialProfile z = outCorBarrierCurve α s) :
    (Qv.Q.cornerChart m).chart.scaledEmbed z ∈
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  obtain ⟨_, hfst_eq⟩ := outCor_halfHyperplaneB_fst hzH
  set β : ℝ := (2 - s) * α
  have hβ0 : 0 ≤ β := mul_nonneg (by linarith [hs.2]) hα0.le
  have hβ8 : β ≤ 1 / 8 := by dsimp only [β]; nlinarith [hs.1, hs.2]
  have hbar : outCorBarrierCurve α s =
      WithLp.toLp 2 ![1 + (-Real.cos β + Real.sin β) / 64, 1 + (-Real.cos β - Real.sin β) / 64] := by
    unfold outCorBarrierCurve; split_ifs with h1 h2
    · have hs1 : s = 1 := le_antisymm h1 hs.1; subst hs1
      have hβa : β = α := by dsimp only [β]; ring
      rw [hβa]; ext i; fin_cases i <;> simp
    · rfl
    all_goals exact (h2 hs.2).elim
  have hr1 : ‖euc4FstCLM z‖ = 1 - (Real.cos (-β) + Real.sin (-β)) / 64 := by
    have h := congrArg (fun u : Euc 2 => u 0) (hprof.trans hbar)
    simp [outCorRadialProfile] at h; rw [h, Real.cos_neg, Real.sin_neg]; ring
  have hr2 : ‖euc4SndCLM z‖ = 1 - (Real.cos (-β) - Real.sin (-β)) / 64 := by
    have h := congrArg (fun u : Euc 2 => u 1) (hprof.trans hbar)
    simp [outCorRadialProfile] at h; rw [h, Real.cos_neg, Real.sin_neg]; ring
  have hr2_pos : 0 < ‖euc4SndCLM z‖ := by
    rw [hr2]; linarith [(abs_le.mp (Real.abs_cos_le_one (-β))).2, (abs_le.mp (Real.abs_sin_le_one (-β))).1]
  let v₂ : Euc 2 := ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z
  have hv₂_norm : ‖v₂‖ = 1 := by
    dsimp only [v₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr2_pos.le), inv_mul_cancel₀ hr2_pos.ne']
  obtain ⟨u_pos, hu_pos⟩ := swarmDiskShift2D_bijective.2 v₂
  have hu_norm : ‖u_pos‖ = 1 := by rw [← norm_swarmDiskShift2D u_pos, hu_pos, hv₂_norm]
  let w_att : ClosedD2 := ⟨WithLp.toLp 2 ![(0 : ℝ), -8 * β], mem_closedBall_zero_iff.mpr (by
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), -8 * β] : Euc 2)‖ ^ 2 = (8 * β) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]; rw [mul_pow, sq_abs]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), -8 * β] : Euc 2)])⟩
  let p_att : attachingRegion :=
    ⟨(⟨-u_pos, mem_closedBall_zero_iff.mpr (by rw [norm_neg, hu_norm])⟩, w_att),
     mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, hu_norm])⟩
  refine ⟨p_att, ?_⟩
  rw [hLift.basisB_map_eq m p_att, ← swarmModelMeridianB.agrees_boundary p_att]
  congr 1; change swarmMeridianBExt (handleToEuc4 p_att.1) = z
  unfold swarmMeridianBExt; dsimp only
  have hp0 : (euc4SndCLM (handleToEuc4 p_att.1)) 0 / 8 = 0 := by
    simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_att, w_att]
  have hp1 : (euc4SndCLM (handleToEuc4 p_att.1)) 1 / 8 = -β := by
    simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_att, w_att]; ring
  have hpf : euc4FstCLM (handleToEuc4 p_att.1) = -u_pos := by
    simp [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_att]
  rw [hp0, hp1, hpf, swarmShiftAngle_zero, ← hr1, ← hr2, neg_neg, hu_pos]
  have h2_eq : ‖euc4SndCLM z‖ • v₂ = euc4SndCLM z := by
    dsimp only [v₂]; rw [smul_smul, mul_inv_cancel₀ hr2_pos.ne', one_smul]
  rw [← hfst_eq, h2_eq]; exact euc2ProdToEuc4_euc4ToEuc2Prod z

/-- **All-`Φ` Barrier 3A (`v0ModelOuterSlab ⊆ exactNeckAndSlab Qv m`)**: EVERY point
`z ∈ outCorHalfHyperplaneB` matching `[2, 5/2]` lifts into `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`! -/
lemma outCor_Hplus_outerSlab_mem
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ) (α : ℝ)
    {z : Euc4} (hzH : z ∈ outCorHalfHyperplaneB) {s : ℝ} (hs : s ∈ Icc (2 : ℝ) (5 / 2))
    (hprof : outCorRadialProfile z = outCorBarrierCurve α s) :
    (Qv.Q.cornerChart m).chart.scaledEmbed z ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m := by
  obtain ⟨_, hfst_eq⟩ := outCor_halfHyperplaneB_fst hzH
  have hbar : outCorBarrierCurve α s = WithLp.toLp 2 ![63 / 64, (3 - s) * (63 / 64)] := by
    unfold outCorBarrierCurve; split_ifs with h1 h2 h3
    · linarith [hs.1]
    · have hs2 : s = 2 := le_antisymm h2 hs.1; rw [hs2]; ext i; fin_cases i <;> simp <;> norm_num
    · rfl
    · linarith [hs.2]
  have hr1 : ‖euc4FstCLM z‖ = 63 / 64 := by
    simpa [outCorRadialProfile] using congrArg (fun u : Euc 2 => u 0) (hprof.trans hbar)
  have hr2 : ‖euc4SndCLM z‖ = (3 - s) * (63 / 64) := by
    simpa [outCorRadialProfile] using congrArg (fun u : Euc 2 => u 1) (hprof.trans hbar)
  let v₂ : Euc 2 := (63 / 64 : ℝ)⁻¹ • euc4SndCLM z
  have hv₂_norm : ‖v₂‖ = 3 - s := by
    dsimp only [v₂]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hr2]; ring
  obtain ⟨u_pos, hu_pos⟩ := swarmDiskShift2D_bijective.2 v₂
  have hu_norm : ‖u_pos‖ = 3 - s := by rw [← norm_swarmDiskShift2D u_pos, hu_pos, hv₂_norm]
  let p_s : StandardHandle :=
    (⟨-u_pos, mem_closedBall_zero_iff.mpr (by rw [norm_neg, hu_norm]; linarith [hs.1])⟩,
     ⟨0, mem_closedBall_self zero_le_one⟩)
  right
  refine ⟨swarmModelMeridianB.framing p_s, ⟨p_s, ⟨by change (1 / 2 : ℝ) ≤ ‖-u_pos‖; rw [norm_neg, hu_norm]; linarith [hs.2], rfl⟩, rfl⟩, ?_⟩
  congr 1; change swarmMeridianBExt (handleToEuc4 p_s) = z
  unfold swarmMeridianBExt; dsimp only
  have hp0 : (euc4SndCLM (handleToEuc4 p_s)) 0 / 8 = 0 := by simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_s]
  have hp1 : (euc4SndCLM (handleToEuc4 p_s)) 1 / 8 = 0 := by simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_s]
  have hpf : euc4FstCLM (handleToEuc4 p_s) = -u_pos := by simp [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_s]
  rw [hp0, hp1, hpf, Real.cos_zero, Real.sin_zero, swarmShiftAngle_zero, neg_neg, hu_pos]
  have h63 : (1 : ℝ) - (1 + 0) / 64 = 63 / 64 := by norm_num
  have h63' : (1 : ℝ) - (1 - 0) / 64 = 63 / 64 := by norm_num
  rw [h63, h63', ← hr1, ← hfst_eq]
  have h2_eq : (63 / 64 : ℝ) • v₂ = euc4SndCLM z := by
    dsimp only [v₂]; rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  rw [hr1, h2_eq]; exact euc2ProdToEuc4_euc4ToEuc2Prod z

/-- **All-`Φ` Barrier 3B (`M_B.core`)**: EVERY point `z ∈ outCorHalfHyperplaneB` matching `[2, 3]`
(down to `r₂ = 0`!) lies in `Set.range swarmModelMeridianB.core`! -/
lemma outCor_Hplus_MBcore_mem (α : ℝ)
    {z : Euc4} (hzH : z ∈ outCorHalfHyperplaneB) {s : ℝ} (hs : s ∈ Icc (2 : ℝ) 3)
    (hprof : outCorRadialProfile z = outCorBarrierCurve α s) :
    z ∈ Set.range swarmModelMeridianB.core := by
  obtain ⟨_, hfst_eq⟩ := outCor_halfHyperplaneB_fst hzH
  have hbar : outCorBarrierCurve α s = WithLp.toLp 2 ![63 / 64, (3 - s) * (63 / 64)] := by
    unfold outCorBarrierCurve; split_ifs with h1 h2 h3
    · linarith [hs.1]
    · have hs2 : s = 2 := le_antisymm h2 hs.1; rw [hs2]; ext i; fin_cases i <;> simp <;> norm_num
    · rfl
    · exact (h3 hs.2).elim
  have hr1 : ‖euc4FstCLM z‖ = 63 / 64 := by
    simpa [outCorRadialProfile] using congrArg (fun u : Euc 2 => u 0) (hprof.trans hbar)
  have hr2 : ‖euc4SndCLM z‖ = (3 - s) * (63 / 64) := by
    simpa [outCorRadialProfile] using congrArg (fun u : Euc 2 => u 1) (hprof.trans hbar)
  rw [swarmModelMeridianB_core_range]
  refine ⟨?_, ?_⟩
  · change euc4FstCLM z = swarmMeridianNormalB
    rw [hfst_eq, hr1]; unfold swarmMeridianNormalB; norm_num
  · change ‖euc4SndCLM z‖ ≤ swarmMeridianRadiusB
    rw [hr2]; unfold swarmMeridianRadiusB; nlinarith [hs.1, hs.2]

end AllPhiBarrierMembership

/-! ## Section 3: Unrestricted 4D Case-B Slice-Loop & Angular-Bumped Torus Obstructions -/

section CaseB4DObstructions

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Shared homotopy-winding engine: if `γ` in `Euc4` has radial profile winding nontrivially around
`outCorT1Center α` and satisfies `(outCorBarrierCurve α s_end) 1 < ‖euc4SndCLM (γ t)‖` for all `t`,
then `outCorRadialProfile (γ t₀) = outCorBarrierCurve α s₀` for some `(s₀, t₀) ∈ [0, s_end] × [0, 2π]`. -/
private lemma outCor_radialProfile_hits_barrier_of_winding
    {α s_end : ℝ} (hs0 : 0 ≤ s_end) (hs4 : s_end ≤ 4)
    {γ : ℝ → Euc4} (hγ_cont : ContinuousOn γ (Icc 0 (2 * Real.pi))) (hγ_closed : γ (2 * Real.pi) = γ 0)
    (hγ_top : ∀ t ∈ Icc 0 (2 * Real.pi), (outCorBarrierCurve α s_end) 1 < ‖euc4SndCLM (γ t)‖)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Icc 0 (2 * Real.pi)))
    (hθ_lift : ∀ t ∈ Icc 0 (2 * Real.pi),
      outCorRadialProfile (γ t) - outCorT1Center α =
        ‖outCorRadialProfile (γ t) - outCorT1Center α‖ • outCorUnitVec (θ t))
    (hθ_nz : θ (2 * Real.pi) - θ 0 ≠ 0) :
    ∃ s₀ ∈ Icc 0 s_end, ∃ t₀ ∈ Icc 0 (2 * Real.pi),
      outCorRadialProfile (γ t₀) = outCorBarrierCurve α s₀ := by
  by_contra hno; push Not at hno
  let F : ℝ × ℝ → Euc 2 := fun p => outCorRadialProfile (γ p.2) - outCorBarrierCurve α p.1
  have hF_cont : ContinuousOn F (Icc 0 s_end ×ˢ Icc 0 (2 * Real.pi)) :=
    (continuous_outCorRadialProfile.comp_continuousOn (hγ_cont.comp continuousOn_snd fun _ hp => (by exact hp.2))).sub
      (((outCor_continuousOn_barrierCurve α).mono (Icc_subset_Icc_right hs4)).comp continuousOn_fst fun _ hp => (by exact hp.1))
  have hF_ne : ∀ p ∈ Icc 0 s_end ×ˢ Icc 0 (2 * Real.pi), F p ≠ 0 := fun p hp h0 =>
    hno p.1 hp.1 p.2 hp.2 (sub_eq_zero.mp h0)
  have hF_closed : ∀ s ∈ Icc 0 s_end, F (s, 2 * Real.pi) = F (s, 0) := fun s _ => by dsimp only [F]; rw [hγ_closed]
  have hc0 : outCorBarrierCurve α 0 = outCorT1Center α := by
    unfold outCorBarrierCurve outCorT1Center; rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    ext i; fin_cases i <;> simp; ring
  have h2pi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨θ₁, hθ1_cont, hθ1_lift⟩ := outCor_exists_angle_lift h2pi0
    (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨⟨hs0, le_rfl⟩, ht⟩)
    (fun t ht => hF_ne (s_end, t) ⟨⟨hs0, le_rfl⟩, ht⟩)
  have hEq_wind : θ (2 * Real.pi) - θ 0 = θ₁ (2 * Real.pi) - θ₁ 0 :=
    outCor_winding_homotopy_invariant hs0 hF_cont hF_ne hF_closed hθ_cont hθ1_cont
      (fun t ht => by dsimp only [F]; rw [hc0]; exact hθ_lift t ht) hθ1_lift
  let w : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hw_norm : ‖w‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [w]
  have hzero : θ₁ (2 * Real.pi) - θ₁ 0 = 0 :=
    outCor_winding_zero_of_halfplane hw_norm
      (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨⟨hs0, le_rfl⟩, ht⟩)
      (hF_closed s_end ⟨hs0, le_rfl⟩)
      (fun t ht => by
        change 0 < (0 : ℝ) * (F (s_end, t)) 0 + 1 * (‖euc4SndCLM (γ t)‖ - (outCorBarrierCurve α s_end) 1)
        linarith [hγ_top t ht]) hθ1_cont hθ1_lift
  exact hθ_nz (hEq_wind.trans hzero)

/-- **Unrestricted 4D Case-B Slice-Loop Obstruction — Theorem 1 (Outer-Slab Form)**:
ANY continuous closed 4D loop `γ` in `outCorHalfHyperplaneB` with `63/128 < ‖euc4SndCLM (γ t)‖`
(arbitrary varying second angle `Φ(t)`, arbitrary `r₁(t) > 0`, NO upper bound on `‖γ t‖` — even
leaving `Metric.ball 0 2`!) whose radial profile winds nontrivially around `outCorT1Center α` MUST hit
`T₁ ∪ full b_B m ∪ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m` (completely independent of how
`sep.M_B1 m` is pushed inside `‖u‖ < 1/2`!). -/
theorem outCor_caseB_4d_slice_loop_hits_T1_bB_or_neckSlab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1) (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (γ : ℝ → Euc4) (hγ_cont : ContinuousOn γ (Icc 0 (2 * Real.pi))) (hγ_closed : γ (2 * Real.pi) = γ 0)
    (hγ_H : ∀ t ∈ Icc 0 (2 * Real.pi), γ t ∈ outCorHalfHyperplaneB)
    (hγ_r2 : ∀ t ∈ Icc 0 (2 * Real.pi), (63 / 128 : ℝ) < ‖euc4SndCLM (γ t)‖)
    (θ : ℝ → ℝ) (hθ_cont : ContinuousOn θ (Icc 0 (2 * Real.pi)))
    (hθ_lift : ∀ t ∈ Icc 0 (2 * Real.pi),
      outCorRadialProfile (γ t) - outCorT1Center α =
        ‖outCorRadialProfile (γ t) - outCorT1Center α‖ • outCorUnitVec (θ t))
    (hθ_nz : θ (2 * Real.pi) - θ 0 ≠ 0) :
    ∃ t₀ ∈ Icc 0 (2 * Real.pi),
      (Qv.Q.cornerChart m).chart.scaledEmbed (γ t₀) ∈
        ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∪
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ∪
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m := by
  have hKd := hKind k j; rw [hk] at hKd; obtain ⟨hα0, hα200, _, _, _⟩ := hKd
  have htop : ∀ t ∈ Icc 0 (2 * Real.pi), (outCorBarrierCurve α (5 / 2)) 1 < ‖euc4SndCLM (γ t)‖ := fun t ht => by
    have hval : (outCorBarrierCurve α (5 / 2)) 1 = 63 / 128 := by
      unfold outCorBarrierCurve; norm_num
    rw [hval]; exact hγ_r2 t ht
  obtain ⟨s₀, hs₀, t₀, ht₀, hprof⟩ := outCor_radialProfile_hits_barrier_of_winding
    (by norm_num) (by norm_num) hγ_cont hγ_closed htop hθ_cont hθ_lift hθ_nz
  refine ⟨t₀, ht₀, ?_⟩
  by_cases h1 : s₀ ≤ 1
  · exact Or.inl (Or.inl (outCor_Hplus_T1_mem Qv hLift S1 hExt hk (hγ_H t₀ ht₀) ⟨hs₀.1, h1⟩ hprof))
  · by_cases h2 : s₀ ≤ 2
    · exact Or.inl (Or.inr (outCor_Hplus_fullBB_mem Qv hLift m hα0 (by linarith) (hγ_H t₀ ht₀) ⟨le_of_not_ge h1, h2⟩ hprof))
    · exact Or.inr (outCor_Hplus_outerSlab_mem Qv m α (hγ_H t₀ ht₀) ⟨le_of_not_ge h2, hs₀.2⟩ hprof)

/-- **Unrestricted 4D Case-B Slice-Loop Obstruction — Theorem 2 (Zero-Radius-Bound Form)**:
With ZERO lower bound on `‖euc4SndCLM (γ t)‖` and ZERO upper bound on `‖γ t‖` (even `‖γ t‖ > 2`!),
ANY continuous closed 4D loop in `outCorHalfHyperplaneB` whose radial profile winds nontrivially
around `outCorT1Center α` MUST hit `T₁ ∪ full b_B m ∪ scaledEmbed '' Set.range swarmModelMeridianB.core`! -/
theorem outCor_caseB_4d_slice_loop_hits_T1_bB_or_MBcore
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1) (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (γ : ℝ → Euc4) (hγ_cont : ContinuousOn γ (Icc 0 (2 * Real.pi))) (hγ_closed : γ (2 * Real.pi) = γ 0)
    (hγ_H : ∀ t ∈ Icc 0 (2 * Real.pi), γ t ∈ outCorHalfHyperplaneB)
    (θ : ℝ → ℝ) (hθ_cont : ContinuousOn θ (Icc 0 (2 * Real.pi)))
    (hθ_lift : ∀ t ∈ Icc 0 (2 * Real.pi),
      outCorRadialProfile (γ t) - outCorT1Center α =
        ‖outCorRadialProfile (γ t) - outCorT1Center α‖ • outCorUnitVec (θ t))
    (hθ_nz : θ (2 * Real.pi) - θ 0 ≠ 0) :
    ∃ t₀ ∈ Icc 0 (2 * Real.pi),
      (Qv.Q.cornerChart m).chart.scaledEmbed (γ t₀) ∈
        ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∪
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ∪
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' Set.range swarmModelMeridianB.core) := by
  have hKd := hKind k j; rw [hk] at hKd; obtain ⟨hα0, hα200, _, _, _⟩ := hKd
  have htop : ∀ t ∈ Icc 0 (2 * Real.pi), (outCorBarrierCurve α 4) 1 < ‖euc4SndCLM (γ t)‖ := fun t _ => by
    have hval : (outCorBarrierCurve α 4) 1 = -1 := by unfold outCorBarrierCurve; norm_num
    rw [hval]; linarith [norm_nonneg (euc4SndCLM (γ t))]
  obtain ⟨s₀, hs₀, t₀, ht₀, hprof⟩ := outCor_radialProfile_hits_barrier_of_winding
    (by norm_num) le_rfl hγ_cont hγ_closed htop hθ_cont hθ_lift hθ_nz
  refine ⟨t₀, ht₀, ?_⟩
  by_cases h1 : s₀ ≤ 1
  · exact Or.inl (Or.inl (outCor_Hplus_T1_mem Qv hLift S1 hExt hk (hγ_H t₀ ht₀) ⟨hs₀.1, h1⟩ hprof))
  · by_cases h2 : s₀ ≤ 2
    · exact Or.inl (Or.inr (outCor_Hplus_fullBB_mem Qv hLift m hα0 (by linarith) (hγ_H t₀ ht₀) ⟨le_of_not_ge h1, h2⟩ hprof))
    · by_cases h3 : s₀ ≤ 3
      · exact Or.inr ⟨γ t₀, outCor_Hplus_MBcore_mem α (hγ_H t₀ ht₀) ⟨le_of_not_ge h2, h3⟩ hprof, rfl⟩
      · exfalso
        have hlt : (outCorBarrierCurve α s₀) 1 < 0 := by
          rw [outCorBarrierCurve, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          change -(s₀ - 3) < 0; linarith [lt_of_not_ge h3]
        have hge : 0 ≤ (outCorRadialProfile (γ t₀)) 1 := norm_nonneg (euc4SndCLM (γ t₀))
        rw [hprof] at hge; linarith

/-- **4D Angular-Bumped Case-B Torus Obstruction (`outCor_caseB_4d_bumped_torus_obstruction`)**:
Even if a 4D Case-B shell applies ANY continuous Case-A-style first-angle bump `g : ℝ → ℝ`
(`g (2π) = g 0`) so that `euc4FstCLM (F (ϑ, ψ)) = r₁ (ϑ, ψ) • rotAngle2D (ϑ + g ψ) torusBaseE0`
(`r₁ > 0`), with completely unrestricted second component `euc4SndCLM (F (ϑ, ψ))` and NO ball bound,
evaluating along the bumped meridian slice `ϑ = 1/16 - g ψ` forces hits on `T₁ ∪ full b_B m ∪ M_B.core`
(unconditionally) and on `T₁ ∪ full b_B m ∪ exactNeckAndSlab Qv m` (whenever `63/128 < ‖euc4SndCLM‖`). -/
theorem outCor_caseB_4d_bumped_torus_obstruction
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1) (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (F : ℝ × ℝ → Euc4) (hF_cont : Continuous F) (hF_per : ∀ ϑ, F (ϑ, 2 * Real.pi) = F (ϑ, 0))
    (g : ℝ → ℝ) (hg_cont : ContinuousOn g (Icc 0 (2 * Real.pi))) (hg_closed : g (2 * Real.pi) = g 0)
    (r₁ : ℝ × ℝ → ℝ) (hr₁_pos : ∀ p, 0 < r₁ p)
    (hF_fst : ∀ ϑ ψ, euc4FstCLM (F (ϑ, ψ)) = r₁ (ϑ, ψ) • rotAngle2D (ϑ + g ψ) torusBaseE0)
    (θ : ℝ → ℝ) (hθ_cont : ContinuousOn θ (Icc 0 (2 * Real.pi)))
    (hθ_lift : ∀ ψ ∈ Icc 0 (2 * Real.pi),
      outCorRadialProfile (F (1 / 16 - g ψ, ψ)) - outCorT1Center α =
        ‖outCorRadialProfile (F (1 / 16 - g ψ, ψ)) - outCorT1Center α‖ • outCorUnitVec (θ ψ))
    (hθ_nz : θ (2 * Real.pi) - θ 0 ≠ 0) :
    (∃ ψ₀ ∈ Icc 0 (2 * Real.pi),
      (Qv.Q.cornerChart m).chart.scaledEmbed (F (1 / 16 - g ψ₀, ψ₀)) ∈
        ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∪
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ∪
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' Set.range swarmModelMeridianB.core)) ∧
    ((∀ ψ ∈ Icc 0 (2 * Real.pi), (63 / 128 : ℝ) < ‖euc4SndCLM (F (1 / 16 - g ψ, ψ))‖) →
      ∃ ψ₀ ∈ Icc 0 (2 * Real.pi),
        (Qv.Q.cornerChart m).chart.scaledEmbed (F (1 / 16 - g ψ₀, ψ₀)) ∈
          ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∪
          Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ∪
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  let γ : ℝ → Euc4 := fun ψ => F (1 / 16 - g ψ, ψ)
  have hγ_cont : ContinuousOn γ (Icc 0 (2 * Real.pi)) :=
    hF_cont.comp_continuousOn ((continuousOn_const.sub hg_cont).prodMk continuousOn_id)
  have hγ_closed : γ (2 * Real.pi) = γ 0 := by dsimp only [γ]; rw [hg_closed, hF_per]
  have hγ_H : ∀ ψ ∈ Icc 0 (2 * Real.pi), γ ψ ∈ outCorHalfHyperplaneB := fun ψ _ =>
    ⟨r₁ (1 / 16 - g ψ, ψ), hr₁_pos _, by
      dsimp only [γ]; rw [hF_fst, sub_add_cancel]⟩
  exact ⟨outCor_caseB_4d_slice_loop_hits_T1_bB_or_MBcore Qv hLift S1 hKind hExt hk γ
      hγ_cont hγ_closed hγ_H θ hθ_cont hθ_lift hθ_nz,
    fun hr2 => outCor_caseB_4d_slice_loop_hits_T1_bB_or_neckSlab Qv hLift S1 hKind hExt hk γ
      hγ_cont hγ_closed hγ_H hr2 θ hθ_cont hθ_lift hθ_nz⟩

end CaseB4DObstructions

#print axioms outCor_halfHyperplaneB_fst
#print axioms outCor_radialProfile_cliffMap
#print axioms continuous_outCorRadialProfile
#print axioms outCor_continuousOn_barrierCurve
#print axioms outCor_Hplus_T1_mem
#print axioms outCor_Hplus_fullBB_mem
#print axioms outCor_Hplus_outerSlab_mem
#print axioms outCor_Hplus_MBcore_mem
#print axioms outCor_caseB_4d_slice_loop_hits_T1_bB_or_neckSlab
#print axioms outCor_caseB_4d_slice_loop_hits_T1_bB_or_MBcore
#print axioms outCor_caseB_4d_bumped_torus_obstruction

end Poincare4DModern.Core
