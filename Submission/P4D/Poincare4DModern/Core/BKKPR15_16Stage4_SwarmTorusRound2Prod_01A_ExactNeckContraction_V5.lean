-- AUTO-GENERATED W4 V5 PORT from `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusRound2Prod_01A_ExactNeckContraction.lean`
-- by AGY #60 (`../tmp/port_torus_v5.py`). Targets `P1AStage4TorusAttachments_v5_canon`.

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Obligation 2B — Module 01A: Obstruction Audit & Exact-Neck Round-2 Contraction Sphere
(`BKKPR15_16Stage4_SwarmTorusRound2Prod_01A_ExactNeckContraction`)

1. **Formal Obstruction Audit (`ObstructionAudit`)**:
   - Proves `swarm_round2Prod_coreUpdate_empty_of_parTorus` and
     `swarm_round2Prod_stage1Stage2CapB_empty_of_parTorus`: for EVERY `S1 : SwarmTorusStage1NeckHandoff`
     that has at least one `.parallelTorus` puncture `(l, j)`, AGY #33's
     `SwarmTwoRoundCoreUpdateData S2_r1` and `SwarmTwoRoundStage1Stage2CapBData` are **provably empty**
     (because `hTor_clear_core` / `hTor_clear` demand disjointness from the full
     `Qv.swarmClosedTorusCarrier k` and full outer half-collar `halfCol`, whereas every Stage-1
     parallel torus attaches its `basisA`/`basisB` inside `Qv.swarmClosedTorusCarrier k` and its
     `basisB` inside `halfCol`).
2. **Exact-Neck Round-2 Contraction Sphere Builder (`ExactContractionBuilder`)**:
   - Fixes the `SwarmLiftedContraction` omission (`neck_eq`) cleanly at fixed `η_neck = 1 / 16`
     via `v = 0` Jacobian regularity + compactness normal-fiber shrinking (`s₀ ∈ (0, 1]`),
     requiring ONLY the public lemmas of `SwarmContractionModel4D`.
   - Exports `exists_swarmRound2_exact_contraction_of_capB`: turns ANY smooth regular Round-2 B-cap
     `M_B` matching `scaledEmbed ∘ swarmModelMeridianB` on `{1/2 ≤ ‖u‖ ≤ 1}` (whose two contraction
     sheets `M_B.disc.framing (·, swarmContractionOffset s)` avoid all outer collars and all Whitney
     cores) into a literal `D : SwarmGuideContractionSphere Qv k η_sph` whose core satisfies the
     **EXACT** identity:
     - `∀ u ∈ swarmContractionNeck, D.sphere.core u = scaledEmbed (swarmBlendNeckShifted (1/16) (u.1, 0))`
     - `∀ s u, D.sphere.core (swarmContractionCapParam s u) = M_B.disc.framing (u, swarmContractionOffset s)`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Formal Obstruction Proof for Over-Approximate `Qv.swarmClosedTorusCarrier k` / `halfCol` Clearance -/

section ObstructionAudit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma r2p_torusBasisAMap_mem (p : attachingRegion) :
    torusBasisAMap p ∈ modelPuncturedTorus4D := by
  have hrot_anti_dist : ∀ x : ℝ, |x| ≤ 1 →
      (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * x) torusAntiE0 - torusBaseE0‖ ^ 2 := fun x hx => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero, Real.norm_eq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * x)
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * x) := by
      apply Real.cos_pos_of_mem_Ioo
      have ha : |(1 / 8 : ℝ) * x| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
      constructor <;> linarith [abs_le.mp ha]
    nlinarith
  have hnorm_anti : ‖torusAntiE0‖ = 1 := by
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]
  have hv0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  refine ⟨((⟨p.1.1.1, p.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, hnorm_anti]⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  linarith [hrot_anti_dist _ hv0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

/-- Every Stage-1 `.parallelTorus` puncture `(l, j)` targeting label `k` maps `torusBasisAMap p₀`
directly into `Qv.swarmClosedTorusCarrier k`! -/
theorem swarm_round2Prod_parTorus_hits_closedTorusCarrier
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    {l : Qv.Q.S.κ} {j : Fin (S1.C l).g}
    (hPar : S1.isParTorus l j) :
    ∃ y : M, y ∈ (S1.t l).torusMap j '' modelPuncturedTorus4D ∧
      y ∈ Qv.swarmClosedTorusCarrier (S1.parTorusLabel l j hPar) := by
  let p₀ : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  refine ⟨(S1.t l).torusMap j (torusBasisAMap p₀),
    ⟨torusBasisAMap p₀, r2p_torusBasisAMap_mem p₀, rfl⟩, ?_⟩
  unfold SwarmTorusStage1NeckHandoff.parTorusLabel
  split
  · rename_i hEq
    simp [SwarmTorusStage1NeckHandoff.isParTorus, hEq] at hPar
  · rename_i k sgn α ρ_par hα hρ0 hρ hbasisA _ hEq
    rw [hbasisA p₀]
    let jA : PreparedCapIndex (Qv.Q.transverseSurface k) :=
      Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
    have hA8 : |8 * α| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hbdy := ((Qv.capSmooth k jA).swarmParSubCap sgn hA8 hρ0 hρ).disc.agrees_boundary p₀
    rw [hbdy]
    left
    exact (Qv.Q.transverseSurface k).body.basisA_subset
      ((0 : Fin 1).cast (Qv.Q.genus_one k).symm) ⟨_, rfl⟩

/-- **Formal Obstruction Theorem 1**: For ANY `S1 : SwarmTorusStage1NeckHandoff Qv hLift` possessing
even ONE `.parallelTorus` puncture `(l, j)`, AGY #33's `SwarmTwoRoundCoreUpdateData S2_r1` is
**provably empty** (its `hTor_clear_core` field demands disjointness from the full
`Qv.swarmClosedTorusCarrier k`, contradicting `swarm_round2Prod_parTorus_hits_closedTorusCarrier`)! -/
theorem swarm_round2Prod_coreUpdate_empty_of_parTorus
    {η η_branch η_capB : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (S2 : SwarmTorusStage2BranchHandoff S1 η_branch)
    {l : Qv.Q.S.κ} {j : Fin (S1.C l).g} (hPar : S1.isParTorus l j) :
    IsEmpty (SwarmTwoRoundCoreUpdateData (η_capB := η_capB) S2) := by
  refine ⟨fun U => ?_⟩
  obtain ⟨y, hyT, hyC⟩ := swarm_round2Prod_parTorus_hits_closedTorusCarrier S1 hPar
  exact Set.disjoint_left.mp (U.hTor_clear_core (S1.parTorusLabel l j hPar) l j)
    hyT (Or.inl (Or.inl hyC))

/-- **Formal Obstruction Theorem 2**: Similarly, AGY #33's `SwarmTwoRoundStage1Stage2CapBData`
cannot be inhabited with any `S1` that has a `.parallelTorus` puncture! -/
theorem swarm_round2Prod_stage1Stage2CapB_empty_of_parTorus
    {η η_branch η_capB : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (W : SwarmTwoRoundStage1Stage2CapBData (η_branch := η_branch) (η_capB := η_capB) Qv hLift)
    {l : Qv.Q.S.κ} {j : Fin (W.S1.C l).g} (hPar : W.S1.isParTorus l j) :
    False := by
  obtain ⟨y, hyT, hyC⟩ := swarm_round2Prod_parTorus_hits_closedTorusCarrier W.S1 hPar
  exact Set.disjoint_left.mp (W.hTor_clear (W.S1.parTorusLabel l j hPar) l j) hyT (Or.inl hyC)

end ObstructionAudit

/-! ## Section 2: `v = 0` Neck Regularity & Compactness Shrinking at Fixed `η = 1 / 16` -/

section ExactNeckRegularity

private lemma r2p_sphereLocalParam4D_contDiff (x : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D x) := by
  unfold sphereLocalParam4D
  split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · exact contDiff_sphereS2HemisphereMinusOriented

private lemma r2p_sphereLocalParam4D_mem (x : SphereS2) (u : Euc 2) :
    sphereLocalParam4D x u ∈ SphereS2 := by
  unfold sphereLocalParam4D
  split_ifs
  · exact sphereS2HemispherePlus_mem_sphere u
  · exact sphereS2HemisphereMinusOriented_mem_sphere u

private def r2pNeckMat0 (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![deriv swarmR1 s, 0, -(1 / 512 : ℝ)],
    ![deriv swarmThetaPreLong s, (1 / 8 : ℝ) * swarmLambda s, 0],
    ![deriv swarmR2 s, -(1 / 8 : ℝ) * swarmMu s, swarmR2 s / (63 / 64) * (1 / 512)]]

private lemma r2pNeckMat0_det_pos {s : ℝ} (hs : |s| < 3 / 4) :
    0 < (r2pNeckMat0 s).det := by
  have hdet : (r2pNeckMat0 s).det =
      (1 / 4096 : ℝ) * (deriv swarmThetaPreLong s * swarmMu s + deriv swarmR2 s * swarmLambda s) +
      (1 / 4096 : ℝ) * (swarmR2 s / (63 / 64)) * (deriv swarmR1 s * swarmLambda s) := by
    rw [Matrix.det_fin_three]; simp [r2pNeckMat0]; ring
  rw [hdet, deriv_swarmR1_mul_swarmLambda_eq_zero s, mul_zero, add_zero,
    swarmMu_eq_div hs, swarmLambda_eq_div hs]
  have hsp := swarm_speed_sq_pos hs
  have hrt : 0 < swarmSpeed s := Real.sqrt_pos.mpr hsp
  have hsum : deriv swarmThetaPreLong s * (deriv swarmThetaPreLong s / swarmSpeed s) +
      deriv swarmR2 s * (deriv swarmR2 s / swarmSpeed s) = swarmSpeed s := by
    have hsq : swarmSpeed s ^ 2 = deriv swarmThetaPreLong s ^ 2 + deriv swarmR2 s ^ 2 :=
      Real.sq_sqrt hsp.le
    field_simp [hrt.ne']; linarith
  rw [hsum]; positivity

private def r2pNeckM3d (η : ℝ) (w : Euc4) : Euc4 :=
  let s := w 0
  let α := w 1
  let v0 := w 2
  let v1 := w 3
  WithLp.toLp 2 ![
    swarmR1 s + (1 - Real.cos (η * v1 / 8) - Real.sin (η * v1 / 8)) / 64,
    swarmThetaPreLong s + (η / 8) * swarmLambda s * v0,
    swarmR2 s * ((1 - (Real.cos (η * v1 / 8) - Real.sin (η * v1 / 8)) / 64) / (63 / 64)) -
      (η / 8) * swarmMu s * v0,
    α]

private def r2pNeckPolar (φ₀ : Euc 2) (p : Euc4) : Euc4 :=
  euc2ProdToEuc4 (p 0 • rotAngle2D (p 1) torusBaseE0, p 2 • rotAngle2D (p 3) φ₀)

private lemma r2pNeckM3d_contDiffAt (η : ℝ) {w₀ : Euc4} (hw0 : |w₀ 0| < 3 / 4) :
    ContDiffAt ℝ ∞ (r2pNeckM3d η) w₀ := by
  have hp (k : Fin 4) : ContDiffAt ℝ ∞ (fun w : Euc4 => w k) w₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
  have hR2_at : ContDiffAt ℝ ∞ swarmR2 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) w₀) :=
    contDiffOn_swarmR2.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hw0))
  have hR2 : ContDiffAt ℝ ∞ (fun w : Euc4 => swarmR2 (w 0)) w₀ :=
    hR2_at.comp w₀ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt
  have harg : ContDiffAt ℝ ∞ (fun w : Euc4 => η * w 3 / 8) w₀ :=
    (contDiffAt_const.mul (hp 3)).div_const 8
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp w₀ (contDiffAt_pi.mpr fun i => ?_)
  fin_cases i
  · exact (contDiff_swarmR1.contDiffAt.comp w₀ (hp 0)).add
      (((contDiffAt_const.sub (Real.contDiff_cos.contDiffAt.comp _ harg)).sub
        (Real.contDiff_sin.contDiffAt.comp _ harg)).div_const 64)
  · exact (contDiff_swarmThetaPreLong.contDiffAt.comp w₀ (hp 0)).add
      ((contDiffAt_const.mul (contDiff_swarmLambda.contDiffAt.comp w₀ (hp 0))).mul (hp 2))
  · exact (hR2.mul ((contDiffAt_const.sub
      (((Real.contDiff_cos.contDiffAt.comp _ harg).sub
        (Real.contDiff_sin.contDiffAt.comp _ harg)).div_const 64)).div_const (63 / 64))).sub
      ((contDiffAt_const.mul (contDiff_swarmMu.contDiffAt.comp w₀ (hp 0))).mul (hp 2))
  · exact hp 1

private lemma r2p_col_of_line {f : Euc4 → Euc4} {z₀ : Euc4} (hf : DifferentiableAt ℝ f z₀)
    (k j : Fin 4) (val : ℝ)
    (hd : HasDerivAt (fun t : ℝ => f (z₀ + t • EuclideanSpace.single k (1 : ℝ)) j) val 0) :
    (fderiv ℝ f z₀ (EuclideanSpace.single k (1 : ℝ))) j = val := by
  have hline : HasDerivAt (fun t : ℝ => z₀ + t • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ)) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) z₀).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ)))
  have h0' : z₀ + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ) = z₀ := by simp
  have hfd := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).comp z₀ hf.hasFDerivAt
  rw [← h0'] at hfd
  have hcomp := hfd.comp_hasDerivAt 0 hline
  rw [h0'] at hcomp
  exact hcomp.unique hd

private lemma r2pNeckM3d_bij_at_v0 {η : ℝ} (hη : 0 < η) {s : ℝ} (hs : |s| < 3 / 4) :
    let w₀ : Euc4 := WithLp.toLp 2 ![s, 0, 0, 0]
    Function.Bijective (fderiv ℝ (r2pNeckM3d η) w₀) := by
  intro w₀
  have hM_diff : DifferentiableAt ℝ (r2pNeckM3d η) w₀ :=
    (r2pNeckM3d_contDiffAt η (by simpa [w₀] using hs)).differentiableAt (by simp)
  have hadd_e (k : Fin 4) (t : ℝ) : ∀ j : Fin 4,
      (w₀ + t • EuclideanSpace.single k (1 : ℝ)) j = w₀ j + if j = k then t else 0 := fun j => by
    simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
  have hR1_d : HasDerivAt swarmR1 (deriv swarmR1 s) s :=
    (contDiff_swarmR1.differentiable (by simp) s).hasDerivAt
  have hT_d : HasDerivAt swarmThetaPreLong (deriv swarmThetaPreLong s) s :=
    (contDiff_swarmThetaPreLong.differentiable (by simp) s).hasDerivAt
  have hR2_d : HasDerivAt swarmR2 (deriv swarmR2 s) s :=
    ((contDiffOn_swarmR2.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hs))).differentiableAt (by simp)).hasDerivAt
  have hShift (g : ℝ → ℝ) {d : ℝ} (hg : HasDerivAt g d s) :
      HasDerivAt (fun t : ℝ => g (s + t)) d 0 := by
    have h1 : HasDerivAt (fun t : ℝ => s + t) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_const (0 : ℝ) s).fun_add (hasDerivAt_id (0 : ℝ))
    have hg0 : HasDerivAt g d ((fun t : ℝ => s + t) (0 : ℝ)) := by simpa [add_zero] using hg
    exact (hg0.comp (0 : ℝ) h1).congr_deriv (mul_one d)
  -- Column 0 (ds):
  have hc00 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 0 1)) 0 = deriv swarmR1 s := by
    apply r2p_col_of_line hM_diff 0 0
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 0 1) 0) =
        fun t => swarmR1 (s + t) := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e, Real.cos_zero, Real.sin_zero]
    rw [hEq]; exact hShift swarmR1 hR1_d
  have hc01 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 0 1)) 1 = deriv swarmThetaPreLong s := by
    apply r2p_col_of_line hM_diff 0 1
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 0 1) 1) =
        fun t => swarmThetaPreLong (s + t) := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e]
    rw [hEq]; exact hShift swarmThetaPreLong hT_d
  have hc02 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 0 1)) 2 = deriv swarmR2 s := by
    apply r2p_col_of_line hM_diff 0 2
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 0 1) 2) =
        fun t => swarmR2 (s + t) := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e, Real.cos_zero, Real.sin_zero]
      have h1 : (1 - (64 : ℝ)⁻¹) / (63 / 64) = 1 := by norm_num
      rw [h1, mul_one]
    rw [hEq]; exact hShift swarmR2 hR2_d
  have hc03 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 0 1)) 3 = 0 := by
    apply r2p_col_of_line hM_diff 0 3
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 0 1) 3) = fun _ => 0 := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 0
  -- Column 1 (dα):
  have hc10 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 1 1)) 0 = 0 := by
    apply r2p_col_of_line hM_diff 1 0
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 1 1) 0) = fun _ => swarmR1 s := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e, Real.cos_zero, Real.sin_zero]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc11 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 1 1)) 1 = 0 := by
    apply r2p_col_of_line hM_diff 1 1
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 1 1) 1) = fun _ => swarmThetaPreLong s := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc12 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 1 1)) 2 = 0 := by
    apply r2p_col_of_line hM_diff 1 2
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 1 1) 2) = fun _ => swarmR2 s := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e, Real.cos_zero, Real.sin_zero]
      have h1 : (1 - (64 : ℝ)⁻¹) / (63 / 64) = 1 := by norm_num
      rw [h1, mul_one]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc13 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 1 1)) 3 = 1 := by
    apply r2p_col_of_line hM_diff 1 3
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 1 1) 3) = fun t => t := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e]
    rw [hEq]; exact hasDerivAt_id 0
  -- Column 2 (dv0):
  have hc20 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 2 1)) 0 = 0 := by
    apply r2p_col_of_line hM_diff 2 0
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 2 1) 0) = fun _ => swarmR1 s := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e, Real.cos_zero, Real.sin_zero]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc21 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 2 1)) 1 = (η / 8) * swarmLambda s := by
    apply r2p_col_of_line hM_diff 2 1
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 2 1) 1) =
        fun t => swarmThetaPreLong s + ((η / 8) * swarmLambda s) * t := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e]
    rw [hEq]
    simpa using (hasDerivAt_const (0 : ℝ) (swarmThetaPreLong s)).fun_add
      ((hasDerivAt_id (0 : ℝ)).const_mul ((η / 8) * swarmLambda s))
  have hc22 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 2 1)) 2 = -((η / 8) * swarmMu s) := by
    apply r2p_col_of_line hM_diff 2 2
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 2 1) 2) =
        fun t => swarmR2 s - ((η / 8) * swarmMu s) * t := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e, Real.cos_zero, Real.sin_zero]
      have h1 : (1 - (64 : ℝ)⁻¹) / (63 / 64) = 1 := by norm_num
      rw [h1, mul_one]
    rw [hEq]
    simpa using (hasDerivAt_const (0 : ℝ) (swarmR2 s)).fun_sub
      ((hasDerivAt_id (0 : ℝ)).const_mul ((η / 8) * swarmMu s))
  have hc23 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 2 1)) 3 = 0 := by
    apply r2p_col_of_line hM_diff 2 3
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 2 1) 3) = fun _ => 0 := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 0
  -- Column 3 (dv1):
  have harg_d : HasDerivAt (fun t : ℝ => η * t / 8) (η / 8) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul η).div_const 8
  have hcos_d : HasDerivAt (fun t : ℝ => Real.cos (η * t / 8)) 0 0 := by
    have h0 : HasDerivAt Real.cos (-Real.sin 0) ((fun t : ℝ => η * t / 8) (0 : ℝ)) := by
      simpa using Real.hasDerivAt_cos (0 : ℝ)
    exact (h0.comp (0 : ℝ) harg_d).congr_deriv (show (-Real.sin 0) * (η / 8) = 0 by simp)
  have hsin_d : HasDerivAt (fun t : ℝ => Real.sin (η * t / 8)) (η / 8) 0 := by
    have h0 : HasDerivAt Real.sin (Real.cos 0) ((fun t : ℝ => η * t / 8) (0 : ℝ)) := by
      simpa using Real.hasDerivAt_sin (0 : ℝ)
    exact (h0.comp (0 : ℝ) harg_d).congr_deriv (show Real.cos 0 * (η / 8) = η / 8 by simp)
  have hc30 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 3 1)) 0 = -(η / 512) := by
    apply r2p_col_of_line hM_diff 3 0
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 3 1) 0) =
        fun t => swarmR1 s + (1 - Real.cos (η * t / 8) - Real.sin (η * t / 8)) / 64 := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e]
    rw [hEq]
    have h := (hasDerivAt_const (0 : ℝ) (swarmR1 s)).fun_add
      ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hcos_d).fun_sub hsin_d).div_const 64)
    exact h.congr_deriv (by ring)
  have hc31 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 3 1)) 1 = 0 := by
    apply r2p_col_of_line hM_diff 3 1
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 3 1) 1) =
        fun _ => swarmThetaPreLong s := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc32 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 3 1)) 2 =
      η * (swarmR2 s / (63 / 64) * (1 / 512)) := by
    apply r2p_col_of_line hM_diff 3 2
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 3 1) 2) =
        fun t => swarmR2 s * ((1 - (Real.cos (η * t / 8) - Real.sin (η * t / 8)) / 64) / (63 / 64)) := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e]
    rw [hEq]
    have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
      ((hcos_d.fun_sub hsin_d).div_const 64)).div_const (63 / 64)).const_mul (swarmR2 s)
    exact h.congr_deriv (by ring)
  have hc33 : (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 3 1)) 3 = 0 := by
    apply r2p_col_of_line hM_diff 3 3
    have hEq : (fun t : ℝ => r2pNeckM3d η (w₀ + t • EuclideanSpace.single 3 1) 3) = fun _ => 0 := by
      funext t; simp [r2pNeckM3d, w₀, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 0
  have hinj : Function.Injective (fderiv ℝ (r2pNeckM3d η) w₀) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha_decomp : a = a 0 • EuclideanSpace.single (0 : Fin 4) 1 +
        a 1 • EuclideanSpace.single (1 : Fin 4) 1 +
        a 2 • EuclideanSpace.single (2 : Fin 4) 1 +
        a 3 • EuclideanSpace.single (3 : Fin 4) 1 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    have happly (j : Fin 4) : (fderiv ℝ (r2pNeckM3d η) w₀ a) j =
        a 0 * (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 0 1)) j +
        a 1 * (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 1 1)) j +
        a 2 * (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 2 1)) j +
        a 3 * (fderiv ℝ (r2pNeckM3d η) w₀ (EuclideanSpace.single 3 1)) j := by
      conv_lhs => rw [ha_decomp]
      simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have ha1 : a 1 = 0 := by
      have h3 := congrArg (fun u : Euc4 => u 3) ha
      rw [happly 3, hc03, hc13, hc23, hc33] at h3
      simp only [PiLp.zero_apply] at h3; linarith
    let A := r2pNeckMat0 s
    let uvec : Fin 3 → ℝ := ![a 0, η * a 2, η * a 3]
    have hAu : A.mulVec uvec = 0 := by
      ext i; fin_cases i
      · have h0 := congrArg (fun u : Euc4 => u 0) ha
        rw [happly 0, hc00, hc10, hc20, hc30] at h0
        simp only [PiLp.zero_apply] at h0
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, r2pNeckMat0, uvec]
        ring_nf at h0 ⊢; linarith
      · have h1 := congrArg (fun u : Euc4 => u 1) ha
        rw [happly 1, hc01, hc11, hc21, hc31] at h1
        simp only [PiLp.zero_apply] at h1
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, r2pNeckMat0, uvec]
        ring_nf at h1 ⊢; linarith
      · have h2 := congrArg (fun u : Euc4 => u 2) ha
        rw [happly 2, hc02, hc12, hc22, hc32] at h2
        simp only [PiLp.zero_apply] at h2
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, r2pNeckMat0, uvec]
        ring_nf at h2 ⊢; linarith
    have hu0 : uvec = 0 := by
      have h := congrArg (fun w => A⁻¹.mulVec w) hAu
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (r2pNeckMat0_det_pos hs).ne'),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
      exact h
    have ha0 : a 0 = 0 := congrFun hu0 0
    have ha2 : a 2 = 0 := (mul_eq_zero.mp (congrFun hu0 1)).resolve_left hη.ne'
    have ha3 : a 3 = 0 := (mul_eq_zero.mp (congrFun hu0 2)).resolve_left hη.ne'
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma r2pNeckPolar_contDiff (φ₀ : Euc 2) : ContDiff ℝ ∞ (r2pNeckPolar φ₀) := by
  have hp (k : Fin 4) : ContDiff ℝ ∞ (fun p : Euc4 => p k) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hrot1 : ContDiff ℝ ∞ (fun p : Euc4 => rotAngle2D (p 1) torusBaseE0) := by
    have hEq : (fun p : Euc4 => rotAngle2D (p 1) torusBaseE0) =
        fun p => WithLp.toLp 2 ![Real.cos (p 1), Real.sin (p 1)] := by
      funext p; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i; exact Real.contDiff_cos.comp (hp 1); exact Real.contDiff_sin.comp (hp 1)
  have hrot2 : ContDiff ℝ ∞ (fun p : Euc4 => rotAngle2D (p 3) φ₀) := by
    have hEq : (fun p : Euc4 => rotAngle2D (p 3) φ₀) = fun p =>
        WithLp.toLp 2 ![Real.cos (p 3) * φ₀ 0 - Real.sin (p 3) * φ₀ 1,
          Real.sin (p 3) * φ₀ 0 + Real.cos (p 3) * φ₀ 1] := by
      funext p; ext i; fin_cases i <;> simp [rotAngle2D]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((Real.contDiff_cos.comp (hp 3)).mul contDiff_const).sub ((Real.contDiff_sin.comp (hp 3)).mul contDiff_const)
    · exact ((Real.contDiff_sin.comp (hp 3)).mul contDiff_const).add ((Real.contDiff_cos.comp (hp 3)).mul contDiff_const)
  exact euc2ProdToEuc4CLM.contDiff.comp (((hp 0).smul hrot1).prodMk ((hp 2).smul hrot2))

private lemma r2pNeckPolar_bij {φ₀ : Euc 2} (hφ₀_sq : φ₀ 0 ^ 2 + φ₀ 1 ^ 2 = 1)
    {p₀ : Euc4} (hp0_pos : 0 < p₀ 0) (hp2_pos : 0 < p₀ 2) (hp3_0 : p₀ 3 = 0) :
    Function.Bijective (fderiv ℝ (r2pNeckPolar φ₀) p₀) := by
  have hP_diff : DifferentiableAt ℝ (r2pNeckPolar φ₀) p₀ :=
    (r2pNeckPolar_contDiff φ₀).differentiable (by simp) p₀
  have hadd_e (k : Fin 4) (t : ℝ) : ∀ j : Fin 4,
      (p₀ + t • EuclideanSpace.single k (1 : ℝ)) j = p₀ j + if j = k then t else 0 := fun j => by
    simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
  have hc00 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 0 1)) 0 = Real.cos (p₀ 1) := by
    apply r2p_col_of_line hP_diff 0 0
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 0 1) 0) = fun t => (p₀ 0 + t) * Real.cos (p₀ 1) := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, rotAngle2D, torusBaseE0, hadd_e]
    rw [hEq]; exact (((hasDerivAt_const 0 (p₀ 0)).fun_add (hasDerivAt_id 0)).mul_const (Real.cos (p₀ 1))).congr_deriv (by ring)
  have hc01 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 0 1)) 1 = Real.sin (p₀ 1) := by
    apply r2p_col_of_line hP_diff 0 1
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 0 1) 1) = fun t => (p₀ 0 + t) * Real.sin (p₀ 1) := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, rotAngle2D, torusBaseE0, hadd_e]
    rw [hEq]; exact (((hasDerivAt_const 0 (p₀ 0)).fun_add (hasDerivAt_id 0)).mul_const (Real.sin (p₀ 1))).congr_deriv (by ring)
  have hc02 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 0 1)) 2 = 0 := by
    apply r2p_col_of_line hP_diff 0 2
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 0 1) 2) = fun _ => r2pNeckPolar φ₀ p₀ 2 := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc03 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 0 1)) 3 = 0 := by
    apply r2p_col_of_line hP_diff 0 3
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 0 1) 3) = fun _ => r2pNeckPolar φ₀ p₀ 3 := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc10 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 1 1)) 0 = -(p₀ 0 * Real.sin (p₀ 1)) := by
    apply r2p_col_of_line hP_diff 1 0
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 1 1) 0) = fun t => p₀ 0 * Real.cos (p₀ 1 + t) := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, rotAngle2D, torusBaseE0, hadd_e]
    rw [hEq]
    have h0 : HasDerivAt Real.cos (-Real.sin (p₀ 1)) ((fun t : ℝ => p₀ 1 + t) 0) := by
      simpa [add_zero] using Real.hasDerivAt_cos (p₀ 1)
    have h := h0.comp (0 : ℝ) (by simpa using (hasDerivAt_const (0 : ℝ) (p₀ 1)).fun_add (hasDerivAt_id (0 : ℝ)))
    exact (h.const_mul (p₀ 0)).congr_deriv (by ring)
  have hc11 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 1 1)) 1 = p₀ 0 * Real.cos (p₀ 1) := by
    apply r2p_col_of_line hP_diff 1 1
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 1 1) 1) = fun t => p₀ 0 * Real.sin (p₀ 1 + t) := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, rotAngle2D, torusBaseE0, hadd_e]
    rw [hEq]
    have h0 : HasDerivAt Real.sin (Real.cos (p₀ 1)) ((fun t : ℝ => p₀ 1 + t) 0) := by
      simpa [add_zero] using Real.hasDerivAt_sin (p₀ 1)
    have h := h0.comp (0 : ℝ) (by simpa using (hasDerivAt_const (0 : ℝ) (p₀ 1)).fun_add (hasDerivAt_id (0 : ℝ)))
    exact (h.const_mul (p₀ 0)).congr_deriv (by ring)
  have hc12 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 1 1)) 2 = 0 := by
    apply r2p_col_of_line hP_diff 1 2
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 1 1) 2) = fun _ => r2pNeckPolar φ₀ p₀ 2 := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc13 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 1 1)) 3 = 0 := by
    apply r2p_col_of_line hP_diff 1 3
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 1 1) 3) = fun _ => r2pNeckPolar φ₀ p₀ 3 := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc20 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 2 1)) 0 = 0 := by
    apply r2p_col_of_line hP_diff 2 0
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 2 1) 0) = fun _ => r2pNeckPolar φ₀ p₀ 0 := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc21 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 2 1)) 1 = 0 := by
    apply r2p_col_of_line hP_diff 2 1
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 2 1) 1) = fun _ => r2pNeckPolar φ₀ p₀ 1 := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc22 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 2 1)) 2 = φ₀ 0 := by
    apply r2p_col_of_line hP_diff 2 2
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 2 1) 2) = fun t => (p₀ 2 + t) * φ₀ 0 := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, rotAngle2D, hadd_e, hp3_0]
    rw [hEq]; exact (((hasDerivAt_const 0 (p₀ 2)).fun_add (hasDerivAt_id 0)).mul_const (φ₀ 0)).congr_deriv (by ring)
  have hc23 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 2 1)) 3 = φ₀ 1 := by
    apply r2p_col_of_line hP_diff 2 3
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 2 1) 3) = fun t => (p₀ 2 + t) * φ₀ 1 := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, rotAngle2D, hadd_e, hp3_0]
    rw [hEq]; exact (((hasDerivAt_const 0 (p₀ 2)).fun_add (hasDerivAt_id 0)).mul_const (φ₀ 1)).congr_deriv (by ring)
  have hc30 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 3 1)) 0 = 0 := by
    apply r2p_col_of_line hP_diff 3 0
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 3 1) 0) = fun _ => r2pNeckPolar φ₀ p₀ 0 := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc31 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 3 1)) 1 = 0 := by
    apply r2p_col_of_line hP_diff 3 1
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 3 1) 1) = fun _ => r2pNeckPolar φ₀ p₀ 1 := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc32 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 3 1)) 2 = -(p₀ 2 * φ₀ 1) := by
    apply r2p_col_of_line hP_diff 3 2
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 3 1) 2) =
        fun t => p₀ 2 * (Real.cos t * φ₀ 0 - Real.sin t * φ₀ 1) := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, rotAngle2D, hadd_e, hp3_0]
    rw [hEq]
    exact ((((Real.hasDerivAt_cos 0).mul_const (φ₀ 0)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (φ₀ 1))).const_mul (p₀ 2)).congr_deriv (by simp)
  have hc33 : (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 3 1)) 3 = p₀ 2 * φ₀ 0 := by
    apply r2p_col_of_line hP_diff 3 3
    have hEq : (fun t : ℝ => r2pNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 3 1) 3) =
        fun t => p₀ 2 * (Real.sin t * φ₀ 0 + Real.cos t * φ₀ 1) := by
      funext t; simp [r2pNeckPolar, euc2ProdToEuc4, rotAngle2D, hadd_e, hp3_0]
    rw [hEq]
    exact ((((Real.hasDerivAt_sin 0).mul_const (φ₀ 0)).fun_add ((Real.hasDerivAt_cos 0).mul_const (φ₀ 1))).const_mul (p₀ 2)).congr_deriv (by simp)
  have hinj : Function.Injective (fderiv ℝ (r2pNeckPolar φ₀) p₀) := by
    rw [injective_iff_map_eq_zero]; intro a ha
    have ha_decomp : a = a 0 • EuclideanSpace.single (0 : Fin 4) 1 +
        a 1 • EuclideanSpace.single (1 : Fin 4) 1 +
        a 2 • EuclideanSpace.single (2 : Fin 4) 1 +
        a 3 • EuclideanSpace.single (3 : Fin 4) 1 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    have happly (j : Fin 4) : (fderiv ℝ (r2pNeckPolar φ₀) p₀ a) j =
        a 0 * (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 0 1)) j +
        a 1 * (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 1 1)) j +
        a 2 * (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 2 1)) j +
        a 3 * (fderiv ℝ (r2pNeckPolar φ₀) p₀ (EuclideanSpace.single 3 1)) j := by
      conv_lhs => rw [ha_decomp]
      simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : a 0 * Real.cos (p₀ 1) - a 1 * p₀ 0 * Real.sin (p₀ 1) = 0 := by
      have h := congrArg (fun u : Euc4 => u 0) ha; rw [happly 0, hc00, hc10, hc20, hc30] at h; simp only [PiLp.zero_apply] at h; linarith
    have h1 : a 0 * Real.sin (p₀ 1) + a 1 * p₀ 0 * Real.cos (p₀ 1) = 0 := by
      have h := congrArg (fun u : Euc4 => u 1) ha; rw [happly 1, hc01, hc11, hc21, hc31] at h; simp only [PiLp.zero_apply] at h; linarith
    have h2 : a 2 * φ₀ 0 - a 3 * p₀ 2 * φ₀ 1 = 0 := by
      have h := congrArg (fun u : Euc4 => u 2) ha; rw [happly 2, hc02, hc12, hc22, hc32] at h; simp only [PiLp.zero_apply] at h; linarith
    have h3 : a 2 * φ₀ 1 + a 3 * p₀ 2 * φ₀ 0 = 0 := by
      have h := congrArg (fun u : Euc4 => u 3) ha; rw [happly 3, hc03, hc13, hc23, hc33] at h; simp only [PiLp.zero_apply] at h; linarith
    have hsc := Real.sin_sq_add_cos_sq (p₀ 1)
    have ha0 : a 0 = 0 := by
      calc a 0 = a 0 * (Real.sin (p₀ 1) ^ 2 + Real.cos (p₀ 1) ^ 2) := by rw [hsc, mul_one]
        _ = (a 0 * Real.cos (p₀ 1) - a 1 * p₀ 0 * Real.sin (p₀ 1)) * Real.cos (p₀ 1) +
            (a 0 * Real.sin (p₀ 1) + a 1 * p₀ 0 * Real.cos (p₀ 1)) * Real.sin (p₀ 1) := by ring
        _ = 0 := by rw [h0, h1]; ring
    have ha1 : a 1 = 0 := by
      have hmul : a 1 * p₀ 0 = 0 := by
        calc a 1 * p₀ 0 = (a 1 * p₀ 0) * (Real.sin (p₀ 1) ^ 2 + Real.cos (p₀ 1) ^ 2) := by rw [hsc, mul_one]
          _ = -(a 0 * Real.cos (p₀ 1) - a 1 * p₀ 0 * Real.sin (p₀ 1)) * Real.sin (p₀ 1) +
              (a 0 * Real.sin (p₀ 1) + a 1 * p₀ 0 * Real.cos (p₀ 1)) * Real.cos (p₀ 1) := by ring
          _ = 0 := by rw [h0, h1]; ring
      exact (mul_eq_zero.mp hmul).resolve_right hp0_pos.ne'
    have ha2 : a 2 = 0 := by
      calc a 2 = a 2 * (φ₀ 0 ^ 2 + φ₀ 1 ^ 2) := by rw [hφ₀_sq, mul_one]
        _ = (a 2 * φ₀ 0 - a 3 * p₀ 2 * φ₀ 1) * φ₀ 0 + (a 2 * φ₀ 1 + a 3 * p₀ 2 * φ₀ 0) * φ₀ 1 := by ring
        _ = 0 := by rw [h2, h3]; ring
    have ha3 : a 3 = 0 := by
      have hmul : a 3 * p₀ 2 = 0 := by
        calc a 3 * p₀ 2 = (a 3 * p₀ 2) * (φ₀ 0 ^ 2 + φ₀ 1 ^ 2) := by rw [hφ₀_sq, mul_one]
          _ = -(a 2 * φ₀ 0 - a 3 * p₀ 2 * φ₀ 1) * φ₀ 1 + (a 2 * φ₀ 1 + a 3 * p₀ 2 * φ₀ 0) * φ₀ 0 := by ring
          _ = 0 := by rw [h2, h3]; ring
      exact (mul_eq_zero.mp hmul).resolve_right hp2_pos.ne'
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma r2p_stereo_plus_leftInv (u : Euc 2) :
    (WithLp.toLp 2 ![sphereS2HemispherePlus u 0 / (1 + sphereS2HemispherePlus u 2),
      sphereS2HemispherePlus u 1 / (1 + sphereS2HemispherePlus u 2)] : Euc 2) = u := by
  have hden : 0 < stereoDenom u := stereoDenom_pos u
  have hd : 1 + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := hden.ne'
  have hq0 : sphereS2HemispherePlus u 0 = 2 * u 0 / stereoDenom u := by simp [sphereS2HemispherePlus]
  have hq1 : sphereS2HemispherePlus u 1 = 2 * u 1 / stereoDenom u := by simp [sphereS2HemispherePlus]
  have hq2 : 1 + sphereS2HemispherePlus u 2 = 2 / stereoDenom u := by
    simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hd]; ring
  ext i; fin_cases i
  · change sphereS2HemispherePlus u 0 / (1 + sphereS2HemispherePlus u 2) = u 0
    rw [hq0, hq2]; field_simp [hden.ne']
  · change sphereS2HemispherePlus u 1 / (1 + sphereS2HemispherePlus u 2) = u 1
    rw [hq1, hq2]; field_simp [hden.ne']

private lemma r2p_stereo_minus_leftInv (u : Euc 2) :
    (WithLp.toLp 2 ![sphereS2HemisphereMinusOriented u 0 / (1 - sphereS2HemisphereMinusOriented u 2),
      -(sphereS2HemisphereMinusOriented u 1 / (1 - sphereS2HemisphereMinusOriented u 2))] : Euc 2) = u := by
  have hden : 0 < stereoDenom u := stereoDenom_pos u
  have hd : 1 + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := hden.ne'
  have hq0 : sphereS2HemisphereMinusOriented u 0 = 2 * u 0 / stereoDenom u := by
    simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]
  have hq1 : sphereS2HemisphereMinusOriented u 1 = -(2 * u 1 / stereoDenom u) := by
    simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]; ring
  have hq2 : 1 - sphereS2HemisphereMinusOriented u 2 = 2 / stereoDenom u := by
    simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, neg_sq]
    field_simp [hd]; ring
  ext i; fin_cases i
  · change sphereS2HemisphereMinusOriented u 0 / (1 - sphereS2HemisphereMinusOriented u 2) = u 0
    rw [hq0, hq2]; field_simp [hden.ne']
  · change -(sphereS2HemisphereMinusOriented u 1 / (1 - sphereS2HemisphereMinusOriented u 2)) = u 1
    rw [hq1, hq2]; field_simp [hden.ne']

set_option maxHeartbeats 800000 in
/-- Bijectivity of `fderiv` of `swarmBlendNeckShifted η` at `v = 0` for ANY `η > 0` and ANY
`x : SphereS2` with `|x.1 2| ≤ 5/8` and EITHER hemisphere parametrization `H`! -/
private lemma r2p_blendNeckShifted_bij_at_v0 {η : ℝ} (hη : 0 < η)
    (posH : Bool) {x : SphereS2} (hx : |x.1 2| ≤ 5 / 8) :
    let H : Euc 2 → Euc 3 := if posH then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
    let u₀ : Euc 2 := if posH then WithLp.toLp 2 ![x.1 0 / (1 + x.1 2), x.1 1 / (1 + x.1 2)]
      else WithLp.toLp 2 ![x.1 0 / (1 - x.1 2), -(x.1 1 / (1 - x.1 2))]
    let F : Euc4 → Euc4 := fun z => swarmBlendNeckShifted η (H (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    Function.Bijective (fderiv ℝ F (euc2ProdToEuc4 (u₀, 0))) ∧
    swarmBlendNeckShifted η (x.1, 0) ∈ Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1 := by
  intro H u₀ F
  have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp x.2
    have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have hxy_n : ‖swarmXY x.1‖ = Real.sqrt (1 - x.1 2 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_swarmXY_sq]; congr 1; linarith
  have hxy_gt : 3 / 4 < ‖swarmXY x.1‖ := by
    have h2 : x.1 2 ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
    have hsq : ‖swarmXY x.1‖ ^ 2 = 1 - x.1 2 ^ 2 := by rw [norm_swarmXY_sq]; linarith
    nlinarith [norm_nonneg (swarmXY x.1)]
  have hxy_pos : 0 < ‖swarmXY x.1‖ := by linarith
  have hH_cd : ContDiff ℝ ∞ H := by
    cases posH <;> simp only [H, Bool.false_eq_true, ↓reduceIte]
    · exact contDiff_sphereS2HemisphereMinusOriented
    · exact contDiff_sphereS2HemispherePlus
  have hH_mem : ∀ u, H u ∈ SphereS2 := fun u => by
    cases posH <;> simp only [H, Bool.false_eq_true, ↓reduceIte]
    · exact sphereS2HemisphereMinusOriented_mem_sphere u
    · exact sphereS2HemispherePlus_mem_sphere u
  have hH_u0 : H u₀ = x.1 := by
    cases posH <;> simp only [H, u₀, Bool.false_eq_true, ↓reduceIte]
    · exact sphereS2HemisphereMinusOriented_uMinus (by linarith [(abs_le.mp hx).2])
    · exact sphereS2HemispherePlus_uPlus (by linarith [(abs_le.mp hx).1])
  have hR1_bounds := swarmR1_bounds (x.1 2)
  have hR2_bounds : (3 / 4 : ℝ) < swarmR2 (x.1 2) ∧ swarmR2 (x.1 2) ≤ 1 := by
    by_cases hsq : x.1 2 ^ 2 ≤ 235 / 1000
    · rw [swarmR2_eq_one hsq]; norm_num
    · push Not at hsq
      have hG : swarmR2 (x.1 2) = 1 - swarmBeta (x.1 2) * (1 - swarmG (x.1 2)) := rfl
      have h1 : (3 / 4 : ℝ) < swarmG (x.1 2) := by
        unfold swarmG
        have hrt : 3 / 4 < Real.sqrt (1 - x.1 2 ^ 2) := hxy_n ▸ hxy_gt
        have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have h34 : (63 / 64 : ℝ) * (2 / Real.sqrt 3) > 1 := by
          have h3' : Real.sqrt 3 < 63 / 32 := by
            have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 3]
          have h2 : (63 / 64 : ℝ) * (2 / Real.sqrt 3) = (63 / 32) / Real.sqrt 3 := by ring
          rw [h2]; exact (one_lt_div h3p).mpr h3'
        nlinarith
      have hG_lt : swarmG (x.1 2) < 1 :=
        swarmG_lt_one_of_sq_gt hsq (by have := (abs_le.mp hx); rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)])
      have hB := swarmBeta_bounds (x.1 2)
      rw [hG]; constructor <;> nlinarith
  have hraw0_mem : swarmBlendNeckRaw η (x.1, 0) ∈ Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1 := by
    have hbn := swarmBlendNeckRaw_on_sphere_neck (η := η) x ⟨0, mem_closedBall_self zero_le_one⟩ hx
    have hrot1 : ‖rotAngle2D (swarmThetaPreLong (x.1 2)) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    have hrt_pos : 0 < Real.sqrt (1 - x.1 2 ^ 2) := by rw [← hxy_n]; linarith
    have hn1 : ‖(euc4ToEuc2Prod (swarmBlendNeckRaw η (x.1, 0))).1‖ = swarmR1 (x.1 2) := by
      change ‖(euc4ToEuc2Prod (swarmBlendNeckRaw η (x.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1))).1‖ = _
      rw [hbn]; simp [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ swarmR1 (x.1 2)),
        hrot1, Real.cos_zero, Real.sin_zero]
    have hn2 : ‖(euc4ToEuc2Prod (swarmBlendNeckRaw η (x.1, 0))).2‖ = swarmR2 (x.1 2) := by
      change ‖(euc4ToEuc2Prod (swarmBlendNeckRaw η (x.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1))).2‖ = _
      rw [hbn]; simp only [PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, sub_zero,
        show ((1 - (1 : ℝ) / 64) / (63 / 64)) = 1 by norm_num, mul_one, euc4ToEuc2Prod_euc2ProdToEuc4,
        norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith : 0 ≤ swarmR2 (x.1 2)) hrt_pos.le),
        hxy_n, div_mul_cancel₀ _ hrt_pos.ne']
    constructor
    · rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖swarmBlendNeckRaw η (x.1, 0)‖ ^ 2 =
          ‖(euc4ToEuc2Prod (swarmBlendNeckRaw η (x.1, 0))).1‖ ^ 2 +
          ‖(euc4ToEuc2Prod (swarmBlendNeckRaw η (x.1, 0))).2‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, euc4ToEuc2Prod,
          mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hn1, hn2] at hsq
      nlinarith [norm_nonneg (swarmBlendNeckRaw η (x.1, 0)), hR1_bounds.1, hR1_bounds.2, hR2_bounds.1, hR2_bounds.2]
    · have hsq1 : (swarmBlendNeckRaw η (x.1, 0) 0) ^ 2 + (swarmBlendNeckRaw η (x.1, 0) 1) ^ 2 =
          ‖(euc4ToEuc2Prod (swarmBlendNeckRaw η (x.1, 0))).1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]
      have hsq2 : (swarmBlendNeckRaw η (x.1, 0) 2) ^ 2 + (swarmBlendNeckRaw η (x.1, 0) 3) ^ 2 =
          ‖(euc4ToEuc2Prod (swarmBlendNeckRaw η (x.1, 0))).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]
      change (Real.sqrt ((swarmBlendNeckRaw η (x.1, 0) 0) ^ 2 + (swarmBlendNeckRaw η (x.1, 0) 1) ^ 2) - 1) ^ 2 +
          (Real.sqrt ((swarmBlendNeckRaw η (x.1, 0) 2) ^ 2 + (swarmBlendNeckRaw η (x.1, 0) 3) ^ 2) - 1) ^ 2 <
          (1 / 2 : ℝ) ^ 2
      rw [hsq1, hsq2, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), hn1, hn2]
      nlinarith [hR1_bounds.1, hR1_bounds.2, hR2_bounds.1, hR2_bounds.2]
  have hpsi0 : swarmBlendNeckShifted η (x.1, 0) = swarmPsiShift (swarmBlendNeckRaw η (x.1, 0)) := by
    refine swarmBlendNeckShifted_eq_psi_raw η (x.1, 0) hxy_gt.le ?_ ?_
    · rw [swarmClamp2D_eq_self (by simp)]
      simp only [PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, sub_self, add_zero]
      linarith [hR1_bounds.1]
    · rw [swarmClamp2D_eq_self (by simp), hxy_n]
      simp only [PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, sub_zero,
        show ((1 - (1 : ℝ) / 64) / (63 / 64)) = 1 by norm_num, mul_one]
      change 0 < swarmR2 (x.1 2); linarith [hR2_bounds.1]
  have hmem_sh : swarmBlendNeckShifted η (x.1, 0) ∈ Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1 := by
    rw [hpsi0]; exact ⟨swarmPsiShift_mem_ball2 hraw0_mem.1, swarmPsiShift_mem_tubNhd hraw0_mem.2⟩
  refine ⟨?_, hmem_sh⟩
  -- Prove `Bijective (fderiv ℝ F z₀)` by factoring `F =ᶠ swarmPsiShift ∘ r2pNeckPolar φ₀ ∘ r2pNeckM3d η ∘ G`:
  set z₀ : Euc4 := euc2ProdToEuc4 (u₀, 0)
  let φ₀ : Euc 2 := ‖swarmXY x.1‖⁻¹ • swarmXY x.1
  have hφ₀_norm : ‖φ₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxy_pos.le), inv_mul_cancel₀ hxy_pos.ne']
  have hφ₀_sq : φ₀ 0 ^ 2 + φ₀ 1 ^ 2 = 1 := by
    have h : ‖φ₀‖ ^ 2 = 1 := by rw [hφ₀_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  let φ₀_perp : Euc 2 := WithLp.toLp 2 ![-φ₀ 1, φ₀ 0]
  let G : Euc4 → Euc4 := fun z =>
    let q := H (euc4ToEuc2Prod z).1
    let xy := swarmXY q
    let α := Real.arcsin ((xy 0 * φ₀_perp 0 + xy 1 * φ₀_perp 1) / ‖xy‖)
    WithLp.toLp 2 ![q 2, α, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1]
  set w₀ : Euc4 := WithLp.toLp 2 ![x.1 2, 0, 0, 0]
  have hq_z0 : H (euc4ToEuc2Prod z₀).1 = x.1 := by
    dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hH_u0]
  have hG_z0 : G z₀ = w₀ := by
    have hsin0 : (swarmXY x.1 0 * φ₀_perp 0 + swarmXY x.1 1 * φ₀_perp 1) / ‖swarmXY x.1‖ = 0 := by
      have hnum : swarmXY x.1 0 * φ₀_perp 0 + swarmXY x.1 1 * φ₀_perp 1 = 0 := by
        simp only [φ₀_perp, φ₀, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hnum, zero_div]
    ext i; fin_cases i
    · change (H (euc4ToEuc2Prod z₀).1) 2 = x.1 2; rw [hq_z0]
    · change Real.arcsin ((swarmXY (H (euc4ToEuc2Prod z₀).1) 0 * φ₀_perp 0 +
        swarmXY (H (euc4ToEuc2Prod z₀).1) 1 * φ₀_perp 1) / ‖swarmXY (H (euc4ToEuc2Prod z₀).1)‖) = 0
      rw [hq_z0, hsin0, Real.arcsin_zero]
    · change (euc4ToEuc2Prod z₀).2 0 = 0; simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
    · change (euc4ToEuc2Prod z₀).2 1 = 0; simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Explicit smooth local inverse of `G` near `w₀`:
  let Ginv : Euc4 → Euc4 := fun w =>
    let s := w 0
    let α := w 1
    let r := Real.sqrt (1 - s ^ 2)
    let xy := r • rotAngle2D α φ₀
    let u := if posH then WithLp.toLp 2 ![xy 0 / (1 + s), xy 1 / (1 + s)]
      else WithLp.toLp 2 ![xy 0 / (1 - s), -(xy 1 / (1 - s))]
    euc2ProdToEuc4 (u, WithLp.toLp 2 ![w 2, w 3])
  have hq_cont : Continuous (fun z : Euc4 => H (euc4ToEuc2Prod z).1) :=
    hH_cd.continuous.comp (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous)
  have hU_open : IsOpen {z : Euc4 | 3 / 4 < ‖swarmXY (H (euc4ToEuc2Prod z).1)‖ ∧
      0 < swarmXY (H (euc4ToEuc2Prod z).1) 0 * φ₀ 0 + swarmXY (H (euc4ToEuc2Prod z).1) 1 * φ₀ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ < 1 / 2 ∧ |(H (euc4ToEuc2Prod z).1) 2| < 3 / 4} := by
    have hc1 := (contDiff_swarmXY.continuous.comp hq_cont).norm
    have hc2 : Continuous (fun z : Euc4 => swarmXY (H (euc4ToEuc2Prod z).1) 0 * φ₀ 0 +
        swarmXY (H (euc4ToEuc2Prod z).1) 1 * φ₀ 1) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (contDiff_swarmXY.continuous.comp hq_cont)).mul continuous_const).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (contDiff_swarmXY.continuous.comp hq_cont)).mul continuous_const)
    have hc3 := (continuous_snd.comp euc4ToEuc2Prod_contDiff.continuous).norm
    have hc4 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hq_cont).abs
    exact (isOpen_lt continuous_const hc1).inter ((isOpen_lt continuous_const hc2).inter
      ((isOpen_lt hc3 continuous_const).inter (isOpen_lt hc4 continuous_const)))
  have hz0_inU : z₀ ∈ {z : Euc4 | 3 / 4 < ‖swarmXY (H (euc4ToEuc2Prod z).1)‖ ∧
      0 < swarmXY (H (euc4ToEuc2Prod z).1) 0 * φ₀ 0 + swarmXY (H (euc4ToEuc2Prod z).1) 1 * φ₀ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ < 1 / 2 ∧ |(H (euc4ToEuc2Prod z).1) 2| < 3 / 4} := by
    refine ⟨hq_z0.symm ▸ hxy_gt, ?_, ?_, ?_⟩
    · rw [hq_z0]
      have hdot : swarmXY x.1 0 * φ₀ 0 + swarmXY x.1 1 * φ₀ 1 = ‖swarmXY x.1‖ := by
        simp only [φ₀, PiLp.smul_apply, smul_eq_mul]
        have hsq := norm_swarmXY_sq x.1
        change x.1 0 * (‖swarmXY x.1‖⁻¹ * x.1 0) + x.1 1 * (‖swarmXY x.1‖⁻¹ * x.1 1) = _
        field_simp [hxy_pos.ne']; linarith
      rw [hdot]; exact hxy_pos
    · simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [hq_z0]; linarith
  have hrot_eq : ∀ q : Euc 3, q ∈ SphereS2 → 0 < ‖swarmXY q‖ →
      0 < swarmXY q 0 * φ₀ 0 + swarmXY q 1 * φ₀ 1 →
      rotAngle2D (Real.arcsin ((swarmXY q 0 * φ₀_perp 0 + swarmXY q 1 * φ₀_perp 1) / ‖swarmXY q‖)) φ₀ =
        ‖swarmXY q‖⁻¹ • swarmXY q := by
    intro q _ hqn hdot
    let u : Euc 2 := ‖swarmXY q‖⁻¹ • swarmXY q
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have hn : ‖u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqn.le), inv_mul_cancel₀ hqn.ne']
      have h2 : ‖u‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2; simpa [Real.norm_eq_abs, sq_abs] using h2
    set c : ℝ := u 0 * φ₀ 0 + u 1 * φ₀ 1
    set s : ℝ := u 0 * φ₀_perp 0 + u 1 * φ₀_perp 1
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have hc_eq : c = u 0 * φ₀ 0 + u 1 * φ₀ 1 := rfl
      have hs_eq' : s = u 0 * (-φ₀ 1) + u 1 * φ₀ 0 := rfl
      calc c ^ 2 + s ^ 2 = (u 0 ^ 2 + u 1 ^ 2) * (φ₀ 0 ^ 2 + φ₀ 1 ^ 2) := by rw [hc_eq, hs_eq']; ring
        _ = 1 := by rw [hu_sq, hφ₀_sq, mul_one]
    have hc_pos : 0 < c := by
      have heq : c = ‖swarmXY q‖⁻¹ * (swarmXY q 0 * φ₀ 0 + swarmXY q 1 * φ₀ 1) := by
        change (‖swarmXY q‖⁻¹ • swarmXY q) 0 * φ₀ 0 + (‖swarmXY q‖⁻¹ • swarmXY q) 1 * φ₀ 1 = _
        simp only [PiLp.smul_apply, smul_eq_mul]; ring
      rw [heq]; exact mul_pos (inv_pos.mpr hqn) hdot
    have hs_eq : (swarmXY q 0 * φ₀_perp 0 + swarmXY q 1 * φ₀_perp 1) / ‖swarmXY q‖ = s := by
      change _ = (‖swarmXY q‖⁻¹ • swarmXY q) 0 * φ₀_perp 0 + (‖swarmXY q‖⁻¹ • swarmXY q) 1 * φ₀_perp 1
      simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hqn.ne']
    rw [hs_eq]
    have hs_sq : s ^ 2 ≤ 1 := by linarith [hcs, sq_nonneg c]
    have hs_abs : |s| ≤ 1 := by rw [← sq_abs] at hs_sq; nlinarith [abs_nonneg s]
    have hsin : Real.sin (Real.arcsin s) = s := Real.sin_arcsin (abs_le.mp hs_abs).1 (abs_le.mp hs_abs).2
    have hcos : Real.cos (Real.arcsin s) = c := by
      rw [Real.cos_arcsin, show 1 - s ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hc_pos.le]
    ext i; fin_cases i
    · change Real.cos (Real.arcsin s) * φ₀ 0 - Real.sin (Real.arcsin s) * φ₀ 1 = u 0
      rw [hcos, hsin]
      have hc_eq : c = u 0 * φ₀ 0 + u 1 * φ₀ 1 := rfl
      have hs_eq' : s = u 0 * (-φ₀ 1) + u 1 * φ₀ 0 := rfl
      calc c * φ₀ 0 - s * φ₀ 1 = u 0 * (φ₀ 0 ^ 2 + φ₀ 1 ^ 2) := by rw [hc_eq, hs_eq']; ring
        _ = u 0 := by rw [hφ₀_sq, mul_one]
    · change Real.sin (Real.arcsin s) * φ₀ 0 + Real.cos (Real.arcsin s) * φ₀ 1 = u 1
      rw [hcos, hsin]
      have hc_eq : c = u 0 * φ₀ 0 + u 1 * φ₀ 1 := rfl
      have hs_eq' : s = u 0 * (-φ₀ 1) + u 1 * φ₀ 0 := rfl
      calc s * φ₀ 0 + c * φ₀ 1 = u 1 * (φ₀ 0 ^ 2 + φ₀ 1 ^ 2) := by rw [hc_eq, hs_eq']; ring
        _ = u 1 := by rw [hφ₀_sq, mul_one]
  -- Left inverse `Ginv ∘ G =ᶠ id` near `z₀` gives `G_bij` in 20 lines!
  have hG_cd : ContDiffAt ℝ ∞ G z₀ := by
    have hq : ContDiffAt ℝ ∞ (fun z : Euc4 => H (euc4ToEuc2Prod z).1) z₀ :=
      (hH_cd.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).contDiffAt
    have hxy : ContDiffAt ℝ ∞ (fun z : Euc4 => swarmXY (H (euc4ToEuc2Prod z).1)) z₀ :=
      contDiff_swarmXY.contDiffAt.comp z₀ hq
    have hnorm : ContDiffAt ℝ ∞ (fun z : Euc4 => ‖swarmXY (H (euc4ToEuc2Prod z).1)‖) z₀ :=
      (contDiffAt_norm ℝ (by rw [hq_z0]; exact norm_ne_zero_iff.mp hxy_pos.ne')).comp z₀ hxy
    have hnum : ContDiffAt ℝ ∞ (fun z : Euc4 =>
        swarmXY (H (euc4ToEuc2Prod z).1) 0 * φ₀_perp 0 + swarmXY (H (euc4ToEuc2Prod z).1) 1 * φ₀_perp 1) z₀ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z₀ hxy).mul contDiffAt_const).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z₀ hxy).mul contDiffAt_const)
    have hrat_cd : ContDiffAt ℝ ∞ (fun z : Euc4 =>
        (swarmXY (H (euc4ToEuc2Prod z).1) 0 * φ₀_perp 0 +
          swarmXY (H (euc4ToEuc2Prod z).1) 1 * φ₀_perp 1) / ‖swarmXY (H (euc4ToEuc2Prod z).1)‖) z₀ :=
      hnum.div hnorm (by rw [hq_z0]; exact hxy_pos.ne')
    have hrat_z0 : (swarmXY (H (euc4ToEuc2Prod z₀).1) 0 * φ₀_perp 0 +
        swarmXY (H (euc4ToEuc2Prod z₀).1) 1 * φ₀_perp 1) / ‖swarmXY (H (euc4ToEuc2Prod z₀).1)‖ = 0 := by
      rw [hq_z0]; have hnum0 : swarmXY x.1 0 * φ₀_perp 0 + swarmXY x.1 1 * φ₀_perp 1 = 0 := by
        simp only [φ₀_perp, φ₀, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hnum0, zero_div]
    have harcsin : ContDiffAt ℝ ∞ (fun z : Euc4 => Real.arcsin
        ((swarmXY (H (euc4ToEuc2Prod z).1) 0 * φ₀_perp 0 +
          swarmXY (H (euc4ToEuc2Prod z).1) 1 * φ₀_perp 1) / ‖swarmXY (H (euc4ToEuc2Prod z).1)‖)) z₀ :=
      (Real.contDiffAt_arcsin (by rw [hrat_z0]; norm_num) (by rw [hrat_z0]; norm_num)).comp z₀ hrat_cd
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp z₀ (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp z₀ hq
    · exact harcsin
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_snd.comp euc4ToEuc2Prod_contDiff)).contDiffAt
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_snd.comp euc4ToEuc2Prod_contDiff)).contDiffAt
  have hGinv_cd : ContDiffAt ℝ ∞ Ginv w₀ := by
    have hp (k : Fin 4) : ContDiffAt ℝ ∞ (fun w : Euc4 => w k) w₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
    have hrad : ContDiffAt ℝ ∞ (fun w : Euc4 => Real.sqrt (1 - w 0 ^ 2)) w₀ := by
      have hpos : (1 : ℝ) - w₀ 0 ^ 2 ≠ 0 := by
        have h1 : w₀ 0 = x.1 2 := rfl
        rw [h1]; have h2 : x.1 2 ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
        linarith
      exact (Real.contDiffAt_sqrt hpos).comp w₀ (contDiffAt_const.sub ((hp 0).pow 2))
    have hrot : ContDiffAt ℝ ∞ (fun w : Euc4 => rotAngle2D (w 1) φ₀) w₀ := by
      have hEq : (fun w : Euc4 => rotAngle2D (w 1) φ₀) = fun w =>
          WithLp.toLp 2 ![Real.cos (w 1) * φ₀ 0 - Real.sin (w 1) * φ₀ 1,
            Real.sin (w 1) * φ₀ 0 + Real.cos (w 1) * φ₀ 1] := by
        funext w; ext i; fin_cases i <;> simp [rotAngle2D]
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w₀ (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact ((Real.contDiff_cos.contDiffAt.comp w₀ (hp 1)).mul contDiffAt_const).sub
          ((Real.contDiff_sin.contDiffAt.comp w₀ (hp 1)).mul contDiffAt_const)
      · exact ((Real.contDiff_sin.contDiffAt.comp w₀ (hp 1)).mul contDiffAt_const).add
          ((Real.contDiff_cos.contDiffAt.comp w₀ (hp 1)).mul contDiffAt_const)
    have hxy := hrad.smul hrot
    have hxy0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp w₀ hxy
    have hxy1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp w₀ hxy
    have hu : ContDiffAt ℝ ∞ (fun w : Euc4 =>
        if posH then (WithLp.toLp 2 ![(Real.sqrt (1 - w 0 ^ 2) • rotAngle2D (w 1) φ₀) 0 / (1 + w 0),
          (Real.sqrt (1 - w 0 ^ 2) • rotAngle2D (w 1) φ₀) 1 / (1 + w 0)] : Euc 2)
        else WithLp.toLp 2 ![(Real.sqrt (1 - w 0 ^ 2) • rotAngle2D (w 1) φ₀) 0 / (1 - w 0),
          -((Real.sqrt (1 - w 0 ^ 2) • rotAngle2D (w 1) φ₀) 1 / (1 - w 0))]) w₀ := by
      cases posH <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · have hden : 1 - w₀ 0 ≠ 0 := by change 1 - x.1 2 ≠ 0; linarith [(abs_le.mp hx).2]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w₀ (contDiffAt_pi.mpr fun i => ?_)
        fin_cases i
        · exact hxy0.div (contDiffAt_const.sub (hp 0)) hden
        · exact (hxy1.div (contDiffAt_const.sub (hp 0)) hden).neg
      · have hden : 1 + w₀ 0 ≠ 0 := by change 1 + x.1 2 ≠ 0; linarith [(abs_le.mp hx).1]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w₀ (contDiffAt_pi.mpr fun i => ?_)
        fin_cases i
        · exact hxy0.div (contDiffAt_const.add (hp 0)) hden
        · exact hxy1.div (contDiffAt_const.add (hp 0)) hden
    have hv : ContDiffAt ℝ ∞ (fun w : Euc4 => (WithLp.toLp 2 ![w 2, w 3] : Euc 2)) w₀ := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w₀ (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i; exact hp 2; exact hp 3
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp w₀ (hu.prodMk hv)
  have hGinv_G : (Ginv ∘ G) =ᶠ[𝓝 z₀] id := by
    filter_upwards [hU_open.mem_nhds hz0_inU] with z ⟨hz1, hz2, _, hz4⟩
    set u := (euc4ToEuc2Prod z).1
    set q := H u
    have hq_mem : q ∈ SphereS2 := hH_mem u
    have hq_sq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp hq_mem
      have hn : ‖q‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hxy_n' : Real.sqrt (1 - q 2 ^ 2) = ‖swarmXY q‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_swarmXY_sq]; congr 1; linarith
    have hxy_eq : Real.sqrt (1 - q 2 ^ 2) •
        rotAngle2D (Real.arcsin ((swarmXY q 0 * φ₀_perp 0 + swarmXY q 1 * φ₀_perp 1) / ‖swarmXY q‖)) φ₀ =
        swarmXY q := by
      have hqpos : 0 < ‖swarmXY q‖ := by linarith only [hz1]
      rw [hxy_n', hrot_eq q hq_mem hqpos hz2, smul_smul, mul_inv_cancel₀ hqpos.ne', one_smul]
    change Ginv (G z) = z
    have hG0 : G z 0 = q 2 := rfl
    have hG1 : G z 1 = Real.arcsin ((swarmXY q 0 * φ₀_perp 0 + swarmXY q 1 * φ₀_perp 1) / ‖swarmXY q‖) := rfl
    have hG2 : G z 2 = (euc4ToEuc2Prod z).2 0 := rfl
    have hG3 : G z 3 = (euc4ToEuc2Prod z).2 1 := rfl
    dsimp only [Ginv]; rw [hG0, hG1, hG2, hG3, hxy_eq]
    have hu_rec : (if posH then (WithLp.toLp 2 ![swarmXY q 0 / (1 + q 2), swarmXY q 1 / (1 + q 2)] : Euc 2)
        else WithLp.toLp 2 ![swarmXY q 0 / (1 - q 2), -(swarmXY q 1 / (1 - q 2))]) = u := by
      cases posH
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hq_def : q = sphereS2HemisphereMinusOriented u := rfl
        rw [hq_def]
        exact r2p_stereo_minus_leftInv u
      · simp only [↓reduceIte]
        have hq_def : q = sphereS2HemispherePlus u := rfl
        rw [hq_def]
        exact r2p_stereo_plus_leftInv u
    rw [hu_rec]
    have hv_rec : (WithLp.toLp 2 ![(euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1] : Euc 2) = (euc4ToEuc2Prod z).2 := by
      ext i; fin_cases i <;> rfl
    rw [hv_rec, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hG_bij : Function.Bijective (fderiv ℝ G z₀) := by
    have hGinv_d : DifferentiableAt ℝ Ginv (G z₀) := hG_z0.symm ▸ hGinv_cd.differentiableAt (by simp)
    have hcomp : (fderiv ℝ Ginv (G z₀)).comp (fderiv ℝ G z₀) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z₀ hGinv_d (hG_cd.differentiableAt (by simp)), hGinv_G.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ G z₀) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
      calc a = fderiv ℝ Ginv (G z₀) (fderiv ℝ G z₀ a) := by simpa using ha.symm
        _ = fderiv ℝ Ginv (G z₀) (fderiv ℝ G z₀ b) := by rw [hab]
        _ = b := by simpa using hb
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Local agreement `F =ᶠ swarmPsiShift ∘ r2pNeckPolar φ₀ ∘ r2pNeckM3d η ∘ G`:
  have hF_raw_eq : (fun z => swarmBlendNeckRaw η (H (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) =ᶠ[𝓝 z₀]
      r2pNeckPolar φ₀ ∘ r2pNeckM3d η ∘ G := by
    filter_upwards [hU_open.mem_nhds hz0_inU] with z ⟨hz1, hz2, hz3, hz4⟩
    set q := H (euc4ToEuc2Prod z).1
    have hq_mem : q ∈ SphereS2 := hH_mem _
    have hq_sq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp hq_mem
      have hn : ‖q‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hxy_n' : ‖swarmXY q‖ = Real.sqrt (1 - q 2 ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_swarmXY_sq]; congr 1; linarith
    have hclamp : swarmClamp2D (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod z).2 :=
      swarmClamp2D_eq_self (by linarith)
    have hrot := hrot_eq q hq_mem (by linarith) hz2
    change swarmBlendNeckRaw η (q, (euc4ToEuc2Prod z).2) = r2pNeckPolar φ₀ (r2pNeckM3d η (G z))
    unfold swarmBlendNeckRaw r2pNeckPolar r2pNeckM3d
    simp only [hclamp, show G z 0 = q 2 from rfl,
      show G z 1 = Real.arcsin ((swarmXY q 0 * φ₀_perp 0 + swarmXY q 1 * φ₀_perp 1) / ‖swarmXY q‖) from rfl,
      show G z 2 = (euc4ToEuc2Prod z).2 0 from rfl, show G z 3 = (euc4ToEuc2Prod z).2 1 from rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, hrot]
    have hR2_eq : 1 - swarmBeta (q 2) * (1 - 63 / 64 * (2 / Real.sqrt 3) * ‖swarmXY q‖) =
        swarmR2 (q 2) := by rw [hxy_n']; rfl
    have hchi : swarmChiXY ‖swarmXY q‖ = 1 := swarmChiXY_eq_one (by linarith)
    rw [hR2_eq, hchi, smul_smul]
    congr 1; apply Prod.ext
    · exact congrArg (· • _) (by ring)
    · exact congrArg (· • _) (by simp only [div_eq_mul_inv]; ring)
  -- Near `z₀`, `swarmBlendNeckShifted η =ᶠ swarmPsiShift ∘ swarmBlendNeckRaw η`:
  have hF_sh_eq : F =ᶠ[𝓝 z₀] swarmPsiShift ∘ (r2pNeckPolar φ₀ ∘ r2pNeckM3d η ∘ G) := by
    let R1f : Euc4 → ℝ := fun z =>
      swarmR1 ((H (euc4ToEuc2Prod z).1) 2) +
        (1 - Real.cos (η * (swarmClamp2D (euc4ToEuc2Prod z).2) 1 / 8) -
          Real.sin (η * (swarmClamp2D (euc4ToEuc2Prod z).2) 1 / 8)) / 64
    let R2f : Euc4 → ℝ := fun z =>
      (1 - swarmBeta ((H (euc4ToEuc2Prod z).1) 2) *
          (1 - (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY (H (euc4ToEuc2Prod z).1)‖)) *
        ((1 - (Real.cos (η * (swarmClamp2D (euc4ToEuc2Prod z).2) 1 / 8) -
          Real.sin (η * (swarmClamp2D (euc4ToEuc2Prod z).2) 1 / 8)) / 64) / (63 / 64)) -
        (η / 8) * swarmMu ((H (euc4ToEuc2Prod z).1) 2) * (swarmClamp2D (euc4ToEuc2Prod z).2) 0
    have hw_cont := contDiff_swarmClamp2D.continuous.comp (continuous_snd.comp euc4ToEuc2Prod_contDiff.continuous)
    have hs_cont := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hq_cont
    have hR1_cont : Continuous R1f := by
      have harg : Continuous (fun z : Euc4 => η * (swarmClamp2D (euc4ToEuc2Prod z).2) 1 / 8) :=
        ((continuous_const (y := η)).mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hw_cont)).div_const 8
      exact (contDiff_swarmR1.continuous.comp hs_cont).add
        (((continuous_const.sub (Real.continuous_cos.comp harg)).sub (Real.continuous_sin.comp harg)).div_const 64)
    have hR2_cont : Continuous R2f := by
      have hw0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hw_cont
      have harg : Continuous (fun z : Euc4 => η * (swarmClamp2D (euc4ToEuc2Prod z).2) 1 / 8) :=
        ((continuous_const (y := η)).mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hw_cont)).div_const 8
      exact ((continuous_const.sub ((contDiff_swarmBeta.continuous.comp hs_cont).mul
          (continuous_const.sub (continuous_const.mul (contDiff_swarmXY.continuous.comp hq_cont).norm)))).mul
        ((continuous_const.sub (((Real.continuous_cos.comp harg).sub (Real.continuous_sin.comp harg)).div_const 64)).div_const (63 / 64))).sub
        (((continuous_const (y := η / 8)).mul (contDiff_swarmMu.continuous.comp hs_cont)).mul hw0)
    have hOpen2 : IsOpen {z : Euc4 | 3 / 4 < ‖swarmXY (H (euc4ToEuc2Prod z).1)‖ ∧ 0 < R1f z ∧ 0 < R2f z} :=
      (isOpen_lt continuous_const (contDiff_swarmXY.continuous.comp hq_cont).norm).inter
        ((isOpen_lt continuous_const hR1_cont).inter (isOpen_lt continuous_const hR2_cont))
    have hz0_2 : z₀ ∈ {z : Euc4 | 3 / 4 < ‖swarmXY (H (euc4ToEuc2Prod z).1)‖ ∧ 0 < R1f z ∧ 0 < R2f z} := by
      refine ⟨hq_z0.symm ▸ hxy_gt, ?_, ?_⟩
      · dsimp only [R1f]; rw [hq_z0]; simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4, swarmClamp2D_eq_self,
          Real.cos_zero, Real.sin_zero]; linarith
      · dsimp only [R2f]; rw [hq_z0, hxy_n]; simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4, swarmClamp2D_eq_self,
          Real.cos_zero, Real.sin_zero]
        rw [show (1 - (64 : ℝ)⁻¹) / (63 / 64) = 1 by norm_num, mul_one]
        exact show 0 < swarmR2 (x.1 2) by linarith [hR2_bounds.1]
    filter_upwards [hF_raw_eq, hOpen2.mem_nhds hz0_2] with z hraw ⟨h1, h2, h3⟩
    dsimp only [F, Function.comp_apply, R1f, R2f] at hraw h2 h3 ⊢
    rw [swarmBlendNeckShifted_eq_psi_raw η (H (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) h1.le h2 h3, hraw]
  -- Chain rule!
  have hM_w0 : r2pNeckM3d η w₀ = WithLp.toLp 2 ![swarmR1 (x.1 2), swarmThetaPreLong (x.1 2), swarmR2 (x.1 2), 0] := by
    ext i; fin_cases i <;> simp [r2pNeckM3d, w₀, Real.cos_zero, Real.sin_zero]
    have h1 : (1 - (64 : ℝ)⁻¹) / (63 / 64) = 1 := by norm_num
    rw [h1, mul_one]
  have hP_bij : Function.Bijective (fderiv ℝ (r2pNeckPolar φ₀) (r2pNeckM3d η w₀)) :=
    r2pNeckPolar_bij hφ₀_sq (by rw [hM_w0]; change 0 < swarmR1 (x.1 2); linarith)
      (by rw [hM_w0]; change 0 < swarmR2 (x.1 2); linarith) (by rw [hM_w0]; rfl)
  have hM_bij : Function.Bijective (fderiv ℝ (r2pNeckM3d η) w₀) :=
    r2pNeckM3d_bij_at_v0 hη (by linarith)
  have hRaw_z0 : (r2pNeckPolar φ₀ ∘ r2pNeckM3d η ∘ G) z₀ = swarmBlendNeckRaw η (x.1, 0) := by
    have := hF_raw_eq.self_of_nhds
    dsimp only [Function.comp_apply] at this ⊢
    rw [← this, hq_z0]; simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hRaw_dom : swarmBlendNeckRaw η (x.1, 0) ∈ a4TorusAnnulusDom := by
    set wR := swarmBlendNeckRaw η (x.1, 0)
    have hnf : ‖euc4FstCLM wR‖ = Real.sqrt (wR 0 ^ 2 + wR 1 ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    have hns : ‖euc4SndCLM wR‖ = Real.sqrt (wR 2 ^ 2 + wR 3 ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    have htube := hraw0_mem.2
    change (Real.sqrt (wR 0 ^ 2 + wR 1 ^ 2) - 1) ^ 2 + (Real.sqrt (wR 2 ^ 2 + wR 3 ^ 2) - 1) ^ 2 <
      (1 / 2 : ℝ) ^ 2 at htube
    rw [← hnf, ← hns] at htube
    have hs1 : (‖euc4FstCLM wR‖ - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (‖euc4SndCLM wR‖ - 1)]
    have hs2 : (‖euc4SndCLM wR‖ - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (‖euc4FstCLM wR‖ - 1)]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hPsi_diff : DifferentiableAt ℝ swarmPsiShift ((r2pNeckPolar φ₀ ∘ r2pNeckM3d η ∘ G) z₀) := by
    rw [hRaw_z0]
    exact (swarmPsiShift_smooth.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds hRaw_dom)).differentiableAt (by simp)
  have hPsi_bij : Function.Bijective (fderiv ℝ swarmPsiShift (r2pNeckPolar φ₀ (r2pNeckM3d η w₀))) := by
    rw [← hG_z0]; change Function.Bijective (fderiv ℝ swarmPsiShift ((r2pNeckPolar φ₀ ∘ r2pNeckM3d η ∘ G) z₀))
    rw [hRaw_z0]; exact swarmPsiShift_bijective_fderiv hRaw_dom
  have hP_diff : DifferentiableAt ℝ (r2pNeckPolar φ₀) (r2pNeckM3d η (G z₀)) :=
    (r2pNeckPolar_contDiff φ₀).differentiable (by simp) _
  have hM_diff : DifferentiableAt ℝ (r2pNeckM3d η) (G z₀) := by
    rw [hG_z0]; exact (r2pNeckM3d_contDiffAt η (by change |x.1 2| < 3 / 4; linarith)).differentiableAt (by simp)
  have hG_diff : DifferentiableAt ℝ G z₀ := hG_cd.differentiableAt (by simp)
  rw [hF_sh_eq.fderiv_eq,
    fderiv_comp z₀ hPsi_diff (hP_diff.comp z₀ (hM_diff.comp z₀ hG_diff)),
    fderiv_comp z₀ hP_diff (hM_diff.comp z₀ hG_diff),
    fderiv_comp z₀ hM_diff hG_diff]
  dsimp only [Function.comp_apply]
  rw [hG_z0]
  exact hPsi_bij.comp (hP_bij.comp (hM_bij.comp hG_bij))

private lemma r2p_isOpen_bijective_clm_euc4 :
    IsOpen {L : Euc4 →L[ℝ] Euc4 | Function.Bijective L} := by
  let detFn : (Euc4 →L[ℝ] Euc4) → ℝ := fun L =>
    Matrix.det (fun i j : Fin 4 => L (EuclideanSpace.single j (1 : ℝ)) i)
  have hdet_cont : Continuous detFn := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.single j (1 : ℝ))).continuous)
  have hset : {L : Euc4 →L[ℝ] Euc4 | Function.Bijective L} = detFn ⁻¹' ({0}ᶜ) := by
    ext L; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j => L (EuclideanSpace.single j (1 : ℝ)) i
    have hmul : ∀ a : Euc4, ∀ i : Fin 4, (L a) i = M.mulVec (fun j => a j) i := fun a i => by
      have ha : a = ∑ j : Fin 4, a j • EuclideanSpace.single j (1 : ℝ) := by
        ext k; simp [EuclideanSpace.single, Pi.single_apply]
      conv_lhs => rw [ha]
      simp [map_sum, map_smul, Matrix.mulVec, dotProduct, M, mul_comm]
    constructor
    · intro hbij hdet0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      let a : Euc4 := WithLp.toLp 2 v
      have hLa : L a = 0 := by
        ext i; rw [hmul a i]; exact congrFun hv0 i
      have ha0 : a = 0 := hbij.1 (hLa.trans (map_zero L).symm)
      exact hv_ne (funext fun j => congrArg (fun x : Euc4 => x j) ha0)
    · intro hdet_ne
      have hinj : Function.Injective L := by
        rw [injective_iff_map_eq_zero]; intro a ha
        have hv : M.mulVec (fun j => a j) = 0 := funext fun i => by
          rw [← hmul a i, ha]; rfl
        have h0 := congrArg (fun w => M⁻¹.mulVec w) hv
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet_ne),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h0
        ext j; exact congrFun h0 j
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  rw [hset]
  exact isClosed_singleton.isOpen_compl.preimage hdet_cont

/-- Compactness normal-fiber shrinking at fixed `η = 1 / 16`: yields ONE uniform `s₀ ∈ (0, 1]`
such that for ALL `x : SphereS2` with `|x.1 2| ≤ 5 / 8` and ALL `v : ClosedD2` with `‖v.1‖ ≤ s₀`,
`swarmBlendNeckShifted (1/16) (x.1, v.1) ∈ ball 0 2 ∩ cliffordTubularNhd 1` AND `fderiv` of
`z ↦ swarmBlendNeckShifted (1/16) (sphereLocalParam4D x z.1, z.2)` is bijective! -/
private lemma exists_r2p_neck_shrink :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧
      ∀ (x : SphereS2) (v : Euc 2), |x.1 2| ≤ 5 / 8 → ‖v‖ ≤ s₀ →
        swarmBlendNeckShifted (1 / 16) (x.1, v) ∈ Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1 ∧
        Function.Bijective (fderiv ℝ (fun z : Euc4 =>
          swarmBlendNeckShifted (1 / 16) (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v))) := by
  let A : Set SphereS2 := {x : SphereS2 | |x.1 2| ≤ 5 / 8}
  have hA_cpt : IsCompact A := by
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    exact (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs)
      continuous_const).isCompact
  have hTube_branch (posH : Bool) :
      ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
        ∀ (x : SphereS2) (v : Euc 2), |x.1 2| ≤ 5 / 8 → ‖v‖ ≤ s →
          let H : Euc 2 → Euc 3 := if posH then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
          let u₀ : Euc 2 := if posH then WithLp.toLp 2 ![x.1 0 / (1 + x.1 2), x.1 1 / (1 + x.1 2)]
            else WithLp.toLp 2 ![x.1 0 / (1 - x.1 2), -(x.1 1 / (1 - x.1 2))]
          swarmBlendNeckShifted (1 / 16) (x.1, v) ∈ Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1 ∧
          Function.Bijective (fderiv ℝ (fun z : Euc4 =>
            swarmBlendNeckShifted (1 / 16) (H (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
            (euc2ProdToEuc4 (u₀, v))) := by
    let H : Euc 2 → Euc 3 := if posH then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
    let uFn : SphereS2 → Euc 2 := fun x =>
      if posH then WithLp.toLp 2 ![x.1 0 / (1 + x.1 2), x.1 1 / (1 + x.1 2)]
      else WithLp.toLp 2 ![x.1 0 / (1 - x.1 2), -(x.1 1 / (1 - x.1 2))]
    let F : Euc4 → Euc4 := fun z =>
      swarmBlendNeckShifted (1 / 16) (H (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    have hH_cd : ContDiff ℝ ∞ H := by
      cases posH <;> simp only [H, Bool.false_eq_true, ↓reduceIte]
      · exact contDiff_sphereS2HemisphereMinusOriented
      · exact contDiff_sphereS2HemispherePlus
    have hF_cd : ContDiff ℝ ∞ F :=
      (contDiff_swarmBlendNeckShifted (1 / 16)).comp
        ((hH_cd.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
          (contDiff_snd.comp euc4ToEuc2Prod_contDiff))
    have hfd_cont : Continuous (fderiv ℝ F) := hF_cd.continuous_fderiv (by simp)
    have hU_open : IsOpen {p : Euc 2 × Euc 2 |
        F (euc2ProdToEuc4 p) ∈ Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1 ∧
        Function.Bijective (fderiv ℝ F (euc2ProdToEuc4 p))} := by
      have hT_open : IsOpen (Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1) := by
        refine Metric.isOpen_ball.inter ?_
        have hp (k : Fin 4) : Continuous (fun z : Euc4 => z k) := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
        have htub : Continuous (fun z : Euc4 =>
            (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 + (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2) :=
          ((Real.continuous_sqrt.comp (((hp 0).pow 2).add ((hp 1).pow 2))).sub continuous_const).pow 2 |>.add
            (((Real.continuous_sqrt.comp (((hp 2).pow 2).add ((hp 3).pow 2))).sub continuous_const).pow 2)
        exact isOpen_lt htub continuous_const
      exact (hT_open.preimage (hF_cd.continuous.comp contDiff_euc2ProdToEuc4.continuous)).inter
        (r2p_isOpen_bijective_clm_euc4.preimage (hfd_cont.comp contDiff_euc2ProdToEuc4.continuous))
    have hu_contOn : ContinuousOn uFn A := by
      have hp (k : Fin 3) : Continuous (fun x : SphereS2 => x.1 k) :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val
      cases posH <;> simp only [uFn, Bool.false_eq_true, ↓reduceIte]
      · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
        have hden : ∀ x ∈ A, 1 - x.1 2 ≠ 0 := fun x hx => by
          have hx' : |x.1 2| ≤ 5 / 8 := hx; linarith [(abs_le.mp hx').2]
        fin_cases i
        · exact (hp 0).continuousOn.div (continuousOn_const.sub (hp 2).continuousOn) hden
        · exact ((hp 1).continuousOn.div (continuousOn_const.sub (hp 2).continuousOn) hden).neg
      · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
        have hden : ∀ x ∈ A, 1 + x.1 2 ≠ 0 := fun x hx => by
          have hx' : |x.1 2| ≤ 5 / 8 := hx; linarith [(abs_le.mp hx').1]
        fin_cases i
        · exact (hp 0).continuousOn.div (continuousOn_const.add (hp 2).continuousOn) hden
        · exact (hp 1).continuousOn.div (continuousOn_const.add (hp 2).continuousOn) hden
    have hK_cpt : IsCompact (uFn '' A) := hA_cpt.image_of_continuousOn hu_contOn
    have hSub : (uFn '' A) ×ˢ ({(0 : Euc 2)} : Set (Euc 2)) ⊆ {p : Euc 2 × Euc 2 |
        F (euc2ProdToEuc4 p) ∈ Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1 ∧
        Function.Bijective (fderiv ℝ F (euc2ProdToEuc4 p))} := by
      rintro ⟨u, v⟩ ⟨⟨x, hxA, rfl⟩, hv0⟩
      rw [Set.mem_singleton_iff] at hv0; subst hv0
      have hxA' : |x.1 2| ≤ 5 / 8 := hxA
      obtain ⟨hbij, hmem⟩ := r2p_blendNeckShifted_bij_at_v0 (by norm_num : (0 : ℝ) < 1 / 16) posH hxA'
      have hHu : H (uFn x) = x.1 := by
        cases posH <;> simp only [H, uFn, Bool.false_eq_true, ↓reduceIte]
        · exact sphereS2HemisphereMinusOriented_uMinus (by linarith [(abs_le.mp hxA').2])
        · exact sphereS2HemispherePlus_uPlus (by linarith [(abs_le.mp hxA').1])
      refine ⟨?_, hbij⟩
      change swarmBlendNeckShifted (1 / 16) (H (euc4ToEuc2Prod (euc2ProdToEuc4 (uFn x, 0))).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 (uFn x, 0))).2) ∈ _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hHu]; exact hmem
    obtain ⟨U, V, _, hV_open, hKU, h0V, hUV⟩ :=
      generalized_tube_lemma hK_cpt isCompact_singleton hU_open hSub
    obtain ⟨r, hr0, hBr⟩ := Metric.isOpen_iff.mp hV_open (0 : Euc 2) (h0V (Set.mem_singleton 0))
    let s : ℝ := min 1 (r / 2)
    refine ⟨s, lt_min zero_lt_one (half_pos hr0), min_le_left _ _, fun x v hx hv => ?_⟩
    have hvV : v ∈ V := hBr (by rw [Metric.mem_ball, dist_zero_right]; linarith [min_le_right 1 (r / 2)])
    have hmem := hUV (show (uFn x, v) ∈ U ×ˢ V from ⟨hKU ⟨x, hx, rfl⟩, hvV⟩)
    have hHu : H (uFn x) = x.1 := by
      cases posH <;> simp only [H, uFn, Bool.false_eq_true, ↓reduceIte]
      · exact sphereS2HemisphereMinusOriented_uMinus (by linarith [(abs_le.mp hx).2])
      · exact sphereS2HemispherePlus_uPlus (by linarith [(abs_le.mp hx).1])
    refine ⟨?_, hmem.2⟩
    have h1 := hmem.1
    change swarmBlendNeckShifted (1 / 16) (H (euc4ToEuc2Prod (euc2ProdToEuc4 (uFn x, v))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (uFn x, v))).2) ∈ _ at h1
    rwa [euc4ToEuc2Prod_euc2ProdToEuc4, hHu] at h1
  obtain ⟨s₁, hs₁0, hs₁1, hPos⟩ := hTube_branch true
  obtain ⟨s₂, hs₂0, hs₂1, hNeg⟩ := hTube_branch false
  refine ⟨min s₁ s₂, lt_min hs₁0 hs₂0, (min_le_left _ _).trans hs₁1, fun x v hx hv => ?_⟩
  by_cases hx2 : 0 ≤ x.1 2
  · have h := hPos x v hx (hv.trans (min_le_left _ _))
    simpa only [sphereLocalParam4D, sphereLocalCoord4D, hx2, ↓reduceIte] using h
  · have h := hNeg x v hx (hv.trans (min_le_right _ _))
    simpa only [sphereLocalParam4D, sphereLocalCoord4D, hx2, Bool.false_eq_true, ↓reduceIte] using h

/-! ### Cap-Region Regularity of `swarmCapArg (1 / 16)` on `{1/2 < |x.1 2|}` -/

private def r2pCapInv (sgn : ℝ) (posX2 : Bool) (η : ℝ) (y : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod y).1
  let w := (euc4ToEuc2Prod y).2
  let x0 := -(Real.sqrt 3 / 2) * u 0
  let x1 := -(Real.sqrt 3 / 2) * u 1
  let x2 := sgn * Real.sqrt (1 - (3 / 4 : ℝ) * (u 0 ^ 2 + u 1 ^ 2))
  let u_st : Euc 2 :=
    if posX2 then WithLp.toLp 2 ![x0 / (1 + x2), x1 / (1 + x2)]
    else WithLp.toLp 2 ![x0 / (1 - x2), -(x1 / (1 - x2))]
  let v_rec : Euc 2 := WithLp.toLp 2 ![(-sgn) * (w 0 - sgn * (1 / 2)) / η, w 1 / η]
  euc2ProdToEuc4 (u_st, v_rec)

private lemma r2p_capArg_bij_on_cap {η : ℝ} (hη : 0 < η)
    {x : SphereS2} {v : Euc 2} (hx : 1 / 2 < |x.1 2|) (hv : ‖v‖ ≤ 1) :
    let F : Euc4 → Euc4 := fun z =>
      swarmCapArg η (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    Function.Bijective (fderiv ℝ F (euc2ProdToEuc4 (sphereLocalCoord4D x, v))) := by
  intro F
  set z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v)
  have hF_cd : ContDiffAt ℝ ∞ F z₀ :=
    ((contDiff_swarmCapArg η).comp (((r2p_sphereLocalParam4D_contDiff x).comp
      (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
      (contDiff_snd.comp euc4ToEuc2Prod_contDiff))).contDiffAt
  have hq_z0 : sphereLocalParam4D x (euc4ToEuc2Prod z₀).1 = x.1 := by
    dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let sgn : ℝ := if 0 < x.1 2 then 1 else -1
  have hsgn_z : sgn * x.1 2 = |x.1 2| := by
    rcases lt_abs.mp hx with hpos | hneg
    · dsimp only [sgn]; simp [show 0 < x.1 2 by linarith, abs_of_pos (by linarith : 0 < x.1 2)]
    · dsimp only [sgn]; simp [show ¬(0 < x.1 2) by linarith, abs_of_neg (by linarith : x.1 2 < 0)]
  let posX2 : Bool := decide (0 ≤ x.1 2)
  let H_C := r2pCapInv sgn posX2 η
  have hU_open : IsOpen {z : Euc4 | 1 / 2 < |sphereLocalParam4D x (euc4ToEuc2Prod z).1 2| ∧
      0 < sgn * sphereLocalParam4D x (euc4ToEuc2Prod z).1 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2} := by
    have hq_cont := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((r2p_sphereLocalParam4D_contDiff x).continuous.comp (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous))
    exact (isOpen_lt continuous_const hq_cont.abs).inter
      ((isOpen_lt continuous_const (continuous_const.mul hq_cont)).inter
        (isOpen_lt ((continuous_snd.comp euc4ToEuc2Prod_contDiff.continuous).norm.pow 2) continuous_const))
  have hz0_inU : z₀ ∈ {z : Euc4 | 1 / 2 < |sphereLocalParam4D x (euc4ToEuc2Prod z).1 2| ∧
      0 < sgn * sphereLocalParam4D x (euc4ToEuc2Prod z).1 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2} := by
    refine ⟨hq_z0.symm ▸ hx, ?_, ?_⟩
    · rw [hq_z0, hsgn_z]; linarith
    · simp only [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith [norm_nonneg v]
  have hinv : (H_C ∘ F) =ᶠ[𝓝 z₀] id := by
    filter_upwards [hU_open.mem_nhds hz0_inU] with z ⟨hz1, hz2, hz3⟩
    set q := sphereLocalParam4D x (euc4ToEuc2Prod z).1
    have hq_mem : q ∈ SphereS2 := r2p_sphereLocalParam4D_mem x _
    have hq_sq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp hq_mem
      have hn : ‖q‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hclamp : swarmClamp2D (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod z).2 :=
      swarmClamp2D_eq_self_of_sq_le hz3.le
    change r2pCapInv sgn posX2 η (swarmCapArg η (q, (euc4ToEuc2Prod z).2)) = z
    dsimp only [r2pCapInv, swarmCapArg]; rw [hclamp, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hx0 : -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) • swarmXY q) 0 = q 0 := by
      change -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) * q 0) = q 0; field_simp [h3pos.ne']
    have hx1 : -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) • swarmXY q) 1 = q 1 := by
      change -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) * q 1) = q 1; field_simp [h3pos.ne']
    have hrad : 1 - 3 / 4 * ((-(2 / Real.sqrt 3) • swarmXY q) 0 ^ 2 +
        (-(2 / Real.sqrt 3) • swarmXY q) 1 ^ 2) = q 2 ^ 2 := by
      have h0 : (-(2 / Real.sqrt 3) • swarmXY q) 0 ^ 2 = (4 / 3 : ℝ) * q 0 ^ 2 := by
        change (-(2 / Real.sqrt 3) * q 0) ^ 2 = _; rw [mul_pow, neg_sq, div_pow, h3sq]; norm_num
      have h1 : (-(2 / Real.sqrt 3) • swarmXY q) 1 ^ 2 = (4 / 3 : ℝ) * q 1 ^ 2 := by
        change (-(2 / Real.sqrt 3) * q 1) ^ 2 = _; rw [mul_pow, neg_sq, div_pow, h3sq]; norm_num
      rw [h0, h1]; linarith
    have hx2 : sgn * Real.sqrt (1 - 3 / 4 * ((-(2 / Real.sqrt 3) • swarmXY q) 0 ^ 2 +
        (-(2 / Real.sqrt 3) • swarmXY q) 1 ^ 2)) = q 2 := by
      rw [hrad, Real.sqrt_sq_eq_abs]
      dsimp only [sgn] at hz2 ⊢; split_ifs at hz2 ⊢
      · rw [one_mul, abs_of_pos (by linarith)]
      · rw [neg_one_mul, abs_of_neg (by linarith), neg_neg]
    have hq_sgn : (0 < x.1 2 → 1 / 2 < q 2) ∧ (¬ 0 < x.1 2 → q 2 < -(1 / 2)) := by
      dsimp only [sgn] at hz2; split_ifs at hz2 with h
      · exact ⟨fun _ => by rw [abs_of_pos (by linarith)] at hz1; exact hz1, fun h' => absurd h h'⟩
      · exact ⟨fun h' => absurd h' h, fun _ => by rw [abs_of_neg (by linarith)] at hz1; linarith⟩
    have hv_rec : (WithLp.toLp 2 ![(-sgn) * ((WithLp.toLp 2 ![8 * swarmThetaShort (q 2) +
          η * swarmLambda (q 2) * (euc4ToEuc2Prod z).2 0, η * (euc4ToEuc2Prod z).2 1] : Euc 2) 0 -
        sgn * (1 / 2)) / η,
        (WithLp.toLp 2 ![8 * swarmThetaShort (q 2) + η * swarmLambda (q 2) * (euc4ToEuc2Prod z).2 0,
          η * (euc4ToEuc2Prod z).2 1] : Euc 2) 1 / η] : Euc 2) = (euc4ToEuc2Prod z).2 := by
      ext i; fin_cases i
      · change (-sgn) * ((8 * swarmThetaShort (q 2) + η * swarmLambda (q 2) * (euc4ToEuc2Prod z).2 0) -
          sgn * (1 / 2)) / η = (euc4ToEuc2Prod z).2 0
        by_cases h : 0 < x.1 2
        · have hq2 := hq_sgn.1 h
          have hs_eq : sgn = 1 := by simp [sgn, h]
          rw [hs_eq, swarmThetaShort_eq_pos (by linarith), swarmLambda_eq_neg_one_of_ge_half hq2.le]
          field_simp [hη.ne']; ring
        · have hq2 := hq_sgn.2 h
          have hs_eq : sgn = -1 := by simp [sgn, h]
          rw [hs_eq, swarmThetaShort_eq_neg (by linarith), swarmLambda_eq_pos_one_of_le_neg_half hq2.le]
          field_simp [hη.ne']; ring
      · change (η * (euc4ToEuc2Prod z).2 1) / η = (euc4ToEuc2Prod z).2 1
        field_simp [hη.ne']
    rw [hx0, hx1, hx2, hv_rec]
    set u := (euc4ToEuc2Prod z).1
    have hu_rec : (if posX2 then (WithLp.toLp 2 ![q 0 / (1 + q 2), q 1 / (1 + q 2)] : Euc 2)
        else WithLp.toLp 2 ![q 0 / (1 - q 2), -(q 1 / (1 - q 2))]) = u := by
      by_cases hx0_ge : 0 ≤ x.1 2
      · have hpos : posX2 = true := by simp [posX2, hx0_ge]
        have hq_def : q = sphereS2HemispherePlus u := by
          change sphereLocalParam4D x u = _; simp [sphereLocalParam4D, hx0_ge]
        rw [hpos]; simp only [↓reduceIte, hq_def]
        exact r2p_stereo_plus_leftInv u
      · have hpos : posX2 = false := by simp [posX2, hx0_ge]
        have hq_def : q = sphereS2HemisphereMinusOriented u := by
          change sphereLocalParam4D x u = _; simp [sphereLocalParam4D, hx0_ge]
        rw [hpos]; simp only [Bool.false_eq_true, ↓reduceIte, hq_def]
        exact r2p_stereo_minus_leftInv u
    rw [hu_rec, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hHC_cd : ContDiffAt ℝ ∞ H_C (F z₀) := by
    have hFz0 : (euc4ToEuc2Prod (F z₀)).1 = -(2 / Real.sqrt 3) • swarmXY x.1 := by
      dsimp only [F, swarmCapArg]; rw [hq_z0, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hrad_pos : 0 < 1 - (3 / 4 : ℝ) * ((euc4ToEuc2Prod (F z₀)).1 0 ^ 2 + (euc4ToEuc2Prod (F z₀)).1 1 ^ 2) := by
      rw [hFz0]
      have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
        have h := mem_sphere_zero_iff_norm.mp x.2; have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
      have h0 : (-(2 / Real.sqrt 3) • swarmXY x.1) 0 ^ 2 = (4 / 3 : ℝ) * x.1 0 ^ 2 := by
        change (-(2 / Real.sqrt 3) * x.1 0) ^ 2 = _; rw [mul_pow, neg_sq, div_pow, h3sq]; norm_num
      have h1 : (-(2 / Real.sqrt 3) • swarmXY x.1) 1 ^ 2 = (4 / 3 : ℝ) * x.1 1 ^ 2 := by
        change (-(2 / Real.sqrt 3) * x.1 1) ^ 2 = _; rw [mul_pow, neg_sq, div_pow, h3sq]; norm_num
      rw [h0, h1]; have : (1 / 4 : ℝ) < x.1 2 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
      linarith
    have hrad_rt : Real.sqrt (1 - (3 / 4 : ℝ) * ((euc4ToEuc2Prod (F z₀)).1 0 ^ 2 +
        (euc4ToEuc2Prod (F z₀)).1 1 ^ 2)) = |x.1 2| := by
      rw [hFz0]
      have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
        have h := mem_sphere_zero_iff_norm.mp x.2; have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
      have h0 : (-(2 / Real.sqrt 3) • swarmXY x.1) 0 ^ 2 = (4 / 3 : ℝ) * x.1 0 ^ 2 := by
        change (-(2 / Real.sqrt 3) * x.1 0) ^ 2 = _; rw [mul_pow, neg_sq, div_pow, h3sq]; norm_num
      have h1 : (-(2 / Real.sqrt 3) • swarmXY x.1) 1 ^ 2 = (4 / 3 : ℝ) * x.1 1 ^ 2 := by
        change (-(2 / Real.sqrt 3) * x.1 1) ^ 2 = _; rw [mul_pow, neg_sq, div_pow, h3sq]; norm_num
      rw [h0, h1, show 1 - 3 / 4 * (4 / 3 * x.1 0 ^ 2 + 4 / 3 * x.1 1 ^ 2) = x.1 2 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    have hu0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)
    have hu1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)
    have hw0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_snd.comp euc4ToEuc2Prod_contDiff)
    have hw1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_snd.comp euc4ToEuc2Prod_contDiff)
    have hx2_cd : ContDiffAt ℝ ∞ (fun y : Euc4 =>
        sgn * Real.sqrt (1 - (3 / 4 : ℝ) * ((euc4ToEuc2Prod y).1 0 ^ 2 + (euc4ToEuc2Prod y).1 1 ^ 2))) (F z₀) :=
      contDiffAt_const.mul ((Real.contDiffAt_sqrt hrad_pos.ne').comp (F z₀)
        (contDiff_const.sub (contDiff_const.mul ((hu0.pow 2).add (hu1.pow 2)))).contDiffAt)
    have hv_rec_cd : ContDiff ℝ ∞ (fun y : Euc4 =>
        (WithLp.toLp 2 ![(-sgn) * ((euc4ToEuc2Prod y).2 0 - sgn * (1 / 2)) / η,
          (euc4ToEuc2Prod y).2 1 / η] : Euc 2)) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (contDiff_const.mul (hw0.sub contDiff_const)).div_const η
      · exact hw1.div_const η
    have hu_st_cd : ContDiffAt ℝ ∞ (fun y : Euc4 =>
        let x0 := -(Real.sqrt 3 / 2) * (euc4ToEuc2Prod y).1 0
        let x1 := -(Real.sqrt 3 / 2) * (euc4ToEuc2Prod y).1 1
        let x2 := sgn * Real.sqrt (1 - (3 / 4 : ℝ) * ((euc4ToEuc2Prod y).1 0 ^ 2 + (euc4ToEuc2Prod y).1 1 ^ 2))
        if posX2 then (WithLp.toLp 2 ![x0 / (1 + x2), x1 / (1 + x2)] : Euc 2)
        else WithLp.toLp 2 ![x0 / (1 - x2), -(x1 / (1 - x2))]) (F z₀) := by
      by_cases hpos : 0 ≤ x.1 2
      · have hp : posX2 = true := by simp [posX2, hpos]
        have hs : sgn = 1 := by simp [sgn, show 0 < x.1 2 by linarith [abs_of_nonneg hpos]]
        have hden : 1 + sgn * Real.sqrt (1 - 3 / 4 * ((euc4ToEuc2Prod (F z₀)).1 0 ^ 2 +
            (euc4ToEuc2Prod (F z₀)).1 1 ^ 2)) ≠ 0 := by rw [hrad_rt, hs]; linarith [abs_nonneg (x.1 2)]
        rw [hp]; simp only [↓reduceIte]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp (F z₀) (contDiffAt_pi.mpr fun i => ?_)
        fin_cases i
        · exact (contDiffAt_const.mul hu0.contDiffAt).div (contDiffAt_const.add hx2_cd) hden
        · exact (contDiffAt_const.mul hu1.contDiffAt).div (contDiffAt_const.add hx2_cd) hden
      · have hp : posX2 = false := by simp [posX2, hpos]
        have hs : sgn = -1 := by simp [sgn, show ¬(0 < x.1 2) by linarith]
        have hden : 1 - sgn * Real.sqrt (1 - 3 / 4 * ((euc4ToEuc2Prod (F z₀)).1 0 ^ 2 +
            (euc4ToEuc2Prod (F z₀)).1 1 ^ 2)) ≠ 0 := by rw [hrad_rt, hs]; linarith [abs_nonneg (x.1 2)]
        rw [hp]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp (F z₀) (contDiffAt_pi.mpr fun i => ?_)
        fin_cases i
        · exact (contDiffAt_const.mul hu0.contDiffAt).div (contDiffAt_const.sub hx2_cd) hden
        · exact ((contDiffAt_const.mul hu1.contDiffAt).div (contDiffAt_const.sub hx2_cd) hden).neg
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (F z₀) (hu_st_cd.prodMk hv_rec_cd.contDiffAt)
  have hcomp : (fderiv ℝ H_C (F z₀)).comp (fderiv ℝ F z₀) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z₀ (hHC_cd.differentiableAt (by simp)) (hF_cd.differentiableAt (by simp)),
      hinv.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ F z₀) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    calc a = fderiv ℝ H_C (F z₀) (fderiv ℝ F z₀ a) := by simpa using ha.symm
      _ = fderiv ℝ H_C (F z₀) (fderiv ℝ F z₀ b) := by rw [hab]
      _ = b := by simpa using hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end ExactNeckRegularity

/-! ## Section 3: Exact-Neck Round-2 Contraction Sphere Constructor (`exists_swarmRound2_exact_contraction_of_capB`) -/

section ExactContractionBuilder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact contraction sphere core at label `k` for a Round-2 B-cap `M_B` at fixed `η = 1 / 16`:
the lifted contraction neck core PLUS the two contraction B-cap sheets at `swarmContractionOffset s`
(`(±1/2, 0)`). Unlike `Qv.swarmClosedTorusCarrier k ∪ halfCol`, this exact 2D core is 100% disjoint
from EVERY Stage-1 and fresh parallel Clifford torus! -/
def swarmRound2ExactSphereCore
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))) : Set M :=
  ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed
    (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) ∪
  Set.range (fun u : ClosedD2 => M_B.disc.framing (u, swarmContractionOffset true)) ∪
  Set.range (fun u : ClosedD2 => M_B.disc.framing (u, swarmContractionOffset false))

private lemma r2p_capArg_w_le_one (s : ℝ) (v : Euc 2) :
    ‖(WithLp.toLp 2 ![8 * swarmThetaShort s + (1 / 16 : ℝ) * swarmLambda s * (swarmClamp2D v) 0,
      (1 / 16 : ℝ) * (swarmClamp2D v) 1] : Euc 2)‖ ≤ 1 := by
  have hth := swarmThetaShort_abs_le s
  have hl := swarmLambda_abs_le_one s
  have hv := swarmClamp2D_norm_lt_two v
  have hv0 : |(swarmClamp2D v) 0| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmClamp2D v) (0 : Fin 2)).trans_lt hv
  have hv1 : |(swarmClamp2D v) 1| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmClamp2D v) (1 : Fin 2)).trans_lt hv
  have hw0 : |8 * swarmThetaShort s + (1 / 16 : ℝ) * swarmLambda s * (swarmClamp2D v) 0| ≤ 5 / 8 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
    have hmul : |swarmLambda s| * |(swarmClamp2D v) 0| ≤ 1 * 2 :=
      mul_le_mul hl hv0.le (abs_nonneg _) zero_le_one
    linarith
  have hw1 : |(1 / 16 : ℝ) * (swarmClamp2D v) 1| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]; linarith
  have hsq : ‖(WithLp.toLp 2 ![8 * swarmThetaShort s + (1 / 16 : ℝ) * swarmLambda s * (swarmClamp2D v) 0,
      (1 / 16 : ℝ) * (swarmClamp2D v) 1] : Euc 2)‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (8 * swarmThetaShort s + (1 / 16 : ℝ) * swarmLambda s * (swarmClamp2D v) 0),
      sq_abs ((1 / 16 : ℝ) * (swarmClamp2D v) 1), abs_nonneg (8 * swarmThetaShort s + (1 / 16 : ℝ) * swarmLambda s * (swarmClamp2D v) 0),
      abs_nonneg ((1 / 16 : ℝ) * (swarmClamp2D v) 1)]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![8 * swarmThetaShort s + (1 / 16 : ℝ) * swarmLambda s * (swarmClamp2D v) 0,
    (1 / 16 : ℝ) * (swarmClamp2D v) 1] : Euc 2)]

private lemma r2p_capArg_in_collar (p : Euc 3 × Euc 2)
    (hlo : 55 / 100 < ‖swarmXY p.1‖) (hhi : ‖swarmXY p.1‖ < 60 / 100) :
    ∃ q : StandardHandle, 1 / 2 ≤ ‖(q.1 : Euc 2)‖ ∧ swarmCapArg (1 / 16) p = handleToEuc4 q := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let u_val : Euc 2 := -(2 / Real.sqrt 3) • swarmXY p.1
  have hu_sq : ‖u_val‖ ^ 2 = (4 / 3 : ℝ) * ‖swarmXY p.1‖ ^ 2 := by
    have hu_norm : ‖u_val‖ = (2 / Real.sqrt 3) * ‖swarmXY p.1‖ := by
      dsimp only [u_val]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by norm_num) h3pos)]
    rw [hu_norm, mul_pow, div_pow, h3sq]; norm_num
  have hu_ge : 1 / 2 ≤ ‖u_val‖ := by nlinarith [norm_nonneg u_val]
  have hu_le : ‖u_val‖ ≤ 1 := by nlinarith [norm_nonneg u_val]
  exact ⟨(⟨u_val, mem_closedBall_zero_iff.mpr hu_le⟩,
    ⟨_, mem_closedBall_zero_iff.mpr (r2p_capArg_w_le_one (p.1 2) p.2)⟩), hu_ge, rfl⟩

set_option maxHeartbeats 1200000 in
/-- **Exact-Neck Round-2 Contraction Sphere Constructor (`exists_swarmRound2_exact_contraction_of_capB`)**:
Given ANY smooth regular Round-2 B-cap `M_B` agreeing with `scaledEmbed ∘ swarmModelMeridianB` on
`{1/2 ≤ ‖u‖ ≤ 1}` whose TWO contraction sheets `M_B.disc.framing (·, swarmContractionOffset s)`
avoid all outer collars and all Whitney cores, constructs a literal
`D : SwarmGuideContractionSphere Qv k η_sph` whose 2D core is **EXACTLY**
`swarmRound2ExactSphereCore Qv k M_B` (neck core `swarmBlendNeckShifted (1/16) (·, 0)` plus the
two contraction sheets `(±1/2, 0)` of `M_B`)! -/
theorem exists_swarmRound2_exact_contraction_of_capB
    {η η_sph : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) (k : Qv.Q.S.κ)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hMB_collar : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (hMB_sheets_collars : ∀ (s : Bool) (l : Qv.Q.S.κ),
      Disjoint (Set.range fun u : ClosedD2 => M_B.disc.framing (u, swarmContractionOffset s))
        (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hMB_sheets_whitney : ∀ (s : Bool) (l : Qv.Q.S.κ),
      Disjoint (Set.range fun u : ClosedD2 => M_B.disc.framing (u, swarmContractionOffset s))
        (Set.range (Qv.Q.S.whitney l).core))
    (hMB_small : HasControlDiameter r (chainControlRadius η_sph 3 (by omega)) (Set.range M_B.disc.framing))
    (hChart_small : ∀ t, stage4PieceRadius_A3 η t ≤ chainControlRadius η_sph 3 (by omega) t) :
    ∃ D : SwarmGuideContractionSphere Qv k η_sph,
      (∀ u ∈ swarmContractionNeck,
        D.sphere.core u = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0))) ∧
      (∀ (s : Bool) (u : ClosedD2),
        D.sphere.core (swarmContractionCapParam s u) = M_B.disc.framing (u, swarmContractionOffset s)) ∧
      Set.range D.sphere.core = swarmRound2ExactSphereCore Qv k M_B := by
  classical
  let C := (Qv.Q.cornerChart k).chart
  have hR : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨s₀, hs₀0, hs₀1, hNeckReg⟩ := exists_r2p_neck_shrink
  -- Raw unshrunk map at fixed `η = 1 / 16`:
  let extRaw : Euc 3 × Euc 2 → M := fun p =>
    if ‖swarmXY p.1‖ ≤ 58 / 100 then M_B.disc.extMap (swarmCapArg (1 / 16) p)
    else C.scaledEmbed (a4BallClamp (swarmBlendNeckShifted (1 / 16) p))
  -- Rescaled normal fiber `v ↦ s₀ • v` so regularity holds on ALL `SphereS2 × ClosedD2`:
  let extM : Euc 3 × Euc 2 → M := fun p => extRaw (p.1, s₀ • p.2)
  have hOverlap : ∀ p : Euc 3 × Euc 2, 55 / 100 < ‖swarmXY p.1‖ → ‖swarmXY p.1‖ < 60 / 100 →
      M_B.disc.extMap (swarmCapArg (1 / 16) p) =
        C.scaledEmbed (a4BallClamp (swarmBlendNeckShifted (1 / 16) p)) := by
    intro p hlo hhi
    obtain ⟨q, hqge, hqEq⟩ := r2p_capArg_in_collar p hlo hhi
    have hball2 : swarmBlendNeckShifted (1 / 16) p ∈ Metric.closedBall (0 : Euc4) 2 := by
      rw [swarmBlendNeckShifted_eq_meridianB_of_chi_zero (1 / 16) p (by linarith), hqEq]
      exact Metric.ball_subset_closedBall (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩)
    rw [a4BallClamp_eq_self hball2, swarmBlendNeckShifted_eq_meridianB_of_chi_zero (1 / 16) p (by linarith),
      hqEq, M_B.disc.extMap_eq, hMB_collar q hqge]; rfl
  have hExtRaw_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extRaw := by
    intro p₀
    have hxy_cont : Continuous (fun p : Euc 3 × Euc 2 => ‖swarmXY p.1‖) :=
      (contDiff_swarmXY.continuous.comp continuous_fst).norm
    have hM_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ (M_B.disc.extMap ∘ swarmCapArg (1 / 16)) :=
      M_B.disc.contMDiff_extMap.comp (contDiff_swarmCapArg (1 / 16)).contMDiff
    have hChart_clamp_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (C.scaledEmbed ∘ a4BallClamp) :=
      (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.comp_contMDiff contDiff_a4BallClamp.contMDiff fun z =>
        Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 z)
    have hN_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
        (C.scaledEmbed ∘ a4BallClamp ∘ swarmBlendNeckShifted (1 / 16)) :=
      hChart_clamp_sm.comp (contDiff_swarmBlendNeckShifted (1 / 16)).contMDiff
    by_cases hlt : ‖swarmXY p₀.1‖ < 59 / 100
    · refine (hM_sm p₀).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hxy_cont continuous_const).mem_nhds hlt] with p hp
      dsimp only [extRaw, Function.comp_apply]
      split_ifs with hle
      · rfl
      · exact (hOverlap p (by linarith) (by linarith)).symm
    · refine (hN_sm p₀).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hxy_cont).mem_nhds (by linarith : 57 / 100 < ‖swarmXY p₀.1‖)] with p hp
      dsimp only [extRaw, Function.comp_apply]
      split_ifs with hle
      · exact hOverlap p (by linarith) (by linarith)
      · rfl
  have hExt_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM :=
    hExtRaw_sm.comp ((contDiff_fst (𝕜 := ℝ) (E := Euc 3) (F := Euc 2)).prodMk
      ((contDiff_const (c := s₀)).smul contDiff_snd)).contMDiff
  have hExtRaw_cap : ∀ (x : SphereS2) (v : Euc 2), 1 / 2 ≤ |x.1 2| →
      extRaw (x.1, v) = M_B.disc.extMap (swarmCapArg (1 / 16) (x.1, v)) := by
    intro x v hx
    dsimp only [extRaw]
    split_ifs with hle
    · rfl
    · have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
        have h := mem_sphere_zero_iff_norm.mp x.2; have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
      have hxy_le : ‖swarmXY x.1‖ ≤ Real.sqrt 3 / 2 := by
        have hsq : ‖swarmXY x.1‖ ^ 2 ≤ 3 / 4 := by
          rw [norm_swarmXY_sq]; have : (1 / 4 : ℝ) ≤ x.1 2 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
          linarith
        have hr : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [norm_nonneg (swarmXY x.1), Real.sqrt_nonneg 3]
      let u_val : Euc 2 := -(2 / Real.sqrt 3) • swarmXY x.1
      have hu_n : ‖u_val‖ = (2 / Real.sqrt 3) * ‖swarmXY x.1‖ := by
        dsimp only [u_val]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by norm_num) h3pos)]
      have hu_le : ‖u_val‖ ≤ 1 := by
        rw [hu_n]
        have hmul := mul_le_mul_of_nonneg_left hxy_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) h3pos.le)
        have h1 : (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) = 1 := by field_simp [h3pos.ne']
        linarith
      have hu_ge : 1 / 2 ≤ ‖u_val‖ := by
        have h3 : Real.sqrt 3 < 2 := by have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 3]
        have hgt : 58 / 100 < ‖swarmXY x.1‖ := not_le.mp hle
        rw [hu_n]; have h1 : 1 < 2 / Real.sqrt 3 := (one_lt_div h3pos).mpr h3; nlinarith
      let q : StandardHandle := (⟨u_val, mem_closedBall_zero_iff.mpr hu_le⟩,
        ⟨_, mem_closedBall_zero_iff.mpr (r2p_capArg_w_le_one (x.1 2) v)⟩)
      have hqEq : swarmCapArg (1 / 16) (x.1, v) = handleToEuc4 q := rfl
      rw [swarmBlendNeckShifted_eq_meridianB_of_abs_ge_half (1 / 16) (x.1, v) hx, hqEq]
      change C.scaledEmbed (a4BallClamp (swarmModelMeridianB.framing q)) = M_B.disc.extMap (handleToEuc4 q)
      rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩)),
        M_B.disc.extMap_eq, hMB_collar q hu_ge]
  have hExtRaw_neck : ∀ (x : SphereS2) (v : Euc 2), |x.1 2| ≤ 5 / 8 → ‖v‖ ≤ s₀ →
      swarmBlendNeckShifted (1 / 16) (x.1, v) ∈ Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1 ∧
      extRaw (x.1, v) = C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (x.1, v)) := by
    intro x v hx hv
    have hmem := (hNeckReg x v hx hv).1
    refine ⟨hmem, ?_⟩
    have hxy_gt : 3 / 4 < ‖swarmXY x.1‖ := by
      have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
        have h := mem_sphere_zero_iff_norm.mp x.2; have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
      have h2 : x.1 2 ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
      have hsq : ‖swarmXY x.1‖ ^ 2 = 1 - x.1 2 ^ 2 := by rw [norm_swarmXY_sq]; linarith
      nlinarith [norm_nonneg (swarmXY x.1)]
    dsimp only [extRaw]
    simp only [show ¬(‖swarmXY x.1‖ ≤ 58 / 100) by linarith, ↓reduceIte]
    rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall hmem.1)]
  -- Core formulas (independent of `s₀` since `s₀ • 0 = 0`!):
  have hCore_neck : ∀ u ∈ swarmContractionNeck,
      extM (u.1, 0) = C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) := fun u hu => by
    change extRaw (u.1, s₀ • 0) = _
    rw [smul_zero]
    exact (hExtRaw_neck u 0 (hu.trans (by norm_num)) (by simp [hs₀0.le])).2
  have hCore_cap : ∀ (s : Bool) (u : ClosedD2),
      extM ((swarmContractionCapParam s u).1, 0) = M_B.disc.framing (u, swarmContractionOffset s) := fun s u => by
    have hz : 1 / 2 ≤ |(swarmContractionCapParam s u).1 2| := by
      cases s
      · have h := swarmContractionCapParam_z_false u; rw [abs_of_neg (by linarith)]; linarith
      · have h := swarmContractionCapParam_z_true u; rw [abs_of_pos (by linarith)]; exact h
    change extRaw ((swarmContractionCapParam s u).1, s₀ • 0) = _
    rw [smul_zero, hExtRaw_cap _ _ hz, ← M_B.disc.extMap_eq]
    congr 1; dsimp only [swarmCapArg, handleToEuc4]; rw [swarmClamp2D_eq_self (by simp)]
    congr 1; refine Prod.ext ?_ ?_
    · ext i; fin_cases i
      · change -(2 / Real.sqrt 3) * (-(Real.sqrt 3 / 2) * (u : Euc 2) 0) = (u : Euc 2) 0; field_simp [h3pos.ne']
      · change -(2 / Real.sqrt 3) * (-(Real.sqrt 3 / 2) * (u : Euc 2) 1) = (u : Euc 2) 1; field_simp [h3pos.ne']
    · ext i; fin_cases i
      · cases s
        · have h := swarmContractionCapParam_z_false u
          simp only [WithLp.ofLp_toLp, PiLp.zero_apply, mul_zero, add_zero, swarmContractionOffset,
            Bool.false_eq_true, ↓reduceIte]
          rw [swarmThetaShort_eq_neg (by linarith)]; norm_num
        · have h := swarmContractionCapParam_z_true u
          simp only [WithLp.ofLp_toLp, PiLp.zero_apply, mul_zero, add_zero, swarmContractionOffset, ↓reduceIte]
          rw [swarmThetaShort_eq_pos (by linarith)]; norm_num
      · simp [swarmContractionOffset]
  -- Regularity on ALL `(x, v) ∈ SphereS2 × ClosedD2`:
  have hBij_all : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (x.1, v.1)) ∘
        fun z : Euc4 => extM (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    intro x v
    let scaleS0 : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (s₀ • euc4SndCLM))
    let scaleS0Inv : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (s₀⁻¹ • euc4SndCLM))
    have hsc_bij : Function.Bijective scaleS0 :=
      ⟨Function.LeftInverse.injective (g := scaleS0Inv) fun z => by
          change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
            s₀ • (euc4ToEuc2Prod z).2))).1, s₀⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4
              ((euc4ToEuc2Prod z).1, s₀ • (euc4ToEuc2Prod z).2))).2) = z
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hs₀0.ne', one_smul,
            euc2ProdToEuc4_euc4ToEuc2Prod],
       Function.RightInverse.surjective (g := scaleS0Inv) fun z => by
          change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
            s₀⁻¹ • (euc4ToEuc2Prod z).2))).1, s₀ • (euc4ToEuc2Prod (euc2ProdToEuc4
              ((euc4ToEuc2Prod z).1, s₀⁻¹ • (euc4ToEuc2Prod z).2))).2) = z
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hs₀0.ne', one_smul,
            euc2ProdToEuc4_euc4ToEuc2Prod]⟩
    set z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
    set w₀ : Euc4 := scaleS0 z₀
    have hw₀_eq : w₀ = euc2ProdToEuc4 (sphereLocalCoord4D x, s₀ • v.1) := by
      change euc2ProdToEuc4 ((euc4ToEuc2Prod z₀).1, s₀ • (euc4ToEuc2Prod z₀).2) = _
      simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsv_le : ‖s₀ • v.1‖ ≤ s₀ := by
      rw [norm_smul, Real.norm_of_nonneg hs₀0.le]
      exact mul_le_of_le_one_right hs₀0.le (mem_closedBall_zero_iff.mp v.2)
    let locRaw : Euc4 → M := fun w => extRaw (sphereLocalParam4D x (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
    have hcomp_eq : (fun z : Euc4 => extM (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) =
        locRaw ∘ scaleS0 := by
      funext z; change extRaw (sphereLocalParam4D x (euc4ToEuc2Prod z).1, s₀ • (euc4ToEuc2Prod z).2) =
        extRaw (sphereLocalParam4D x (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s₀ • (euc4ToEuc2Prod z).2))).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s₀ • (euc4ToEuc2Prod z).2))).2)
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hRaw_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (x.1, v.1)) ∘ locRaw) w₀) := by
      change Function.Bijective (fderiv ℝ (chartAt Euc4 (extRaw (x.1, s₀ • v.1)) ∘ locRaw) w₀)
      rw [hw₀_eq]
      by_cases hx : |x.1 2| ≤ 5 / 8
      · obtain ⟨hmem, hnbij⟩ := hNeckReg x (s₀ • v.1) hx hsv_le
        have hxy_gt : 3 / 4 < ‖swarmXY x.1‖ := by
          have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
            have h := mem_sphere_zero_iff_norm.mp x.2; have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
          have h2 : x.1 2 ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
          have hsq : ‖swarmXY x.1‖ ^ 2 = 1 - x.1 2 ^ 2 := by rw [norm_swarmXY_sq]; linarith
          nlinarith [norm_nonneg (swarmXY x.1)]
        let F_n : Euc4 → Euc4 := fun w =>
          swarmBlendNeckShifted (1 / 16) (sphereLocalParam4D x (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
        have hFn_cd : ContDiff ℝ ∞ F_n :=
          (contDiff_swarmBlendNeckShifted (1 / 16)).comp
            (((r2p_sphereLocalParam4D_contDiff x).comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
              (contDiff_snd.comp euc4ToEuc2Prod_contDiff))
        have hO1 : IsOpen {w : Euc4 | 58 / 100 < ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod w).1)‖} :=
          isOpen_lt continuous_const ((contDiff_swarmXY.continuous.comp
            ((r2p_sphereLocalParam4D_contDiff x).continuous.comp (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous))).norm)
        have hO2 : IsOpen (F_n ⁻¹' Metric.ball (0 : Euc4) 2) := Metric.isOpen_ball.preimage hFn_cd.continuous
        have hO := hO1.inter hO2
        have hw_in : euc2ProdToEuc4 (sphereLocalCoord4D x, s₀ • v.1) ∈
            {w : Euc4 | 58 / 100 < ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod w).1)‖} ∩ (F_n ⁻¹' Metric.ball (0 : Euc4) 2) := by
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]; linarith
          · simp only [Set.mem_preimage, F_n, euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]; exact hmem.1
        have hev : locRaw =ᶠ[𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, s₀ • v.1))] C.scaledEmbed ∘ F_n := by
          filter_upwards [hO.mem_nhds hw_in] with w ⟨h1, h2⟩
          simp only [Set.mem_ofPred_eq, Set.mem_preimage] at h1 h2
          dsimp only [locRaw, extRaw, Function.comp_apply, F_n]
          simp only [show ¬(‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod w).1)‖ ≤ 58 / 100) by linarith, ↓reduceIte]
          rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall h2)]
        have hEqPt : extRaw (x.1, s₀ • v.1) = C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (x.1, s₀ • v.1)) :=
          (hExtRaw_neck x (s₀ • v.1) hx hsv_le).2
        have hFn_pt : F_n (euc2ProdToEuc4 (sphereLocalCoord4D x, s₀ • v.1)) = swarmBlendNeckShifted (1 / 16) (x.1, s₀ • v.1) := by
          dsimp only [F_n]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
        have hEmb_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (x.1, s₀ • v.1))) ∘
            C.scaledEmbed) (swarmBlendNeckShifted (1 / 16) (x.1, s₀ • v.1))) :=
          (OpenChart4D_A4.ofSmoothChart4D C hR).regular _ (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hmem.1)
        have hEmb_diff : DifferentiableAt ℝ (chartAt Euc4 (C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (x.1, s₀ • v.1))) ∘
            C.scaledEmbed) (F_n (euc2ProdToEuc4 (sphereLocalCoord4D x, s₀ • v.1))) := by
          rw [hFn_pt]
          exact (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
              ((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.contMDiffAt
                (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hmem.1))))).differentiableAt (by simp)
        rw [hEqPt, (hev.fun_comp (chartAt Euc4 _)).fderiv_eq,
          show (chartAt Euc4 (C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (x.1, s₀ • v.1))) ∘ (C.scaledEmbed ∘ F_n)) =
            (chartAt Euc4 (C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (x.1, s₀ • v.1))) ∘ C.scaledEmbed) ∘ F_n from rfl,
          fderiv_comp _ hEmb_diff (hFn_cd.differentiable (by simp) _), hFn_pt]
        exact hEmb_bij.comp hnbij
      · push Not at hx
        have hcap_bij := r2p_capArg_bij_on_cap (by norm_num : (0 : ℝ) < 1 / 16)
          (by linarith : 1 / 2 < |x.1 2|) (hsv_le.trans hs₀1)
        let F_c : Euc4 → Euc4 := fun w =>
          swarmCapArg (1 / 16) (sphereLocalParam4D x (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
        have hFc_cd : ContDiff ℝ ∞ F_c :=
          (contDiff_swarmCapArg (1 / 16)).comp
            (((r2p_sphereLocalParam4D_contDiff x).comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
              (contDiff_snd.comp euc4ToEuc2Prod_contDiff))
        have hO : IsOpen {w : Euc4 | 1 / 2 < |(sphereLocalParam4D x (euc4ToEuc2Prod w).1) 2|} :=
          isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
            ((r2p_sphereLocalParam4D_contDiff x).continuous.comp (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous))).abs
        have hw_in : euc2ProdToEuc4 (sphereLocalCoord4D x, s₀ • v.1) ∈
            {w : Euc4 | 1 / 2 < |(sphereLocalParam4D x (euc4ToEuc2Prod w).1) 2|} := by
          simp only [Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]; linarith
        have hev : locRaw =ᶠ[𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, s₀ • v.1))] M_B.disc.extMap ∘ F_c := by
          filter_upwards [hO.mem_nhds hw_in] with w hw
          let q : SphereS2 := ⟨sphereLocalParam4D x (euc4ToEuc2Prod w).1, r2p_sphereLocalParam4D_mem x _⟩
          exact hExtRaw_cap q (euc4ToEuc2Prod w).2 (le_of_lt hw)
        have hEqPt : extRaw (x.1, s₀ • v.1) = M_B.disc.extMap (swarmCapArg (1 / 16) (x.1, s₀ • v.1)) :=
          hExtRaw_cap x (s₀ • v.1) (by linarith)
        have hFc_pt : F_c (euc2ProdToEuc4 (sphereLocalCoord4D x, s₀ • v.1)) = swarmCapArg (1 / 16) (x.1, s₀ • v.1) := by
          dsimp only [F_c]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
        have hu_le : ‖-(2 / Real.sqrt 3) • swarmXY x.1‖ ≤ 1 := by
          have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
            have h := mem_sphere_zero_iff_norm.mp x.2; have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
          have hxy_le : ‖swarmXY x.1‖ ≤ Real.sqrt 3 / 2 := by
            have hsq : ‖swarmXY x.1‖ ^ 2 ≤ 3 / 4 := by
              rw [norm_swarmXY_sq]; have : (1 / 4 : ℝ) ≤ x.1 2 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
              linarith
            have hr : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [norm_nonneg (swarmXY x.1), Real.sqrt_nonneg 3]
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by norm_num) h3pos)]
          have hmul := mul_le_mul_of_nonneg_left hxy_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) h3pos.le)
          have h1 : (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) = 1 := by field_simp [h3pos.ne']
          linarith
        let pH : StandardHandle := (⟨-(2 / Real.sqrt 3) • swarmXY x.1, mem_closedBall_zero_iff.mpr hu_le⟩,
          ⟨_, mem_closedBall_zero_iff.mpr (r2p_capArg_w_le_one (x.1 2) (s₀ • v.1))⟩)
        have hpH : swarmCapArg (1 / 16) (x.1, s₀ • v.1) = handleToEuc4 pH := rfl
        have hMB_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (M_B.disc.extMap (swarmCapArg (1 / 16) (x.1, s₀ • v.1))) ∘
            M_B.disc.extMap) (swarmCapArg (1 / 16) (x.1, s₀ • v.1))) := by
          rw [hpH]; exact M_B.bij_fderiv pH
        have hMB_diff : DifferentiableAt ℝ (chartAt Euc4 (M_B.disc.extMap (swarmCapArg (1 / 16) (x.1, s₀ • v.1))) ∘
            M_B.disc.extMap) (F_c (euc2ProdToEuc4 (sphereLocalCoord4D x, s₀ • v.1))) := by
          rw [hFc_pt]
          exact (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
              M_B.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
        rw [hEqPt, (hev.fun_comp (chartAt Euc4 _)).fderiv_eq,
          show (chartAt Euc4 (M_B.disc.extMap (swarmCapArg (1 / 16) (x.1, s₀ • v.1))) ∘ (M_B.disc.extMap ∘ F_c)) =
            (chartAt Euc4 (M_B.disc.extMap (swarmCapArg (1 / 16) (x.1, s₀ • v.1))) ∘ M_B.disc.extMap) ∘ F_c from rfl,
          fderiv_comp _ hMB_diff (hFc_cd.differentiable (by simp) _), hFc_pt]
        exact hMB_bij.comp hcap_bij
    have hRaw_diff : DifferentiableAt ℝ (chartAt Euc4 (extM (x.1, v.1)) ∘ locRaw) w₀ := by
      have hW_eq : locRaw w₀ = extM (x.1, v.1) := by
        dsimp only [locRaw]; rw [hw₀_eq, euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ locRaw w₀ :=
        hExtRaw_sm.contMDiffAt.comp w₀ (((r2p_sphereLocalParam4D_contDiff x).comp
          (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
          (contDiff_snd.comp euc4ToEuc2Prod_contDiff)).contMDiff.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 (extM (x.1, v.1))).open_source.mem_nhds
            (hW_eq ▸ mem_chart_source Euc4 (extM (x.1, v.1))))).comp w₀ hcd)).differentiableAt (by simp)
    rw [hcomp_eq, show (chartAt Euc4 (extM (x.1, v.1)) ∘ (locRaw ∘ scaleS0)) =
        (chartAt Euc4 (extM (x.1, v.1)) ∘ locRaw) ∘ scaleS0 from rfl,
      fderiv_comp z₀ hRaw_diff scaleS0.differentiableAt, scaleS0.fderiv]
    exact hRaw_bij.comp hsc_bij
  -- Local injectivity of `extM` on `SphereS2 × ClosedD2` follows directly from `hBij_all`!
  have hLocInj : ∀ p : SphereS2 × ClosedD2, ∃ U ∈ 𝓝 p,
      Set.InjOn (fun q : SphereS2 × ClosedD2 => extM (q.1.1, q.2.1)) U := by
    rintro ⟨x, v⟩
    let locF : Euc4 → Euc4 := chartAt Euc4 (extM (x.1, v.1)) ∘
      fun z : Euc4 => extM (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    set z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
    have hloc_cd : ContDiffAt ℝ ∞ locF z₀ := by
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (fun z : Euc4 => extM (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) z₀ :=
        hExt_sm.contMDiffAt.comp z₀ (((r2p_sphereLocalParam4D_contDiff x).comp
          (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
          (contDiff_snd.comp euc4ToEuc2Prod_contDiff)).contMDiff.contMDiffAt
      have hEq : extM (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1, (euc4ToEuc2Prod z₀).2) = extM (x.1, v.1) := by
        simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
      exact contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (hEq ▸ mem_chart_source Euc4 _))).comp z₀ hcd)
    let eL : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ locF z₀).toLinearMap (hBij_all x v)).toContinuousLinearEquiv
    have hfd : HasFDerivAt locF (eL : Euc4 →L[ℝ] Euc4) z₀ := (hloc_cd.differentiableAt (by simp)).hasFDerivAt
    let hLI := hloc_cd.toOpenPartialHomeomorph locF hfd (by simp)
    have hz0_src : z₀ ∈ hLI.source := hloc_cd.mem_toOpenPartialHomeomorph_source hfd (by simp)
    have hW_open : IsOpen hLI.source := hLI.open_source
    have hLI_coe : ∀ w, hLI w = locF w := fun w => congrFun (hloc_cd.toOpenPartialHomeomorph_coe hfd (by simp)) w
    let coordFn : SphereS2 × ClosedD2 → Euc4 := fun q =>
      let u : Euc 2 := if 0 ≤ x.1 2 then WithLp.toLp 2 ![q.1.1 0 / (1 + q.1.1 2), q.1.1 1 / (1 + q.1.1 2)]
        else WithLp.toLp 2 ![q.1.1 0 / (1 - q.1.1 2), -(q.1.1 1 / (1 - q.1.1 2))]
      euc2ProdToEuc4 (u, q.2.1)
    let U₀ : Set (SphereS2 × ClosedD2) :=
      {q | (if 0 ≤ x.1 2 then -(1 / 2 : ℝ) < q.1.1 2 else q.1.1 2 < 1 / 2)} ∩ coordFn ⁻¹' hLI.source
    have hU₀_mem : U₀ ∈ 𝓝 (x, v) := by
      have h1_open : IsOpen {q : SphereS2 × ClosedD2 |
          if 0 ≤ x.1 2 then -(1 / 2 : ℝ) < q.1.1 2 else q.1.1 2 < 1 / 2} := by
        have hp2 : Continuous (fun q : SphereS2 × ClosedD2 => q.1.1 2) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (continuous_subtype_val.comp continuous_fst)
        split_ifs
        · exact isOpen_lt continuous_const hp2
        · exact isOpen_lt hp2 continuous_const
      have h1_mem : (x, v) ∈ {q : SphereS2 × ClosedD2 |
          if 0 ≤ x.1 2 then -(1 / 2 : ℝ) < q.1.1 2 else q.1.1 2 < 1 / 2} := by
        dsimp only [Set.mem_ofPred_eq]; split_ifs with h <;> linarith
      have hcoord_cont : ContinuousAt coordFn (x, v) := by
        have hp (k : Fin 3) : Continuous (fun q : SphereS2 × ClosedD2 => q.1.1 k) :=
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (continuous_subtype_val.comp continuous_fst)
        refine contDiff_euc2ProdToEuc4.continuous.continuousAt.comp (ContinuousAt.prodMk ?_
          (continuous_subtype_val.comp continuous_snd).continuousAt)
        split_ifs with h
        · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp (continuousAt_pi.mpr fun i => ?_)
          fin_cases i
          · exact (hp 0).continuousAt.div (continuousAt_const.add (hp 2).continuousAt) (by change 1 + x.1 2 ≠ 0; linarith)
          · exact (hp 1).continuousAt.div (continuousAt_const.add (hp 2).continuousAt) (by change 1 + x.1 2 ≠ 0; linarith)
        · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp (continuousAt_pi.mpr fun i => ?_)
          fin_cases i
          · exact (hp 0).continuousAt.div (continuousAt_const.sub (hp 2).continuousAt) (by change 1 - x.1 2 ≠ 0; linarith)
          · exact ((hp 1).continuousAt.div (continuousAt_const.sub (hp 2).continuousAt) (by change 1 - x.1 2 ≠ 0; linarith)).neg
      have hcz0 : coordFn (x, v) = z₀ := rfl
      exact Filter.inter_mem (h1_open.mem_nhds h1_mem) (hcoord_cont.preimage_mem_nhds (hcz0.symm ▸ hW_open.mem_nhds hz0_src))
    refine ⟨U₀, hU₀_mem, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    have hparam (q : SphereS2 × ClosedD2) (hq : q ∈ U₀) :
        sphereLocalParam4D x (euc4ToEuc2Prod (coordFn q)).1 = q.1.1 := by
      dsimp only [coordFn, sphereLocalParam4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h1 := hq.1; dsimp only [Set.mem_ofPred_eq] at h1
      split_ifs at h1 ⊢ with hx2
      · exact sphereS2HemispherePlus_uPlus (by linarith)
      · exact sphereS2HemisphereMinusOriented_uMinus (by linarith)
    have hlocEq : hLI (coordFn q₁) = hLI (coordFn q₂) := by
      rw [hLI_coe, hLI_coe]
      dsimp only [locF, Function.comp_apply]
      rw [hparam q₁ hq₁, hparam q₂ hq₂]
      simp only [coordFn, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact congrArg (chartAt Euc4 (extM (x.1, v.1))) hEq
    have hcEq : coordFn q₁ = coordFn q₂ := hLI.injOn hq₁.2 hq₂.2 hlocEq
    have hvEq : q₁.2 = q₂.2 := Subtype.ext (by
      have := congrArg (fun z => (euc4ToEuc2Prod z).2) hcEq
      simpa [coordFn, euc4ToEuc2Prod_euc2ProdToEuc4] using this)
    have hqEq : q₁.1 = q₂.1 := Subtype.ext (by
      rw [← hparam q₁ hq₁, ← hparam q₂ hq₂, hcEq])
    exact Prod.ext hqEq hvEq
  -- Core is in `O := obstacleWᶜ ∩ (⋃ l, range outerCollar l)ᶜ` AND small at `η_sph`!
  have hColUnion_cl : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed outerCollarAnnulus :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hcl.isCompact
    exact Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
  let O_env : Set M := (stage3WhitneyObstacle P Qv.Q.S.F')ᶜ ∩
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap)ᶜ
  have hO_open : IsOpen O_env := Qv.Q.S.isClosed_obstacleW.isOpen_compl.inter hColUnion_cl.isOpen_compl
  have hCore_eq : Set.range (fun u : SphereS2 => extM (u.1, 0)) = swarmRound2ExactSphereCore Qv k M_B := by
    ext y; constructor
    · rintro ⟨u, rfl⟩
      have hcov : u ∈ swarmContractionNeck ∪
          Set.range (swarmContractionCapParam true) ∪ Set.range (swarmContractionCapParam false) := by
        rw [swarmContraction_param_cover]; trivial
      rcases hcov with (hN | ⟨x, rfl⟩) | ⟨x, rfl⟩
      · exact Or.inl (Or.inl ⟨u, hN, (hCore_neck u hN).symm⟩)
      · exact Or.inl (Or.inr ⟨x, (hCore_cap true x).symm⟩)
      · exact Or.inr ⟨x, (hCore_cap false x).symm⟩
    · rintro ((⟨u, hu, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩)
      · exact ⟨u, hCore_neck u hu⟩
      · exact ⟨swarmContractionCapParam true x, hCore_cap true x⟩
      · exact ⟨swarmContractionCapParam false x, hCore_cap false x⟩
  have hNeck_sub_closed : ((fun u : SphereS2 => C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0))) ''
      swarmContractionNeck) ⊆ Qv.swarmClosedTorusCarrier k := by
    rintro _ ⟨u, hu, rfl⟩
    rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
    · left; rw [hLift.body_thickening_eq k]; exact ⟨_, hB, rfl⟩
    · right; exact ⟨p, by rw [hLift.puncture_framing_eq k p, hp]⟩
  have hCore_O : (fun u : SphereS2 => extM (u.1, 0)) '' Set.univ ⊆ O_env := by
    rintro y ⟨u, -, rfl⟩
    have hy : extM (u.1, 0) ∈ swarmRound2ExactSphereCore Qv k M_B := hCore_eq ▸ ⟨u, rfl⟩
    rcases hy with (hN | ⟨x, hx⟩) | ⟨x, hx⟩
    · refine ⟨Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_clear k) (hNeck_sub_closed hN), fun hCol => ?_⟩
      rcases Set.mem_iUnion.mp hCol with ⟨l, hl⟩
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear k l) (hNeck_sub_closed hN) hl
    · refine ⟨Set.disjoint_left.mp M_B.disc.disjoint_K ⟨(x, swarmContractionOffset true), hx⟩, fun hCol => ?_⟩
      rcases Set.mem_iUnion.mp hCol with ⟨l, hl⟩
      exact Set.disjoint_left.mp (hMB_sheets_collars true l) ⟨x, hx⟩ hl
    · refine ⟨Set.disjoint_left.mp M_B.disc.disjoint_K ⟨(x, swarmContractionOffset false), hx⟩, fun hCol => ?_⟩
      rcases Set.mem_iUnion.mp hCol with ⟨l, hl⟩
      exact Set.disjoint_left.mp (hMB_sheets_collars false l) ⟨x, hx⟩ hl
  -- Shrink normal framing of `extM` once into `O_env`; entire framing already lies in `C.imgBall ∪ range M_B`!
  let S_pre : CInfFramedSphere M (∅ : Set M) := {
    framing := ⟨fun p => extM (p.1.1, p.2.1), hExt_sm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩
    disjoint_K := Set.disjoint_empty _
    locally_injective := hLocInj
    extMap := extM
    contMDiff_extMap := hExt_sm
    extMap_eq := fun _ _ => rfl }
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨s, _, _, D', hD'_fr, hD'_reg, hD'_in⟩ :=
    exists_shrink_sphere_into_open S_pre hBij_all isCompact_univ hO_open hCore_O
  have hD'_O : Set.range D'.framing ⊆ O_env := by
    rintro _ ⟨⟨q, v⟩, rfl⟩; exact hD'_in ⟨(q, v), ⟨trivial, trivial⟩, rfl⟩
  have hD'_core : ∀ u : SphereS2, D'.core u = extM (u.1, 0) := fun u => by
    change D'.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hD'_fr]; simp [S_pre]
  let S_final : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F') := {
    framing := D'.framing
    disjoint_K := Set.disjoint_left.mpr fun y hy => (hD'_O hy).1
    locally_injective := D'.locally_injective
    extMap := D'.extMap
    contMDiff_extMap := D'.contMDiff_extMap
    extMap_eq := D'.extMap_eq }
  have hSmall : HasControlDiameter r η_sph (Set.range S_final.framing) := by
    have hsub_u : Set.range S_final.framing ⊆ C.imgBall ∪ Set.range M_B.disc.framing := by
      rintro _ ⟨⟨q, v⟩, rfl⟩
      change D'.framing (q, v) ∈ _
      rw [hD'_fr]
      change extM (q.1, s • v.1) ∈ _
      let sv : ClosedD2 := ⟨s • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)]
        nlinarith [mem_closedBall_zero_iff.mp v.2]⟩
      have hssv : ‖s₀ • sv.1‖ ≤ s₀ := by
        rw [norm_smul, Real.norm_of_nonneg hs₀0.le]
        exact mul_le_of_le_one_right hs₀0.le (mem_closedBall_zero_iff.mp sv.2)
      by_cases hq2 : |q.1 2| ≤ 5 / 8
      · left
        have hN := hExtRaw_neck q (s₀ • sv.1) hq2 hssv
        change extRaw (q.1, s₀ • sv.1) ∈ C.imgBall
        rw [hN.2]
        exact C.scaledEmbed_subset_imgBall hR.le ⟨_,
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hN.1.1), rfl⟩
      · right
        push Not at hq2
        change extRaw (q.1, s₀ • sv.1) ∈ Set.range M_B.disc.framing
        rw [hExtRaw_cap q (s₀ • sv.1) (by linarith)]
        have hu_le : ‖-(2 / Real.sqrt 3) • swarmXY q.1‖ ≤ 1 := by
          have hxsq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = 1 := by
            have h := mem_sphere_zero_iff_norm.mp q.2; have hn : ‖q.1‖ ^ 2 = 1 := by rw [h, one_pow]
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
          have hxy_le : ‖swarmXY q.1‖ ≤ Real.sqrt 3 / 2 := by
            have hsq : ‖swarmXY q.1‖ ^ 2 ≤ 3 / 4 := by
              rw [norm_swarmXY_sq]; have : (1 / 4 : ℝ) ≤ q.1 2 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q.1 2)]
              linarith
            have hr : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [norm_nonneg (swarmXY q.1), Real.sqrt_nonneg 3]
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by norm_num) h3pos)]
          have hmul := mul_le_mul_of_nonneg_left hxy_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) h3pos.le)
          have h1 : (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) = 1 := by field_simp [h3pos.ne']
          linarith
        let pH : StandardHandle := (⟨-(2 / Real.sqrt 3) • swarmXY q.1, mem_closedBall_zero_iff.mpr hu_le⟩,
          ⟨_, mem_closedBall_zero_iff.mpr (r2p_capArg_w_le_one (q.1 2) (s₀ • sv.1))⟩)
        exact ⟨pH, (M_B.disc.extMap_eq pH).symm⟩
    have hMeet : (C.imgBall ∩ Set.range M_B.disc.framing).Nonempty := by
      let p : attachingRegion :=
        ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
      have hp1 : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := by
        rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num
      have hmb_sub : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
      refine ⟨M_B.disc.framing p.1, ?_, ⟨p.1, rfl⟩⟩
      rw [hMB_collar p.1 hp1]
      exact C.scaledEmbed_subset_imgBall hR.le ⟨_, hmb_sub, rfl⟩
    have hImgSmall : HasControlDiameter r (chainControlRadius η_sph 3 (by omega)) C.imgBall :=
      hasControlDiameter_mono_radius hChart_small (Qv.Q.cornerChart k).imgBall_small
    have hStar := hasControlDiameter_star_union (A := C.imgBall) (B := fun _ : Unit => Set.range M_B.disc.framing)
      hImgSmall (fun _ => hMB_small) (fun _ => hMeet)
    refine hStar.mono (hsub_u.trans ?_)
    rintro y (hy | hy)
    · exact Or.inl hy
    · exact Or.inr (mem_iUnion.mpr ⟨(), hy⟩)
  have hHit_eq : S_final.core swarmContractionHitPole = Qv.Q.q k := by
    change D'.core swarmContractionHitPole = Qv.Q.q k
    rw [hD'_core, hCore_neck swarmContractionHitPole (by simp [swarmContractionNeck, swarmContractionHitPole]),
      swarmBlendNeckShifted_hitPole (1 / 16)]
    obtain ⟨_, _, hq_eq, _⟩ := Qv.Q.body_transverse k; exact hq_eq.symm
  have hUnique_hit : ∀ (l : Qv.Q.S.κ) (x : ClosedD2) (u : SphereS2),
      (Qv.Q.S.whitney l).core x = S_final.core u →
        l = k ∧ (Qv.Q.S.whitney k).core x = Qv.Q.q k ∧ u = swarmContractionHitPole := by
    intro l x u hEq
    change (Qv.Q.S.whitney l).core x = D'.core u at hEq
    rw [hD'_core] at hEq
    have hcov : u ∈ swarmContractionNeck ∪
        Set.range (swarmContractionCapParam true) ∪ Set.range (swarmContractionCapParam false) := by
      rw [swarmContraction_param_cover]; trivial
    rcases hcov with (hN | ⟨y, rfl⟩) | ⟨y, rfl⟩
    · have hmem_cl : (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier k := by
        rw [hEq, hCore_neck u hN]; exact hNeck_sub_closed ⟨u, hN, rfl⟩
      have hlk : l = k := by
        by_contra hne
        exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear k l (Ne.symm hne))
          hmem_cl ⟨x, rfl⟩
      subst hlk
      have hQ := Qv.body_own_whitney_model l ⟨⟨x, rfl⟩, hmem_cl⟩
      rw [hEq, hCore_neck u hN] at hQ
      rcases hQ with ⟨w, ⟨hwQ, hw4⟩, hwEq⟩
      have h4 : swarmBlendNeckShifted (1 / 16) (u.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)
          (Metric.ball_subset_closedBall (hExtRaw_neck u 0 (hN.trans (by norm_num)) (by simp [hs₀0.le])).1.1)
      have hweq' : swarmBlendNeckShifted (1 / 16) (u.1, 0) = w :=
        (C.scaledEmbed_injOn hR.le) h4 hw4 hwEq.symm
      have hu_eq : u = swarmContractionHitPole :=
        (swarmBlendNeckShifted_inter_whitneyQuarter_iff (1 / 16) hN).mp (hweq'.symm ▸ hwQ)
      exact ⟨rfl, by rw [hEq, hu_eq, ← hD'_core]; exact hHit_eq, hu_eq⟩
    · rw [hCore_cap true y] at hEq
      exact False.elim (Set.disjoint_left.mp (hMB_sheets_whitney true l) ⟨y, hEq.symm⟩ ⟨x, rfl⟩)
    · rw [hCore_cap false y] at hEq
      exact False.elim (Set.disjoint_left.mp (hMB_sheets_whitney false l) ⟨y, hEq.symm⟩ ⟨x, rfl⟩)
  have hHit_trans : ∃ x : ClosedD2, (Qv.Q.S.whitney k).core x = Qv.Q.q k ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney k))
        (fun v : Euc 2 => S_final.extMap (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0))
        x.1 0 := by
    obtain ⟨x, hx_eq, _, htrans⟩ := Qv.Q.body_transverse k
    refine ⟨x, hx_eq, fun hEq_hit => ?_⟩
    have h0_ref : sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0) = swarmContractionHitPole.1 := by
      rw [sphereReflectTo_hitPole]
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, swarmContractionHitPole]
    have hCore_ext : ∀ v : Euc 2, S_final.extMap (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0) =
        extRaw (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0) := fun v => by
      let q : SphereS2 := ⟨sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v),
        sphereReflectTo_mem_sphere swarmContractionHitPole (sphereS2HemispherePlus_mem_sphere v)⟩
      change D'.extMap (q.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) = extRaw (q.1, 0)
      rw [D'.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]
      change D'.core q = extRaw (q.1, 0)
      rw [hD'_core q]; change extRaw (q.1, s₀ • 0) = extRaw (q.1, 0); rw [smul_zero]
    have hev : (fun v : Euc 2 => S_final.extMap (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) =ᶠ[𝓝 (0 : Euc 2)]
        fun v : Euc 2 => C.scaledEmbed (swarmBlendNeckShifted (1 / 16)
          (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) := by
      have hcont : Continuous (fun v : Euc 2 => (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v)) 2) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          ((contDiff_sphereReflectTo _).continuous.comp contDiff_sphereS2HemispherePlus.continuous)
      have h0 : |(sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0)) 2| < 5 / 8 := by
        rw [h0_ref]; simp [swarmContractionHitPole]
      filter_upwards [(isOpen_lt hcont.abs continuous_const).mem_nhds h0] with v hv
      rw [hCore_ext v]
      let q : SphereS2 := ⟨sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v),
        sphereReflectTo_mem_sphere swarmContractionHitPole (sphereS2HemispherePlus_mem_sphere v)⟩
      exact (hExtRaw_neck q 0 hv.le (by simp [hs₀0.le])).2
    have hbn0 : swarmBlendNeckShifted (1 / 16) (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0), 0) =
        DiffTop.cliffordParam 1 (0, 0) := by
      rw [h0_ref, swarmBlendNeckShifted_hitPole (1 / 16)]
    have hα_eq : discCoreMap4D (Qv.Q.S.whitney k) x.1 = C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) := by
      rw [hEq_hit, hev.self_of_nhds]; dsimp only; rw [hbn0]
    have hspan_cl := htrans hα_eq
    let e := chartAt Euc4 (discCoreMap4D (Qv.Q.S.whitney k) x.1)
    have hCl_range : LinearMap.range (fderiv ℝ (e ∘ fun u : Euc 2 => C.scaledEmbed (DiffTop.cliffordParam 1 (u 0, u 1))) 0).toLinearMap =
        LinearMap.range (fderiv ℝ (e ∘ fun v : Euc 2 => S_final.extMap
          (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) 0).toLinearMap := by
      rw [(hev.fun_comp e).fderiv_eq]
      have hC_cd : ContDiffAt ℝ ∞ (e ∘ C.scaledEmbed) (DiffTop.cliffordParam 1 (0, 0)) := by
        have hmem4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.ball (0 : Euc4) 4 := by
          rw [Metric.mem_ball, dist_zero_right]
          have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
          nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
        exact contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (hα_eq ▸ mem_chart_source Euc4 _))).comp _
            ((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hmem4)))
      have hC_diff := hC_cd.differentiableAt (by simp)
      have hcl_diff : DifferentiableAt ℝ (fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1)) 0 := by
        have hcd : ContDiff ℝ ∞ (fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1)) := by
          refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
          fin_cases i
          · exact contDiff_const.mul (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
          · exact contDiff_const.mul (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
          · exact contDiff_const.mul (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
          · exact contDiff_const.mul (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
        exact hcd.differentiable (by simp) 0
      have hbn_diff : DifferentiableAt ℝ (fun v : Euc 2 => swarmBlendNeckShifted (1 / 16)
          (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) 0 :=
        ((contDiff_swarmBlendNeckShifted (1 / 16)).comp
          (((contDiff_sphereReflectTo _).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const)).differentiable (by simp) 0
      have hL1 : fderiv ℝ (e ∘ fun u : Euc 2 => C.scaledEmbed (DiffTop.cliffordParam 1 (u 0, u 1))) 0 =
          (fderiv ℝ (e ∘ C.scaledEmbed) (DiffTop.cliffordParam 1 (0, 0))).comp
            (fderiv ℝ (fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1)) 0) :=
        fderiv_comp (f := fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1)) 0 hC_diff hcl_diff
      have hL2 : fderiv ℝ (e ∘ fun v : Euc 2 => C.scaledEmbed (swarmBlendNeckShifted (1 / 16)
            (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0))) 0 =
          (fderiv ℝ (e ∘ C.scaledEmbed) (DiffTop.cliffordParam 1 (0, 0))).comp
            (fderiv ℝ (fun v : Euc 2 => swarmBlendNeckShifted (1 / 16)
              (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) 0) := by
        have h := fderiv_comp (f := fun v : Euc 2 => swarmBlendNeckShifted (1 / 16)
          (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) 0 (hbn0.symm ▸ hC_diff) hbn_diff
        rwa [hbn0] at h
      rw [hL1, hL2]
      change LinearMap.range ((fderiv ℝ (e ∘ C.scaledEmbed) _).toLinearMap.comp _) =
        LinearMap.range ((fderiv ℝ (e ∘ C.scaledEmbed) _).toLinearMap.comp _)
      rw [LinearMap.range_comp, LinearMap.range_comp, swarmBlendNeckShifted_tangent_range_eq_cliffordParam (1 / 16)]
    change LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (Qv.Q.S.whitney k)) x.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ fun v : Euc 2 => S_final.extMap
        (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) 0).toLinearMap = ⊤
    rw [← hCl_range]; exact hspan_cl
  refine ⟨{
    sphere := S_final
    regular := hD'_reg
    hit_eq := hHit_eq
    unique_whitney_hit := hUnique_hit
    hit_transverse := hHit_trans
    avoids_collars := fun l => Set.disjoint_left.mpr fun y hy hCol =>
      (hD'_O hy).2 (Set.mem_iUnion.mpr ⟨l, hCol⟩)
    framing_small := hSmall },
    fun u hu => (hD'_core u).trans (hCore_neck u hu),
    fun s u => (hD'_core _).trans (hCore_cap s u),
    by
      rw [← hCore_eq]
      ext y; constructor
      · rintro ⟨u, rfl⟩; exact ⟨u, (hD'_core u).symm⟩
      · rintro ⟨u, rfl⟩; exact ⟨u, hD'_core u⟩⟩

end ExactContractionBuilder



end SwarmV5

end Poincare4DModern.Core
