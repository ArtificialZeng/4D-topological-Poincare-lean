/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5B1_BPartnerCrossingPack4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0B5B0: `τ_u` 2D Affine-Isometry Reflection Helper for B-Partner Wall Patches
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5B0_TauReflHelper4D`)

Transfers `SwFinalA0B5BCrossingSpec` cleanly across the crossing-sign reflection
`u_loc ↦ ((if τ then -1 else 1) * u_loc 0, u_loc 1)` (`#683`/`#685`) without touching `GroupA0B5B1`.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section TauReflHelper

/-- Linear 2D `x`-reflection isometry `u ↦ ((if τ then -1 else 1) * u 0, u 1)`. -/
def swA0B5BRefl2CLM (τ : Bool) : Euc 2 →L[ℝ] Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      match i with
      | ⟨0, _⟩ => (if τ then (-1 : ℝ) else 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      | ⟨1, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

lemma swA0B5BRefl2CLM_apply0 (τ : Bool) (u : Euc 2) :
    swA0B5BRefl2CLM τ u 0 = (if τ then (-1 : ℝ) else 1) * u 0 := by
  cases τ <;> simp [swA0B5BRefl2CLM]

lemma swA0B5BRefl2CLM_apply1 (τ : Bool) (u : Euc 2) :
    swA0B5BRefl2CLM τ u 1 = u 1 := by
  simp [swA0B5BRefl2CLM]

lemma swA0B5BRefl2CLM_invol (τ : Bool) (u : Euc 2) :
    swA0B5BRefl2CLM τ (swA0B5BRefl2CLM τ u) = u := by
  ext i; fin_cases i
  · simp [swA0B5BRefl2CLM_apply0]; cases τ <;> norm_num
  · simp [swA0B5BRefl2CLM_apply1]

lemma swA0B5BRefl2CLM_norm (τ : Bool) (u : Euc 2) :
    ‖swA0B5BRefl2CLM τ u‖ = ‖u‖ := by
  have hsq : ‖swA0B5BRefl2CLM τ u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [swA0B5BRefl2CLM_apply0, swA0B5BRefl2CLM_apply1, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (swA0B5BRefl2CLM τ u), norm_nonneg u]

lemma swA0B5BRefl2CLM_bij (τ : Bool) : Function.Bijective (swA0B5BRefl2CLM τ) :=
  ⟨Function.LeftInverse.injective (swA0B5BRefl2CLM_invol τ),
   Function.RightInverse.surjective (swA0B5BRefl2CLM_invol τ)⟩

/-- Affine 2D isometry centered at `p_u`: `u ↦ p_u + swA0B5BRefl2CLM τ (u - p_u)`. -/
def swA0B5BAffRefl (τ : Bool) (p_u u : Euc 2) : Euc 2 :=
  p_u + swA0B5BRefl2CLM τ (u - p_u)

lemma swA0B5BAffRefl_invol (τ : Bool) (p_u u : Euc 2) :
    swA0B5BAffRefl τ p_u (swA0B5BAffRefl τ p_u u) = u := by
  simp [swA0B5BAffRefl, swA0B5BRefl2CLM_invol]

lemma swA0B5BAffRefl_self (τ : Bool) (p_u : Euc 2) : swA0B5BAffRefl τ p_u p_u = p_u := by
  simp [swA0B5BAffRefl]

lemma swA0B5BAffRefl_sub_norm (τ : Bool) (p_u u v : Euc 2) :
    ‖swA0B5BAffRefl τ p_u u - swA0B5BAffRefl τ p_u v‖ = ‖u - v‖ := by
  have h : swA0B5BAffRefl τ p_u u - swA0B5BAffRefl τ p_u v = swA0B5BRefl2CLM τ (u - v) := by
    simp only [swA0B5BAffRefl, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
  rw [h, swA0B5BRefl2CLM_norm]

lemma swA0B5BAffRefl_contDiff (τ : Bool) (p_u : Euc 2) :
    ContDiff ℝ ∞ (swA0B5BAffRefl τ p_u) :=
  contDiff_const.add ((swA0B5BRefl2CLM τ).contDiff.comp (contDiff_id.sub contDiff_const))

lemma swA0B5BAffRefl_fderiv (τ : Bool) (p_u u : Euc 2) :
    fderiv ℝ (swA0B5BAffRefl τ p_u) u = swA0B5BRefl2CLM τ := by
  have h1 : HasFDerivAt (fun x : Euc 2 => x - p_u) (ContinuousLinearMap.id ℝ (Euc 2)) u :=
    (hasFDerivAt_id u).sub_const p_u
  have h2 : HasFDerivAt (swA0B5BAffRefl τ p_u) ((swA0B5BRefl2CLM τ).comp (ContinuousLinearMap.id ℝ (Euc 2))) u :=
    ((swA0B5BRefl2CLM τ).hasFDerivAt.comp u h1).const_add p_u
  simpa using h2.fderiv

lemma swA0B5BAffRefl_convex_preimage {τ : Bool} {p_u : Euc 2} {S : Set (Euc 2)} (hS : Convex ℝ S) :
    Convex ℝ (swA0B5BAffRefl τ p_u ⁻¹' S) := by
  intro x hx y hy a b ha hb hab
  change swA0B5BAffRefl τ p_u (a • x + b • y) ∈ S
  have haff : swA0B5BAffRefl τ p_u (a • x + b • y) =
      a • swA0B5BAffRefl τ p_u x + b • swA0B5BAffRefl τ p_u y := by
    have h1 : a • x + b • y - p_u = a • (x - p_u) + b • (y - p_u) := by
      rw [smul_sub, smul_sub]; ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show a = 1 - b by linarith]; ring
    simp only [swA0B5BAffRefl, h1, map_add, map_smul, smul_add]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show a = 1 - b by linarith]; ring
  rw [haff]; exact hS hx hy ha hb hab

/-- Reflects every patch center and coordinate function in `SwFinalA0CWallPatchData` by `swA0B5BAffRefl τ p_u`. -/
def swA0B5BReflectPatchData {κ : Type} (τ : Bool) (p_u : Euc 2)
    (D : SwFinalA0CWallPatchData κ) : SwFinalA0CWallPatchData κ where
  m := D.m
  w i := swA0B5BAffRefl τ p_u (D.w i)
  r_bad := D.r_bad
  R_mid := D.R_mid
  R_out := D.R_out
  R_bad := D.R_bad
  l_of := D.l_of
  θ_of := D.θ_of
  θ₀_of := D.θ₀_of
  e_of := D.e_of
  ε_n := D.ε_n
  r_n := D.r_n
  ru_of i u' := D.ru_of i (swA0B5BAffRefl τ p_u u')
  ww_of i u' := D.ww_of i (swA0B5BAffRefl τ p_u u')
  g₀_of i u' := D.g₀_of i (swA0B5BAffRefl τ p_u u')
  g₁_of i u' := D.g₁_of i (swA0B5BAffRefl τ p_u u')

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- `τ_u`-aware Stage-2 pushed cap hypotheses consumed by `SwFinal_GroupA0B5B`. -/
structure SwFinalA0B5BStage2HypTau (Sel : Extra05EPunctureSelection G)
    (k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (τ_u : S2BPuncIdx Sel → Bool)
    (c_tot t_p lam u₁_star R_s ε_y : S2BPuncIdx Sel → ℝ)
    (D_cap : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (h_y : S2BPuncIdx Sel → ℝ → ℝ) (Φ_push : S2BPuncIdx Sel → SmoothDiffeo4D M)
    (Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M) : Prop where
  hΦch_inj : ∀ p, Set.InjOn (Φ_ch p) swFinalGroupA4Usub
  hΦch_eq : ∀ p, ∀ w ∈ swFinalGroupA4Usub, (‖euc4SndCLM w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3|) → Φ_ch p w = Φ_sub p w
  hΦch_4reg : ∀ p, ∀ w ∈ swFinalGroupA4Usub, 1 < ‖euc4SndCLM w‖ →
    (3 / 8 ≤ |w 1| ∨ w 2 ≤ 0 ∨ |w 3| ≤ 1 / 2 ∨ |w 2| < |w 3|) → Φ_ch p w ∉ v6StepDKbB Qv
  hΦsub_A : ∀ p, swFinalGroupA4IsB Sel p = false → Disjoint (Φ_sub p '' swFinalGroupA4Usub) (v6StepDKbB Qv)
  hΦsub_B : ∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 → swFinalGroupA4IsB Sel p = true →
    Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
        (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
        (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
        ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))
  hPar_eq : ∀ p, swFinalGroupA4IsB Sel p = true →
    match S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 with
    | .localFill .. => True
    | .parallelTorus l sgn α ρ _ _ _ _ _ =>
        ∀ (θ φ : BoundaryS1) (v : Euc 2),
          (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
          ‖v‖ ≤ 1 + c_tot p →
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap θ.1 φ.1 v) =
            (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v))
  hDcap_out : ∀ x (u' : ClosedD2), ‖u'.1‖ < 1 →
    (∀ i : Fin (swFinalGroupF_n Sel x), k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
    (D_cap x).disc.core u' ∉ v6StepDKbB Qv
  hDcap_germ : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u_loc : Euc 2), ‖u_loc‖ < 3 / 80 →
    let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
    let s_u : ℝ := if τ_u p then -1 else 1
    (D_cap x).disc.extMap (euc2ProdToEuc4 ((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, 0)) =
      Φ_push p (Φ_ch p (WithLp.toLp 2 ![0, swFinalGroupA4CenterZ1 Sel p + s_u * u_loc 0, 5 / 4, u_loc 1]))
  hPush : ∀ p,
    let c₁ := swFinalGroupA4CenterZ1 Sel p
    let ρ_s : ℝ := 1 / 4096
    let cP : Euc 2 := WithLp.toLp 2 ![(9 / 2) * ρ_s, 0]
    let cM : Euc 2 := WithLp.toLp 2 ![-(9 / 2) * ρ_s, 0]
    (∀ y, h_y p (-y) = -h_y p y) ∧
    (∀ y ∈ Icc (1 / 128 - R_s p) (1 / 128 + R_s p), h_y p y = u₁_star p + ε_y p * (y - 1 / 128)) ∧
    (∀ y ∈ Ioo (1 / 256) (3 / 256), h_y p y ∈ Ioo (1 / 256) (3 / 256)) ∧
    (∀ (s₁ z₂ : ℝ) (u_loc : Euc 2), 19 / 16 ≤ z₂ → 1 / 64 ≤ ‖u_loc‖ →
      WithLp.toLp 2 ![s₁, c₁ + u_loc 0, z₂, u_loc 1] ∈ swFinalGroupA4Usub →
      Φ_push p (Φ_ch p (WithLp.toLp 2 ![s₁, c₁ + u_loc 0, z₂, u_loc 1])) =
        Φ_ch p (WithLp.toLp 2 ![s₁, c₁ + u_loc 0, z₂, u_loc 1])) ∧
    (∀ (s₁ : ℝ) (u_loc : Euc 2), |s₁| ≤ 1 / 16 → ‖u_loc‖ ≤ 1 / 64 →
      (17 / 16) * ρ_s ≤ ‖u_loc - cP‖ → (17 / 16) * ρ_s ≤ ‖u_loc - cM‖ →
      ∃ w ∈ swFinalGroupA4Usub, Φ_push p (Φ_ch p (WithLp.toLp 2 ![s₁, c₁ + u_loc 0, 5 / 4, u_loc 1])) = Φ_ch p w ∧
        (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧
        ((3 / 8 ≤ |w 1| ∨ w 2 ≤ 0 ∨ |w 3| ≤ 1 / 2 ∨ |w 2| < |w 3|) ∨
          (|u_loc 0| < 9 * ρ_s * (3 / 8) ∧ |u_loc 1| ∈ Ioo (1 / 256) (3 / 256) ∧
            swA0B4Z2Drop (h_y p (u_loc 1)) ∈ Ioo (147 / 128) (148 / 128) ∧
            w = WithLp.toLp 2 ![s₁, u_loc 0 / (9 * ρ_s), swA0B4Z2Drop (h_y p (u_loc 1)),
              h_y p (u_loc 1) / swA0B4DFade (swA0B4Z2Drop (h_y p (u_loc 1)))] ∧
            1 / 2 < |w 3| ∧ |w 3| ≤ w 2))) ∧
    (∀ (s₁ : ℝ) (u_loc : Euc 2), |s₁| ≤ 1 / 16 → |u_loc 0| ≤ 9 * ρ_s * (5 / 8) →
      |u_loc 1| ∈ Ioo (1 / 256) (3 / 256) →
      swA0B4Z2Drop (h_y p (u_loc 1)) ∈ Icc (147 / 128) (149 / 128) →
      |h_y p (u_loc 1)| ≤ (5 / 4) * swA0B4DFade (swA0B4Z2Drop (h_y p (u_loc 1))) →
      Φ_push p (Φ_ch p (WithLp.toLp 2 ![s₁, c₁ + u_loc 0, 5 / 4, u_loc 1])) =
        Φ_ch p (WithLp.toLp 2 ![s₁, u_loc 0 / (9 * ρ_s), swA0B4Z2Drop (h_y p (u_loc 1)),
          h_y p (u_loc 1) / swA0B4DFade (swA0B4Z2Drop (h_y p (u_loc 1)))]))

/-- Transfers every geometric & regularity field of `SwFinalA0B5BCrossingSpec` across `swA0B5BReflectPatchData`. -/
lemma swFinalGroupA0B5B0_reflect_geom {Sel : Extra05EPunctureSelection G}
    {c_tot t_p kOf : S2BPuncIdx Sel → ℝ} {p : S2BPuncIdx Sel} {us rs ey : ℝ}
    {D2 : SwFinalA0CWallPatchData Qv.Q.S.κ}
    (pk : SwFinalA0B5BCrossingSpec (Qv := Qv) (S1 := S1) (sep := sep) (G := G) Sel c_tot t_p kOf p us rs ey D2)
    (τ : Bool) (hB : swFinalGroupA4IsB Sel p = true) :
    let Dr := swA0B5BReflectPatchData τ p.2.1.1 D2
    (∀ i, 0 < Dr.r_bad i ∧ Dr.r_bad i < Dr.R_mid i ∧ Dr.R_mid i < Dr.R_out i ∧ Dr.R_out i < Dr.R_bad i) ∧
    (∀ i, ‖Dr.w i - p.2.1.1‖ + Dr.R_bad i < kOf p * (1 / 64)) ∧
    (Pairwise fun i₁ i₂ : Fin Dr.m => Dr.R_bad i₁ + Dr.R_bad i₂ < ‖Dr.w i₁ - Dr.w i₂‖) ∧
    (∀ i (c_pm : Euc 2), c_pm 1 = 0 →
      Dr.R_bad i + kOf p * ((1 + 1 / 512) * (17 / 16) * swFinalA0C4RhoS) < ‖Dr.w i - (p.2.1.1 + kOf p • c_pm)‖) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun u' : Euc 2 => (WithLp.toLp 2 ![Dr.ru_of i u', Dr.ww_of i u'] : Euc 2)) (Metric.ball (Dr.w i) (Dr.R_out i))) ∧
    (∀ i, ∀ u' ∈ Metric.ball (Dr.w i) (Dr.R_out i),
      Function.Bijective (fderiv ℝ (fun u' : Euc 2 => (WithLp.toLp 2 ![Dr.ru_of i u', Dr.ww_of i u'] : Euc 2)) u')) ∧
    (∀ i, Set.InjOn (fun u' : Euc 2 => (WithLp.toLp 2 ![Dr.ru_of i u', Dr.ww_of i u'] : Euc 2)) (Metric.ball (Dr.w i) (Dr.R_out i))) ∧
    (∀ i, ContDiffOn ℝ ∞ (Dr.g₀_of i) (Metric.ball (Dr.w i) (Dr.R_out i))) ∧
    (∀ i, ContDiffOn ℝ ∞ (Dr.g₁_of i) (Metric.ball (Dr.w i) (Dr.R_out i))) ∧
    (∀ i, ∀ u' ∈ Metric.ball (Dr.w i) (Dr.R_out i),
      0 < Dr.ru_of i u' ∧ Dr.ru_of i u' < 3 / 2 ∧ |Dr.ww_of i u'| < 2 ∧
      |Dr.g₀_of i u'| + Dr.ε_n i * Dr.r_n i < 3 / 2 ∧ |Dr.g₁_of i u'| + Dr.ε_n i * Dr.r_n i < 3 / 2) ∧
    (∀ i, ∀ u' ∈ Metric.closedBall (Dr.w i) (Dr.r_bad i),
      ‖(WithLp.toLp 2 ![Dr.g₀_of i u', Dr.g₁_of i u'] : Euc 2)‖ + Dr.ε_n i ≤ 1) ∧
    (∀ i : Fin Dr.m, Convex ℝ
      {u' : Euc 2 | u' ∈ closedBall (Dr.w i) (Dr.r_bad i) ∧ Dr.ru_of i u' = 1 ∧ Dr.ww_of i u' ^ 2 + Real.sin (Dr.θ_of i) ^ 2 ≤ 1}) := by
  intro Dr
  let T : Euc 2 → Euc 2 := swA0B5BAffRefl τ p.2.1.1
  have hT_ball (i : Fin D2.m) (R : ℝ) : MapsTo T (Metric.ball (Dr.w i) R) (Metric.ball (D2.w i) R) := by
    intro u' hu'; rw [Metric.mem_ball, dist_eq_norm] at hu' ⊢
    have h := swA0B5BAffRefl_sub_norm τ p.2.1.1 u' (Dr.w i)
    dsimp only [T] at ⊢; rw [show swA0B5BAffRefl τ p.2.1.1 (Dr.w i) = D2.w i from swA0B5BAffRefl_invol τ p.2.1.1 (D2.w i)] at h
    rwa [h]
  have hT_cball (i : Fin D2.m) (R : ℝ) {u' : Euc 2} (hu' : u' ∈ Metric.closedBall (Dr.w i) R) :
      T u' ∈ Metric.closedBall (D2.w i) R := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu' ⊢
    have h := swA0B5BAffRefl_sub_norm τ p.2.1.1 u' (Dr.w i)
    dsimp only [T] at ⊢; rw [show swA0B5BAffRefl τ p.2.1.1 (Dr.w i) = D2.w i from swA0B5BAffRefl_invol τ p.2.1.1 (D2.w i)] at h
    rwa [h]
  refine ⟨pk.hr_ord hB,
    fun i => by
      have h := swA0B5BAffRefl_sub_norm τ p.2.1.1 (D2.w i) p.2.1.1
      rw [swA0B5BAffRefl_self] at h; change ‖swA0B5BAffRefl τ p.2.1.1 (D2.w i) - p.2.1.1‖ + _ < _
      rw [h]; exact pk.hw_in_k hB i,
    fun i₁ i₂ hne => by
      change D2.R_bad i₁ + D2.R_bad i₂ < ‖swA0B5BAffRefl τ p.2.1.1 (D2.w i₁) - swA0B5BAffRefl τ p.2.1.1 (D2.w i₂)‖
      rw [swA0B5BAffRefl_sub_norm]; exact pk.hw_disj hB hne,
    fun i c_pm hc1 => by
      have h1 : p.2.1.1 + kOf p • c_pm = T (p.2.1.1 + kOf p • swA0B5BRefl2CLM τ c_pm) := by
        simp [T, swA0B5BAffRefl, map_smul, swA0B5BRefl2CLM_invol]
      change D2.R_bad i + _ < ‖T (D2.w i) - (p.2.1.1 + kOf p • c_pm)‖
      rw [h1, swA0B5BAffRefl_sub_norm]
      exact pk.hw_col hB i (swA0B5BRefl2CLM τ c_pm) (by rw [swA0B5BRefl2CLM_apply1]; exact hc1),
    fun i => (pk.hΦ2_cd hB i).comp (swA0B5BAffRefl_contDiff τ p.2.1.1).contDiffOn (hT_ball i _),
    fun i u' hu' => by
      let f : Euc 2 → Euc 2 := fun v => WithLp.toLp 2 ![D2.ru_of i v, D2.ww_of i v]
      have hDf : DifferentiableAt ℝ f (T u') :=
        ((pk.hΦ2_cd hB i).contDiffAt (Metric.isOpen_ball.mem_nhds (hT_ball i _ hu'))).differentiableAt (by simp)
      have hDT : DifferentiableAt ℝ T u' := (swA0B5BAffRefl_contDiff τ p.2.1.1).differentiable (by simp) u'
      change Function.Bijective (fderiv ℝ (f ∘ T) u')
      rw [fderiv_comp u' hDf hDT, swA0B5BAffRefl_fderiv]
      exact (pk.hΦ2_bij hB i (T u') (hT_ball i _ hu')).comp (swA0B5BRefl2CLM_bij τ),
    fun i u₁ hu₁ u₂ hu₂ hEq => by
      have hT := pk.hΦ2_inj hB i (hT_ball i _ hu₁) (hT_ball i _ hu₂) hEq
      have hTT : swA0B5BAffRefl τ p.2.1.1 (swA0B5BAffRefl τ p.2.1.1 u₁) =
          swA0B5BAffRefl τ p.2.1.1 (swA0B5BAffRefl τ p.2.1.1 u₂) := congrArg T hT
      rwa [swA0B5BAffRefl_invol, swA0B5BAffRefl_invol] at hTT,
    fun i => (pk.hg₀_cd hB i).comp (swA0B5BAffRefl_contDiff τ p.2.1.1).contDiffOn (hT_ball i _),
    fun i => (pk.hg₁_cd hB i).comp (swA0B5BAffRefl_contDiff τ p.2.1.1).contDiffOn (hT_ball i _),
    fun i u' hu' => pk.hbox hB i (T u') (hT_ball i _ hu'),
    fun i u' hu' => pk.hg_norm hB i (T u') (hT_cball i _ hu'),
    fun i => by
      have hEq : {u' : Euc 2 | u' ∈ closedBall (Dr.w i) (Dr.r_bad i) ∧ Dr.ru_of i u' = 1 ∧
            Dr.ww_of i u' ^ 2 + Real.sin (Dr.θ_of i) ^ 2 ≤ 1} =
          T ⁻¹' {v : Euc 2 | v ∈ closedBall (D2.w i) (D2.r_bad i) ∧ D2.ru_of i v = 1 ∧
            D2.ww_of i v ^ 2 + Real.sin (D2.θ_of i) ^ 2 ≤ 1} := by
        ext u'; simp only [mem_ofPred_eq, mem_preimage, Dr, swA0B5BReflectPatchData, Metric.mem_closedBall, dist_eq_norm]
        have hn : ‖T u' - D2.w i‖ = ‖u' - T (D2.w i)‖ := by
          have h := swA0B5BAffRefl_sub_norm τ p.2.1.1 u' (swA0B5BAffRefl τ p.2.1.1 (D2.w i))
          rwa [swA0B5BAffRefl_invol] at h
        rw [hn]
      rw [hEq]; exact swA0B5BAffRefl_convex_preimage (pk.hBad_conv hB i)⟩

end TauReflHelper

#print axioms Poincare4DModern.Core.swFinalGroupA0B5B0_reflect_geom
