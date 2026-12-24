/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamA1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA3A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Step 1 Pre-Slide Seam B2A: Continuous `s1pssB2Eval` & Compact `Z_sub_bad` Builder -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PreSlideSeamB2A

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- Explicit torus evaluation matching `Φ_sub p` on `{‖euc4SndCLM z‖ ≥ 3/4}`. -/
def s1pssB2Eval {Sel : Extra05EPunctureSelection G} (t_p lam c_tot : S2BPuncIdx Sel → ℝ)
    (p : S2BPuncIdx Sel) (z : Euc4) : M :=
  (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
    (s1pssTarg t_p lam c_tot p z)

lemma s1pssB2Eval_eq_PhiSub {Sel : Extra05EPunctureSelection G}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ} {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    (hEval : ∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
      (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) ∧
      (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))))
    (p : S2BPuncIdx Sel) {z : Euc4} (hz : (3 / 4 : ℝ) ≤ ‖euc4SndCLM z‖) :
    s1pssB2Eval t_p lam c_tot p z = Φ_sub p z := by
  have hr0 : 0 < ‖euc4SndCLM z‖ := lt_of_lt_of_le (by norm_num) hz
  let u : Euc 2 := ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z
  have hu1 : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, inv_mul_cancel₀ hr0.ne']
  have hzeq : euc2ProdToEuc4 (WithLp.toLp 2 ![z 0, z 1], ‖euc4SndCLM z‖ • u) = z := by
    have hs : ‖euc4SndCLM z‖ • u = euc4SndCLM z := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    rw [hs]; ext k; fin_cases k <;> rfl
  dsimp only [s1pssB2Eval, s1pssTarg]
  cases hB : swFinalGroupA4IsB Sel p
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := (hEval p (z 0) (z 1) ‖euc4SndCLM z‖ u hz hu1).1 hB
    rw [hzeq] at h; exact h.symm
  · simp only [↓reduceIte]
    have h := (hEval p (z 0) (z 1) ‖euc4SndCLM z‖ u hz hu1).2 hB
    rw [hzeq] at h; exact h.symm

lemma s1pssB2Eval_continuousOn_Kext1 {Sel : Extra05EPunctureSelection G}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ} (p : S2BPuncIdx Sel)
    (hDom : ∀ z ∈ s1pssKext 1,
      s1pssTarg t_p lam c_tot p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusOpenDom (swFinalGroupA4Tor Sel p).2) :
    ContinuousOn (s1pssB2Eval (Sel := Sel) t_p lam c_tot p) (s1pssKext 1) :=
  (((S1.t (swFinalGroupA4Tor Sel p).1).htor_cd (swFinalGroupA4Tor Sel p).2).continuousOn).comp
    ((s1pss_continuousOn_Targ (G := G) t_p lam c_tot p).mono fun z hz => by
      show (3 / 4 : ℝ) ≤ ‖euc4SndCLM z‖; linarith [hz.2.2.1])
    hDom

/-- Compact bad-dock preimage in `s1pssKext 1` (`1 ≤ ‖snd4 z‖ ≤ 2`) whose `s1pssB2Eval` image is excluded from `S_route p`. -/
def s1pssB2KSubBad (c₁ : ℝ) : Set Euc4 :=
  {z : Euc4 | |z 0| ≤ 1 / 8 ∧ |z 1| ≤ 11 / 16 ∧ |z 2| ≤ 45 / 32 ∧
    (1 + 1 / 32 ≤ z 2 ∨ 17 / 16 ≤ ‖euc4SndCLM z‖) ∧ ‖euc4SndCLM z‖ ≤ 2 ∧
    ¬(|z 0| < 1 / 64 ∧ |z 1 - c₁| < 1 / 128 ∧ |z 3| < 1 / 128 ∧ 1 + 1 / 64 < z 2)}

/-- Compact closed `Z_sub_bad p` avoiding `K_ch ∪ K_sp1 ∪ K_sp2` and implying `hD0_small_on_core` on ALL of `U4s`. -/
theorem s1pssB2_ZsubBad_closed_clear_and_small
    {Sel : Extra05EPunctureSelection G}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ} {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    {r_turn : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ}
    (hEval : ∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
      (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) ∧
      (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))))
    (hDom : ∀ p, ∀ z ∈ s1pssKext 1,
      s1pssTarg t_p lam c_tot p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusOpenDom (swFinalGroupA4Tor Sel p).2)
    (hInner : ∀ q i, Disjoint (closure (Φ_sub q '' swFinalGroupA4Usub))
      ((G.C i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_turn i}))
    (hSig32 : ∃ Ψ_sig₀ : S2BPuncIdx Sel → SmoothEucDiffeo 4,
      let Φ_ch₀ : S2BPuncIdx Sel → Euc4 → M := fun p => Φ_sub p ∘ (Ψ_sig₀ p).toEquiv
      (∀ p, MapsTo (Ψ_sig₀ p).toEquiv swFinalGroupA4Usub swFinalGroupA4Usub ∧
        MapsTo (Ψ_sig₀ p).toEquiv.symm swFinalGroupA4Usub swFinalGroupA4Usub) ∧
      (∀ p w, (Ψ_sig₀ p).toEquiv w 0 = w 0 ∧ (Ψ_sig₀ p).toEquiv w 2 = w 2 ∧
        |(Ψ_sig₀ p).toEquiv w 1 - w 1| ≤ 1 / 4096 ∧ |(Ψ_sig₀ p).toEquiv w 3 - w 3| ≤ 1 / 4096) ∧
      (∀ p w, (‖euc4SndCLM w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3| ∨ w 2 ≤ 1 + (1 / 32 : ℝ) / 2 ∨ 47 / 32 ≤ w 2) →
        (Ψ_sig₀ p).toEquiv w = w ∧ Φ_ch₀ p w = Φ_sub p w) ∧
      (∀ p, ∀ w ∈ swFinalGroupA4Usub, |w 0| ≤ 1 / 8 → |w 1| ≤ 21 / 32 → 1 + 1 / 32 ≤ w 2 → w 2 ≤ 45 / 32 →
        Φ_ch₀ p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core → w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0) ∧
      (∀ p, ∀ w ∈ swFinalGroupA4Usub, |w 0| ≤ 1 / 8 → |w 1| ≤ 21 / 32 → |w 2| ≤ 45 / 32 → 17 / 16 ≤ ‖euc4SndCLM w‖ →
        Φ_ch₀ p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
          w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0 ∧ 1 + 1 / 32 ≤ w 2))
    (hOuterRim : ∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), |s₁| ≤ 1 / 8 → |s₂| ≤ 11 / 16 → 1 ≤ r_v → r_v ≤ 2 → ‖u‖ = 1 →
      |r_v * u 0| ≤ 45 / 32 → (21 / 32 ≤ |s₂| ∨ 47 / 32 ≤ r_v) →
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
        (if swFinalGroupA4IsB Sel p then
          torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u)
        else
          torusThickMap (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u)) ∉
        Set.range (G.C (Sel.partner p.1 p.2).1).disc.core)
    (hOwnRay : ∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 1 / 64 ≤ |s₁| → |s₁| ≤ 1 / 8 → |s₂| ≤ 11 / 16 →
      1 ≤ r_v → r_v ≤ 2 → ‖u‖ = 1 →
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
        (if swFinalGroupA4IsB Sel p then
          torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u)
        else
          torusThickMap (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u)) ∉
        (G.C (Sel.partner p.1 p.2).1).disc.core ''
          {u' : ClosedD2 | ∃ r' ∈ Set.Ico (r_turn (Sel.partner p.1 p.2).1) 1, u'.1 = r' • rotAngle2D (t_p p) torusBaseE0}) :
    let Z_bad : S2BPuncIdx Sel → Set M := fun p =>
      s1pssB2Eval (Sel := Sel) t_p lam c_tot p '' s1pssB2KSubBad (swFinalGroupA4CenterZ1 Sel p)
    (∀ p, IsClosed (Z_bad p)) ∧
    (∀ p, Z_bad p ⊆ closure (Φ_sub p '' swFinalGroupA4Usub)) ∧
    (∀ p i, Disjoint (Z_bad p) ((G.C i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_turn i})) ∧
    (∀ p, Disjoint (Z_bad p) ((G.C (Sel.partner p.1 p.2).1).disc.core ''
      {u' : ClosedD2 | ∃ r' ∈ Set.Ico (r_turn (Sel.partner p.1 p.2).1) 1, u'.1 = r' • rotAngle2D (t_p p) torusBaseE0})) ∧
    (∀ (Ψ_sig : S2BPuncIdx Sel → SmoothEucDiffeo 4),
      (∀ p, MapsTo (Ψ_sig p).toEquiv swFinalGroupA4Usub swFinalGroupA4Usub) →
      (∀ p w, (Ψ_sig p).toEquiv w 0 = w 0 ∧ (Ψ_sig p).toEquiv w 2 = w 2 ∧
        |(Ψ_sig p).toEquiv w 1 - w 1| ≤ 1 / 4096 ∧ |(Ψ_sig p).toEquiv w 3 - w 3| ≤ 1 / 4096) →
      (∀ p w, (‖euc4SndCLM w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3| ∨ w 2 ≤ 1) → (Ψ_sig p).toEquiv w = w) →
      ∀ p, ∀ w ∈ swFinalGroupA4Usub, Φ_sub p ((Ψ_sig p).toEquiv w) ∉ Z_bad p →
        (w ∈ s1bpKShiftCore (swFinalGroupA4CenterZ1 Sel p) ∨
          (w 0 = 0 ∧ |w 2| < 43 / 32 ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖)) →
        |w 0| ≤ 3 / 64 ∧ ‖WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]‖ ≤ 3 / 64 ∧
        1 + 1 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32) := by
  intro Z_bad
  obtain ⟨Ψ_sig₀, hMaps₀, hCoord₀, hFix₀, hUniq₀, hSig17₀⟩ := hSig32
  have hK_ge1 (c₁ : ℝ) {z : Euc4} (hz : z ∈ s1pssB2KSubBad c₁) : 1 + 1 / 32 ≤ ‖euc4SndCLM z‖ := by
    rcases hz.2.2.2.1 with h2 | hs
    · have hsq := s1sg_snd_norm_sq z
      nlinarith only [h2, hsq, norm_nonneg (euc4SndCLM z), sq_nonneg (z 3)]
    · linarith
  have hK_sub_Kext1 (c₁ : ℝ) : s1pssB2KSubBad c₁ ⊆ s1pssKext 1 := fun z hz =>
    ⟨by linarith [hz.1], hz.2.1, by linarith [hK_ge1 c₁ hz], by linarith [hz.2.2.2.2.1]⟩
  have hK_cpt (c₁ : ℝ) : IsCompact (s1pssB2KSubBad c₁) := by
    have hO : IsOpen {z : Euc4 | |z 0| < 1 / 64 ∧ |z 1 - c₁| < 1 / 128 ∧ |z 3| < 1 / 128 ∧ 1 + 1 / 64 < z 2} :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
        ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.sub continuous_const).abs continuous_const).inter
          ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const).inter
            (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous)))
    have hcl : IsClosed (s1pssB2KSubBad c₁) :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
          ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
            (((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).union
                (isClosed_le continuous_const euc4SndCLM.continuous.norm)).inter
              ((isClosed_le euc4SndCLM.continuous.norm continuous_const).inter hO.isClosed_compl))))
    exact (s1pss_isCompact_Kext 1).of_isClosed_subset hcl (hK_sub_Kext1 c₁)
  have hZ_sub_cl (p : S2BPuncIdx Sel) : Z_bad p ⊆ closure (Φ_sub p '' swFinalGroupA4Usub) := by
    rintro _ ⟨z, hz, rfl⟩
    let c_n : ℕ → ℝ := fun n => 1 - (1 : ℝ) / ((n : ℝ) + 64)
    let γ : ℕ → Euc4 := fun n => c_n n • z
    have hcn_pos (n : ℕ) : (63 / 64 : ℝ) ≤ c_n n := by
      have hpos : (64 : ℝ) ≤ (n : ℝ) + 64 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 64) hpos
      dsimp only [c_n]; linarith
    have hcn_lt1 (n : ℕ) : c_n n < 1 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 64 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (0 : ℝ) < 1 / ((n : ℝ) + 64) := div_pos zero_lt_one hpos
      dsimp only [c_n]; linarith
    have hγ_t : Tendsto γ atTop (𝓝 z) := by
      have h1 : Tendsto c_n atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have h1' : Tendsto c_n atTop (𝓝 (1 : ℝ)) := by simpa using h1
      simpa [γ] using h1'.smul (tendsto_const_nhds (x := z))
    have hγ_n (n : ℕ) : ‖euc4SndCLM (γ n)‖ = c_n n * ‖euc4SndCLM z‖ := by
      dsimp only [γ]; rw [map_smul, norm_smul, Real.norm_of_nonneg (by linarith [hcn_pos n])]
    have hγ_ge1 (n : ℕ) : (1 : ℝ) ≤ ‖euc4SndCLM (γ n)‖ := by
      have hg1 := hK_ge1 (swFinalGroupA4CenterZ1 Sel p) hz
      rw [hγ_n n]; nlinarith only [hcn_pos n, hg1]
    have hγ_u (n : ℕ) : γ n ∈ swFinalGroupA4Usub := by
      have hp0 : 0 < c_n n := by linarith [hcn_pos n]
      refine ⟨?_, ?_, ?_⟩
      · change |c_n n * z 0| < 3 / 16
        rw [abs_mul, abs_of_pos hp0]; nlinarith only [hp0, hcn_lt1 n, hz.1, abs_nonneg (z 0)]
      · change |c_n n * z 1| < 11 / 16
        rw [abs_mul, abs_of_pos hp0]; nlinarith only [hp0, hcn_lt1 n, hz.2.1, abs_nonneg (z 1)]
      · rw [hγ_n n]; nlinarith only [hp0, hcn_lt1 n, hz.2.2.2.2.1, norm_nonneg (euc4SndCLM z)]
    have hγ_Kext (n : ℕ) : γ n ∈ s1pssKext 1 :=
      ⟨(hγ_u n).1.le, (hγ_u n).2.1.le, hγ_ge1 n, by linarith [(hγ_u n).2.2]⟩
    have hEv_t : Tendsto (fun n => Φ_sub p (γ n)) atTop (𝓝 (s1pssB2Eval (Sel := Sel) t_p lam c_tot p z)) := by
      have hcont := (s1pssB2Eval_continuousOn_Kext1 p (hDom p)).continuousWithinAt (hK_sub_Kext1 _ hz)
      have ht2 : Tendsto γ atTop (𝓝[s1pssKext 1] z) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hγ_t (Eventually.of_forall hγ_Kext)
      exact (hcont.tendsto.comp ht2).congr fun n => s1pssB2Eval_eq_PhiSub hEval p (by linarith [hγ_ge1 n])
    exact mem_closure_of_tendsto hEv_t (Eventually.of_forall fun n => ⟨γ n, hγ_u n, rfl⟩)
  have hZ_cl (p : S2BPuncIdx Sel) : IsClosed (Z_bad p) :=
    ((hK_cpt _).image_of_continuousOn
      ((s1pssB2Eval_continuousOn_Kext1 p (hDom p)).mono (hK_sub_Kext1 _))).isClosed
  refine ⟨hZ_cl, hZ_sub_cl, fun p i => (hInner p i).mono_left (hZ_sub_cl p), ?_, ?_⟩
  · intro p; rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hray
    have hge1 : 1 ≤ ‖euc4SndCLM z‖ := by linarith [hK_ge1 (swFinalGroupA4CenterZ1 Sel p) hz]
    have hr0 : 0 < ‖euc4SndCLM z‖ := by linarith
    let u : Euc 2 := ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z
    have hu1 : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, inv_mul_cancel₀ hr0.ne']
    have hru0 : ‖euc4SndCLM z‖ * u 0 = z 2 := by
      change ‖euc4SndCLM z‖ * (‖euc4SndCLM z‖⁻¹ * z 2) = z 2; field_simp [hr0.ne']
    by_cases hs1 : 1 / 64 ≤ |z 0|
    · exact hOwnRay p (z 0) (z 1) ‖euc4SndCLM z‖ u hs1 hz.1 hz.2.1 hge1 hz.2.2.2.2.1 hu1 hray
    · by_cases hrim : 21 / 32 ≤ |z 1| ∨ 47 / 32 ≤ ‖euc4SndCLM z‖
      · rcases hray with ⟨u', _, hu'Eq⟩
        exact hOuterRim p (z 0) (z 1) ‖euc4SndCLM z‖ u hz.1 hz.2.1 hge1 hz.2.2.2.2.1 hu1
          (by rw [hru0]; exact hz.2.2.1) hrim ⟨u', hu'Eq⟩
      · push Not at hs1 hrim
        have hzU : z ∈ swFinalGroupA4Usub := ⟨by linarith [hz.1], by linarith [hrim.1], by linarith [hrim.2]⟩
        rw [s1pssB2Eval_eq_PhiSub hEval p (by linarith)] at hray
        rcases hray with ⟨u', _, hu'Eq⟩
        have hcore : Φ_sub p z ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core := ⟨u', hu'Eq⟩
        let w : Euc4 := (Ψ_sig₀ p).toEquiv.symm z
        have hwU : w ∈ swFinalGroupA4Usub := (hMaps₀ p).2 hzU
        have hzw : (Ψ_sig₀ p).toEquiv w = z := Equiv.apply_symm_apply _ z
        have hwc0 : w 0 = z 0 := (hCoord₀ p w).1.symm.trans (by rw [hzw])
        have hwc2 : w 2 = z 2 := (hCoord₀ p w).2.1.symm.trans (by rw [hzw])
        have hwd1 : |z 1 - w 1| ≤ 1 / 4096 := by simpa [hzw] using (hCoord₀ p w).2.2.1
        have hwd3 : |z 3 - w 3| ≤ 1 / 4096 := by simpa [hzw] using (hCoord₀ p w).2.2.2
        have hw1_le : |w 1| ≤ 21 / 32 := by
          by_cases h38 : 3 / 8 ≤ |z 1|
          · have hfz : (Ψ_sig₀ p).toEquiv z = z := (hFix₀ p z (Or.inr (Or.inl h38))).1
            have hwz : w = z := (Ψ_sig₀ p).toEquiv.symm_apply_eq.mpr hfz.symm
            rw [hwz]; exact hrim.1.le
          · push Not at h38
            have := abs_add_le (w 1 - z 1) (z 1); rw [sub_add_cancel, abs_sub_comm] at this; linarith
        have hch_core : (Φ_sub p ∘ (Ψ_sig₀ p).toEquiv) w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core := by
          change Φ_sub p ((Ψ_sig₀ p).toEquiv w) ∈ _; rw [hzw]; exact hcore
        have hgood : w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0 ∧ 1 + 1 / 32 ≤ w 2 := by
          rcases hz.2.2.2.1 with h2 | hs17
          · have hU := hUniq₀ p w hwU (by rw [hwc0]; exact hz.1) hw1_le (by rw [hwc2]; exact h2)
              (by rw [hwc2]; exact (abs_le.mp hz.2.2.1).2) hch_core
            exact ⟨hU.1, hU.2, by rw [hwc2]; exact h2⟩
          · by_cases hw17 : 17 / 16 ≤ ‖euc4SndCLM w‖
            · exact hSig17₀ p w hwU (by rw [hwc0]; exact hz.1) hw1_le (by rw [hwc2]; exact hz.2.2.1) hw17 hch_core
            · have hne : (Ψ_sig₀ p).toEquiv w ≠ w := fun h => hw17 (by rw [← h, hzw]; exact hs17)
              have hnot := fun hc => hne (hFix₀ p w hc).1
              have hw3_lt : |w 3| < 1 / 32 := lt_of_not_ge fun h => hnot (Or.inr (Or.inr (Or.inl h)))
              have hw2_gt : 1 + (1 / 32 : ℝ) / 2 < w 2 := lt_of_not_ge fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
              have hz3_lt : |z 3| < 1 / 32 + 1 / 4096 := by
                have := abs_add_le (z 3 - w 3) (w 3); rw [sub_add_cancel] at this; linarith
              have hz2_ge : 1 + 1 / 32 ≤ z 2 := by
                have hsq := s1sg_snd_norm_sq z
                have hz3s : (z 3) ^ 2 ≤ (1 / 32 + 1 / 4096 : ℝ) ^ 2 := by
                  rw [← sq_abs]; nlinarith only [abs_nonneg (z 3), hz3_lt]
                nlinarith only [hsq, hz3s, hs17, hw2_gt, hwc2]
              have hU := hUniq₀ p w hwU (by rw [hwc0]; exact hz.1) hw1_le (by rw [hwc2]; exact hz2_ge)
                (by rw [hwc2]; exact (abs_le.mp hz.2.2.1).2) hch_core
              exact ⟨hU.1, hU.2, by rw [hwc2]; exact hz2_ge⟩
        apply hz.2.2.2.2.2
        exact ⟨hs1, by rw [← hgood.1]; linarith, by rw [hgood.2.1, sub_zero] at hwd3; linarith, by linarith [hgood.2.2, hwc2]⟩
  · intro Ψ_sig hMaps hCoord hFix p w hwU hnotZ hcond
    let z : Euc4 := (Ψ_sig p).toEquiv w
    have hzU : z ∈ swFinalGroupA4Usub := hMaps p hwU
    have hz0 : z 0 = w 0 := (hCoord p w).1
    have hz2 : z 2 = w 2 := (hCoord p w).2.1
    have hzd1 : |z 1 - w 1| ≤ 1 / 4096 := (hCoord p w).2.2.1
    have hzd3 : |z 3 - w 3| ≤ 1 / 4096 := (hCoord p w).2.2.2
    have hcond_z : |z 0| ≤ 1 / 8 ∧ |z 1| ≤ 11 / 16 ∧ |z 2| ≤ 45 / 32 ∧
        (1 + 1 / 32 ≤ z 2 ∨ 17 / 16 ≤ ‖euc4SndCLM z‖) ∧ ‖euc4SndCLM z‖ ≤ 2 := by
      rcases hcond with hK | ⟨hw0, hw2, hw17⟩
      · exact ⟨by rw [hz0]; exact hK.1, hzU.2.1.le, by rw [hz2, abs_of_nonneg (by linarith [hK.2.2.1])]; exact hK.2.2.2,
          Or.inl (by rw [hz2]; exact hK.2.2.1), hzU.2.2.le⟩
      · refine ⟨by rw [hz0, hw0, abs_zero]; norm_num, hzU.2.1.le, by rw [hz2]; linarith, ?_, hzU.2.2.le⟩
        by_cases h17z : 17 / 16 ≤ ‖euc4SndCLM z‖
        · exact Or.inr h17z
        · have hne : (Ψ_sig p).toEquiv w ≠ w := fun h => h17z (by change 17 / 16 ≤ ‖euc4SndCLM ((Ψ_sig p).toEquiv w)‖; rw [h]; exact hw17)
          have hw3_lt : |w 3| < 1 / 32 := lt_of_not_ge fun h => hne (hFix p w (Or.inr (Or.inr (Or.inl h))))
          have hsq := s1sg_snd_norm_sq w
          have hw3s : (w 3) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg (w 3), hw3_lt]
          by_cases hw2pos : 0 ≤ w 2
          · exact Or.inl (by rw [hz2]; nlinarith only [hsq, hw3s, hw17, hw2pos])
          · exact False.elim (hne (hFix p w (Or.inr (Or.inr (Or.inr (by linarith))))))
    have hz_ge : (3 / 4 : ℝ) ≤ ‖euc4SndCLM z‖ := by
      rcases hcond_z.2.2.2.1 with h2 | hs
      · have hsq := s1sg_snd_norm_sq z; nlinarith only [h2, hsq, norm_nonneg (euc4SndCLM z), sq_nonneg (z 3)]
      · linarith
    have hz_ok : |z 0| < 1 / 64 ∧ |z 1 - swFinalGroupA4CenterZ1 Sel p| < 1 / 128 ∧ |z 3| < 1 / 128 ∧ 1 + 1 / 64 < z 2 := by
      by_contra hbad
      exact hnotZ ⟨z, ⟨hcond_z.1, hcond_z.2.1, hcond_z.2.2.1, hcond_z.2.2.2.1, hcond_z.2.2.2.2, hbad⟩,
        s1pssB2Eval_eq_PhiSub hEval p hz_ge⟩
    have hw1_b : |w 1 - swFinalGroupA4CenterZ1 Sel p| < 1 / 128 + 1 / 4096 := by
      have htri := abs_add_le (w 1 - z 1) (z 1 - swFinalGroupA4CenterZ1 Sel p)
      rw [sub_add_sub_cancel, abs_sub_comm (w 1) (z 1)] at htri
      linarith [hz_ok.2.1, hzd1]
    have hw3_b : |w 3| < 1 / 128 + 1 / 4096 := by
      have htri := abs_add_le (w 3 - z 3) (z 3)
      rw [sub_add_cancel, abs_sub_comm (w 3) (z 3)] at htri
      linarith [hz_ok.2.2.1, hzd3]
    have hnorm13 : ‖WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]‖ ≤ 3 / 64 := by
      have hsq : ‖(WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3] : Euc 2)‖ ^ 2 =
          (w 1 - swFinalGroupA4CenterZ1 Sel p) ^ 2 + (w 3) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have ha : (w 1 - swFinalGroupA4CenterZ1 Sel p) ^ 2 ≤ (1 / 128 + 1 / 4096 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith only [abs_nonneg (w 1 - swFinalGroupA4CenterZ1 Sel p), hw1_b]
      have hb : (w 3) ^ 2 ≤ (1 / 128 + 1 / 4096 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg (w 3), hw3_b]
      nlinarith only [hsq, ha, hb, norm_nonneg (WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3] : Euc 2)]
    have hw2_lo : 1 + 1 / 32 ≤ w 2 := by
      rcases hcond with hK | ⟨_, _, hw17⟩
      · exact hK.2.2.1
      · have hsq := s1sg_snd_norm_sq w
        have hw3s : (w 3) ^ 2 ≤ (1 / 128 + 1 / 4096 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg (w 3), hw3_b]
        nlinarith only [hsq, hw3s, hw17, hz_ok.2.2.2, hz2]
    exact ⟨by rw [← hz0]; linarith [hz_ok.1], hnorm13, hw2_lo, by rw [← hz2]; exact (abs_le.mp hcond_z.2.2.1).2⟩

end PreSlideSeamB2A

#print axioms Poincare4DModern.Core.s1pssB2_ZsubBad_closed_clear_and_small

end Poincare4DModern.Core
