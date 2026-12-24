/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamA1_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Pre-Slide Seam Slice A2: Second-Squeezed Ray-Clearing Docks & Graph Data
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamA2_4D`)

Zero-`SwFinal_99B`-dependency core of `Step1PreSlideSeamA_4D`:
calls `Step1SigmaGraph4D` with `Z_extra := Z_out_env ∪ T_inner`, applies the second radial
squeeze `Ψ_sq2` calibrated to `s_ray`, weakens `W_cross / hExt / hFlankS` to `Z_out_env`,
and delivers all `Step1SigmaGraphD1_4D` guarantees + `hInner_clear` + `hRay_clear` + `hEntry_w2`
+ `#704` transition-band core avoidance.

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

section PreSlideSeamA2

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

private abbrev S1PSS2Cap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

private abbrev U4sA2 : Set Euc4 := swFinalGroupA4Usub
private abbrev Snd4A2 := euc4SndCLM
private abbrev TorA2 (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel) := swFinalGroupA4Tor Sel p
private abbrev YA2 (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel) := (Sel.partner p.1 p.2).1
private abbrev C1A2 (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel) := swFinalGroupA4CenterZ1 Sel p
private abbrev IsBA2 (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel) := swFinalGroupA4IsB Sel p
private abbrev PidxA2 (Sel : Extra05EPunctureSelection G) := S2BPuncIdx Sel

/-- Second-squeezed ray-clearing docks + `Σ_p` graph data + `hInner_clear` + `hRay_clear` +
`hEntry_w2` + `#704` transition-band core avoidance. -/
theorem s1pss_squeezed_docks_and_graphData
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1PSS2Cap R false i} {CB_ext : ∀ i, S1PSS2Cap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env : Set M} (hZ_cl : IsClosed Z_out_env)
    (hZ_tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_out_env)
    (t_p lam : PidxA2 Sel → ℝ) (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if (YA2 Sel p).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hsep : ∀ p q : PidxA2 Sel, p ≠ q → YA2 Sel p = YA2 Sel q → lam p / 4 + lam q / 4 < |t_p p - t_p q|) :
    let r_mid := fun i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => (G.r_col i + 1) / 2
    let r_turn := fun i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => (G.r_col i + r_mid i) / 2
    ∃ (W_cross : PidxA2 Sel → Set M) (c_tot : PidxA2 Sel → ℝ)
      (Φ_sub : PidxA2 Sel → Euc4 → M) (U_entry : PidxA2 Sel → Set M) (Z_flank : Set M)
      (ε_sh : PidxA2 Sel → ℝ) (g₁ g₃ : PidxA2 Sel → ℝ × ℝ → ℝ),
      (∀ p, IsOpen (W_cross p)) ∧ (∀ p, W_cross p ⊆ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p) ∧
      Pairwise (Disjoint on W_cross) ∧ LocallyFinite W_cross ∧
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) U4sA2) ∧
      (∀ p, ∀ z ∈ U4sA2, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)) ∧
      (∀ p, Set.InjOn (Φ_sub p) U4sA2) ∧ (∀ p, Φ_sub p '' U4sA2 ⊆ W_cross p) ∧
      Pairwise (Disjoint on fun p : PidxA2 Sel => Φ_sub p '' U4sA2) ∧
      LocallyFinite (fun p : PidxA2 Sel => Φ_sub p '' U4sA2) ∧
      (∀ p, ∀ z ∈ U4sA2, Φ_sub p z ∈ (S1.t (TorA2 Sel p).1).torusMap (TorA2 Sel p).2 '' modelPuncturedTorus4D ↔ ‖Snd4A2 z‖ ≤ 1) ∧
      (∀ p, ∀ z ∈ U4sA2, ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖Snd4A2 z‖ ∧ |z 3| ≤ 1 / 2)) → Φ_sub p z ∉ v6StepDKbB Qv) ∧
      (∀ p, ∀ z ∈ U4sA2, 1 < ‖Snd4A2 z‖ →
        (z 1 ≤ -(3 / 8) ∨ 69 / 200 ≤ z 1 ∨ z 2 ≤ 0 ∨ |z 3| ≤ 1 / 2 ∨ |z 2| < |z 3|) → Φ_sub p z ∉ v6StepDKbB Qv) ∧
      (∀ p, IsBA2 Sel p = false → Disjoint (Φ_sub p '' U4sA2) (v6StepDKbB Qv)) ∧
      (∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
        (IsBA2 Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
          (S1.t (TorA2 Sel p).1).torusMap (TorA2 Sel p).2 (torusThickMap
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) ∧
        (IsBA2 Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
          (S1.t (TorA2 Sel p).1).torusMap (TorA2 Sel p).2 (torusThickMap
            (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u)))) ∧
      (∀ p, IsOpen (U_entry p) ∧ U_entry p ⊆ Φ_sub p '' U4sA2) ∧
      (∀ p, (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (YA2 Sel p)).map
        ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1; rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩ ∈ U_entry p) ∧
      (∀ p, ∀ z ∈ U4sA2, 1 < ‖Snd4A2 z‖ →
        (∀ l : Qv.Q.S.κ, Φ_sub p z ∉ (S1.T l).stage.toThickened.thickening) ∧
        (Φ_sub p z ∉ Set.range (G.C (YA2 Sel p)).disc.core →
          Φ_sub p z ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env (swFinalGroupF_owner Sel (true, p)))) ∧
      (IsClosed Z_flank ∧ (∀ z, Disjoint (Set.range (G.C z).disc.core) Z_flank) ∧
        (∀ z (q : StandardHandle), G.r_col z ≤ ‖(q.1 : Euc 2)‖ → (G.C z).disc.framing q ∉ Z_flank) ∧
        (∀ p, ∀ w ∈ U4sA2, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 ≤ ‖Snd4A2 w‖ → Φ_sub p w ∈ Z_flank)) ∧
      (∀ p, ∀ w ∈ U4sA2, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 ≤ ‖Snd4A2 w‖ →
        (∀ z, Φ_sub p w ∉ Set.range (G.C z).disc.core) ∧ Φ_sub p w ∉ swFinalZeroCores G Sel ∧
        ∀ z (q : StandardHandle), G.r_col z ≤ ‖(q.1 : Euc 2)‖ → Φ_sub p w ≠ (G.C z).disc.framing q) ∧
      (∀ i : Bool × PidxA2 Sel, ∀ w ∈ U4sA2, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 < ‖Snd4A2 w‖ →
        Φ_sub i.2 w ∈ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i ∧
        Φ_sub i.2 w ∉ swFinalE1ThinDonorUnion R ∪ Z_out_env) ∧
      (∀ p (l : Qv.Q.S.κ) (sgn : Bool) (α ρ : ℝ) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hA hB),
        S1.kind (TorA2 Sel p).1 (TorA2 Sel p).2 = .parallelTorus l sgn α ρ hα hρ0 hρ hA hB →
        ∀ (θ φ : BoundaryS1) (v : Euc 2),
          (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
          ‖v‖ ≤ 1 + c_tot p →
          (S1.t (TorA2 Sel p).1).torusMap (TorA2 Sel p).2 (torusThickMap θ.1 φ.1 v) =
            (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v))) ∧
      (∀ p, 0 < ε_sh p ∧ ε_sh p ≤ 1 / 4096 ∧ ContDiff ℝ ∞ (g₁ p) ∧ ContDiff ℝ ∞ (g₃ p) ∧
        (∀ q, |g₁ p q| ≤ ε_sh p) ∧ (∀ q, |g₃ p q| ≤ ε_sh p) ∧
        (∀ (δ_lo : ℝ), 0 < δ_lo → δ_lo ≤ 1 / 32 →
          let c₁ := C1A2 Sel p
          let B_sig : Set Euc4 := {w : Euc4 | |w 0| < 5 / 32 ∧ |w 1 - c₁| < 1 / 32 ∧
            1 + δ_lo / 2 < w 2 ∧ w 2 < 47 / 32 ∧ |w 3| < 1 / 32}
          ∃ Ψ_sig : SmoothEucDiffeo 4,
            MapsTo Ψ_sig.toEquiv U4sA2 U4sA2 ∧ MapsTo Ψ_sig.toEquiv.symm U4sA2 U4sA2 ∧
            (∀ w : Euc4, Ψ_sig.toEquiv w 0 = w 0 ∧ Ψ_sig.toEquiv w 2 = w 2) ∧
            (∀ w : Euc4, w ∉ B_sig → Ψ_sig.toEquiv w = w) ∧
            (∀ w : Euc4, (‖Snd4A2 w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3| ∨ w 2 ≤ 1 + δ_lo / 2 ∨ 47 / 32 ≤ w 2) →
              Ψ_sig.toEquiv w = w) ∧
            (∀ w : Euc4, |w 0| ≤ 1 / 8 → 1 + δ_lo ≤ w 2 → w 2 ≤ 45 / 32 →
              Ψ_sig.toEquiv (WithLp.toLp 2 ![w 0, c₁, w 2, 0]) =
                WithLp.toLp 2 ![w 0, c₁ + g₁ p (w 0, w 2), w 2, g₃ p (w 0, w 2)]) ∧
            (∀ w : Euc4, |Ψ_sig.toEquiv w 1 - w 1| ≤ ε_sh p ∧ |Ψ_sig.toEquiv w 3 - w 3| ≤ ε_sh p) ∧
            (∀ w : Euc4, ‖Snd4A2 (Ψ_sig.toEquiv w)‖ ≤ 1 ↔ ‖Snd4A2 w‖ ≤ 1))) ∧
      (∀ p (w₀ w₂ : ℝ), |w₀| ≤ 5 / 32 → 1 ≤ w₂ → w₂ ≤ 47 / 32 →
        Φ_sub p (WithLp.toLp 2 ![w₀, C1A2 Sel p + g₁ p (w₀, w₂), w₂, g₃ p (w₀, w₂)]) ∈ Set.range (G.C (YA2 Sel p)).disc.core) ∧
      (∀ p, ∀ z ∈ U4sA2, |z 0| ≤ 5 / 32 → |z 1| ≤ 21 / 32 → 1 < ‖Snd4A2 z‖ →
        Φ_sub p z ∈ Set.range (G.C (YA2 Sel p)).disc.core →
          (17 / 16 - 1 / 4096 ≤ ‖Snd4A2 z‖ → 1 + 1 / 32 ≤ z 2) ∧
          (1 ≤ z 2 → z 2 ≤ 47 / 32 → z 1 = C1A2 Sel p + g₁ p (z 0, z 2) ∧ z 3 = g₃ p (z 0, z 2))) ∧
      (∀ q i, Disjoint (closure (Φ_sub q '' U4sA2)) ((G.C i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_turn i})) ∧
      (∀ p q : PidxA2 Sel, p ≠ q →
        Disjoint (closure (Φ_sub q '' U4sA2)) ((G.C (YA2 Sel p)).disc.core ''
          {u : ClosedD2 | ∃ r' ∈ Set.Ico (r_turn (YA2 Sel p)) 1, u.1 = r' • rotAngle2D (t_p p) torusBaseE0})) ∧
      (∀ p, ∃ (δ_ent : ℝ), 0 < δ_ent ∧ ∃ (hδ14 : δ_ent ≤ 1 / 4), r_turn (YA2 Sel p) < 1 - δ_ent ∧
        ∀ (r' : ℝ) (hr' : r' ∈ Set.Ico (1 - δ_ent) 1),
          ∃ w ∈ U4sA2, |w 0| < 1 / 4096 ∧ |w 1 - C1A2 Sel p| < 1 / 4096 ∧
            1 < w 2 ∧ w 2 < 1 + 1 / 32 ∧ |w 3| < 1 / 4096 ∧
            Φ_sub p w = (G.C (YA2 Sel p)).disc.core
              ⟨r' • rotAngle2D (t_p p) torusBaseE0, by
                rw [mem_closedBall_zero_iff, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one,
                  Real.norm_of_nonneg (by linarith [hδ14, hr'.1])]; exact hr'.2.le⟩) ∧
      (∀ p, ∀ z ∈ U4sA2, |z 0| ≤ 5 / 32 → 3 / 8 ≤ |z 1| → |z 1| ≤ 21 / 32 →
        1 < ‖Snd4A2 z‖ → ‖Snd4A2 z‖ ≤ 47 / 32 → Φ_sub p z ∉ Set.range (G.C (YA2 Sel p)).disc.core) ∧
      (∀ q, ∀ z ∈ s1pssKext 1, ∀ (k' : Qv.Q.S.κ) (j' : Fin (S1.C k').g),
        (⟨k', j'⟩ : Σ k, Fin (S1.C k).g) ≠ TorA2 Sel q →
        (S1.t (TorA2 Sel q).1).torusMap (TorA2 Sel q).2 (s1pssTarg t_p lam c_tot q z) ∉
          (S1.t k').torusMap j' '' modelPuncturedTorus4D) ∧
      (∀ q, ∀ z ∈ s1pssKrim 1,
        (S1.t (TorA2 Sel q).1).torusMap (TorA2 Sel q).2 (s1pssTarg t_p lam c_tot q z) ∉
          Set.range (G.C (YA2 Sel q)).disc.core) ∧
      (∀ q, ∀ z ∈ s1pssKown 1,
        (S1.t (TorA2 Sel q).1).torusMap (TorA2 Sel q).2 (s1pssTarg t_p lam c_tot q z) ∉
          (G.C (YA2 Sel q)).disc.core ''
            {u : ClosedD2 | ∃ r' ∈ Set.Ico (r_turn (YA2 Sel q)) 1, u.1 = r' • rotAngle2D (t_p q) torusBaseE0}) ∧
      (∀ q, ∀ z ∈ s1pssKext 1,
        s1pssTarg t_p lam c_tot q z ∈ (S1.t (TorA2 Sel q).1).torusOpenDom (TorA2 Sel q).2) := by
  classical
  intro r_mid r_turn
  obtain ⟨_, T_inner, U_inner, _, hT_cl, _, hT_tori, hUin⟩ := s1pss_innerThick_closed_openCover (G := G)
  have htp_weak (p) : if (YA2 Sel p).2.1.isLeft then
      -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
    else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4) := by
    have h := htp p; split_ifs at h ⊢; exact ⟨h.1, by linarith [h.2]⟩; exact h
  obtain ⟨W_cross, c₀, Φ₀, U₀, Z_flank,
    hW_open, hW_base₀, hW_pw, hW_lf, hc₀, hcd₀, hbij₀, hinj₀, hΦW₀, hpw₀, hlf₀,
    hmod₀, hwall₀, hwall5₀, hAwall₀, hform₀, hU₀, hmem₀, hExt₀, hZf, hFlankC₀, hFlankS₀, hParEq₀, _⟩ :=
    swFinal99B_step1_sigmaStraightened_docks hFull h04A (hZ_cl.union hT_cl)
      (fun k j => (hZ_tori k j).union_right (hT_tori k j)) t_p lam hlam htp_weak hsep
  have hU_open : IsOpen U4sA2 :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt Snd4A2.continuous.norm continuous_const))
  have hc1_bd (p) : |C1A2 Sel p| ≤ 57 / 200 := by unfold C1A2 swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  choose δ_r h_core hδr0 hδr_le hh_cd hh_eq hh_bdy hh_cr using fun p =>
    s1sg_cap_extMap_coreLift_and_neg_rDeriv t_p lam hlam c₀ Φ₀ hcd₀ hbij₀ hinj₀ hmod₀ hform₀ p
  choose ε_sh hεsh0 hεsh_le hShear using fun p => s1sg_graphStraightenShear (hc1_bd p)
  choose δ_col s_cap hδcol0 hδcol_lt hscap0 _ hInv using fun p =>
    s1sg_2d_graphInv_of_radialSqueeze (hδr0 p) (hεsh0 p) (h_core p) (hh_cd p) (hh_bdy p) (hh_cr p)
  choose s_cpt hscpt0 _ hCpt using fun p =>
    s1sg_compact_collar_capture t_p lam hlam htp_weak c₀ Φ₀ hcd₀ hinj₀ hmod₀ hform₀ p
      (hδcol0 p) (hδcol_lt p) (hδr_le p) (hh_eq p)
  choose s_ray Z_ray hsray0 _ hZray_cl hZray_in hZray_other hZray_rim hZray_own hZray_disj hZray_dom using fun q =>
    s1pss_rayClear_shellRadius (G := G) t_p lam hlam htp hsep c₀ Φ₀ hform₀ q
  let s_sq (p : PidxA2 Sel) : ℝ := min (min (1 / 128) (s_cap p)) (min (s_cpt p) (s_ray p))
  have hsq_pos (p) : 0 < s_sq p := lt_min (lt_min (by norm_num) (hscap0 p)) (lt_min (hscpt0 p) (hsray0 p))
  have hsq_128 (p) : s_sq p ≤ 1 / 128 := (min_le_left _ _).trans (min_le_left _ _)
  have hsq_cap (p) : s_sq p ≤ s_cap p := (min_le_left _ _).trans (min_le_right _ _)
  have hsq_cpt (p) : s_sq p ≤ s_cpt p := (min_le_right _ _).trans (min_le_left _ _)
  have hsq_ray (p) : s_sq p ≤ s_ray p := (min_le_right _ _).trans (min_le_right _ _)
  choose ρ_sh g₁ g₃ _ _ hρ_lin hρ_le1 hρ_lt2 hg1_cd hg3_cd hg1_bd hg3_bd hGraphEx hGraphUniq hCore2_ge1 using
    fun p => hInv p (hsq_pos p) (hsq_cap p)
  choose Ψ_sq hΨsq_eq hΨsq_inv using fun p => s1pss_squeeze_diffeo (ρ_sh p)
  let c_tot (p : PidxA2 Sel) : ℝ := c₀ p * s_sq p
  let Φ_sub (p : PidxA2 Sel) : Euc4 → M := Φ₀ p ∘ (Ψ_sq p).toEquiv
  let U_entry (p : PidxA2 Sel) : Set M := U₀ p ∩ Φ_sub p '' U4sA2
  have hct_bd (p) : 0 < c_tot p ∧ c_tot p ≤ 1 / 16 ∧ c_tot p ≤ c₀ p :=
    ⟨mul_pos (hc₀ p).1 (hsq_pos p), by dsimp only [c_tot]; nlinarith [(hc₀ p).1, (hc₀ p).2, hsq_128 p],
      by dsimp only [c_tot]; nlinarith [(hc₀ p).1, hsq_128 p]⟩
  have hΨsq_coord (p) (z : Euc4) : (Ψ_sq p).toEquiv z 0 = z 0 ∧ (Ψ_sq p).toEquiv z 1 = z 1 ∧
      Snd4A2 ((Ψ_sq p).toEquiv z) = (ρ_sh p).toEquiv (Snd4A2 z) :=
    ⟨by rw [hΨsq_eq p]; rfl, by rw [hΨsq_eq p]; rfl, by rw [hΨsq_eq p, s1pss_snd_prod]⟩
  have hΨsq_maps (p) : MapsTo (Ψ_sq p).toEquiv U4sA2 U4sA2 := fun z hz =>
    ⟨by rw [(hΨsq_coord p z).1]; exact hz.1, by rw [(hΨsq_coord p z).2.1]; exact hz.2.1,
     by rw [(hΨsq_coord p z).2.2]; linarith [hρ_lt2 p _ hz.2.2, hsq_128 p]⟩
  have hImg_sub (p) : Φ_sub p '' U4sA2 ⊆ Φ₀ p '' U4sA2 := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨(Ψ_sq p).toEquiv z, hΨsq_maps p hz, rfl⟩
  have hcd (p) : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) U4sA2 :=
    (hcd₀ p).comp (Ψ_sq p).contDiff_toFun.contMDiff.contMDiffOn (hΨsq_maps p)
  have hbij (p) (z : Euc4) (hz : z ∈ U4sA2) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z) :=
    s1sg_comp_diffeo_bij hU_open (hcd₀ p) (hbij₀ p) (hΨsq_maps p) hz
  have hinj (p) : Set.InjOn (Φ_sub p) U4sA2 := fun x hx y hy hxy =>
    (Ψ_sq p).toEquiv.injective (hinj₀ p (hΨsq_maps p hx) (hΨsq_maps p hy) hxy)
  have hWalls (p) := s1pss_squeeze_walls (hsq_pos p) (hsq_128 p) (hρ_lin p) (hρ_le1 p) (hΨsq_eq p) (hΨsq_maps p) (hwall₀ p) (hwall5₀ p)
  have hFlankGe1 (p) (w : Euc4) (hr1 : 1 ≤ ‖Snd4A2 w‖) : 1 ≤ ‖Snd4A2 ((Ψ_sq p).toEquiv w)‖ :=
    s1pss_squeeze_flankGe1 (hsq_pos p) (hsq_128 p) (hρ_lin p) (hρ_le1 p) (hΨsq_eq p) w hr1
  have hMod (p) (z : Euc4) (hz : z ∈ U4sA2) :
      Φ_sub p z ∈ (S1.t (TorA2 Sel p).1).torusMap (TorA2 Sel p).2 '' modelPuncturedTorus4D ↔ ‖Snd4A2 z‖ ≤ 1 := by
    change Φ₀ p ((Ψ_sq p).toEquiv z) ∈ _ ↔ _; rw [hmod₀ p _ (hΨsq_maps p hz), (hΨsq_coord p z).2.2, hρ_le1 p]
  have hGraphCap_ext (p) (z : Euc4) (hz : z ∈ U4sA2) (hz0 : |z 0| ≤ 5 / 32) (hz1 : |z 1| ≤ 21 / 32)
      (hgt1 : 1 < ‖Snd4A2 z‖) (hmem : Φ_sub p z ∈ Set.range (G.C (YA2 Sel p)).disc.core) :
      1 < z 2 ∧ (17 / 16 - 1 / 4096 ≤ ‖Snd4A2 z‖ → 1 + 1 / 32 ≤ z 2) ∧
      (1 ≤ z 2 → z 2 ≤ 47 / 32 → z 1 = C1A2 Sel p + g₁ p (z 0, z 2) ∧ z 3 = g₃ p (z 0, z 2)) := by
    have hq_ge1 : 1 ≤ ‖Snd4A2 ((Ψ_sq p).toEquiv z)‖ := hFlankGe1 p z hgt1.le
    have hq_le : ‖Snd4A2 ((Ψ_sq p).toEquiv z)‖ ≤ 1 + s_cpt p := by
      rw [(hΨsq_coord p z).2.2]; linarith [hρ_lt2 p _ hz.2.2, hsq_cpt p]
    obtain ⟨s₁, r, hs₁, hrlo, hrhi, hq_eq⟩ := hCpt p ((Ψ_sq p).toEquiv z)
      (by rw [(hΨsq_coord p z).1]; exact hz0) (by rw [(hΨsq_coord p z).2.1]; exact hz1) hq_ge1 hq_le hmem
    have hq2_ge1 := hCore2_ge1 p s₁ r hs₁ hrlo hrhi
    have hsc := s1pss_squeeze_scale (hsq_pos p) (hsq_128 p) (hρ_lin p) (hΨsq_eq p) z (by linarith)
    have hq2_eq : h_core p (WithLp.toLp 2 ![s₁, r]) 2 = ((1 + s_sq p * (‖Snd4A2 z‖ - 1)) / ‖Snd4A2 z‖) * z 2 := by
      rw [← hq_eq]; exact hsc.1
    have hα_lt1 : (1 + s_sq p * (‖Snd4A2 z‖ - 1)) / ‖Snd4A2 z‖ < 1 := by
      rw [div_lt_one (by linarith)]; nlinarith [hsq_pos p, hsq_128 p]
    have hz2_gt1 : 1 < z 2 := by nlinarith [hsc.2.2]
    refine ⟨hz2_gt1, ?_, fun h2lo h2hi => hGraphUniq p s₁ r z hs₁ hrlo hrhi (by rw [← hΨsq_eq p]; exact hq_eq) hz0 h2lo h2hi hz.2.2⟩
    intro hz_n_ge
    have hnum_le : 1 + s_sq p * (‖Snd4A2 z‖ - 1) ≤ 1 + 1 / 128 := by nlinarith [hsq_pos p, hsq_128 p, hz.2.2]
    have h1 : 1 ≤ ((1 + s_sq p * (‖Snd4A2 z‖ - 1)) / ‖Snd4A2 z‖) * z 2 := by linarith
    have h2 : ‖Snd4A2 z‖ ≤ (1 + s_sq p * (‖Snd4A2 z‖ - 1)) * z 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ ‖Snd4A2 z‖)
      have hcan : ‖Snd4A2 z‖ * ((1 + s_sq p * (‖Snd4A2 z‖ - 1)) / ‖Snd4A2 z‖ * z 2) =
          (1 + s_sq p * (‖Snd4A2 z‖ - 1)) * z 2 := by field_simp [(by linarith : ‖Snd4A2 z‖ ≠ 0)]
      linarith
    nlinarith
  refine ⟨W_cross, c_tot, Φ_sub, U_entry, Z_flank, ε_sh, g₁, g₃,
    hW_open, fun p => (hW_base₀ p).trans (s1pss_baseRoom_mono_union p), hW_pw, hW_lf, fun p => ⟨(hct_bd p).1, (hct_bd p).2.1⟩,
    hcd, hbij, hinj, fun p => (hImg_sub p).trans (hΦW₀ p),
    hpw₀.mono fun p q h => h.mono (hImg_sub p) (hImg_sub q), hlf₀.subset hImg_sub, hMod,
    fun p => (hWalls p).1, fun p => (hWalls p).2,
    fun p hA => (hAwall₀ p hA).mono_left (hImg_sub p), ?_,
    fun p => ⟨(hU₀ p).1.inter (r2b_open_image_of_local_diffeo hU_open hU_open subset_rfl (hcd p) (hbij p)), inter_subset_right⟩,
    ?_,
    fun p z hz hgt => by
      have hgt' : 1 < ‖Snd4A2 ((Ψ_sq p).toEquiv z)‖ := by
        rw [(hΨsq_coord p z).2.2]; by_contra hle; push Not at hle; rw [hρ_le1 p] at hle; linarith
      have he := hExt₀ p ((Ψ_sq p).toEquiv z) (hΨsq_maps p hz) hgt'
      exact ⟨he.1, fun hn => s1pss_ubaseExact_mono_union _ (he.2 hn)⟩,
    ⟨hZf.1, hZf.2.1, hZf.2.2.1, fun p w hw hlo hhi hr1 =>
      hZf.2.2.2 p ((Ψ_sq p).toEquiv w) (hΨsq_maps p hw) (by rw [(hΨsq_coord p w).2.1]; exact hlo)
        (by rw [(hΨsq_coord p w).2.1]; exact hhi) (hFlankGe1 p w hr1)⟩,
    fun p w hw hlo hhi hr1 =>
      hFlankC₀ p ((Ψ_sq p).toEquiv w) (hΨsq_maps p hw) (by rw [(hΨsq_coord p w).2.1]; exact hlo)
        (by rw [(hΨsq_coord p w).2.1]; exact hhi) (hFlankGe1 p w hr1),
    fun i w hw hlo hhi hgt => by
      have hgt' : 1 < ‖Snd4A2 ((Ψ_sq i.2).toEquiv w)‖ := by
        rw [(hΨsq_coord i.2 w).2.2]; by_contra hle; push Not at hle; rw [hρ_le1 i.2] at hle; linarith
      have hf := hFlankS₀ i ((Ψ_sq i.2).toEquiv w) (hΨsq_maps i.2 hw) (by rw [(hΨsq_coord i.2 w).2.1]; exact hlo)
        (by rw [(hΨsq_coord i.2 w).2.1]; exact hhi) hgt'
      exact ⟨hf.1, fun hu => hf.2 (hu.elim Or.inl (fun h => Or.inr (Or.inl h)))⟩,
    fun p l sgn α ρ hα hρ0 hρ hA hB hk θ φ v hq hv =>
      hParEq₀ p l sgn α ρ hα hρ0 hρ hA hB hk θ φ v hq (hv.trans (by linarith [(hct_bd p).2.2])),
    fun p => ⟨hεsh0 p, hεsh_le p, hg1_cd p, hg3_cd p, hg1_bd p, hg3_bd p, fun δ_lo hδ0 hδ_hi => by
      obtain ⟨Ψ_sig, _, hm, hsm, h02, hfx, hdj, hst, hsh, hmd⟩ :=
        hShear p (g₁ p) (g₃ p) (hg1_cd p) (hg3_cd p) (hg1_bd p) (hg3_bd p) hδ0 hδ_hi
      exact ⟨Ψ_sig, hm, hsm, h02, hfx, hdj, hst, hsh, hmd⟩⟩,
    ?_, fun p z hz hz0 hz1 hgt1 hmem => (hGraphCap_ext p z hz hz0 hz1 hgt1 hmem).2,
    ?_, ?_,
    fun p => s1pss_entryBox_of_coreLift t_p lam Φ₀ p (hδr0 p) (hsq_pos p) (hsq_128 p)
      (h_core p) (hh_cd p) (hh_eq p) (hh_bdy p) (hh_cr p) (ρ_sh p) (Ψ_sq p)
      (hρ_lin p) (hρ_le1 p) (hΨsq_eq p),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro p s₁ s₂ r_v u hr hu
    have hΨe : (Ψ_sq p).toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], (1 + s_sq p * (r_v - 1)) • u) := by
      rw [hΨsq_eq p, s1pss_fst_prod, s1pss_snd_prod, hρ_lin p r_v u hr hu]
    have hf := hform₀ p s₁ s₂ (1 + s_sq p * (r_v - 1)) u (by nlinarith [hsq_pos p, hsq_128 p]) hu
    constructor <;> intro hS
    · change Φ₀ p ((Ψ_sq p).toEquiv _) = _; rw [hΨe, hf.1 hS]; congr 3; congr 1; dsimp only [c_tot]; ring
    · change Φ₀ p ((Ψ_sq p).toEquiv _) = _; rw [hΨe, hf.2 hS]; congr 3; congr 1; dsimp only [c_tot]; ring
  · intro p; refine ⟨hmem₀ p, ?_⟩
    let q0 : Euc4 := WithLp.toLp 2 ![0, swFinalGroupA4CenterZ1 Sel p, 1, 0]
    have hq0_u : q0 ∈ U4sA2 := by
      refine ⟨by change |(0 : ℝ)| < 3 / 16; norm_num, by change |swFinalGroupA4CenterZ1 Sel p| < 11 / 16; linarith [hc1_bd p], ?_⟩
      have hsq := s1sg_snd_norm_sq q0; change ‖Snd4A2 q0‖ ^ 2 = (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 at hsq
      nlinarith [norm_nonneg (Snd4A2 q0)]
    have hq0_fix : (Ψ_sq p).toEquiv q0 = q0 := by
      rw [hΨsq_eq p]; have h1 : Snd4A2 q0 = (1 : ℝ) • torusBaseE0 := by rw [one_smul]; ext i; fin_cases i <;> rfl
      rw [h1, hρ_lin p 1 torusBaseE0 (by norm_num) norm_torusBaseE0]; simp only [sub_self, mul_zero, add_zero, one_smul]; ext k; fin_cases k <;> rfl
    let qa0 : attachingRegion :=
      ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1; rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
    have hq0_eq : Φ₀ p q0 = (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (YA2 Sel p)).map qa0 := by
      have hh := (hh_eq p 0 1 (by norm_num) (by simp [hδr0 p])).2
      rw [hh_bdy p 0 (by norm_num)] at hh; rw [hh]; simp only [mul_zero, rotAngle2D_zero, one_smul]
      exact ((G.C (YA2 Sel p)).disc.extMap_eq qa0.1).trans ((G.C (YA2 Sel p)).disc.agrees_boundary qa0)
    exact ⟨q0, hq0_u, by change Φ₀ p ((Ψ_sq p).toEquiv q0) = _; rw [hq0_fix, hq0_eq]⟩
  · intro p w₀ w₂ hw0 hlo hhi
    obtain ⟨s₁, r, hs₁, hrlo, hrhi, hge⟩ := hGraphEx p w₀ w₂ hw0 hlo hhi
    have hq_eq : (Ψ_sq p).toEquiv (WithLp.toLp 2 ![w₀, swFinalGroupA4CenterZ1 Sel p + g₁ p (w₀, w₂), w₂, g₃ p (w₀, w₂)]) =
        h_core p (WithLp.toLp 2 ![s₁, r]) := by
      rw [← hge, ← hΨsq_inv p, (Ψ_sq p).toEquiv.apply_symm_apply]
    have hhr := hh_eq p s₁ r (by linarith) (abs_lt.mpr ⟨by linarith [hδcol_lt p], by linarith [hδcol0 p, hδcol_lt p]⟩)
    let u_c : ClosedD2 := ⟨r • rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0, mul_one,
        Real.norm_of_nonneg (by linarith [hδcol_lt p, hδr_le p])]; exact hrhi⟩
    exact ⟨u_c, by
      change (G.C (YA2 Sel p)).disc.core u_c = Φ₀ p ((Ψ_sq p).toEquiv _)
      rw [hq_eq, hhr.2]; exact ((G.C (YA2 Sel p)).disc.extMap_eq (u_c, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
  · intro q i
    have hsub_compl : Φ_sub q '' U4sA2 ⊆ (U_inner i)ᶜ := by
      intro x hx hxU
      exact (hW_base₀ q (hΦW₀ q (hImg_sub q hx))).2 (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ((hUin i).2.1 hxU))))))
    have hcl_sub : closure (Φ_sub q '' U4sA2) ⊆ (U_inner i)ᶜ :=
      closure_minimal hsub_compl (hUin i).1.isClosed_compl
    exact Set.disjoint_left.mpr fun x hxC hxCore => hcl_sub hxC ((hUin i).2.2 hxCore)
  · intro p q hpq
    let A_cl : Set M := (S1.T (TorA2 Sel q).1).stage.toThickened.thickening ∪ Z_ray q
    have hAcl_cl : IsClosed A_cl :=
      (S1.T (TorA2 Sel q).1).stage.toThickened.isCompact_thickening.isClosed.union (hZray_cl q)
    have hsub_Acl : Φ_sub q '' U4sA2 ⊆ A_cl := by
      rintro _ ⟨z, hz, rfl⟩
      by_cases h1 : ‖Snd4A2 z‖ ≤ 1
      · left; rw [S1.stage1_thickening_eq]
        exact Or.inr (Set.mem_iUnion.mpr ⟨(TorA2 Sel q).2, (hMod q z hz).mpr h1⟩)
      · push Not at h1
        right; apply hZray_in q ((Ψ_sq q).toEquiv z) (hΨsq_maps q hz) (hFlankGe1 q z h1.le)
        rw [(hΨsq_coord q z).2.2]; linarith [hρ_lt2 q _ hz.2.2, hsq_ray q]
    have hcl_sub : closure (Φ_sub q '' U4sA2) ⊆ A_cl := closure_minimal hsub_Acl hAcl_cl
    have hdisj : Disjoint A_cl ((G.C (YA2 Sel p)).disc.core ''
        {u : ClosedD2 | ∃ r' ∈ Set.Ico (r_turn (YA2 Sel p)) 1, u.1 = r' • rotAngle2D (t_p p) torusBaseE0}) := by
      rw [Set.disjoint_left]; rintro x hxA ⟨u, ⟨r', hr', hu⟩, huEq⟩
      rcases hxA with hxT | hxZ
      · have hrt0 : 0 ≤ r_turn (YA2 Sel p) := by dsimp only [r_turn, r_mid]; linarith [(G.hr_col (YA2 Sel p)).1]
        have hopen : u.1 ∈ OpenD2 := by
          rw [OpenD2, Metric.mem_ball, dist_zero_right, hu, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one,
            Real.norm_of_nonneg (hrt0.trans hr'.1)]; exact hr'.2
        exact G.open_disj (YA2 Sel p) u hopen
          (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨(TorA2 Sel q).1, huEq.symm ▸ hxT⟩)))
      · exact Set.disjoint_left.mp (hZray_disj q p hpq) hxZ ⟨u, ⟨r', hr', hu⟩, huEq⟩
    exact hdisj.mono_left hcl_sub
  · intro p z hz hz0 hz1_lo hz1_hi hgt1 hle47 hmem
    obtain ⟨hz2_gt1, _, huniq⟩ := hGraphCap_ext p z hz hz0 hz1_hi hgt1 hmem
    have hz2_le : z 2 ≤ 47 / 32 := by
      have hsq := s1sg_snd_norm_sq z; nlinarith [sq_nonneg (z 3), norm_nonneg (Snd4A2 z)]
    have hz1_eq := (huniq hz2_gt1.le hz2_le).1
    have htri := abs_add_le (C1A2 Sel p) (g₁ p (z 0, z 2))
    rw [← hz1_eq] at htri; linarith [hc1_bd p, hg1_bd p (z 0, z 2), hεsh_le p]
  · intro q z hzK k' j' hne
    obtain ⟨z', hz'K, _, _, hEq⟩ := s1pss_targ_resqueeze t_p lam c₀ c_tot q (hsq_pos q) (hsq_ray q) rfl hzK
    rw [hEq]; exact hZray_other q z' hz'K k' j' hne
  · intro q z hzR
    obtain ⟨z', _, hz'R, _, hEq⟩ := s1pss_targ_resqueeze t_p lam c₀ c_tot q (hsq_pos q) (hsq_ray q) rfl hzR.1
    rw [hEq]; exact hZray_rim q z' (hz'R hzR)
  · intro q z hzO
    obtain ⟨z', _, _, hz'O, hEq⟩ := s1pss_targ_resqueeze t_p lam c₀ c_tot q (hsq_pos q) (hsq_ray q) rfl hzO.1
    rw [hEq]; exact hZray_own q z' (hz'O hzO)
  · intro q z hzK
    obtain ⟨z', hz'K, _, _, hEq⟩ := s1pss_targ_resqueeze t_p lam c₀ c_tot q (hsq_pos q) (hsq_ray q) rfl hzK
    rw [hEq]; exact hZray_dom q z' hz'K

end PreSlideSeamA2

#print axioms Poincare4DModern.Core.s1pss_squeezed_docks_and_graphData

end Poincare4DModern.Core
