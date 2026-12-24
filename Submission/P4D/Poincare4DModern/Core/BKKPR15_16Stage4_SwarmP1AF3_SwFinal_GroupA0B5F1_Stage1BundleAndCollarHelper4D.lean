/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5F0_CollarClearHelper4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0B5F1: `SwFinalA0B5Stage1Bundle` (`τ_u`-Aware) & Pre-BackSwap Rim Evaluator -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Stage1BundleAndRimHelper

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

private abbrev A0B5F1Cap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- Bundled `τ_u`-aware Stage-1 pushed cap + sigma-straightened dock contract. -/
structure SwFinalA0B5Stage1Bundle
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, A0B5F1Cap R false i} {CB_ext : ∀ i, A0B5F1Cap R true i}
    (Z_out_env : Set M)
    (R_src : SwFinalGroupFPosIdx Sel → ℝ)
    (a k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (t_p lam c_tot : S2BPuncIdx Sel → ℝ)
    (W_cross : S2BPuncIdx Sel → Set M) (Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M)
    (Z_flank : Set M)
    (D_1 : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (τ_u σ_n : S2BPuncIdx Sel → Bool) (scale_1 : S2BPuncIdx Sel → ℝ) : Prop where
  hR : ∀ x, 0 < R_src x ∧ R_src x < G.r_col x.1 ∧ R_src x < 1
  ha0 : ∀ x i, 0 < a x i
  ha_R : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x
  ha_sep : ∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
    Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a x i))
      (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a x j))
  hk_bd : ∀ x i, 0 < k_exp x i ∧ k_exp x i ≤ 1 ∧ k_exp x i * (3 / 80 : ℝ) < a x i / 2
  hscale1_bd : ∀ p, 0 < scale_1 p ∧ scale_1 p ≤ 1 / 8192
  hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4
  hct : ∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16
  htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
      -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(11 / 16)
    else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)
  hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
    (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 → lam p / 4 + lam q / 4 < |t_p p - t_p q|
  hZout_tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
    Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_out_env
  hW_base : ∀ p, W_cross p ⊆ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p
  hΦW : ∀ p, Φ_sub p '' swFinalGroupA4Usub ⊆ W_cross p
  hcd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub
  hbij : ∀ p, ∀ z ∈ swFinalGroupA4Usub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)
  hinj : ∀ p, Set.InjOn (Φ_sub p) swFinalGroupA4Usub
  hpw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub)
  hlf : LocallyFinite (fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub)
  hMod : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
    Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔
      ‖euc4SndCLM z‖ ≤ 1
  hWall : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
    ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) → Φ_sub p z ∉ v6StepDKbB Qv
  hAwall : ∀ p, swFinalGroupA4IsB Sel p = false → Disjoint (Φ_sub p '' swFinalGroupA4Usub) (v6StepDKbB Qv)
  hEval : ∀ p (s₁ s₂ r_v : ℝ) (u_d : Euc 2), 3 / 4 ≤ r_v → ‖u_d‖ = 1 →
    (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
        (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u_d))) ∧
    (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
        (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
        ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u_d)))
  hExt : ∀ p, ∀ z ∈ swFinalGroupA4Usub, 1 < ‖euc4SndCLM z‖ →
    (∀ l : Qv.Q.S.κ, Φ_sub p z ∉ (S1.T l).stage.toThickened.thickening) ∧
    (Φ_sub p z ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
      Φ_sub p z ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env (swFinalGroupF_owner Sel (true, p)))
  hRampClear : ∀ p, ∀ z ∈ swFinalGroupA4Usub, |z 0| ≤ 5 / 32 → 3 / 8 ≤ |z 1| → |z 1| ≤ 21 / 32 →
    1 < ‖euc4SndCLM z‖ → ‖euc4SndCLM z‖ ≤ 47 / 32 → Φ_sub p z ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core
  hStrip_otherTor : ∀ q (s₁ s₂ r : ℝ) (u : Euc 2), |s₁| ≤ 3 / 16 → 3 / 8 ≤ |s₂| → |s₂| ≤ 5 / 8 →
    1 ≤ r → r ≤ 17 / 16 → ‖u‖ = 1 → ∀ (k' : Qv.Q.S.κ) (j' : Fin (S1.C k').g),
    (⟨k', j'⟩ : Σ k, Fin (S1.C k).g) ≠ swFinalGroupA4Tor Sel q →
    swA0B5F1StripPt S1 Sel t_p lam c_tot q s₁ s₂ r u ∉ (S1.t k').torusMap j' '' modelPuncturedTorus4D
  hZf : IsClosed Z_flank ∧ (∀ z, Disjoint (Set.range (G.C z).disc.core) Z_flank) ∧
    (∀ z (q : StandardHandle), G.r_col z ≤ ‖(q.1 : Euc 2)‖ → (G.C z).disc.framing q ∉ Z_flank) ∧
    (∀ p, ∀ w ∈ swFinalGroupA4Usub, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 ≤ ‖euc4SndCLM w‖ → Φ_sub p w ∈ Z_flank)
  hFlankC : ∀ p, ∀ w ∈ swFinalGroupA4Usub, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 ≤ ‖euc4SndCLM w‖ →
    (∀ z, Φ_sub p w ∉ Set.range (G.C z).disc.core) ∧ Φ_sub p w ∉ swFinalZeroCores G Sel ∧
    ∀ z (q : StandardHandle), G.r_col z ≤ ‖(q.1 : Euc 2)‖ → Φ_sub p w ≠ (G.C z).disc.framing q
  hFlankS : ∀ i : Bool × S2BPuncIdx Sel, ∀ w ∈ swFinalGroupA4Usub, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 < ‖euc4SndCLM w‖ →
    Φ_sub i.2 w ∈ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i ∧
    Φ_sub i.2 w ∉ swFinalE1ThinDonorUnion R ∪ Z_out_env
  hParEq : ∀ p (l : Qv.Q.S.κ) (sgn : Bool) (α ρ : ℝ) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hA hB),
    S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 = .parallelTorus l sgn α ρ hα hρ0 hρ hA hB →
    ∀ (θ φ : BoundaryS1) (v : Euc 2),
      (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
      ‖v‖ ≤ 1 + c_tot p →
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap θ.1 φ.1 v) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v))
  hΦch_cd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_ch p) swFinalGroupA4Usub
  hΦch_bij : ∀ p, ∀ z ∈ swFinalGroupA4Usub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch p z) ∘ Φ_ch p) z)
  hΦch_inj : ∀ p, Set.InjOn (Φ_ch p) swFinalGroupA4Usub
  hΦch_img : ∀ p, Φ_ch p '' swFinalGroupA4Usub = Φ_sub p '' swFinalGroupA4Usub
  hΦch_cleanK : ∀ p, Disjoint (Φ_ch p '' swFinalGroupA4Usub) (stage3WhitneyObstacle P Qv.Q.S.F')
  hΦch_eq : ∀ p, ∀ w ∈ swFinalGroupA4Usub, (‖euc4SndCLM w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3|) → Φ_ch p w = Φ_sub p w
  hΦch_wall5 : ∀ p, ∀ z ∈ swFinalGroupA4Usub, 1 < ‖euc4SndCLM z‖ →
    (z 1 ≤ -(3 / 8) ∨ 69 / 200 ≤ z 1 ∨ z 2 ≤ 0 ∨ |z 3| ≤ 1 / 2 ∨ |z 2| < |z 3|) → Φ_ch p z ∉ v6StepDKbB Qv
  hΦch_ext : ∀ p, ∀ z ∈ swFinalGroupA4Usub, 1 < ‖euc4SndCLM z‖ →
    (∀ l : Qv.Q.S.κ, Φ_ch p z ∉ (S1.T l).stage.toThickened.thickening) ∧
    (Φ_ch p z ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
      Φ_ch p z ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env (swFinalGroupF_owner Sel (true, p)))
  hΦch_sig17 : ∀ p, ∀ w ∈ swFinalGroupA4Usub, |w 0| ≤ 1 / 8 → |w 1| ≤ 21 / 32 → |w 2| ≤ 45 / 32 →
    17 / 16 ≤ ‖euc4SndCLM w‖ → Φ_ch p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
    w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0 ∧ 1 + 1 / 32 ≤ w 2
  hBdy_ch : ∀ p, ∀ w ∈ swFinalGroupA4Usub,
    Φ_ch p w ∈ Set.range (extra05E_sub25_parBdry p.1).map → |w 1| ≤ 3 / 8 ∧ ‖euc4SndCLM w‖ ≤ 1
  hD1_fr_col : ∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ →
    (D_1 x).disc.framing p_h = (G.C x.1).disc.framing p_h
  hD1_germ : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u_loc : Euc 2) (v : ClosedD2), ‖u_loc‖ ≤ 3 / 80 →
    let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
    let s_u : ℝ := if τ_u p then -1 else 1
    let s_sig : ℝ := if σ_n p then 1 else -1
    (D_1 x).disc.extMap (euc2ProdToEuc4 ((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, v.1)) =
      Φ_ch p (WithLp.toLp 2 ![scale_1 p * v.1 0,
        swFinalGroupA4CenterZ1 Sel p + s_u * u_loc 0,
        5 / 4 - s_sig * ((1 / 512 : ℝ) * scale_1 p) * v.1 1, u_loc 1])
  hD1_inj_out : ∀ x, Set.InjOn (D_1 x).disc.core
    {u' : ClosedD2 | ∀ i : Fin (swFinalGroupF_n Sel x),
      k_exp x i * (1 / 64 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖}
  hD1_out_clear_v6 : ∀ x (u' : ClosedD2), ‖u'.1‖ < 1 →
    (∀ i : Fin (swFinalGroupF_n Sel x), k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
    (D_1 x).disc.core u' ∉ v6StepDKbB Qv
  hD1_out_in_Ubase : ∀ x (u' : ClosedD2),
    (∀ i : Fin (swFinalGroupF_n Sel x), k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
    ‖u'.1‖ ≤ G.r_col x.1 →
    (D_1 x).disc.core u' ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env x
  hD1_out_S1 : ∀ x (u' : ClosedD2),
    (∀ i : Fin (swFinalGroupF_n Sel x), k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
    ‖u'.1‖ ≤ G.r_col x.1 →
    (D_1 x).disc.core u' ∉ (S1.T x.1.1).stage.toThickened.thickening
  hD1_out_Zstrip : ∀ x (u' : ClosedD2),
    (∀ i : Fin (swFinalGroupF_n Sel x), k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
    ‖u'.1‖ ≤ G.r_col x.1 →
    (D_1 x).disc.core u' ∉ Z_flank ∩ (⋃ p, Φ_ch p '' {w ∈ swFinalGroupA4Usub | 17 / 16 < ‖euc4SndCLM w‖})ᶜ
  hD1_out_pw : Pairwise fun x₁ x₂ : SwFinalGroupFPosIdx Sel =>
    Disjoint ((D_1 x₁).disc.core '' {u' : ClosedD2 |
        (∀ i, k_exp x₁ i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x₁ i).1.1‖) ∧ ‖u'.1‖ ≤ G.r_col x₁.1})
      ((D_1 x₂).disc.core '' {u' : ClosedD2 |
        (∀ i, k_exp x₂ i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x₂ i).1.1‖) ∧ ‖u'.1‖ ≤ G.r_col x₂.1})
  hD1_out_disj_otherCore : ∀ x₁ x₂ : SwFinalGroupFPosIdx Sel, x₁ ≠ x₂ →
    Disjoint ((D_1 x₁).disc.core '' {u' : ClosedD2 |
        (∀ i, k_exp x₁ i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x₁ i).1.1‖) ∧ ‖u'.1‖ ≤ G.r_col x₁.1})
      ((G.C x₂.1).disc.core '' {v : ClosedD2 | v ∉ Sel.P x₂.1} ∪ Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x₂.1).map)
  hD1_out_disj_otherDock : ∀ x₁ x₂ : SwFinalGroupFPosIdx Sel, x₁ ≠ x₂ →
    ∀ (i₂ : Fin (swFinalGroupF_n Sel x₂)),
    Disjoint ((D_1 x₁).disc.core '' {u' : ClosedD2 |
        (∀ i, k_exp x₁ i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x₁ i).1.1‖) ∧ ‖u'.1‖ ≤ G.r_col x₁.1})
      (Φ_ch ⟨x₂.1, swFinalGroupF_puncEquiv Sel x₂ i₂⟩ '' swFinalGroupA4Usub)
  hCol_ubaseObs : ∀ x : SwFinalGroupFPosIdx Sel,
    let Z_obs : Set M := swBBPush06ParBranchP1Obs sep x.1 ∪ swFinalZeroCores G Sel ∪
      swFinalTopAll CA_ext CB_ext ∪ swFinalE1ThinDonorUnion R
    IsClosed Z_obs ∧
    Disjoint Z_obs (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x.1).map) ∧
    (∀ u' : ClosedD2, G.r_col x.1 ≤ ‖u'.1‖ → (G.C x.1).disc.core u' ∉ Z_obs)
  hCol_pw : Pairwise fun x₁ x₂ : SwFinalGroupFPosIdx Sel =>
    Disjoint ((G.C x₁.1).disc.framing '' {p_h : StandardHandle | G.r_col x₁.1 ≤ ‖p_h.1.1‖})
      ((G.C x₂.1).disc.framing '' {p_h : StandardHandle | G.r_col x₂.1 ≤ ‖p_h.1.1‖})

/-- Exact `τ_u`-aware pre-backSwap `#235` rim formula evaluator. -/
lemma swA0B5F_rim_eval_of_germ
    {Sel : Extra05EPunctureSelection G}
    {k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    {Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M} {Φ_push : S2BPuncIdx Sel → SmoothDiffeo4D M}
    {D_cap : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {τ_u σ_n : S2BPuncIdx Sel → Bool} {scale : S2BPuncIdx Sel → ℝ}
    (hscale_bd : ∀ p, 0 < scale p ∧ scale p ≤ 1 / 8192)
    (hΦch_eq : ∀ p, ∀ w ∈ swFinalGroupA4Usub, (‖euc4SndCLM w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3|) → Φ_ch p w = Φ_sub p w)
    (hPush_pos : ∀ p (u : Euc 2) (s₁ dv : ℝ), ‖u - WithLp.toLp 2 ![(9 / 2 : ℝ) * (1 / 4096), 0]‖ ≤ (1 + 1 / 512) * (17 / 16) * (1 / 4096) →
      |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
      Φ_push p (Φ_ch p (WithLp.toLp 2 ![s₁, swFinalGroupA4CenterZ1 Sel p + u 0, 5 / 4 + dv, u 1])) =
        Φ_ch p (WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, (u 0 - (9 / 2) * (1 / 4096)) / (1 / 4096), u 1 / (1 / 4096)]))
    (hPush_neg : ∀ p (u : Euc 2) (s₁ dv : ℝ), ‖u - WithLp.toLp 2 ![-(9 / 2 : ℝ) * (1 / 4096), 0]‖ ≤ (1 + 1 / 512) * (17 / 16) * (1 / 4096) →
      |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
      Φ_push p (Φ_ch p (WithLp.toLp 2 ![s₁, swFinalGroupA4CenterZ1 Sel p + u 0, 5 / 4 + dv, u 1])) =
        Φ_ch p (WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -((u 0 + (9 / 2) * (1 / 4096)) / (1 / 4096)), u 1 / (1 / 4096)]))
    (hGerm : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u_loc : Euc 2) (v : ClosedD2), ‖u_loc‖ < 3 / 80 →
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      let s_u : ℝ := if τ_u p then -1 else 1; let s_sig : ℝ := if σ_n p then 1 else -1
      (D_cap x).disc.extMap (euc2ProdToEuc4 ((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, v.1)) =
        Φ_push p (Φ_ch p (WithLp.toLp 2 ![scale p * v.1 0, swFinalGroupA4CenterZ1 Sel p + s_u * u_loc 0,
          5 / 4 - s_sig * ((1 / 512 : ℝ) * scale p) * v.1 1, u_loc 1])))
    (x : SwFinalGroupFPosIdx Sel) (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion) :
    let sl := swFinalGroupF_slot Sel x j; let s_sig : ℝ := if σ_n sl.2 then 1 else -1
    let δ_r : ℝ := (1 / 512 : ℝ) * (scale sl.2 / 9)
    (D_cap x).disc.extMap (euc2ProdToEuc4 (swFinalGroupA3_germCenter Sel k_exp x j + swFinalGroupA3_germRadius Sel k_exp x j • q.1.1.1, q.1.2.1)) =
      Φ_sub sl.2 (WithLp.toLp 2 ![scale sl.2 * q.1.2.1 0,
        if xor sl.1 (τ_u sl.2) then (1 / 2 : ℝ) + s_sig * δ_r * q.1.2.1 1 else -(1 / 2) - s_sig * δ_r * q.1.2.1 1,
        if sl.1 then (17 / 16 : ℝ) * q.1.1.1 0 else -((17 / 16 : ℝ) * q.1.1.1 0), (17 / 16 : ℝ) * q.1.1.1 1]) := by
  intro sl s_sig δ_r; let i := swFinalGroupF_parent Sel x j; let b := swFinalGroupF_isPos Sel x j
  have hqn : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  let u_raw : Euc 2 := swFinalGroupA3_flankOffset b + ((17 / 16 : ℝ) * (1 / 4096)) • q.1.1.1
  let u_loc : Euc 2 := swA0B5BRefl2CLM (τ_u sl.2) u_raw
  have hrep : swFinalGroupA3_germCenter Sel k_exp x j + swFinalGroupA3_germRadius Sel k_exp x j • q.1.1.1 =
      (swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_raw := by
    dsimp only [swFinalGroupA3_germCenter, swFinalGroupA3_germRadius, u_raw]; rw [smul_add, smul_smul, add_assoc]
  have hdu : ‖u_raw - swFinalGroupA3_flankOffset b‖ = (17 / 16 : ℝ) * (1 / 4096) := by
    dsimp only [u_raw]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num), hqn, mul_one]
  have hraw_lt : ‖u_raw‖ < 3 / 80 := by
    have hfn : ‖swFinalGroupA3_flankOffset b‖ = (9 / 2 : ℝ) * (1 / 4096) := by
      have hsq : ‖swFinalGroupA3_flankOffset b‖ ^ 2 = ((9 / 2 : ℝ) * (1 / 4096)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; unfold swFinalGroupA3_flankOffset; cases b <;> simp
      nlinarith [norm_nonneg (swFinalGroupA3_flankOffset b)]
    have htri := norm_add_le (u_raw - swFinalGroupA3_flankOffset b) (swFinalGroupA3_flankOffset b)
    rw [sub_add_cancel] at htri; linarith
  rw [hrep, hGerm x i u_raw q.1.2 hraw_lt]
  let s₁ := scale sl.2 * q.1.2.1 0; let dv := -(s_sig * ((1 / 512 : ℝ) * scale sl.2) * q.1.2.1 1)
  have hv0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
  have hv1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
  have hs1_bd : |s₁| ≤ 1 / 16 := by dsimp only [s₁]; rw [abs_mul, abs_of_pos (hscale_bd sl.2).1]; nlinarith [(hscale_bd sl.2).2, abs_nonneg (q.1.2.1 0)]
  have hdv_bd : |dv| ≤ 1 / 8192 := by
    dsimp only [dv]; rw [abs_neg, abs_mul, abs_mul, abs_of_pos (mul_pos (by norm_num) (hscale_bd sl.2).1)]
    have hss : |s_sig| = 1 := by dsimp only [s_sig]; split_ifs <;> norm_num
    rw [hss, one_mul]; nlinarith [(hscale_bd sl.2).1, (hscale_bd sl.2).2, abs_nonneg (q.1.2.1 1)]
  have hqsq : (q.1.1.1 0) ^ 2 + (q.1.1.1 1) ^ 2 = 1 := by
    have := congrArg (· ^ 2) hqn; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this; simpa [Real.norm_eq_abs, sq_abs] using this
  have hin_eq : WithLp.toLp 2 ![scale sl.2 * q.1.2.1 0, swFinalGroupA4CenterZ1 Sel sl.2 + (if τ_u sl.2 then (-1 : ℝ) else 1) * u_raw 0,
      5 / 4 - s_sig * ((1 / 512 : ℝ) * scale sl.2) * q.1.2.1 1, u_raw 1] =
      WithLp.toLp 2 ![s₁, swFinalGroupA4CenterZ1 Sel sl.2 + u_loc 0, 5 / 4 + dv, u_loc 1] := by
    ext k; fin_cases k <;> simp [s₁, dv, u_loc, swA0B5BRefl2CLM_apply0, swA0B5BRefl2CLM_apply1]; ring
  have hdu_loc : ‖u_loc - swFinalGroupA3_flankOffset (xor b (τ_u sl.2))‖ = (17 / 16 : ℝ) * (1 / 4096) := by
    have hfl : swA0B5BRefl2CLM (τ_u sl.2) (swFinalGroupA3_flankOffset b) = swFinalGroupA3_flankOffset (xor b (τ_u sl.2)) := by
      ext t; fin_cases t
      · change swA0B5BRefl2CLM (τ_u sl.2) _ 0 = _; rw [swA0B5BRefl2CLM_apply0]; cases τ_u sl.2 <;> cases b <;> simp [swFinalGroupA3_flankOffset]
      · change swA0B5BRefl2CLM (τ_u sl.2) _ 1 = _; rw [swA0B5BRefl2CLM_apply1]; cases τ_u sl.2 <;> cases b <;> simp [swFinalGroupA3_flankOffset]
    rw [← hfl, show u_loc - swA0B5BRefl2CLM (τ_u sl.2) (swFinalGroupA3_flankOffset b) =
      swA0B5BRefl2CLM (τ_u sl.2) (u_raw - swFinalGroupA3_flankOffset b) by rw [map_sub], swA0B5BRefl2CLM_norm, hdu]
  let w_tgt : Euc4 := WithLp.toLp 2 ![scale sl.2 * q.1.2.1 0,
    if xor b (τ_u sl.2) then (1 / 2 : ℝ) + s_sig * δ_r * q.1.2.1 1 else -(1 / 2) - s_sig * δ_r * q.1.2.1 1,
    if b then (17 / 16 : ℝ) * q.1.1.1 0 else -((17 / 16 : ℝ) * q.1.1.1 0), (17 / 16 : ℝ) * q.1.1.1 1]
  have hStep : Φ_push sl.2 (Φ_ch sl.2 (WithLp.toLp 2 ![s₁, swFinalGroupA4CenterZ1 Sel sl.2 + u_loc 0, 5 / 4 + dv, u_loc 1])) =
      Φ_ch sl.2 w_tgt := by
    have hfl_eq (bx : Bool) (hbx : xor b (τ_u sl.2) = bx) :
        ‖u_loc - swFinalGroupA3_flankOffset bx‖ ≤ (1 + 1 / 512) * (17 / 16) * (1 / 4096) := by rw [← hbx, hdu_loc]; norm_num
    cases hbx : xor b (τ_u sl.2)
    · rw [hPush_neg sl.2 u_loc s₁ dv (by simpa [swFinalGroupA3_flankOffset] using hfl_eq false hbx) hs1_bd hdv_bd]
      congr 1; ext k; fin_cases k <;>
        (cases hb : b <;> cases hτ : τ_u sl.2 <;>
          simp [w_tgt, s₁, dv, δ_r, u_loc, u_raw, swA0B5BRefl2CLM_apply0, swA0B5BRefl2CLM_apply1,
            swFinalGroupA3_flankOffset, hb, hτ] at hbx ⊢ <;> try ring)
    · rw [hPush_pos sl.2 u_loc s₁ dv (by simpa [swFinalGroupA3_flankOffset] using hfl_eq true hbx) hs1_bd hdv_bd]
      congr 1; ext k; fin_cases k <;>
        (cases hb : b <;> cases hτ : τ_u sl.2 <;>
          simp [w_tgt, s₁, dv, δ_r, u_loc, u_raw, swA0B5BRefl2CLM_apply0, swA0B5BRefl2CLM_apply1,
            swFinalGroupA3_flankOffset, hb, hτ] at hbx ⊢ <;> try ring)
  have hw1_bd : 3 / 8 ≤ |w_tgt 1| ∧ |w_tgt 1| < 11 / 16 := by
    cases hbx : xor b (τ_u sl.2) <;> dsimp only [w_tgt] <;> simp only [hbx, Bool.false_eq_true, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
    · rw [show -(1 / 2) - s_sig * δ_r * q.1.2.1 1 = -(1 / 2) + dv / 9 by dsimp only [dv, δ_r]; ring,
        abs_of_neg (by linarith [(abs_le.mp hdv_bd).2])]; exact ⟨by linarith [(abs_le.mp hdv_bd).2], by linarith [(abs_le.mp hdv_bd).1]⟩
    · rw [show (1 / 2 : ℝ) + s_sig * δ_r * q.1.2.1 1 = 1 / 2 - dv / 9 by dsimp only [dv, δ_r]; ring,
        abs_of_pos (by linarith [(abs_le.mp hdv_bd).2])]; exact ⟨by linarith [(abs_le.mp hdv_bd).2], by linarith [(abs_le.mp hdv_bd).1]⟩
  have hwt_U : w_tgt ∈ swFinalGroupA4Usub := by
    refine ⟨hs1_bd.trans_lt (by norm_num), hw1_bd.2, ?_⟩
    have hsq := s1bp_snd_norm_sq w_tgt
    have h23 : (w_tgt 2) ^ 2 + (w_tgt 3) ^ 2 = (17 / 16 : ℝ) ^ 2 := by dsimp only [w_tgt]; cases b <;> (simp; nlinarith)
    nlinarith [norm_nonneg (euc4SndCLM w_tgt)]
  exact (congrArg (Φ_push sl.2) (congrArg (Φ_ch sl.2) hin_eq)).trans (hStep.trans (hΦch_eq sl.2 w_tgt hwt_U (Or.inr (Or.inl hw1_bd.1))))

end Stage1BundleAndRimHelper

#print axioms Poincare4DModern.Core.swA0B5F_rim_eval_of_germ

end Poincare4DModern.Core
