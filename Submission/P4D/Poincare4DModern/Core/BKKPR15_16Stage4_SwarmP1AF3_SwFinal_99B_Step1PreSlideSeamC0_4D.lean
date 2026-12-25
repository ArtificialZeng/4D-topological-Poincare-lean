/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamB1_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamB2_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreFlatA0_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA3C_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Step 1 Pre-Slide Seam C0: `S1PSSPreFlatBundle` & Core Helpers -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PreSlideSeamC0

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

private abbrev S1PSC0Cap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

lemma s1pssC_v6StepDKbB_sub_s2bZopen : v6StepDKbB Qv ⊆ s2bZopen Qv S1 := fun _ hx => by
  rcases Set.mem_iUnion.mp hx with ⟨l, hx_l⟩
  exact Or.inl (Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inr hx_l⟩))))

lemma s1pssC_stage3Whitney_sub_s2bZopen : stage3WhitneyObstacle P Qv.Q.S.F' ⊆ s2bZopen Qv S1 :=
  fun _ hx => Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hx))))

/-- Bundled pre-slide + seam + flat-germ data feeding `Step1BaseCapPushA3_4D` and `Step1PreSlideSeam4D`. -/
structure S1PSSPreFlatBundle
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1PSC0Cap R false i} {CB_ext : ∀ i, S1PSC0Cap R true i}
    (Z_out_env : Set M)
    (R_src : SwFinalGroupFPosIdx Sel → ℝ)
    (a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (t_p lam c_tot δ_lo : S2BPuncIdx Sel → ℝ)
    (W_cross : S2BPuncIdx Sel → Set M) (Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M)
    (Z_flank Z_ramp : Set M)
    (S_route S_pre : S2BPuncIdx Sel → Set M) (K_seam : S2BPuncIdx Sel → Set Euc4)
    (Φ_route Φ_seam Φ_pre Φ_flat : S2BPuncIdx Sel → SmoothDiffeo4D M)
    (τ_u σ_n : S2BPuncIdx Sel → Bool) (d_germ : S2BPuncIdx Sel → ℝ) : Prop where
  hR : ∀ x, 0 < R_src x ∧ R_src x < G.r_col x.1 ∧ R_src x < 1
  ha0 : ∀ x i, 0 < a x i
  ha_R : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x
  ha_sep : ∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
    Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a x i))
      (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a x j))
  hIso : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
    0 < ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ →
    ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a x i →
    ∀ (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (q : ClosedD2),
      (G.C x.1).disc.core u' = (G.C z).disc.core q → z = x.1 ∧ q = u'
  hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4
  hct : ∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16
  hδ_lo : ∀ p, 0 < δ_lo p ∧ δ_lo p ≤ 1 / 32
  htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
      -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(11 / 16)
    else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)
  hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
    (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 → lam p / 4 + lam q / 4 < |t_p p - t_p q|
  hW_base : ∀ p, W_cross p ⊆ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p
  hΦW : ∀ p, Φ_sub p '' swFinalGroupA4Usub ⊆ W_cross p
  hcd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub
  hbij : ∀ p, ∀ z ∈ swFinalGroupA4Usub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)
  hinj : ∀ p, Set.InjOn (Φ_sub p) swFinalGroupA4Usub
  hpw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub)
  hlf : LocallyFinite (fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub)
  hMod : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
    Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1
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
  hStrip_otherTor : ∀ q (s₁ s₂ r_v : ℝ) (u : Euc 2), |s₁| ≤ 3 / 16 → 3 / 8 ≤ |s₂| → |s₂| ≤ 5 / 8 →
    1 ≤ r_v → r_v ≤ 17 / 16 → ‖u‖ = 1 → ∀ (k' : Qv.Q.S.κ) (j' : Fin (S1.C k').g),
    (⟨k', j'⟩ : Σ k, Fin (S1.C k).g) ≠ swFinalGroupA4Tor Sel q →
    (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2
      (if swFinalGroupA4IsB Sel q then
        torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
          (rotAngle2D (lam q * s₁) (rotAngle2D (t_p q) torusBaseE0)) ((1 + c_tot q * (r_v - 1)) • tgReflX2D false u)
      else
        torusThickMap (rotAngle2D (lam q * s₁) (rotAngle2D (t_p q) torusBaseE0))
          (rotAngle2D s₂ torusAntiE0) ((1 + c_tot q * (r_v - 1)) • u)) ∉
      (S1.t k').torusMap j' '' modelPuncturedTorus4D
  hZf : IsClosed Z_flank ∧ (∀ z, Disjoint (Set.range (G.C z).disc.core) Z_flank) ∧
    (∀ z (q : StandardHandle), G.r_col z ≤ ‖(q.1 : Euc 2)‖ → (G.C z).disc.framing q ∉ Z_flank) ∧
    (∀ p, ∀ w ∈ swFinalGroupA4Usub, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 ≤ ‖euc4SndCLM w‖ → Φ_sub p w ∈ Z_flank)
  hZf_ch_lt38 : ∀ p, ∀ w ∈ swFinalGroupA4Usub, |w 1| < 3 / 8 → Φ_ch p w ∉ Z_flank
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
  hΦch_graphUniq : ∀ p, ∀ w ∈ swFinalGroupA4Usub, |w 0| ≤ 1 / 8 → |w 1| ≤ 21 / 32 → 1 + δ_lo p ≤ w 2 → w 2 ≤ 45 / 32 →
    Φ_ch p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core → w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0
  hΦch_sig17 : ∀ p, ∀ w ∈ swFinalGroupA4Usub, |w 0| ≤ 1 / 8 → |w 1| ≤ 21 / 32 → |w 2| ≤ 45 / 32 →
    17 / 16 ≤ ‖euc4SndCLM w‖ → Φ_ch p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
    w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0 ∧ 1 + 1 / 32 ≤ w 2
  hInner_rcol : ∀ q i, Disjoint (closure (Φ_sub q '' swFinalGroupA4Usub))
    ((G.C i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ G.r_col i})
  hZr_cores : ∀ z, Disjoint Z_ramp (Set.range (G.C z).disc.core)
  hZr_in : ∀ q, ∀ w ∈ swFinalGroupA4Usub, |w 0| ≤ 1 / 16 → 5 / 8 < |w 1| → |w 1| ≤ 21 / 32 →
    1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ ≤ 17 / 16 → Φ_sub q w ∈ Z_ramp
  hSpre_cl : ∀ p, IsClosed (S_pre p)
  hSpre_cleanK : ∀ p, Disjoint (S_pre p) (stage3WhitneyObstacle P Qv.Q.S.F')
  hSpre_fix : ∀ p y, y ∉ S_pre p → Φ_pre p y = y
  hSpre_disj_otherCh : ∀ p q, p ≠ q → Disjoint (S_pre p) (Φ_ch q '' swFinalGroupA4Usub)
  hd0 : ∀ p, 0 < d_germ p ∧ d_germ p ≤ 1 / 32
  hFlat_out : ∀ p y, y ∉ (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) '' Metric.ball (0 : Euc4) (1 / 32) → Φ_flat p y = y
  hFlat_germ : ∀ p, ∀ z ∈ Metric.ball (0 : Euc4) (d_germ p),
    let s_u : ℝ := if τ_u p then -1 else 1
    let z_u : Euc4 := WithLp.toLp 2 ![s_u * z 0, z 1, z 2, z 3]
    ((Φ_pre p).trans (Φ_flat p)) ((G.C p.1).disc.extMap (euc2ProdToEuc4 (p.2.1.1, 0) + z)) =
      (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) (cdxAstraV3B_normalFlip (σ_n p) z_u)
  hAnn_1 : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
    let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
    a x i / 2 ≤ ‖u'.1 - p.2.1.1‖ → ‖u'.1 - p.2.1.1‖ ≤ a x i →
    (G.C x.1).disc.core u' ∉ S_pre p ∪ Φ_ch p '' s1bpKShiftTall (swFinalGroupA4CenterZ1 Sel p)
  hSpre_bdy : ∀ p, Disjoint (S_pre p) (Set.range (extra05E_sub25_parBdry p.1).map)
  hCh_bdy : ∀ p, Disjoint (Φ_ch p '' s1bpKShiftTall (swFinalGroupA4CenterZ1 Sel p))
    (Set.range (extra05E_sub25_parBdry p.1).map)
  hPre_noCore : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
    let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
    0 < ‖u'.1 - p.2.1.1‖ → ‖u'.1 - p.2.1.1‖ ≤ a x i →
    ∀ w ∈ swFinalGroupA4Usub, |w 0| ≤ 1 / 8 → 1 + δ_lo p ≤ w 2 → w 2 ≤ 45 / 32 →
      Φ_flat p (Φ_pre p ((G.C x.1).disc.core u')) = Φ_ch p w →
      ¬(w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0)
  hD0_small_on_core : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
    let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
    let c₁ : ℝ := swFinalGroupA4CenterZ1 Sel p
    d_germ p ≤ ‖u'.1 - p.2.1.1‖ → ‖u'.1 - p.2.1.1‖ ≤ a x i →
    ∀ w ∈ swFinalGroupA4Usub,
      Φ_flat p (Φ_pre p ((G.C x.1).disc.core u')) = Φ_ch p w →
      (w ∈ s1bpKShiftCore c₁ ∨
        (w 0 = 0 ∧ |w 2| < 43 / 32 ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧ ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2))) →
      |w 0| ≤ 3 / 64 ∧ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ 3 / 64 ∧ 1 + 1 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32
  hCore_out_clear : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
    let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
    let c₁ : ℝ := swFinalGroupA4CenterZ1 Sel p
    a x i ≤ ‖u'.1 - p.2.1.1‖ →
    ∀ w ∈ swFinalGroupA4Usub, w 0 = 0 → |w 2| < 43 / 32 → (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ →
      ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2) → (w 2 < 19 / 16 ∨ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ < 1 / 64) →
      (G.C x.1).disc.core u' ≠ Φ_ch p w
  hSroute_pw : Pairwise (Disjoint on S_route)
  hSroute_fix : ∀ p x, x ∉ S_route p → Φ_route p x = x
  hSroute_maps : ∀ p, MapsTo (Φ_route p) (S_route p) (S_route p)
  hSroute_disj_Zopen : ∀ p, Disjoint (S_route p) (s2bZopen Qv S1)
  hSroute_disj_obs : ∀ p,
    let xOf : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
    let y := (Sel.partner p.1 p.2).1
    Disjoint (S_route p)
      (Z_out_env ∪ Z_flank ∪ Z_ramp ∪ swFinalTopAll CA_ext CB_ext ∪ swFinalE1ThinDonorUnion R ∪
        swBBPush06ParBranchP1Obs sep p.1 ∪ (swFinalRoom01_N_br Sel R xOf)ᶜ ∪
        (⋃ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅ ∧ z ≠ y}, Set.range (G.C z.1).disc.core) ∪
        (⋃ x₂ : {x₂ : SwFinalGroupFPosIdx Sel // x₂ ≠ xOf ∧ x₂.1 ≠ y},
          (Set.range (G.C x₂.1.1).disc.core ∪ Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x₂.1.1).map)) ∪
        (⋃ q : {q : S2BPuncIdx Sel // q ≠ p}, closure (Φ_sub q.1 '' swFinalGroupA4Usub)))
  hRoute_coreAll : ∀ p, (Sel.partner p.1 p.2).1 ≠ p.1 →
    ∀ x : M, Φ_route p x ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
      x ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core
  hRoute_noHit_ownOut : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u₁ u₂ : ClosedD2),
    let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
    0 < ‖u₁.1 - p.2.1.1‖ → ‖u₁.1 - p.2.1.1‖ < a x i → a x i ≤ ‖u₂.1 - p.2.1.1‖ →
    Φ_route p ((G.C x.1).disc.core u₁) ≠ (G.C x.1).disc.core u₂
  hPre_eq : ∀ p, Φ_pre p = (Φ_route p).trans (Φ_seam p)
  hSeam_out : ∀ p y, y ∉ Φ_ch p '' K_seam p → Φ_seam p y = y
  hSeam_maps : ∀ p, MapsTo (Φ_seam p) (Φ_ch p '' K_seam p) (Φ_ch p '' K_seam p)
  hKseam_box : ∀ p, ∀ w ∈ K_seam p, w ∈ swFinalGroupA4Usub ∧ |w 0| ≤ 1 / 2048 ∧
    |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧ 1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048

lemma s1pssC0_tight_Zflank {Sel : Extra05EPunctureSelection G}
    {Φ_sub : S2BPuncIdx Sel → Euc4 → M} {Z_flank₀ : Set M}
    (hcd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub)
    (hbij : ∀ p, ∀ z ∈ swFinalGroupA4Usub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z))
    (hinj : ∀ p, Set.InjOn (Φ_sub p) swFinalGroupA4Usub)
    (hpw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub))
    (hZf₀ : IsClosed Z_flank₀ ∧ (∀ z, Disjoint (Set.range (G.C z).disc.core) Z_flank₀) ∧
      (∀ z (q : StandardHandle), G.r_col z ≤ ‖(q.1 : Euc 2)‖ → (G.C z).disc.framing q ∉ Z_flank₀) ∧
      (∀ p, ∀ w ∈ swFinalGroupA4Usub, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 ≤ ‖euc4SndCLM w‖ → Φ_sub p w ∈ Z_flank₀)) :
    let Z_flank : Set M := Z_flank₀ ∩ (⋃ q : S2BPuncIdx Sel, Φ_sub q '' {w ∈ swFinalGroupA4Usub | |w 1| < 3 / 8})ᶜ
    Z_flank ⊆ Z_flank₀ ∧
    (IsClosed Z_flank ∧ (∀ z, Disjoint (Set.range (G.C z).disc.core) Z_flank) ∧
      (∀ z (q : StandardHandle), G.r_col z ≤ ‖(q.1 : Euc 2)‖ → (G.C z).disc.framing q ∉ Z_flank) ∧
      (∀ p, ∀ w ∈ swFinalGroupA4Usub, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 ≤ ‖euc4SndCLM w‖ → Φ_sub p w ∈ Z_flank)) ∧
    (∀ p, ∀ w ∈ swFinalGroupA4Usub, |w 1| < 3 / 8 → Φ_sub p w ∉ Z_flank) := by
  intro Z_flank
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hO_open : IsOpen (⋃ q : S2BPuncIdx Sel, Φ_sub q '' {w ∈ swFinalGroupA4Usub | |w 1| < 3 / 8}) :=
    isOpen_iUnion fun q =>
      r2b_open_image_of_local_diffeo hU_open
        (IsOpen.inter (t := {w : Euc4 | |w 1| < 3 / 8}) hU_open
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const))
        (fun _ h => h.1) (hcd q) (hbij q)
  refine ⟨Set.inter_subset_left, ⟨hZf₀.1.inter hO_open.isClosed_compl,
    fun z => (hZf₀.2.1 z).mono_right Set.inter_subset_left,
    fun z q hq h => hZf₀.2.2.1 z q hq h.1,
    fun p w hwU h38 h58 h1 => ⟨hZf₀.2.2.2 p w hwU h38 h58 h1, fun hU => ?_⟩⟩,
    fun p w hwU hlt h => h.2 (Set.mem_iUnion.mpr ⟨p, w, ⟨hwU, hlt⟩, rfl⟩)⟩
  rcases Set.mem_iUnion.mp hU with ⟨q, w', ⟨hw'U, hw'lt⟩, hEq⟩
  by_cases hpq : p = q
  · subst hpq; have := hinj p hwU hw'U hEq.symm; subst this; linarith
  · exact Set.disjoint_left.mp (hpw hpq) ⟨w, hwU, rfl⟩ ⟨w', hw'U, hEq⟩

lemma s1pssC0_chord_min_dist {Sel : Extra05EPunctureSelection G}
    {d : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Euc 2}
    {t_max ε_t s_ring : S2BPuncIdx Sel → ℝ}
    {Ψ_aff : S2BPuncIdx Sel → SmoothEucDiffeo 4}
    (hε0 : ∀ p, 0 < ε_t p)
    (haxis : ∀ p (s : ℝ), (Ψ_aff p).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) =
      euc2ProdToEuc4 ((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1, 0))
    (hinj_t : ∀ p, Set.InjOn ((G.C (Sel.partner p.1 p.2).1).disc.extMap ∘ (Ψ_aff p).toEquiv)
      (Metric.thickening (ε_t p) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}))
    (hs_ring : ∀ p, 0 < s_ring p ∧ s_ring p < 1 ∧
      ‖(Sel.partner p.1 p.2).2.1 + (s_ring p * t_max p) • d (Sel.partner p.1 p.2).1‖ = G.r_col (Sel.partner p.1 p.2).1 ∧
      (∀ s ∈ Set.Ico (0 : ℝ) (s_ring p),
        ‖(Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1‖ < G.r_col (Sel.partner p.1 p.2).1))
    (p : S2BPuncIdx Sel) (hSame : (Sel.partner p.1 p.2).1 = p.1) :
    ∃ d_ch : ℝ, 0 < d_ch ∧ ∀ s ∈ Set.Icc (0 : ℝ) (s_ring p),
      d_ch ≤ ‖((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1) - p.2.1.1‖ := by
  let f : ℝ → ℝ := fun s => ‖((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1) - p.2.1.1‖
  have hf_cont : Continuous f :=
    ((continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).sub continuous_const).norm
  have hne : (Set.Icc (0 : ℝ) (s_ring p)).Nonempty := ⟨0, le_rfl, (hs_ring p).1.le⟩
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf_cont.continuousOn
  refine ⟨f s₀, ?_, fun s hs => isMinOn_iff.mp hmin s hs⟩
  by_contra hle; push Not at hle
  have hEq_u : (Sel.partner p.1 p.2).2.1 + (s₀ * t_max p) • d (Sel.partner p.1 p.2).1 = p.2.1.1 :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  by_cases hs0 : s₀ = 0
  · subst hs0; simp only [zero_mul, zero_smul, add_zero] at hEq_u
    have hnot := Sel.partner_not_P p.1 p.2; rw [hSame, Subtype.ext hEq_u] at hnot; exact hnot p.2.2
  · let z0 : Euc4 := WithLp.toLp 2 ![0, 0, 0, 0]
    let zs : Euc4 := WithLp.toLp 2 ![s₀, 0, 0, 0]
    have hz0 : z0 ∈ Metric.thickening (ε_t p) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} :=
      Metric.self_subset_thickening (hε0 p) _ ⟨⟨le_rfl, zero_le_one⟩, rfl, rfl, rfl⟩
    have hzs : zs ∈ Metric.thickening (ε_t p) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} :=
      Metric.self_subset_thickening (hε0 p) _ ⟨⟨hs₀.1, hs₀.2.trans (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩
    have hPhi_eq : ((G.C (Sel.partner p.1 p.2).1).disc.extMap ∘ (Ψ_aff p).toEquiv) zs =
        ((G.C (Sel.partner p.1 p.2).1).disc.extMap ∘ (Ψ_aff p).toEquiv) z0 := by
      change (G.C (Sel.partner p.1 p.2).1).disc.extMap ((Ψ_aff p).toEquiv zs) =
        (G.C (Sel.partner p.1 p.2).1).disc.extMap ((Ψ_aff p).toEquiv z0)
      rw [haxis p s₀, haxis p 0, zero_mul, zero_smul, add_zero, hEq_u]
      have hL := (G.C (Sel.partner p.1 p.2).1).disc.extMap_eq (p.2.1, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hR := (G.C (Sel.partner p.1 p.2).1).disc.extMap_eq ((Sel.partner p.1 p.2).2, ⟨0, mem_closedBall_self zero_le_one⟩)
      change (G.C (Sel.partner p.1 p.2).1).disc.extMap (handleToEuc4 (p.2.1, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        (G.C (Sel.partner p.1 p.2).1).disc.extMap (handleToEuc4 ((Sel.partner p.1 p.2).2, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [hL, hR]
      change (G.C (Sel.partner p.1 p.2).1).disc.core p.2.1 = (G.C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2
      have hhit := Sel.partner_hit p.1 p.2; conv_lhs => rw [hSame]
      exact hhit
    exact hs0 (congrArg (fun v : Euc4 => v 0) (hinj_t p hzs hz0 hPhi_eq))

end PreSlideSeamC0

#print axioms Poincare4DModern.Core.s1pssC0_tight_Zflank
#print axioms Poincare4DModern.Core.s1pssC0_chord_min_dist

end Poincare4DModern.Core
