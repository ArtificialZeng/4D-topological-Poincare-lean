/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamC2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Step 1 Pre-Slide Seam C3A: `S1PSSC3RouteBundle` Structure Definition -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PreSlideSeamC3A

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

private abbrev S1PSC3ACap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- Bundled routes + docks + arrival points output of `Step1PreSlideSeamC3_4D`. -/
structure S1PSSC3RouteBundle
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1PSC3ACap R false i} {CB_ext : ∀ i, S1PSC3ACap R true i}
    (Z_out_env : Set M)
    (R_src : SwFinalGroupFPosIdx Sel → ℝ)
    (a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (d : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Euc 2)
    (t_max s_ring d_ch t_p lam c_tot : S2BPuncIdx Sel → ℝ)
    (r_turn r_dock r_self : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
    (W_cross : S2BPuncIdx Sel → Set M) (Φ_sub : S2BPuncIdx Sel → Euc4 → M)
    (Z_flank Z_ramp : Set M)
    (S_route : S2BPuncIdx Sel → Set M) (Φ_route : S2BPuncIdx Sel → SmoothDiffeo4D M)
    (w_arr : S2BPuncIdx Sel → Euc4) : Prop where
  hR : ∀ x, 0 < R_src x ∧ R_src x < G.r_col x.1 ∧ R_src x < 1
  ha0 : ∀ x i, 0 < a x i
  ha_R : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x
  ha_led : ∀ x i, a x i ≤ d_ch ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ / 4
  ha_sep : ∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
    Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a x i))
      (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a x j))
  hIso : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
    0 < ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ →
    ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a x i →
    ∀ (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (q : ClosedD2),
      (G.C x.1).disc.core u' = (G.C z).disc.core q → z = x.1 ∧ q = u'
  hdch0 : ∀ p, 0 < d_ch p
  hdch : ∀ p, (Sel.partner p.1 p.2).1 = p.1 → ∀ s ∈ Set.Icc (0 : ℝ) (s_ring p),
    d_ch p ≤ ‖((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1) - p.2.1.1‖
  hr_turn : ∀ i, G.r_col i < r_turn i ∧ r_turn i < 1
  hrd_bd : ∀ i, r_turn i < r_dock i ∧ r_dock i < 1
  hrself_ge : ∀ x : SwFinalGroupFPosIdx Sel, R_src x ≤ r_self x.1
  hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4
  hct : ∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16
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
  hZf_lt38 : ∀ p, ∀ w ∈ swFinalGroupA4Usub, |w 1| < 3 / 8 → Φ_sub p w ∉ Z_flank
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
  hInner : ∀ q i, Disjoint (closure (Φ_sub q '' swFinalGroupA4Usub))
    ((G.C i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_turn i})
  hZr_cores : ∀ z, Disjoint Z_ramp (Set.range (G.C z).disc.core)
  hZr_in : ∀ q, ∀ w ∈ swFinalGroupA4Usub, |w 0| ≤ 1 / 16 → 5 / 8 < |w 1| → |w 1| ≤ 21 / 32 →
    1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ ≤ 17 / 16 → Φ_sub q w ∈ Z_ramp
  hRim_ex : ∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), |s₁| ≤ 1 / 8 → |s₂| ≤ 11 / 16 → 1 ≤ r_v → r_v ≤ 2 → ‖u‖ = 1 →
    |r_v * u 0| ≤ 45 / 32 → (21 / 32 ≤ |s₂| ∨ 47 / 32 ≤ r_v) →
    (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
      (if swFinalGroupA4IsB Sel p then
        torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u)
      else
        torusThickMap (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u)) ∉
      Set.range (G.C (Sel.partner p.1 p.2).1).disc.core
  hSigAll : ∀ (δ_lo : S2BPuncIdx Sel → ℝ), (∀ p, 0 < δ_lo p ∧ δ_lo p ≤ 1 / 32) →
    ∃ Ψ_sig : S2BPuncIdx Sel → SmoothEucDiffeo 4,
      let Φ_ch : S2BPuncIdx Sel → Euc4 → M := fun p => Φ_sub p ∘ (Ψ_sig p).toEquiv
      (∀ p, MapsTo (Ψ_sig p).toEquiv swFinalGroupA4Usub swFinalGroupA4Usub ∧
        MapsTo (Ψ_sig p).toEquiv.symm swFinalGroupA4Usub swFinalGroupA4Usub) ∧
      (∀ p w, (Ψ_sig p).toEquiv w 0 = w 0 ∧ (Ψ_sig p).toEquiv w 2 = w 2 ∧
        |(Ψ_sig p).toEquiv w 1 - w 1| ≤ 1 / 4096 ∧ |(Ψ_sig p).toEquiv w 3 - w 3| ≤ 1 / 4096) ∧
      (∀ p w, (‖euc4SndCLM w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3| ∨ w 2 ≤ 1 + δ_lo p / 2 ∨ 47 / 32 ≤ w 2) →
        (Ψ_sig p).toEquiv w = w ∧ Φ_ch p w = Φ_sub p w) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_ch p) swFinalGroupA4Usub) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch p z) ∘ Φ_ch p) z)) ∧
      (∀ p, Set.InjOn (Φ_ch p) swFinalGroupA4Usub) ∧
      (∀ p, Φ_ch p '' swFinalGroupA4Usub = Φ_sub p '' swFinalGroupA4Usub) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub,
        Φ_ch p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔
          ‖euc4SndCLM z‖ ≤ 1) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub, 1 < ‖euc4SndCLM z‖ →
        (z 1 ≤ -(3 / 8) ∨ 69 / 200 ≤ z 1 ∨ z 2 ≤ 0 ∨ |z 3| ≤ 1 / 2 ∨ |z 2| < |z 3|) → Φ_ch p z ∉ v6StepDKbB Qv) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub, 1 < ‖euc4SndCLM z‖ →
        (∀ l : Qv.Q.S.κ, Φ_ch p z ∉ (S1.T l).stage.toThickened.thickening) ∧
        (Φ_ch p z ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
          Φ_ch p z ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env (swFinalGroupF_owner Sel (true, p)))) ∧
      (∀ p, ∀ w : Euc4, |w 0| ≤ 1 / 8 → w 1 = swFinalGroupA4CenterZ1 Sel p → 1 + δ_lo p ≤ w 2 → w 2 ≤ 45 / 32 → w 3 = 0 →
        Φ_ch p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core ∧ w ∈ swFinalGroupA4Usub) ∧
      (∀ p, ∀ w ∈ swFinalGroupA4Usub, |w 0| ≤ 1 / 8 → |w 1| ≤ 21 / 32 → 1 + δ_lo p ≤ w 2 → w 2 ≤ 45 / 32 →
        Φ_ch p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core → w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0) ∧
      (∀ p, ∀ w ∈ swFinalGroupA4Usub, |w 0| ≤ 1 / 8 → |w 1| ≤ 21 / 32 → |w 2| ≤ 45 / 32 →
        17 / 16 ≤ ‖euc4SndCLM w‖ → Φ_ch p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
        w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0 ∧ 1 + 1 / 32 ≤ w 2)
  hZbad_small : ∀ (Ψ_sig : S2BPuncIdx Sel → SmoothEucDiffeo 4),
    (∀ p, MapsTo (Ψ_sig p).toEquiv swFinalGroupA4Usub swFinalGroupA4Usub) →
    (∀ p w, (Ψ_sig p).toEquiv w 0 = w 0 ∧ (Ψ_sig p).toEquiv w 2 = w 2 ∧
      |(Ψ_sig p).toEquiv w 1 - w 1| ≤ 1 / 4096 ∧ |(Ψ_sig p).toEquiv w 3 - w 3| ≤ 1 / 4096) →
    (∀ p w, (‖euc4SndCLM w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3| ∨ w 2 ≤ 1) → (Ψ_sig p).toEquiv w = w) →
    ∀ p, ∀ w ∈ swFinalGroupA4Usub,
      Φ_sub p ((Ψ_sig p).toEquiv w) ∉ s1pssB2Eval (Sel := Sel) t_p lam c_tot p '' s1pssB2KSubBad (swFinalGroupA4CenterZ1 Sel p) →
      (w ∈ s1bpKShiftCore (swFinalGroupA4CenterZ1 Sel p) ∨ (w 0 = 0 ∧ |w 2| < 43 / 32 ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖)) →
      |w 0| ≤ 3 / 64 ∧ ‖WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]‖ ≤ 3 / 64 ∧
      1 + 1 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32
  hSroute_cpt : ∀ p, IsCompact (S_route p)
  hSroute_pw : Pairwise (Disjoint on S_route)
  hSroute_fix : ∀ p x, x ∉ S_route p → Φ_route p x = x
  hSroute_maps : ∀ p, MapsTo (Φ_route p) (S_route p) (S_route p)
  hSroute_Zopen : ∀ p, Disjoint (S_route p) (s2bZopen Qv S1)
  hSroute_Zbad : ∀ p, Disjoint (S_route p)
    (s1pssB2Eval (Sel := Sel) t_p lam c_tot p '' s1pssB2KSubBad (swFinalGroupA4CenterZ1 Sel p))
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
  hSroute_ann : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
    let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
    a x i / 2 ≤ ‖u'.1 - p.2.1.1‖ → ‖u'.1 - p.2.1.1‖ ≤ a x i → (G.C x.1).disc.core u' ∉ S_route p
  hCoreInv : ∀ p (x : M),
    Φ_route p x ∈ (G.C (Sel.partner p.1 p.2).1).disc.core '' {q : ClosedD2 | G.r_col (Sel.partner p.1 p.2).1 ≤ ‖q.1‖} →
    x ∈ (G.C (Sel.partner p.1 p.2).1).disc.core '' {q : ClosedD2 | r_self (Sel.partner p.1 p.2).1 ≤ ‖q.1‖} ∨
    x ∈ (G.C (Sel.partner p.1 p.2).1).disc.core '' {q : ClosedD2 | ∃ s ∈ Set.Icc (0 : ℝ) (s_ring p),
      dist q.1 ((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1) < d_ch p / 4}
  hCoreAll : ∀ p, (Sel.partner p.1 p.2).1 ≠ p.1 →
    ∀ x : M, Φ_route p x ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
      x ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core
  hRoute_noHit_ownOut : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u₁ u₂ : ClosedD2),
    let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
    0 < ‖u₁.1 - p.2.1.1‖ → ‖u₁.1 - p.2.1.1‖ < a x i → a x i ≤ ‖u₂.1 - p.2.1.1‖ →
    Φ_route p ((G.C x.1).disc.core u₁) ≠ (G.C x.1).disc.core u₂
  hw_arr : ∀ p, w_arr p ∈ swFinalGroupA4Usub ∧ |w_arr p 0| < 1 / 4096 ∧
    |w_arr p 1 - swFinalGroupA4CenterZ1 Sel p| < 1 / 4096 ∧
    1 < w_arr p 2 ∧ w_arr p 2 < 1 + 1 / 32 ∧ |w_arr p 3| < 1 / 4096 ∧
    Φ_sub p (w_arr p) = Φ_route p ((G.C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2) ∧
    Φ_route p ((G.C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2) ∈
      Set.range (G.C (Sel.partner p.1 p.2).1).disc.core

end PreSlideSeamC3A

end Poincare4DModern.Core
