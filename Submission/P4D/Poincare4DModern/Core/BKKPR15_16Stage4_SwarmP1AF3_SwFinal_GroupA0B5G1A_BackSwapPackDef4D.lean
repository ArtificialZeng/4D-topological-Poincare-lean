/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5G0_BackSwapCapPush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7C_TorusBackSwapDiffeo4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0B5G1A: Wide Exterior Set `swA0B5G1O17w` & `SwFinalA0B5G1BackSwapPack` Interface -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BackSwapPackDef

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

/-- Wide exterior open region in `swFinalGroupA4Usub` preserved by `Φ_back` off `Z_flank_tight`. -/
def swA0B5G1O17w : Set Euc4 :=
  {w ∈ swFinalGroupA4Usub | 17 / 16 < ‖euc4SndCLM w‖ ∨ (5 / 8 < |w 1| ∧ 1 < ‖euc4SndCLM w‖)}

/-- Packaged outputs of the `D_cap → D_z → D_sw` back-arc swap pushforward. -/
structure SwFinalA0B5G1BackSwapPack
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (Z_out_env Z_flank : Set M)
    (k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M) (τ_u : S2BPuncIdx Sel → Bool)
    (D_cap : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (Φ_back : S2BPuncIdx Sel → SmoothDiffeo4D M) (S_back : S2BPuncIdx Sel → Set M)
    (Z_flank_tight : Set M)
    (D_z D_sw : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)) : Prop where
  hZft_sub : Z_flank_tight ⊆ Z_flank
  hZft_cl : IsClosed Z_flank_tight
  hZft_in : ∀ p, ∀ w ∈ swFinalGroupA4Usub, 3 / 8 < |w 1| → |w 1| < 5 / 8 →
    1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ < 17 / 16 → Φ_sub p w ∈ Z_flank_tight
  hPhi_maps : ∀ p, MapsTo (Φ_back p) (S_back p) (S_back p)
  hS_v6 : ∀ p, Disjoint (S_back p) (v6StepDKbB Qv)
  hS_S1 : ∀ p l, Disjoint (S_back p) ((S1.T l).stage.toThickened.thickening)
  hS_dichot : ∀ p, ∀ y ∈ S_back p,
    (y ∉ ((⋃ x, swA0B5G0Kck D_cap k_exp x) ∪ stage3WhitneyObstacle P Qv.Q.S.F') ∧
      y ∉ Z_flank_tight ∧ y ∉ Φ_sub p '' {w ∈ swFinalGroupA4Usub | |w 1| ≤ 5 / 8}) ∨
    (∃ w ∈ swFinalGroupA4Usub, y = Φ_sub p w ∧ |w 0| ≤ 1 / 16 ∧ 15 / 32 ≤ |w 1| ∧ |w 1| ≤ 21 / 32 ∧
      1 < ‖euc4SndCLM w‖ ∧ ‖euc4SndCLM w‖ < 145 / 128)
  hPhi_O17w : ∀ p, ∀ y ∈ S_back p ∩ ((⋃ x, swA0B5G0Kck D_cap k_exp x) ∪ stage3WhitneyObstacle P Qv.Q.S.F'),
    (∀ w ∈ swFinalGroupA4Usub, y = Φ_sub p w → 17 / 16 < ‖euc4SndCLM w‖) →
    Φ_back p y ∉ Z_flank_tight ∩ (⋃ q, Φ_ch q '' swA0B5G1O17w)ᶜ
  hDz_core : ∀ x (u' : ClosedD2), (D_z x).disc.core u' = (D_cap x).disc.core u'
  hDz_keep : ∀ x (p_h : StandardHandle),
    (∃ j, p_h.1.1 ∈ Metric.closedBall (swFinalGroupA3_germCenter Sel k_exp x j)
      ((1 + swFinalGroupA3_eps Sel x j) * swFinalGroupA3_germRadius Sel k_exp x j)) →
    (D_z x).disc.framing p_h = (D_cap x).disc.framing p_h
  hDz_rim : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
    (D_z x).disc.extMap (euc2ProdToEuc4 (swFinalGroupA3_germCenter Sel k_exp x j +
      swFinalGroupA3_germRadius Sel k_exp x j • q.1.1.1, q.1.2.1)) =
      (D_cap x).disc.extMap (euc2ProdToEuc4 (swFinalGroupA3_germCenter Sel k_exp x j +
        swFinalGroupA3_germRadius Sel k_exp x j • q.1.1.1, q.1.2.1))
  hDz_col_fib : ∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ →
    ∃ v' : ClosedD2, (D_z x).disc.framing p_h = (G.C x.1).disc.framing (p_h.1, v')
  hDz_col_notS : ∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ → ∀ p, (D_z x).disc.framing p_h ∉ S_back p
  hBx_id : ∀ x {y : M}, (∀ i : Fin (swFinalGroupF_n Sel x), y ∉ S_back ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩) →
    swA0B5G_composeFin (swFinalGroupF_n Sel x) (fun i => Φ_back ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩) y = y
  hBx_one : ∀ x {i : Fin (swFinalGroupF_n Sel x)} {y : M},
    y ∈ S_back ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ →
    swA0B5G_composeFin (swFinalGroupF_n Sel x) (fun k => Φ_back ⟨x.1, swFinalGroupF_puncEquiv Sel x k⟩) y =
      Φ_back ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ y
  hDsw_fr : ∀ x (p_h : StandardHandle), (D_sw x).disc.framing p_h =
    swA0B5G_composeFin (swFinalGroupF_n Sel x) (fun i => Φ_back ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩) ((D_z x).disc.framing p_h)
  hDsw_core : ∀ x (u' : ClosedD2), (D_sw x).disc.core u' =
    swA0B5G_composeFin (swFinalGroupF_n Sel x) (fun i => Φ_back ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩) ((D_z x).disc.core u')
  hDsw_ext : ∀ x (z : Euc4), (D_sw x).disc.extMap z =
    swA0B5G_composeFin (swFinalGroupF_n Sel x) (fun i => Φ_back ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩) ((D_z x).disc.extMap z)
  hDsw_inj : ∀ x, Set.InjOn (D_sw x).disc.extMap
    (handleToEuc4 '' {p_h : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x),
      swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖(p_h.1 : Euc 2) - swFinalGroupA3_germCenter Sel k_exp x j‖})
  hDsw_col_fib : ∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ →
    ∃ v' : ClosedD2, (D_sw x).disc.framing p_h = (G.C x.1).disc.framing (p_h.1, v')
  hK_in_Ubase : ∀ x, swFinalInstA01_baseGateCarrier Sel D_sw (swFinalGroupA3_germCenter Sel k_exp)
      (swFinalGroupA3_germRadius Sel k_exp) (swFinalGroupA3_eps Sel) x ⊆
    swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env x
  hK_pw : Pairwise (Disjoint on swFinalInstA01_baseGateCarrier Sel D_sw (swFinalGroupA3_germCenter Sel k_exp)
    (swFinalGroupA3_germRadius Sel k_exp) (swFinalGroupA3_eps Sel))
  hSwap_pt : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (b_pre : Bool) (s₁ t w₂ w₃ : ℝ),
    |s₁| ≤ 1 / 1024 → |t| ≤ 1 / 256 →
    (17 / 16 : ℝ) ≤ ‖WithLp.toLp 2 ![w₂, w₃]‖ →
    ‖WithLp.toLp 2 ![w₂, w₃]‖ ≤ (17 / 16 : ℝ) * (1 + 1 / 512) →
    let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
    Φ_sub p (WithLp.toLp 2 ![s₁, (if b_pre then (1 / 2 : ℝ) else -(1 / 2)) + t, w₂, w₃]) ∈
      ((⋃ x', swA0B5G0Kck D_cap k_exp x') ∪ stage3WhitneyObstacle P Qv.Q.S.F') →
    swA0B5G_composeFin (swFinalGroupF_n Sel x) (fun k => Φ_back ⟨x.1, swFinalGroupF_puncEquiv Sel x k⟩)
      (Φ_sub p (WithLp.toLp 2 ![s₁, (if b_pre then (1 / 2 : ℝ) else -(1 / 2)) + t, w₂, w₃])) =
      Φ_sub p (WithLp.toLp 2 ![s₁, (if xor b_pre (τ_u p) then (1 / 2 : ℝ) else -(1 / 2)) + t, w₂, w₃])

end BackSwapPackDef

end Poincare4DModern.Core
