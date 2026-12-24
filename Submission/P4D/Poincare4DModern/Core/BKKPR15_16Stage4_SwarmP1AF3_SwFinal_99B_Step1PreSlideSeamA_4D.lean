/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamA2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Pre-Slide Seam Slice A: Ray-Clearing & Entry-Box Sigma-Straightened Docks
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamA_4D`)

Exports **`s1pss_docks_clearRays_and_entryBox`**: wraps `Step1PreSlideSeamA2_4D` with the
compactly supported graph-straightening shear `Ψ_sig p` (`Φ_ch p := Φ_sub p ∘ Ψ_sig p`),
delivering ALL `Step1SigmaGraph4D` guarantees for `Z_out_env` PLUS:
- `hInner_clear`: `closure (Φ_sub q '' U4s)` is disjoint from every cap's inner disk `{‖u‖ ≤ r_turn i}`,
- `hRay_clear`: for `p ≠ q`, `closure (Φ_sub q '' U4s)` is disjoint from `p`'s collar ray `[r_turn (y p), 1)`,
- `hEntry_w2`: for every `p`, `r' ∈ [1 - δ_ent, 1)` along `p`'s ray lifts into `|w 0|, |w 1 - c₁ p|, |w 3| < 1/4096`,
  `1 < w 2 < 1 + 1/32`,
- `#704` transition-band core avoidance (`3/8 ≤ |z 1| ≤ 21/32, 1 < ‖snd4 z‖ ≤ 47/32 → Φ_sub p z ∉ core`).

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

section PreSlideSeamA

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

private abbrev S1PSSCap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

private abbrev U4sPSS : Set Euc4 := swFinalGroupA4Usub

/-- **Master Ray-Clearing & Entry-Box Dock Theorem (`s1pss_docks_clearRays_and_entryBox`)**:
Delivers all `Step1SigmaGraph4D` guarantees for `Z_out_env` PLUS `hInner_clear`, `hRay_clear`,
`hEntry_w2`, and `#704` transition-band core avoidance. -/
theorem s1pss_docks_clearRays_and_entryBox
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1PSSCap R false i} {CB_ext : ∀ i, S1PSSCap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env : Set M} (hZ_cl : IsClosed Z_out_env)
    (hZ_tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_out_env)
    (t_p lam : S2BPuncIdx Sel → ℝ) (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 → lam p / 4 + lam q / 4 < |t_p p - t_p q|) :
    let r_mid := fun i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => (G.r_col i + 1) / 2
    let r_turn := fun i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => (G.r_col i + r_mid i) / 2
    ∃ (W_cross : S2BPuncIdx Sel → Set M) (c_tot : S2BPuncIdx Sel → ℝ)
      (Φ_sub : S2BPuncIdx Sel → Euc4 → M) (U_entry : S2BPuncIdx Sel → Set M) (Z_flank : Set M),
      (∀ p, IsOpen (W_cross p)) ∧ (∀ p, W_cross p ⊆ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p) ∧
      Pairwise (Disjoint on W_cross) ∧ LocallyFinite W_cross ∧
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) U4sPSS) ∧
      (∀ p, ∀ z ∈ U4sPSS, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)) ∧
      (∀ p, Set.InjOn (Φ_sub p) U4sPSS) ∧ (∀ p, Φ_sub p '' U4sPSS ⊆ W_cross p) ∧
      Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_sub p '' U4sPSS) ∧
      LocallyFinite (fun p : S2BPuncIdx Sel => Φ_sub p '' U4sPSS) ∧
      (∀ p, ∀ z ∈ U4sPSS,
        Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1) ∧
      (∀ p, ∀ z ∈ U4sPSS, ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) → Φ_sub p z ∉ v6StepDKbB Qv) ∧
      (∀ p, ∀ z ∈ U4sPSS, 1 < ‖euc4SndCLM z‖ →
        (z 1 ≤ -(3 / 8) ∨ 69 / 200 ≤ z 1 ∨ z 2 ≤ 0 ∨ |z 3| ≤ 1 / 2 ∨ |z 2| < |z 3|) → Φ_sub p z ∉ v6StepDKbB Qv) ∧
      (∀ p, swFinalGroupA4IsB Sel p = false → Disjoint (Φ_sub p '' U4sPSS) (v6StepDKbB Qv)) ∧
      (∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
        (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) ∧
        (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
            (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u)))) ∧
      (∀ p, IsOpen (U_entry p) ∧ U_entry p ⊆ Φ_sub p '' U4sPSS) ∧
      (∀ p, (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner p.1 p.2).1).map
        ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1; rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩ ∈ U_entry p) ∧
      (∀ p, ∀ z ∈ U4sPSS, 1 < ‖euc4SndCLM z‖ →
        (∀ l : Qv.Q.S.κ, Φ_sub p z ∉ (S1.T l).stage.toThickened.thickening) ∧
        (Φ_sub p z ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
          Φ_sub p z ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env (swFinalGroupF_owner Sel (true, p)))) ∧
      (IsClosed Z_flank ∧ (∀ z, Disjoint (Set.range (G.C z).disc.core) Z_flank) ∧
        (∀ z (q : StandardHandle), G.r_col z ≤ ‖(q.1 : Euc 2)‖ → (G.C z).disc.framing q ∉ Z_flank) ∧
        (∀ p, ∀ w ∈ U4sPSS, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 ≤ ‖euc4SndCLM w‖ → Φ_sub p w ∈ Z_flank)) ∧
      (∀ p, ∀ w ∈ U4sPSS, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 ≤ ‖euc4SndCLM w‖ →
        (∀ z, Φ_sub p w ∉ Set.range (G.C z).disc.core) ∧ Φ_sub p w ∉ swFinalZeroCores G Sel ∧
        ∀ z (q : StandardHandle), G.r_col z ≤ ‖(q.1 : Euc 2)‖ → Φ_sub p w ≠ (G.C z).disc.framing q) ∧
      (∀ i : Bool × S2BPuncIdx Sel, ∀ w ∈ U4sPSS, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 < ‖euc4SndCLM w‖ →
        Φ_sub i.2 w ∈ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i ∧
        Φ_sub i.2 w ∉ swFinalE1ThinDonorUnion R ∪ Z_out_env) ∧
      (∀ p (l : Qv.Q.S.κ) (sgn : Bool) (α ρ : ℝ) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hA hB),
        S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 = .parallelTorus l sgn α ρ hα hρ0 hρ hA hB →
        ∀ (θ φ : BoundaryS1) (v : Euc 2),
          (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
          ‖v‖ ≤ 1 + c_tot p →
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap θ.1 φ.1 v) =
            (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v))) ∧
      (∀ (δ_lo : S2BPuncIdx Sel → ℝ), (∀ p, 0 < δ_lo p ∧ δ_lo p ≤ 1 / 32) →
        ∃ Ψ_sig : S2BPuncIdx Sel → SmoothEucDiffeo 4,
          let Φ_ch : S2BPuncIdx Sel → Euc4 → M := fun p => Φ_sub p ∘ (Ψ_sig p).toEquiv
          (∀ p, MapsTo (Ψ_sig p).toEquiv U4sPSS U4sPSS ∧
            MapsTo (Ψ_sig p).toEquiv.symm U4sPSS U4sPSS) ∧
          (∀ p w, (Ψ_sig p).toEquiv w 0 = w 0 ∧ (Ψ_sig p).toEquiv w 2 = w 2 ∧
            |(Ψ_sig p).toEquiv w 1 - w 1| ≤ 1 / 4096 ∧ |(Ψ_sig p).toEquiv w 3 - w 3| ≤ 1 / 4096) ∧
          (∀ p w, (‖euc4SndCLM w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3| ∨ w 2 ≤ 1 + δ_lo p / 2 ∨ 47 / 32 ≤ w 2) →
            (Ψ_sig p).toEquiv w = w ∧ Φ_ch p w = Φ_sub p w) ∧
          (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_ch p) U4sPSS) ∧
          (∀ p, ∀ z ∈ U4sPSS, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch p z) ∘ Φ_ch p) z)) ∧
          (∀ p, Set.InjOn (Φ_ch p) U4sPSS) ∧
          (∀ p, Φ_ch p '' U4sPSS = Φ_sub p '' U4sPSS) ∧
          (∀ p, ∀ z ∈ U4sPSS,
            Φ_ch p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1) ∧
          (∀ p, ∀ z ∈ U4sPSS, ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) → Φ_ch p z ∉ v6StepDKbB Qv) ∧
          (∀ p, ∀ z ∈ U4sPSS, 1 < ‖euc4SndCLM z‖ →
            (z 1 ≤ -(3 / 8) ∨ 69 / 200 ≤ z 1 ∨ z 2 ≤ 0 ∨ |z 3| ≤ 1 / 2 ∨ |z 2| < |z 3|) → Φ_ch p z ∉ v6StepDKbB Qv) ∧
          (∀ p, swFinalGroupA4IsB Sel p = false → Disjoint (Φ_ch p '' U4sPSS) (v6StepDKbB Qv)) ∧
          (∀ p, ∀ z ∈ U4sPSS, 1 < ‖euc4SndCLM z‖ →
            (∀ l : Qv.Q.S.κ, Φ_ch p z ∉ (S1.T l).stage.toThickened.thickening) ∧
            (Φ_ch p z ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
              Φ_ch p z ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env (swFinalGroupF_owner Sel (true, p)))) ∧
          (∀ p (w : Euc4), |w 0| ≤ 1 / 8 → w 1 = swFinalGroupA4CenterZ1 Sel p → 1 + δ_lo p ≤ w 2 → w 2 ≤ 45 / 32 → w 3 = 0 →
            Φ_ch p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core ∧ Φ_ch p w ∉ v6StepDKbB Qv) ∧
          (∀ p, ∀ w ∈ U4sPSS, |w 0| ≤ 1 / 8 → |w 1| ≤ 21 / 32 → 1 + δ_lo p ≤ w 2 → w 2 ≤ 45 / 32 →
            Φ_ch p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core → w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0) ∧
          (∀ p, ∀ w ∈ U4sPSS, |w 0| ≤ 1 / 8 → |w 1| ≤ 21 / 32 → |w 2| ≤ 45 / 32 → 17 / 16 ≤ ‖euc4SndCLM w‖ →
            Φ_ch p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
              w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0 ∧ 1 + 1 / 32 ≤ w 2)) ∧
      (∀ q i, Disjoint (closure (Φ_sub q '' U4sPSS)) ((G.C i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_turn i})) ∧
      (∀ p q : S2BPuncIdx Sel, p ≠ q →
        Disjoint (closure (Φ_sub q '' U4sPSS)) ((G.C (Sel.partner p.1 p.2).1).disc.core ''
          {u : ClosedD2 | ∃ r' ∈ Set.Ico (r_turn (Sel.partner p.1 p.2).1) 1, u.1 = r' • rotAngle2D (t_p p) torusBaseE0})) ∧
      (∀ p, ∃ (δ_ent : ℝ), 0 < δ_ent ∧ ∃ (hδ14 : δ_ent ≤ 1 / 4), r_turn (Sel.partner p.1 p.2).1 < 1 - δ_ent ∧
        ∀ (r' : ℝ) (hr' : r' ∈ Set.Ico (1 - δ_ent) 1),
          ∃ w ∈ U4sPSS, |w 0| < 1 / 4096 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| < 1 / 4096 ∧
            1 < w 2 ∧ w 2 < 1 + 1 / 32 ∧ |w 3| < 1 / 4096 ∧
            Φ_sub p w = (G.C (Sel.partner p.1 p.2).1).disc.core
              ⟨r' • rotAngle2D (t_p p) torusBaseE0, by
                rw [mem_closedBall_zero_iff, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one,
                  Real.norm_of_nonneg (by linarith [hδ14, hr'.1])]; exact hr'.2.le⟩) ∧
      (∀ p, ∀ z ∈ U4sPSS, |z 0| ≤ 5 / 32 → 3 / 8 ≤ |z 1| → |z 1| ≤ 21 / 32 →
        1 < ‖euc4SndCLM z‖ → ‖euc4SndCLM z‖ ≤ 47 / 32 →
        Φ_sub p z ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core) ∧
      (∀ q (s₁ s₂ r_v : ℝ) (u : Euc 2), |s₁| ≤ 3 / 16 → 3 / 8 ≤ |s₂| → |s₂| ≤ 5 / 8 → 1 ≤ r_v → r_v ≤ 17 / 16 → ‖u‖ = 1 →
        ∀ (k' : Qv.Q.S.κ) (j' : Fin (S1.C k').g), (⟨k', j'⟩ : Σ k, Fin (S1.C k).g) ≠ swFinalGroupA4Tor Sel q →
        (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2
          (if swFinalGroupA4IsB Sel q then
            torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
              (rotAngle2D (lam q * s₁) (rotAngle2D (t_p q) torusBaseE0)) ((1 + c_tot q * (r_v - 1)) • tgReflX2D false u)
          else
            torusThickMap (rotAngle2D (lam q * s₁) (rotAngle2D (t_p q) torusBaseE0))
              (rotAngle2D s₂ torusAntiE0) ((1 + c_tot q * (r_v - 1)) • u)) ∉
          (S1.t k').torusMap j' '' modelPuncturedTorus4D) ∧
      (∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), |s₁| ≤ 1 / 8 → |s₂| ≤ 11 / 16 → 1 ≤ r_v → r_v ≤ 2 → ‖u‖ = 1 →
        |r_v * u 0| ≤ 45 / 32 → (21 / 32 ≤ |s₂| ∨ 47 / 32 ≤ r_v) →
        (if swFinalGroupA4IsB Sel p then
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
            (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))
        else
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) ∉
          Set.range (G.C (Sel.partner p.1 p.2).1).disc.core) ∧
      (∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 1 / 64 ≤ |s₁| → |s₁| ≤ 1 / 8 → |s₂| ≤ 11 / 16 → 1 ≤ r_v → r_v ≤ 2 → ‖u‖ = 1 →
        (if swFinalGroupA4IsB Sel p then
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
            (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))
        else
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) ∉
          (G.C (Sel.partner p.1 p.2).1).disc.core ''
            {u' : ClosedD2 | ∃ r' ∈ Set.Ico (r_turn (Sel.partner p.1 p.2).1) 1,
              u'.1 = r' • rotAngle2D (t_p p) torusBaseE0}) ∧
      (∀ q, ∀ z ∈ s1pssKext 1,
        s1pssTarg t_p lam c_tot q z ∈ (S1.t (swFinalGroupA4Tor Sel q).1).torusOpenDom (swFinalGroupA4Tor Sel q).2) := by
  classical
  intro r_mid r_turn
  obtain ⟨W_cross, c_tot, Φ_sub, U_entry, Z_flank, ε_sh, g₁, g₃,
    hW_open, hW_base, hW_pw, hW_lf, hct, hcd, hbij, hinj, hΦW, hpw, hlf,
    hMod, hWall, hWall5, hAwall, hEval, hU_ent, hMem_ent, hExt, hZf, hFlankC, hFlankS, hParEq,
    hShData, hGraphIn, hGraphCap, hInner, hRay, hEntry, hBand, hStripK, hRimK, hOwnK, hDomK⟩ :=
    s1pss_squeezed_docks_and_graphData hFull h04A hZ_cl hZ_tori t_p lam hlam htp hsep
  have hU_open : IsOpen U4sPSS :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hc1_bd (p : S2BPuncIdx Sel) : |swFinalGroupA4CenterZ1 Sel p| ≤ 57 / 200 := by
    unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  refine ⟨W_cross, c_tot, Φ_sub, U_entry, Z_flank,
    hW_open, hW_base, hW_pw, hW_lf, hct, hcd, hbij, hinj, hΦW, hpw, hlf,
    hMod, hWall, hWall5, hAwall, hEval, hU_ent, hMem_ent, hExt, hZf, hFlankC, hFlankS, hParEq,
    ?_, hInner, hRay, hEntry, hBand,
    s1pss_strip_of_Kext hStripK, s1pss_outerRim_of_Krim hRimK, s1pss_ownRay_of_Kown hOwnK, hDomK⟩
  intro δ_lo hδ_lo
  choose Ψ_sig hΨ_maps hΨ_symm hΨ_02 hΨ_fix hΨ_disj hΨ_str hΨ_shift hΨ_mod using
    fun p => (hShData p).2.2.2.2.2.2 (δ_lo p) (hδ_lo p).1 (hδ_lo p).2
  let Φ_ch : S2BPuncIdx Sel → Euc4 → M := fun p => Φ_sub p ∘ (Ψ_sig p).toEquiv
  have hImg_eq (p : S2BPuncIdx Sel) : Φ_ch p '' U4sPSS = Φ_sub p '' U4sPSS := by
    ext x; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨(Ψ_sig p).toEquiv w, hΨ_maps p hw, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(Ψ_sig p).toEquiv.symm z, hΨ_symm p hz, by
        change Φ_sub p ((Ψ_sig p).toEquiv ((Ψ_sig p).toEquiv.symm z)) = _; rw [(Ψ_sig p).toEquiv.apply_symm_apply]⟩
  have hShift (p : S2BPuncIdx Sel) (w : Euc4) :
      |(Ψ_sig p).toEquiv w 1 - w 1| ≤ 1 / 4096 ∧ |(Ψ_sig p).toEquiv w 3 - w 3| ≤ 1 / 4096 :=
    ⟨(hΨ_shift p w).1.trans (hShData p).2.1, (hΨ_shift p w).2.trans (hShData p).2.1⟩
  have hCh_wall (p : S2BPuncIdx Sel) (z : Euc4) (hz : z ∈ U4sPSS)
      (h : (3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) : Φ_ch p z ∉ v6StepDKbB Qv := by
    rcases h with ⟨h1, h2⟩ | ⟨hgt, h3⟩
    · have hf := hΨ_disj p z (Or.inr (Or.inl h1)); change Φ_sub p ((Ψ_sig p).toEquiv z) ∉ _; rw [hf]
      exact hWall p z hz (Or.inl ⟨h1, h2⟩)
    · have hgt' : 1 < ‖euc4SndCLM ((Ψ_sig p).toEquiv z)‖ := by
        by_contra hle; push Not at hle; rw [hΨ_mod p] at hle; linarith
      by_cases h32 : 1 / 32 ≤ |z 3|
      · have hf := hΨ_disj p z (Or.inr (Or.inr (Or.inl h32))); change Φ_sub p ((Ψ_sig p).toEquiv z) ∉ _; rw [hf]
        exact hWall p z hz (Or.inr ⟨hgt, h3⟩)
      · push Not at h32
        have h3' : |(Ψ_sig p).toEquiv z 3| ≤ 1 / 2 := by
          have := abs_add_le ((Ψ_sig p).toEquiv z 3 - z 3) (z 3); rw [sub_add_cancel] at this; linarith [(hShift p z).2]
        exact hWall p ((Ψ_sig p).toEquiv z) (hΨ_maps p hz) (Or.inr ⟨hgt', h3'⟩)
  have hCh_wall5 (p : S2BPuncIdx Sel) (z : Euc4) (hz : z ∈ U4sPSS) (hgt : 1 < ‖euc4SndCLM z‖)
      (h5 : z 1 ≤ -(3 / 8) ∨ 69 / 200 ≤ z 1 ∨ z 2 ≤ 0 ∨ |z 3| ≤ 1 / 2 ∨ |z 2| < |z 3|) : Φ_ch p z ∉ v6StepDKbB Qv := by
    rcases h5 with h | h | h | h | h
    · have hf := hΨ_disj p z (Or.inr (Or.inl (by linarith [neg_le_abs (z 1)])))
      change Φ_sub p ((Ψ_sig p).toEquiv z) ∉ _; rw [hf]; exact hWall5 p z hz hgt (Or.inl h)
    · have hf : (Ψ_sig p).toEquiv z = z := hΨ_fix p z fun hB => by
        have := (abs_le.mp hB.2.1.le).2; linarith [(abs_le.mp (hc1_bd p)).2]
      change Φ_sub p ((Ψ_sig p).toEquiv z) ∉ _; rw [hf]; exact hWall5 p z hz hgt (Or.inr (Or.inl h))
    · have hf := hΨ_disj p z (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [(hδ_lo p).1])))))
      change Φ_sub p ((Ψ_sig p).toEquiv z) ∉ _; rw [hf]; exact hWall5 p z hz hgt (Or.inr (Or.inr (Or.inl h)))
    · exact hCh_wall p z hz (Or.inr ⟨hgt, h⟩)
    · have hf : (Ψ_sig p).toEquiv z = z := hΨ_fix p z fun hB => by
        have h2 : 1 < z 2 := by linarith [(hδ_lo p).1, hB.2.2.1]
        have : |z 2| = z 2 := abs_of_pos (by linarith); linarith [hB.2.2.2.2]
      change Φ_sub p ((Ψ_sig p).toEquiv z) ∉ _; rw [hf]; exact hWall5 p z hz hgt (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hZ_props (p : S2BPuncIdx Sel) (w : Euc4) (hw : w ∈ U4sPSS) (hw0 : |w 0| ≤ 1 / 8)
      (hw1 : |w 1| ≤ 21 / 32) (hgt1 : 1 < ‖euc4SndCLM w‖) :
      let z := (Ψ_sig p).toEquiv w
      z ∈ U4sPSS ∧ |z 0| ≤ 5 / 32 ∧ |z 1| ≤ 21 / 32 ∧ 1 < ‖euc4SndCLM z‖ := by
    intro z
    have hz1 : |z 1| ≤ 21 / 32 := by
      by_cases h38 : 3 / 8 ≤ |w 1|
      · have hf : z = w := hΨ_disj p w (Or.inr (Or.inl h38)); rw [hf]; exact hw1
      · push Not at h38
        have := abs_add_le (z 1 - w 1) (w 1); rw [sub_add_cancel] at this; linarith [(hShift p w).1]
    exact ⟨hΨ_maps p hw, by rw [(hΨ_02 p w).1]; linarith, hz1,
      by by_contra hle; push Not at hle; rw [hΨ_mod p] at hle; linarith⟩
  have hUniq_w (p : S2BPuncIdx Sel) (w : Euc4) (hw0 : |w 0| ≤ 1 / 8) (h2lo : 1 + δ_lo p ≤ w 2) (h2hi : w 2 ≤ 45 / 32)
      (hz1 : (Ψ_sig p).toEquiv w 1 = swFinalGroupA4CenterZ1 Sel p + g₁ p ((Ψ_sig p).toEquiv w 0, (Ψ_sig p).toEquiv w 2))
      (hz3 : (Ψ_sig p).toEquiv w 3 = g₃ p ((Ψ_sig p).toEquiv w 0, (Ψ_sig p).toEquiv w 2)) :
      w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0 := by
    have hz_eq : (Ψ_sig p).toEquiv w = (Ψ_sig p).toEquiv (WithLp.toLp 2 ![w 0, swFinalGroupA4CenterZ1 Sel p, w 2, 0]) := by
      rw [hΨ_str p w hw0 h2lo h2hi]; ext k; fin_cases k
      · exact (hΨ_02 p w).1
      · simpa [(hΨ_02 p w).1, (hΨ_02 p w).2] using hz1
      · exact (hΨ_02 p w).2
      · simpa [(hΨ_02 p w).1, (hΨ_02 p w).2] using hz3
    have hw_eq := (Ψ_sig p).toEquiv.injective hz_eq
    exact ⟨congrArg (fun v : Euc4 => v 1) hw_eq, congrArg (fun v : Euc4 => v 3) hw_eq⟩
  refine ⟨Ψ_sig, fun p => ⟨hΨ_maps p, hΨ_symm p⟩,
    fun p w => ⟨(hΨ_02 p w).1, (hΨ_02 p w).2, (hShift p w).1, (hShift p w).2⟩,
    fun p w hc => ⟨hΨ_disj p w hc, by change Φ_sub p ((Ψ_sig p).toEquiv w) = _; rw [hΨ_disj p w hc]⟩,
    fun p => (hcd p).comp (Ψ_sig p).contDiff_toFun.contMDiff.contMDiffOn (hΨ_maps p),
    fun p z hz => s1sg_comp_diffeo_bij hU_open (hcd p) (hbij p) (hΨ_maps p) hz,
    fun p x hx y hy hxy => (Ψ_sig p).toEquiv.injective (hinj p (hΨ_maps p hx) (hΨ_maps p hy) hxy),
    hImg_eq,
    fun p z hz => by change Φ_sub p ((Ψ_sig p).toEquiv z) ∈ _ ↔ _; rw [hMod p _ (hΨ_maps p hz), hΨ_mod p],
    hCh_wall, hCh_wall5,
    fun p hA => by rw [hImg_eq p]; exact hAwall p hA,
    fun p z hz hgt => hExt p ((Ψ_sig p).toEquiv z) (hΨ_maps p hz) (by by_contra hle; push Not at hle; rw [hΨ_mod p] at hle; linarith),
    ?_, ?_, ?_⟩
  · intro p w hw0 hw1 hw2_lo hw2_hi hw3
    have hw_eq : w = WithLp.toLp 2 ![w 0, swFinalGroupA4CenterZ1 Sel p, w 2, 0] := by ext k; fin_cases k <;> simp [hw1, hw3]
    have hgt1 : 1 < ‖euc4SndCLM w‖ := by
      have hsq := s1sg_snd_norm_sq w; nlinarith [(hδ_lo p).1, sq_nonneg (w 3), norm_nonneg (euc4SndCLM w)]
    have hw_u : w ∈ U4sPSS := by
      refine ⟨by linarith, by rw [hw1]; linarith [hc1_bd p], ?_⟩
      have hsq := s1sg_snd_norm_sq w; rw [hw3] at hsq; nlinarith [(hδ_lo p).1, norm_nonneg (euc4SndCLM w)]
    have hmem : Φ_ch p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core := by
      change Φ_sub p ((Ψ_sig p).toEquiv w) ∈ _; rw [hw_eq, hΨ_str p w hw0 hw2_lo hw2_hi]
      exact hGraphIn p (w 0) (w 2) (by linarith) (by linarith [(hδ_lo p).1]) (by linarith)
    exact ⟨hmem, hCh_wall p w hw_u (Or.inr ⟨hgt1, by rw [hw3]; norm_num⟩)⟩
  · intro p w hw hw0 hw1 hw2_lo hw2_hi hmem
    have hgt1 : 1 < ‖euc4SndCLM w‖ := by
      have hsq := s1sg_snd_norm_sq w; nlinarith [(hδ_lo p).1, sq_nonneg (w 3), norm_nonneg (euc4SndCLM w)]
    obtain ⟨hzu, hz0, hz1, hzgt⟩ := hZ_props p w hw hw0 hw1 hgt1
    have hcap := (hGraphCap p _ hzu hz0 hz1 hzgt hmem).2 (by rw [(hΨ_02 p w).2]; linarith [(hδ_lo p).1])
      (by rw [(hΨ_02 p w).2]; linarith)
    exact hUniq_w p w hw0 hw2_lo hw2_hi hcap.1 hcap.2
  · intro p w hw hw0 hw1 hw2_abs hge17 hmem
    obtain ⟨hzu, hz0, hz1, hzgt⟩ := hZ_props p w hw hw0 hw1 (by linarith)
    have hdiff_n : ‖euc4SndCLM ((Ψ_sig p).toEquiv w) - euc4SndCLM w‖ ≤ 1 / 4096 := by
      have hsq : ‖euc4SndCLM ((Ψ_sig p).toEquiv w) - euc4SndCLM w‖ ^ 2 = ((Ψ_sig p).toEquiv w 3 - w 3) ^ 2 := by
        rw [← map_sub, s1sg_snd_norm_sq]
        change ((Ψ_sig p).toEquiv w 2 - w 2) ^ 2 + ((Ψ_sig p).toEquiv w 3 - w 3) ^ 2 = _
        rw [(hΨ_02 p w).2]; ring
      have h3 : ((Ψ_sig p).toEquiv w 3 - w 3) ^ 2 ≤ (1 / 4096 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hShift p w).2 2
      nlinarith [norm_nonneg (euc4SndCLM ((Ψ_sig p).toEquiv w) - euc4SndCLM w)]
    have hz_n_ge : 17 / 16 - 1 / 4096 ≤ ‖euc4SndCLM ((Ψ_sig p).toEquiv w)‖ := by
      have htri := norm_le_norm_add_norm_sub (euc4SndCLM ((Ψ_sig p).toEquiv w)) (euc4SndCLM w); linarith [hdiff_n]
    have hcap := hGraphCap p _ hzu hz0 hz1 hzgt hmem
    have hw2_ge : 1 + 1 / 32 ≤ w 2 := by rw [← (hΨ_02 p w).2]; exact hcap.1 hz_n_ge
    have h2hi : w 2 ≤ 45 / 32 := (abs_le.mp hw2_abs).2
    have hgu := hcap.2 (by rw [(hΨ_02 p w).2]; linarith) (by rw [(hΨ_02 p w).2]; linarith)
    have hu := hUniq_w p w hw0 (by linarith [(hδ_lo p).2]) h2hi hgu.1 hgu.2
    exact ⟨hu.1, hu.2, hw2_ge⟩

end PreSlideSeamA

#print axioms Poincare4DModern.Core.s1pss_docks_clearRays_and_entryBox

end Poincare4DModern.Core
