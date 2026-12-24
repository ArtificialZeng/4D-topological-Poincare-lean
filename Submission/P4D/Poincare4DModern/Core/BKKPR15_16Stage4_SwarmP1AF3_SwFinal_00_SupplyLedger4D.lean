/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08F3_Canonical04ASplitPoleJoinToHP1Av34D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Supply Ledger & Direct `Poincare4DModern.Core.hP1A_v3` Closer (`SwFinal_00`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_00_SupplyLedger4D`)

Locks the single canonical 12-data + 45-Prop supply ledger directly against
`Sub24_08F3.sub24_08F3_canonical04A_join_splitPole_to_P1P2_and_controlledInvariant`
(ZERO new reductions, ZERO field renaming, ZERO field merging):

1. **`SwFinalCanonical08F2Good`** & **`swFinal_canonical08F2Good_exists`**: packages
   `SwV3BSub32Canonical04AGood` together with the 5 `Sub24_08F2` Clifford/puncture-box guarantees
   (`b_clif > 0`, donor offset `< b_clif`, thin full donor Stage-1 clearance, full `d = 1` foreign
   retained-base clearance, own top-cap framing disjointness from `sub24_08F2_donorPuncBox`).
2. **`SwFinalLedger`** (`: Prop`, parameterized by the 12 verbatim data inputs
   `C, g, R_src, u, δ, ε_p, slot, b_q, b_w, A_in, A_out, N_br` — matching `SwFinal_01.SwFinalRoom28Fields`
   and `SwV3BSub32Canonical04AGood`): holds ALL 45 verbatim Prop fields `#1–#45` directly:
   - Group A (`#1–#16`): `hg, hRsrc0, hRsrc1, hδ0, hε0, hε_le, hu_col_in, hu_col_disj, hC_inj,
     hC_punc_lower, hZeroWall, hBase_pw, hBase_lf, hBase_P1, hBase_zero, hBase_N`
   - Group B (`#17–#25`): `hRim_in, hIn_pw, hIn_lf, hIn_disj_allD, hIn_disj_ownBase,
     hIn_disj_otherBase, hIn_obs, hIn_zero, hIn_N`
   - Group C (`#26–#35`): `hSeam, hRim_out, hOut_pw, hOut_lf, hOut_disj_ownD, hOut_disj_otherD,
     hOut_disj_allBase, hOut_obs, hOut_zero, hOut_N`
   - Group D (`#36–#37`): `hIn_open_ownOut, hIn_otherOut`
   - Group E (`#38–#42`): `hD_disj_allBase, hTop_core_base, hTop_core_in, hTop_core_out, hD_N`
   - Group F (`#43–#45`): `hSlot_inj, hN_open, hN_small`
3. **`swFinal_hSupply_of_ledger`** & **`swFinal_hP1A_v3_of_ledger`**:
   1-step consumers turning `SwFinalLedger` directly into `CdxAstraV3BControlledInvariant` and
   untouched frozen **`Poincare4DModern.Core.hP1A_v3`**!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SupplyLedger

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Canonical `Sub24_08F2` package: `SwV3BSub32Canonical04AGood` plus the 5 Clifford/puncture-box
guarantees (`b_clif`, thin-full-donor Stage-1 clearance, foreign retained-base full clearance, and
own top-cap puncture-box clearance). -/
structure SwFinalCanonical08F2Good
    (r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ)
    (oc : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (Z_res : Set M)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (b_clif : Qv.Q.S.κ → ℝ) : Prop where
  h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext
  hb_clif_pos : ∀ l, 0 < b_clif l
  hOff_lt_clif : ∀ i : Bool × S2BPuncIdx Sel,
    (R i.1).num.offset i.2 < b_clif (cdxAstra25_partnerBase Sel i.2)
  hThinFull_clear_s1NoBase :
    ∀ (i : Bool × S2BPuncIdx Sel) {d : ℝ}, 0 ≤ d → d < b_clif (cdxAstra25_partnerBase Sel i.2) → d ≤ 1 →
      Disjoint (((R i.1).torus i.2).torusMap '' (torusNormalScale d '' swarmFullThickTorus4D))
        ((⋃ m : Qv.Q.S.κ, ⋃ j : Fin (S1.C m).g, (S1.t m).torusMap j '' modelPuncturedTorus4D) ∪
          s24cLocalFillUnion S1 ∪
          (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap))
  hForRet_clear_car :
    ∀ (i : Bool × S2BPuncIdx Sel) (m : Qv.Q.S.κ), m ≠ cdxAstra25_partnerBase Sel i.2 →
      Disjoint (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) (S1.B.swarmRetainedBase S1.ρ m)
  hTop_clear_puncBox :
    ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint (Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing)
        (sub24_08F2_donorPuncBox ((R i.1).torus i.2))

/-- Unconditional existence of a single canonical `SwFinalCanonical08F2Good` package for any
`Qv`-only `(r_res, ρ_user, cut_extra)`. -/
theorem swFinal_canonical08F2Good_exists
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (r_res : Qv.Q.S.κ → ℝ) (hr_pos : ∀ l, 0 < r_res l) (hr_le : ∀ l, r_res l ≤ 1 / 4)
    (ρ_user : Qv.Q.S.κ → ℝ) (hρ_user : ∀ k, 0 < ρ_user k)
    (cut_extra : Qv.Q.S.κ → ℝ) (hcut : ∀ l, 0 < cut_extra l) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
      (Z_res : Set M)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G)
      (R : Bool → CdxAstraV3BDonorFamily Sel)
      (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
        SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
      (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
        SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
      (b_clif : Qv.Q.S.κ → ℝ),
      SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif := by
  obtain ⟨oc, probe, ε, S1, sep, Z_res, G, Sel, R, CA_ext, CB_ext, b_clif,
      h04A, hb0, hoff, hthin, hfor, hpunc⟩ :=
    sub24_08F2_canonical_clifClear_04A_and_puncClear_topCaps η_fill Qv hLift hEx
      r_res hr_pos hr_le ρ_user hρ_user cut_extra hcut
  exact ⟨oc, probe, ε, S1, sep, Z_res, G, Sel, R, CA_ext, CB_ext, b_clif,
    ⟨h04A, hb0, hoff, hthin, hfor, hpunc⟩⟩

/-- **Verbatim 12-Data + 45-Prop Endgame Supply Ledger (`SwFinalLedger`)**:
`Prop`-valued ledger parameterized by the 12 verbatim data inputs (`C, g, R_src, u, δ, ε_p, slot,
b_q, b_w, A_in, A_out, N_br`) holding ALL 45 verbatim Prop fields `#1–#45` of
`Sub24_08F3.sub24_08F3_canonical04A_join_splitPole_to_P1P2_and_controlledInvariant` (zero renaming,
zero merging, zero `Type`-structure `noConfusion` overhead!). -/
structure SwFinalLedger
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    -- ========== 12 Verbatim Data Inputs ==========
    (C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    (g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ)
    (R_src : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℝ)
    (u : ∀ x, Fin (g x) → Euc 2) (δ ε_p : ∀ x, Fin (g x) → ℝ)
    (slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel)
    (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
    (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (N_br : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M) : Prop where
  -- ========== Group A (#1–#16): Base Cap `C` ==========
  /-- #1 -/
  hg : ∀ x, 1 ≤ g x
  /-- #2 -/
  hRsrc0 : ∀ x, 0 < R_src x
  /-- #3 -/
  hRsrc1 : ∀ x, R_src x < 1
  /-- #4 -/
  hδ0 : ∀ x j, 0 < δ x j
  /-- #5 -/
  hε0 : ∀ x j, 0 < ε_p x j
  /-- #6 -/
  hε_le : ∀ x j, ε_p x j ≤ 1 / 2
  /-- #7 -/
  hu_col_in : ∀ x j, ‖u x j‖ + (1 + ε_p x j) * δ x j < R_src x
  /-- #8 -/
  hu_col_disj : ∀ x, Pairwise fun j₁ j₂ =>
    (1 + ε_p x j₁) * δ x j₁ + (1 + ε_p x j₂) * δ x j₂ < ‖u x j₁ - u x j₂‖
  /-- #9 -/
  hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
    (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
  /-- #10 -/
  hC_punc_lower : ∀ x, Disjoint
    ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
    (S1.T x.1.1).stage.toThickened.thickening
  /-- #11 -/
  hZeroWall : ∀ x (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin (g x), δ x j ≤ ‖u' - u x j‖) →
    ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv
  /-- #12 -/
  hBase_pw : Pairwise (Disjoint on fun x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} =>
    (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
  /-- #13 -/
  hBase_lf : LocallyFinite (fun x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} =>
    (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
  /-- #14 -/
  hBase_P1 : ∀ x, Disjoint
    ((C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
    (swBBPush06ParBranchP1Obs sep x.1)
  /-- #15 -/
  hBase_zero : ∀ x (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
    Disjoint (Set.range (G.C y.1).disc.core)
      ((C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
  /-- #16 -/
  hBase_N : ∀ x, (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} ⊆ N_br x
  -- ========== Group B (#17–#25): Incoming Tube `A_in` ==========
  /-- #17 -/
  hRim_in : ∀ x (j : Fin (g x)) (q : attachingRegion),
    (A_in (slot x j)).F (handleToEuc4 q.1) =
      (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))
  /-- #18 -/
  hIn_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_in i).F '' cdx25B_annulus)
  /-- #19 -/
  hIn_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_in i).F '' cdx25B_annulus)
  /-- #20 -/
  hIn_disj_allD : ∀ i j : Bool × S2BPuncIdx Sel,
    Disjoint ((A_in i).F '' cdx25B_annulus)
      ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
  /-- #21 -/
  hIn_disj_ownBase : ∀ x (j : Fin (g x)),
    Disjoint ((A_in (slot x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
      ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖})
  /-- #22 -/
  hIn_disj_otherBase : ∀ x y (j : Fin (g x)), x ≠ y →
    Disjoint ((A_in (slot x j)).F '' cdx25B_annulus)
      ((C y).disc.framing '' {p : StandardHandle | ∀ l : Fin (g y), δ y l ≤ ‖(p.1 : Euc 2) - u y l‖})
  /-- #23 -/
  hIn_obs : ∀ x (j : Fin (g x)),
    Disjoint ((A_in (slot x j)).F '' cdx25B_annulus)
      (swBBPush06ParBranchP1Obs sep x.1 ∪ (S1.T x.1.1).stage.toThickened.thickening ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv)
  /-- #24 -/
  hIn_zero : ∀ (i : Bool × S2BPuncIdx Sel)
    (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
    Disjoint ((A_in i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core)
  /-- #25 -/
  hIn_N : ∀ x (j : Fin (g x)), (A_in (slot x j)).F '' cdx25B_annulus ⊆ N_br x
  -- ========== Group C (#26–#35): Outgoing Tube `A_out` ==========
  /-- #26 -/
  hSeam : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
    (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_out i).F (handleToEuc4 q.1)
  /-- #27 -/
  hRim_out : ∀ x (j : Fin (g x)) (q : attachingRegion),
    (A_out (slot x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q (slot x j)) q.1.1.1,
          tgReflX2D (b_w (slot x j)) q.1.2.1))
  /-- #28 -/
  hOut_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_out i).F '' cdx25B_annulus)
  /-- #29 -/
  hOut_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_out i).F '' cdx25B_annulus)
  /-- #30 -/
  hOut_disj_ownD : ∀ i : Bool × S2BPuncIdx Sel,
    Disjoint ((A_out i).F '' cdx25B_openAnnulus)
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
  /-- #31 -/
  hOut_disj_otherD : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
    Disjoint ((A_out i).F '' cdx25B_annulus)
      ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
  /-- #32 -/
  hOut_disj_allBase : ∀ (i : Bool × S2BPuncIdx Sel)
    (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
    Disjoint ((A_out i).F '' cdx25B_annulus)
      ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖})
  /-- #33 -/
  hOut_obs : ∀ x (j : Fin (g x)),
    Disjoint ((A_out (slot x j)).F '' cdx25B_annulus)
      (swBBPush06ParBranchP1Obs sep x.1 ∪ (S1.T x.1.1).stage.toThickened.thickening ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv)
  /-- #34 -/
  hOut_zero : ∀ (i : Bool × S2BPuncIdx Sel)
    (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
    Disjoint ((A_out i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core)
  /-- #35 -/
  hOut_N : ∀ x (j : Fin (g x)), (A_out (slot x j)).F '' cdx25B_annulus ⊆ N_br x
  -- ========== Group D (#36–#37): In-Out Exclusion ==========
  /-- #36 -/
  hIn_open_ownOut : ∀ i : Bool × S2BPuncIdx Sel,
    Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_out i).F '' cdx25B_annulus)
  /-- #37 -/
  hIn_otherOut : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
    Disjoint ((A_in i).F '' cdx25B_annulus) ((A_out j).F '' cdx25B_annulus)
  -- ========== Group E (#38–#42): Donor & Top Caps ==========
  /-- #38 -/
  hD_disj_allBase : ∀ (i : Bool × S2BPuncIdx Sel)
    (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
    Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
      ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖})
  /-- #39 -/
  hTop_core_base : ∀ (i : Bool × S2BPuncIdx Sel)
    (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
    Disjoint ((CA_ext i).disc.core '' {u' : ClosedD2 | (u' : Euc 2) ∈ OpenD2} ∪
      (CB_ext i).disc.core '' {u' : ClosedD2 | (u' : Euc 2) ∈ OpenD2})
      ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖})
  /-- #40 -/
  hTop_core_in : ∀ i j : Bool × S2BPuncIdx Sel,
    Disjoint ((CA_ext i).disc.core '' {u' : ClosedD2 | (u' : Euc 2) ∈ OpenD2} ∪
      (CB_ext i).disc.core '' {u' : ClosedD2 | (u' : Euc 2) ∈ OpenD2})
      ((A_in j).F '' cdx25B_annulus)
  /-- #41 -/
  hTop_core_out : ∀ i j : Bool × S2BPuncIdx Sel,
    Disjoint ((CA_ext i).disc.core '' {u' : ClosedD2 | (u' : Euc 2) ∈ OpenD2} ∪
      (CB_ext i).disc.core '' {u' : ClosedD2 | (u' : Euc 2) ∈ OpenD2})
      ((A_out j).F '' cdx25B_annulus)
  /-- #42 -/
  hD_N : ∀ x (j : Fin (g x)),
    ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) ⊆ N_br x
  -- ========== Group F (#43–#45): Slot & Branch Rooms ==========
  /-- #43 -/
  hSlot_inj : Function.Injective (fun p : (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}) × Fin (g x) =>
    slot p.1 p.2)
  /-- #44 -/
  hN_open : ∀ x, IsOpen (N_br x)
  /-- #45 -/
  hN_small : ∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (N_br x)

/-- Direct consumer turning any `SwFinalLedger` on `SwV3BSub32Canonical04AGood` into
`SwV3BSub32P1Good`, `SwV3BSub32P2Good`, and `∃ S2, CdxAstraV3BControlledInvariant`. -/
theorem swFinal_hSupply_of_ledger
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ}
    {R_src : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℝ}
    {u : ∀ x, Fin (g x) → Euc 2} {δ ε_p : ∀ x, Fin (g x) → ℝ}
    {slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel}
    {b_q b_w : Bool × S2BPuncIdx Sel → Bool}
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    {N_br : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M}
    (L : SwFinalLedger sep Sel R CA_ext CB_ext C g R_src u δ ε_p slot b_q b_w A_in A_out N_br) :
    (∃ (st : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x))
      (CA : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisA j₂))
      (CB : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisB j₂)),
      SwV3BSub32P1Good sep st ∧ SwV3BSub32P2Good sep st CA CB) ∧
    (∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2) :=
  sub24_08F3_canonical04A_join_splitPole_to_P1P2_and_controlledInvariant hFull h04A
    C g L.hg R_src L.hRsrc0 L.hRsrc1 u δ ε_p L.hδ0 L.hε0 L.hε_le
    L.hu_col_in L.hu_col_disj L.hC_inj L.hC_punc_lower L.hZeroWall slot L.hSlot_inj
    b_q b_w A_in A_out L.hSeam L.hRim_in L.hRim_out L.hBase_pw L.hBase_lf
    L.hIn_pw L.hIn_lf L.hOut_pw L.hOut_lf L.hIn_open_ownOut L.hIn_otherOut
    L.hIn_disj_allD L.hOut_disj_ownD L.hOut_disj_otherD L.hIn_disj_ownBase
    L.hIn_disj_otherBase L.hOut_disj_allBase L.hD_disj_allBase L.hBase_P1 L.hBase_zero
    L.hIn_obs L.hOut_obs L.hIn_zero L.hOut_zero L.hTop_core_base L.hTop_core_in
    L.hTop_core_out N_br L.hN_open L.hN_small L.hBase_N L.hIn_N L.hOut_N L.hD_N

end SupplyLedger

section RootClosure

/-- **1-Step Endgame Root Closer (`swFinal_hP1A_v3_of_ledger`)**:
Discharges untouched frozen **`Poincare4DModern.Core.hP1A_v3`** directly from any construction
of the 12 data inputs + `SwFinalLedger` on our single canonical `SwFinalCanonical08F2Good` instance! -/
theorem swFinal_hP1A_v3_of_ledger
    (hLedger :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv)
        (_hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift),
        ∃ (r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ),
          (∀ l, 0 < r_res l) ∧ (∀ l, r_res l ≤ 1 / 4) ∧
          (∀ k, 0 < ρ_user k) ∧ (∀ l, 0 < cut_extra l) ∧
          ∀ (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
            (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
            (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
            (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
            (Z_res : Set M)
            (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
              (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
            (Sel : Extra05EPunctureSelection G)
            (R : Bool → CdxAstraV3BDonorFamily Sel)
            (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
              SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
                (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
            (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
              SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
                (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
            (b_clif : Qv.Q.S.κ → ℝ),
            SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif →
            ∃ (C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
                SmoothCap4D (extra05E_sub25_parBdry x.1))
              (g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ)
              (R_src : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℝ)
              (u : ∀ x, Fin (g x) → Euc 2) (δ ε_p : ∀ x, Fin (g x) → ℝ)
              (slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel)
              (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
              (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
              (N_br : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M),
              SwFinalLedger sep Sel R CA_ext CB_ext C g R_src u δ ε_p slot b_q b_w A_in A_out N_br) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24_08F3_hP1A_v3_of_canonical04A_splitPole_supply ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨r_res, ρ_user, cut_extra, hr0, hrle, hρ0, hcut0, hMk⟩ := hLedger η_fill Qv hLift hEx
  refine ⟨r_res, ρ_user, cut_extra, hr0, hrle, hρ0, hcut0,
    fun oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif h04A hb0 hoff hthin hfor hpunc => ?_⟩
  obtain ⟨C, g, R_src, u, δ, ε_p, slot, b_q, b_w, A_in, A_out, N_br, L⟩ :=
    hMk oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif ⟨h04A, hb0, hoff, hthin, hfor, hpunc⟩
  exact (swFinal_hSupply_of_ledger hEx.toFull h04A L).2

end RootClosure

#print axioms Poincare4DModern.Core.swFinal_canonical08F2Good_exists
#print axioms Poincare4DModern.Core.swFinal_hSupply_of_ledger
#print axioms Poincare4DModern.Core.swFinal_hP1A_v3_of_ledger

end Poincare4DModern.Core
