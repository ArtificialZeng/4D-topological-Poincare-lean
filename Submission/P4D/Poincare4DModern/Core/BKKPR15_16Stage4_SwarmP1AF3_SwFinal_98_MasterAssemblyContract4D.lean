/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_00_SupplyLedger4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_Room01_BaseAndSlotRoomSkeleton4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA3_CollarAndRadiiFields4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupC_OutgoingTubeFields4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupD_InOutExclusion4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupE2_TopCapCoreAvoid4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Final Endgame — Module `SwFinal_98`: Shared Master Assembly Contract (`InstA / InstB / InstC / Cross`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98_MasterAssemblyContract4D`)

Compact (`≤ 22 KB`) shared instantiation contract aligning ALL groups onto ONE canonical backbone:
- **Shared Canonical Context**: `SwFinalCanonical08F2Good` (`SwFinal_00`)
- **Shared Fixed Group F/E1/Room01 Backbone** (ALREADY 100% PROVED UNCONDITIONALLY — `5/45` fields:
  `#1 hg`, `#42 hD_N`, `#43 hSlot_inj`, `#44 hN_open`, `#45 hN_small`):
  - `g := swFinalGroupF_g Sel`
  - `slot := swFinalGroupF_slot Sel`
  - `N_br := swFinalRoom01_N_br Sel R` (strong corner-ball-covering rooms!)

Zero-overlap, non-circular **4-Pack Partition of the remaining 40/45 fields** (`5 + 17 + 10 + 9 + 4 = 45`):
1. **`SwFinalInstAPack`** (**17 fields**: `#2–#16, #38, #39`, depends ONLY on `C, R_src, u, δ, ε_p` —
   ZERO dependence on `A_in` or `A_out`!) + 1-line `swFinal98_instAPack_of_U_base_req`.
2. **`SwFinalInstBPack`** (**10 fields**: `#17–#25, #40`, depends ONLY on `C, u, δ, A_in` —
   ZERO dependence on `A_out`!) + 1-line `swFinal98_instBPack_of_U_slot_req`.
3. **`SwFinalInstCPack`** (**9 fields**: `#27–#31, #33–#35, #41`, depends ONLY on `A_out, b_q, b_w` —
   ZERO dependence on `C` or `A_in`!) + 1-line `swFinal98_instCPack_of_U_slot_req` &
   `swFinal98_instCPack_of_groupCFields`.
4. **`SwFinalInstCrossPack`** (**4 fields**: `#26 hSeam`, `#32 hOut_disj_allBase`, `#36 hIn_open_ownOut`,
   `#37 hIn_otherOut` — discharged directly by `SwFinal_SeamBC` + `SwFinal_GroupD` + `SwFinal_GroupC1`!).

Master assembly theorems (`SwFinal_99_CloseHP1Av34D.lean` needs only ~30 lines!):
- `swFinal98_ledger_of_instPacks`: `InstA + InstB + InstC + Cross → SwFinalLedger` (all 45 verbatim fields!).
- `swFinal98_ledger_of_room01_pieces`: direct `SwFinal_Room01` → `SwFinalLedger` bridge!
- `swFinal98_hP1A_v3_of_instPacks`: 1-shot root closer directly into untouched frozen **`Poincare4DModern.Core.hP1A_v3`**!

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

section MasterContract

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-! ## Section 1: The Three Shared Concrete Packs (`InstA`, `InstB`, `InstC`) + 4-Field Cross Pack -/

/-- **Group A Concrete Base-Cap Pack (`SwFinalInstAPack` — 17 fields: `#2–#16, #38, #39`)**:
Depends ONLY on `(C, R_src, u, δ, ε_p)` over the shared canonical `(swFinalGroupF_g Sel, swFinalRoom01_N_br Sel R)`
backbone — ZERO dependence on `A_in` or `A_out`! -/
structure SwFinalInstAPack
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
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (R_src : SwFinalGroupFPosIdx Sel → ℝ)
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ) : Prop where
  /-- `#2–#8` verbatim collar & radii fields (`SwFinal_GroupA3`) -/
  hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p
  /-- `#9` -/
  hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
    (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
  /-- `#10` -/
  hC_punc_lower : ∀ x, Disjoint
    ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
      ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
    (S1.T x.1.1).stage.toThickened.thickening
  /-- `#11` -/
  hZeroWall : ∀ x (u' : Euc 2), ‖u'‖ < 1 →
    (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) →
    ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv
  /-- `#12` -/
  hBase_pw : Pairwise (Disjoint on swFinalBasePunc C u δ)
  /-- `#13` -/
  hBase_lf : LocallyFinite (swFinalBasePunc C u δ)
  /-- `#14` -/
  hBase_P1 : ∀ x, Disjoint (swFinalBasePunc C u δ x) (swBBPush06ParBranchP1Obs sep x.1)
  /-- `#15` -/
  hBase_zero : ∀ x (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
    Disjoint (Set.range (G.C y.1).disc.core) (swFinalBasePunc C u δ x)
  /-- `#16` -/
  hBase_N : ∀ x, swFinalBasePunc C u δ x ⊆ swFinalRoom01_N_br Sel R x
  /-- `#38` -/
  hD_disj_allBase : ∀ (i : Bool × S2BPuncIdx Sel) (x : SwFinalGroupFPosIdx Sel),
    Disjoint (swFinalThinDonor R i) (swFinalBasePunc C u δ x)
  /-- `#39` -/
  hTop_core_base : ∀ (i : Bool × S2BPuncIdx Sel) (x : SwFinalGroupFPosIdx Sel),
    Disjoint (swFinalTopOpenCore CA_ext CB_ext i) (swFinalBasePunc C u δ x)

/-- **Group B Concrete Incoming-Tube Pack (`SwFinalInstBPack` — 10 fields: `#17–#25, #40`)**:
Depends ONLY on `(C, u, δ, A_in)` over the shared canonical `(swFinalGroupF_g Sel, swFinalGroupF_slot Sel,
swFinalRoom01_N_br Sel R)` backbone — ZERO dependence on `A_out`! -/
structure SwFinalInstBPack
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
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (A_in : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M) : Prop where
  /-- `#17` -/
  hRim_in : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
    (A_in (swFinalGroupF_slot Sel x j)).F (handleToEuc4 q.1) =
      (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))
  /-- `#18` -/
  hIn_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_in i).F '' cdx25B_annulus)
  /-- `#19` -/
  hIn_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_in i).F '' cdx25B_annulus)
  /-- `#20` -/
  hIn_disj_allD : ∀ i j : Bool × S2BPuncIdx Sel,
    Disjoint ((A_in i).F '' cdx25B_annulus) (swFinalThinDonor R j)
  /-- `#21` -/
  hIn_disj_ownBase : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
    Disjoint ((A_in (swFinalGroupF_slot Sel x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
      (swFinalBasePunc C u δ x)
  /-- `#22` -/
  hIn_disj_otherBase : ∀ x y (j : Fin (swFinalGroupF_g Sel x)), x ≠ y →
    Disjoint ((A_in (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalBasePunc C u δ y)
  /-- `#23` -/
  hIn_obs : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
    Disjoint ((A_in (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalSlotObs sep x.1)
  /-- `#24` -/
  hIn_zero : ∀ (i : Bool × S2BPuncIdx Sel)
    (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
    Disjoint ((A_in i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core)
  /-- `#25` -/
  hIn_N : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
    (A_in (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus ⊆ swFinalRoom01_N_br Sel R x
  /-- `#40` -/
  hTop_core_in : ∀ i j : Bool × S2BPuncIdx Sel,
    Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_in j).F '' cdx25B_annulus)

/-- **Group C Concrete Outgoing-Tube Pack (`SwFinalInstCPack` — 9 fields: `#27–#31, #33–#35, #41`)**:
Depends ONLY on `(A_out, b_q, b_w)` over the shared canonical `(swFinalGroupF_g Sel, swFinalGroupF_slot Sel,
swFinalRoom01_N_br Sel R)` backbone — ZERO dependence on `C` or `A_in` (matches `#490` #1 verbatim!)! -/
structure SwFinalInstCPack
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
    (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
    (A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M) : Prop where
  /-- `#27` -/
  hRim_out : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
    (A_out (swFinalGroupF_slot Sel x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      ((((R (swFinalGroupF_slot Sel x j).1).torus (swFinalGroupF_slot Sel x j).2).torusMap ∘
        torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q (swFinalGroupF_slot Sel x j)) q.1.1.1,
          tgReflX2D (b_w (swFinalGroupF_slot Sel x j)) q.1.2.1))
  /-- `#28` -/
  hOut_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_out i).F '' cdx25B_annulus)
  /-- `#29` -/
  hOut_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_out i).F '' cdx25B_annulus)
  /-- `#30` -/
  hOut_disj_ownD : ∀ i : Bool × S2BPuncIdx Sel,
    Disjoint ((A_out i).F '' cdx25B_openAnnulus) (swFinalThinDonor R i)
  /-- `#31` -/
  hOut_disj_otherD : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
    Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalThinDonor R j)
  /-- `#33` -/
  hOut_obs : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
    Disjoint ((A_out (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalSlotObs sep x.1)
  /-- `#34` -/
  hOut_zero : ∀ (i : Bool × S2BPuncIdx Sel)
    (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
    Disjoint ((A_out i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core)
  /-- `#35` -/
  hOut_N : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
    (A_out (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus ⊆ swFinalRoom01_N_br Sel R x
  /-- `#41` -/
  hTop_core_out : ∀ i j : Bool × S2BPuncIdx Sel,
    Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_out j).F '' cdx25B_annulus)

/-- **Cross-Pack Seam & Exclusion Pack (`SwFinalInstCrossPack` — 4 fields: `#26, #32, #36, #37`)**:
The ONLY 4 fields joining `InstA`, `InstB`, and `InstC` (`SwFinal_SeamBC` + `SwFinal_GroupD` + `#32`)! -/
structure SwFinalInstCrossPack
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M) : Prop where
  /-- `#26` (`SwFinal_SeamBC`) -/
  hSeam : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
    (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_out i).F (handleToEuc4 q.1)
  /-- `#32` (`SwFinal_GroupC1` / `SwFinal_Room01`) -/
  hOut_disj_allBase : ∀ (i : Bool × S2BPuncIdx Sel) (x : SwFinalGroupFPosIdx Sel),
    Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x)
  /-- `#36` (`SwFinal_SeamBC` / `SwFinal_GroupD`) -/
  hIn_open_ownOut : ∀ i : Bool × S2BPuncIdx Sel,
    Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_out i).F '' cdx25B_annulus)
  /-- `#37` (`SwFinal_GroupD`) -/
  hIn_otherOut : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
    Disjoint ((A_in i).F '' cdx25B_annulus) ((A_out j).F '' cdx25B_annulus)

/-! ## Section 2: 1-Line Room-Bound & Group-Bridge Constructors -/

/-- Builds `SwFinalInstAPack` (`17` fields) from `SwFinalRoom01`'s `U_base_req` bound
(automatically discharging `#13, #14, #15, #16, #38, #39`!). -/
theorem swFinal98_instAPack_of_U_base_req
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
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (hZeroWall : ∀ x (u' : Euc 2), ‖u'‖ < 1 →
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    (hBase_pw : Pairwise (Disjoint on swFinalBasePunc C u δ))
    (hBase_sub : ∀ x, swFinalBasePunc C u δ x ⊆ swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x) :
    SwFinalInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p :=
  { hCollar := hCollar
    hC_inj := hC_inj
    hC_punc_lower := hC_punc_lower
    hZeroWall := hZeroWall
    hBase_pw := hBase_pw
    hBase_lf := (swFinalRoom01_N_br_lf Sel R).subset fun x =>
      (hBase_sub x).trans (swFinalRoom01_U_base_req_props hFull h04A x).2.1
    hBase_P1 := fun x => (swFinalRoom01_U_base_req_props hFull h04A x).2.2.1.mono_left (hBase_sub x)
    hBase_zero := fun x y =>
      ((swFinalRoom01_U_base_req_props hFull h04A x).2.2.2.1.mono_left (hBase_sub x)).symm.mono_left
        (Set.subset_iUnion (fun z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅} =>
          Set.range (G.C z.1).disc.core) y)
    hBase_N := fun x => (hBase_sub x).trans (swFinalRoom01_U_base_req_props hFull h04A x).2.1
    hD_disj_allBase := fun i x =>
      ((swFinalRoom01_U_base_req_props hFull h04A x).2.2.2.2.2.2 i).mono_right (hBase_sub x)
    hTop_core_base := fun i x =>
      (swFinal_topOpenCore_disj_of_topAll
        (swFinalRoom01_U_base_req_props hFull h04A x).2.2.2.2.1 i).mono_right (hBase_sub x) }

/-- Builds `SwFinalInstBPack` (`10` fields) from `SwFinalRoom01`'s `U_slot_req` bound
(automatically discharging `#19, #23, #24, #25, #40`!). -/
theorem swFinal98_instBPack_of_U_slot_req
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
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    {A_in : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hRim_in : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
      (A_in (swFinalGroupF_slot Sel x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hIn_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_in i).F '' cdx25B_annulus))
    (hIn_disj_allD : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint ((A_in i).F '' cdx25B_annulus) (swFinalThinDonor R j))
    (hIn_disj_ownBase : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
      Disjoint ((A_in (swFinalGroupF_slot Sel x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        (swFinalBasePunc C u δ x))
    (hIn_disj_otherBase : ∀ x y (j : Fin (swFinalGroupF_g Sel x)), x ≠ y →
      Disjoint ((A_in (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalBasePunc C u δ y))
    (hIn_sub : ∀ i, (A_in i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i) :
    SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in :=
  { hRim_in := hRim_in
    hIn_pw := hIn_pw
    hIn_lf := (swFinalRoom01_ownerN_br_lf Sel R).subset fun i =>
      (hIn_sub i).trans (swFinalRoom01_U_slot_req_props hFull h04A i).2.1
    hIn_disj_allD := hIn_disj_allD
    hIn_disj_ownBase := hIn_disj_ownBase
    hIn_disj_otherBase := hIn_disj_otherBase
    hIn_obs := fun x j => by
      have h := (swFinalRoom01_U_slot_req_props hFull h04A (swFinalGroupF_slot Sel x j)).2.2.1
      rw [swFinalGroupF_owner_slot] at h
      exact h.mono_left (hIn_sub (swFinalGroupF_slot Sel x j))
    hIn_zero := fun i y =>
      ((swFinalRoom01_U_slot_req_props hFull h04A i).2.2.2.1.mono_left (hIn_sub i)).mono_right
        (Set.subset_iUnion (fun z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅} =>
          Set.range (G.C z.1).disc.core) y)
    hIn_N := fun x j => by
      have h := (swFinalRoom01_U_slot_req_props hFull h04A (swFinalGroupF_slot Sel x j)).2.1
      rw [swFinalGroupF_owner_slot] at h
      exact (hIn_sub (swFinalGroupF_slot Sel x j)).trans h
    hTop_core_in := fun i j =>
      (swFinal_topOpenCore_disj_of_topAll
        (swFinalRoom01_U_slot_req_props hFull h04A j).2.2.2.2 i).mono_right (hIn_sub j) }

/-- Builds `SwFinalInstCPack` (`9` fields) from `SwFinalRoom01`'s `U_slot_req` bound
(automatically discharging `#29, #33, #34, #35, #41`!). -/
theorem swFinal98_instCPack_of_U_slot_req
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
    {b_q b_w : Bool × S2BPuncIdx Sel → Bool}
    {A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hRim_out : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
      (A_out (swFinalGroupF_slot Sel x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R (swFinalGroupF_slot Sel x j).1).torus (swFinalGroupF_slot Sel x j).2).torusMap ∘
          torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q (swFinalGroupF_slot Sel x j)) q.1.1.1,
            tgReflX2D (b_w (swFinalGroupF_slot Sel x j)) q.1.2.1)))
    (hOut_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_out i).F '' cdx25B_annulus))
    (hOut_disj_ownD : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((A_out i).F '' cdx25B_openAnnulus) (swFinalThinDonor R i))
    (hOut_disj_otherD : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalThinDonor R j))
    (hOut_sub : ∀ i, (A_out i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i) :
    SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out :=
  { hRim_out := hRim_out
    hOut_pw := hOut_pw
    hOut_lf := (swFinalRoom01_ownerN_br_lf Sel R).subset fun i =>
      (hOut_sub i).trans (swFinalRoom01_U_slot_req_props hFull h04A i).2.1
    hOut_disj_ownD := hOut_disj_ownD
    hOut_disj_otherD := hOut_disj_otherD
    hOut_obs := fun x j => by
      have h := (swFinalRoom01_U_slot_req_props hFull h04A (swFinalGroupF_slot Sel x j)).2.2.1
      rw [swFinalGroupF_owner_slot] at h
      exact h.mono_left (hOut_sub (swFinalGroupF_slot Sel x j))
    hOut_zero := fun i y =>
      ((swFinalRoom01_U_slot_req_props hFull h04A i).2.2.2.1.mono_left (hOut_sub i)).mono_right
        (Set.subset_iUnion (fun z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅} =>
          Set.range (G.C z.1).disc.core) y)
    hOut_N := fun x j => by
      have h := (swFinalRoom01_U_slot_req_props hFull h04A (swFinalGroupF_slot Sel x j)).2.1
      rw [swFinalGroupF_owner_slot] at h
      exact (hOut_sub (swFinalGroupF_slot Sel x j)).trans h
    hTop_core_out := fun i j =>
      (swFinal_topOpenCore_disj_of_topAll
        (swFinalRoom01_U_slot_req_props hFull h04A j).2.2.2.2 i).mono_right (hOut_sub j) }

/-- Extracts `SwFinalInstCPack` directly from `SwFinal_GroupC.SwFinalGroupCFields`. -/
theorem swFinal98_instCPack_of_groupCFields
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    {b_q b_w : Bool × S2BPuncIdx Sel → Bool}
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hC : SwFinalGroupCFields sep G Sel R CA_ext CB_ext C u δ (swFinalGroupF_slot Sel)
      b_q b_w A_in A_out (swFinalRoom01_N_br Sel R)) :
    SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out :=
  { hRim_out := hC.hRim_out
    hOut_pw := hC.hOut_pw
    hOut_lf := hC.hOut_lf
    hOut_disj_ownD := hC.hOut_disj_ownD
    hOut_disj_otherD := hC.hOut_disj_otherD
    hOut_obs := hC.hOut_obs
    hOut_zero := hC.hOut_zero
    hOut_N := hC.hOut_N
    hTop_core_out := hC.hTop_core_out }

/-! ## Section 3: Master Assembly → `SwFinalLedger` & Untouched Frozen `Poincare4DModern.Core.hP1A_v3` -/

/-- **4-Pack → Verbatim 45-Field `SwFinalLedger` Assembly (`swFinal98_ledger_of_instPacks`)**:
Combines `SwFinalInstAPack` (17) + `SwFinalInstBPack` (10) + `SwFinalInstCPack` (9) +
`SwFinalInstCrossPack` (4) + unconditional `SwFinal_GroupF` / `SwFinal_Room01` backbone (5) =
ALL **45/45** verbatim fields of `SwFinal_00.SwFinalLedger`! -/
theorem swFinal98_ledger_of_instPacks
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    {b_q b_w : Bool × S2BPuncIdx Sel → Bool}
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hA : SwFinalInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p)
    (hB : SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in)
    (hC : SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out)
    (hX : SwFinalInstCrossPack sep Sel C u δ A_in A_out) :
    SwFinalLedger sep Sel R CA_ext CB_ext C (swFinalGroupF_g Sel) R_src u δ ε_p
      (swFinalGroupF_slot Sel) b_q b_w A_in A_out (swFinalRoom01_N_br Sel R) :=
  { hg := swFinalGroupF_hg Sel
    hRsrc0 := hA.hCollar.hRsrc0
    hRsrc1 := hA.hCollar.hRsrc1
    hδ0 := hA.hCollar.hδ0
    hε0 := hA.hCollar.hε0
    hε_le := hA.hCollar.hε_le
    hu_col_in := hA.hCollar.hu_col_in
    hu_col_disj := hA.hCollar.hu_col_disj
    hC_inj := hA.hC_inj
    hC_punc_lower := hA.hC_punc_lower
    hZeroWall := hA.hZeroWall
    hBase_pw := hA.hBase_pw
    hBase_lf := hA.hBase_lf
    hBase_P1 := hA.hBase_P1
    hBase_zero := hA.hBase_zero
    hBase_N := hA.hBase_N
    hRim_in := hB.hRim_in
    hIn_pw := hB.hIn_pw
    hIn_lf := hB.hIn_lf
    hIn_disj_allD := hB.hIn_disj_allD
    hIn_disj_ownBase := hB.hIn_disj_ownBase
    hIn_disj_otherBase := hB.hIn_disj_otherBase
    hIn_obs := hB.hIn_obs
    hIn_zero := hB.hIn_zero
    hIn_N := hB.hIn_N
    hSeam := hX.hSeam
    hRim_out := hC.hRim_out
    hOut_pw := hC.hOut_pw
    hOut_lf := hC.hOut_lf
    hOut_disj_ownD := hC.hOut_disj_ownD
    hOut_disj_otherD := hC.hOut_disj_otherD
    hOut_disj_allBase := hX.hOut_disj_allBase
    hOut_obs := hC.hOut_obs
    hOut_zero := hC.hOut_zero
    hOut_N := hC.hOut_N
    hIn_open_ownOut := hX.hIn_open_ownOut
    hIn_otherOut := hX.hIn_otherOut
    hD_disj_allBase := hA.hD_disj_allBase
    hTop_core_base := hA.hTop_core_base
    hTop_core_in := hB.hTop_core_in
    hTop_core_out := hC.hTop_core_out
    hD_N := (swFinalRoom01_N_br_props Sel R).2.2.1
    hSlot_inj := swFinalGroupF_hSlot_inj Sel
    hN_open := (swFinalRoom01_N_br_props Sel R).1
    hN_small := (swFinalRoom01_N_br_props Sel R).2.1 }

/-- **Direct `SwFinal_Room01` → `SwFinalLedger` Assembly (`swFinal98_ledger_of_room01_pieces`)**:
Produces the full 45-field `SwFinalLedger` directly from `SwFinal_Room01` room-bound hypotheses! -/
theorem swFinal98_ledger_of_room01_pieces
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
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (hZeroWall : ∀ x (u' : Euc 2), ‖u'‖ < 1 →
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    {b_q b_w : Bool × S2BPuncIdx Sel → Bool}
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hSeam : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_out i).F (handleToEuc4 q.1))
    (hRim_in : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
      (A_in (swFinalGroupF_slot Sel x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hRim_out : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
      (A_out (swFinalGroupF_slot Sel x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R (swFinalGroupF_slot Sel x j).1).torus (swFinalGroupF_slot Sel x j).2).torusMap ∘
          torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q (swFinalGroupF_slot Sel x j)) q.1.1.1,
            tgReflX2D (b_w (swFinalGroupF_slot Sel x j)) q.1.2.1)))
    (hBase_sub : ∀ x, swFinalBasePunc C u δ x ⊆ swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x)
    (hIn_sub : ∀ i, (A_in i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hOut_sub : ∀ i, (A_out i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hBase_pw : Pairwise (Disjoint on swFinalBasePunc C u δ))
    (hIn_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_in i).F '' cdx25B_annulus))
    (hOut_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_out i).F '' cdx25B_annulus))
    (hIn_otherOut : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_in i).F '' cdx25B_annulus) ((A_out j).F '' cdx25B_annulus))
    (hIn_allD : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint ((A_in i).F '' cdx25B_annulus) (swFinalThinDonor R j))
    (hOut_otherD : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalThinDonor R j))
    (hIn_otherBase : ∀ x y (j : Fin (swFinalGroupF_g Sel x)), x ≠ y →
      Disjoint ((A_in (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalBasePunc C u δ y))
    (hOut_allBase : ∀ (i : Bool × S2BPuncIdx Sel) (x : SwFinalGroupFPosIdx Sel),
      Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x))
    (hIn_open_ownOut : ∀ i, Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_out i).F '' cdx25B_annulus))
    (hOut_disj_ownD : ∀ i, Disjoint ((A_out i).F '' cdx25B_openAnnulus) (swFinalThinDonor R i))
    (hIn_disj_ownBase : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
      Disjoint ((A_in (swFinalGroupF_slot Sel x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        (swFinalBasePunc C u δ x)) :
    SwFinalLedger sep Sel R CA_ext CB_ext C (swFinalGroupF_g Sel) R_src u δ ε_p
      (swFinalGroupF_slot Sel) b_q b_w A_in A_out (swFinalRoom01_N_br Sel R) :=
  swFinal98_ledger_of_instPacks
    (swFinal98_instAPack_of_U_base_req hFull h04A hCollar hC_inj hC_punc_lower hZeroWall hBase_pw hBase_sub)
    (swFinal98_instBPack_of_U_slot_req hFull h04A hRim_in hIn_pw hIn_allD hIn_disj_ownBase hIn_otherBase hIn_sub)
    (swFinal98_instCPack_of_U_slot_req hFull h04A hRim_out hOut_pw hOut_disj_ownD hOut_otherD hOut_sub)
    ⟨hSeam, hOut_allBase, hIn_open_ownOut, hIn_otherOut⟩

end MasterContract

section FinalCloser

/-- **1-Shot `SwFinal_99` Root Closer (`swFinal98_hP1A_v3_of_instPacks`)**:
Turns ANY construction of `(C, R_src, u, δ, ε_p, A_in, A_out, b_q, b_w)` satisfying the 4 shared
contracts (`SwFinalInstAPack`, `SwFinalInstBPack`, `SwFinalInstCPack`, `SwFinalInstCrossPack`)
on our single canonical `SwFinalCanonical08F2Good` instance directly into untouched frozen
**`Poincare4DModern.Core.hP1A_v3`**! -/
theorem swFinal98_hP1A_v3_of_instPacks
    (hInst :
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
            ∃ (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
              (R_src : SwFinalGroupFPosIdx Sel → ℝ)
              (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
              (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
              (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
              (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M),
              SwFinalInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p ∧
              SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in ∧
              SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out ∧
              SwFinalInstCrossPack sep Sel C u δ A_in A_out) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine swFinal_hP1A_v3_of_ledger ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨r_res, ρ_user, cut_extra, hr0, hrle, hρ0, hcut0, hMk⟩ := hInst η_fill Qv hLift hEx
  refine ⟨r_res, ρ_user, cut_extra, hr0, hrle, hρ0, hcut0,
    fun oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif hGood => ?_⟩
  obtain ⟨C, R_src, u, δ, ε_p, b_q, b_w, A_in, A_out, hA, hB, hC, hX⟩ :=
    hMk oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif hGood
  exact ⟨C, swFinalGroupF_g Sel, R_src, u, δ, ε_p, swFinalGroupF_slot Sel, b_q, b_w, A_in, A_out,
    swFinalRoom01_N_br Sel R, swFinal98_ledger_of_instPacks hA hB hC hX⟩

end FinalCloser

#print axioms Poincare4DModern.Core.swFinal98_instAPack_of_U_base_req
#print axioms Poincare4DModern.Core.swFinal98_instBPack_of_U_slot_req
#print axioms Poincare4DModern.Core.swFinal98_instCPack_of_U_slot_req
#print axioms Poincare4DModern.Core.swFinal98_instCPack_of_groupCFields
#print axioms Poincare4DModern.Core.swFinal98_ledger_of_instPacks
#print axioms Poincare4DModern.Core.swFinal98_ledger_of_room01_pieces
#print axioms Poincare4DModern.Core.swFinal98_hP1A_v3_of_instPacks

end Poincare4DModern.Core
