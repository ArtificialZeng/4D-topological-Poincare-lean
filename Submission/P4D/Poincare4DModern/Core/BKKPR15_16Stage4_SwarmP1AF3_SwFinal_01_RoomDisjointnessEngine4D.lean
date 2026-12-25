/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08F3_Canonical04ASplitPoleJoinToHP1Av34D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Final Endgame — Module `SwFinal_01`: Room-Containment Disjointness Engine (`join_of_rooms`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_01_RoomDisjointnessEngine4D`)

Compact (`≤ 22 KB`), zero-boilerplate room-containment engine deducing ALL **28** global separation,
local-finiteness, obstacle-clearance, top-cap-avoidance, and branch-envelope fields of
`Sub24_08F3.sub24_08F3_canonical04A_join_splitPole_to_P1P2_and_controlledInvariant` in ONE SHOT from
per-branch / per-slot room axioms `(N_br, W_base, W_in, W_out, W_D)` + 4 piece-in-room inclusions +
only the 3 unavoidable same-seam local relations (`hIn_open_ownOut`, `hOut_disj_ownD`, `hIn_disj_ownBase`):

1. **Topological Room & LF Builders (for Groups A–F)**:
   - `swFinal_exists_pairwiseDisjoint_lf_openRooms`: expands any closed pairwise-disjoint locally-finite
     family `K a ⊆ U_req a` into open pairwise-disjoint locally-finite rooms `K a ⊆ W a ⊆ U_req a`.
   - `swFinal_locallyFinite_of_branchRooms`: automatic `LocallyFinite` for any `Ipos`-indexed family of
     bounded control diameter meeting `(S1.T x.1.1).stage.toThickened.thickening`.
   - `swFinal_locallyFinite_of_slotRooms`: automatic `LocallyFinite` for any `Bool × S2BPuncIdx Sel`
     family of bounded control diameter meeting `(Qv.Q.cornerChart (partnerBase i.2)).chart.imgBall`.
   - `swFinal_topOpenCore_disj_of_topAll`: turns `Disjoint S TopAll` into `∀ i, Disjoint (TopOpenCore i) S`.
2. **`SwFinalRoomPack` & `swFinal_roomPack_of_slotRooms`**:
   Minimal room-level contract (supporting BOTH general `(W_base, W_in, W_out, W_D)` rooms AND a single
   unified pairwise-disjoint locally-finite slot corridor `W_slot : J → Set M`!).
3. **`SwFinalRoom28Fields` & `swFinal_join_of_rooms`**:
   Deduces ALL 28 global separation / LF / obstacle / top-cap / room-containment fields simultaneously!
4. **`swFinal_controlledInvariant_of_roomPack`**:
   Direct 1-shot kernel-verified plug-in to `Sub24_08F3.sub24_08F3_canonical04A_join_splitPole_to_P1P2_and_controlledInvariant`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

section RoomEngine

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-! ## Section 1: Transparent Carrier & Obstacle Abbreviations -/

/-- Punctured positive-branch base carrier matching `Sub24_08F3` verbatim. -/
abbrev swFinalBasePunc
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ}
    (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}) : Set M :=
  (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}

/-- Thinned literal `d = 1/2` donor carrier matching `Sub24_08F3` verbatim. -/
abbrev swFinalThinDonor
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (i : Bool × S2BPuncIdx Sel) : Set M :=
  (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D

/-- Open 2D top-cap cores for slot `i` matching `Sub24_08F3` verbatim. -/
abbrev swFinalTopOpenCore
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {R : Bool → CdxAstraV3BDonorFamily Sel}
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (i : Bool × S2BPuncIdx Sel) : Set M :=
  (CA_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
    (CB_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}

/-- Closed union of ALL donor top-cap framings (`SwV3BSub32_04B.swV3BSub32_04B_topAll_isClosed_and_clear`). -/
abbrev swFinalTopAll
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {R : Bool → CdxAstraV3BDonorFamily Sel}
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)) : Set M :=
  ⋃ i : Bool × S2BPuncIdx Sel, Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing

/-- Closed union of all zero-puncture original cap cores. -/
abbrev swFinalZeroCores
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G) : Set M :=
  ⋃ y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅},
    Set.range (G.C y.1).disc.core

/-- Per-branch tube obstacle matching `Sub24_08F3`'s `hIn_obs` / `hOut_obs` verbatim. -/
abbrev swFinalSlotObs
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Set M :=
  swBBPush06ParBranchP1Obs sep x ∪ (S1.T x.1).stage.toThickened.thickening ∪
    stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv

/-! ## Section 2: Topological Open-Room & Automatic Local-Finiteness Builders -/

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Open Pairwise-Disjoint Locally-Finite Room Expansion (`swFinal_exists_pairwiseDisjoint_lf_openRooms`)**:
Expands any closed, pairwise-disjoint, locally-finite family `K : α → Set M` inside open ambient
bounds `U_req : α → Set M` (`K a ⊆ U_req a`) into **open, pairwise-disjoint, locally-finite** rooms
`W : α → Set M` satisfying `K a ⊆ W a ⊆ U_req a`. -/
theorem swFinal_exists_pairwiseDisjoint_lf_openRooms
    {α : Type*} (K U_req : α → Set M)
    (hK_cl : ∀ a, IsClosed (K a))
    (hK_pw : Pairwise (Disjoint on K))
    (hK_lf : LocallyFinite K)
    (hU_open : ∀ a, IsOpen (U_req a))
    (hK_sub : ∀ a, K a ⊆ U_req a) :
    ∃ W : α → Set M,
      (∀ a, IsOpen (W a)) ∧
      (∀ a, K a ⊆ W a) ∧
      (∀ a, W a ⊆ U_req a) ∧
      Pairwise (Disjoint on W) ∧
      LocallyFinite W := by
  obtain ⟨U_sep, hUsep_open, hK_Usep, hUsep_pw⟩ :=
    swRSplice_pairwise_disjoint_open_nhds hK_cl hK_pw hK_lf
  obtain ⟨U_lf, hUlf_open, hK_Ulf, hUlf_lf⟩ :=
    exists_locallyFinite_open_expansion K hK_lf
  refine ⟨fun a => U_sep a ∩ U_lf a ∩ U_req a,
    fun a => ((hUsep_open a).inter (hUlf_open a)).inter (hU_open a),
    fun a => subset_inter (subset_inter (hK_Usep a) (hK_Ulf a)) (hK_sub a),
    fun _ => inter_subset_right,
    fun a b hab => (hUsep_pw hab).mono (inter_subset_left.trans inter_subset_left)
      (inter_subset_left.trans inter_subset_left),
    hUlf_lf.subset fun _ => inter_subset_left.trans inter_subset_right⟩

/-- **Automatic Branch-Room Local Finiteness (`swFinal_locallyFinite_of_branchRooms`)**:
Any `Ipos`-indexed family `S` of bounded control diameter meeting `(S1.T x.1.1).stage.toThickened.thickening`
(e.g., `N_br`, `W_base`, or `BasePunc`) is **automatically `LocallyFinite`**! -/
theorem swFinal_locallyFinite_of_branchRooms
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {η : ControlRadius}
    {S : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M}
    (hMeet : ∀ x, (S x ∩ (S1.T x.1.1).stage.toThickened.thickening).Nonempty)
    (hSmall : ∀ x, HasControlDiameter r η (S x)) :
    LocallyFinite S := by
  let Ipos := {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}
  let π : Ipos → Qv.Q.S.κ := fun x => x.1.1
  have hFin : ∀ k : Qv.Q.S.κ, (π ⁻¹' {k}).Finite := fun k => by
    let e : (π ⁻¹' {k} : Set Ipos) →
        Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus :=
      fun ⟨x, hx⟩ => by
        have hk : x.1.1 = k := hx
        exact hk ▸ x.1.2.1
    have he_inj : Function.Injective e := by
      rintro ⟨⟨⟨k₁, ⟨c₁, h₁⟩⟩, hp₁⟩, hx₁⟩ ⟨⟨⟨k₂, ⟨c₂, h₂⟩⟩, hp₂⟩, hx₂⟩ hEq
      have hk₁ : k₁ = k := hx₁
      have hk₂ : k₂ = k := hx₂
      subst hk₁; subst hk₂
      have hc : c₁ = c₂ := hEq
      subst hc; rfl
    exact Set.finite_coe_iff.mp (Finite.of_injective e he_inj)
  exact extra05E_lf_of_finite_fiber_and_control P.continuous_r P.proper_r π hFin
    (s2b_stage1_thickening_lf S1) hMeet hSmall

/-- **Automatic Slot-Room Local Finiteness (`swFinal_locallyFinite_of_slotRooms`)**:
Any `Bool × S2BPuncIdx Sel`-indexed family `S` of bounded control diameter meeting the partner corner
ball `(Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgBall` is **automatically `LocallyFinite`**! -/
theorem swFinal_locallyFinite_of_slotRooms
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    {η : ControlRadius}
    {S : Bool × S2BPuncIdx Sel → Set M}
    (hMeet : ∀ i : Bool × S2BPuncIdx Sel,
      (S i ∩ (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgBall).Nonempty)
    (hSmall : ∀ i : Bool × S2BPuncIdx Sel, HasControlDiameter r η (S i)) :
    LocallyFinite S := by
  let J := Bool × S2BPuncIdx Sel
  let π : J → Qv.Q.S.κ := fun i => cdxAstra25_partnerBase Sel i.2
  have hFin : ∀ k : Qv.Q.S.κ, (π ⁻¹' {k}).Finite := fun k =>
    ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (partnerBase_finite Sel k)).subset
      fun _ h => ⟨Set.mem_univ _, h⟩
  exact extra05E_lf_of_finite_fiber_and_control P.continuous_r P.proper_r π hFin
    Qv.swarm_corner_balls_lf hMeet hSmall

/-- Unpacks `Disjoint S (swFinalTopAll CA_ext CB_ext)` into open-core disjointness for every slot `i`. -/
theorem swFinal_topOpenCore_disj_of_topAll
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {S : Set M} (hS : Disjoint S (swFinalTopAll CA_ext CB_ext)) (i : Bool × S2BPuncIdx Sel) :
    Disjoint (swFinalTopOpenCore CA_ext CB_ext i) S := by
  refine hS.symm.mono_left ?_
  refine (Set.union_subset_union
    ((Set.image_subset_range _ _).trans (CA_ext i).disc.range_core_subset)
    ((Set.image_subset_range _ _).trans (CB_ext i).disc.range_core_subset)).trans ?_
  exact Set.subset_iUnion (fun k : Bool × S2BPuncIdx Sel =>
    Set.range (CA_ext k).disc.framing ∪ Set.range (CB_ext k).disc.framing) i

/-! ## Section 3: Unified Room-Pack Contract & 28-Field `swFinal_join_of_rooms` Engine -/

/-- Minimal `Prop`-valued room-level contract for `(N_br, W_base, W_in, W_out, W_D)`:
only cross-room disjointness (ZERO impossible same-seam disjointness!) + room-level LF/obstacle/top-cap
clearances + room-in-`N_br` containment. -/
structure SwFinalRoomPack
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    {R : Bool → CdxAstraV3BDonorFamily Sel}
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    {g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ}
    (slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel)
    (N_br W_base : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M)
    (W_in W_out W_D : Bool × S2BPuncIdx Sel → Set M) : Prop where
  hWbase_pw : Pairwise (Disjoint on W_base)
  hWbase_lf : LocallyFinite W_base
  hWin_pw : Pairwise (Disjoint on W_in)
  hWin_lf : LocallyFinite W_in
  hWout_pw : Pairwise (Disjoint on W_out)
  hWout_lf : LocallyFinite W_out
  hWin_otherOut : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i → Disjoint (W_in i) (W_out j)
  hWin_allD : ∀ i j : Bool × S2BPuncIdx Sel, Disjoint (W_in i) (W_D j)
  hWout_otherD : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i → Disjoint (W_out i) (W_D j)
  hWin_otherBase : ∀ x y (j : Fin (g x)), x ≠ y → Disjoint (W_in (slot x j)) (W_base y)
  hWout_allBase : ∀ (i : Bool × S2BPuncIdx Sel)
    (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
    Disjoint (W_out i) (W_base x)
  hWD_allBase : ∀ (i : Bool × S2BPuncIdx Sel)
    (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
    Disjoint (W_D i) (W_base x)
  hWbase_P1 : ∀ x, Disjoint (W_base x) (swBBPush06ParBranchP1Obs sep x.1)
  hWbase_zero : ∀ x, Disjoint (W_base x) (swFinalZeroCores G Sel)
  hWin_obs : ∀ x (j : Fin (g x)), Disjoint (W_in (slot x j)) (swFinalSlotObs sep x.1)
  hWout_obs : ∀ x (j : Fin (g x)), Disjoint (W_out (slot x j)) (swFinalSlotObs sep x.1)
  hWin_zero : ∀ i : Bool × S2BPuncIdx Sel, Disjoint (W_in i) (swFinalZeroCores G Sel)
  hWout_zero : ∀ i : Bool × S2BPuncIdx Sel, Disjoint (W_out i) (swFinalZeroCores G Sel)
  hTop_Wbase : ∀ (i : Bool × S2BPuncIdx Sel)
    (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
    Disjoint (swFinalTopOpenCore CA_ext CB_ext i) (W_base x)
  hTop_Win : ∀ i j : Bool × S2BPuncIdx Sel, Disjoint (swFinalTopOpenCore CA_ext CB_ext i) (W_in j)
  hTop_Wout : ∀ i j : Bool × S2BPuncIdx Sel, Disjoint (swFinalTopOpenCore CA_ext CB_ext i) (W_out j)
  hWbase_N : ∀ x, W_base x ⊆ N_br x
  hWin_N : ∀ x (j : Fin (g x)), W_in (slot x j) ⊆ N_br x
  hWout_N : ∀ x (j : Fin (g x)), W_out (slot x j) ⊆ N_br x
  hWD_N : ∀ x (j : Fin (g x)), W_D (slot x j) ⊆ N_br x

/-- **1-Line Unified-Slot-Corridor Constructor (`swFinal_roomPack_of_slotRooms`)**:
Builds `SwFinalRoomPack` whenever each slot `i : J` sits inside a single pairwise-disjoint,
locally-finite slot corridor `W_slot i ⊇ W_in i ∪ W_out i ∪ W_D i` clearing `TopAll`, needing ONLY
same-slot `Disjoint (W_in i) (W_D i)`! -/
theorem swFinal_roomPack_of_slotRooms
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    {R : Bool → CdxAstraV3BDonorFamily Sel}
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    {g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ}
    (slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel)
    (N_br W_base : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M)
    (W_slot W_in W_out W_D : Bool × S2BPuncIdx Sel → Set M)
    (hWbase_pw : Pairwise (Disjoint on W_base))
    (hWbase_lf : LocallyFinite W_base)
    (hWslot_pw : Pairwise (Disjoint on W_slot))
    (hWslot_lf : LocallyFinite W_slot)
    (hWin_sub : ∀ i, W_in i ⊆ W_slot i)
    (hWout_sub : ∀ i, W_out i ⊆ W_slot i)
    (hWD_sub : ∀ i, W_D i ⊆ W_slot i)
    (hWin_ownD : ∀ i, Disjoint (W_in i) (W_D i))
    (hWin_otherBase : ∀ x y (j : Fin (g x)), x ≠ y → Disjoint (W_in (slot x j)) (W_base y))
    (hWout_allBase : ∀ (i : Bool × S2BPuncIdx Sel) x, Disjoint (W_out i) (W_base x))
    (hWD_allBase : ∀ (i : Bool × S2BPuncIdx Sel) x, Disjoint (W_D i) (W_base x))
    (hWbase_P1 : ∀ x, Disjoint (W_base x) (swBBPush06ParBranchP1Obs sep x.1))
    (hWbase_zero : ∀ x, Disjoint (W_base x) (swFinalZeroCores G Sel))
    (hWslot_obs : ∀ x (j : Fin (g x)), Disjoint (W_slot (slot x j)) (swFinalSlotObs sep x.1))
    (hWslot_zero : ∀ i, Disjoint (W_slot i) (swFinalZeroCores G Sel))
    (hWbase_top : ∀ x, Disjoint (W_base x) (swFinalTopAll CA_ext CB_ext))
    (hWin_top : ∀ i, Disjoint (W_in i) (swFinalTopAll CA_ext CB_ext))
    (hWout_top : ∀ i, Disjoint (W_out i) (swFinalTopAll CA_ext CB_ext))
    (hWbase_N : ∀ x, W_base x ⊆ N_br x)
    (hWslot_N : ∀ x (j : Fin (g x)), W_slot (slot x j) ⊆ N_br x) :
    SwFinalRoomPack sep G Sel CA_ext CB_ext slot N_br W_base W_in W_out W_D :=
  { hWbase_pw := hWbase_pw
    hWbase_lf := hWbase_lf
    hWin_pw := fun _ _ hij => (hWslot_pw hij).mono (hWin_sub _) (hWin_sub _)
    hWin_lf := hWslot_lf.subset hWin_sub
    hWout_pw := fun _ _ hij => (hWslot_pw hij).mono (hWout_sub _) (hWout_sub _)
    hWout_lf := hWslot_lf.subset hWout_sub
    hWin_otherOut := fun _ _ hji => (hWslot_pw hji.symm).mono (hWin_sub _) (hWout_sub _)
    hWin_allD := fun i j => by
      by_cases hji : j = i
      · subst hji; exact hWin_ownD j
      · exact (hWslot_pw (Ne.symm hji)).mono (hWin_sub i) (hWD_sub j)
    hWout_otherD := fun _ _ hji => (hWslot_pw hji.symm).mono (hWout_sub _) (hWD_sub _)
    hWin_otherBase := hWin_otherBase
    hWout_allBase := hWout_allBase
    hWD_allBase := hWD_allBase
    hWbase_P1 := hWbase_P1
    hWbase_zero := hWbase_zero
    hWin_obs := fun x j => (hWslot_obs x j).mono_left (hWin_sub _)
    hWout_obs := fun x j => (hWslot_obs x j).mono_left (hWout_sub _)
    hWin_zero := fun i => (hWslot_zero i).mono_left (hWin_sub i)
    hWout_zero := fun i => (hWslot_zero i).mono_left (hWout_sub i)
    hTop_Wbase := fun i x => swFinal_topOpenCore_disj_of_topAll (hWbase_top x) i
    hTop_Win := fun i j => swFinal_topOpenCore_disj_of_topAll (hWin_top j) i
    hTop_Wout := fun i j => swFinal_topOpenCore_disj_of_topAll (hWout_top j) i
    hWbase_N := hWbase_N
    hWin_N := fun x j => (hWin_sub _).trans (hWslot_N x j)
    hWout_N := fun x j => (hWout_sub _).trans (hWslot_N x j)
    hWD_N := fun x j => (hWD_sub _).trans (hWslot_N x j) }

/-- Exact bundle of ALL **28** global separation, local-finiteness, obstacle-clearance, top-cap-avoidance,
and branch-envelope fields of `Sub24_08F3.sub24_08F3_canonical04A_join_splitPole_to_P1P2_and_controlledInvariant`
(verbatim types and names!). -/
structure SwFinalRoom28Fields
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    {R : Bool → CdxAstraV3BDonorFamily Sel}
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ}
    (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel)
    (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (N_br : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M) : Prop where
  hBase_pw : Pairwise (Disjoint on swFinalBasePunc C u δ)
  hBase_lf : LocallyFinite (swFinalBasePunc C u δ)
  hIn_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_in i).F '' cdx25B_annulus)
  hIn_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_in i).F '' cdx25B_annulus)
  hOut_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_out i).F '' cdx25B_annulus)
  hOut_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_out i).F '' cdx25B_annulus)
  hIn_open_ownOut : ∀ i : Bool × S2BPuncIdx Sel,
    Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_out i).F '' cdx25B_annulus)
  hIn_otherOut : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
    Disjoint ((A_in i).F '' cdx25B_annulus) ((A_out j).F '' cdx25B_annulus)
  hIn_disj_allD : ∀ i j : Bool × S2BPuncIdx Sel,
    Disjoint ((A_in i).F '' cdx25B_annulus) (swFinalThinDonor R j)
  hOut_disj_ownD : ∀ i : Bool × S2BPuncIdx Sel,
    Disjoint ((A_out i).F '' cdx25B_openAnnulus) (swFinalThinDonor R i)
  hOut_disj_otherD : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
    Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalThinDonor R j)
  hIn_disj_ownBase : ∀ x (j : Fin (g x)),
    Disjoint ((A_in (slot x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
      (swFinalBasePunc C u δ x)
  hIn_disj_otherBase : ∀ x y (j : Fin (g x)), x ≠ y →
    Disjoint ((A_in (slot x j)).F '' cdx25B_annulus) (swFinalBasePunc C u δ y)
  hOut_disj_allBase : ∀ (i : Bool × S2BPuncIdx Sel)
    (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
    Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x)
  hD_disj_allBase : ∀ (i : Bool × S2BPuncIdx Sel)
    (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
    Disjoint (swFinalThinDonor R i) (swFinalBasePunc C u δ x)
  hBase_P1 : ∀ x, Disjoint (swFinalBasePunc C u δ x) (swBBPush06ParBranchP1Obs sep x.1)
  hBase_zero : ∀ x (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
    Disjoint (Set.range (G.C y.1).disc.core) (swFinalBasePunc C u δ x)
  hIn_obs : ∀ x (j : Fin (g x)),
    Disjoint ((A_in (slot x j)).F '' cdx25B_annulus) (swFinalSlotObs sep x.1)
  hOut_obs : ∀ x (j : Fin (g x)),
    Disjoint ((A_out (slot x j)).F '' cdx25B_annulus) (swFinalSlotObs sep x.1)
  hIn_zero : ∀ (i : Bool × S2BPuncIdx Sel)
    (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
    Disjoint ((A_in i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core)
  hOut_zero : ∀ (i : Bool × S2BPuncIdx Sel)
    (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
    Disjoint ((A_out i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core)
  hTop_core_base : ∀ (i : Bool × S2BPuncIdx Sel)
    (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
    Disjoint (swFinalTopOpenCore CA_ext CB_ext i) (swFinalBasePunc C u δ x)
  hTop_core_in : ∀ i j : Bool × S2BPuncIdx Sel,
    Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_in j).F '' cdx25B_annulus)
  hTop_core_out : ∀ i j : Bool × S2BPuncIdx Sel,
    Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_out j).F '' cdx25B_annulus)
  hBase_N : ∀ x, swFinalBasePunc C u δ x ⊆ N_br x
  hIn_N : ∀ x (j : Fin (g x)), (A_in (slot x j)).F '' cdx25B_annulus ⊆ N_br x
  hOut_N : ∀ x (j : Fin (g x)), (A_out (slot x j)).F '' cdx25B_annulus ⊆ N_br x
  hD_N : ∀ x (j : Fin (g x)), swFinalThinDonor R (slot x j) ⊆ N_br x

/-- **Master Room-Containment Disjointness Engine (`swFinal_join_of_rooms`)**:
From `SwFinalRoomPack` + the 4 piece-in-room inclusions (`BasePunc x ⊆ W_base x`, `InAnn i ⊆ W_in i`,
`OutAnn i ⊆ W_out i`, `D_thin i ⊆ W_D i`) + ONLY the 3 same-seam local relations (`hIn_open_ownOut`,
`hOut_disj_ownD`, `hIn_disj_ownBase`), deduces ALL **28** global separation / LF / obstacle / top-cap /
branch-envelope fields simultaneously! -/
theorem swFinal_join_of_rooms
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ}
    {u : ∀ x, Fin (g x) → Euc 2} {δ : ∀ x, Fin (g x) → ℝ}
    {slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel}
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    {N_br W_base : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M}
    {W_in W_out W_D : Bool × S2BPuncIdx Sel → Set M}
    (hRooms : SwFinalRoomPack sep G Sel CA_ext CB_ext slot N_br W_base W_in W_out W_D)
    (hBase_sub : ∀ x, swFinalBasePunc C u δ x ⊆ W_base x)
    (hIn_sub : ∀ i, (A_in i).F '' cdx25B_annulus ⊆ W_in i)
    (hOut_sub : ∀ i, (A_out i).F '' cdx25B_annulus ⊆ W_out i)
    (hD_sub : ∀ i, swFinalThinDonor R i ⊆ W_D i)
    (hIn_open_ownOut : ∀ i, Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_out i).F '' cdx25B_annulus))
    (hOut_disj_ownD : ∀ i, Disjoint ((A_out i).F '' cdx25B_openAnnulus) (swFinalThinDonor R i))
    (hIn_disj_ownBase : ∀ x (j : Fin (g x)),
      Disjoint ((A_in (slot x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        (swFinalBasePunc C u δ x)) :
    SwFinalRoom28Fields sep G Sel CA_ext CB_ext C u δ slot A_in A_out N_br :=
  { hBase_pw := fun _ _ hxy => (hRooms.hWbase_pw hxy).mono (hBase_sub _) (hBase_sub _)
    hBase_lf := hRooms.hWbase_lf.subset hBase_sub
    hIn_pw := fun _ _ hij => (hRooms.hWin_pw hij).mono (hIn_sub _) (hIn_sub _)
    hIn_lf := hRooms.hWin_lf.subset hIn_sub
    hOut_pw := fun _ _ hij => (hRooms.hWout_pw hij).mono (hOut_sub _) (hOut_sub _)
    hOut_lf := hRooms.hWout_lf.subset hOut_sub
    hIn_open_ownOut := hIn_open_ownOut
    hIn_otherOut := fun i j hji => (hRooms.hWin_otherOut i j hji).mono (hIn_sub i) (hOut_sub j)
    hIn_disj_allD := fun i j => (hRooms.hWin_allD i j).mono (hIn_sub i) (hD_sub j)
    hOut_disj_ownD := hOut_disj_ownD
    hOut_disj_otherD := fun i j hji => (hRooms.hWout_otherD i j hji).mono (hOut_sub i) (hD_sub j)
    hIn_disj_ownBase := hIn_disj_ownBase
    hIn_disj_otherBase := fun x y j hxy =>
      (hRooms.hWin_otherBase x y j hxy).mono (hIn_sub (slot x j)) (hBase_sub y)
    hOut_disj_allBase := fun i x => (hRooms.hWout_allBase i x).mono (hOut_sub i) (hBase_sub x)
    hD_disj_allBase := fun i x => (hRooms.hWD_allBase i x).mono (hD_sub i) (hBase_sub x)
    hBase_P1 := fun x => (hRooms.hWbase_P1 x).mono_left (hBase_sub x)
    hBase_zero := fun x y =>
      ((hRooms.hWbase_zero x).mono_left (hBase_sub x)).symm.mono_left
        (Set.subset_iUnion (fun z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅} =>
          Set.range (G.C z.1).disc.core) y)
    hIn_obs := fun x j => (hRooms.hWin_obs x j).mono_left (hIn_sub (slot x j))
    hOut_obs := fun x j => (hRooms.hWout_obs x j).mono_left (hOut_sub (slot x j))
    hIn_zero := fun i y =>
      ((hRooms.hWin_zero i).mono_left (hIn_sub i)).mono_right
        (Set.subset_iUnion (fun z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅} =>
          Set.range (G.C z.1).disc.core) y)
    hOut_zero := fun i y =>
      ((hRooms.hWout_zero i).mono_left (hOut_sub i)).mono_right
        (Set.subset_iUnion (fun z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅} =>
          Set.range (G.C z.1).disc.core) y)
    hTop_core_base := fun i x => (hRooms.hTop_Wbase i x).mono_right (hBase_sub x)
    hTop_core_in := fun i j => (hRooms.hTop_Win i j).mono_right (hIn_sub j)
    hTop_core_out := fun i j => (hRooms.hTop_Wout i j).mono_right (hOut_sub j)
    hBase_N := fun x => (hBase_sub x).trans (hRooms.hWbase_N x)
    hIn_N := fun x j => (hIn_sub (slot x j)).trans (hRooms.hWin_N x j)
    hOut_N := fun x j => (hOut_sub (slot x j)).trans (hRooms.hWout_N x j)
    hD_N := fun x j => (hD_sub (slot x j)).trans (hRooms.hWD_N x j) }

/-- **Kernel-Verified 1-Shot Plug-in to `Sub24_08F3` (`swFinal_controlledInvariant_of_roomPack`)**:
Pipes the 17 local/seam/slot/envelope fields + `SwFinalRoomPack` + 4 piece-in-room inclusions +
3 same-seam local relations through `swFinal_join_of_rooms` directly into
`Sub24_08F3.sub24_08F3_canonical04A_join_splitPole_to_P1P2_and_controlledInvariant`! -/
theorem swFinal_controlledInvariant_of_roomPack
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
    (C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    (g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ)
    (hg : ∀ x, 1 ≤ g x)
    (R_src : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℝ)
    (hRsrc0 : ∀ x, 0 < R_src x) (hRsrc1 : ∀ x, R_src x < 1)
    (u : ∀ x, Fin (g x) → Euc 2) (δ ε_p : ∀ x, Fin (g x) → ℝ)
    (hδ0 : ∀ x j, 0 < δ x j) (hε0 : ∀ x j, 0 < ε_p x j) (hε_le : ∀ x j, ε_p x j ≤ 1 / 2)
    (hu_col_in : ∀ x j, ‖u x j‖ + (1 + ε_p x j) * δ x j < R_src x)
    (hu_col_disj : ∀ x, Pairwise fun j₁ j₂ =>
      (1 + ε_p x j₁) * δ x j₁ + (1 + ε_p x j₂) * δ x j₂ < ‖u x j₁ - u x j₂‖)
    (hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (hZeroWall : ∀ x (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin (g x), δ x j ≤ ‖u' - u x j‖) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    (slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel)
    (hSlot_inj : Function.Injective (fun p : (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}) × Fin (g x) =>
      slot p.1 p.2))
    (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
    (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hSeam : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_out i).F (handleToEuc4 q.1))
    (hRim_in : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A_in (slot x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hRim_out : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A_out (slot x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q (slot x j)) q.1.1.1,
            tgReflX2D (b_w (slot x j)) q.1.2.1)))
    (N_br W_base : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M)
    (hN_open : ∀ x, IsOpen (N_br x))
    (hN_small : ∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (N_br x))
    (W_in W_out W_D : Bool × S2BPuncIdx Sel → Set M)
    (hRooms : SwFinalRoomPack sep G Sel CA_ext CB_ext slot N_br W_base W_in W_out W_D)
    (hBase_sub : ∀ x, swFinalBasePunc C u δ x ⊆ W_base x)
    (hIn_sub : ∀ i, (A_in i).F '' cdx25B_annulus ⊆ W_in i)
    (hOut_sub : ∀ i, (A_out i).F '' cdx25B_annulus ⊆ W_out i)
    (hD_sub : ∀ i, swFinalThinDonor R i ⊆ W_D i)
    (hIn_open_ownOut : ∀ i, Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_out i).F '' cdx25B_annulus))
    (hOut_disj_ownD : ∀ i, Disjoint ((A_out i).F '' cdx25B_openAnnulus) (swFinalThinDonor R i))
    (hIn_disj_ownBase : ∀ x (j : Fin (g x)),
      Disjoint ((A_in (slot x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        (swFinalBasePunc C u δ x)) :
    (∃ (st : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x))
      (CA : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisA j₂))
      (CB : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisB j₂)),
      SwV3BSub32P1Good sep st ∧ SwV3BSub32P2Good sep st CA CB) ∧
    (∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2) := by
  have h28 := swFinal_join_of_rooms hRooms hBase_sub hIn_sub hOut_sub hD_sub
    hIn_open_ownOut hOut_disj_ownD hIn_disj_ownBase
  exact sub24_08F3_canonical04A_join_splitPole_to_P1P2_and_controlledInvariant
    hFull h04A C g hg R_src hRsrc0 hRsrc1 u δ ε_p hδ0 hε0 hε_le hu_col_in hu_col_disj
    hC_inj hC_punc_lower hZeroWall slot hSlot_inj b_q b_w A_in A_out hSeam hRim_in hRim_out
    h28.hBase_pw h28.hBase_lf h28.hIn_pw h28.hIn_lf h28.hOut_pw h28.hOut_lf
    h28.hIn_open_ownOut h28.hIn_otherOut h28.hIn_disj_allD h28.hOut_disj_ownD h28.hOut_disj_otherD
    h28.hIn_disj_ownBase h28.hIn_disj_otherBase h28.hOut_disj_allBase h28.hD_disj_allBase
    h28.hBase_P1 h28.hBase_zero h28.hIn_obs h28.hOut_obs h28.hIn_zero h28.hOut_zero
    h28.hTop_core_base h28.hTop_core_in h28.hTop_core_out
    N_br hN_open hN_small h28.hBase_N h28.hIn_N h28.hOut_N h28.hD_N

end RoomEngine

#print axioms Poincare4DModern.Core.swFinal_exists_pairwiseDisjoint_lf_openRooms
#print axioms Poincare4DModern.Core.swFinal_locallyFinite_of_branchRooms
#print axioms Poincare4DModern.Core.swFinal_locallyFinite_of_slotRooms
#print axioms Poincare4DModern.Core.swFinal_topOpenCore_disj_of_topAll
#print axioms Poincare4DModern.Core.swFinal_roomPack_of_slotRooms
#print axioms Poincare4DModern.Core.swFinal_join_of_rooms
#print axioms Poincare4DModern.Core.swFinal_controlledInvariant_of_roomPack

end Poincare4DModern.Core
