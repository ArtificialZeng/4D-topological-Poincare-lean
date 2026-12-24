/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_01_RoomDisjointnessEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupF_BranchRoomsAndSlot4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupE1_DonorDisjBaseAndRoom4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Final Endgame — Module `SwFinal_Room01`: Concrete Open-Room Skeleton on Canonical `Sub24_08F2` Instance
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_Room01_BaseAndSlotRoomSkeleton4D`)

Compact (`≤ 26 KB`), zero-boilerplate instantiation of `SwFinal_01` + `SwFinal_GroupF` + `SwFinal_GroupE1`
on any `SwV3BSub32Canonical04AGood` (`Sub24_08F2`) instance so Groups A–E NEVER write Voronoi or
`LocallyFinite` proofs:

1. **Unified Strong Corner-Ball-Covering Branch Rooms `swFinalRoom01_N_br` (`#478` #2)**:
   Built via `SwFinal_GroupE1.swFinalE1_canonical_branchRooms_hN_and_field42_hD_N` using `SwFinal_GroupF`'s
   canonical `(g, slot, owner)`:
   - Discharges `#44` (`hN_open`), `#45` (`hN_small`), `#42` (`hD_N`),
   - Covers `G.C x.1`, every partner cap framing `G.C (Sel.partner x.1 p).1`, every partner Stage-1
     thickening, AND every partner closed corner ball `(Qv.Q.cornerChart (partnerBase i.2)).chart.imgBall`
     (so `#25 hIn_N` and `#35 hOut_N` follow in 1 line for tubes inside partner corner balls!),
   - Proves unconditional `LocallyFinite (swFinalRoom01_N_br Sel R)` & `LocallyFinite (fun i => N_br (owner i))`.
2. **Explicit Open Ambient Room Bounds (`U_base_req`, `U_slot_req`)**:
   - `swFinalRoom01_U_base_req x ⊆ N_br x`: open room avoiding `swBBPush06ParBranchP1Obs sep x.1`,
     `swFinalZeroCores G Sel`, `swFinalTopAll CA_ext CB_ext`, and `swFinalRoom01_fullDonorUnion R`.
   - `swFinalRoom01_U_slot_req i ⊆ N_br (owner i)`: open room avoiding `swFinalSlotObs sep (owner i).1`,
     `swFinalZeroCores G Sel`, and `swFinalTopAll CA_ext CB_ext`.
3. **1-Shot Open-Room & 28-Field Closure (`swFinalRoom01_openRooms_and_roomPack_of_closedPieces`,
   `swFinalRoom01_28Fields_of_pieces`, `swFinalRoom01_controlledInvariant_of_pieces`)**:
   From ONLY `K_base x ⊆ U_base_req x`, `K_in i ⊆ U_slot_req i`, `K_out i ⊆ U_slot_req i` plus
   pairwise/cross disjointness (NO manual `LocallyFinite`, NO manual Voronoi, NO manual closedness
   for `BasePunc`/`InAnn`/`OutAnn`!), constructs explicit **open** rooms `(W_base, W_in, W_out, W_D)`
   satisfying `SwFinalRoomPack` and outputs ALL **28** global fields `SwFinalRoom28Fields` and
   `CdxAstraV3BControlledInvariant`!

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

section RoomSkeleton

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-! ## Section 1: Unified Strong Corner-Ball-Covering Branch Rooms & Unconditional Local Finiteness -/

/-- Unified strong open body-diameter branch room `N_br x` (via `SwFinal_GroupE1`) covering
`G.C x.1`, every partner cap framing, every partner Stage-1 thickening, AND every partner closed
corner ball `(Qv.Q.cornerChart l).chart.imgBall`. -/
def swFinalRoom01_N_br
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel) :
    SwFinalGroupFPosIdx Sel → Set M :=
  Classical.choose
    (swFinalE1_canonical_branchRooms_hN_and_field42_hD_N (R := R)
      (swFinalGroupF_g Sel) (swFinalGroupF_slot Sel) (fun _ _ => rfl))

/-- All canonical properties of `swFinalRoom01_N_br` (`#44`, `#45`, `#42`, cap/partner/Stage-1/corner-ball coverage). -/
theorem swFinalRoom01_N_br_props
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel) :
    let N_br := swFinalRoom01_N_br Sel R
    (∀ x, IsOpen (N_br x)) ∧
    (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (N_br x)) ∧
    (∀ x (j : Fin (swFinalGroupF_g Sel x)), swFinalThinDonor R (swFinalGroupF_slot Sel x j) ⊆ N_br x) ∧
    (∀ x, Set.range (G.C x.1).disc.framing ⊆ N_br x) ∧
    (∀ x (p : Sel.P x.1), Set.range (G.C (Sel.partner x.1 p).1).disc.framing ⊆ N_br x) ∧
    (∀ x (p : Sel.P x.1), (S1.T (cdxAstra25_partnerBase Sel ⟨x.1, p⟩)).stage.toThickened.thickening ⊆ N_br x) ∧
    (∀ x (p : Sel.P x.1), (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel ⟨x.1, p⟩)).chart.imgBall ⊆ N_br x) :=
  Classical.choose_spec
    (swFinalE1_canonical_branchRooms_hN_and_field42_hD_N (R := R)
      (swFinalGroupF_g Sel) (swFinalGroupF_slot Sel) (fun _ _ => rfl))

/-- Every partner closed corner ball `(Qv.Q.cornerChart (partnerBase i.2)).chart.imgBall` sits
inside `swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i)` (1-line `#25 hIn_N` / `#35 hOut_N`!). -/
theorem swFinalRoom01_cornerBall_sub_ownerN_br
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (i : Bool × S2BPuncIdx Sel) :
    (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgBall ⊆
      swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) := by
  rcases i with ⟨b, ⟨x_val, u⟩⟩
  exact (swFinalRoom01_N_br_props Sel R).2.2.2.2.2.2 ⟨x_val, Finset.ne_empty_of_mem u.2⟩ u

/-- Full `d = 1` two-bank donor union across all slots `Bool × S2BPuncIdx Sel`. -/
abbrev swFinalRoom01_fullDonorUnion
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) : Set M :=
  ⋃ i : Bool × S2BPuncIdx Sel, ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D

/-- Every thin `d = 1/2` donor is a subset of its full `d = 1` donor. -/
lemma swFinalRoom01_thinDonor_sub_full
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (i : Bool × S2BPuncIdx Sel) :
    swFinalThinDonor R i ⊆ ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
    (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩

/-- Unconditional local finiteness of `swFinalRoom01_N_br Sel R`. -/
theorem swFinalRoom01_N_br_lf
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel) :
    LocallyFinite (swFinalRoom01_N_br Sel R) := by
  have hP := swFinalRoom01_N_br_props Sel R
  refine swFinal_locallyFinite_of_branchRooms (fun x => ?_) hP.2.1
  refine ⟨(extra05E_sub25_parBdry x.1).map extra05E_baseAttPt, ?_, ?_⟩
  · exact hP.2.2.2.1 x ⟨extra05E_baseAttPt.1, (G.C x.1).disc.agrees_boundary extra05E_baseAttPt⟩
  · rcases x with ⟨⟨k, ⟨j | j, h⟩⟩, hx⟩
    · exact (S1.T k).stage.toThickened.basisA_subset j ⟨extra05E_baseAttPt, rfl⟩
    · exact (S1.T k).stage.toThickened.basisB_subset j ⟨extra05E_baseAttPt, rfl⟩

/-- Unconditional local finiteness of owning branch envelopes indexed by slots `Bool × S2BPuncIdx Sel`. -/
theorem swFinalRoom01_ownerN_br_lf
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel) :
    LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i)) := by
  intro y
  obtain ⟨U, hU, hFin⟩ := swFinalRoom01_N_br_lf Sel R y
  refine ⟨U, hU, (hFin.biUnion fun x _ =>
    Set.finite_range (fun j : Fin (swFinalGroupF_g Sel x) => swFinalGroupF_slot Sel x j)).subset ?_⟩
  rintro i ⟨z, hzN, hzU⟩
  obtain ⟨⟨x, j⟩, hEq⟩ := (swFinalGroupF_slot_bijective Sel).2 i
  have hown : swFinalGroupF_owner Sel i = x := by rw [← hEq, swFinalGroupF_owner_slot]
  dsimp only at hzN
  rw [hown] at hzN
  exact Set.mem_biUnion ⟨z, hzN, hzU⟩ ⟨j, hEq⟩

private lemma swFinalRoom01_isClosed_fullDonorUnion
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
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext) :
    IsClosed (swFinalRoom01_fullDonorUnion R) :=
  h04A.hR_lf.isClosed_iUnion fun i => (cdxSolUltra_fullDonor_controlledEnvelope (R i.1) i.2).1.isClosed

private lemma swFinalRoom01_isClosed_thinDonor
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (i : Bool × S2BPuncIdx Sel) :
    IsClosed (swFinalThinDonor R i) :=
  (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
    (((R i.1).torus i.2).htor_cd.continuousOn.comp
      ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
      fun _ hz => ((R i.1).torus i.2).htor_dom_full
        (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
          (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz)))).isClosed

private lemma swFinalRoom01_isClosed_zeroCores
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G) :
    IsClosed (swFinalZeroCores G Sel) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  exact ((G.lf.comp_injective Subtype.val_injective).subset fun y => (G.C y.1).disc.range_core_subset).isClosed_iUnion
    fun y => (isCompact_range (G.C y.1).disc.core.continuous).isClosed

private lemma swFinalRoom01_isClosed_basePunc
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : SwFinalGroupFPosIdx Sel → ℕ} (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (x : SwFinalGroupFPosIdx Sel) :
    IsClosed (swFinalBasePunc C u δ x) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hS : IsClosed {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} := by
    rw [show {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} =
        ⋂ j : Fin (g x), {p : StandardHandle | δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} by ext p; simp]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
  exact (hS.isCompact.image (C x).disc.framing.continuous).isClosed

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma swFinalRoom01_separate_two_closed {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ U_A U_B : Set M, IsOpen U_A ∧ IsOpen U_B ∧ A ⊆ U_A ∧ B ⊆ U_B ∧ Disjoint U_A U_B := by
  let K : Bool → Set M := fun b => if b then B else A
  have hK_cl : ∀ b, IsClosed (K b) := fun b => by cases b <;> assumption
  have hK_pw : Pairwise (Disjoint on K) := fun a b hab => by
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact hAB
    · exact hAB.symm
    · exact (hab rfl).elim
  have hK_lf : LocallyFinite K := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
  obtain ⟨W, hW_open, hK_sub, _, hW_pw, _⟩ :=
    swFinal_exists_pairwiseDisjoint_lf_openRooms K (fun _ => Set.univ) hK_cl hK_pw hK_lf
      (fun _ => isOpen_univ) (fun _ => Set.subset_univ _)
  exact ⟨W false, W true, hW_open false, hW_open true, hK_sub false, hK_sub true,
    hW_pw (by decide : false ≠ true)⟩

/-! ## Section 2: Explicit Canonical Open Ambient Bounds (`U_base_req`, `U_slot_req`) -/

/-- Canonical open base-cap ambient room bound `U_base_req x ⊆ swFinalRoom01_N_br Sel R x` clearing
`swBBPush06ParBranchP1Obs sep x.1`, `swFinalZeroCores G Sel`, `swFinalTopAll CA_ext CB_ext`,
and ALL full `d = 1` two-bank donors `swFinalRoom01_fullDonorUnion R`. -/
def swFinalRoom01_U_base_req
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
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
    (x : SwFinalGroupFPosIdx Sel) : Set M :=
  swFinalRoom01_N_br Sel R x ∩
    (swBBPush06ParBranchP1Obs sep x.1)ᶜ ∩
    (swFinalZeroCores G Sel)ᶜ ∩
    (swFinalTopAll CA_ext CB_ext)ᶜ ∩
    (swFinalRoom01_fullDonorUnion R)ᶜ

/-- Canonical open slot-corridor ambient room bound `U_slot_req i ⊆ swFinalRoom01_N_br Sel R (owner i)`
clearing `swFinalSlotObs sep (owner i).1`, `swFinalZeroCores G Sel`, and `swFinalTopAll CA_ext CB_ext`. -/
def swFinalRoom01_U_slot_req
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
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
    (i : Bool × S2BPuncIdx Sel) : Set M :=
  swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) ∩
    (swFinalSlotObs sep (swFinalGroupF_owner Sel i).1)ᶜ ∩
    (swFinalZeroCores G Sel)ᶜ ∩
    (swFinalTopAll CA_ext CB_ext)ᶜ

/-- `swFinalRoom01_U_base_req` is open and satisfies all base-room obstacle, top-cap, donor, and
`N_br` containment properties. -/
theorem swFinalRoom01_U_base_req_props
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
    (x : SwFinalGroupFPosIdx Sel) :
    let U := swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x
    IsOpen U ∧
    U ⊆ swFinalRoom01_N_br Sel R x ∧
    Disjoint U (swBBPush06ParBranchP1Obs sep x.1) ∧
    Disjoint U (swFinalZeroCores G Sel) ∧
    Disjoint U (swFinalTopAll CA_ext CB_ext) ∧
    Disjoint U (swFinalRoom01_fullDonorUnion R) ∧
    (∀ i : Bool × S2BPuncIdx Sel, Disjoint (swFinalThinDonor R i) U) := by
  have hTopCl : IsClosed (swFinalTopAll CA_ext CB_ext) :=
    (swV3BSub32_04B_topAll_isClosed_and_clear h04A).1
  refine ⟨(((((swFinalRoom01_N_br_props Sel R).1 x).inter
        (swBBPush06_actualParBranch_P1Obs_isClosed hFull sep x.1).isOpen_compl).inter
        (swFinalRoom01_isClosed_zeroCores G Sel).isOpen_compl).inter
        hTopCl.isOpen_compl).inter
        (swFinalRoom01_isClosed_fullDonorUnion h04A).isOpen_compl,
    fun _ h => h.1.1.1.1,
    Set.disjoint_left.mpr fun _ h => h.1.1.1.2,
    Set.disjoint_left.mpr fun _ h => h.1.1.2,
    Set.disjoint_left.mpr fun _ h => h.1.2,
    Set.disjoint_left.mpr fun _ h => h.2,
    fun i => Set.disjoint_right.mpr fun _ h hD =>
      h.2 (Set.mem_iUnion.mpr ⟨i, swFinalRoom01_thinDonor_sub_full R i hD⟩)⟩

/-- `swFinalRoom01_U_slot_req` is open and satisfies all slot-room obstacle, zero-core, top-cap,
and `N_br (owner i)` containment properties. -/
theorem swFinalRoom01_U_slot_req_props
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
    (i : Bool × S2BPuncIdx Sel) :
    let U := swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i
    IsOpen U ∧
    U ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) ∧
    Disjoint U (swFinalSlotObs sep (swFinalGroupF_owner Sel i).1) ∧
    Disjoint U (swFinalZeroCores G Sel) ∧
    Disjoint U (swFinalTopAll CA_ext CB_ext) := by
  have hObsCl : IsClosed (swFinalSlotObs sep (swFinalGroupF_owner Sel i).1) :=
    (((swBBPush06_actualParBranch_P1Obs_isClosed hFull sep (swFinalGroupF_owner Sel i).1).union
      (S1.T (swFinalGroupF_owner Sel i).1.1).stage.toThickened.isCompact_thickening.isClosed).union
      Qv.Q.S.isClosed_obstacleW).union (bdyV2_v6StepDKbB_isClosed Qv)
  have hTopCl : IsClosed (swFinalTopAll CA_ext CB_ext) :=
    (swV3BSub32_04B_topAll_isClosed_and_clear h04A).1
  refine ⟨((((swFinalRoom01_N_br_props Sel R).1 (swFinalGroupF_owner Sel i)).inter hObsCl.isOpen_compl).inter
        (swFinalRoom01_isClosed_zeroCores G Sel).isOpen_compl).inter hTopCl.isOpen_compl,
    fun _ h => h.1.1.1,
    Set.disjoint_left.mpr fun _ h => h.1.1.2,
    Set.disjoint_left.mpr fun _ h => h.1.2,
    Set.disjoint_left.mpr fun _ h => h.2⟩

/-! ## Section 3: 1-Shot Open-Room Expansion & 28-Field Closure from Closed Pieces -/

/-- **1-Shot Open-Room Construction & `SwFinalRoomPack` (`swFinalRoom01_openRooms_and_roomPack_of_closedPieces`)**:
Given ANY closed families `K_base x ⊆ U_base_req x`, `K_in i ⊆ U_slot_req i`, `K_out i ⊆ U_slot_req i`
satisfying only pairwise disjointness and the 5 cross-piece disjointnesses (NO manual `LocallyFinite`,
NO manual Voronoi!), produces explicit **open** rooms `(W_base, W_in, W_out, W_D)` containing
`(K_base, K_in, K_out, D_thin)` and satisfying `SwFinalRoomPack`! -/
theorem swFinalRoom01_openRooms_and_roomPack_of_closedPieces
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
    (K_base : SwFinalGroupFPosIdx Sel → Set M)
    (K_in K_out : Bool × S2BPuncIdx Sel → Set M)
    (hKbase_cl : ∀ x, IsClosed (K_base x))
    (hKin_cl : ∀ i, IsClosed (K_in i))
    (hKout_cl : ∀ i, IsClosed (K_out i))
    (hKbase_sub : ∀ x, K_base x ⊆ swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x)
    (hKin_sub : ∀ i, K_in i ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hKout_sub : ∀ i, K_out i ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hKbase_pw : Pairwise (Disjoint on K_base))
    (hKin_pw : Pairwise (Disjoint on K_in))
    (hKout_pw : Pairwise (Disjoint on K_out))
    (hKin_otherOut : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i → Disjoint (K_in i) (K_out j))
    (hKin_allD : ∀ i j : Bool × S2BPuncIdx Sel, Disjoint (K_in i) (swFinalThinDonor R j))
    (hKout_otherD : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i → Disjoint (K_out i) (swFinalThinDonor R j))
    (hKin_otherBase : ∀ x y (j : Fin (swFinalGroupF_g Sel x)), x ≠ y →
      Disjoint (K_in (swFinalGroupF_slot Sel x j)) (K_base y))
    (hKout_allBase : ∀ (i : Bool × S2BPuncIdx Sel) (x : SwFinalGroupFPosIdx Sel),
      Disjoint (K_out i) (K_base x)) :
    ∃ (W_base : SwFinalGroupFPosIdx Sel → Set M) (W_in W_out W_D : Bool × S2BPuncIdx Sel → Set M),
      (∀ x, IsOpen (W_base x)) ∧
      (∀ i, IsOpen (W_in i)) ∧
      (∀ i, IsOpen (W_out i)) ∧
      (∀ i, IsOpen (W_D i)) ∧
      (∀ x, K_base x ⊆ W_base x) ∧
      (∀ i, K_in i ⊆ W_in i) ∧
      (∀ i, K_out i ⊆ W_out i) ∧
      (∀ i, swFinalThinDonor R i ⊆ W_D i) ∧
      Pairwise (Disjoint on W_D) ∧
      LocallyFinite W_D ∧
      SwFinalRoomPack sep G Sel CA_ext CB_ext (swFinalGroupF_slot Sel)
        (swFinalRoom01_N_br Sel R) W_base W_in W_out W_D := by
  classical
  let J := Bool × S2BPuncIdx Sel
  let N_br := swFinalRoom01_N_br Sel R
  have hNp := swFinalRoom01_N_br_props Sel R
  let U_base := swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext
  let U_slot := swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext
  let D_thin := swFinalThinDonor R
  -- Automatic local finiteness from `N_br` & `ownerN_br`:
  have hKbase_lf : LocallyFinite K_base :=
    (swFinalRoom01_N_br_lf Sel R).subset fun x =>
      (hKbase_sub x).trans (swFinalRoom01_U_base_req_props hFull h04A x).2.1
  have hKin_lf : LocallyFinite K_in :=
    (swFinalRoom01_ownerN_br_lf Sel R).subset fun i =>
      (hKin_sub i).trans (swFinalRoom01_U_slot_req_props hFull h04A i).2.1
  have hKout_lf : LocallyFinite K_out :=
    (swFinalRoom01_ownerN_br_lf Sel R).subset fun i =>
      (hKout_sub i).trans (swFinalRoom01_U_slot_req_props hFull h04A i).2.1
  have hD_cl (i : J) : IsClosed (D_thin i) := swFinalRoom01_isClosed_thinDonor R i
  have hD_pw : Pairwise (Disjoint on D_thin) := fun i j hij =>
    (h04A.hR_pw hij).mono (swFinalRoom01_thinDonor_sub_full R i) (swFinalRoom01_thinDonor_sub_full R j)
  have hD_lf : LocallyFinite D_thin := h04A.hR_lf.subset (swFinalRoom01_thinDonor_sub_full R)
  have hD_N (i : J) : D_thin i ⊆ N_br (swFinalGroupF_owner Sel i) := by
    obtain ⟨⟨x, j⟩, hEq⟩ := (swFinalGroupF_slot_bijective Sel).2 i
    have hown : swFinalGroupF_owner Sel i = x := by rw [← hEq, swFinalGroupF_owner_slot]
    rw [hown, ← hEq]
    exact hNp.2.2.1 x j
  -- Step 1: Unified closed pairwise-disjoint LF slot triples `(K_in i ∪ K_out i) ∪ D_thin i ⊆ N_br (owner i)`:
  let Joint3 (i : J) : Set M := K_in i ∪ K_out i ∪ D_thin i
  have hJ3_cl (i : J) : IsClosed (Joint3 i) := ((hKin_cl i).union (hKout_cl i)).union (hD_cl i)
  have hJ3_pw : Pairwise (Disjoint on Joint3) := fun i j hij =>
    Disjoint.union_left
      (Disjoint.union_left
        (((hKin_pw hij).union_right (hKin_otherOut i j hij.symm)).union_right (hKin_allD i j))
        ((((hKin_otherOut j i hij).symm.union_right (hKout_pw hij)).union_right (hKout_otherD i j hij.symm))))
      (((hKin_allD j i).symm.union_right (hKout_otherD j i hij).symm).union_right (hD_pw hij))
  have hJ3_lf : LocallyFinite Joint3 := fun y => by
    obtain ⟨U1, hU1, hF1⟩ := hKin_lf y
    obtain ⟨U2, hU2, hF2⟩ := hKout_lf y
    obtain ⟨U3, hU3, hF3⟩ := hD_lf y
    refine ⟨U1 ∩ (U2 ∩ U3), Filter.inter_mem hU1 (Filter.inter_mem hU2 hU3),
      ((hF1.union hF2).union hF3).subset ?_⟩
    rintro i ⟨z, (h1 | h2) | h3, hz1, hz2, hz3⟩
    · exact Or.inl (Or.inl ⟨z, h1, hz1⟩)
    · exact Or.inl (Or.inr ⟨z, h2, hz2⟩)
    · exact Or.inr ⟨z, h3, hz3⟩
  obtain ⟨W_slot, hWslot_open, hJ3_sub, hWslot_N, hWslot_pw, hWslot_lf⟩ :=
    swFinal_exists_pairwiseDisjoint_lf_openRooms Joint3 (fun i => N_br (swFinalGroupF_owner Sel i))
      hJ3_cl hJ3_pw hJ3_lf (fun i => hNp.1 (swFinalGroupF_owner Sel i))
      (fun i => Set.union_subset (Set.union_subset
        ((hKin_sub i).trans (swFinalRoom01_U_slot_req_props hFull h04A i).2.1)
        ((hKout_sub i).trans (swFinalRoom01_U_slot_req_props hFull h04A i).2.1)) (hD_N i))
  -- Step 2: Same-slot open separation of `K_in i` and `D_thin i`:
  choose U_inD U_Din hUinD_open hUDin_open hKin_UinD hD_UDin hUinD_disj using
    fun i : J => swFinalRoom01_separate_two_closed (hKin_cl i) (hD_cl i) (hKin_allD i i)
  -- Step 3: Global open separation of `⋃ x, K_base x` from `(⋃ i, K_out i) ∪ (⋃ i, D_thin i)`:
  have hBaseAll_cl : IsClosed (⋃ x, K_base x) := hKbase_lf.isClosed_iUnion hKbase_cl
  have hOutDAll_cl : IsClosed ((⋃ i, K_out i) ∪ (⋃ i, D_thin i)) :=
    (hKout_lf.isClosed_iUnion hKout_cl).union (hD_lf.isClosed_iUnion hD_cl)
  have hBase_disj_OutD : Disjoint (⋃ x, K_base x) ((⋃ i, K_out i) ∪ (⋃ i, D_thin i)) :=
    Set.disjoint_iUnion_left.mpr fun x => Disjoint.union_right
      (Set.disjoint_iUnion_right.mpr fun i => (hKout_allBase i x).symm)
      (Set.disjoint_iUnion_right.mpr fun i =>
        ((swFinalRoom01_U_base_req_props hFull h04A x).2.2.2.2.2.2 i).symm.mono_left (hKbase_sub x))
  obtain ⟨Ω_base, Ω_outD, hΩbase_open, hΩoutD_open, hBaseAll_Ω, hOutDAll_Ω, hΩ_disj⟩ :=
    swFinalRoom01_separate_two_closed hBaseAll_cl hOutDAll_cl hBase_disj_OutD
  -- Step 4: Pairwise-disjoint LF open branch clusters `K_base x ∪ ⋃ j, K_in (slot x j)`:
  let Cluster (x : SwFinalGroupFPosIdx Sel) : Set M :=
    K_base x ∪ ⋃ j : Fin (swFinalGroupF_g Sel x), K_in (swFinalGroupF_slot Sel x j)
  have hCl_cl (x : SwFinalGroupFPosIdx Sel) : IsClosed (Cluster x) :=
    (hKbase_cl x).union (isClosed_iUnion_of_finite fun j => hKin_cl (swFinalGroupF_slot Sel x j))
  have hCl_pw : Pairwise (Disjoint on Cluster) := fun x y hxy =>
    ((hKbase_pw hxy).union_right (Set.disjoint_iUnion_right.mpr fun j =>
      (hKin_otherBase y x j hxy.symm).symm)).union_left
      ((Set.disjoint_iUnion_left.mpr fun j => hKin_otherBase x y j hxy).union_right
        (Set.disjoint_iUnion_left.mpr fun j₁ => Set.disjoint_iUnion_right.mpr fun j₂ =>
          hKin_pw (fun h => by
            have hp : (⟨x, j₁⟩ : (z : SwFinalGroupFPosIdx Sel) × Fin (swFinalGroupF_g Sel z)) = ⟨y, j₂⟩ :=
              swFinalGroupF_hSlot_inj Sel h
            exact hxy (congrArg Sigma.fst hp))))
  have hCl_lf : LocallyFinite Cluster := (swFinalRoom01_N_br_lf Sel R).subset fun x =>
    Set.union_subset ((hKbase_sub x).trans (swFinalRoom01_U_base_req_props hFull h04A x).2.1)
      (Set.iUnion_subset fun j => (hKin_sub (swFinalGroupF_slot Sel x j)).trans (by
        have h := (swFinalRoom01_U_slot_req_props hFull h04A (swFinalGroupF_slot Sel x j)).2.1
        rwa [swFinalGroupF_owner_slot] at h))
  obtain ⟨Ω_cl, hΩcl_open, hCl_Ω, _, hΩcl_pw, hΩcl_lf⟩ :=
    swFinal_exists_pairwiseDisjoint_lf_openRooms Cluster (fun _ => Set.univ) hCl_cl hCl_pw hCl_lf
      (fun _ => isOpen_univ) (fun _ => Set.subset_univ _)
  -- Step 5: Assemble the 4 explicit open rooms `(W_base, W_in, W_out, W_D)`:
  let W_base (x : SwFinalGroupFPosIdx Sel) : Set M := Ω_cl x ∩ Ω_base ∩ U_base x
  let W_in (i : J) : Set M := Ω_cl (swFinalGroupF_owner Sel i) ∩ W_slot i ∩ U_inD i ∩ U_slot i
  let W_out (i : J) : Set M := Ω_outD ∩ W_slot i ∩ U_slot i
  let W_D (i : J) : Set M := Ω_outD ∩ W_slot i ∩ U_Din i
  have hKin_in_Ωcl (i : J) : K_in i ⊆ Ω_cl (swFinalGroupF_owner Sel i) := by
    obtain ⟨⟨x, j⟩, hEq⟩ := (swFinalGroupF_slot_bijective Sel).2 i
    have hown : swFinalGroupF_owner Sel i = x := by rw [← hEq, swFinalGroupF_owner_slot]
    rw [hown, ← hEq]
    exact (Set.subset_iUnion (fun k : Fin (swFinalGroupF_g Sel x) =>
      K_in (swFinalGroupF_slot Sel x k)) j).trans (Set.subset_union_right.trans (hCl_Ω x))
  refine ⟨W_base, W_in, W_out, W_D,
    fun x => ((hΩcl_open x).inter hΩbase_open).inter (swFinalRoom01_U_base_req_props hFull h04A x).1,
    fun i => (((hΩcl_open (swFinalGroupF_owner Sel i)).inter (hWslot_open i)).inter (hUinD_open i)).inter
      (swFinalRoom01_U_slot_req_props hFull h04A i).1,
    fun i => (hΩoutD_open.inter (hWslot_open i)).inter (swFinalRoom01_U_slot_req_props hFull h04A i).1,
    fun i => (hΩoutD_open.inter (hWslot_open i)).inter (hUDin_open i),
    fun x => Set.subset_inter (Set.subset_inter (Set.subset_union_left.trans (hCl_Ω x))
      ((Set.subset_iUnion K_base x).trans hBaseAll_Ω)) (hKbase_sub x),
    fun i => Set.subset_inter (Set.subset_inter (Set.subset_inter (hKin_in_Ωcl i)
      ((Set.subset_union_left.trans Set.subset_union_left).trans (hJ3_sub i))) (hKin_UinD i)) (hKin_sub i),
    fun i => Set.subset_inter (Set.subset_inter
      (((Set.subset_iUnion K_out i).trans Set.subset_union_left).trans hOutDAll_Ω)
      ((Set.subset_union_right.trans Set.subset_union_left).trans (hJ3_sub i))) (hKout_sub i),
    fun i => Set.subset_inter (Set.subset_inter
      (((Set.subset_iUnion D_thin i).trans Set.subset_union_right).trans hOutDAll_Ω)
      (Set.subset_union_right.trans (hJ3_sub i))) (hD_UDin i),
    fun i j hij => (hWslot_pw hij).mono (fun _ h => h.1.2) (fun _ h => h.1.2),
    hWslot_lf.subset (fun _ _ h => h.1.2), ?_⟩
  exact
    { hWbase_pw := fun x y hxy => (hΩcl_pw hxy).mono (fun _ h => h.1.1) (fun _ h => h.1.1)
      hWbase_lf := hΩcl_lf.subset fun _ _ h => h.1.1
      hWin_pw := fun i j hij => (hWslot_pw hij).mono (fun _ h => h.1.1.2) (fun _ h => h.1.1.2)
      hWin_lf := hWslot_lf.subset fun _ _ h => h.1.1.2
      hWout_pw := fun i j hij => (hWslot_pw hij).mono (fun _ h => h.1.2) (fun _ h => h.1.2)
      hWout_lf := hWslot_lf.subset fun _ _ h => h.1.2
      hWin_otherOut := fun i j hji => (hWslot_pw hji.symm).mono (fun _ h => h.1.1.2) (fun _ h => h.1.2)
      hWin_allD := fun i j => by
        by_cases hji : j = i
        · subst hji; exact (hUinD_disj j).mono (fun _ h => h.1.2) (fun _ h => h.2)
        · exact (hWslot_pw (Ne.symm hji)).mono (fun _ h => h.1.1.2) (fun _ h => h.1.2)
      hWout_otherD := fun i j hji => (hWslot_pw hji.symm).mono (fun _ h => h.1.2) (fun _ h => h.1.2)
      hWin_otherBase := fun x y j hxy =>
        (hΩcl_pw hxy).mono (fun _ h => by simpa [swFinalGroupF_owner_slot] using h.1.1.1)
          (fun _ h => h.1.1)
      hWout_allBase := fun i x => hΩ_disj.symm.mono (fun _ h => h.1.1) (fun _ h => h.1.2)
      hWD_allBase := fun i x => hΩ_disj.symm.mono (fun _ h => h.1.1) (fun _ h => h.1.2)
      hWbase_P1 := fun x => (swFinalRoom01_U_base_req_props hFull h04A x).2.2.1.mono_left (fun _ h => h.2)
      hWbase_zero := fun x => (swFinalRoom01_U_base_req_props hFull h04A x).2.2.2.1.mono_left (fun _ h => h.2)
      hWin_obs := fun x j => by
        have h := (swFinalRoom01_U_slot_req_props hFull h04A (swFinalGroupF_slot Sel x j)).2.2.1
        rw [swFinalGroupF_owner_slot] at h
        exact h.mono_left (fun _ hm => hm.2)
      hWout_obs := fun x j => by
        have h := (swFinalRoom01_U_slot_req_props hFull h04A (swFinalGroupF_slot Sel x j)).2.2.1
        rw [swFinalGroupF_owner_slot] at h
        exact h.mono_left (fun _ hm => hm.2)
      hWin_zero := fun i => (swFinalRoom01_U_slot_req_props hFull h04A i).2.2.2.1.mono_left (fun _ h => h.2)
      hWout_zero := fun i => (swFinalRoom01_U_slot_req_props hFull h04A i).2.2.2.1.mono_left (fun _ h => h.2)
      hTop_Wbase := fun i x =>
        (swFinal_topOpenCore_disj_of_topAll (swFinalRoom01_U_base_req_props hFull h04A x).2.2.2.2.1 i).mono_right
          (fun _ h => h.2)
      hTop_Win := fun i j =>
        (swFinal_topOpenCore_disj_of_topAll (swFinalRoom01_U_slot_req_props hFull h04A j).2.2.2.2 i).mono_right
          (fun _ h => h.2)
      hTop_Wout := fun i j =>
        (swFinal_topOpenCore_disj_of_topAll (swFinalRoom01_U_slot_req_props hFull h04A j).2.2.2.2 i).mono_right
          (fun _ h => h.2)
      hWbase_N := fun x _ h => (swFinalRoom01_U_base_req_props hFull h04A x).2.1 h.2
      hWin_N := fun x j _ h => by
        have hsub := (swFinalRoom01_U_slot_req_props hFull h04A (swFinalGroupF_slot Sel x j)).2.1
        rw [swFinalGroupF_owner_slot] at hsub
        exact hsub h.2
      hWout_N := fun x j _ h => by
        have hsub := (swFinalRoom01_U_slot_req_props hFull h04A (swFinalGroupF_slot Sel x j)).2.1
        rw [swFinalGroupF_owner_slot] at hsub
        exact hsub h.2
      hWD_N := fun x j _ h => by
        have hsub := hWslot_N (swFinalGroupF_slot Sel x j)
        rw [swFinalGroupF_owner_slot] at hsub
        exact hsub h.1.2 }

/-- **1-Shot 28-Field Closure Directly on Actual Pieces `(C, A_in, A_out)` (`swFinalRoom01_28Fields_of_pieces`)**:
Automatically proves closedness of `BasePunc x`, `InAnn i`, `OutAnn i`, builds all open rooms via
`swFinalRoom01_openRooms_and_roomPack_of_closedPieces`, and returns ALL **28** global fields
`SwFinalRoom28Fields` via `SwFinal_01.swFinal_join_of_rooms`! -/
theorem swFinalRoom01_28Fields_of_pieces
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
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2) (δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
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
    SwFinalRoom28Fields sep G Sel CA_ext CB_ext C u δ (swFinalGroupF_slot Sel) A_in A_out
      (swFinalRoom01_N_br Sel R) := by
  obtain ⟨W_base, W_in, W_out, W_D, _, _, _, _, hB_W, hI_W, hO_W, hD_W, _, _, hPack⟩ :=
    swFinalRoom01_openRooms_and_roomPack_of_closedPieces hFull h04A
      (swFinalBasePunc C u δ) (fun i => (A_in i).F '' cdx25B_annulus) (fun i => (A_out i).F '' cdx25B_annulus)
      (swFinalRoom01_isClosed_basePunc C u δ)
      (fun i => (cdx25B_regular_annulus_compact (A_in i)).isClosed)
      (fun i => (cdx25B_regular_annulus_compact (A_out i)).isClosed)
      hBase_sub hIn_sub hOut_sub hBase_pw hIn_pw hOut_pw
      hIn_otherOut hIn_allD hOut_otherD hIn_otherBase hOut_allBase
  exact swFinal_join_of_rooms hPack hB_W hI_W hO_W hD_W hIn_open_ownOut hOut_disj_ownD hIn_disj_ownBase

/-- **1-Shot Endgame Plug-in to `Sub24_08F3` (`swFinalRoom01_controlledInvariant_of_pieces`)**:
Discharges ALL 5 Group F fields + ALL 28 global room fields automatically and emits
`(SwV3BSub32P1Good ∧ SwV3BSub32P2Good) ∧ ∃ S2, CdxAstraV3BControlledInvariant`! -/
theorem swFinalRoom01_controlledInvariant_of_pieces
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
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (R_src : SwFinalGroupFPosIdx Sel → ℝ) (hRsrc0 : ∀ x, 0 < R_src x) (hRsrc1 : ∀ x, R_src x < 1)
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2) (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (hδ0 : ∀ x j, 0 < δ x j) (hε0 : ∀ x j, 0 < ε_p x j) (hε_le : ∀ x j, ε_p x j ≤ 1 / 2)
    (hu_col_in : ∀ x j, ‖u x j‖ + (1 + ε_p x j) * δ x j < R_src x)
    (hu_col_disj : ∀ x, Pairwise fun j₁ j₂ =>
      (1 + ε_p x j₁) * δ x j₁ + (1 + ε_p x j₂) * δ x j₂ < ‖u x j₁ - u x j₂‖)
    (hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (hZeroWall : ∀ x (u' : Euc 2), ‖u'‖ < 1 →
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
    (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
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
    (∃ (st : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x))
      (CA : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisA j₂))
      (CB : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisB j₂)),
      SwV3BSub32P1Good sep st ∧ SwV3BSub32P2Good sep st CA CB) ∧
    (∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2) := by
  have hNp := swFinalRoom01_N_br_props Sel R
  have h28 := swFinalRoom01_28Fields_of_pieces hFull h04A C u δ A_in A_out
    hBase_sub hIn_sub hOut_sub hBase_pw hIn_pw hOut_pw hIn_otherOut hIn_allD hOut_otherD
    hIn_otherBase hOut_allBase hIn_open_ownOut hOut_disj_ownD hIn_disj_ownBase
  exact sub24_08F3_canonical04A_join_splitPole_to_P1P2_and_controlledInvariant
    hFull h04A C (swFinalGroupF_g Sel) (swFinalGroupF_hg Sel) R_src hRsrc0 hRsrc1 u δ ε_p
    hδ0 hε0 hε_le hu_col_in hu_col_disj hC_inj hC_punc_lower hZeroWall
    (swFinalGroupF_slot Sel) (swFinalGroupF_hSlot_inj Sel) b_q b_w A_in A_out hSeam hRim_in hRim_out
    h28.hBase_pw h28.hBase_lf h28.hIn_pw h28.hIn_lf h28.hOut_pw h28.hOut_lf
    h28.hIn_open_ownOut h28.hIn_otherOut h28.hIn_disj_allD h28.hOut_disj_ownD h28.hOut_disj_otherD
    h28.hIn_disj_ownBase h28.hIn_disj_otherBase h28.hOut_disj_allBase h28.hD_disj_allBase
    h28.hBase_P1 h28.hBase_zero h28.hIn_obs h28.hOut_obs h28.hIn_zero h28.hOut_zero
    h28.hTop_core_base h28.hTop_core_in h28.hTop_core_out
    (swFinalRoom01_N_br Sel R) hNp.1 hNp.2.1
    h28.hBase_N h28.hIn_N h28.hOut_N h28.hD_N

end RoomSkeleton

#print axioms Poincare4DModern.Core.swFinalRoom01_N_br_props
#print axioms Poincare4DModern.Core.swFinalRoom01_cornerBall_sub_ownerN_br
#print axioms Poincare4DModern.Core.swFinalRoom01_N_br_lf
#print axioms Poincare4DModern.Core.swFinalRoom01_ownerN_br_lf
#print axioms Poincare4DModern.Core.swFinalRoom01_U_base_req_props
#print axioms Poincare4DModern.Core.swFinalRoom01_U_slot_req_props
#print axioms Poincare4DModern.Core.swFinalRoom01_openRooms_and_roomPack_of_closedPieces
#print axioms Poincare4DModern.Core.swFinalRoom01_28Fields_of_pieces
#print axioms Poincare4DModern.Core.swFinalRoom01_controlledInvariant_of_pieces

end Poincare4DModern.Core
