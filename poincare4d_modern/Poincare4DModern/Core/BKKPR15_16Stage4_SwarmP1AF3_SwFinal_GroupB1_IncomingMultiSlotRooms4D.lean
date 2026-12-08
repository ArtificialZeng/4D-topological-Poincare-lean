/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_00_SupplyLedger4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_Room01_BaseAndSlotRoomSkeleton4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_02_PureRealParameterChain4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupE2_TopCapCoreAvoid4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03B_GeneralizedExitRimAndSeamReady4D

/-!
# Frontier #3 Endgame — Group B1 (`SwFinal_GroupB1`): Multi-Slot Incoming Open Rooms, `SwFinal_02` Separated Exit Angles & Concrete `SwP1Wire_03B` Exterior Tubes
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupB1_IncomingMultiSlotRooms4D`)

Compact (`≤ 28 KB`), zero-overlap Group B support & concrete exterior-tube instantiation module
(per `#480` & `#502`), mirroring `SwFinal_GroupC1` directly on `SwFinalCanonical08F2Good`,
unified strong `swFinalRoom01_N_br`, `SwFinal_02`, `SwFinal_GroupE2`, and compiled `SwP1Wire_03B`:

1. **`swFinalB1_U_in_req_props`**:
   Defines the canonical per-slot incoming open ambient corridor
   `swFinalB1_U_in_req i ⊆ swFinalRoom01_U_slot_req i ⊆ swFinalRoom01_N_br (owner i)`
   avoiding `swFinalSlotObs`, `swFinalZeroCores`, `swFinalTopAll`, ALL thin `d = 1/2` donors
   `swFinalE1ThinDonorUnion R` (verbatim `#20 hIn_disj_allD`), ALL foreign full donors
   `swFinalE1FullDonor R j` (`j ≠ i`, verbatim `#37 hIn_otherOut`, while preserving the own
   donor puncture box `swFinalE1FullDonor R i` for `#26 hSeam`!), and ALL other-branch original
   cap cores `G.C y` (`y ≠ owner i`), with automatic `LocallyFinite`.
2. **`swFinalB1_multiSlot_separated_exitAngles`**:
   Unconditionally constructs per-slot separated A/B exit angles `(γ_p, s₂_exit, θ_exit, φ_exit, lam_ang)`
   via `SwFinal_02.swFinal02_angularSepChain` on finite Stage-1 torus fibers `s2b_inTor_finite Sel`,
   simultaneously satisfying ALL `SwP1Wire_03A` AND `SwP1Wire_03B` (`W2`) angle inequalities plus
   strict same-torus separation `lam_ang i + lam_ang j < |· - ·|` across both A- and B-partners.
3. **`swFinalB1_allOrigCores_clear_retHalf_and_openTor`**:
   Proves `AllCores := ⋃ y, Set.range (G.C y).disc.core` is closed and disjoint from BOTH
   `swP1Wire03BRetHalf S1 k` and `swP1Wire03BOpenTor S1 t` (enabling `AllCores` directly inside
   `SwP1Wire_03B`'s `Z_user` for unconditional `#24 hIn_zero` and other-branch core clearance!).
4. **`swFinalB1_exists_incoming_multiSlot_openRooms_of_closedSkeleton`**:
   Expands ANY pairwise-disjoint closed incoming skeleton `K_in i ⊆ swFinalB1_U_in_req i` into
   pairwise-disjoint, locally-finite open rooms `W_in i ⊆ swFinalB1_U_in_req i` (zero manual LF!).
5. **`swFinalB1_canonical08F2_concrete_wire03B_extTubes_and_openRooms`**:
   Unconditionally instantiates `SwP1Wire_03B.swP1Wire03B_canonical04A_exitRim_to_pole_tubes` on
   `SwFinalCanonical08F2Good` with our `SwFinal_02` separated A/B angles, `W_room i := swFinalRoom01_N_br (owner i)`,
   and `Z_user := AllCores ∪ Z_extra_user`, producing concrete pairwise-disjoint locally-finite
   `A_ext : J → Cdx25B2RegularAnnulus M` and pairwise-disjoint locally-finite open rooms
   `W_ext i ⊆ V_ent i ⊆ swFinalRoom01_N_br (owner i)` clearing Stage-1, Whitney obstacle, `M_A1/M_B1`,
   `v6StepDKbB`, `s2bLocalFillGropeUnion`, outer collars, `swFinalTopAll`, `swFinalE1ThinDonorUnion`,
   `extra05E_crescentUnion`, ALL `G.C y` cores, and `Z_extra_user`, with full `W3` entrance bounds.
6. **`swFinalB1_close_groupB_7fields_of_in_Win`**:
   1-call discharge of all 7 verbatim `Sub24_08F3` Group-B/E2 ledger fields (`#18 hIn_pw`,
   `#19 hIn_lf`, `#20 hIn_disj_allD`, `#23 hIn_obs`, `#24 hIn_zero`, `#25 hIn_N`, `#40 hTop_core_in`)
   plus foreign full-donor `#37` and other-branch core avoidance from `A_in i ⊆ W_in i`.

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

section GroupB1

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
  {Sel : Extra05EPunctureSelection G}
  {R : Bool → CdxAstraV3BDonorFamily Sel}
  {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
  {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
  {b_clif : Qv.Q.S.κ → ℝ}

local notation "I_par" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "I_pos" => SwFinalGroupFPosIdx Sel
local notation "J_don" => Bool × S2BPuncIdx Sel

/-! ## Section 1: Canonical Incoming Ambient Corridors (`swFinalB1_U_in_req`) -/

/-- Partner Stage-1 parallel-torus index `(k, j, hpar)` of slot `i : Bool × S2BPuncIdx Sel`. -/
abbrev swFinalB1_torOf (i : J_don) : SwarmV5.SwarmStage1ParPunctureIdx S1 :=
  s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1

/-- Union of all foreign full `d = 1` donors `swFinalE1FullDonor R j` (`j ≠ i`). -/
def swFinalB1_otherFullDonors (R : Bool → CdxAstraV3BDonorFamily Sel) (i : J_don) : Set M :=
  ⋃ j : {j : J_don // j ≠ i}, swFinalE1FullDonor R j.1

/-- Union of all original cap 2D cores on branches `y ≠ (swFinalGroupF_owner Sel i).1`. -/
def swFinalB1_otherOrigCores (i : J_don) : Set M :=
  ⋃ y : {y : I_par // y ≠ (swFinalGroupF_owner Sel i).1}, Set.range (G.C y.1).disc.core

/-- Canonical open per-slot incoming ambient corridor `U_in_req i ⊆ swFinalRoom01_U_slot_req i ⊆ N_br (owner i)`
clearing `swFinalSlotObs`, `swFinalZeroCores`, `swFinalTopAll`, ALL thin `d = 1/2` donors
`swFinalE1ThinDonorUnion R` (`#20`), ALL foreign full donors `D_full j` (`j ≠ i`, `#37`), and
ALL other-branch original cap cores `G.C y` (`y ≠ owner i`), while honestly keeping the own donor
puncture box `swFinalE1FullDonor R i` unblocked for the pole seam `#26 hSeam`. -/
def swFinalB1_U_in_req (R : Bool → CdxAstraV3BDonorFamily Sel)
    (CA_ext : ∀ i : J_don,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : J_don,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (i : J_don) : Set M :=
  swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i ∩
    (swFinalE1ThinDonorUnion R)ᶜ ∩
    (swFinalB1_otherFullDonors R i)ᶜ ∩
    (swFinalB1_otherOrigCores (G := G) (Sel := Sel) i)ᶜ

private lemma swFinalB1_otherFullDonors_isClosed
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (i : J_don) : IsClosed (swFinalB1_otherFullDonors R i) :=
  (h04A.hR_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
    (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
      (((R j.1.1).torus j.1.2).htor_cd.continuousOn.mono ((R j.1.1).torus j.1.2).htor_dom_full)).isClosed

private lemma swFinalB1_otherOrigCores_isClosed (i : J_don) :
    IsClosed (swFinalB1_otherOrigCores (G := G) (Sel := Sel) i) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  exact ((G.lf.comp_injective Subtype.val_injective).subset fun y => (G.C y.1).disc.range_core_subset).isClosed_iUnion
    fun y => (isCompact_range (G.C y.1).disc.core.continuous).isClosed

/-- **Theorem 1 (`swFinalB1_U_in_req_props`)**:
On `SwFinalCanonical08F2Good`, `swFinalB1_U_in_req` is open, locally finite, contained in
`swFinalRoom01_U_slot_req` and unified strong `swFinalRoom01_N_br (owner i)`, and clears
`swFinalSlotObs`, `swFinalZeroCores`, `swFinalTopAll`, ALL thin donors `swFinalE1ThinDonorUnion R`,
ALL foreign full donors `swFinalE1FullDonor R j` (`j ≠ i`), and ALL other-branch original cores. -/
theorem swFinalB1_U_in_req_props
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif) :
    let U_in := swFinalB1_U_in_req (sep := sep) (G := G) (Sel := Sel) R CA_ext CB_ext
    (∀ i : J_don, IsOpen (U_in i)) ∧
    LocallyFinite U_in ∧
    (∀ i : J_don, U_in i ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i) ∧
    (∀ i : J_don, U_in i ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i)) ∧
    (∀ i : J_don, Disjoint (U_in i) (swFinalSlotObs sep (swFinalGroupF_owner Sel i).1)) ∧
    (∀ i : J_don, Disjoint (U_in i) (swFinalZeroCores G Sel)) ∧
    (∀ i : J_don, Disjoint (U_in i) (swFinalTopAll CA_ext CB_ext)) ∧
    (∀ i : J_don, Disjoint (U_in i) (swFinalE1ThinDonorUnion R)) ∧
    (∀ i j : J_don, j ≠ i → Disjoint (U_in i) (swFinalE1FullDonor R j)) ∧
    (∀ i : J_don, ∀ y : I_par, y ≠ (swFinalGroupF_owner Sel i).1 →
      Disjoint (U_in i) (Set.range (G.C y).disc.core)) := by
  intro U_in
  have hThin_cl : IsClosed (swFinalE1ThinDonorUnion R) :=
    (swFinalE1_donorUnions_closed_and_clear hGood.h04A).2.1
  have hSub_slot (i : J_don) : U_in i ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i :=
    fun _ h => h.1.1.1
  have hSub_N (i : J_don) : U_in i ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) :=
    (hSub_slot i).trans (swFinalRoom01_U_slot_req_props hFull hGood.h04A i).2.1
  refine ⟨fun i => (((swFinalRoom01_U_slot_req_props hFull hGood.h04A i).1.inter hThin_cl.isOpen_compl).inter
      (swFinalB1_otherFullDonors_isClosed hGood.h04A i).isOpen_compl).inter
      (swFinalB1_otherOrigCores_isClosed (G := G) (Sel := Sel) i).isOpen_compl,
    (swFinalRoom01_ownerN_br_lf Sel R).subset hSub_N,
    hSub_slot, hSub_N,
    fun i => (swFinalRoom01_U_slot_req_props hFull hGood.h04A i).2.2.1.mono_left (hSub_slot i),
    fun i => (swFinalRoom01_U_slot_req_props hFull hGood.h04A i).2.2.2.1.mono_left (hSub_slot i),
    fun i => (swFinalRoom01_U_slot_req_props hFull hGood.h04A i).2.2.2.2.mono_left (hSub_slot i),
    fun i => Set.disjoint_left.mpr fun _ h => h.1.1.2,
    fun i j hji => Set.disjoint_left.mpr fun _ h hj => h.1.2 (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩),
    fun i y hy => Set.disjoint_left.mpr fun _ h hy' => h.2 (Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hy'⟩)⟩

/-! ## Section 2: `SwFinal_02` Multi-Slot Separated Exit Angles (`03A` & `03B` Compatible) -/

/-- **Theorem 2 (`swFinalB1_multiSlot_separated_exitAngles`)**:
Using `SwFinal_02.swFinal02_angularSepChain` on finite Stage-1 torus fibers (`s2b_inTor_finite Sel`),
produces separated per-slot exit angles `(γ_p, s₂_exit, θ_exit, φ_exit, lam_ang)` simultaneously
satisfying ALL `SwP1Wire_03A` AND `SwP1Wire_03B` (`W2`) window inequalities for BOTH A- and
B-partners, with `lam_ang i + lam_ang j < |· - ·|` on every shared Stage-1 torus! -/
theorem swFinalB1_multiSlot_separated_exitAngles
    (isB : J_don → Bool) (lam_cap : J_don → ℝ) (hlam_cap : ∀ i : J_don, 0 < lam_cap i) :
    ∃ (γ_p s₂_exit θ_exit φ_exit lam_ang : J_don → ℝ),
      (∀ i : J_don, -(5 / 8 : ℝ) < γ_p i ∧ γ_p i < -(1 / 4 : ℝ)) ∧
      (∀ i : J_don, (3 / 8 : ℝ) < s₂_exit i ∧ s₂_exit i < 3 / 4) ∧
      -- Exact `SwP1Wire_03A` / `SwP1Wire_03` bounds:
      (∀ i : J_don, |γ_p i| < Real.pi - 1 / 4) ∧
      (∀ i : J_don, s₂_exit i ≠ 0 ∧ |s₂_exit i| ≤ 3 / 4) ∧
      (∀ i : J_don, -Real.pi + 3 / 8 ≤
        if isB i then (if 0 ≤ s₂_exit i then s₂_exit i - Real.pi else s₂_exit i + Real.pi) else γ_p i) ∧
      (∀ i : J_don,
        (if isB i then (if 0 ≤ s₂_exit i then s₂_exit i - Real.pi else s₂_exit i + Real.pi) else γ_p i) ≤ 7 / 16) ∧
      -- Exact `SwP1Wire_03B` (`W2`) general A/B exit-angle bounds:
      (∀ i : J_don, -Real.pi + 3 / 8 ≤ θ_exit i ∧ θ_exit i ≤ 7 / 16) ∧
      (∀ i : J_don, |φ_exit i| < Real.pi - 1 / 4) ∧
      (∀ i : J_don, (1 / 2 : ℝ) ≤ |θ_exit i| ∨ (1 / 2 : ℝ) ≤ |φ_exit i|) ∧
      -- Strict same-torus separation (`SwFinal_02`):
      (∀ i : J_don, 0 < lam_ang i ∧ lam_ang i ≤ 1 / 8 ∧ lam_ang i ≤ lam_cap i) ∧
      (∀ i j : J_don, i ≠ j → swFinalB1_torOf (Sel := Sel) i = swFinalB1_torOf (Sel := Sel) j →
        lam_ang i + lam_ang j < |γ_p i - γ_p j| ∧
        lam_ang i + lam_ang j < |s₂_exit i - s₂_exit j| ∧
        lam_ang i + lam_ang j < |θ_exit i - θ_exit j| ∧
        lam_ang i + lam_ang j < |φ_exit i - φ_exit j|) := by
  classical
  let torOf : J_don → SwarmV5.SwarmStage1ParPunctureIdx S1 := swFinalB1_torOf (S1 := S1) (sep := sep) (Sel := Sel)
  have hFib_fin (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : {i : J_don | torOf i = t}.Finite :=
    ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (s2b_inTor_finite Sel t)).subset
      fun ⟨_, _⟩ hp => ⟨Set.mem_univ _, hp⟩
  let fibSet (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Finset J_don := (hFib_fin t).toFinset
  have hFib_mem (i : J_don) : i ∈ fibSet (torOf i) := (hFib_fin (torOf i)).mem_toFinset.mpr rfl
  let eqv (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Fin (fibSet t).card ≃ {i : J_don // i ∈ fibSet t} :=
    (fibSet t).equivFin.symm
  have hEach (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      ∃ (s_t lam_t : Fin (fibSet t).card → ℝ),
        (∀ m, (0 : ℝ) < s_t m ∧ s_t m < 1 / 4) ∧
        (∀ m, 0 < lam_t m ∧ lam_t m ≤ 1 / 8 ∧ lam_t m ≤ lam_cap (eqv t m).1) ∧
        Pairwise (fun m₁ m₂ : Fin (fibSet t).card => lam_t m₁ + lam_t m₂ < |s_t m₁ - s_t m₂|) := by
    obtain ⟨s_t, lam_t, hs, hlam, hsep, _⟩ :=
      swFinal02_angularSepChain (lo := 0) (hi := 1 / 4) (by norm_num)
        (fun m => min (1 / 8) (lam_cap (eqv t m).1))
        (fun m => lt_min (by norm_num) (hlam_cap _))
    exact ⟨s_t, lam_t, hs, fun m => ⟨(hlam m).1, (hlam m).2.2.trans (min_le_left _ _),
      (hlam m).2.2.trans (min_le_right _ _)⟩, hsep⟩
  choose s_t lam_t hs_t hlam_t hsep_t using hEach
  let idx (i : J_don) : Fin (fibSet (torOf i)).card := (eqv (torOf i)).symm ⟨i, hFib_mem i⟩
  have hidx_apply (i : J_don) : (eqv (torOf i) (idx i)).1 = i :=
    congrArg Subtype.val ((eqv (torOf i)).apply_symm_apply ⟨i, hFib_mem i⟩)
  let s_slot (i : J_don) : ℝ := s_t (torOf i) (idx i)
  let lam_ang (i : J_don) : ℝ := lam_t (torOf i) (idx i)
  let γ_p (i : J_don) : ℝ := -(5 / 8 : ℝ) + s_slot i
  let s₂_exit (i : J_don) : ℝ := (3 / 8 : ℝ) + s_slot i
  let θ_exit (i : J_don) : ℝ := if isB i then -(5 / 4 : ℝ) + s_slot i else -(5 / 8 : ℝ) + s_slot i
  let φ_exit (i : J_don) : ℝ := if isB i then -(5 / 4 : ℝ) + s_slot i else (1 / 2 : ℝ) + s_slot i
  have hs_bd (i : J_don) : (0 : ℝ) < s_slot i ∧ s_slot i < 1 / 4 := hs_t (torOf i) (idx i)
  have hlam_bd (i : J_don) : 0 < lam_ang i ∧ lam_ang i ≤ 1 / 8 ∧ lam_ang i ≤ lam_cap i := by
    have h := hlam_t (torOf i) (idx i); rwa [hidx_apply i] at h
  have hpi := Real.pi_gt_three
  have hsep_s {i j : J_don} (hij : i ≠ j) (ht : torOf i = torOf j) :
      lam_ang i + lam_ang j < |s_slot i - s_slot j| := by
    let mi : Fin (fibSet (torOf i)).card := idx i
    let mj : Fin (fibSet (torOf i)).card := (eqv (torOf i)).symm ⟨j, (hFib_fin (torOf i)).mem_toFinset.mpr ht.symm⟩
    have hm_ne : mi ≠ mj := fun hEq => hij (by
      have h1 := congrArg (fun m => (eqv (torOf i) m).1) hEq
      have h2 : (eqv (torOf i) mj).1 = j := congrArg Subtype.val ((eqv (torOf i)).apply_symm_apply _)
      rw [hidx_apply i, h2] at h1; exact h1)
    have hEq_t : ∀ (t₁ t₂ : SwarmV5.SwarmStage1ParPunctureIdx S1) (h : t₁ = t₂)
        (hj₁ : j ∈ fibSet t₁) (hj₂ : j ∈ fibSet t₂),
        s_t t₂ ((eqv t₂).symm ⟨j, hj₂⟩) = s_t t₁ ((eqv t₁).symm ⟨j, hj₁⟩) ∧
        lam_t t₂ ((eqv t₂).symm ⟨j, hj₂⟩) = lam_t t₁ ((eqv t₁).symm ⟨j, hj₁⟩) := fun _ _ h _ _ => by
      subst h; exact ⟨rfl, rfl⟩
    obtain ⟨hj_s, hj_l⟩ := hEq_t (torOf i) (torOf j) ht
      ((hFib_fin (torOf i)).mem_toFinset.mpr ht.symm) (hFib_mem j)
    change lam_t (torOf i) mi + lam_t (torOf j) (idx j) < |s_t (torOf i) mi - s_t (torOf j) (idx j)|
    rw [hj_s, hj_l]; exact hsep_t (torOf i) hm_ne
  refine ⟨γ_p, s₂_exit, θ_exit, φ_exit, lam_ang,
    fun i => ⟨by dsimp only [γ_p]; linarith [(hs_bd i).1], by dsimp only [γ_p]; linarith [(hs_bd i).2]⟩,
    fun i => ⟨by dsimp only [s₂_exit]; linarith [(hs_bd i).1], by dsimp only [s₂_exit]; linarith [(hs_bd i).2]⟩,
    fun i => abs_lt.mpr ⟨by dsimp only [γ_p]; linarith [(hs_bd i).1], by dsimp only [γ_p]; linarith [(hs_bd i).2]⟩,
    fun i => ⟨by dsimp only [s₂_exit]; linarith [(hs_bd i).1],
      abs_le.mpr ⟨by dsimp only [s₂_exit]; linarith [(hs_bd i).1], by dsimp only [s₂_exit]; linarith [(hs_bd i).2]⟩⟩,
    fun i => by
      cases hbi : isB i
      · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [γ_p]; linarith [(hs_bd i).1]
      · simp only [↓reduceIte, show (0 : ℝ) ≤ s₂_exit i by dsimp only [s₂_exit]; linarith [(hs_bd i).1]]
        dsimp only [s₂_exit]; linarith [(hs_bd i).1],
    fun i => by
      cases hbi : isB i
      · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [γ_p]; linarith [(hs_bd i).2]
      · simp only [↓reduceIte, show (0 : ℝ) ≤ s₂_exit i by dsimp only [s₂_exit]; linarith [(hs_bd i).1]]
        dsimp only [s₂_exit]; linarith [(hs_bd i).2],
    fun i => by
      dsimp only [θ_exit]; cases hbi : isB i <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith [(hs_bd i).1, (hs_bd i).2],
    fun i => by
      dsimp only [φ_exit]; cases hbi : isB i <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> exact abs_lt.mpr ⟨by linarith [(hs_bd i).1], by linarith [(hs_bd i).2]⟩,
    fun i => by
      dsimp only [θ_exit, φ_exit]; cases hbi : isB i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        right; rw [abs_of_pos (by linarith [(hs_bd i).1])]; linarith [(hs_bd i).1]
      · simp only [↓reduceIte]
        right; rw [abs_of_neg (by linarith [(hs_bd i).2])]; linarith [(hs_bd i).2],
    hlam_bd, fun i j hij ht => ?_⟩
  have hss := hsep_s hij ht
  have hli := (hlam_bd i).2.1
  have hlj := (hlam_bd j).2.1
  have hsi := hs_bd i; have hsj := hs_bd j
  refine ⟨by simpa [γ_p] using hss, by simpa [s₂_exit] using hss, ?_, ?_⟩
  · dsimp only [θ_exit]; cases hbi : isB i <;> cases hbj : isB j <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · simpa using hss
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
    · simpa using hss
  · dsimp only [φ_exit]; cases hbi : isB i <;> cases hbj : isB j <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · simpa using hss
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
    · simpa using hss

/-! ## Section 3: Unconditional `AllCores` Clearance of `RetHalf` & `OpenTor` (`SwP1Wire_03B` `W1`) -/

private lemma swFinalB1_parBdry_eq_torusBasis (y : I_par) (q : attachingRegion) :
    let j : Fin (S1.C y.1).g := (Sum.elim id id y.2.1).cast (sep.hG_eq y.1)
    (s2bParBdry y).map q =
      (S1.t y.1).torusMap j (if y.2.1.isLeft then torusBasisAMap q else torusBasisBMap q) := by
  rcases y with ⟨k, ⟨s, hp⟩⟩
  obtain ⟨hG, _, hA, hB⟩ := S1.stage1_basis_props k
  cases s with
  | inl j₀ =>
    have hcast : (j₀.cast (sep.hG_eq k)).cast hG.symm = j₀ := Fin.ext rfl
    simpa [s2bParBdry, hcast] using hA (j₀.cast (sep.hG_eq k)) q
  | inr j₀ =>
    have hcast : (j₀.cast (sep.hG_eq k)).cast hG.symm = j₀ := Fin.ext rfl
    simpa [s2bParBdry, hcast] using hB (j₀.cast (sep.hG_eq k)) q

private lemma swFinalB1_antiDist_gt_one {t : ℝ} (ht : |t| ≤ 1 / 8) :
    (1 : ℝ) < ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 := by
  have hpi := Real.pi_gt_three
  have hcos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have h0 : (rotAngle2D t torusAntiE0 - torusBaseE0) 0 < -1 := by
    simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero]
    linarith
  have hle : |(rotAngle2D t torusAntiE0 - torusBaseE0) 0| ≤ ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ :=
    Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
  have hgt1 : 1 < |(rotAngle2D t torusAntiE0 - torusBaseE0) 0| := by
    rw [abs_of_neg (by linarith)]; linarith
  nlinarith [abs_nonneg ((rotAngle2D t torusAntiE0 - torusBaseE0) 0),
    norm_nonneg (rotAngle2D t torusAntiE0 - torusBaseE0)]

private lemma swFinalB1_torusBasis_disj_retBase (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (isA : Bool) (q : attachingRegion) :
    (S1.t k).torusMap j (if isA then torusBasisAMap q else torusBasisBMap q) ∉
      S1.B.swarmRetainedBase S1.ρ k := by
  intro hmem_ret
  have hmem_mod : (if isA then torusBasisAMap q else torusBasisBMap q) ∈ modelPuncturedTorus4D := by
    cases isA
    · exact (torusBasis_mem_and_not_bdry.2 q).1
    · exact (torusBasis_mem_and_not_bdry.1 q).1
  have hinter : (S1.t k).torusMap j (if isA then torusBasisAMap q else torusBasisBMap q) ∈
      ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 ''
        {p : StandardHandle | ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖(p.1 : Euc 2) - (S1.C k).u m‖})) ∩
      ((S1.t k).torusMap j '' modelPuncturedTorus4D) :=
    ⟨hmem_ret, ⟨_, hmem_mod, rfl⟩⟩
  rw [(S1.t k).hbase_inter_torus j] at hinter
  rcases hinter with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
  let δ_c : ℝ := (S1.δ k).1 j
  have hδc0 : 0 < δ_c := (S1.C k).size_pos (S1.δ k) j
  let α_p : BoundaryS1 := ⟨δ_c⁻¹ • ((p.1 : Euc 2) - (S1.C k).u j), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδc0.le),
      hpj, inv_mul_cancel₀ hδc0.ne']⟩
  have hup : (S1.C k).u j + δ_c • α_p.1 = p.1.1 := by
    dsimp only [α_p]; rw [smul_smul, mul_inv_cancel₀ hδc0.ne', one_smul, add_sub_cancel]
  let p_att : attachingRegion := ⟨(⟨α_p.1, sphere_subset_closedBall α_p.2⟩, p.2), α_p.2⟩
  have hgl0 := (S1.t k).hseam_glue j p_att
  have hgl : (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) =
      (S1.t k).torusMap j (torusThickMap ((S1.t k).seamParam j α_p).1.1.1 ((S1.t k).seamParam j α_p).1.2.1 p.2.1) := by
    convert hgl0 using 2
    exact congrArg handleToEuc4 (Prod.ext (Subtype.ext hup.symm) rfl)
  have hM1 : torusThickMap ((S1.t k).seamParam j α_p).1.1.1 ((S1.t k).seamParam j α_p).1.2.1 p.2.1 ∈
      modelPuncturedTorus4D :=
    ⟨(((S1.t k).seamParam j α_p).1, p.2), ⟨le_of_eq ((S1.t k).seamParam j α_p).2.symm, trivial⟩, rfl⟩
  have hzeq := (S1.t k).htor_inj j hM1 hmem_mod (hgl.symm.trans hEq)
  have hinv1 := torusThickInv_leftInverse
    (mem_sphere_zero_iff_norm.mp ((S1.t k).seamParam j α_p).1.1.2)
    (mem_sphere_zero_iff_norm.mp ((S1.t k).seamParam j α_p).1.2.2)
    (mem_closedBall_zero_iff.mp p.2.2)
  have hseam_sq : ‖((S1.t k).seamParam j α_p).1.1.1 - torusBaseE0‖ ^ 2 +
      ‖((S1.t k).seamParam j α_p).1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := ((S1.t k).seamParam j α_p).2
  have hq0 : |(1 / 8 : ℝ) * (q.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    have h0 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  have hanti_gt := swFinalB1_antiDist_gt_one hq0
  cases isA
  · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisBMap] at hzeq
    have hinv2 := torusThickInv_leftInverse
      (θ := rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0)
      (φ := q.1.1.1)
      (v := rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 1) torusAntiE0)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (mem_sphere_zero_iff_norm.mp q.2)
      (le_of_eq (by rw [norm_rotAngle2D, norm_torusAntiE0]))
    have hθ : ((S1.t k).seamParam j α_p).1.1.1 = rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0 := by
      have h := congrArg torusThickInvTheta hzeq; rwa [hinv1.1, hinv2.1] at h
    rw [hθ] at hseam_sq
    nlinarith [sq_nonneg ‖((S1.t k).seamParam j α_p).1.2.1 - torusBaseE0‖]
  · simp only [↓reduceIte, torusBasisAMap] at hzeq
    have hinv2 := torusThickInv_leftInverse
      (θ := q.1.1.1)
      (φ := rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0)
      (v := rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 1) torusBaseE0)
      (mem_sphere_zero_iff_norm.mp q.2)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (le_of_eq (by rw [norm_rotAngle2D, norm_torusBaseE0]))
    have hφ : ((S1.t k).seamParam j α_p).1.2.1 = rotAngle2D ((1 / 8 : ℝ) * q.1.2.1 0) torusAntiE0 := by
      have h := congrArg torusThickInvPhi hzeq; rwa [hinv1.2.1, hinv2.2.1] at h
    rw [hφ] at hseam_sq
    nlinarith [sq_nonneg ‖((S1.t k).seamParam j α_p).1.1.1 - torusBaseE0‖]

/-- **Theorem 3 (`swFinalB1_allOrigCores_clear_retHalf_and_openTor`)**:
Unconditionally proves `AllCores := ⋃ y : I_par, Set.range (G.C y).disc.core` is closed and
completely disjoint from BOTH `swP1Wire03BRetHalf S1 k` and `swP1Wire03BOpenTor S1 t` — ready to
enter `SwP1Wire_03B`'s `Z_user` directly for unconditional `#24 hIn_zero` + other-branch core clearance! -/
theorem swFinalB1_allOrigCores_clear_retHalf_and_openTor :
    let AllCores : Set M := ⋃ y : I_par, Set.range (G.C y).disc.core
    IsClosed AllCores ∧
    (∀ k : Qv.Q.S.κ, Disjoint (swP1Wire03BRetHalf S1 k) AllCores) ∧
    (∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1, Disjoint (swP1Wire03BOpenTor S1 t) AllCores) := by
  intro AllCores
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAll_cl : IsClosed AllCores :=
    (G.lf.subset fun y => (G.C y).disc.range_core_subset).isClosed_iUnion
      fun y => (isCompact_range (G.C y).disc.core.continuous).isClosed
  have hRet_sub_retBase (k : Qv.Q.S.κ) : swP1Wire03BRetHalf S1 k ⊆ S1.B.swarmRetainedBase S1.ρ k := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨huHalf, huRet⟩, hv⟩, rfl⟩, rfl⟩
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (huHalf.le.trans (by norm_num))⟩, ⟨v, hv⟩)
    exact ⟨handleToEuc4 p, ⟨p, huRet, rfl⟩, rfl⟩
  have hRet_sub_S1 (k : Qv.Q.S.κ) : swP1Wire03BRetHalf S1 k ⊆ (S1.T k).stage.toThickened.thickening :=
    (hRet_sub_retBase k).trans (by rw [S1.stage1_thickening_eq]; exact subset_union_left)
  have hOpenTor_sub_S1 (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      swP1Wire03BOpenTor S1 t ⊆ (S1.T t.1).stage.toThickened.thickening :=
    fun _ hy => S1.stage1_thickening_eq t.1 ▸ Or.inr (Set.mem_iUnion.mpr ⟨t.2.1, Set.image_mono Set.sdiff_subset hy⟩)
  refine ⟨hAll_cl, fun k => Set.disjoint_iUnion_right.mpr fun y => ?_,
    fun t => Set.disjoint_iUnion_right.mpr fun y => ?_⟩
  · rw [Set.disjoint_right]
    rintro _ ⟨u, rfl⟩ hret
    by_cases hu : (u : Euc 2) ∈ OpenD2
    · exact G.open_disj y u hu
        (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, hRet_sub_S1 k hret⟩)))
    · have hu1 : ‖(u : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2)
          (not_lt.mp (by simpa [OpenD2, Metric.mem_ball, dist_zero_right] using hu))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hcore_eq : (G.C y).disc.core u = (s2bParBdry y).map q := (G.C y).disc.agrees_boundary q
      rw [hcore_eq, swFinalB1_parBdry_eq_torusBasis (sep := sep) y q] at hret
      let j_y : Fin (S1.C y.1).g := (Sum.elim id id y.2.1).cast (sep.hG_eq y.1)
      by_cases hky : k = y.1
      · subst hky
        exact swFinalB1_torusBasis_disj_retBase y.1 j_y y.2.1.isLeft q (hRet_sub_retBase y.1 hret)
      · have hmem_mod : (if y.2.1.isLeft then torusBasisAMap q else torusBasisBMap q) ∈ modelPuncturedTorus4D := by
          cases y.2.1.isLeft
          · exact (torusBasis_mem_and_not_bdry.2 q).1
          · exact (torusBasis_mem_and_not_bdry.1 q).1
        have hmem_Ty : (S1.t y.1).torusMap j_y (if y.2.1.isLeft then torusBasisAMap q else torusBasisBMap q) ∈
            (S1.T y.1).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq y.1]
          exact Or.inr (Set.mem_iUnion.mpr ⟨j_y, _, hmem_mod, rfl⟩)
        exact Set.disjoint_left.mp (S1.stage1_pw hky) (hRet_sub_S1 k hret) hmem_Ty
  · rw [Set.disjoint_right]
    rintro _ ⟨u, rfl⟩ hopen
    by_cases hu : (u : Euc 2) ∈ OpenD2
    · exact G.open_disj y u hu
        (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨t.1, hOpenTor_sub_S1 t hopen⟩)))
    · have hu1 : ‖(u : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2)
          (not_lt.mp (by simpa [OpenD2, Metric.mem_ball, dist_zero_right] using hu))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hcore_eq : (G.C y).disc.core u = (s2bParBdry y).map q := (G.C y).disc.agrees_boundary q
      rw [hcore_eq, swFinalB1_parBdry_eq_torusBasis (sep := sep) y q] at hopen
      let j_y : Fin (S1.C y.1).g := (Sum.elim id id y.2.1).cast (sep.hG_eq y.1)
      have hmem_mod : (if y.2.1.isLeft then torusBasisAMap q else torusBasisBMap q) ∈ modelPuncturedTorus4D := by
        cases y.2.1.isLeft
        · exact (torusBasis_mem_and_not_bdry.2 q).1
        · exact (torusBasis_mem_and_not_bdry.1 q).1
      rcases hopen with ⟨w, ⟨hw_mod, hw_notAB⟩, hEq⟩
      by_cases hty : t.1 = y.1
      · rcases t with ⟨k_t, ⟨j_t, hpar_t⟩⟩
        dsimp only at hty hEq; subst hty
        by_cases hj : j_t = j_y
        · subst hj
          have hw_eq := (S1.t y.1).htor_inj j_y hw_mod hmem_mod hEq
          apply hw_notAB; rw [hw_eq]
          cases y.2.1.isLeft
          · exact Or.inr ⟨q, rfl⟩
          · exact Or.inl ⟨q, rfl⟩
        · exact Set.disjoint_left.mp ((S1.t y.1).htor_pw hj) ⟨w, hw_mod, hEq⟩ ⟨_, hmem_mod, rfl⟩
      · have hmem_Ty : (S1.t y.1).torusMap j_y (if y.2.1.isLeft then torusBasisAMap q else torusBasisBMap q) ∈
            (S1.T y.1).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq y.1]
          exact Or.inr (Set.mem_iUnion.mpr ⟨j_y, _, hmem_mod, rfl⟩)
        have hmem_Tt : (S1.t t.1).torusMap t.2.1 w ∈ (S1.T t.1).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq t.1]
          exact Or.inr (Set.mem_iUnion.mpr ⟨t.2.1, w, hw_mod, rfl⟩)
        exact Set.disjoint_left.mp (S1.stage1_pw hty) hmem_Tt (hEq ▸ hmem_Ty)

/-! ## Section 4: Multi-Slot Open Incoming Room Builder & Concrete `SwP1Wire_03B` Instantiation -/

/-- **Theorem 4 (`swFinalB1_exists_incoming_multiSlot_openRooms_of_closedSkeleton`)**:
Mirror of `SwFinal_GroupC1.swFinalC1_exists_poleToDonor_multiSlot_openRooms`: expands ANY closed,
pairwise-disjoint incoming skeleton `K_in i ⊆ swFinalB1_U_in_req i` (automatic `LocallyFinite`
from `swFinalRoom01_ownerN_br_lf`!) into pairwise-disjoint, locally-finite open incoming corridors
`W_in i ⊆ swFinalB1_U_in_req i ⊆ swFinalRoom01_N_br (owner i)`. -/
theorem swFinalB1_exists_incoming_multiSlot_openRooms_of_closedSkeleton
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    (K_in : J_don → Set M)
    (hK_cl : ∀ i : J_don, IsClosed (K_in i))
    (hK_pw : Pairwise (Disjoint on K_in))
    (hK_sub : ∀ i : J_don, K_in i ⊆ swFinalB1_U_in_req (sep := sep) (G := G) (Sel := Sel) R CA_ext CB_ext i) :
    ∃ W_in : J_don → Set M,
      (∀ i : J_don, IsOpen (W_in i)) ∧
      (∀ i : J_don, K_in i ⊆ W_in i) ∧
      (∀ i : J_don, W_in i ⊆ swFinalB1_U_in_req (sep := sep) (G := G) (Sel := Sel) R CA_ext CB_ext i) ∧
      (∀ i : J_don, W_in i ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i)) ∧
      Pairwise (Disjoint on W_in) ∧
      LocallyFinite W_in ∧
      (∀ i : J_don, Disjoint (W_in i) (swFinalSlotObs sep (swFinalGroupF_owner Sel i).1)) ∧
      (∀ i : J_don, Disjoint (W_in i) (swFinalZeroCores G Sel)) ∧
      (∀ i : J_don, Disjoint (W_in i) (swFinalTopAll CA_ext CB_ext)) ∧
      (∀ i : J_don, Disjoint (W_in i) (swFinalE1ThinDonorUnion R)) ∧
      (∀ i j : J_don, j ≠ i → Disjoint (W_in i) (swFinalE1FullDonor R j)) ∧
      (∀ i : J_don, ∀ y : I_par, y ≠ (swFinalGroupF_owner Sel i).1 →
        Disjoint (W_in i) (Set.range (G.C y).disc.core)) := by
  have hP := swFinalB1_U_in_req_props hFull hGood
  have hK_lf : LocallyFinite K_in := hP.2.1.subset hK_sub
  obtain ⟨W_in, hW_open, hK_W, hW_sub, hW_pw, hW_lf⟩ :=
    swFinal_exists_pairwiseDisjoint_lf_openRooms K_in
      (swFinalB1_U_in_req (sep := sep) (G := G) (Sel := Sel) R CA_ext CB_ext)
      hK_cl hK_pw hK_lf hP.1 hK_sub
  exact ⟨W_in, hW_open, hK_W, hW_sub, fun i => (hW_sub i).trans (hP.2.2.2.1 i), hW_pw, hW_lf,
    fun i => (hP.2.2.2.2.1 i).mono_left (hW_sub i),
    fun i => (hP.2.2.2.2.2.1 i).mono_left (hW_sub i),
    fun i => (hP.2.2.2.2.2.2.1 i).mono_left (hW_sub i),
    fun i => (hP.2.2.2.2.2.2.2.1 i).mono_left (hW_sub i),
    fun i j hji => (hP.2.2.2.2.2.2.2.2.1 i j hji).mono_left (hW_sub i),
    fun i y hy => (hP.2.2.2.2.2.2.2.2.2 i y hy).mono_left (hW_sub i)⟩

/-- **Theorem 5 (`swFinalB1_canonical08F2_concrete_wire03B_extTubes_and_openRooms`)**:
Unconditionally instantiates `SwP1Wire_03B.swP1Wire03B_canonical04A_exitRim_to_pole_tubes` on
`SwFinalCanonical08F2Good` using `SwFinal_02` separated A/B exit angles, unified strong
`W_room i := swFinalRoom01_N_br Sel R (owner i)`, and `Z_user := AllCores ∪ Z_extra_user`,
outputting concrete pairwise-disjoint locally-finite exterior tubes `A_ext` AND pairwise-disjoint
locally-finite open rooms `W_ext i ⊆ V_ent i ⊆ swFinalRoom01_N_br (owner i)` clearing Stage-1,
Whitney obstacle, `M_A1/M_B1`, `v6StepDKbB`, `s2bLocalFillGropeUnion`, outer collars,
`swFinalTopAll`, `swFinalE1ThinDonorUnion`, `extra05E_crescentUnion`, ALL original cap cores
`⋃ y, Set.range (G.C y).disc.core` (hence `#24 hIn_zero`!), and `Z_extra_user`, together with
full `W3` sharp entrance-side separation! -/
theorem swFinalB1_canonical08F2_concrete_wire03B_extTubes_and_openRooms
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    (isB sgn flipW : J_don → Bool)
    (lam_cap ρ_cap R_hi_cap : J_don → ℝ)
    (hlam_cap : ∀ i : J_don, 0 < lam_cap i)
    (hρcap : ∀ i : J_don, 0 < ρ_cap i) (hRhicap : ∀ i : J_don, 1 < R_hi_cap i)
    {Z_extra_user : Set M} (hZex_cl : IsClosed Z_extra_user)
    (hZex_retHalf : ∀ k : Qv.Q.S.κ, Disjoint (swP1Wire03BRetHalf S1 k) Z_extra_user)
    (hZex_torOpen : ∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1, Disjoint (swP1Wire03BOpenTor S1 t) Z_extra_user) :
    let AllCores : Set M := ⋃ y : I_par, Set.range (G.C y).disc.core
    let Z_extObs : Set M :=
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) ∪
        v6StepDKbB Qv ∪
        s2bLocalFillGropeUnion S1 ∪
        (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪
        swFinalTopAll CA_ext CB_ext ∪ swFinalE1ThinDonorUnion R ∪
        extra05E_crescentUnion Qv ∪ (AllCores ∪ Z_extra_user)
    ∃ (θ_exit φ_exit lam_ang : J_don → ℝ) (z_p : J_don → ClosedD2)
      (A_ext : J_don → Cdx25B2RegularAnnulus M) (b_pole : J_don → Bool)
      (R_v δ_eff q_eff ρ_eff R_hi : J_don → ℝ) (W_ext : J_don → Set M),
      (∀ i : J_don, 0 < lam_ang i ∧ lam_ang i ≤ 1 / 8 ∧ lam_ang i ≤ lam_cap i) ∧
      (∀ i j : J_don, i ≠ j → swFinalB1_torOf (Sel := Sel) i = swFinalB1_torOf (Sel := Sel) j →
        lam_ang i + lam_ang j < |θ_exit i - θ_exit j| ∧
        lam_ang i + lam_ang j < |φ_exit i - φ_exit j|) ∧
      Pairwise (Disjoint on fun i : J_don => (A_ext i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i : J_don => (A_ext i).F '' cdx25B_annulus) ∧
      (∀ i : J_don, IsOpen (W_ext i)) ∧
      Pairwise (Disjoint on W_ext) ∧
      LocallyFinite W_ext ∧
      ∀ i : J_don,
        let t := swFinalB1_torOf (Sel := Sel) i
        let Φ_B := (S1.B.base t.1).F (S1.ρ t.1)
        let s_dir : ℝ := if sgn i then 1 else -1
        let exitAng : ℝ := if isB i then θ_exit i else φ_exit i
        ‖(z_p i).1‖ < Qv.Q.bandStart t.1 ∧
        (Qv.Q.S.whitney t.1).core (z_p i) = ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
        (∀ m : Fin (S1.C t.1).g, (S1.δ t.1).1 m < ‖(z_p i).1 - (S1.C t.1).u m‖) ∧
        1 < R_v i - δ_eff i ∧ R_v i + 2 * δ_eff i < 9 / 8 ∧ 0 < δ_eff i ∧ 0 < q_eff i ∧
        0 < ρ_eff i ∧ ρ_eff i ≤ ρ_cap i ∧ 1 < R_hi i ∧ R_hi i < min (9 / 8) (R_hi_cap i) ∧
        (A_ext i).F '' cdx25B_annulus ⊆ W_ext i ∧
        W_ext i ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) ∧
        Disjoint (W_ext i) Z_extObs ∧
        (∀ q : attachingRegion,
          (A_ext i).F (handleToEuc4 q.1) =
            (S1.t t.1).torusMap t.2.1
              (if isB i then
                torusThickMap (rotAngle2D (θ_exit i) torusBaseE0)
                  (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D (φ_exit i) torusBaseE0))
                  ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1)
              else
                torusThickMap (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D (θ_exit i) torusBaseE0))
                  (rotAngle2D (φ_exit i) torusBaseE0)
                  ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1))) ∧
        (∀ q : attachingRegion,
          (A_ext i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            Φ_B (euc2ProdToEuc4 ((z_p i).1 + ρ_eff i • tgReflY2D (flipW i) (tgReflX2D (b_pole i) q.1.2.1),
              R_hi i • q.1.1.1))) ∧
        (∀ a v : Euc 2, |a 0| < Real.pi → |a 1| < Real.pi →
          (1 / 16 : ℝ) ≤ ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
            ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
          1 < ‖v‖ →
          (‖v‖ < R_v i - δ_eff i →
            (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉
              (A_ext i).F '' cdx25B_annulus) ∧
          (‖v‖ < R_v i + 2 * δ_eff i →
            s_dir * ((if isB i then a 0 else a 1) - exitAng) < 0 →
            (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉
              (A_ext i).F '' cdx25B_annulus) ∧
          (‖v‖ < R_v i + 2 * δ_eff i →
            s_dir * ((if isB i then a 0 else a 1) - exitAng) ≤ 0 →
            ∀ z ∈ cdx25B_annulus, 1 < ‖(euc4ToEuc2Prod z).1‖ →
              (A_ext i).F z ≠
                (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))))) := by
  classical
  intro AllCores Z_extObs
  obtain ⟨_, _, θ_exit, φ_exit, lam_ang, _, _, _, _, _, _, hθ_bd, hφ_lt, hout, hlam_bd, hAng_sep⟩ :=
    swFinalB1_multiSlot_separated_exitAngles (S1 := S1) (sep := sep) (Sel := Sel) isB lam_cap hlam_cap
  obtain ⟨hAll_cl, hAll_retHalf, hAll_openTor⟩ :=
    swFinalB1_allOrigCores_clear_retHalf_and_openTor (S1 := S1) (sep := sep) (G := G)
  have hNprops := swFinalRoom01_N_br_props Sel R
  let W_room (i : J_don) : Set M := swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i)
  have hBaseEq (i : J_don) : cdxAstra25_partnerBase Sel i.2 = (swFinalB1_torOf (Sel := Sel) i).1 := by
    dsimp only [cdxAstra25_partnerBase, swFinalB1_torOf]
    rcases (Sel.partner i.2.1 i.2.2).1 with ⟨k, ⟨j | j, h⟩⟩ <;> rfl
  have hS1_sub_W (i : J_don) :
      (S1.T (swFinalB1_torOf (Sel := Sel) i).1).stage.toThickened.thickening ⊆ W_room i := by
    rcases i with ⟨b, ⟨x_val, u⟩⟩
    have hEq := hBaseEq (b, ⟨x_val, u⟩)
    dsimp only [W_room, swFinalGroupF_owner]
    rw [← hEq]
    exact hNprops.2.2.2.2.2.1 ⟨x_val, Finset.ne_empty_of_mem u.2⟩ u
  have hW_retHalf (i : J_don) : swP1Wire03BRetHalf S1 (swFinalB1_torOf (Sel := Sel) i).1 ⊆ W_room i := by
    rintro y ⟨_, ⟨⟨u, v⟩, ⟨⟨huH, huR⟩, hv⟩, rfl⟩, rfl⟩
    apply hS1_sub_W i
    rw [S1.stage1_thickening_eq]
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (huH.le.trans (by norm_num))⟩, ⟨v, hv⟩)
    exact Or.inl ⟨handleToEuc4 p, ⟨p, huR, rfl⟩, rfl⟩
  have hW_torOpen (i : J_don) : swP1Wire03BOpenTor S1 (swFinalB1_torOf (Sel := Sel) i) ⊆ W_room i := by
    intro y hy
    apply hS1_sub_W i
    rw [S1.stage1_thickening_eq]
    exact Or.inr (Set.mem_iUnion.mpr ⟨(swFinalB1_torOf (Sel := Sel) i).2.1, Set.image_mono Set.sdiff_subset hy⟩)
  obtain ⟨z_p, A_ext, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, V_ent, hPw, hLf, hEach⟩ :=
    swP1Wire03B_canonical04A_exitRim_to_pole_tubes hFull hGood.h04A isB sgn flipW θ_exit φ_exit
      (fun i => (hθ_bd i).1) (fun i => (hθ_bd i).2) hφ_lt hout ρ_cap R_hi_cap hρcap hRhicap
      W_room (fun i => hNprops.1 _) hW_retHalf hW_torOpen
      (hAll_cl.union hZex_cl)
      (fun k => (hAll_retHalf k).union_right (hZex_retHalf k))
      (fun t => (hAll_openTor t).union_right (hZex_torOpen t))
  have hAnn_cl : IsClosed cdx25B_annulus := by
    have hEq : cdx25B_annulus =
        {z : Euc4 | (1 : ℝ) ≤ ‖euc4FstCLM z‖} ∩
          ({z : Euc4 | ‖euc4FstCLM z‖ ≤ 3 / 2} ∩ {z : Euc4 | ‖euc4SndCLM z‖ ≤ 1}) := by
      ext z; exact Iff.rfl
    rw [hEq]
    exact (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  have hAnn_cpt : IsCompact cdx25B_annulus :=
    (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hAnn_cl
      fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
          exact swP1Wire03_norm_sq_euc2Prod (euc4FstCLM z) (euc4SndCLM z)
        have h1 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
        have h2 : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
        nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]
  have hK_cl (i : J_don) : IsClosed ((A_ext i).F '' cdx25B_annulus) :=
    (hAnn_cpt.image_of_continuousOn
      ((A_ext i).hcd.continuousOn.mono (A_ext i).hSub)).isClosed
  obtain ⟨W_ext, hWext_open, hA_sub_W, hW_sub_V, hW_pw, hW_lf⟩ :=
    swFinal_exists_pairwiseDisjoint_lf_openRooms (fun i => (A_ext i).F '' cdx25B_annulus) V_ent
      hK_cl hPw hLf (fun i => (hEach i).2.2.2.2.2.2.2.2.2.2.2.1)
      (fun i => (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.1)
  refine ⟨θ_exit, φ_exit, lam_ang, z_p, A_ext, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, W_ext,
    hlam_bd, fun i j hij ht => ⟨(hAng_sep i j hij ht).2.2.1, (hAng_sep i j hij ht).2.2.2⟩,
    hPw, hLf, hWext_open, hW_pw, hW_lf, fun i => ?_⟩
  rcases hEach i with ⟨hz1, hz2, hz3, h1, h2, h3, h4, h5, h6, h7, h8,
    _, _, hVW, _, hVdisj, hIn, hOut, _, hW3⟩
  exact ⟨hz1, hz2, hz3, h1, h2, h3, h4, h5, h6, h7, h8, hA_sub_W i,
    (hW_sub_V i).trans hVW, hVdisj.mono_left (hW_sub_V i), hIn, hOut, hW3⟩

/-! ## Section 5: 1-Shot 7-Field Group B/E2 Closer (`#18/#19/#20/#23/#24/#25/#40` + `#37`) -/

/-- **Theorem 6 (`swFinalB1_close_groupB_7fields_of_in_Win`)**:
Mirror of `SwFinal_GroupC1.swFinalC1_close_groupC_7fields_of_in_Wout`: from
`∀ i, (A_in i).F '' cdx25B_annulus ⊆ W_in i` inside pairwise-disjoint locally-finite open rooms
`W_in i ⊆ swFinalB1_U_in_req i`, discharges ALL **7** verbatim `Sub24_08F3` Group-B/E2 ledger
fields (`#18 hIn_pw`, `#19 hIn_lf`, `#20 hIn_disj_allD`, `#23 hIn_obs`, `#24 hIn_zero`,
`#25 hIn_N`, `#40 hTop_core_in`) plus foreign full-donor (`#37`) and other-branch core clearances! -/
theorem swFinalB1_close_groupB_7fields_of_in_Win
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    (W_in : J_don → Set M)
    (hW_pw : Pairwise (Disjoint on W_in))
    (hW_lf : LocallyFinite W_in)
    (hW_sub : ∀ i : J_don, W_in i ⊆ swFinalB1_U_in_req (sep := sep) (G := G) (Sel := Sel) R CA_ext CB_ext i)
    (A_in : J_don → Cdx25B2RegularAnnulus M)
    (hA_in_W : ∀ i : J_don, (A_in i).F '' cdx25B_annulus ⊆ W_in i) :
    -- Ledger `#18` (`hIn_pw`)
    Pairwise (Disjoint on fun i : J_don => (A_in i).F '' cdx25B_annulus) ∧
    -- Ledger `#19` (`hIn_lf`)
    LocallyFinite (fun i : J_don => (A_in i).F '' cdx25B_annulus) ∧
    -- Ledger `#20` (`hIn_disj_allD`)
    (∀ i j : J_don, Disjoint ((A_in i).F '' cdx25B_annulus) (swFinalThinDonor R j)) ∧
    -- Ledger `#23` (`hIn_obs`)
    (∀ x (j : Fin (swFinalGroupF_g Sel x)),
      Disjoint ((A_in (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus)
        (swFinalSlotObs sep x.1)) ∧
    -- Ledger `#24` (`hIn_zero`)
    (∀ (i : J_don) (y : {y : I_par // Sel.P y = ∅}),
      Disjoint ((A_in i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core)) ∧
    -- Ledger `#25` (`hIn_N`) on unified strong `swFinalRoom01_N_br`
    (∀ x (j : Fin (swFinalGroupF_g Sel x)),
      (A_in (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus ⊆ swFinalRoom01_N_br Sel R x) ∧
    -- Ledger `#40` (`hTop_core_in`)
    (∀ i j : J_don, Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_in j).F '' cdx25B_annulus)) ∧
    -- Bonus foreign full-donor (`#37 hIn_otherOut`) & other-branch core (`#22` support) clearances:
    (∀ i j : J_don, j ≠ i → Disjoint ((A_in i).F '' cdx25B_annulus) (swFinalE1FullDonor R j)) ∧
    (∀ i : J_don, ∀ y : I_par, y ≠ (swFinalGroupF_owner Sel i).1 →
      Disjoint ((A_in i).F '' cdx25B_annulus) (Set.range (G.C y).disc.core)) := by
  have hP := swFinalB1_U_in_req_props hFull hGood
  have hSubU (i : J_don) :
      (A_in i).F '' cdx25B_annulus ⊆ swFinalB1_U_in_req (sep := sep) (G := G) (Sel := Sel) R CA_ext CB_ext i :=
    (hA_in_W i).trans (hW_sub i)
  refine ⟨fun i j hij => (hW_pw hij).mono (hA_in_W i) (hA_in_W j),
    hW_lf.subset hA_in_W,
    fun i j => (hP.2.2.2.2.2.2.2.1 i).mono (hSubU i)
      (Set.subset_iUnion (fun k : J_don => swFinalE1ThinDonor R k) j),
    fun x j => by
      have h := (hP.2.2.2.2.1 (swFinalGroupF_slot Sel x j)).mono_left (hSubU (swFinalGroupF_slot Sel x j))
      rwa [swFinalGroupF_owner_slot] at h,
    fun i y => (hP.2.2.2.2.2.1 i).mono (hSubU i)
      (Set.subset_iUnion (fun z : {z : I_par // Sel.P z = ∅} => Set.range (G.C z.1).disc.core) y),
    fun x j => by
      have h := (hSubU (swFinalGroupF_slot Sel x j)).trans (hP.2.2.2.1 (swFinalGroupF_slot Sel x j))
      rwa [swFinalGroupF_owner_slot] at h,
    fun i j => swFinal_topOpenCore_disj_of_topAll ((hP.2.2.2.2.2.2.1 j).mono_left (hSubU j)) i,
    fun i j hji => (hP.2.2.2.2.2.2.2.2.1 i j hji).mono_left (hSubU i),
    fun i y hy => (hP.2.2.2.2.2.2.2.2.2 i y hy).mono_left (hSubU i)⟩

end GroupB1

#print axioms swFinalB1_U_in_req_props
#print axioms swFinalB1_multiSlot_separated_exitAngles
#print axioms swFinalB1_allOrigCores_clear_retHalf_and_openTor
#print axioms swFinalB1_exists_incoming_multiSlot_openRooms_of_closedSkeleton
#print axioms swFinalB1_canonical08F2_concrete_wire03B_extTubes_and_openRooms
#print axioms swFinalB1_close_groupB_7fields_of_in_Win

end Poincare4DModern.Core
