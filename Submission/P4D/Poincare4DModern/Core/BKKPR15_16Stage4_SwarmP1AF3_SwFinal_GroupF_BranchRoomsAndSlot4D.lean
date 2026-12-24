/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08F3_Canonical04ASplitPoleJoinToHP1Av34D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02_SpliceRimsTo02F1AndTopCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group F: Canonical Two-Flank Slot Map, Body-Diameter Branch Rooms & Donor Room Skeleton
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupF_BranchRoomsAndSlot4D`)

Discharges `SwFinalLedger` Group F fields **`#43` (`hSlot_inj`), `#44` (`hN_open`), `#45` (`hN_small`)**,
plus **`#1` (`hg`)**, **`#42` (`hD_N`)**, and the pairwise-disjoint locally-finite per-puncture donor
open-room skeleton `W_D i ⊆ N_br (owner i)` on any `SwV3BSub32Canonical04AGood` instance:
1. Canonical definitional two-flank slot map `swFinalGroupF_g`, `swFinalGroupF_slot`,
   `swFinalGroupF_owner` (matching `SwMultiGlue_05` & `SwP1LinkA_03` `Fin (n + n)` verbatim), with
   `swFinalGroupF_hg` (`#1`), `swFinalGroupF_hSlot_inj` (`#43`), and `swFinalGroupF_slot_bijective`.
2. Canonical open body-diameter branch rooms `swFinalGroupF_N_br` via
   `CdxSolUltra_02.cdxSolUltra_actualDonors_multiPartner_bodyRoom`, proving verbatim
   `swFinalGroupF_hN_open` (`#44`), `swFinalGroupF_hN_small` (`#45`), `swFinalGroupF_hD_N` (`#42`),
   and containment of `G.C x.1` framing, every partner cap core, every partner `S1.T` thickening,
   and every full `d = 1` donor torus.
3. Per-puncture pairwise-disjoint, locally-finite open donor rooms `W_D i ⊆ N_br (owner i)`
   (`swFinalGroupF_perPuncture_donorRooms`) clearing `AllCores` and all foreign top-cap framings,
   ready for direct `import` by Groups A, B, C, D, E and `SwFinal_01`.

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

section GroupFBranchRoomsAndSlot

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

/-- Positive-branch index type `{x // Sel.P x ≠ ∅}` (verbatim from `Sub24_08F3` / `SwFinal_00`). -/
abbrev SwFinalGroupFPosIdx (Sel : Extra05EPunctureSelection G) : Type :=
  {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}

/-- Number of selected crossings on a positive branch `x`. -/
def swFinalGroupF_n (Sel : Extra05EPunctureSelection G) (x : SwFinalGroupFPosIdx Sel) : ℕ :=
  (Sel.P x.1).card

/-- Number of two-flank puncture slots `n + n` on a positive branch `x` (matches `SwMultiGlue_05`). -/
def swFinalGroupF_g (Sel : Extra05EPunctureSelection G) (x : SwFinalGroupFPosIdx Sel) : ℕ :=
  swFinalGroupF_n Sel x + swFinalGroupF_n Sel x

/-- Canonical enumeration of crossings `Sel.P x.1` by `Fin (swFinalGroupF_n Sel x)`. -/
def swFinalGroupF_puncEquiv (Sel : Extra05EPunctureSelection G) (x : SwFinalGroupFPosIdx Sel) :
    Fin (swFinalGroupF_n Sel x) ≃ {u : ClosedD2 // u ∈ Sel.P x.1} :=
  (Sel.P x.1).equivFin.symm

/-- Parent crossing index in `Fin n` for a two-flank puncture index `j : Fin (n + n)`. -/
def swFinalGroupF_parent (Sel : Extra05EPunctureSelection G) (x : SwFinalGroupFPosIdx Sel)
    (j : Fin (swFinalGroupF_g Sel x)) : Fin (swFinalGroupF_n Sel x) :=
  if h : j.1 < swFinalGroupF_n Sel x then ⟨j.1, h⟩
  else ⟨j.1 - swFinalGroupF_n Sel x, by have hj := j.2; dsimp only [swFinalGroupF_g] at hj; omega⟩

/-- Flank sign (`true` for `+` flank `j < n`, `false` for `-` flank `n ≤ j`). -/
def swFinalGroupF_isPos (Sel : Extra05EPunctureSelection G) (x : SwFinalGroupFPosIdx Sel)
    (j : Fin (swFinalGroupF_g Sel x)) : Bool :=
  decide (j.1 < swFinalGroupF_n Sel x)

/-- Canonical two-flank slot map `slot x j : Bool × S2BPuncIdx Sel`. -/
def swFinalGroupF_slot (Sel : Extra05EPunctureSelection G) (x : SwFinalGroupFPosIdx Sel)
    (j : Fin (swFinalGroupF_g Sel x)) : Bool × S2BPuncIdx Sel :=
  (swFinalGroupF_isPos Sel x j, ⟨x.1, swFinalGroupF_puncEquiv Sel x (swFinalGroupF_parent Sel x j)⟩)

/-- Canonical owning positive branch of any puncture-flank slot `i : Bool × S2BPuncIdx Sel`. -/
def swFinalGroupF_owner (Sel : Extra05EPunctureSelection G) (i : Bool × S2BPuncIdx Sel) :
    SwFinalGroupFPosIdx Sel :=
  ⟨i.2.1, Finset.ne_empty_of_mem i.2.2.2⟩

@[simp] lemma swFinalGroupF_owner_slot (Sel : Extra05EPunctureSelection G)
    (x : SwFinalGroupFPosIdx Sel) (j : Fin (swFinalGroupF_g Sel x)) :
    swFinalGroupF_owner Sel (swFinalGroupF_slot Sel x j) = x :=
  Subtype.ext rfl

/-- **Ledger Field `#1` (`hg`)**: every positive branch has `1 ≤ g x` (in fact `2 ≤ g x`). -/
theorem swFinalGroupF_hg (Sel : Extra05EPunctureSelection G) (x : SwFinalGroupFPosIdx Sel) :
    1 ≤ swFinalGroupF_g Sel x := by
  have hn : 1 ≤ swFinalGroupF_n Sel x :=
    Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr x.2)
  dsimp only [swFinalGroupF_g]; omega

/-- **Ledger Field `#43` (`hSlot_inj`)**: the canonical two-flank slot map is globally injective. -/
theorem swFinalGroupF_hSlot_inj (Sel : Extra05EPunctureSelection G) :
    Function.Injective (fun p : (x : SwFinalGroupFPosIdx Sel) × Fin (swFinalGroupF_g Sel x) =>
      swFinalGroupF_slot Sel p.1 p.2) := by
  rintro ⟨x₁, j₁⟩ ⟨x₂, j₂⟩ hEq
  have hx : x₁ = x₂ := Subtype.ext (congrArg (fun q => q.2.1) hEq)
  subst hx
  have hBool : swFinalGroupF_isPos Sel x₁ j₁ = swFinalGroupF_isPos Sel x₁ j₂ :=
    congrArg Prod.fst hEq
  have hU : swFinalGroupF_puncEquiv Sel x₁ (swFinalGroupF_parent Sel x₁ j₁) =
      swFinalGroupF_puncEquiv Sel x₁ (swFinalGroupF_parent Sel x₁ j₂) := by
    have hSig : (⟨x₁.1, swFinalGroupF_puncEquiv Sel x₁ (swFinalGroupF_parent Sel x₁ j₁)⟩ : S2BPuncIdx Sel) =
        ⟨x₁.1, swFinalGroupF_puncEquiv Sel x₁ (swFinalGroupF_parent Sel x₁ j₂)⟩ :=
      congrArg Prod.snd hEq
    exact eq_of_heq (Sigma.mk.inj hSig).2
  have hPar : swFinalGroupF_parent Sel x₁ j₁ = swFinalGroupF_parent Sel x₁ j₂ :=
    (swFinalGroupF_puncEquiv Sel x₁).injective hU
  have hj_eq : j₁ = j₂ := by
    ext
    dsimp only [swFinalGroupF_isPos] at hBool
    by_cases h1 : j₁.1 < swFinalGroupF_n Sel x₁
    · have h2 : j₂.1 < swFinalGroupF_n Sel x₁ := by
        have hb : decide (j₂.1 < swFinalGroupF_n Sel x₁) = true := by simpa [h1] using hBool.symm
        exact of_decide_eq_true hb
      have hval := congrArg Fin.val hPar
      simpa [swFinalGroupF_parent, h1, h2] using hval
    · have h2 : ¬ j₂.1 < swFinalGroupF_n Sel x₁ := by
        have hb : decide (j₂.1 < swFinalGroupF_n Sel x₁) = false := by simpa [h1] using hBool.symm
        exact of_decide_eq_false hb
      have hval := congrArg Fin.val hPar
      simp only [swFinalGroupF_parent, h1, h2, ↓reduceDIte] at hval
      omega
  subst hj_eq; rfl

/-- The canonical two-flank slot map is a global bijection `((x : Ipos) × Fin (g x)) ↔ Bool × S2BPuncIdx Sel`. -/
theorem swFinalGroupF_slot_bijective (Sel : Extra05EPunctureSelection G) :
    Function.Bijective (fun p : (x : SwFinalGroupFPosIdx Sel) × Fin (swFinalGroupF_g Sel x) =>
      swFinalGroupF_slot Sel p.1 p.2) := by
  refine ⟨swFinalGroupF_hSlot_inj Sel, fun ⟨b, ⟨x_val, u⟩⟩ => ?_⟩
  let x : SwFinalGroupFPosIdx Sel := ⟨x_val, Finset.ne_empty_of_mem u.2⟩
  let k : Fin (swFinalGroupF_n Sel x) := (swFinalGroupF_puncEquiv Sel x).symm u
  have hk : swFinalGroupF_puncEquiv Sel x k = u := (swFinalGroupF_puncEquiv Sel x).apply_symm_apply u
  cases b
  · let j : Fin (swFinalGroupF_g Sel x) :=
      ⟨k.1 + swFinalGroupF_n Sel x, by dsimp only [swFinalGroupF_g]; omega⟩
    have hnot : ¬ j.1 < swFinalGroupF_n Sel x := by dsimp only [j]; omega
    have hpar : swFinalGroupF_parent Sel x j = k := by
      ext; simp [swFinalGroupF_parent, hnot, j]
    refine ⟨⟨x, j⟩, Prod.ext ?_ (Sigma.ext rfl (heq_of_eq ?_))⟩
    · simp only [swFinalGroupF_slot, swFinalGroupF_isPos, hnot, decide_false]
    · dsimp only [swFinalGroupF_slot]; rw [hpar, hk]
  · let j : Fin (swFinalGroupF_g Sel x) :=
      ⟨k.1, by dsimp only [swFinalGroupF_g]; omega⟩
    have hlt : j.1 < swFinalGroupF_n Sel x := k.2
    have hpar : swFinalGroupF_parent Sel x j = k := by
      ext; simp [swFinalGroupF_parent, hlt, j]
    refine ⟨⟨x, j⟩, Prod.ext ?_ (Sigma.ext rfl (heq_of_eq ?_))⟩
    · simp only [swFinalGroupF_slot, swFinalGroupF_isPos, hlt, decide_true]
    · dsimp only [swFinalGroupF_slot]; rw [hpar, hk]

private lemma swFinalGroupF_exists_one_branchRoom
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (x : SwFinalGroupFPosIdx Sel) :
    ∃ N : Set M, IsOpen N ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) N ∧
      Set.range (G.C x.1).disc.framing ⊆ N ∧
      (∀ u : Sel.P x.1, Set.range (G.C (Sel.partner x.1 u).1).disc.core ⊆ N) ∧
      (∀ u : Sel.P x.1, (S1.T (Sel.partner x.1 u).1.1).stage.toThickened.thickening ⊆ N) ∧
      (∀ j : Fin (swFinalGroupF_g Sel x),
        ((R (swFinalGroupF_slot Sel x j).1).torus (swFinalGroupF_slot Sel x j).2).torusMap ''
          swarmFullThickTorus4D ⊆ N) := by
  let uFn : Fin (swFinalGroupF_n Sel x) → Sel.P x.1 := fun i => swFinalGroupF_puncEquiv Sel x i
  let armFn : Fin (swFinalGroupF_g Sel x) → Fin (swFinalGroupF_n Sel x) := swFinalGroupF_parent Sel x
  let DFn : Fin (swFinalGroupF_g Sel x) → CdxAstraV3BDonorFamily Sel :=
    fun j => R (swFinalGroupF_isPos Sel x j)
  obtain ⟨N, hN_open, hN_sub, hN_diam⟩ :=
    cdxSolUltra_actualDonors_multiPartner_bodyRoom (S1 := S1) (sep := sep) (G := G) (Sel := Sel)
      x.1 uFn armFn DFn
  refine ⟨N, hN_open, hN_diam,
    fun _ hz => hN_sub (Or.inl (Or.inl hz)),
    fun u _ hz => ?_, fun u _ hz => ?_, fun j _ hz => ?_⟩
  · let i : Fin (swFinalGroupF_n Sel x) := (swFinalGroupF_puncEquiv Sel x).symm u
    have hui : uFn i = u := (swFinalGroupF_puncEquiv Sel x).apply_symm_apply u
    exact hN_sub (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inl (by dsimp only; rw [hui]; exact hz)⟩)))
  · let i : Fin (swFinalGroupF_n Sel x) := (swFinalGroupF_puncEquiv Sel x).symm u
    have hui : uFn i = u := (swFinalGroupF_puncEquiv Sel x).apply_symm_apply u
    exact hN_sub (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inr (by dsimp only; rw [hui]; exact hz)⟩)))
  · exact hN_sub (Or.inr (Set.mem_iUnion.mpr ⟨j, hz⟩))

/-- Canonical open body-diameter branch room `N_br x` for every positive branch `x`. -/
def swFinalGroupF_N_br (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel) (x : SwFinalGroupFPosIdx Sel) : Set M :=
  Classical.choose (swFinalGroupF_exists_one_branchRoom Sel R x)

/-- **Ledger Field `#44` (`hN_open`)**: every canonical branch room `N_br x` is open. -/
theorem swFinalGroupF_hN_open (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel) (x : SwFinalGroupFPosIdx Sel) :
    IsOpen (swFinalGroupF_N_br Sel R x) :=
  (Classical.choose_spec (swFinalGroupF_exists_one_branchRoom Sel R x)).1

/-- **Ledger Field `#45` (`hN_small`)**: every canonical branch room `N_br x` has `extra05E_r1BodyRadius` diameter. -/
theorem swFinalGroupF_hN_small (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel) (x : SwFinalGroupFPosIdx Sel) :
    HasControlDiameter r (extra05E_r1BodyRadius η_fill) (swFinalGroupF_N_br Sel R x) :=
  (Classical.choose_spec (swFinalGroupF_exists_one_branchRoom Sel R x)).2.1

/-- `G.C x.1` framing lies inside `swFinalGroupF_N_br Sel R x`. -/
theorem swFinalGroupF_capFraming_sub_N_br (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel) (x : SwFinalGroupFPosIdx Sel) :
    Set.range (G.C x.1).disc.framing ⊆ swFinalGroupF_N_br Sel R x :=
  (Classical.choose_spec (swFinalGroupF_exists_one_branchRoom Sel R x)).2.2.1

/-- Every partner cap core of branch `x` lies inside `swFinalGroupF_N_br Sel R x`. -/
theorem swFinalGroupF_partnerCore_sub_N_br (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel) (x : SwFinalGroupFPosIdx Sel) (u : Sel.P x.1) :
    Set.range (G.C (Sel.partner x.1 u).1).disc.core ⊆ swFinalGroupF_N_br Sel R x :=
  (Classical.choose_spec (swFinalGroupF_exists_one_branchRoom Sel R x)).2.2.2.1 u

/-- Every partner Stage-1 torus thickening of branch `x` lies inside `swFinalGroupF_N_br Sel R x`. -/
theorem swFinalGroupF_partnerStage1_sub_N_br (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel) (x : SwFinalGroupFPosIdx Sel) (u : Sel.P x.1) :
    (S1.T (Sel.partner x.1 u).1.1).stage.toThickened.thickening ⊆ swFinalGroupF_N_br Sel R x :=
  (Classical.choose_spec (swFinalGroupF_exists_one_branchRoom Sel R x)).2.2.2.2.1 u

/-- Every full `d = 1` assigned donor torus of branch `x` lies inside `swFinalGroupF_N_br Sel R x`. -/
theorem swFinalGroupF_fullDonor_sub_N_br (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel) (x : SwFinalGroupFPosIdx Sel)
    (j : Fin (swFinalGroupF_g Sel x)) :
    ((R (swFinalGroupF_slot Sel x j).1).torus (swFinalGroupF_slot Sel x j).2).torusMap ''
      swarmFullThickTorus4D ⊆ swFinalGroupF_N_br Sel R x :=
  (Classical.choose_spec (swFinalGroupF_exists_one_branchRoom Sel R x)).2.2.2.2.2 j

/-- Every full `d = 1` donor torus `i` lies inside its owning branch room `N_br (owner i)`. -/
theorem swFinalGroupF_fullDonor_sub_ownerN_br (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel) (i : Bool × S2BPuncIdx Sel) :
    ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D ⊆
      swFinalGroupF_N_br Sel R (swFinalGroupF_owner Sel i) := by
  obtain ⟨⟨x, j⟩, hEq⟩ := (swFinalGroupF_slot_bijective Sel).2 i
  have hown : swFinalGroupF_owner Sel i = x := by rw [← hEq, swFinalGroupF_owner_slot]
  rw [hown, ← hEq]
  exact swFinalGroupF_fullDonor_sub_N_br Sel R x j

/-- **Ledger Field `#42` (`hD_N`)**: every thin `d = 1/2` assigned donor torus lies inside `N_br x`. -/
theorem swFinalGroupF_hD_N (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel) (x : SwFinalGroupFPosIdx Sel)
    (j : Fin (swFinalGroupF_g Sel x)) :
    ((((R (swFinalGroupF_slot Sel x j).1).torus (swFinalGroupF_slot Sel x j).2).torusMap ∘
      torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) ⊆ swFinalGroupF_N_br Sel R x := by
  rintro _ ⟨z, hz, rfl⟩
  exact swFinalGroupF_fullDonor_sub_N_br Sel R x j
    ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩

/-- **Per-Puncture Disjoint Locally-Finite Open Donor Room Skeleton (`swFinalGroupF_perPuncture_donorRooms`)**:
On any `SwV3BSub32Canonical04AGood` instance, builds globally pairwise-disjoint, locally-finite open
rooms `W_D : Bool × S2BPuncIdx Sel → Set M` satisfying `D_full i ⊆ W_D i ⊆ N_br (owner i)`,
disjoint from ALL cap cores `⋃ x, Set.range (G.C x).disc.core` and ALL foreign top-cap framings! -/
theorem swFinalGroupF_perPuncture_donorRooms
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_res : Set M}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext) :
    ∃ W_D : Bool × S2BPuncIdx Sel → Set M,
      (∀ i, IsOpen (W_D i)) ∧
      (∀ i, ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D ⊆ W_D i) ∧
      (∀ i, W_D i ⊆ swFinalGroupF_N_br Sel R (swFinalGroupF_owner Sel i)) ∧
      Pairwise (Disjoint on W_D) ∧
      LocallyFinite W_D ∧
      (∀ i, Disjoint (W_D i) (⋃ x, Set.range (G.C x).disc.core)) ∧
      (∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
        Disjoint (W_D i) (Set.range (CA_ext j).disc.framing ∪ Set.range (CB_ext j).disc.framing)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let J := Bool × S2BPuncIdx Sel
  let D_full (i : J) : Set M := ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D
  have hD_cpt (i : J) : IsCompact (D_full i) :=
    (cdxSolUltra_fullDonor_controlledEnvelope (R i.1) i.2).1
  have hD_ne (i : J) : (D_full i).Nonempty := by
    refine ⟨((R i.1).torus i.2).torusMap (torusChordMap 0), torusChordMap 0, ?_, rfl⟩
    rw [← (show euc2ProdToEuc4 ((0 : Euc 2), 0) = 0 from euc2ProdToEuc4CLM.map_zero)]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
  obtain ⟨V_sep, hVsep_open, hVsep_sub, hVsep_pw⟩ :=
    r2b_voronoi_open_sep D_full hD_cpt hD_ne h04A.hR_pw h04A.hR_lf
  obtain ⟨V_lf, hVlf_open, hVlf_sub, hVlf_lf⟩ :=
    exists_locallyFinite_open_expansion D_full h04A.hR_lf
  let AllCores : Set M := ⋃ x, Set.range (G.C x).disc.core
  have hCores_cl : IsClosed AllCores :=
    (G.lf.subset fun x => (G.C x).disc.range_core_subset).isClosed_iUnion
      fun x => (isCompact_range (G.C x).disc.core.continuous).isClosed
  let ForeignTop (i : J) : Set M :=
    ⋃ j : {j : J // j ≠ i}, (Set.range (CA_ext j.1).disc.framing ∪ Set.range (CB_ext j.1).disc.framing)
  have hFTop_cl (i : J) : IsClosed (ForeignTop i) :=
    (h04A.hTop_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
      ((isCompact_range (CA_ext j.1).disc.framing.continuous).union
        (isCompact_range (CB_ext j.1).disc.framing.continuous)).isClosed
  let W_D (i : J) : Set M :=
    V_sep i ∩ V_lf i ∩ swFinalGroupF_N_br Sel R (swFinalGroupF_owner Sel i) ∩
      AllCoresᶜ ∩ (ForeignTop i)ᶜ
  refine ⟨W_D, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_, fun i => ?_, fun i j hji => ?_⟩
  · exact ((((hVsep_open i).inter (hVlf_open i)).inter
      (swFinalGroupF_hN_open Sel R (swFinalGroupF_owner Sel i))).inter hCores_cl.isOpen_compl).inter
      (hFTop_cl i).isOpen_compl
  · intro m hm
    refine ⟨⟨⟨⟨hVsep_sub i hm, hVlf_sub i hm⟩,
        swFinalGroupF_fullDonor_sub_ownerN_br Sel R i hm⟩,
      Set.disjoint_left.mp (h04A.hDon i).2.2.2.2.2.2.1 hm⟩, ?_⟩
    intro htop
    rcases Set.mem_iUnion.mp htop with ⟨⟨j, hji⟩, hmj⟩
    exact Set.disjoint_left.mp ((h04A.hDon j).2.2.2.2.2.2.2.2.2.2 i hji.symm) hmj hm
  · exact fun _ hm => hm.1.1.2
  · exact fun i j hij => (hVsep_pw hij).mono (fun _ hm => hm.1.1.1.1) (fun _ hm => hm.1.1.1.1)
  · exact hVlf_lf.subset fun i _ hm => hm.1.1.1.2
  · exact Set.disjoint_left.mpr fun _ hm => hm.1.2
  · exact Set.disjoint_left.mpr fun _ hm hmj => hm.2 (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hmj⟩)

end GroupFBranchRoomsAndSlot

#print axioms Poincare4DModern.Core.swFinalGroupF_hg
#print axioms Poincare4DModern.Core.swFinalGroupF_hSlot_inj
#print axioms Poincare4DModern.Core.swFinalGroupF_slot_bijective
#print axioms Poincare4DModern.Core.swFinalGroupF_hN_open
#print axioms Poincare4DModern.Core.swFinalGroupF_hN_small
#print axioms Poincare4DModern.Core.swFinalGroupF_hD_N
#print axioms Poincare4DModern.Core.swFinalGroupF_perPuncture_donorRooms

end Poincare4DModern.Core
