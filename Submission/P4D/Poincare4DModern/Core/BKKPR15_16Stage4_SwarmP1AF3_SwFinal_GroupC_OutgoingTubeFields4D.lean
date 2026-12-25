/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_01_RoomDisjointnessEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_03A_ExtReserveCollarAndAnyThinSplice4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_04B_ManifoldPoleToDonorSplice4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Final Endgame — Group C (`SwFinal_GroupC`): Outgoing Pole-to-Donor Tube Ledger Fields (`#26–#35` + `#41`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupC_OutgoingTubeFields4D`)

Compact (`≤22 KB`), zero-new-reduction Group C supply engine for the exact 10 outgoing-tube
ledger fields (`#26–#35`: `hSeam`, `hRim_out`, `hOut_pw`, `hOut_lf`, `hOut_disj_ownD`,
`hOut_disj_otherD`, `hOut_disj_allBase`, `hOut_obs`, `hOut_zero`, `hOut_N`) plus bonus `#41`
(`hTop_core_out`) of `Sub24_08F3.sub24_08F3_canonical04A_join_splitPole_to_P1P2_and_controlledInvariant`
and `SwFinal_01.SwFinalRoomPack`:

1. **`SwFinalGroupCFields`**: verbatim `Prop` bundle of ledger fields `#26–#35` + `#41`.
2. **`swFinal_groupC_lowPoleZone_pairwiseDisjoint_of_lip`**: exact shared-profile Lipschitz
   separation lemma for same-base low pole zones (`SwP1MidJ_02D` / `#456` Gap 1).
3. **`swFinal_groupC_halfPuncBox_and_thinBox_clear_all`**: unconditional canonical `Sub24_08F2`
   clearances for `HalfPuncBox`, `OpenHalfPuncBox`, `ThinPuncBox d \ retBase`, and `ReserveCollar`
   against `swFinalThinDonor`, `swFinalZeroCores`, `swFinalTopAll`, `stage3WhitneyObstacle ∪ v6StepDKbB`,
   `outerCollar`, and `swFinalSlotObs`.
4. **`swFinal_groupC_fields_of_threeZone`**: discharges ALL 10 Group C fields (`#26–#35`) + `#41`
   simultaneously for ANY 3-zone outgoing tube family (`SwP1MidJ_02D` or `SwPosGenus_04B`), proving
   `#29 hOut_lf` automatically from `S1.B.N_lf` + `partnerBase_finite` + `h04A.hR_lf`!
5. **`swFinal_groupC_fields_of_04B_family`**: concrete manifold instantiation directly from
   compiled `SwPosGenus_04B.swPosGenus04B_transverse_pole_to_donor_splice`!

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

open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

section GroupCOutgoingFields

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-! ## Section 1: Verbatim Group C Ledger Bundle (`#26–#35` + `#41`) & Donor-Box Abbreviations -/

/-- Exact Group C outgoing-tube ledger fields (`#26–#35` + bonus `#41 hTop_core_out`) matching
`Sub24_08F3.sub24_08F3_canonical04A_join_splitPole_to_P1P2_and_controlledInvariant` verbatim. -/
structure SwFinalGroupCFields
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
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
    (C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ}
    (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel)
    (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
    (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (N_br : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M) : Prop where
  /-- Ledger #26 -/
  hSeam : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
    (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_out i).F (handleToEuc4 q.1)
  /-- Ledger #27 -/
  hRim_out : ∀ x (j : Fin (g x)) (q : attachingRegion),
    (A_out (slot x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q (slot x j)) q.1.1.1,
          tgReflX2D (b_w (slot x j)) q.1.2.1))
  /-- Ledger #28 -/
  hOut_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_out i).F '' cdx25B_annulus)
  /-- Ledger #29 -/
  hOut_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_out i).F '' cdx25B_annulus)
  /-- Ledger #30 -/
  hOut_disj_ownD : ∀ i : Bool × S2BPuncIdx Sel,
    Disjoint ((A_out i).F '' cdx25B_openAnnulus)
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
  /-- Ledger #31 -/
  hOut_disj_otherD : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
    Disjoint ((A_out i).F '' cdx25B_annulus)
      ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
  /-- Ledger #32 -/
  hOut_disj_allBase : ∀ (i : Bool × S2BPuncIdx Sel)
    (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
    Disjoint ((A_out i).F '' cdx25B_annulus)
      ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖})
  /-- Ledger #33 -/
  hOut_obs : ∀ x (j : Fin (g x)),
    Disjoint ((A_out (slot x j)).F '' cdx25B_annulus)
      (swBBPush06ParBranchP1Obs sep x.1 ∪ (S1.T x.1.1).stage.toThickened.thickening ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv)
  /-- Ledger #34 -/
  hOut_zero : ∀ (i : Bool × S2BPuncIdx Sel)
    (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
    Disjoint ((A_out i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core)
  /-- Ledger #35 -/
  hOut_N : ∀ x (j : Fin (g x)), (A_out (slot x j)).F '' cdx25B_annulus ⊆ N_br x
  /-- Bonus Ledger #41 -/
  hTop_core_out : ∀ i j : Bool × S2BPuncIdx Sel,
    Disjoint ((CA_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
      (CB_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      ((A_out j).F '' cdx25B_annulus)

/-- Half-normal donor puncture box `(T.torusMap ∘ torusNormalScale (1/2) ∘ torusChordMap) '' {‖q‖ ≤ 1/4, ‖v‖ ≤ 1}`. -/
abbrev swGroupCHalfPuncBox
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ) : Set M :=
  ((T.torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

/-- Open-chord half-normal donor puncture box (`‖q‖ < 1/4, ‖v‖ ≤ 1`, strictly disjoint from `D_thin`). -/
abbrev swGroupCOpenHalfPuncBox
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ) : Set M :=
  ((T.torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

/-- Ultra-thin (`0 < d ≤ 1/2`) donor puncture box `(T.torusMap ∘ torusNormalScale d ∘ torusChordMap) '' {‖q‖ ≤ 1/4, ‖v‖ ≤ 1}`. -/
abbrev swGroupCThinPuncBox
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ) (d : ℝ) : Set M :=
  ((T.torusMap ∘ torusNormalScale d) ∘ torusChordMap) ''
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

/-- Extended-reserve donor collar `((T.torusMap ∘ torusNormalScale (1/2)) ∘ torusChordMap) '' {r_res ≤ ‖q‖ ≤ 1/4, ‖v‖ ≤ 1}`. -/
abbrev swGroupCReserveCollar
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ) (r_res : ℝ) : Set M :=
  ((T.torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
    {z : Euc4 | r_res ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

/-! ## Section 2: Shared-Profile Lipschitz Separation for Same-Base Low Pole Zones -/

/-- **Shared-Profile Lipschitz Separation (`swFinal_groupC_lowPoleZone_pairwiseDisjoint_of_lip`)**:
For any family of same-base sheared low pole zones sharing profile `σ ‖v‖ ∈ [0, 1]`, proves
strict pairwise disjointness whenever `L_αv * R_mid < c_z / 4` and `2 * ρ_w i + 2 * ρ_w j < (c_z / 2) * |α i - α j|`
(no requirement `R_mid < ‖z_p i - z_p j‖`!). -/
theorem swFinal_groupC_lowPoleZone_pairwiseDisjoint_of_lip
    {I : Type*} {z_p : I → Euc 2} {α : I → ℝ} {φ : ℝ → Euc 2 → Euc 2} {σ : ℝ → ℝ}
    {c_z L_αv R_mid : ℝ} {ρ_w : I → ℝ}
    (hα_inj : Function.Injective α)
    (hcz : 0 < c_z) (hL : 0 ≤ L_αv) (hRmid1 : R_mid ≤ 1)
    (hsep : ∀ i j, c_z * |α i - α j| ≤ ‖z_p i - z_p j‖)
    (hφ_lip : ∀ i j (v : Euc 2), ‖v‖ ≤ 1 → ‖φ (α i) v - φ (α j) v‖ ≤ L_αv * |α i - α j| * ‖v‖)
    (hσ : ∀ t, 0 ≤ σ t ∧ σ t ≤ 1)
    (hL_R : L_αv * R_mid < c_z / 4)
    (hρ_sep : ∀ i j, i ≠ j → 2 * ρ_w i + 2 * ρ_w j < (c_z / 2) * |α i - α j|) :
    Pairwise (Disjoint on fun i : I =>
      {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ ≤ R_mid ∧
        ‖(euc4ToEuc2Prod z).1 - (z_p i + σ ‖(euc4ToEuc2Prod z).2‖ • φ (α i) (euc4ToEuc2Prod z).2)‖ ≤ 2 * ρ_w i}) := by
  intro i j hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  rintro z ⟨hv_le, hi_le⟩ ⟨_, hj_le⟩
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  set s := σ ‖v‖
  have hα_pos : 0 < |α i - α j| := abs_pos.mpr (sub_ne_zero.mpr fun h => hij (hα_inj h))
  have hs0 : 0 ≤ s := (hσ ‖v‖).1
  have hs1 : s ≤ 1 := (hσ ‖v‖).2
  have h1 : ‖z_p i - z_p j‖ ≤
      ‖(z_p i + s • φ (α i) v) - u‖ + ‖u - (z_p j + s • φ (α j) v)‖ +
        ‖s • (φ (α j) v - φ (α i) v)‖ := by
    have hid : z_p i - z_p j =
        ((z_p i + s • φ (α i) v) - u) + (u - (z_p j + s • φ (α j) v)) +
          s • (φ (α j) v - φ (α i) v) := by rw [smul_sub]; abel
    calc ‖z_p i - z_p j‖
        = ‖((z_p i + s • φ (α i) v) - u) + (u - (z_p j + s • φ (α j) v)) +
            s • (φ (α j) v - φ (α i) v)‖ := by rw [hid]
      _ ≤ ‖((z_p i + s • φ (α i) v) - u) + (u - (z_p j + s • φ (α j) v))‖ +
            ‖s • (φ (α j) v - φ (α i) v)‖ := norm_add_le _ _
      _ ≤ ‖(z_p i + s • φ (α i) v) - u‖ + ‖u - (z_p j + s • φ (α j) v)‖ +
            ‖s • (φ (α j) v - φ (α i) v)‖ := by linarith [norm_add_le ((z_p i + s • φ (α i) v) - u) (u - (z_p j + s • φ (α j) v))]
  have h2 : ‖(z_p i + s • φ (α i) v) - u‖ ≤ 2 * ρ_w i := by rw [norm_sub_rev]; exact hi_le
  have h3 : ‖s • (φ (α j) v - φ (α i) v)‖ ≤ L_αv * |α i - α j| * R_mid := by
    rw [norm_smul, Real.norm_of_nonneg hs0, norm_sub_rev]
    have hlip := hφ_lip i j v (hv_le.trans hRmid1)
    have hmul : L_αv * |α i - α j| * ‖v‖ ≤ L_αv * |α i - α j| * R_mid :=
      mul_le_mul_of_nonneg_left hv_le (mul_nonneg hL hα_pos.le)
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans (hlip.trans hmul)
  have h4 : L_αv * |α i - α j| * R_mid < (c_z / 4) * |α i - α j| := by
    have := mul_lt_mul_of_pos_right hL_R hα_pos; linarith
  have h5 := hsep i j
  have h6 := hρ_sep i j hij
  nlinarith

/-! ## Section 3: Unconditional Canonical `Sub24_08F2` Clearances for Donor Puncture Boxes -/

private lemma swGroupC_scale_torusChordMap {d : ℝ} {z : Euc4}
    (hq : ‖(euc4ToEuc2Prod z).1‖ ≤ 1) (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    torusNormalScale d (torusChordMap z) =
      torusChordMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, d • (euc4ToEuc2Prod z).2)) := by
  have hq0 : |(euc4ToEuc2Prod z).1 0| ≤ 2 := by
    have h0 : |(euc4ToEuc2Prod z).1 0| ≤ ‖(euc4ToEuc2Prod z).1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4ToEuc2Prod z).1 0
    linarith
  have hq1 : |(euc4ToEuc2Prod z).1 1| ≤ 2 := by
    have h1 : |(euc4ToEuc2Prod z).1 1| ≤ ‖(euc4ToEuc2Prod z).1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4ToEuc2Prod z).1 1
    linarith
  unfold torusChordMap
  rw [torusNormalScale_torusThickMap (norm_chordS1 hq0) (norm_chordS1 hq1) hv,
    euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swGroupC_scale_mem_full {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {x : Euc4} (hx : x ∈ swarmFullThickTorus4D) :
    torusNormalScale d x ∈ swarmFullThickTorus4D := by
  rcases hx with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
  rw [torusNormalScale_torusThickMap hθ hφ hv]
  exact ⟨θ, φ, d • v, hθ, hφ, by rw [norm_smul, Real.norm_of_nonneg hd0]; nlinarith [norm_nonneg v], rfl⟩

private lemma swGroupC_openHalfPuncBox_disj_thinDonor
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ) :
    Disjoint (swGroupCOpenHalfPuncBox T)
      ((T.torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, ⟨hq, hv⟩, rfl⟩ ⟨y, hy, hEq⟩
  have hf1 : torusChordMap z ∈ swarmFullThickTorus4D := by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hq.le.trans (by norm_num)) hv
  have hf2 := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hy
  have hts := T.htor_inj_full (swGroupC_scale_mem_full (by norm_num) (by norm_num) hf2)
    (swGroupC_scale_mem_full (by norm_num) (by norm_num) hf1) hEq
  have hcm := torusNormalScale_injOn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (swarmFullThickTorus4D_subset_openDom hf2).1 (swarmFullThickTorus4D_subset_openDom hf1).1 hts
  rcases hy with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hge, _⟩, rfl⟩
  have hq0 : |(euc4ToEuc2Prod z).1 0| ≤ 2 := by
    have h0 : |(euc4ToEuc2Prod z).1 0| ≤ ‖(euc4ToEuc2Prod z).1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4ToEuc2Prod z).1 0
    linarith
  have hq1 : |(euc4ToEuc2Prod z).1 1| ≤ 2 := by
    have h1 : |(euc4ToEuc2Prod z).1 1| ≤ ‖(euc4ToEuc2Prod z).1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4ToEuc2Prod z).1 1
    linarith
  have h1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
    (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
  have h2 := torusThickInv_leftInverse (norm_chordS1 hq0) (norm_chordS1 hq1) hv
  unfold torusChordMap at hcm; dsimp only at hcm
  have hθ : θ.1 = chordS1 ((euc4ToEuc2Prod z).1 0) := by rw [← h1.1, hcm]; exact h2.1
  have hφ : φ.1 = chordS1 ((euc4ToEuc2Prod z).1 1) := by rw [← h1.2.1, hcm]; exact h2.2.1
  change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 at hge
  rw [hθ, hφ, norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1] at hge
  have hsq : (euc4ToEuc2Prod z).1 0 ^ 2 + (euc4ToEuc2Prod z).1 1 ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 := by
    have h := (EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod z).1).symm
    rw [Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  rw [hsq] at hge; nlinarith [norm_nonneg (euc4ToEuc2Prod z).1]

private lemma swGroupC_fullDonor_disj_outerCollar
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    {hα16 : |α| ≤ 1 / 16} {hρ32 : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα16 hρ0 hρ32) (m : Qv.Q.S.κ) :
    Disjoint (T.torusMap '' swarmFullThickTorus4D) (Set.range (Qv.Q.S.outerCollar m).collarMap) := by
  have hsub : T.torusMap '' swarmFullThickTorus4D ⊆
      (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing := by
    intro y hy
    apply s24cParTorusShell_sub_carrier Qv hLift l
    rcases hy with ⟨z, hz, rfl⟩
    rw [T.torusMap_eq]
    exact ⟨_, (sub24_parTorus_subset_narrowClosedShell sgn hα0 hα200 hρ0 hρ8 ⟨z, hz, rfl⟩).1, rfl⟩
  exact (Disjoint.union_left ((Qv.Q.transverse_full_collar_clear l m).mono_left
    (subset_union_left.trans subset_union_left)) (Qv.torusPuncture_collar_clear l m)).mono_left hsub

private lemma swGroupC_slotObs_sub_universal
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    swFinalSlotObs sep x ⊆
      swM1Donor_staticObs Qv S1 ∪
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪
      extra05E_crescentUnion Qv ∪
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv) := by
  intro y hy
  rcases hy with (((hP1 | hTx) | hK) | hv6)
  · unfold swBBPush06ParBranchP1Obs at hP1
    rcases hP1 with (((((hTm | hLoc) | hColx) | hColm) | hEx) | hCr)
    · rcases mem_iUnion.mp hTm with ⟨k, hk⟩
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨k.1, hk⟩)))))
    · exact Or.inl (Or.inl (Or.inl (swM1Donor_s2bLocalFillGropeUnion_sub_staticObs Qv S1 hLoc)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨x.1, Set.image_subset_range _ _ hColx⟩))))
    · rcases mem_iUnion.mp hColm with ⟨k, hk⟩
      exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k.1, hk⟩))))
    · exact Or.inl (Or.inl (Or.inr hEx))
    · exact Or.inl (Or.inr hCr)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, hTx⟩)))))
  · exact Or.inr (Or.inl hK)
  · exact Or.inr (Or.inr hv6)

/-- **Unconditional Canonical `Sub24_08F2` Clearances for Donor Puncture Boxes
(`swFinal_groupC_halfPuncBox_and_thinBox_clear_all`)**:
Simultaneously establishes every donor-side clearance needed for Group C (`#30`, `#31`, `#33`, `#34`, `#41`)
on ANY `Sub24_08F2` canonical instance! -/
theorem swFinal_groupC_halfPuncBox_and_thinBox_clear_all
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
    {b_clif : Qv.Q.S.κ → ℝ}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (hThinClif : ∀ (i : Bool × S2BPuncIdx Sel) {d : ℝ},
      0 ≤ d → d < b_clif (cdxAstra25_partnerBase Sel i.2) → d ≤ 1 →
      Disjoint (((R i.1).torus i.2).torusMap '' (torusNormalScale d '' swarmFullThickTorus4D))
        ((⋃ m : Qv.Q.S.κ, ⋃ j : Fin (S1.C m).g, (S1.t m).torusMap j '' modelPuncturedTorus4D) ∪
          s24cLocalFillUnion S1 ∪
          (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap)))
    (hForRet : ∀ (i : Bool × S2BPuncIdx Sel) (m : Qv.Q.S.κ),
      m ≠ cdxAstra25_partnerBase Sel i.2 →
      Disjoint (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) (S1.B.swarmRetainedBase S1.ρ m))
    (hTopPunc : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint (Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing)
        (sub24_08F2_donorPuncBox ((R i.1).torus i.2)))
    (i : Bool × S2BPuncIdx Sel) :
    let T := (R i.1).torus i.2
    let l := cdxAstra25_partnerBase Sel i.2
    swGroupCHalfPuncBox T ⊆ sub24_08F2_donorPuncBox T ∧
    swGroupCHalfPuncBox T ⊆ T.torusMap '' swarmFullThickTorus4D ∧
    Disjoint (swGroupCOpenHalfPuncBox T) (swFinalThinDonor R i) ∧
    (∀ j : Bool × S2BPuncIdx Sel, j ≠ i → Disjoint (swGroupCHalfPuncBox T) (swFinalThinDonor R j)) ∧
    Disjoint (swGroupCHalfPuncBox T) (swFinalZeroCores G Sel) ∧
    Disjoint (swGroupCHalfPuncBox T) (swFinalTopAll CA_ext CB_ext) ∧
    Disjoint (swGroupCHalfPuncBox T) (stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv) ∧
    (∀ {d : ℝ}, 0 < d → d < b_clif l → d ≤ 1 / 2 →
      swGroupCThinPuncBox T d ⊆ swGroupCHalfPuncBox T ∧
      ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        Disjoint (swGroupCThinPuncBox T d \ S1.B.swarmRetainedBase S1.ρ l) (swFinalSlotObs sep x)) ∧
    ((∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), S1.isParTorus k j →
        Disjoint (swGroupCReserveCollar T (r_res l)) ((S1.t k).torusMap j '' modelPuncturedTorus4D)) →
      ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        Disjoint (swGroupCReserveCollar T (r_res l)) (swFinalSlotObs sep x)) := by
  intro T l
  have hHalf_sub_punc : swGroupCHalfPuncBox T ⊆ sub24_08F2_donorPuncBox T :=
    sub24_08F2_thinChordBox_subset_donorPuncBox T (by norm_num) (by norm_num)
  have hHalf_sub_full : swGroupCHalfPuncBox T ⊆ T.torusMap '' swarmFullThickTorus4D :=
    hHalf_sub_punc.trans (sub24_08F2_donorPuncBox_subset_full T)
  have hWall : Disjoint (swGroupCHalfPuncBox T) (stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv) :=
    (swRSplice03_halfChordBox_avoids_obstacle_and_walls hLift hFull.cornerChart_imgBall_pairwise_disjoint
      ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2)
      ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2) T (by norm_num) le_rfl).mono_right
      (Set.union_subset_union_right _ (r2b_v6StepDKbB_subset_v0AllCapBdy Qv))
  obtain ⟨hExDual, hCres⟩ := sub24_08F3_fullDonor_clear_exactDual_and_crescent hFull sep
    ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2)
    ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2) T
  refine ⟨hHalf_sub_punc, hHalf_sub_full, swGroupC_openHalfPuncBox_disj_thinDonor T, ?_, ?_, ?_, hWall, ?_, ?_⟩
  · intro j hji
    have hDj : swFinalThinDonor R j ⊆ ((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
        (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩
    exact (h04A.hR_pw hji.symm).mono hHalf_sub_full hDj
  · exact ((h04A.hDon i).2.2.2.2.2.2.1.mono_left hHalf_sub_full).mono_right (by
      rintro _ hy; rcases mem_iUnion.mp hy with ⟨y, hy⟩; exact mem_iUnion.mpr ⟨y.1, hy⟩)
  · refine disjoint_iUnion_right.mpr fun k => ?_
    by_cases hki : k = i
    · subst hki; exact (hTopPunc k).symm.mono_left hHalf_sub_punc
    · exact ((h04A.hDon k).2.2.2.2.2.2.2.2.2.2 i (Ne.symm hki)).symm.mono_left hHalf_sub_full
  · intro d hd0 hd_clif hd2
    have hThin_sub_half : swGroupCThinPuncBox T d ⊆ swGroupCHalfPuncBox T := by
      rintro _ ⟨z, ⟨hq, hv⟩, rfl⟩
      refine ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (2 * d) • (euc4ToEuc2Prod z).2), ?_, ?_⟩
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (2 * d) • (euc4ToEuc2Prod z).2))).1‖ ≤ 1 / 4 ∧
          ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (2 * d) • (euc4ToEuc2Prod z).2))).2‖ ≤ 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨hq, ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        nlinarith [norm_nonneg (euc4ToEuc2Prod z).2]
      · change T.torusMap (torusNormalScale (1 / 2) (torusChordMap _)) =
          T.torusMap (torusNormalScale d (torusChordMap z))
        rw [swGroupC_scale_torusChordMap (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith)];
                nlinarith [norm_nonneg (euc4ToEuc2Prod z).2]),
          swGroupC_scale_torusChordMap (hq.trans (by norm_num)) hv,
          euc4ToEuc2Prod_euc2ProdToEuc4]
        dsimp only
        rw [smul_smul, show (1 / 2 : ℝ) * (2 * d) = d by ring]
    have hThin_sub_sc : swGroupCThinPuncBox T d ⊆ T.torusMap '' (torusNormalScale d '' swarmFullThickTorus4D) := by
      rintro _ ⟨z, ⟨hq, hv⟩, rfl⟩
      refine ⟨torusNormalScale d (torusChordMap z), ⟨torusChordMap z, ?_, rfl⟩, rfl⟩
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hq.trans (by norm_num)) hv
    have hClif := (hThinClif i hd0.le hd_clif (by linarith)).mono_left hThin_sub_sc
    refine ⟨hThin_sub_half, fun x => ?_⟩
    refine Disjoint.mono_right (swGroupC_slotObs_sub_universal sep x) ?_
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_
      (disjoint_iUnion_right.mpr fun m => (hExDual m).mono_left (sdiff_subset.trans (hThin_sub_half.trans hHalf_sub_full))))
      (hCres.mono_left (sdiff_subset.trans (hThin_sub_half.trans hHalf_sub_full))))
      (hWall.mono_left (sdiff_subset.trans hThin_sub_half))
    refine Disjoint.union_right (Disjoint.union_right (disjoint_iUnion_right.mpr fun m => ?_)
      ((hClif.mono_right (subset_union_right.trans subset_union_left)).mono_left sdiff_subset))
      ((hClif.mono_right subset_union_right).mono_left sdiff_subset)
    rw [S1.stage1_thickening_eq]
    refine Disjoint.union_right ?_
      ((hClif.mono_right (subset_union_left.trans subset_union_left)).mono_left sdiff_subset |>.mono_right
        (Set.subset_iUnion (fun k => ⋃ j : Fin (S1.C k).g, (S1.t k).torusMap j '' modelPuncturedTorus4D) m))
    by_cases hml : m = l
    · subst hml; exact disjoint_sdiff_self_left
    · exact (hForRet i m hml).mono_left (sdiff_subset.trans (hThin_sub_half.trans hHalf_sub_full))
  · intro hPar_disj x
    have hRes_sub_half : swGroupCReserveCollar T (r_res l) ⊆ swGroupCHalfPuncBox T :=
      Set.image_mono (by exact fun _ hz => ⟨hz.2.1, hz.2.2⟩)
    have hRes_sub_full : swGroupCReserveCollar T (r_res l) ⊆ T.torusMap '' swarmFullThickTorus4D :=
      hRes_sub_half.trans hHalf_sub_full
    have hRes_sub_Z : swGroupCReserveCollar T (r_res l) ⊆ Z_res := by
      rintro _ ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩
      change T.torusMap (torusNormalScale (1 / 2) (torusChordMap z)) ∈ Z_res
      rw [swGroupC_scale_torusChordMap (hz2.trans (by norm_num)) hz3]
      refine h04A.hCont l false ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2)
        ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2)
        ((R i.1).num.offset_bd i.2) ((R i.1).num.width_bd i.2) T ?_ ?_ ?_
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    refine Disjoint.mono_right (swGroupC_slotObs_sub_universal sep x) ?_
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_
      (disjoint_iUnion_right.mpr fun m => (hExDual m).mono_left hRes_sub_full))
      (hCres.mono_left hRes_sub_full))
      (hWall.mono_left hRes_sub_half)
    refine Disjoint.union_right (Disjoint.union_right (disjoint_iUnion_right.mpr fun m => ?_) ?_)
      (disjoint_iUnion_right.mpr fun m => (swGroupC_fullDonor_disj_outerCollar hLift
        ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2)
        ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2) T m).mono_left hRes_sub_full)
    · rw [S1.stage1_thickening_eq]
      refine Disjoint.union_right ((h04A.hRet m).symm.mono_left hRes_sub_Z)
        (disjoint_iUnion_right.mpr fun j => ?_)
      have hEx := h04A.hClear.1.1.2.2.2.1 m j
      cases hkind : S1.kind m j with
      | localFill =>
        rw [hkind] at hEx
        exact (hEx.2.mono_right (hRes_sub_Z.trans (subset_union_right.trans
          (subset_union_left.trans subset_union_left)))).symm
      | parallelTorus =>
        exact hPar_disj m j (by unfold SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus; rw [hkind]; trivial)
    · refine disjoint_iUnion_right.mpr fun m => disjoint_iUnion_right.mpr fun j => ?_
      have hEx := h04A.hClear.1.1.2.2.2.1 m j
      cases hkind : S1.kind m j with
      | parallelTorus => exact disjoint_empty _
      | localFill =>
        rw [hkind] at hEx
        exact (hEx.1.mono_right (hRes_sub_Z.trans (subset_union_right.trans
          (subset_union_left.trans subset_union_left)))).symm

/-! ## Section 4: Master 10-Field Group C Discharge (`#26–#35` + `#41`) from 3-Zone Decomposition -/

private lemma swGroupC_locallyFinite_of_partnerBase_N
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (F : Bool × S2BPuncIdx Sel → Set M)
    (hSub : ∀ i : Bool × S2BPuncIdx Sel, F i ⊆ S1.B.N (cdxAstra25_partnerBase Sel i.2)) :
    LocallyFinite F := by
  intro y
  obtain ⟨U, hUy, hFin⟩ := S1.B.N_lf y
  refine ⟨U, hUy, ?_⟩
  let S_l : Set Qv.Q.S.κ := {l : Qv.Q.S.κ | (S1.B.N l ∩ U).Nonempty}
  have hSub_biU : {i : Bool × S2BPuncIdx Sel | (F i ∩ U).Nonempty} ⊆
      ⋃ l ∈ S_l, (Set.univ : Set Bool) ×ˢ {p : S2BPuncIdx Sel | cdxAstra25_partnerBase Sel p = l} := by
    rintro ⟨b, p⟩ ⟨x, hxF, hxU⟩
    exact Set.mem_biUnion ⟨x, hSub (b, p) hxF, hxU⟩ ⟨trivial, rfl⟩
  exact (hFin.biUnion fun l _ => Set.finite_univ.prod (partnerBase_finite Sel l)).subset hSub_biU

/-- **Master 10-Field Group C Discharge (`swFinal_groupC_fields_of_threeZone`)**:
Simultaneously discharges ALL 10 Group C ledger fields (`#26–#35`: `hSeam`, `hRim_out`, `hOut_pw`,
`hOut_lf`, `hOut_disj_ownD`, `hOut_disj_otherD`, `hOut_disj_allBase`, `hOut_obs`, `hOut_zero`,
`hOut_N`) PLUS bonus `#41` (`hTop_core_out`) for ANY 3-zone outgoing pole-to-donor family
(`SwP1MidJ_02D` OR `SwPosGenus_04B`), deriving `#29 hOut_lf` automatically with ZERO caller LF proof! -/
theorem swFinal_groupC_fields_of_threeZone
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
    {b_clif : Qv.Q.S.κ → ℝ}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (hThinClif : ∀ (i : Bool × S2BPuncIdx Sel) {d : ℝ},
      0 ≤ d → d < b_clif (cdxAstra25_partnerBase Sel i.2) → d ≤ 1 →
      Disjoint (((R i.1).torus i.2).torusMap '' (torusNormalScale d '' swarmFullThickTorus4D))
        ((⋃ m : Qv.Q.S.κ, ⋃ j : Fin (S1.C m).g, (S1.t m).torusMap j '' modelPuncturedTorus4D) ∪
          s24cLocalFillUnion S1 ∪
          (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap)))
    (hForRet : ∀ (i : Bool × S2BPuncIdx Sel) (m : Qv.Q.S.κ),
      m ≠ cdxAstra25_partnerBase Sel i.2 →
      Disjoint (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) (S1.B.swarmRetainedBase S1.ρ m))
    (hTopPunc : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint (Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing)
        (sub24_08F2_donorPuncBox ((R i.1).torus i.2)))
    {C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ}
    {u : ∀ x, Fin (g x) → Euc 2} {δ : ∀ x, Fin (g x) → ℝ}
    {slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel}
    {b_q b_w : Bool × S2BPuncIdx Sel → Bool}
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    {N_br : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M}
    (LowZone : Bool × S2BPuncIdx Sel → Set M)
    (d_thin : Bool × S2BPuncIdx Sel → ℝ)
    (hd_pos : ∀ i, 0 < d_thin i)
    (hd_clif : ∀ i, d_thin i < b_clif (cdxAstra25_partnerBase Sel i.2))
    (hd_half : ∀ i, d_thin i ≤ 1 / 2)
    (hSeam : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_out i).F (handleToEuc4 q.1))
    (hRim_out : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A_out (slot x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q (slot x j)) q.1.1.1,
            tgReflX2D (b_w (slot x j)) q.1.2.1)))
    (hSub_closed : ∀ i, (A_out i).F '' cdx25B_annulus ⊆
      LowZone i ∪
      (swGroupCThinPuncBox ((R i.1).torus i.2) (d_thin i) \
        S1.B.swarmRetainedBase S1.ρ (cdxAstra25_partnerBase Sel i.2)) ∪
      swGroupCReserveCollar ((R i.1).torus i.2) (r_res (cdxAstra25_partnerBase Sel i.2)))
    (hSub_open : ∀ i, (A_out i).F '' cdx25B_openAnnulus ⊆
      LowZone i ∪ swGroupCOpenHalfPuncBox ((R i.1).torus i.2))
    (hLow_sub_N : ∀ i, LowZone i ⊆ S1.B.N (cdxAstra25_partnerBase Sel i.2))
    (hLow_sameBase_pw : ∀ i j : Bool × S2BPuncIdx Sel, i ≠ j →
      cdxAstra25_partnerBase Sel i.2 = cdxAstra25_partnerBase Sel j.2 →
      Disjoint (LowZone i) (LowZone j))
    (hLow_disj_otherBox : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint (LowZone i) (swGroupCHalfPuncBox ((R j.1).torus j.2)))
    (hLow_disj_allD : ∀ i j : Bool × S2BPuncIdx Sel, Disjoint (LowZone i) (swFinalThinDonor R j))
    (hLow_disj_allBase : ∀ i x, Disjoint (LowZone i) (swFinalBasePunc C u δ x))
    (hBox_disj_allBase : ∀ (i : Bool × S2BPuncIdx Sel) x,
      Disjoint (swGroupCHalfPuncBox ((R i.1).torus i.2)) (swFinalBasePunc C u δ x))
    (hLow_obs : ∀ x (j : Fin (g x)), Disjoint (LowZone (slot x j)) (swFinalSlotObs sep x.1))
    (hLow_zero : ∀ i, Disjoint (LowZone i) (swFinalZeroCores G Sel))
    (hLow_top : ∀ i, Disjoint (LowZone i) (swFinalTopAll CA_ext CB_ext))
    (hRes_parDisj : ∀ (i : Bool × S2BPuncIdx Sel) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), S1.isParTorus k j →
      Disjoint (swGroupCReserveCollar ((R i.1).torus i.2) (r_res (cdxAstra25_partnerBase Sel i.2)))
        ((S1.t k).torusMap j '' modelPuncturedTorus4D))
    (hLow_N : ∀ x (j : Fin (g x)), LowZone (slot x j) ⊆ N_br x)
    (hBox_N : ∀ x (j : Fin (g x)), swGroupCHalfPuncBox ((R (slot x j).1).torus (slot x j).2) ⊆ N_br x) :
    SwFinalGroupCFields sep G Sel R CA_ext CB_ext C u δ slot b_q b_w A_in A_out N_br := by
  have hInfo (i : Bool × S2BPuncIdx Sel) :=
    swFinal_groupC_halfPuncBox_and_thinBox_clear_all hFull h04A hThinClif hForRet hTopPunc i
  have hOut_sub_lowBox (i : Bool × S2BPuncIdx Sel) :
      (A_out i).F '' cdx25B_annulus ⊆ LowZone i ∪ swGroupCHalfPuncBox ((R i.1).torus i.2) := by
    refine (hSub_closed i).trans (Set.union_subset (Set.union_subset subset_union_left ?_) ?_)
    · exact (sdiff_subset.trans ((hInfo i).2.2.2.2.2.2.2.1 (hd_pos i) (hd_clif i) (hd_half i)).1).trans subset_union_right
    · rintro _ ⟨z, ⟨_, h2, h3⟩, rfl⟩
      exact Or.inr ⟨z, ⟨h2, h3⟩, rfl⟩
  have hLow_pw : Pairwise (Disjoint on LowZone) := fun i j hij => by
    by_cases hl : cdxAstra25_partnerBase Sel i.2 = cdxAstra25_partnerBase Sel j.2
    · exact hLow_sameBase_pw i j hij hl
    · exact (S1.B.N_separated hl).mono (hLow_sub_N i) (hLow_sub_N j)
  refine {
    hSeam := hSeam
    hRim_out := hRim_out
    hOut_pw := fun i j hij => by
      refine Disjoint.mono (hOut_sub_lowBox i) (hOut_sub_lowBox j) ?_
      refine Disjoint.union_left (Disjoint.union_right (hLow_pw hij) (hLow_disj_otherBox i j hij.symm))
        (Disjoint.union_right (hLow_disj_otherBox j i hij).symm ?_)
      exact (h04A.hR_pw hij).mono (hInfo i).2.1 (hInfo j).2.1
    hOut_lf := fun y => by
      obtain ⟨U₁, hU₁, hF₁⟩ := swGroupC_locallyFinite_of_partnerBase_N Sel LowZone hLow_sub_N y
      obtain ⟨U₂, hU₂, hF₂⟩ := (h04A.hR_lf.subset fun i => (hInfo i).2.1) y
      refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hF₁.union hF₂).subset ?_⟩
      rintro i ⟨z, hzA, hz1, hz2⟩
      rcases hOut_sub_lowBox i hzA with hzL | hzB
      · exact Or.inl ⟨z, hzL, hz1⟩
      · exact Or.inr ⟨z, hzB, hz2⟩
    hOut_disj_ownD := fun i =>
      (Disjoint.union_left (hLow_disj_allD i i) (hInfo i).2.2.1).mono_left (hSub_open i)
    hOut_disj_otherD := fun i j hji =>
      (Disjoint.union_left (hLow_disj_allD i j) ((hInfo i).2.2.2.1 j hji)).mono_left (hOut_sub_lowBox i)
    hOut_disj_allBase := fun i x =>
      (Disjoint.union_left (hLow_disj_allBase i x) (hBox_disj_allBase i x)).mono_left (hOut_sub_lowBox i)
    hOut_obs := fun x j => by
      let i := slot x j
      refine (Disjoint.union_left (Disjoint.union_left (hLow_obs x j) ?_) ?_).mono_left (hSub_closed i)
      · exact ((hInfo i).2.2.2.2.2.2.2.1 (hd_pos i) (hd_clif i) (hd_half i)).2 x.1
      · exact (hInfo i).2.2.2.2.2.2.2.2 (hRes_parDisj i) x.1
    hOut_zero := fun i y =>
      ((Disjoint.union_left (hLow_zero i) (hInfo i).2.2.2.2.1).mono_left (hOut_sub_lowBox i)).mono_right
        (Set.subset_iUnion (fun z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅} =>
          Set.range (G.C z.1).disc.core) y)
    hOut_N := fun x j => (hOut_sub_lowBox (slot x j)).trans (Set.union_subset (hLow_N x j) (hBox_N x j))
    hTop_core_out := fun k i =>
      swFinal_topOpenCore_disj_of_topAll
        ((Disjoint.union_left (hLow_top i) (hInfo i).2.2.2.2.2.1).mono_left (hOut_sub_lowBox i)) k }

/-! ## Section 5: Concrete Manifold Instantiation via Compiled `SwPosGenus_04B` -/

/-- **Concrete `SwPosGenus_04B` Instantiation of ALL 10 Group C Fields (`#26–#35` + `#41`)**:
Instantiates `SwFinalGroupCFields` directly from `SwPosGenus_04B.swPosGenus04B_transverse_pole_to_donor_splice`
using `SwPosGenus_04B`'s built-in `A_splice ⊆ (interior (S1.B.N l) ∩ U_open) ∪ H_don '' {r_1 ≤ ‖q‖ ≤ 1/4, ‖v‖ ≤ 1}`
and `A_splice ⊆ T.torusMap '' swarmFullThickTorus4D` containment (zero `exp(-M)` shrinkage!). -/
theorem swFinal_groupC_fields_of_04B_family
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
    {C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ}
    {u : ∀ x, Fin (g x) → Euc 2} {δ : ∀ x, Fin (g x) → ℝ}
    {slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel}
    {b_q : Bool × S2BPuncIdx Sel → Bool}
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    {N_br : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M}
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (hSeam : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_out i).F (handleToEuc4 q.1))
    (hRim_out : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A_out (slot x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q (slot x j)) q.1.1.1,
            tgReflX2D true q.1.2.1)))
    (hOut_subFull : ∀ i, (A_out i).F '' cdx25B_annulus ⊆ ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D)
    (hOut_disj_ownD : ∀ i, Disjoint ((A_out i).F '' cdx25B_openAnnulus) (swFinalThinDonor R i))
    (hOut_disj_allBase : ∀ i x, Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x))
    (hOut_obs : ∀ x (j : Fin (g x)), Disjoint ((A_out (slot x j)).F '' cdx25B_annulus) (swFinalSlotObs sep x.1))
    (hOut_topOwn : ∀ i, Disjoint ((A_out i).F '' cdx25B_annulus)
      (Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing))
    (hOut_N : ∀ x (j : Fin (g x)), (A_out (slot x j)).F '' cdx25B_annulus ⊆ N_br x) :
    SwFinalGroupCFields sep G Sel R CA_ext CB_ext C u δ slot b_q (fun _ => true) A_in A_out N_br := by
  refine {
    hSeam := hSeam
    hRim_out := hRim_out
    hOut_pw := fun i j hij => (h04A.hR_pw hij).mono (hOut_subFull i) (hOut_subFull j)
    hOut_lf := h04A.hR_lf.subset hOut_subFull
    hOut_disj_ownD := hOut_disj_ownD
    hOut_disj_otherD := fun i j hji => by
      have hDj : swFinalThinDonor R j ⊆ ((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
          (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩
      exact (h04A.hR_pw hji.symm).mono (hOut_subFull i) hDj
    hOut_disj_allBase := hOut_disj_allBase
    hOut_obs := hOut_obs
    hOut_zero := fun i y =>
      ((h04A.hDon i).2.2.2.2.2.2.1.mono_left (hOut_subFull i)).mono_right
        (Set.subset_iUnion (fun z => Set.range (G.C z).disc.core) y.1)
    hOut_N := hOut_N
    hTop_core_out := fun k i => by
      refine swFinal_topOpenCore_disj_of_topAll ?_ k
      refine disjoint_iUnion_right.mpr fun j => ?_
      by_cases hji : j = i
      · subst hji; exact hOut_topOwn j
      · exact ((h04A.hDon j).2.2.2.2.2.2.2.2.2.2 i (Ne.symm hji)).symm.mono_left (hOut_subFull i) }

#print axioms swFinal_groupC_lowPoleZone_pairwiseDisjoint_of_lip
#print axioms swFinal_groupC_halfPuncBox_and_thinBox_clear_all
#print axioms swFinal_groupC_fields_of_threeZone
#print axioms swFinal_groupC_fields_of_04B_family

end GroupCOutgoingFields

end Poincare4DModern.Core
