/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08F3_Canonical04ASplitPoleJoinToHP1Av34D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_03_MultiCrossingV3BAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkB_03_PuncturedBaseUpgradeAndSub24_08DBridge4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Endgame — Group E1 (`SwFinal_GroupE1`): Canonical Donor Closure & Ledger Fields `#38` (`hD_disj_allBase`) + `#42` (`hD_N`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupE1_DonorDisjBaseAndRoom4D`)

Compact (`≤ 20 KB`), zero-overlap Group E1 module (per `#467` #10) directly closing `Sub24_08F3`
ledger fields **`#38` (`hD_disj_allBase`)** and **`#42` (`hD_N`)** (plus unconditional `#44`
`hN_open` and `#45` `hN_small` with full corner-ball and partner-cap coverage!) on the single
canonical `SwV3BSub32Canonical04AGood` instance:

1. **`swFinalE1_donorUnions_closed_and_clear`**:
   Proves that BOTH the global full-donor union `swFinalE1FullDonorUnion R` and the global literal
   `d = 1/2` thin-donor union `swFinalE1ThinDonorUnion R` are **closed**, locally finite, contained
   in partner corner balls `(Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgBall` with
   `HasControlDiameter r (stage4TwoRoundEta_v4 η_fill)`, meet `(S1.T l).stage.toThickened.thickening`
   at their retained poles, clear ALL original cap 2D cores `⋃ y, Set.range (G.C y).disc.core`, and
   on `swFinalE1ThinDonorUnion R` clear ALL `swM1Donor_staticObs Qv S1 ∪ v6StepDKbB Qv` and EVERY
   parallel attaching boundary `Set.range (extra05E_sub25_parBdry y).map`.
2. **Ledger Field `#38` (`hD_disj_allBase`)**:
   - `swFinalE1_field38_hD_disj_allBase_of_unionClear`: direct 1-line plug-in from global union
     avoidance (`Z_extra ⊇ swFinalE1ThinDonorUnion R`) or room separation (`SwFinal_01`).
   - `swFinalE1_field38_diffeo_preserves_thinDonorClear`: any `SmoothDiffeo4D M` fixing
     `swFinalE1ThinDonorUnion R` pointwise preserves donor-disjointness.
   - `swFinalE1_field38_hD_disj_allBase_upgrade_of_puncCore_and_collars`: automatic normal-thinning
     upgrade (via `SwP1LinkB_02`) upgrading ANY positive-branch punctured cap family whose 2D
     punctured core + puncture collars avoid `swFinalE1ThinDonorUnion R` (outer attaching rim
     avoidance is AUTOMATIC from `h04A`!) into literal **`hD_disj_allBase` (`#38`)** while
     preserving 2D core, verbatim `hRim_in` on all puncture collars, `hC_inj`, and every subset
     bound `BasePunc (C' x) ⊆ BasePunc (C x)`.
3. **Ledger Field `#42` (`hD_N`) + Unconditional Canonical `N_br` (`#44 hN_open`, `#45 hN_small`)**:
   - `swFinalE1_field42_hD_N_of_cornerCover`: proves literal **`hD_N` (`#42`)** for ANY `N_br`
     covering the partner corner balls `(Qv.Q.cornerChart (cdxAstra25_partnerBase Sel ⟨x.1, p⟩)).chart.imgBall`.
   - `swFinalE1_canonical_branchRooms_hN_and_field42_hD_N`: unconditionally builds open
     `extra05E_r1BodyRadius η_fill`-bounded branch rooms `N_br x` covering `G.C x.1`, every partner
     cap `G.C (Sel.partner x.1 p).1`, every partner `(S1.T l_p)`, EVERY partner open corner ball
     `(Qv.Q.cornerChart l_p).chart.imgBall`, and hence **simultaneously closing `#42` (`hD_N`),
     `#44` (`hN_open`), and `#45` (`hN_small`)**!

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

section GroupE1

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

local notation "I_par" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "I_pos" => {x : I_par // Sel.P x ≠ ∅}
local notation "J_don" => Bool × S2BPuncIdx Sel

/-- Verbatim `Sub24_08F3` literal `d = 1/2` thinned donor carrier for slot `i`. -/
def swFinalE1ThinDonor (R : Bool → CdxAstraV3BDonorFamily Sel) (i : J_don) : Set M :=
  (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D

/-- Full lifted parallel donor carrier for slot `i`. -/
def swFinalE1FullDonor (R : Bool → CdxAstraV3BDonorFamily Sel) (i : J_don) : Set M :=
  ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D

/-- Global union of all literal `d = 1/2` thinned donors across `Bool × S2BPuncIdx Sel`. -/
def swFinalE1ThinDonorUnion (R : Bool → CdxAstraV3BDonorFamily Sel) : Set M :=
  ⋃ i : J_don, swFinalE1ThinDonor R i

/-- Global union of all full lifted donors across `Bool × S2BPuncIdx Sel`. -/
def swFinalE1FullDonorUnion (R : Bool → CdxAstraV3BDonorFamily Sel) : Set M :=
  ⋃ i : J_don, swFinalE1FullDonor R i

private lemma swFinalE1_piece_le_twoRoundEta (t : HalfLine) :
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ stage4TwoRoundEta_v4 η_fill t := by
  rw [stage4PieceRadius_eq_div_A3]
  have hlt := stage4TargetRadius_lt_etaFill_A3 (stage4TwoRoundEta_v4 η_fill) t
  linarith [(stage4TwoRoundEta_v4 η_fill).pos t]

private lemma swFinalE1_parBdry_sub_stage1 (y : I_par) :
    Set.range (extra05E_sub25_parBdry y).map ⊆ (S1.T y.1).stage.toThickened.thickening := by
  rcases y with ⟨k, ⟨j | j, h⟩⟩
  · exact (S1.T k).stage.toThickened.basisA_subset j
  · exact (S1.T k).stage.toThickened.basisB_subset j

private lemma swFinalE1_thin_sub_full (i : J_don) :
    swFinalE1ThinDonor R i ⊆ swFinalE1FullDonor R i := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
    (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩

private lemma swFinalE1_full_sub_cornerBall (i : J_don) :
    swFinalE1FullDonor R i ⊆ (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgBall := by
  rintro _ ⟨z, hz, rfl⟩
  rw [((R i.1).torus i.2).torusMap_eq]
  exact (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.scaledEmbed_subset_imgBall
    (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).scale_four.le
    ⟨_, ball_subset_closedBall (swarmParTorusMap_mem_ball4 false ((R i.1).num.offset_bd i.2)
      ((R i.1).num.width_pos i.2) ((R i.1).num.width_bd i.2) hz), rfl⟩

private lemma swFinalE1_full_meets_partnerStage1 (i : J_don) :
    ((S1.T (cdxAstra25_partnerBase Sel i.2)).stage.toThickened.thickening ∩ swFinalE1FullDonor R i).Nonempty := by
  obtain ⟨_, _, _, _, hret, _⟩ := (R i.1).properties.2.2.2.2.2 i.2
  have hmem0 : torusChordMap 0 ∈ swarmFullThickTorus4D := by
    rw [← (show euc2ProdToEuc4 ((0 : Euc 2), 0) = 0 from euc2ProdToEuc4CLM.map_zero)]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
  exact ⟨((R i.1).torus i.2).torusMap (torusChordMap 0),
    by rw [S1.stage1_thickening_eq]; exact Or.inl hret, ⟨torusChordMap 0, hmem0, rfl⟩⟩

private lemma swFinalE1_scale4_inj {ρ : Euc 2 → ℝ} (hρ_pos : ∀ u, 0 < ρ u) :
    Function.Injective (swP1LinkB02Scale4 ρ) := by
  intro z₁ z₂ hEq
  have h1 : euc4FstCLM z₁ = euc4FstCLM z₂ := by
    have h := congrArg euc4FstCLM hEq
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 at h
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h
  have h2 : euc4SndCLM z₁ = euc4SndCLM z₂ := by
    have h := congrArg euc4SndCLM hEq
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 at h
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, h1] at h
    exact smul_right_injective (Euc 2) (hρ_pos _).ne' h
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
  exact congrArg euc2ProdToEuc4 (Prod.ext h1 h2)

/-! ## Section 1: Canonical Donor Closure & Clearance Package -/

/-- **Canonical Donor Union Closure & Clearance (`swFinalE1_donorUnions_closed_and_clear`)**:
Directly from `SwV3BSub32Canonical04AGood` (zero extra hypotheses), certifies closedness,
corner-ball containment, `stage4TwoRoundEta_v4` control diameter, partner Stage-1 pole contact,
and full avoidance of all original cap 2D cores, `swM1Donor_staticObs Qv S1`, `v6StepDKbB Qv`,
and every parallel attaching boundary `Set.range (extra05E_sub25_parBdry y).map`. -/
theorem swFinalE1_donorUnions_closed_and_clear
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext) :
    IsClosed (swFinalE1FullDonorUnion R) ∧
    IsClosed (swFinalE1ThinDonorUnion R) ∧
    (∀ i : J_don, swFinalE1ThinDonor R i ⊆ swFinalE1FullDonor R i) ∧
    (∀ i : J_don, swFinalE1FullDonor R i ⊆ (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgBall) ∧
    (∀ i : J_don, HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (swFinalE1FullDonor R i)) ∧
    (∀ i : J_don, ((S1.T (cdxAstra25_partnerBase Sel i.2)).stage.toThickened.thickening ∩
      swFinalE1FullDonor R i).Nonempty) ∧
    Disjoint (swFinalE1FullDonorUnion R) (⋃ y : I_par, Set.range (G.C y).disc.core) ∧
    Disjoint (swFinalE1ThinDonorUnion R)
      (swM1Donor_staticObs Qv S1 ∪ v6StepDKbB Qv ∪ ⋃ y : I_par, Set.range (G.C y).disc.core) ∧
    (∀ y : I_par, Disjoint (swFinalE1ThinDonorUnion R) (Set.range (extra05E_sub25_parBdry y).map)) := by
  have hFull_cl : IsClosed (swFinalE1FullDonorUnion R) :=
    h04A.hR_lf.isClosed_iUnion fun i =>
      (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
        (((R i.1).torus i.2).htor_cd.continuousOn.mono ((R i.1).torus i.2).htor_dom_full)).isClosed
  have hThin_cl : IsClosed (swFinalE1ThinDonorUnion R) :=
    (h04A.hR_lf.subset swFinalE1_thin_sub_full).isClosed_iUnion fun i =>
      (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((R i.1).torus i.2).htor_cd.continuousOn.comp
          ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
          fun _ hz => ((R i.1).torus i.2).htor_dom_full
            (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
              (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz)))).isClosed
  have hFull_core : Disjoint (swFinalE1FullDonorUnion R) (⋃ y : I_par, Set.range (G.C y).disc.core) :=
    Set.disjoint_iUnion_left.mpr fun i => (h04A.hDon i).2.2.2.2.2.2.1
  have hThin_all : Disjoint (swFinalE1ThinDonorUnion R)
      (swM1Donor_staticObs Qv S1 ∪ v6StepDKbB Qv ∪ ⋃ y : I_par, Set.range (G.C y).disc.core) := by
    refine Set.disjoint_iUnion_left.mpr fun i => ?_
    exact ((h04A.hDon i).2.2.2.2.2.1.union_right (h04A.hDon i).2.2.2.2.1).union_right
      ((h04A.hDon i).2.2.2.2.2.2.1.mono_left (swFinalE1_thin_sub_full i))
  refine ⟨hFull_cl, hThin_cl, swFinalE1_thin_sub_full, swFinalE1_full_sub_cornerBall,
    fun i => (hasControlDiameter_mono_radius swFinalE1_piece_le_twoRoundEta
      (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).imgBall_small).mono
      (swFinalE1_full_sub_cornerBall i),
    swFinalE1_full_meets_partnerStage1, hFull_core, hThin_all, fun y => ?_⟩
  exact (hThin_all.mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_right
    ((swFinalE1_parBdry_sub_stage1 (sep := sep) y).trans
      ((Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) y.1).trans
        (Set.subset_union_left.trans Set.subset_union_left)))

/-! ## Section 2: Ledger Field `#38` (`hD_disj_allBase`) -/

/-- **Ledger Field `#38` (`hD_disj_allBase`) from Global Donor-Union Clearance**:
Discharges verbatim `Sub24_08F3` field `#38` whenever each punctured positive base avoids
`swFinalE1ThinDonorUnion R` (e.g. via `Z_extra ⊇ swFinalE1ThinDonorUnion R` or room separation). -/
theorem swFinalE1_field38_hD_disj_allBase_of_unionClear
    (C : ∀ x : I_pos, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (g : I_pos → ℕ) (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (hClear : ∀ x : I_pos, Disjoint (swP1LinkB03PuncBase (C x) (u x) (δ x)) (swFinalE1ThinDonorUnion R)) :
    ∀ (i : J_don) (x : I_pos),
      Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}) :=
  fun i x => ((hClear x).mono_right (Set.subset_iUnion (swFinalE1ThinDonor R) i)).symm

/-- **Diffeomorphism Preservation of Field `#38` (`swFinalE1_field38_diffeo_preserves_thinDonorClear`)**:
Any ambient `SmoothDiffeo4D M` fixing `swFinalE1ThinDonorUnion R` pointwise preserves disjointness
from `swFinalE1ThinDonorUnion R`. -/
theorem swFinalE1_field38_diffeo_preserves_thinDonorClear
    (Φ : SmoothDiffeo4D M) {S : Set M}
    (hFix : ∀ z ∈ swFinalE1ThinDonorUnion R, Φ.toHomeomorph z = z)
    (hDisj : Disjoint S (swFinalE1ThinDonorUnion R)) :
    Disjoint (Φ.toHomeomorph '' S) (swFinalE1ThinDonorUnion R) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hxS, rfl⟩ hD
  have hEq : Φ.toHomeomorph (Φ.toHomeomorph x) = Φ.toHomeomorph x := hFix _ hD
  have hxx : Φ.toHomeomorph x = x := Φ.toHomeomorph.injective hEq
  exact Set.disjoint_left.mp hDisj hxS (hxx ▸ hD)

/-- **Ledger Field `#38` (`hD_disj_allBase`) Automatic Normal-Thinning Upgrade**:
Upgrades ANY positive-branch punctured cap family `C x` whose punctured 2D core and puncture
collars avoid `swFinalE1ThinDonorUnion R` (outer attaching rim avoidance is AUTOMATIC from `h04A`!)
into `C' x` discharging **exact verbatim `Sub24_08F3` field `#38` (`hD_disj_allBase`)** while
preserving `C'.disc.core = C.disc.core`, verbatim `hRim_in` on all puncture collars, `hC_inj`,
and `swP1LinkB03PuncBase (C' x) ⊆ swP1LinkB03PuncBase (C x)`! -/
theorem swFinalE1_field38_hD_disj_allBase_upgrade_of_puncCore_and_collars
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (C : ∀ x : I_pos, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (g : I_pos → ℕ) (u : ∀ x, Fin (g x) → Euc 2) (δ ε_p : ∀ x, Fin (g x) → ℝ)
    (hδ0 : ∀ x j, 0 < δ x j) (hε0 : ∀ x j, 0 < ε_p x j)
    (hCore_clear : ∀ x (w : ClosedD2), (∀ l : Fin (g x), δ x l ≤ ‖w.1 - u x l‖) →
      (C x).disc.core w ∉ swFinalE1ThinDonorUnion R)
    (hCol_clear : ∀ x (p : StandardHandle),
      (∃ l : Fin (g x), p.1.1 ∈ closedBall (u x l) ((1 + ε_p x l) * δ x l)) →
      (∀ l : Fin (g x), δ x l ≤ ‖p.1.1 - u x l‖) →
      (C x).disc.framing p ∉ swFinalE1ThinDonorUnion R) :
    ∃ C' : ∀ x : I_pos, SmoothCap4D (extra05E_sub25_parBdry x.1),
      -- Exact verbatim `Sub24_08F3` Ledger Field `#38` (`hD_disj_allBase`)!
      (∀ (i : J_don) (x : I_pos),
        Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
          ((C' x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖})) ∧
      -- Subset monotonicity + core/rim/injectivity preservation for ALL other ledger fields!
      (∀ x : I_pos, swP1LinkB03PuncBase (C' x) (u x) (δ x) ⊆ swP1LinkB03PuncBase (C x) (u x) (δ x)) ∧
      (∀ x : I_pos,
        ((C' x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}) ⊆
        ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖})) ∧
      (∀ x (w : ClosedD2), (C' x).disc.core w = (C x).disc.core w) ∧
      (∀ x (l : Fin (g x)) (q : attachingRegion),
        (C' x).disc.extMap (euc2ProdToEuc4 (u x l + δ x l • q.1.1.1, q.1.2.1)) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x l + δ x l • q.1.1.1, q.1.2.1))) ∧
      (∀ x : I_pos,
        Set.InjOn (C x).disc.extMap (handleToEuc4 '' swP1LinkB03PuncDom (u x) (δ x)) →
        Set.InjOn (C' x).disc.extMap (handleToEuc4 '' swP1LinkB03PuncDom (u x) (δ x))) := by
  classical
  have hDonPkg := swFinalE1_donorUnions_closed_and_clear h04A
  have hThin_cl : IsClosed (swFinalE1ThinDonorUnion R) := hDonPkg.2.1
  have hThin_bdy := hDonPkg.2.2.2.2.2.2.2.2
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hEach (x : I_pos) :
      ∃ C' : SmoothCap4D (extra05E_sub25_parBdry x.1),
        Disjoint (swP1LinkB03PuncBase C' (u x) (δ x)) (swFinalE1ThinDonorUnion R) ∧
        swP1LinkB03PuncBase C' (u x) (δ x) ⊆ swP1LinkB03PuncBase (C x) (u x) (δ x) ∧
        (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}) ⊆
          ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}) ∧
        (∀ w : ClosedD2, C'.disc.core w = (C x).disc.core w) ∧
        (∀ (l : Fin (g x)) (q : attachingRegion),
          C'.disc.extMap (euc2ProdToEuc4 (u x l + δ x l • q.1.1.1, q.1.2.1)) =
          (C x).disc.extMap (euc2ProdToEuc4 (u x l + δ x l • q.1.1.1, q.1.2.1))) ∧
        (Set.InjOn (C x).disc.extMap (handleToEuc4 '' swP1LinkB03PuncDom (u x) (δ x)) →
          Set.InjOn C'.disc.extMap (handleToEuc4 '' swP1LinkB03PuncDom (u x) (δ x))) := by
    -- Automatically extract a collar radius `r_c < 1` where `(C x).disc.framing` clears `swFinalE1ThinDonorUnion R`:
    have hBdy_clear : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ = 1 →
        (C x).disc.framing p ∉ swFinalE1ThinDonorUnion R := fun p h1 => by
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
      rw [(C x).disc.agrees_boundary q]
      exact Set.disjoint_right.mp (hThin_bdy x.1) ⟨q, rfl⟩
    let K_hit : Set StandardHandle := (C x).disc.framing ⁻¹' swFinalE1ThinDonorUnion R
    have hKhit_cpt : IsCompact K_hit := (hThin_cl.preimage (C x).disc.framing.continuous).isCompact
    have hEx_rc : ∃ r_c : ℝ, r_c < 1 ∧
        ∀ p : StandardHandle, r_c ≤ ‖(p.1 : Euc 2)‖ → (C x).disc.framing p ∉ swFinalE1ThinDonorUnion R := by
      by_cases hne : K_hit.Nonempty
      · obtain ⟨p₀, hp₀, hmax⟩ := hKhit_cpt.exists_isMaxOn hne
          (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).continuousOn
        have hlt1 : ‖(p₀.1 : Euc 2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp p₀.1.2)
          fun hEq => hBdy_clear p₀ hEq hp₀
        refine ⟨(‖(p₀.1 : Euc 2)‖ + 1) / 2, by linarith, fun p hp hmem => ?_⟩
        have hle : ‖(p.1 : Euc 2)‖ ≤ ‖(p₀.1 : Euc 2)‖ := hmax hmem
        linarith
      · refine ⟨1 / 2, by norm_num, fun p _ hmem => hne ⟨p, hmem⟩⟩
    obtain ⟨r_c, hr_c1, hCol_out⟩ := hEx_rc
    let E : Set (Euc 2) := ⋂ l : Fin (g x), {w : Euc 2 | δ x l ≤ ‖w - u x l‖}
    have hE_cl : IsClosed E := isClosed_iInter fun l =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    let P_keep : Set (Euc 2) := ⋃ l : Fin (g x), closedBall (u x l) ((1 + ε_p x l) * δ x l)
    have hPkeep_cl : IsClosed P_keep := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
    obtain ⟨C', σ, _, hσ_bd, hσ_keep, hC'_ext, hC'_core, _, _, hC'_out⟩ :=
      swP1LinkB02_selective_exterior_same_native_collar_gen (C x) hThin_cl hE_cl hPkeep_cl hr_c1
        (fun w hw _ => hCore_clear x w fun l => Set.mem_iInter.mp hw l)
        (fun p hp hE' _ => hCol_clear x p (Set.mem_iUnion.mp hp) fun l => Set.mem_iInter.mp hE' l)
        (fun p hlo _ => hCol_out p hlo)
    have hMap : ∀ p : StandardHandle, p ∈ swP1LinkB03PuncDom (u x) (δ x) →
        ∃ q : StandardHandle, q.1 = p.1 ∧ q ∈ swP1LinkB03PuncDom (u x) (δ x) ∧
          swP1LinkB02Scale4 σ (handleToEuc4 p) = handleToEuc4 q := fun p hp => by
      let q : StandardHandle := (p.1, ⟨σ p.1.1 • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hσ_bd p.1.1).1.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, (hσ_bd p.1.1).2]⟩)
      refine ⟨q, rfl, hp, ?_⟩
      simp [swP1LinkB02Scale4, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, q]
    refine ⟨C', ?_, ?_, ?_, hC'_core, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
      by_cases h1 : ‖(p.1 : Euc 2)‖ < 1
      · rw [← C'.disc.extMap_eq p] at hmem
        exact hC'_out p.1.1 (Set.mem_iInter.mpr hp) h1 p.2 hmem
      · have hEq1 : ‖(p.1 : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp h1)
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hEq1⟩
        rw [C'.disc.agrees_boundary q] at hmem
        exact Set.disjoint_right.mp (hThin_bdy x.1) ⟨q, rfl⟩ hmem
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, _, hq, hSq⟩ := hMap p hp
      exact ⟨q, hq, by rw [← C'.disc.extMap_eq, hC'_ext, hSq, (C x).disc.extMap_eq]⟩
    · rintro _ ⟨p, ⟨hu, hp⟩, rfl⟩
      obtain ⟨q, hq1, hq, hSq⟩ := hMap p hp
      exact ⟨q, ⟨hq1.symm ▸ hu, hq⟩, by rw [← C'.disc.extMap_eq, hC'_ext, hSq, (C x).disc.extMap_eq]⟩
    · intro l q
      rw [hC'_ext]
      have hw : u x l + δ x l • q.1.1.1 ∈ P_keep := by
        refine Set.mem_iUnion.mpr ⟨l, ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hδ0 x l).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
        nlinarith [hδ0 x l, hε0 x l]
      simp [swP1LinkB02Scale4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4,
        hσ_keep _ (Or.inl hw)]
    · intro hInj
      rintro z₁ ⟨p₁, hp₁, rfl⟩ z₂ ⟨p₂, hp₂, rfl⟩ hEq
      obtain ⟨q₁, _, hq₁, hSq₁⟩ := hMap p₁ hp₁
      obtain ⟨q₂, _, hq₂, hSq₂⟩ := hMap p₂ hp₂
      rw [hC'_ext, hC'_ext] at hEq
      exact swFinalE1_scale4_inj (fun w => (hσ_bd w).1)
        (hInj ⟨q₁, hq₁, hSq₁.symm⟩ ⟨q₂, hq₂, hSq₂.symm⟩ hEq)
  choose C' hSpec using hEach
  exact ⟨C',
    swFinalE1_field38_hD_disj_allBase_of_unionClear C' g u δ fun x => (hSpec x).1,
    fun x => (hSpec x).2.1, fun x => (hSpec x).2.2.1, fun x => (hSpec x).2.2.2.1,
    fun x => (hSpec x).2.2.2.2.1, fun x => (hSpec x).2.2.2.2.2⟩

/-! ## Section 3: Ledger Field `#42` (`hD_N`) & Unconditional Canonical Branch Rooms (`#44`, `#45`) -/

private lemma swFinalE1_partnerBase_eq_of_fst {x : I_par} (q : S2BPuncIdx Sel) (h : q.1 = x) :
    cdxAstra25_partnerBase Sel q = cdxAstra25_partnerBase Sel ⟨x, h ▸ q.2⟩ := by
  rcases q with ⟨a, b⟩; dsimp only at h; subst h; rfl

/-- **Ledger Field `#42` (`hD_N`) from Partner Corner-Ball Coverage**:
Discharges verbatim `Sub24_08F3` field `#42` (`hD_N`) for ANY branch rooms `N_br` covering the
partner corner balls `(Qv.Q.cornerChart (cdxAstra25_partnerBase Sel ⟨x.1, p⟩)).chart.imgBall`. -/
theorem swFinalE1_field42_hD_N_of_cornerCover
    (g : I_pos → ℕ) (slot : ∀ x : I_pos, Fin (g x) → J_don)
    (hSlot_branch : ∀ x (j : Fin (g x)), (slot x j).2.1 = x.1)
    (N_br : I_pos → Set M)
    (hCorner_sub : ∀ x (p : Sel.P x.1),
      (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel ⟨x.1, p⟩)).chart.imgBall ⊆ N_br x) :
    ∀ x (j : Fin (g x)),
      ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) ⊆
        N_br x := by
  intro x j
  have hsub := (swFinalE1_thin_sub_full (R := R) (slot x j)).trans (swFinalE1_full_sub_cornerBall (R := R) (slot x j))
  refine hsub.trans ?_
  rw [swFinalE1_partnerBase_eq_of_fst (slot x j).2 (hSlot_branch x j)]
  exact hCorner_sub x _

/-- **Unconditional Canonical Open Branch Rooms Closing `#42` (`hD_N`), `#44` (`hN_open`), and `#45` (`hN_small`)**:
Directly from `SwV3BSub32Canonical04AGood` alone (ZERO extra hypotheses beyond `hSlot_branch`),
constructs open `extra05E_r1BodyRadius η_fill`-bounded branch rooms `N_br x` covering:
- `Set.range (G.C x.1).disc.framing`,
- every partner cap `Set.range (G.C (Sel.partner x.1 p).1).disc.framing`,
- every partner Stage-1 thickening `(S1.T (cdxAstra25_partnerBase Sel ⟨x.1, p⟩)).stage.toThickened.thickening`,
- **every partner open corner ball `(Qv.Q.cornerChart (cdxAstra25_partnerBase Sel ⟨x.1, p⟩)).chart.imgBall`**,
and therefore simultaneously discharges verbatim **`#44` (`hN_open`)**, **`#45` (`hN_small`)**,
and **`#42` (`hD_N`)**! -/
theorem swFinalE1_canonical_branchRooms_hN_and_field42_hD_N
    (g : I_pos → ℕ) (slot : ∀ x : I_pos, Fin (g x) → J_don)
    (hSlot_branch : ∀ x (j : Fin (g x)), (slot x j).2.1 = x.1) :
    ∃ N_br : I_pos → Set M,
      -- Ledger Field `#44` (`hN_open`)
      (∀ x : I_pos, IsOpen (N_br x)) ∧
      -- Ledger Field `#45` (`hN_small`)
      (∀ x : I_pos, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (N_br x)) ∧
      -- Exact verbatim `Sub24_08F3` Ledger Field `#42` (`hD_N`)!
      (∀ x (j : Fin (g x)),
        ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) ⊆
          N_br x) ∧
      -- Full canonical coverage for Groups A, B, C, F:
      (∀ x : I_pos, Set.range (G.C x.1).disc.framing ⊆ N_br x) ∧
      (∀ x (p : Sel.P x.1), Set.range (G.C (Sel.partner x.1 p).1).disc.framing ⊆ N_br x) ∧
      (∀ x (p : Sel.P x.1),
        (S1.T (cdxAstra25_partnerBase Sel ⟨x.1, p⟩)).stage.toThickened.thickening ⊆ N_br x) ∧
      (∀ x (p : Sel.P x.1),
        (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel ⟨x.1, p⟩)).chart.imgBall ⊆ N_br x) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let R_sub : ControlRadius := chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)
  have hRsub_lip : ∀ a b : HalfLine, |R_sub a - R_sub b| ≤ dist a b :=
    chainControlRadius_one_lipschitz _ (by omega)
  have hCap_small (w : I_par) : HasControlDiameter r (extra05_r1WhitRadius η_fill)
      (Set.range (G.C w).disc.framing) := by
    have hInit : HasControlDiameter r (extra05_r1WhitRadius η_fill)
        (Set.range (s2bInitCap sep w).disc.framing) := by
      rcases w with ⟨k, ⟨j | j, h⟩⟩
      · exact (sep.hCpar_small k j h).1
      · exact (sep.hCpar_small k j h).2
    exact hInit.mono (G.sub w)
  have hEach (x : I_pos) :
      ∃ N : Set M, IsOpen N ∧ HasControlDiameter r (extra05E_r1BodyRadius η_fill) N ∧
        Set.range (G.C x.1).disc.framing ⊆ N ∧
        (∀ p : Sel.P x.1, Set.range (G.C (Sel.partner x.1 p).1).disc.framing ⊆ N) ∧
        (∀ p : Sel.P x.1,
          (S1.T (cdxAstra25_partnerBase Sel ⟨x.1, p⟩)).stage.toThickened.thickening ⊆ N) ∧
        (∀ p : Sel.P x.1,
          (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel ⟨x.1, p⟩)).chart.imgBall ⊆ N) := by
    have hCx_sub : HasControlDiameter r R_sub (Set.range (G.C x.1).disc.framing) :=
      hasControlDiameter_mono_radius (fun t => by
        rw [extra05E_r1Whit_eq_twoThirds_chain3_body η_fill t]; linarith [R_sub.pos t]) (hCap_small x.1)
    obtain ⟨U_x, hUx_open, hCx_sub_Ux, hUx_small⟩ :=
      s2b_exists_open_nhd_controlDiam P.continuous_r (isCompact_range (G.C x.1).disc.framing.continuous) hCx_sub
    have hArm_ex (p : Sel.P x.1) :
        ∃ U_arm : Set M, IsOpen U_arm ∧ HasControlDiameter r R_sub U_arm ∧
          (U_x ∩ U_arm).Nonempty ∧
          Set.range (G.C (Sel.partner x.1 p).1).disc.framing ⊆ U_arm ∧
          (S1.T (cdxAstra25_partnerBase Sel ⟨x.1, p⟩)).stage.toThickened.thickening ⊆ U_arm ∧
          (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel ⟨x.1, p⟩)).chart.imgBall ⊆ U_arm := by
      let y : I_par := (Sel.partner x.1 p).1
      let l : Qv.Q.S.κ := cdxAstra25_partnerBase Sel ⟨x.1, p⟩
      have hl_eq : l = y.1 := rfl
      obtain ⟨V_y, hVy_open, hCy_sub_Vy, hVy_small⟩ :=
        s2b_exists_open_nhd_controlDiam P.continuous_r
          (isCompact_range (G.C y).disc.framing.continuous) (hCap_small y)
      have hS1_small : HasControlDiameter r (ControlRadius.scale (1 / 1000) (by norm_num) R_sub)
          (S1.T l).stage.toThickened.thickening :=
        hasControlDiameter_mono_radius
          (fun t => (extra05E_capSep_twoRoundEta_le η_fill t).trans
            (extra05E_twoRoundEta_le_thousandth_chain3_body η_fill t))
          (S1.stage1_small_capSep l)
      obtain ⟨V_S1, hVS1_open, hS1_sub_V, hVS1_small⟩ :=
        s2b_exists_open_nhd_controlDiam P.continuous_r (S1.T l).stage.toThickened.isCompact_thickening hS1_small
      let B_l : Set M := (Qv.Q.cornerChart l).chart.imgBall
      have hBl_cpt : IsCompact B_l :=
        (isCompact_closedBall _ _).image_of_continuousOn
          ((Qv.Q.cornerChart l).chart.e.continuousOn_symm.mono
            (Qv.Q.cornerChart l).chart.closedBall_subset_target)
      have hBl_small : HasControlDiameter r (ControlRadius.scale (1 / 1000) (by norm_num) R_sub) B_l :=
        hasControlDiameter_mono_radius
          (fun t => (swFinalE1_piece_le_twoRoundEta (η_fill := η_fill) t).trans
            (extra05E_twoRoundEta_le_thousandth_chain3_body η_fill t))
          (Qv.Q.cornerChart l).imgBall_small
      obtain ⟨V_B, hVB_open, hBl_sub_VB, hVB_small⟩ :=
        s2b_exists_open_nhd_controlDiam P.continuous_r hBl_cpt hBl_small
      have hVS1_meet_VB : (V_S1 ∩ V_B).Nonempty := by
        obtain ⟨z, hzS1, hzFull⟩ := swFinalE1_full_meets_partnerStage1 (R := R) (false, ⟨x.1, p⟩)
        exact ⟨z, hS1_sub_V hzS1, hBl_sub_VB (swFinalE1_full_sub_cornerBall (R := R) (false, ⟨x.1, p⟩) hzFull)⟩
      have hSext_small : HasControlDiameter r (ControlRadius.scale (1 / 100) (by norm_num) R_sub)
          (V_S1 ∪ V_B) := by
        have hEq : V_S1 ∪ V_B = V_S1 ∪ ⋃ _ : Unit, V_B := by rw [Set.iUnion_const]
        rw [hEq]
        exact sub24Seal_star_small_of_oneLip hRsub_lip (c := 1 / 1000) (c_out := 1 / 100)
          (by norm_num) (by norm_num) (by norm_num) hVS1_small (fun _ => hVB_small) (fun _ => hVS1_meet_VB)
      have hVy_meet_Sext : (V_y ∩ (V_S1 ∪ V_B)).Nonempty := by
        refine ⟨(s2bParBdry y).map extra05E_baseAttPt,
          hCy_sub_Vy ⟨extra05E_baseAttPt.1, (G.C y).disc.agrees_boundary extra05E_baseAttPt⟩,
          Or.inl (hS1_sub_V ?_)⟩
        rw [hl_eq]
        exact swFinalE1_parBdry_sub_stage1 (sep := sep) y ⟨extra05E_baseAttPt, rfl⟩
      have hUarm_small : HasControlDiameter r R_sub (V_y ∪ (V_S1 ∪ V_B)) :=
        extra05E_hasControlDiameter_union_weighted hRsub_lip (c₁ := 2 / 3) (c₂ := 1 / 100)
          (by norm_num) (by norm_num)
          (fun t => le_of_eq (extra05E_r1Whit_eq_twoThirds_chain3_body η_fill t))
          (fun _ => le_rfl) (by norm_num) hVy_small hSext_small hVy_meet_Sext
      have hUx_meet_Uarm : (U_x ∩ (V_y ∪ (V_S1 ∪ V_B))).Nonempty := by
        refine ⟨(G.C x.1).disc.core p.1,
          hCx_sub_Ux ((G.C x.1).disc.range_core_subset ⟨p.1, rfl⟩),
          Or.inl (hCy_sub_Vy ((G.C y).disc.range_core_subset ?_))⟩
        exact ⟨(Sel.partner x.1 p).2, (Sel.partner_hit x.1 p).symm⟩
      exact ⟨V_y ∪ (V_S1 ∪ V_B), hVy_open.union (hVS1_open.union hVB_open),
        hUarm_small, hUx_meet_Uarm, hCy_sub_Vy.trans subset_union_left,
        fun _ h => Or.inr (Or.inl (hS1_sub_V h)), fun _ h => Or.inr (Or.inr (hBl_sub_VB h))⟩
    choose U_arm hUarm_open hUarm_small hUarm_meet hUarm_Cy hUarm_S1 hUarm_Bl using hArm_ex
    refine ⟨U_x ∪ ⋃ p : Sel.P x.1, U_arm p,
      hUx_open.union (isOpen_iUnion hUarm_open),
      hasControlDiameter_star_union hUx_small hUarm_small hUarm_meet,
      hCx_sub_Ux.trans subset_union_left,
      fun p => (hUarm_Cy p).trans ((Set.subset_iUnion U_arm p).trans subset_union_right),
      fun p => (hUarm_S1 p).trans ((Set.subset_iUnion U_arm p).trans subset_union_right),
      fun p => (hUarm_Bl p).trans ((Set.subset_iUnion U_arm p).trans subset_union_right)⟩
  choose N_br hN_open hN_small hN_Cx hN_Cy hN_S1 hN_Bl using hEach
  exact ⟨N_br, hN_open, hN_small,
    swFinalE1_field42_hD_N_of_cornerCover (R := R) g slot hSlot_branch N_br hN_Bl,
    hN_Cx, hN_Cy, hN_S1, hN_Bl⟩

end GroupE1

#print axioms swFinalE1_donorUnions_closed_and_clear
#print axioms swFinalE1_field38_hD_disj_allBase_of_unionClear
#print axioms swFinalE1_field38_diffeo_preserves_thinDonorClear
#print axioms swFinalE1_field38_hD_disj_allBase_upgrade_of_puncCore_and_collars
#print axioms swFinalE1_field42_hD_N_of_cornerCover
#print axioms swFinalE1_canonical_branchRooms_hN_and_field42_hD_N

end Poincare4DModern.Core
