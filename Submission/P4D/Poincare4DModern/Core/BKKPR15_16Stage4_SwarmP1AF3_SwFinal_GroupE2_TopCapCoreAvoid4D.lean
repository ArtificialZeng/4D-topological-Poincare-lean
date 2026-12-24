/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_01_RoomDisjointnessEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkB_02_CheckAndClose02Z2Shortcut4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Supply Ledger Group E2 — Top-Cap Open-Core Avoidance (`#39–#41`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupE2_TopCapCoreAvoid4D`)

Compact (`≤ 22 KB`), kernel-verified Group E2 module closing verbatim `Sub24_08F3` / `SwFinal_00`
ledger fields **`#39` (`hTop_core_base`)**, **`#40` (`hTop_core_in`)**, and **`#41` (`hTop_core_out`)**
directly on `SwV3BSub32Canonical04AGood` + `Sub24_08F2` (own top-cap puncture-box clearance) and
`SwFinal_01` (`swFinalTopAll`, `swFinalTopOpenCore`, `swFinalBasePunc`):

1. **`swFinalE2_topAll_master_clearances`**:
   Unconditionally proves `TopAll := swFinalTopAll CA_ext CB_ext` is closed and disjoint from:
   `swM1Donor_staticObs Qv S1`, every `(S1.T k).stage.toThickened.thickening`, every retained base
   `S1.B.swarmRetainedBase S1.ρ k`, every Stage-1 torus `(S1.t k).torusMap j '' modelPuncturedTorus4D`,
   every parallel-branch boundary `range (extra05E_sub25_parBdry x).map`, every original cap core
   `range (G.C x).disc.core`, every donor puncture box `sub24_08F2_donorPuncBox ((R j.1).torus j.2)`
   (combining `Sub24_08F2` Gap 3 for `i = j` and `h04A.hDon` for `i ≠ j`), every donor pole
   `((R j.1).torus j.2).torusMap (torusChordMap 0)`, and every thin chord box `d ∈ [0, 1]`.
2. **`swFinalE2_collar_clear_closed_of_bdy_clear`** &
   **`swFinalE2_thin_cap_clear_closed_preserve_keep`** & **`swFinalE2_thin_genericCap_clear_topAll`**:
   Compactness collar extraction + `SwP1LinkB_02` fiberwise normal thinning upgrading 2D core +
   prescribed `P_keep` avoidance into full closed-handle `TopAll`-avoidance while preserving `core`,
   `P_keep`, outer collar, fiberwise containment, and `InjOn extMap`.
3. **`swFinalE2_puncturedBase_upgrade_hTop_core_base`** (**Ledger Field `#39`**):
   Upgrades any Group-A punctured base family `C_raw` whose punctured 2D core avoids `TopAll` (with
   `TopAll`-clear incoming tubes `A_in` matching `hRim_in`) into `C` preserving `#9 hC_inj`,
   `#10 hC_punc_lower`, `#11 hZeroWall`, `#17 hRim_in`, and `BasePunc C ⊆ BasePunc C_raw` verbatim,
   while unconditionally discharging `∀ x, Disjoint (swFinalBasePunc C u δ x) TopAll` and **`#39 hTop_core_base`**.
4. **`swFinalE2_hTop_core_in_of_split`** (**Ledger Field `#40`**):
   Discharges `∀ j, Disjoint ((A_in j).F '' cdx25B_annulus) TopAll` and **`#40 hTop_core_in`** from
   `TopAll`-clear split incoming tubes (`S_bend ∪ V_seam ∪ S_wire`, matching `SwMultiGlue_05` + `SwP1Wire_03`).
5. **`swFinalE2_hTop_core_out_of_poleRoom_and_puncBox`** &
   **`swFinalE2_hTop_core_out_of_swPosGenus04B_decomp`** (**Ledger Field `#41`**):
   Discharges `∀ j, Disjoint ((A_out j).F '' cdx25B_annulus) TopAll` and **`#41 hTop_core_out`**
   from `TopAll`-clear pole rooms `U_pole j` + `sub24_08F2_donorPuncBox` (matching `SwPosGenus_04B` /
   `SwP1MidJ_02D` verbatim!).
6. **`swFinalE2_close_fields_39_40_41`**:
   Single combined Group E2 export discharging **`#39`**, **`#40`**, and **`#41`** simultaneously.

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

/-! ## Section 1: Pure Manifold Compactness Collar & Fiberwise Thinning Helpers -/

section CapThinHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swFinalE2_scale4_inj {ρ : Euc 2 → ℝ} (hρ_pos : ∀ u, 0 < ρ u) :
    Function.Injective (swP1LinkB02Scale4 ρ) := by
  intro z₁ z₂ hEq
  have hfst : euc4FstCLM z₁ = euc4FstCLM z₂ := by
    have h := congrArg euc4FstCLM hEq
    simpa [swP1LinkB02Scale4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h
  have hsnd : ρ (euc4FstCLM z₁) • euc4SndCLM z₁ = ρ (euc4FstCLM z₂) • euc4SndCLM z₂ := by
    have h := congrArg euc4SndCLM hEq
    simpa [swP1LinkB02Scale4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h
  rw [hfst] at hsnd
  have hsnd' : euc4SndCLM z₁ = euc4SndCLM z₂ :=
    smul_right_injective (Euc 2) (hρ_pos _).ne' hsnd
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
  congr 1
  exact Prod.ext hfst hsnd'

/-- Any `SmoothCap4D b` whose boundary framing `b.map` avoids a closed set `Z` automatically has an
outer collar `{p : StandardHandle | r_top ≤ ‖(p.1 : Euc 2)‖}` (`r_lo < r_top < 1`) disjoint from `Z`. -/
theorem swFinalE2_collar_clear_closed_of_bdy_clear
    {L : Set M} {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {Z : Set M} (hZ : IsClosed Z) (hBdy : Disjoint (Set.range b.map) Z)
    {r_lo : ℝ} (hrlo : r_lo < 1) :
    ∃ r_top : ℝ, r_lo < r_top ∧ r_top < 1 ∧
      ∀ p : StandardHandle, r_top ≤ ‖(p.1 : Euc 2)‖ → C.disc.framing p ∉ Z := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let K_bad : Set StandardHandle := C.disc.framing ⁻¹' Z
  have hK_cl : IsClosed K_bad := hZ.preimage C.disc.framing.continuous
  have hK_lt1 : ∀ p ∈ K_bad, ‖(p.1 : Euc 2)‖ < 1 := fun p hp => by
    by_contra hge
    have h1 : ‖(p.1 : Euc 2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hge)
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
    exact Set.disjoint_left.mp hBdy ⟨q, (C.disc.agrees_boundary q).symm⟩ hp
  by_cases hne : K_bad.Nonempty
  · have hcont : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_fst).norm
    obtain ⟨p_max, hp_mem, hp_max⟩ := hK_cl.isCompact.exists_isMaxOn hne hcont.continuousOn
    have hlt1 : ‖(p_max.1 : Euc 2)‖ < 1 := hK_lt1 p_max hp_mem
    let r_top : ℝ := (max r_lo ‖(p_max.1 : Euc 2)‖ + 1) / 2
    have hmax_lt1 : max r_lo ‖(p_max.1 : Euc 2)‖ < 1 := max_lt hrlo hlt1
    refine ⟨r_top, by dsimp only [r_top]; linarith [le_max_left r_lo ‖(p_max.1 : Euc 2)‖],
      by dsimp only [r_top]; linarith, fun p hp hZp => ?_⟩
    have hle : ‖(p.1 : Euc 2)‖ ≤ ‖(p_max.1 : Euc 2)‖ := hp_max hZp
    dsimp only [r_top] at hp
    linarith [le_max_right r_lo ‖(p_max.1 : Euc 2)‖]
  · refine ⟨(r_lo + 1) / 2, by linarith, by linarith, fun p _ hZp => hne ⟨p, hZp⟩⟩

/-- **Fiberwise Normal-Thinning Gate Preserving `core`, `P_keep`, Outer Collar, and `InjOn extMap`**:
Upgrades 2D core avoidance on closed `E` + full-fiber avoidance on closed `P_keep ∩ E` + boundary
avoidance (`range b.map`) against any closed `Z` into full closed-handle avoidance on `E` (including
`‖p.1.1‖ = 1`), preserving `core`, `P_keep`, outer collar `r_top ≤ ‖p.1.1‖`, fiberwise containment,
and `Set.InjOn extMap` on every `S`-restricted handle subset! -/
theorem swFinalE2_thin_cap_clear_closed_preserve_keep
    {L : Set M} {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {Z : Set M} (hZ : IsClosed Z) (hBdy : Disjoint (Set.range b.map) Z)
    {E P_keep : Set (Euc 2)} (hE : IsClosed E) (hPkeep : IsClosed P_keep)
    {r_lo : ℝ} (hrlo : r_lo < 1)
    (hcore : ∀ u : ClosedD2, u.1 ∈ E → C.disc.core u ∉ Z)
    (hkeep : ∀ p : StandardHandle, p.1.1 ∈ P_keep → p.1.1 ∈ E → C.disc.framing p ∉ Z) :
    ∃ (C' : SmoothCap4D b) (σ : Euc 2 → ℝ) (r_top : ℝ),
      r_lo < r_top ∧ r_top < 1 ∧
      ContDiff ℝ ∞ σ ∧ (∀ u, 0 < σ u ∧ σ u ≤ 1) ∧
      (∀ u, u ∈ P_keep ∨ r_top ≤ ‖u‖ → σ u = 1) ∧
      (∀ z, C'.disc.extMap z = C.disc.extMap (swP1LinkB02Scale4 σ z)) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ p : StandardHandle, p.1.1 ∈ P_keep ∨ r_top ≤ ‖p.1.1‖ → C'.disc.framing p = C.disc.framing p) ∧
      (∀ p : StandardHandle, ∃ v' : ClosedD2, C'.disc.framing p = C.disc.framing (p.1, v')) ∧
      (∀ S : Set (Euc 2),
        Set.InjOn C.disc.extMap (handleToEuc4 '' {p : StandardHandle | (p.1 : Euc 2) ∈ S}) →
        Set.InjOn C'.disc.extMap (handleToEuc4 '' {p : StandardHandle | (p.1 : Euc 2) ∈ S})) ∧
      Disjoint (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ E}) Z := by
  obtain ⟨r_top, hrlo_lt, hrtop1, hcol⟩ :=
    swFinalE2_collar_clear_closed_of_bdy_clear C hZ hBdy hrlo
  obtain ⟨C', σ, hσ_cd, hσ_bd, hσ_fix, hext, hcore', hframe', _, hclear⟩ :=
    swP1LinkB02_selective_exterior_same_native_collar_gen C hZ hE hPkeep hrtop1
      (fun u hu _ => hcore u hu) (fun p hp he _ => hkeep p hp he) (fun p hlo _ => hcol p hlo)
  have hfib : ∀ p : StandardHandle, ∃ v' : ClosedD2, C'.disc.framing p = C.disc.framing (p.1, v') := fun p => by
    let v' : ClosedD2 := ⟨σ p.1.1 • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hσ_bd p.1.1).1.le]
      nlinarith [(hσ_bd p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩
    refine ⟨v', ?_⟩
    rw [← C'.disc.extMap_eq, hext, ← C.disc.extMap_eq]
    congr 1
    simp [swP1LinkB02Scale4, handleToEuc4, v', euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hinj : ∀ S : Set (Euc 2),
      Set.InjOn C.disc.extMap (handleToEuc4 '' {p : StandardHandle | (p.1 : Euc 2) ∈ S}) →
      Set.InjOn C'.disc.extMap (handleToEuc4 '' {p : StandardHandle | (p.1 : Euc 2) ∈ S}) := by
    intro S hS
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    have hSmap : ∀ p : StandardHandle, (p.1 : Euc 2) ∈ S →
        swP1LinkB02Scale4 σ (handleToEuc4 p) ∈
          handleToEuc4 '' {q : StandardHandle | (q.1 : Euc 2) ∈ S} := fun p hp => by
      let q : StandardHandle := (p.1, ⟨σ p.1.1 • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hσ_bd p.1.1).1.le]
        nlinarith [(hσ_bd p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
      refine ⟨q, hp, ?_⟩
      simp [swP1LinkB02Scale4, handleToEuc4, q, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hext, hext] at hEq
    exact swFinalE2_scale4_inj (fun u => (hσ_bd u).1) (hS (hSmap p₁ hp₁) (hSmap p₂ hp₂) hEq)
  have hdisj : Disjoint (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ E}) Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hpE, rfl⟩ hZp
    by_cases hlt : ‖(p.1 : Euc 2)‖ < 1
    · rw [← C'.disc.extMap_eq] at hZp
      exact hclear p.1.1 hpE hlt p.2 hZp
    · have h1 : ‖(p.1 : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
      exact Set.disjoint_left.mp hBdy ⟨q, (C'.disc.agrees_boundary q).symm⟩ hZp
  exact ⟨C', σ, r_top, hrlo_lt, hrtop1, hσ_cd, hσ_bd, hσ_fix, hext, hcore', hframe', hfib, hinj, hdisj⟩

end CapThinHelpers

/-! ## Section 2: Master Canonical `TopAll` Clearances & Ledger Fields `#39–#41` -/

section GroupE2TopCapAvoid

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Master Canonical `TopAll` Clearances (`swFinalE2_topAll_master_clearances`)**:
Unconditionally extracts every closedness and disjointness fact about `TopAll := swFinalTopAll CA_ext CB_ext`
from `SwV3BSub32Canonical04AGood` + `Sub24_08F2`'s own-puncture-box clearance (`hTop_punc`):
all Stage-1 thickenings, retained bases, Stage-1 tori, parallel-branch boundaries, original generic
cap cores, ALL donor puncture boxes `sub24_08F2_donorPuncBox`, all donor poles, and all `d ∈ [0, 1]`
thin chord boxes simultaneously! -/
theorem swFinalE2_topAll_master_clearances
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
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (hTop_punc : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint (Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing)
        (sub24_08F2_donorPuncBox ((R i.1).torus i.2))) :
    let TopAll := swFinalTopAll CA_ext CB_ext
    IsClosed TopAll ∧
    Disjoint TopAll (swM1Donor_staticObs Qv S1 ∪ ⋃ x, Set.range (G.C x).disc.core) ∧
    (∀ k : Qv.Q.S.κ, Disjoint TopAll (S1.T k).stage.toThickened.thickening) ∧
    (∀ k : Qv.Q.S.κ, Disjoint TopAll (S1.B.swarmRetainedBase S1.ρ k)) ∧
    (∀ k : Qv.Q.S.κ, ∀ j : Fin (S1.C k).g,
      Disjoint TopAll ((S1.t k).torusMap j '' modelPuncturedTorus4D)) ∧
    (∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint TopAll (Set.range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq) x).map)) ∧
    (∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint TopAll (Set.range (G.C x).disc.core)) ∧
    (∀ j : Bool × S2BPuncIdx Sel, Disjoint TopAll (sub24_08F2_donorPuncBox ((R j.1).torus j.2))) ∧
    (∀ j : Bool × S2BPuncIdx Sel, ((R j.1).torus j.2).torusMap (torusChordMap 0) ∉ TopAll) ∧
    (∀ (j : Bool × S2BPuncIdx Sel) {d : ℝ}, 0 ≤ d → d ≤ 1 →
      Disjoint TopAll ((((R j.1).torus j.2).torusMap ∘ torusNormalScale d ∘ torusChordMap) ''
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  intro TopAll
  obtain ⟨hTop_cl, hTop_statCore⟩ := swV3BSub32_04B_topAll_isClosed_and_clear h04A
  obtain ⟨hTop_S1, _, _, _⟩ :=
    swV3BSub32_04B_staticObs_unpack S1 (hTop_statCore.mono_right Set.subset_union_left)
  have hTop_puncAll : ∀ j : Bool × S2BPuncIdx Sel,
      Disjoint TopAll (sub24_08F2_donorPuncBox ((R j.1).torus j.2)) := fun j =>
    Set.disjoint_iUnion_left.mpr fun i => by
      by_cases hji : j = i
      · subst hji; exact hTop_punc j
      · exact ((h04A.hDon i).2.2.2.2.2.2.2.2.2.2 j hji).mono_right
          (sub24_08F2_donorPuncBox_subset_full ((R j.1).torus j.2))
  refine ⟨hTop_cl, hTop_statCore, hTop_S1,
    fun k => (hTop_S1 k).mono_right (by rw [S1.stage1_thickening_eq]; exact Set.subset_union_left),
    fun k j => (hTop_S1 k).mono_right (fun _ hy => S1.stage1_thickening_eq k ▸ Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)),
    fun x => (hTop_S1 x.1).mono_right (by
      rcases x with ⟨k, ⟨j | j, _⟩⟩
      · exact (S1.T k).stage.toThickened.basisA_subset j
      · exact (S1.T k).stage.toThickened.basisB_subset j),
    fun x => hTop_statCore.mono_right
      ((Set.subset_iUnion (fun y => Set.range (G.C y).disc.core) x).trans Set.subset_union_right),
    hTop_puncAll, fun j hmem => ?_,
    fun j d hd0 hd1 => (hTop_puncAll j).mono_right
      (sub24_08F2_thinChordBox_subset_donorPuncBox ((R j.1).torus j.2) hd0 hd1)⟩
  have h01 : (euc4ToEuc2Prod (0 : Euc4)).1 = 0 := by ext k; fin_cases k <;> rfl
  have h02 : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by ext k; fin_cases k <;> rfl
  exact Set.disjoint_left.mp (hTop_puncAll j) hmem
    ⟨0, ⟨by rw [h01, norm_zero]; norm_num, by rw [h02, norm_zero]; norm_num⟩, rfl⟩

/-- **Pre-Group-A Generic Cap `TopAll`-Thinning (`swFinalE2_thin_genericCap_clear_topAll`)**:
Normal-thins `(G.C x)` into `C₀ : SmoothCap4D (extra05E_sub25_parBdry x)` preserving `core` verbatim,
preserving the outer collar `r_top ≤ ‖p.1.1‖`, staying fiberwise inside `(G.C x)`, and satisfying
`Disjoint (Set.range C₀.disc.framing) (swFinalTopAll CA_ext CB_ext)`! -/
theorem swFinalE2_thin_genericCap_clear_topAll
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
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) {r_lo : ℝ} (hrlo : r_lo < 1) :
    ∃ (C₀ : SmoothCap4D (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq) x)) (r_top : ℝ),
      r_lo < r_top ∧ r_top < 1 ∧
      (∀ u : ClosedD2, C₀.disc.core u = (G.C x).disc.core u) ∧
      (∀ p : StandardHandle, r_top ≤ ‖p.1.1‖ → C₀.disc.framing p = (G.C x).disc.framing p) ∧
      (∀ p : StandardHandle, ∃ v' : ClosedD2, C₀.disc.framing p = (G.C x).disc.framing (p.1, v')) ∧
      Disjoint (Set.range C₀.disc.framing) (swFinalTopAll CA_ext CB_ext) := by
  obtain ⟨hTop_cl, hTop_statCore⟩ := swV3BSub32_04B_topAll_isClosed_and_clear h04A
  obtain ⟨hTop_S1, _, _, _⟩ :=
    swV3BSub32_04B_staticObs_unpack S1 (hTop_statCore.mono_right Set.subset_union_left)
  have hBdy : Disjoint (Set.range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq) x).map)
      (swFinalTopAll CA_ext CB_ext) :=
    ((hTop_S1 x.1).mono_right (by
      rcases x with ⟨k, ⟨j | j, _⟩⟩
      · exact (S1.T k).stage.toThickened.basisA_subset j
      · exact (S1.T k).stage.toThickened.basisB_subset j)).symm
  have hCore : Disjoint (Set.range (G.C x).disc.core) (swFinalTopAll CA_ext CB_ext) :=
    (hTop_statCore.mono_right
      ((Set.subset_iUnion (fun y => Set.range (G.C y).disc.core) x).trans Set.subset_union_right)).symm
  obtain ⟨C₀, _, r_top, hrlo_lt, hrtop1, _, _, _, _, hcore', hframe', hfib, _, hdisj⟩ :=
    swFinalE2_thin_cap_clear_closed_preserve_keep (G.C x) hTop_cl hBdy isClosed_univ isClosed_empty hrlo
      (fun u _ => Set.disjoint_left.mp hCore ⟨u, rfl⟩) (fun _ hp _ => False.elim hp)
  refine ⟨C₀, r_top, hrlo_lt, hrtop1, hcore', fun p hp => hframe' p (Or.inr hp), hfib, ?_⟩
  simpa [Set.image_univ] using hdisj

/-- **Direct Ledger Field `#39` (`hTop_core_base`) Upgrade (`swFinalE2_puncturedBase_upgrade_hTop_core_base`)**:
For any Group-A punctured base family `C_raw` whose punctured 2D cores avoid `TopAll` and whose
puncture rims match `TopAll`-clear incoming tubes `A_in` (`hRim_in`), produces normal-thinned `C`
preserving `BasePunc C ⊆ BasePunc C_raw`, `core`, `#9 hC_inj`, `#10 hC_punc_lower`, `#11 hZeroWall`,
and `#17 hRim_in` verbatim while unconditionally closing `∀ x, Disjoint (swFinalBasePunc C u δ x) TopAll`
and verbatim **`#39 hTop_core_base`**! -/
theorem swFinalE2_puncturedBase_upgrade_hTop_core_base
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
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (C_raw : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ}
    {R_src : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℝ}
    (hRsrc1 : ∀ x, R_src x < 1)
    {u : ∀ x, Fin (g x) → Euc 2} {δ : ∀ x, Fin (g x) → ℝ} (hδ0 : ∀ x j, 0 < δ x j)
    {slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel}
    {A_in : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hRim_in : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A_in (slot x j)).F (handleToEuc4 q.1) =
        (C_raw x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hCore_top : ∀ x (u' : ClosedD2), (∀ l : Fin (g x), δ x l ≤ ‖(u' : Euc 2) - u x l‖) →
      (C_raw x).disc.core u' ∉ swFinalTopAll CA_ext CB_ext)
    (hIn_top : ∀ j : Bool × S2BPuncIdx Sel,
      Disjoint ((A_in j).F '' cdx25B_annulus) (swFinalTopAll CA_ext CB_ext)) :
    ∃ C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1),
      (∀ x, swFinalBasePunc C u δ x ⊆ swFinalBasePunc C_raw u δ x) ∧
      (∀ x, (C x).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖} ⊆
        (C_raw x).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}) ∧
      (∀ x (u' : ClosedD2), (C x).disc.core u' = (C_raw x).disc.core u') ∧
      (∀ x (u' : Euc 2), ‖u'‖ < 1 → (∀ l : Fin (g x), δ x l ≤ ‖u' - u x l‖) →
        ∀ v : ClosedD2, ∃ v' : ClosedD2,
          (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) = (C_raw x).disc.extMap (euc2ProdToEuc4 (u', v'.1))) ∧
      (∀ x,
        Set.InjOn (C_raw x).disc.extMap
          (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}) →
        Set.InjOn (C x).disc.extMap
          (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖})) ∧
      (∀ x (j : Fin (g x)) (q : attachingRegion),
        (A_in (slot x j)).F (handleToEuc4 q.1) =
          (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ x, Disjoint (swFinalBasePunc C u δ x) (swFinalTopAll CA_ext CB_ext)) ∧
      (∀ (i : Bool × S2BPuncIdx Sel)
        (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
        Disjoint (swFinalTopOpenCore CA_ext CB_ext i) (swFinalBasePunc C u δ x)) := by
  classical
  obtain ⟨hTop_cl, hTop_statCore⟩ := swV3BSub32_04B_topAll_isClosed_and_clear h04A
  obtain ⟨hTop_S1, _, _, _⟩ :=
    swV3BSub32_04B_staticObs_unpack S1 (hTop_statCore.mono_right Set.subset_union_left)
  have hEach : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      ∃ C_x : SmoothCap4D (extra05E_sub25_parBdry x.1),
        (C_x.disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖} ⊆
          (C_raw x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}) ∧
        (C_x.disc.framing ''
            {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖} ⊆
          (C_raw x).disc.framing ''
            {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}) ∧
        (∀ u' : ClosedD2, C_x.disc.core u' = (C_raw x).disc.core u') ∧
        (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ l : Fin (g x), δ x l ≤ ‖u' - u x l‖) →
          ∀ v : ClosedD2, ∃ v' : ClosedD2,
            C_x.disc.extMap (euc2ProdToEuc4 (u', v.1)) = (C_raw x).disc.extMap (euc2ProdToEuc4 (u', v'.1))) ∧
        (Set.InjOn (C_raw x).disc.extMap
            (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}) →
          Set.InjOn C_x.disc.extMap
            (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖})) ∧
        (∀ (j : Fin (g x)) (q : attachingRegion),
          (A_in (slot x j)).F (handleToEuc4 q.1) =
            C_x.disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
        Disjoint (C_x.disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖})
          (swFinalTopAll CA_ext CB_ext) := fun x => by
    let E_x : Set (Euc 2) := {u' : Euc 2 | ∀ l : Fin (g x), δ x l ≤ ‖u' - u x l‖}
    let P_x : Set (Euc 2) := ⋃ j : Fin (g x), Metric.sphere (u x j) (δ x j)
    have hEx_cl : IsClosed E_x := by
      have hEq : E_x = ⋂ l : Fin (g x), {u' : Euc 2 | δ x l ≤ ‖u' - u x l‖} := by ext u'; simp [E_x]
      rw [hEq]
      exact isClosed_iInter fun l => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hPx_cl : IsClosed P_x := isClosed_iUnion_of_finite fun _ => Metric.isClosed_sphere
    have hBdy_x : Disjoint (Set.range (extra05E_sub25_parBdry x.1).map) (swFinalTopAll CA_ext CB_ext) :=
      ((hTop_S1 x.1.1).mono_right (by
        rcases x.1 with ⟨k, ⟨j | j, _⟩⟩
        · exact (S1.T k).stage.toThickened.basisA_subset j
        · exact (S1.T k).stage.toThickened.basisB_subset j)).symm
    have hKeep_x : ∀ p : StandardHandle, p.1.1 ∈ P_x → p.1.1 ∈ E_x →
        (C_raw x).disc.framing p ∉ swFinalTopAll CA_ext CB_ext := fun p hpP _ => by
      rcases Set.mem_iUnion.mp hpP with ⟨j, hj⟩
      have hdist : ‖(p.1 : Euc 2) - u x j‖ = δ x j := by simpa [Metric.mem_sphere, dist_eq_norm] using hj
      have hδpos : 0 < δ x j := hδ0 x j
      let θ : Euc 2 := (δ x j)⁻¹ • ((p.1 : Euc 2) - u x j)
      have hθ_norm : ‖θ‖ = 1 := by
        dsimp only [θ]
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hδpos.le, hdist, inv_mul_cancel₀ hδpos.ne']
      have hu_eq : u x j + δ x j • θ = (p.1 : Euc 2) := by
        dsimp only [θ]
        rw [smul_smul, mul_inv_cancel₀ hδpos.ne', one_smul, add_sub_cancel]
      let q : attachingRegion := ⟨(⟨θ, mem_closedBall_zero_iff.mpr hθ_norm.le⟩, p.2),
        mem_sphere_zero_iff_norm.mpr hθ_norm⟩
      have hFq : (C_raw x).disc.framing p = (A_in (slot x j)).F (handleToEuc4 q.1) := by
        rw [← (C_raw x).disc.extMap_eq p, hRim_in x j q]
        congr 1; simp [handleToEuc4, q, hu_eq]
      have hq_mem : handleToEuc4 q.1 ∈ cdx25B_annulus := by
        simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
      rw [hFq]
      exact Set.disjoint_left.mp (hIn_top (slot x j)) ⟨_, hq_mem, rfl⟩
    obtain ⟨C_x, σ, _, _, _, _, _, hσ_fix, hext, hcore', _, hfib, hinj, hdisj⟩ :=
      swFinalE2_thin_cap_clear_closed_preserve_keep (C_raw x) hTop_cl hBdy_x hEx_cl hPx_cl (hRsrc1 x)
        (fun u' hu' => hCore_top x u' hu') hKeep_x
    refine ⟨C_x, ?_, ?_, hcore', ?_, hinj E_x, ?_, hdisj⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨v', hv'⟩ := hfib p
      exact ⟨(p.1, v'), hp, hv'.symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨v', hv'⟩ := hfib p
      exact ⟨(p.1, v'), hp, hv'.symm⟩
    · intro u' hu' _ v
      let p : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr hu'.le⟩, v)
      obtain ⟨v', hv'⟩ := hfib p
      refine ⟨v', ?_⟩
      rw [← C_x.disc.extMap_eq p, ← (C_raw x).disc.extMap_eq (p.1, v')] at hv'
      exact hv'
    · intro j q
      rw [hRim_in x j q, hext]
      congr 1
      have hmemP : u x j + δ x j • q.1.1.1 ∈ P_x := by
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hδ0 x j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
      have hσ1 : σ (u x j + δ x j • q.1.1.1) = 1 := hσ_fix _ (Or.inl hmemP)
      simp [swP1LinkB02Scale4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hσ1]
  choose C hSub hOpenSub hCoreEq hWallFib hInjPres hRimPres hDisjTop using hEach
  exact ⟨C, hSub, hOpenSub, hCoreEq, hWallFib, hInjPres, hRimPres, hDisjTop,
    fun i x => swFinal_topOpenCore_disj_of_topAll (hDisjTop x) i⟩

/-- **Direct Ledger Field `#40` (`hTop_core_in`) Closer (`swFinalE2_hTop_core_in_of_split`)**:
Discharges both `∀ j, Disjoint ((A_in j).F '' cdx25B_annulus) TopAll` and verbatim **`#40 hTop_core_in`**
whenever each incoming tube splits inside `S_bend j ∪ V_seam j ∪ S_wire j` clear of `TopAll`
(e.g., `SwMultiGlue_05` bends + `TopAllᶜ`-clipped seam room + `SwP1Wire_03` canonical wire tubes!). -/
theorem swFinalE2_hTop_core_in_of_split
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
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
    (A_in : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (S_bend V_seam S_wire : Bool × S2BPuncIdx Sel → Set M)
    (hSub : ∀ j, (A_in j).F '' cdx25B_annulus ⊆ S_bend j ∪ V_seam j ∪ S_wire j)
    (hBend : ∀ j, Disjoint (S_bend j) (swFinalTopAll CA_ext CB_ext))
    (hSeam : ∀ j, Disjoint (V_seam j) (swFinalTopAll CA_ext CB_ext))
    (hWire : ∀ j, Disjoint (S_wire j) (swFinalTopAll CA_ext CB_ext)) :
    (∀ j : Bool × S2BPuncIdx Sel, Disjoint ((A_in j).F '' cdx25B_annulus) (swFinalTopAll CA_ext CB_ext)) ∧
    (∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_in j).F '' cdx25B_annulus)) := by
  have hAll : ∀ j, Disjoint ((A_in j).F '' cdx25B_annulus) (swFinalTopAll CA_ext CB_ext) := fun j =>
    (((hBend j).union_left (hSeam j)).union_left (hWire j)).mono_left (hSub j)
  exact ⟨hAll, fun i j => swFinal_topOpenCore_disj_of_topAll (hAll j) i⟩

/-- **Direct Ledger Field `#41` (`hTop_core_out`) Closer (`swFinalE2_hTop_core_out_of_poleRoom_and_puncBox`)**:
Uses `Sub24_08F2` Gap 3 + `h04A.hDon` (all `sub24_08F2_donorPuncBox` clear `TopAll` simultaneously!)
to discharge `∀ j, Disjoint ((A_out j).F '' cdx25B_annulus) TopAll` and verbatim **`#41 hTop_core_out`**
for ANY outgoing pole-to-donor tubes `A_out j` contained in `U_pole j ∪ sub24_08F2_donorPuncBox ((R j.1).torus j.2)`
with `TopAll`-clear pole rooms `U_pole j`! -/
theorem swFinalE2_hTop_core_out_of_poleRoom_and_puncBox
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
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (hTop_punc : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint (Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing)
        (sub24_08F2_donorPuncBox ((R i.1).torus i.2)))
    (A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (U_pole : Bool × S2BPuncIdx Sel → Set M)
    (hUpole_top : ∀ j, Disjoint (U_pole j) (swFinalTopAll CA_ext CB_ext))
    (hOut_sub : ∀ j, (A_out j).F '' cdx25B_annulus ⊆
      U_pole j ∪ sub24_08F2_donorPuncBox ((R j.1).torus j.2)) :
    (∀ j : Bool × S2BPuncIdx Sel, Disjoint ((A_out j).F '' cdx25B_annulus) (swFinalTopAll CA_ext CB_ext)) ∧
    (∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_out j).F '' cdx25B_annulus)) := by
  have hPuncAll := (swFinalE2_topAll_master_clearances h04A hTop_punc).2.2.2.2.2.2.2.1
  have hAll : ∀ j, Disjoint ((A_out j).F '' cdx25B_annulus) (swFinalTopAll CA_ext CB_ext) := fun j =>
    ((hUpole_top j).union_left (hPuncAll j).symm).mono_left (hOut_sub j)
  exact ⟨hAll, fun i j => swFinal_topOpenCore_disj_of_topAll (hAll j) i⟩

/-- **Verbatim `SwPosGenus_04B` / `SwP1MidJ_02D` Specialization for Ledger Field `#41`**:
Directly accepts `SwPosGenus_04B`'s exact pole-room + `d = 1/2` chord-collar decomposition
`U_pole j ∪ (H_don j) '' {r_1 j ≤ ‖fst z‖ ≤ 1/4 ∧ ‖snd z‖ ≤ 1}` and discharges **`#41 hTop_core_out`**! -/
theorem swFinalE2_hTop_core_out_of_swPosGenus04B_decomp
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
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (hTop_punc : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint (Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing)
        (sub24_08F2_donorPuncBox ((R i.1).torus i.2)))
    (A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (U_pole : Bool × S2BPuncIdx Sel → Set M) (r_1 : Bool × S2BPuncIdx Sel → ℝ)
    (hUpole_top : ∀ j, Disjoint (U_pole j) (swFinalTopAll CA_ext CB_ext))
    (hOut_sub : ∀ j, (A_out j).F '' cdx25B_annulus ⊆
      U_pole j ∪
        ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
          {z : Euc4 | r_1 j ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
            ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) :
    (∀ j : Bool × S2BPuncIdx Sel, Disjoint ((A_out j).F '' cdx25B_annulus) (swFinalTopAll CA_ext CB_ext)) ∧
    (∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_out j).F '' cdx25B_annulus)) := by
  refine swFinalE2_hTop_core_out_of_poleRoom_and_puncBox h04A hTop_punc A_out U_pole hUpole_top fun j => ?_
  refine (hOut_sub j).trans (Set.union_subset_union_right _ ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact sub24_08F2_thinChordBox_subset_donorPuncBox ((R j.1).torus j.2)
    (by norm_num) (by norm_num) ⟨z, ⟨hz.2.1, hz.2.2⟩, rfl⟩

/-- **Combined 1-Shot Group E2 Closer for Ledger Fields `#39`, `#40`, and `#41`**:
Simultaneously discharges all three Group E2 `SwFinalLedger` fields (`hTop_core_base`, `hTop_core_in`,
`hTop_core_out`) plus the corresponding `swFinalTopAll`-avoidance assertions for `SwFinal_01`! -/
theorem swFinalE2_close_fields_39_40_41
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
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (hTop_punc : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint (Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing)
        (sub24_08F2_donorPuncBox ((R i.1).torus i.2)))
    (C_raw : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ}
    {R_src : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℝ}
    (hRsrc1 : ∀ x, R_src x < 1)
    {u : ∀ x, Fin (g x) → Euc 2} {δ : ∀ x, Fin (g x) → ℝ} (hδ0 : ∀ x j, 0 < δ x j)
    {slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel}
    (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hRim_in : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A_in (slot x j)).F (handleToEuc4 q.1) =
        (C_raw x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hCore_top : ∀ x (u' : ClosedD2), (∀ l : Fin (g x), δ x l ≤ ‖(u' : Euc 2) - u x l‖) →
      (C_raw x).disc.core u' ∉ swFinalTopAll CA_ext CB_ext)
    (S_bend V_seam S_wire U_pole : Bool × S2BPuncIdx Sel → Set M)
    (hIn_sub : ∀ j, (A_in j).F '' cdx25B_annulus ⊆ S_bend j ∪ V_seam j ∪ S_wire j)
    (hBend_top : ∀ j, Disjoint (S_bend j) (swFinalTopAll CA_ext CB_ext))
    (hSeam_top : ∀ j, Disjoint (V_seam j) (swFinalTopAll CA_ext CB_ext))
    (hWire_top : ∀ j, Disjoint (S_wire j) (swFinalTopAll CA_ext CB_ext))
    (hUpole_top : ∀ j, Disjoint (U_pole j) (swFinalTopAll CA_ext CB_ext))
    (hOut_sub : ∀ j, (A_out j).F '' cdx25B_annulus ⊆
      U_pole j ∪ sub24_08F2_donorPuncBox ((R j.1).torus j.2)) :
    ∃ C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1),
      (∀ x, swFinalBasePunc C u δ x ⊆ swFinalBasePunc C_raw u δ x) ∧
      (∀ x, (C x).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖} ⊆
        (C_raw x).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}) ∧
      (∀ x (u' : Euc 2), ‖u'‖ < 1 → (∀ l : Fin (g x), δ x l ≤ ‖u' - u x l‖) →
        ∀ v : ClosedD2, ∃ v' : ClosedD2,
          (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) = (C_raw x).disc.extMap (euc2ProdToEuc4 (u', v'.1))) ∧
      (∀ x,
        Set.InjOn (C_raw x).disc.extMap
          (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}) →
        Set.InjOn (C x).disc.extMap
          (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖})) ∧
      (∀ x (j : Fin (g x)) (q : attachingRegion),
        (A_in (slot x j)).F (handleToEuc4 q.1) =
          (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ x, Disjoint (swFinalBasePunc C u δ x) (swFinalTopAll CA_ext CB_ext)) ∧
      (∀ j, Disjoint ((A_in j).F '' cdx25B_annulus) (swFinalTopAll CA_ext CB_ext)) ∧
      (∀ j, Disjoint ((A_out j).F '' cdx25B_annulus) (swFinalTopAll CA_ext CB_ext)) ∧
      (∀ (i : Bool × S2BPuncIdx Sel)
        (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
        Disjoint (swFinalTopOpenCore CA_ext CB_ext i) (swFinalBasePunc C u δ x)) ∧
      (∀ i j : Bool × S2BPuncIdx Sel,
        Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_in j).F '' cdx25B_annulus)) ∧
      (∀ i j : Bool × S2BPuncIdx Sel,
        Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_out j).F '' cdx25B_annulus)) := by
  obtain ⟨hIn_all, hTop_in⟩ :=
    swFinalE2_hTop_core_in_of_split A_in S_bend V_seam S_wire hIn_sub hBend_top hSeam_top hWire_top
  obtain ⟨hOut_all, hTop_out⟩ :=
    swFinalE2_hTop_core_out_of_poleRoom_and_puncBox h04A hTop_punc A_out U_pole hUpole_top hOut_sub
  obtain ⟨C, hSub, hOpenSub, _, hWallFib, hInjPres, hRimPres, hBase_all, hTop_base⟩ :=
    swFinalE2_puncturedBase_upgrade_hTop_core_base h04A C_raw hRsrc1 hδ0 hRim_in hCore_top hIn_all
  exact ⟨C, hSub, hOpenSub, hWallFib, hInjPres, hRimPres, hBase_all, hIn_all, hOut_all,
    hTop_base, hTop_in, hTop_out⟩

end GroupE2TopCapAvoid

#print axioms Poincare4DModern.Core.swFinalE2_collar_clear_closed_of_bdy_clear
#print axioms Poincare4DModern.Core.swFinalE2_thin_cap_clear_closed_preserve_keep
#print axioms Poincare4DModern.Core.swFinalE2_topAll_master_clearances
#print axioms Poincare4DModern.Core.swFinalE2_thin_genericCap_clear_topAll
#print axioms Poincare4DModern.Core.swFinalE2_puncturedBase_upgrade_hTop_core_base
#print axioms Poincare4DModern.Core.swFinalE2_hTop_core_in_of_split
#print axioms Poincare4DModern.Core.swFinalE2_hTop_core_out_of_poleRoom_and_puncBox
#print axioms Poincare4DModern.Core.swFinalE2_hTop_core_out_of_swPosGenus04B_decomp
#print axioms Poincare4DModern.Core.swFinalE2_close_fields_39_40_41

end Poincare4DModern.Core
