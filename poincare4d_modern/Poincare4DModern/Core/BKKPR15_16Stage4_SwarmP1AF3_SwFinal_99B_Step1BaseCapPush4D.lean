/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98B_V3BInteriorWallContract4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA6_SimultaneousABBaseRooms4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushB_4D

/-!
# Endgame Step 1: Dual-Gate `InstAPack` + Outer-Rim Strip-Clear Combiner (`SwFinal_99B_Step1BaseCapPush4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPush4D`)

Compact (`≤ 22 KB`), zero-`sorry`, `SwFinal_99B`-revision-independent Step 1 base-cap upgrade
combiner (importing `Step1BaseCapPushA_4D` and `Step1BaseCapPushB_4D`):
- **`swFinal99B_step1_baseCap_dualGate_to_instAPack_and_stripClear`**: runs the outer-rim
  `δ' = (1 + ε_p) * δ` strip-clear pass FIRST on `D x` (preserving core, `P_keep`, and native
  outer collar verbatim so `swFinalBasePunc D₁ u δ x` clears the entire exterior dock strip
  `3/8 < |w 1| < 5/8 ∧ 1 < ‖snd4 w‖ < 17/16`), then applies `SwFinal_GroupA0` dual-gate inside
  pairwise-disjoint `SwFinal_GroupA6` open rooms `V_base x ⊆ UbaseExact x`, delivering:
  - `SwFinal98BInstAPack` parameterized solely by `SwFinal98BV3BBaseWall`,
  - `∀ x, Disjoint (swFinalBasePunc C u δ x) Z_out_env` (`hBase_clear_Zout`),
  - verbatim `hRim_bend` preservation (`(C x).disc.extMap = (D x).disc.extMap` on all rims),
  - verbatim `hBase_dockStripClear`.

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

section DualGateStripClear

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

private lemma s1bp_isClosed_zeroCores (Sel : Extra05EPunctureSelection G) :
    IsClosed (swFinalZeroCores G Sel) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hLf : LocallyFinite (fun y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅} =>
      Set.range (G.C y.1).disc.core) :=
    (G.lf.comp_injective Subtype.val_injective).subset fun y => (G.C y.1).disc.range_core_subset
  exact hLf.isClosed_iUnion fun y => (isCompact_range (G.C y.1).disc.core.continuous).isClosed

private lemma s1bp_isOpen_UbaseExact
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra) (x : SwFinalGroupFPosIdx Sel) :
    IsOpen (swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_extra x) :=
  ((((((swFinalRoom01_N_br_props Sel R).1 x).inter
      (swBBPush06_actualParBranch_P1Obs_isClosed hFull sep x.1).isOpen_compl).inter
      (s1bp_isClosed_zeroCores Sel).isOpen_compl).inter
      (swV3BSub32_04B_topAll_isClosed_and_clear h04A).1.isOpen_compl).inter
      (swFinalE1_donorUnions_closed_and_clear h04A).2.1.isOpen_compl).inter hZ_cl.isOpen_compl

private lemma s1bp_baseGateCarrier_isClosed
    {Sel : Extra05EPunctureSelection G}
    (D : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ) (x : SwFinalGroupFPosIdx Sel) :
    IsClosed (swFinalInstA01_baseGateCarrier Sel D u δ ε_p x) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hp1 : Continuous (fun p : StandardHandle => (p.1 : Euc 2)) := continuous_subtype_val.comp continuous_fst
  have hA_cl : IsClosed {u' : ClosedD2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖} := by
    rw [show {u' : ClosedD2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖} =
        ⋂ j : Fin (swFinalGroupF_g Sel x), {u' : ClosedD2 | δ x j ≤ ‖u'.1 - u x j‖} by ext; simp]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
  have h1 : IsCompact ((D x).disc.core '' {u' : ClosedD2 |
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖) ∧ ‖u'.1‖ ≤ G.r_col x.1}) :=
    (hA_cl.inter (isClosed_le continuous_subtype_val.norm continuous_const)).isCompact.image (D x).disc.core.continuous
  have h2 : IsCompact (⋃ j : Fin (swFinalGroupF_g Sel x), (D x).disc.framing '' {p : StandardHandle |
      p.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) ∧
      (∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖p.1.1 - u x l‖) ∧ ‖p.1.1‖ ≤ G.r_col x.1}) :=
    isCompact_iUnion fun j => by
      have hB : IsClosed {p : StandardHandle | ∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖p.1.1 - u x l‖} := by
        rw [show {p : StandardHandle | ∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖p.1.1 - u x l‖} =
            ⋂ l : Fin (swFinalGroupF_g Sel x), {p : StandardHandle | δ x l ≤ ‖p.1.1 - u x l‖} by ext; simp]
        exact isClosed_iInter fun l => isClosed_le continuous_const (hp1.sub continuous_const).norm
      exact ((Metric.isClosed_closedBall.preimage hp1).inter (hB.inter (isClosed_le hp1.norm continuous_const))).isCompact.image
        (D x).disc.framing.continuous
  have h3 : IsCompact ((D x).disc.framing '' {p : StandardHandle | G.r_col x.1 ≤ ‖p.1.1‖}) :=
    (isClosed_le continuous_const hp1.norm).isCompact.image (D x).disc.framing.continuous
  exact ((h1.union h2).union h3).isClosed

/-- **Master Dual-Gate + Strip-Clear Combiner (`swFinal99B_step1_baseCap_dualGate_to_instAPack_and_stripClear`)**:
Upgrades any pushed cap family `D` via outer-rim `δ' = (1 + ε_p) * δ` strip-clear pass FIRST, then
pairwise-disjoint `SwFinal_GroupA6` open rooms + `SwFinal_GroupA0` dual-gate, delivering `C` closing
`SwFinal98BInstAPack` (given `SwFinal98BV3BBaseWall`), `hBase_clear_Zout`, verbatim `hRim_bend`
preservation, and verbatim `hBase_dockStripClear`. -/
theorem swFinal99B_step1_baseCap_dualGate_to_instAPack_and_stripClear
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env Z_strip_cl : Set M} (hZout_cl : IsClosed Z_out_env) (hZstrip_cl : IsClosed Z_strip_cl)
    (Φ_sub : S2BPuncIdx Sel → Euc4 → M)
    (hStrip_sub : ∀ p (w : Euc4), w ∈ swFinalGroupA4Usub → 3 / 8 < |w 1| → |w 1| < 5 / 8 →
      1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ < 17 / 16 → Φ_sub p w ∈ Z_strip_cl)
    (D : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2} {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hD_inj : ∀ x, Set.InjOn (D x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hD_col_fib : ∀ x (p : StandardHandle), G.r_col x.1 ≤ ‖p.1.1‖ →
      ∃ v' : ClosedD2, (D x).disc.framing p = (G.C x.1).disc.framing (p.1, v'))
    (hK_in_Ubase : ∀ x, swFinalInstA01_baseGateCarrier Sel D u δ ε_p x ⊆
      swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env x)
    (hK_pw : Pairwise (Disjoint on swFinalInstA01_baseGateCarrier Sel D u δ ε_p))
    (hCore_S1 : ∀ x (u' : ClosedD2), (∀ j, δ x j ≤ ‖u'.1 - u x j‖) → ‖u'.1‖ ≤ G.r_col x.1 →
      (D x).disc.core u' ∉ (S1.T x.1.1).stage.toThickened.thickening)
    (hKeep_S1 : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (p_h : StandardHandle),
      p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) →
      (∀ l, δ x l ≤ ‖p_h.1.1 - u x l‖) → ‖p_h.1.1‖ ≤ G.r_col x.1 →
      (D x).disc.framing p_h ∉ (S1.T x.1.1).stage.toThickened.thickening)
    (hKeep_not_strip : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (p_h : StandardHandle),
      p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) →
      δ x j ≤ ‖p_h.1.1 - u x j‖ →
      ∀ p (w : Euc4), w ∈ swFinalGroupA4Usub → 3 / 8 < |w 1| → |w 1| < 5 / 8 →
        1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ < 17 / 16 → (D x).disc.framing p_h ≠ Φ_sub p w)
    (hOuterRim_not_Zstrip : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (p_h : StandardHandle),
      ‖p_h.1.1 - u x j‖ = (1 + ε_p x j) * δ x j → (D x).disc.framing p_h ∉ Z_strip_cl)
    (hCore_far_not_Zstrip : ∀ x (u' : ClosedD2),
      (∀ j, (1 + ε_p x j) * δ x j ≤ ‖u'.1 - u x j‖) → ‖u'.1‖ ≤ G.r_col x.1 →
      (D x).disc.core u' ∉ Z_strip_cl)
    (hCol_not_Zstrip : ∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ →
      (D x).disc.framing p_h ∉ Z_strip_cl) :
    ∃ C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1),
      (∀ x (u' : ClosedD2), (C x).disc.core u' = (D x).disc.core u') ∧
      (∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ → (C x).disc.framing p_h = (D x).disc.framing p_h) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          (D x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ x, swFinalBasePunc C u δ x ⊆ swFinalBasePunc D u δ x) ∧
      (∀ x, Disjoint (swFinalBasePunc C u δ x) Z_out_env) ∧
      (∀ p x (w : Euc4), w ∈ swFinalGroupA4Usub → 3 / 8 < |w 1| → |w 1| < 5 / 8 →
        1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ < 17 / 16 → Φ_sub p w ∉ swFinalBasePunc C u δ x) ∧
      (SwFinal98BV3BBaseWall sep Sel C R_src u δ ε_p →
        SwFinal98BInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hEtaEx (x : SwFinalGroupFPosIdx Sel) (j : Fin (swFinalGroupF_g Sel x)) :
      ∃ η : ℝ, 0 < η ∧ ∀ p_h : StandardHandle,
        (1 + ε_p x j) * δ x j ≤ ‖p_h.1.1 - u x j‖ →
        ‖p_h.1.1 - u x j‖ ≤ (1 + ε_p x j) * δ x j + η →
        (D x).disc.framing p_h ∉ Z_strip_cl := by
    let U_open : Set StandardHandle := (D x).disc.framing ⁻¹' Z_strip_clᶜ
    have hD_cl : IsClosed U_openᶜ := (hZstrip_cl.isOpen_compl.preimage (D x).disc.framing.continuous).isClosed_compl
    by_cases hne : U_openᶜ.Nonempty
    · let f : StandardHandle → ℝ := fun p_h => |‖p_h.1.1 - u x j‖ - (1 + ε_p x j) * δ x j|
      have hf_cont : Continuous f :=
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.sub continuous_const).abs
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hD_cl.isCompact.exists_isMinOn hne hf_cont.continuousOn
      have hpos : 0 < f p₀ := abs_pos.mpr (sub_ne_zero.mpr fun heq => hp₀_mem (hOuterRim_not_Zstrip x j p₀ heq))
      refine ⟨f p₀ / 2, half_pos hpos, fun p_h hlo hhi hZ => ?_⟩
      have hle : f p₀ ≤ f p_h := hp₀_min fun h => h hZ
      have hfp : f p_h ≤ f p₀ / 2 := by dsimp only [f]; rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun p_h _ _ hZ => by have : p_h ∈ U_openᶜ := fun h => h hZ; rw [hne] at this; exact this⟩
  choose η hη0 hη_clear using hEtaEx
  have hPassStrip (x : SwFinalGroupFPosIdx Sel) :
      ∃ D₁ : SmoothCap4D (extra05E_sub25_parBdry x.1),
        (∀ u' : ClosedD2, D₁.disc.core u' = (D x).disc.core u') ∧
        (∀ p_h : StandardHandle,
          (∃ j, p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)) ∨ G.r_col x.1 ≤ ‖p_h.1.1‖ →
          D₁.disc.framing p_h = (D x).disc.framing p_h) ∧
        Set.InjOn D₁.disc.extMap
          (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) ∧
        D₁.disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} ⊆
          (D x).disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} ∧
        (∀ p (w : Euc4), w ∈ swFinalGroupA4Usub → 3 / 8 < |w 1| → |w 1| < 5 / 8 →
          1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ < 17 / 16 →
          Φ_sub p w ∉ D₁.disc.framing ''
            {q : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(q.1 : Euc 2) - u x j‖}) := by
    let E_far : Set (Euc 2) := {u' : Euc 2 | ∀ j : Fin (swFinalGroupF_g Sel x), (1 + ε_p x j) * δ x j ≤ ‖u' - u x j‖}
    let P_keep' : Set (Euc 2) := ⋃ j : Fin (swFinalGroupF_g Sel x),
      Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j + η x j)
    have hE_cl : IsClosed E_far := by
      rw [show E_far = ⋂ j, {u' : Euc 2 | (1 + ε_p x j) * δ x j ≤ ‖u' - u x j‖} by ext; simp [E_far]]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hP_cl : IsClosed P_keep' := isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
    obtain ⟨D₁, σ, _, hσ_bd, _, hD1_ext, hD1_core, hD1_fr, _, hD1_clear⟩ :=
      swP1LinkB02_selective_exterior_same_native_collar_gen (D x) hZstrip_cl hE_cl hP_cl (G.hr_col x.1).2
        (hCore_far_not_Zstrip x)
        (fun p_h hpP hpE _ => by
          rcases Set.mem_iUnion.mp hpP with ⟨j, hj⟩
          exact hη_clear x j p_h (hpE j) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hj))
        (fun p_h hlo _ => hCol_not_Zstrip x p_h hlo)
    have hScale_pt (p_h : StandardHandle) :
        ∃ v' : ClosedD2, v'.1 = σ p_h.1.1 • p_h.2.1 ∧ D₁.disc.framing p_h = (D x).disc.framing (p_h.1, v') := by
      have hv : ‖σ p_h.1.1 • p_h.2.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (hσ_bd p_h.1.1).1.le]
        exact (mul_le_of_le_one_right (hσ_bd p_h.1.1).1.le (mem_closedBall_zero_iff.mp p_h.2.2)).trans (hσ_bd p_h.1.1).2
      refine ⟨⟨σ p_h.1.1 • p_h.2.1, mem_closedBall_zero_iff.mpr hv⟩, rfl, ?_⟩
      rw [← D₁.disc.extMap_eq, hD1_ext, ← (D x).disc.extMap_eq]
      congr 1; unfold swP1LinkB02Scale4 handleToEuc4
      have hf : euc4FstCLM (euc2ProdToEuc4 (p_h.1.1, p_h.2.1)) = p_h.1.1 := by ext k; fin_cases k <;> rfl
      have hs : euc4SndCLM (euc2ProdToEuc4 (p_h.1.1, p_h.2.1)) = p_h.2.1 := by ext k; fin_cases k <;> rfl
      rw [hf, hs]
    refine ⟨D₁, hD1_core, fun p_h hp => hD1_fr p_h (hp.elim
        (fun ⟨j, hj⟩ => Or.inl (Set.mem_iUnion.mpr ⟨j, Metric.closedBall_subset_closedBall (by linarith [hη0 x j]) hj⟩))
        Or.inr), ?_, ?_, ?_⟩
    · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
      obtain ⟨v₁, hv₁, hF₁⟩ := hScale_pt p₁; obtain ⟨v₂, hv₂, hF₂⟩ := hScale_pt p₂
      rw [D₁.disc.extMap_eq, D₁.disc.extMap_eq, hF₁, hF₂, ← (D x).disc.extMap_eq, ← (D x).disc.extMap_eq] at hEq
      have hH := hD_inj x ⟨(p₁.1, v₁), hp₁, rfl⟩ ⟨(p₂.1, v₂), hp₂, rfl⟩ hEq
      have hp1_eq : p₁.1 = p₂.1 := Subtype.ext (by
        have := congrArg euc4FstCLM hH
        simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this)
      have hv_eq : σ p₁.1.1 • p₁.2.1 = σ p₂.1.1 • p₂.2.1 := by
        have := congrArg euc4SndCLM hH
        simpa [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hv₁, hv₂] using this
      rw [hp1_eq] at hv_eq
      have hp2_eq : p₁.2 = p₂.2 := Subtype.ext (smul_right_injective (Euc 2) (hσ_bd p₂.1.1).1.ne' hv_eq)
      simp [handleToEuc4, hp1_eq, hp2_eq]
    · rintro _ ⟨p_h, hp, rfl⟩; obtain ⟨v', _, hF⟩ := hScale_pt p_h; exact ⟨(p_h.1, v'), hp, hF.symm⟩
    · rintro p w hwU hw1lo hw1hi hsndlo hsndhi ⟨q, hq, hEq⟩
      by_cases hK : ∃ j, q.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)
      · obtain ⟨j, hj⟩ := hK
        rw [hD1_fr q (Or.inl (Set.mem_iUnion.mpr ⟨j, Metric.closedBall_subset_closedBall (by linarith [hη0 x j]) hj⟩))] at hEq
        exact hKeep_not_strip x j q hj (hq j) p w hwU hw1lo hw1hi hsndlo hsndhi hEq
      · push Not at hK
        have hE : q.1.1 ∈ E_far := fun j => le_of_not_gt fun hlt =>
          hK j (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le))
        have hZ : Φ_sub p w ∈ Z_strip_cl := hStrip_sub p w hwU hw1lo hw1hi hsndlo hsndhi
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp q.1.2) with hlt1 | heq1
        · rw [← D₁.disc.extMap_eq] at hEq; exact hD1_clear q.1.1 hE hlt1 q.2 (hEq ▸ hZ)
        · have hrc : G.r_col x.1 ≤ ‖q.1.1‖ := by linarith [(G.hr_col x.1).2, heq1]
          rw [hD1_fr q (Or.inr hrc)] at hEq; exact hCol_not_Zstrip x q hrc (hEq ▸ hZ)
  choose D₁ hD1_core hD1_keepCol hD1_inj hD1_subD hD1_notStrip using hPassStrip
  let K_b := swFinalInstA01_baseGateCarrier Sel D u δ ε_p
  have hK_lf : LocallyFinite K_b :=
    (swFinalRoom01_N_br_lf Sel R).subset fun x _ h => (hK_in_Ubase x h).1.1.1.1.1
  obtain ⟨V_base, hV_open, hK_V, hV_U, hV_pw, _⟩ :=
    swFinal_exists_pairwiseDisjoint_lf_openRooms K_b
      (swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env)
      (s1bp_baseGateCarrier_isClosed D u δ ε_p) hK_pw hK_lf
      (s1bp_isOpen_UbaseExact hFull h04A hZout_cl) hK_in_Ubase
  have hPass2 (x : SwFinalGroupFPosIdx Sel) :=
    swFinalGroupA0_dualGate_closedAndOpen_puncturedBase_upgrade (D₁ x)
      (hV_open x).isClosed_compl (S1.T x.1.1).stage.toThickened.isCompact_thickening.isClosed
      (u x) (δ x) (ε_p x) (hCollar.hδ0 x) (hCollar.hε0 x) (G.hr_col x.1).2
      (fun u' hu hr hnot => hnot (by rw [hD1_core x]; exact hK_V x (Or.inl (Or.inl ⟨u', ⟨hu, hr⟩, rfl⟩))))
      (fun j p hp hE hr hnot => hnot (by
        rw [hD1_keepCol x p (Or.inl ⟨j, hp⟩)]
        exact hK_V x (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, p, ⟨hp, hE, hr⟩, rfl⟩)))))
      (fun p hr hnot => hnot (by rw [hD1_keepCol x p (Or.inr hr)]; exact hK_V x (Or.inr ⟨p, hr, rfl⟩)))
      (fun u' hu hr => by rw [hD1_core x]; exact hCore_S1 x u' hu hr)
      (fun j p hp hE hr => by rw [hD1_keepCol x p (Or.inl ⟨j, hp⟩)]; exact hKeep_S1 x j p hp hE hr)
      (fun p hlo hlt => by
        rw [hD1_keepCol x p (Or.inr hlo)]
        obtain ⟨v', hv'⟩ := hD_col_fib x p hlo; rw [hv']
        exact swFinalGroupA5_nativeCollar_clear_ownStage1 hFull h04A x.1 (p.1, v') hlo hlt)
      (hD1_inj x)
  choose C hC_core hC_col hC_rim hC_inj hC_subCl _ hC_disjV hC_disjS1 _ using hPass2
  have hC_subV (x : SwFinalGroupFPosIdx Sel) : swFinalBasePunc C u δ x ⊆ V_base x := fun z hz =>
    by_contra fun hnot => Set.disjoint_left.mp (hC_disjV x) hz hnot
  have hRim_eq (x : SwFinalGroupFPosIdx Sel) (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion) :
      (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
        (D x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) := by
    rw [hC_rim x j q]
    have hu_in : u x j + δ x j • q.1.1.1 ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have htri := norm_add_le (u x j) (δ x j • q.1.1.1)
      rw [norm_smul, Real.norm_of_nonneg (hCollar.hδ0 x j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one] at htri
      nlinarith [hCollar.hu_col_in x j, hCollar.hRsrc1 x, hCollar.hδ0 x j, hCollar.hε0 x j]
    let pH : StandardHandle := (⟨u x j + δ x j • q.1.1.1, hu_in⟩, q.1.2)
    change (D₁ x).disc.extMap (handleToEuc4 pH) = (D x).disc.extMap (handleToEuc4 pH)
    rw [(D₁ x).disc.extMap_eq, (D x).disc.extMap_eq]
    refine hD1_keepCol x pH (Or.inl ⟨j, Metric.mem_closedBall.mpr ?_⟩)
    rw [dist_eq_norm]; change ‖u x j + δ x j • q.1.1.1 - u x j‖ ≤ _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hCollar.hδ0 x j).le,
      mem_sphere_zero_iff_norm.mp q.2, mul_one]
    nlinarith [hCollar.hδ0 x j, hCollar.hε0 x j]
  refine ⟨C, fun x u' => (hC_core x u').trans (hD1_core x u'),
    fun x p_h hlo => (hC_col x p_h hlo).trans (hD1_keepCol x p_h (Or.inr hlo)),
    hRim_eq, fun x => (hC_subCl x).trans (hD1_subD x),
    fun x => Set.disjoint_left.mpr fun _ hm => (hV_U x (hC_subV x hm)).2,
    fun p x w hwU hw1lo hw1hi hsndlo hsndhi hm =>
      hD1_notStrip x p w hwU hw1lo hw1hi hsndlo hsndhi (hC_subCl x hm),
    fun hWall => (swFinalGroupA6_instAPack_of_baseRoom_decomp hFull h04A hZout_cl hCollar hC_inj hC_disjS1 hWall
      (fun x y hxy => (hV_pw hxy).mono (hC_subV x) (hC_subV y))
      (fun x m hm => Or.inl (hV_U x (hC_subV x hm)))).2.2⟩

end DualGateStripClear

#print axioms Poincare4DModern.Core.swFinal99B_step1_baseCap_dualGate_to_instAPack_and_stripClear

end Poincare4DModern.Core
