/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5A_WallShrinkAndHelpers4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstA_01_A4A5ToInstAPack4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0B5C: Dual-Gate + Strip-Clear + Wall-Shrink + Real-Wall Align Master Pipeline -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section DualGateWallAlignMaster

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

private lemma a0b5c_isClosed_zeroCores (Sel : Extra05EPunctureSelection G) :
    IsClosed (swFinalZeroCores G Sel) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hLf : LocallyFinite (fun y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅} =>
      Set.range (G.C y.1).disc.core) :=
    (G.lf.comp_injective Subtype.val_injective).subset fun y => (G.C y.1).disc.range_core_subset
  exact hLf.isClosed_iUnion fun y => (isCompact_range (G.C y.1).disc.core.continuous).isClosed

private lemma a0b5c_isOpen_UbaseExact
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
      (a0b5c_isClosed_zeroCores Sel).isOpen_compl).inter
      (swV3BSub32_04B_topAll_isClosed_and_clear h04A).1.isOpen_compl).inter
      (swFinalE1_donorUnions_closed_and_clear h04A).2.1.isOpen_compl).inter hZ_cl.isOpen_compl

private lemma a0b5c_baseGateCarrier_isClosed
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

/-- **Master Post-Stage-2 Closer (`swFinalGroupA0B5C_postStage2_to_v3bBaseWall_instAPack_stripClear`)**:
Takes ANY Stage-2 pushed cap family `D` + wall-patch data `D_wall` and executes in one unified pass:
1. outer-rim `δ' = (1 + ε_p) * δ` strip-clear pass (`D → D₁`),
2. pairwise-disjoint `SwFinal_GroupA6` open rooms `V_base x ⊆ UbaseExact ... Z_out_env x` + dual-gate (`D₁ → C₁`),
3. `SwFinal_GroupA0B5A.swFinalGroupA0B5_shrink_outside_wallPatches` (`C₁ → C₂`, closing `hOutside_C`),
4. `SwFinal_GroupA0B5A.swFinalGroupA0B5_realWallAlign_preserving_stripAndRooms` (`C₂ → C'`),
delivering **`SwFinal98BV3BBaseWall` + `SwFinal98BInstAPack` + exact `core` + exact `#235` rims +
`hBase_clear_Zout` + `hBase_dockStripClear`** simultaneously on the single unified cap family `C'`! -/
theorem swFinalGroupA0B5C_postStage2_to_v3bBaseWall_instAPack_stripClear
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env Z_strip_cl S_strip : Set M}
    (hZout_cl : IsClosed Z_out_env) (hZstrip_cl : IsClosed Z_strip_cl) (hS_sub : S_strip ⊆ Z_strip_cl)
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
      δ x j ≤ ‖p_h.1.1 - u x j‖ → (D x).disc.framing p_h ∉ S_strip)
    (hOuterRim_not_Zstrip : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (p_h : StandardHandle),
      ‖p_h.1.1 - u x j‖ = (1 + ε_p x j) * δ x j → (D x).disc.framing p_h ∉ Z_strip_cl)
    (hCore_far_not_Zstrip : ∀ x (u' : ClosedD2),
      (∀ j, (1 + ε_p x j) * δ x j ≤ ‖u'.1 - u x j‖) → ‖u'.1‖ ≤ G.r_col x.1 →
      (D x).disc.core u' ∉ Z_strip_cl)
    (hCol_not_Zstrip : ∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ →
      (D x).disc.framing p_h ∉ Z_strip_cl)
    (D_wall : SwFinalGroupFPosIdx Sel → SwFinalA0CWallPatchData Qv.Q.S.κ)
    (hWall_ord : ∀ x (i : Fin (D_wall x).m), 0 < (D_wall x).r_bad i ∧ (D_wall x).r_bad i < (D_wall x).R_mid i ∧
      (D_wall x).R_mid i < (D_wall x).R_out i ∧ (D_wall x).R_out i < (D_wall x).R_bad i)
    (hPatch_not_Zstrip : ∀ x (i : Fin (D_wall x).m) (u' : ClosedD2),
      u'.1 ∈ closedBall ((D_wall x).w i) ((D_wall x).R_out i) → (D x).disc.core u' ∉ Z_strip_cl)
    (hCore_clear_v6 : ∀ x (u' : ClosedD2), ‖u'.1‖ < 1 →
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖) →
      (∀ i : Fin (D_wall x).m, u'.1 ∉ Metric.ball ((D_wall x).w i) ((D_wall x).r_bad i)) →
      (D x).disc.core u' ∉ v6StepDKbB Qv)
    (hKeep_clear_v6 : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (p_h : StandardHandle),
      p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) →
      (∀ l, δ x l ≤ ‖p_h.1.1 - u x l‖) →
      (D x).disc.framing p_h ∉ v6StepDKbB Qv)
    (hBuildSpec : ∀ C_shr : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1),
      (∀ x u', (C_shr x).disc.core u' = (D x).disc.core u') →
      (∀ x (u' : Euc 2), ‖u'‖ < 1 → (∀ j, δ x j ≤ ‖u' - u x j‖) →
        (∀ i : Fin (D_wall x).m, (D_wall x).R_mid i ≤ ‖u' - (D_wall x).w i‖) →
        ∀ v : ClosedD2, (C_shr x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) →
      ∀ x, SwFinalA0CWallPatchSpec (C_shr x) (R_src x) (u x) (δ x) (ε_p x) (D_wall x)) :
    ∃ C' : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1),
      SwFinal98BV3BBaseWall sep Sel C' R_src u δ ε_p ∧
      SwFinal98BInstAPack sep Sel R CA_ext CB_ext C' R_src u δ ε_p ∧
      (∀ x (u' : ClosedD2), (C' x).disc.core u' = (D x).disc.core u') ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        (C' x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          (D x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ x, Disjoint (swFinalBasePunc C' u δ x) Z_out_env) ∧
      (∀ x, Disjoint (swFinalBasePunc C' u δ x) S_strip) := by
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
        Disjoint (D₁.disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) S_strip := by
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
        Or.inr), ?_, ?_⟩
    · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
      obtain ⟨v₁, hv₁, hF₁⟩ := hScale_pt p₁; obtain ⟨v₂, hv₂, hF₂⟩ := hScale_pt p₂
      rw [D₁.disc.extMap_eq, D₁.disc.extMap_eq, hF₁, hF₂, ← (D x).disc.extMap_eq, ← (D x).disc.extMap_eq] at hEq
      have hH := hD_inj x ⟨(p₁.1, v₁), hp₁, rfl⟩ ⟨(p₂.1, v₂), hp₂, rfl⟩ hEq
      have hp1_eq : p₁.1 = p₂.1 := Subtype.ext (by
        have := congrArg euc4FstCLM hH; simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this)
      have hv_eq : σ p₁.1.1 • p₁.2.1 = σ p₂.1.1 • p₂.2.1 := by
        have := congrArg euc4SndCLM hH; simpa [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hv₁, hv₂] using this
      rw [hp1_eq] at hv_eq
      have hp2_eq : p₁.2 = p₂.2 := Subtype.ext (smul_right_injective (Euc 2) (hσ_bd p₂.1.1).1.ne' hv_eq)
      simp [handleToEuc4, hp1_eq, hp2_eq]
    · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hS
      by_cases hK : ∃ j, q.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)
      · obtain ⟨j, hj⟩ := hK
        rw [hD1_fr q (Or.inl (Set.mem_iUnion.mpr ⟨j, Metric.closedBall_subset_closedBall (by linarith [hη0 x j]) hj⟩))] at hS
        exact hKeep_not_strip x j q hj (hq j) hS
      · push Not at hK
        have hE : q.1.1 ∈ E_far := fun j => le_of_not_gt fun hlt =>
          hK j (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le))
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp q.1.2) with hlt1 | heq1
        · rw [← D₁.disc.extMap_eq] at hS; exact hD1_clear q.1.1 hE hlt1 q.2 (hS_sub hS)
        · have hrc : G.r_col x.1 ≤ ‖q.1.1‖ := by linarith [(G.hr_col x.1).2, heq1]
          rw [hD1_fr q (Or.inr hrc)] at hS; exact hCol_not_Zstrip x q hrc (hS_sub hS)
  choose D₁ hD1_core hD1_keepCol hD1_inj hD1_disjStrip using hPassStrip
  let K_b := swFinalInstA01_baseGateCarrier Sel D u δ ε_p
  have hK_lf : LocallyFinite K_b := (swFinalRoom01_N_br_lf Sel R).subset fun x _ h => (hK_in_Ubase x h).1.1.1.1.1
  obtain ⟨V_base, hV_open, hK_V, hV_U, hV_pw, _⟩ :=
    swFinal_exists_pairwiseDisjoint_lf_openRooms K_b
      (swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env)
      (a0b5c_baseGateCarrier_isClosed D u δ ε_p) hK_pw hK_lf
      (a0b5c_isOpen_UbaseExact hFull h04A hZout_cl) hK_in_Ubase
  have hPass2 (x : SwFinalGroupFPosIdx Sel) :
      ∃ C₁ : SmoothCap4D (extra05E_sub25_parBdry x.1),
        (∀ u' : ClosedD2, C₁.disc.core u' = (D x).disc.core u') ∧
        (∀ p_h : StandardHandle,
          (∃ j, p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)) ∨ G.r_col x.1 ≤ ‖p_h.1.1‖ →
          C₁.disc.framing p_h = (D x).disc.framing p_h) ∧
        (∀ (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
          C₁.disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
            (D x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
        Set.InjOn C₁.disc.extMap
          (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) ∧
        C₁.disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} ⊆
          (D₁ x).disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} ∧
        Disjoint (C₁.disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) (V_base x)ᶜ ∧
        Disjoint (C₁.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
          (S1.T x.1.1).stage.toThickened.thickening := by
    obtain ⟨M₁, _, _, _, _, hM1_core, hM1_fr, hM1_rim, hM1_inj, hM1_subCl, _, hM1_cl⟩ :=
      swP1LinkA03_zeroWall_puncturedCap_exteriorGate_for_sub24_08D (D₁ x) (hV_open x).isClosed_compl
        (u x) (δ x) (ε_p x) (hCollar.hδ0 x) (hCollar.hε0 x) (G.hr_col x.1).2
        (fun u' hu hr hnot => hnot (by rw [hD1_core x]; exact hK_V x (Or.inl (Or.inl ⟨u', ⟨hu, hr⟩, rfl⟩))))
        (fun j p hp hE hr hnot => hnot (by
          rw [hD1_keepCol x p (Or.inl ⟨j, hp⟩)]
          exact hK_V x (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, p, ⟨hp, hE, hr⟩, rfl⟩)))))
        (fun p hr _ hnot => hnot (by rw [hD1_keepCol x p (Or.inr hr)]; exact hK_V x (Or.inr ⟨p, hr, rfl⟩)))
        (hD1_inj x)
    have hM1_disjV : Disjoint (M₁.disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) (V_base x)ᶜ := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hnot
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp p.1.2) with hlt | heq
      · rw [← M₁.disc.extMap_eq] at hnot; exact hM1_cl p.1.1 hlt hp p.2 hnot
      · have hrc : G.r_col x.1 ≤ ‖p.1.1‖ := by linarith [(G.hr_col x.1).2, heq]
        rw [hM1_fr p (Or.inr hrc), hD1_keepCol x p (Or.inr hrc)] at hnot
        exact hnot (hK_V x (Or.inr ⟨p, hrc, rfl⟩))
    obtain ⟨C₁, _, _, _, _, hC1_core, hC1_fr, hC1_rim, hC1_inj, hC1_subCl, _, hC1_op⟩ :=
      swP1LinkA03_zeroWall_puncturedCap_exteriorGate_for_sub24_08D M₁ (S1.T x.1.1).stage.toThickened.isCompact_thickening.isClosed
        (u x) (δ x) (ε_p x) (hCollar.hδ0 x) (hCollar.hε0 x) (G.hr_col x.1).2
        (fun u' hu hr => by rw [hM1_core, hD1_core x]; exact hCore_S1 x u' hu hr)
        (fun j p hp hE hr => by rw [hM1_fr p (Or.inl (Set.mem_iUnion.mpr ⟨j, hp⟩)), hD1_keepCol x p (Or.inl ⟨j, hp⟩)]; exact hKeep_S1 x j p hp hE hr)
        (fun p hlo hlt => by
          rw [hM1_fr p (Or.inr hlo), hD1_keepCol x p (Or.inr hlo)]
          obtain ⟨v', hv'⟩ := hD_col_fib x p hlo; rw [hv']
          exact swFinalGroupA5_nativeCollar_clear_ownStage1 hFull h04A x.1 (p.1, v') hlo hlt)
        hM1_inj
    have hC1_keepCol (p_h : StandardHandle)
        (hp : (∃ j, p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)) ∨ G.r_col x.1 ≤ ‖p_h.1.1‖) :
        C₁.disc.framing p_h = (D x).disc.framing p_h :=
      have hpU : p_h.1.1 ∈ ⋃ j, Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) ∨ G.r_col x.1 ≤ ‖p_h.1.1‖ :=
        hp.elim (fun h => Or.inl (Set.mem_iUnion.mpr h)) Or.inr
      (hC1_fr p_h hpU).trans ((hM1_fr p_h hpU).trans (hD1_keepCol x p_h hp))
    refine ⟨C₁, fun u' => (hC1_core u').trans ((hM1_core u').trans (hD1_core x u')), hC1_keepCol, ?_, hC1_inj,
      hC1_subCl.trans hM1_subCl, hM1_disjV.mono_left hC1_subCl, ?_⟩
    · intro j q
      rw [hC1_rim j q, hM1_rim j q]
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
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hCollar.hδ0 x j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
      nlinarith [hCollar.hδ0 x j, hCollar.hε0 x j]
    · rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hpO, hpE⟩, rfl⟩ hS
      rw [← C₁.disc.extMap_eq] at hS
      exact hC1_op p.1.1 (mem_ball_zero_iff.mp hpO) hpE p.2 hS
  choose C₁ hC1_coreD hC1_keepCol hC1_rimD hC1_inj hC1_subD1 hC1_disjV hC1_disjS1 using hPass2
  have hC1_subV (x : SwFinalGroupFPosIdx Sel) : swFinalBasePunc C₁ u δ x ⊆ V_base x := fun z hz =>
    by_contra fun hnot => Set.disjoint_left.mp (hC1_disjV x) hz hnot
  have hC1_strip (x : SwFinalGroupFPosIdx Sel) : Disjoint (swFinalBasePunc C₁ u δ x) S_strip :=
    (hD1_disjStrip x).mono_left (hC1_subD1 x)
  obtain ⟨C₂, hC2_core, hC2_rim, hC2_inj, hC2_puncL, hC2_sub, hC2_out⟩ :=
    swFinalGroupA0B5_shrink_outside_wallPatches (Qv := Qv) (S1 := S1) (sep := sep) (G := G)
      C₁ hCollar hC1_inj hC1_disjS1
      (fun x p hlo => by rw [hC1_keepCol x p (Or.inr hlo)]; exact hD_col_fib x p hlo)
      D_wall
      (fun x u' hE hOut hr => by
        rw [hC1_coreD x u']
        refine hCore_clear_v6 x u' (lt_of_le_of_lt hr (G.hr_col x.1).2) hE fun i hm => ?_
        have := hOut i; rw [Metric.mem_ball, dist_eq_norm] at hm; linarith [(hWall_ord x i).2.1])
      (fun x j p_h hp hE => by
        rw [hC1_keepCol x p_h (Or.inl ⟨j, hp⟩)]
        exact hKeep_clear_v6 x j p_h hp hE)
  have hC2_coreD (x : SwFinalGroupFPosIdx Sel) (u' : ClosedD2) : (C₂ x).disc.core u' = (D x).disc.core u' :=
    (hC2_core x u').trans (hC1_coreD x u')
  have hSpec := hBuildSpec C₂ hC2_coreD hC2_out
  obtain ⟨C', hWall, hInstA, hC'_core, hC'_rim, hC'_subV, hC'_strip⟩ :=
    swFinalGroupA0B5_realWallAlign_preserving_stripAndRooms hFull h04A C₂ hCollar
      hC2_inj hC2_puncL V_base hZout_cl hV_open hV_pw hV_U
      (fun x => (hC2_sub x).trans (hC1_subV x)) hZstrip_cl hS_sub (fun x => (hC1_strip x).mono_left (hC2_sub x))
      D_wall hSpec (fun x i u' hu' => by rw [hC2_coreD x u']; exact hPatch_not_Zstrip x i u' hu')
  exact ⟨C', hWall, hInstA, fun x u' => (hC'_core x u').trans (hC2_coreD x u'),
    fun x j q => ((hC'_rim x j q).trans (hC2_rim x j q)).trans (hC1_rimD x j q),
    fun x => Set.disjoint_left.mpr fun _ hm => (hV_U x (hC'_subV x hm)).2,
    hC'_strip⟩

end DualGateWallAlignMaster

#print axioms Poincare4DModern.Core.swFinalGroupA0B5C_postStage2_to_v3bBaseWall_instAPack_stripClear

end Poincare4DModern.Core
