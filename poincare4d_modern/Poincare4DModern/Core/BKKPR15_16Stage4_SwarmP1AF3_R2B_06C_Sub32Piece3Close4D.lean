import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_06B3_MultiStageOnePassCorridor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_04A_Pass2AGAClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_03_Pass2AGAClose4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04A_GBOnePassPrimitives4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D3A_Pass2GBHelpers4D

/-!
# Frontier #3 `Sub3.2` Pass 2B — Module R2B_06C: Unconditional Closure of Pass 2B (`GB` Corridor) & `Sub32Piece3`
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_06C_Sub32Piece3Close4D`)

Unconditionally closes **Pass 2B (`GB` vertical-corridor clearance)** — BOTH `Sub32Asm.Sub32AsmP4_Pass2BGBOnePassClear`
AND `Sub32Piece3B_Pass2BGBClear` / `Sub32Piece3_Pass2Stage2Clear` — by wiring:
- `Sub32Asm_04A.sub32Asm_collar_B_isolation` + `sub32Asm_finite_int_MB_hits_of_resmooth` (collar `M_B` isolation & finite interior `M_B` hits),
- `03D3A.v6_stage_rim_and_covers_4d` + `v6_stage_core_hits_finite_4d` + `v6_stageSeamCurve_contMDiff` (rim margin, finite smooth covers, & finite core hits),
- `03D1B.v6attack_resmooth_tubed_whitney_band_margin_shell_c0` (single simultaneous `(9/20, 1/12)`-shell band-margin re-smoothing),
- `Sub32V2_04A.sub32_nearGB_corridor_data` (ready-to-use `GB` vertical-corridor cap bundles), and
- `R2B_06B3.r2b_multi_stage_onePass_corridor_clear` (one-pass simultaneous multi-stage pushout + `V0_03A` vertical-corridor square caps)!

### Main Exports (ZERO `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):
1. `r2b_sub32Asm_P4_pass2BGBOnePassClear_uncond : Sub32Asm.Sub32AsmP4_Pass2BGBOnePassClear`
2. `r2b_sub32Piece3B_pass2BGBClear_uncond : Sub32Piece3B_Pass2BGBClear`
3. `r2b_sub32Piece3_pass2Stage2Clear_uncond : Sub32Piece3_Pass2Stage2Clear`
4. **`r2b_sub32V3_withOwnProbe_uncond`** (`k = 0` — ZERO hypotheses for `ownProbe`-explicit `Sub3.2`!)
5. **`r2b_sub3V3_withOwnProbe_uncond`** (`k = 0` — ZERO hypotheses for `ownProbe`-explicit `F3-Sub3`!)
6. **`r2b_sub32V3_of_P1`** & **`r2b_sub3V3_of_P1`** (`k = 1` — ONLY `P₁ : Sub32Piece1_OwnBaseProbeClear` remains for strict `V0_03B`!)
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval Classical

section Pass2BHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Local finiteness of `M_B` framings, closedness of `v6StepDKMB Qv W3.toV2.M_B`, finite enumeration
of shell-meeting `M_B` caps, and collar `M_B` isolation `ρ_1 ∈ (0, ρ_c]`. -/
lemma r2b_pass2B_MB_shell_and_collar_iso
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
    (p₀ : M) (capBIdx : Qv.Q.S.κ)
    {K_full : Set M} (hKfull_cl : IsClosed K_full)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_disj_full : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_full)
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    {φ_F : Euc 2 ≃ₜ Euc 2}
    {δ_strip : ℝ} (hδs0 : 0 < δ_strip) (hδs_lt : δ_strip < ρ_c / 4)
    (hΦ_sheetF : ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
        discCoreMap4D (W3.toV2.M_B capBIdx).disc (φ_F (WithLp.toLp 2 ![s, t])))
    (hF_strip_clean : ∀ k (v : ClosedD2), ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      (W3.toV2.M_B k).disc.core v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
        k = capBIdx ∧ v.1 = φ_F (WithLp.toLp 2 ![s, t]))
    (hG_arc_off_B : ∀ k (v : ClosedD2), ∀ s : ℝ, |s| < 1 →
      (W3.toV2.M_B k).disc.core v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s]))) :
    let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
    ∃ (N_B : ℕ) (idxMB : Fin N_B → Qv.Q.S.κ) (k_self_fin : Fin N_B) (ρ_1 : ℝ),
      IsClosed (v6StepDKMB Qv W3.toV2.M_B) ∧
      Function.Injective idxMB ∧
      idxMB k_self_fin = capBIdx ∧
      (∀ k : Qv.Q.S.κ, ∀ y ∈ Set.range (W3.toV2.M_B k).disc.core,
        dist (r p₀) (r y) ≤ (9 / 20 : ℝ) * R → ∃ i : Fin N_B, idxMB i = k) ∧
      0 < ρ_1 ∧ ρ_1 ≤ ρ_c ∧ ρ_1 ≤ 8 * δ_strip ∧
      Disjoint (Φ_col '' Metric.thickening ρ_1 parabLensBdry4D) K_full ∧
      (∀ y ∈ Φ_col '' Metric.thickening ρ_1 parabLensBdry4D, dist (r p₀) (r y) < (9 / 20 : ℝ) * R) ∧
      (∀ z ∈ Metric.thickening ρ_1 parabLensBdry4D, ∀ i : Fin N_B,
        ∀ v ∈ Metric.closedBall (0 : Euc 2) 1,
        Φ_col z = discCoreMap4D (W3.toV2.M_B (idxMB i)).disc v →
          i = k_self_fin ∧ ∃ s t : ℝ, |s| < 1 + δ_strip ∧ |t| < δ_strip ∧
            z = parabSheetF (WithLp.toLp 2 ![s, t]) ∧ v = φ_F (WithLp.toLp 2 ![s, t])) := by
  classical
  let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hr_proper : IsProperMap r :=
    isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let p_at : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  have hMB_lf : LocallyFinite (fun k : Qv.Q.S.κ => Set.range (W3.toV2.M_B k).disc.framing) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
    intro R0
    obtain ⟨L, _, hL⟩ := exists_bound_controlRadius_on_Iic (extra05_r1CapRadius η_fill) R0
    refine ⟨R0 + L, fun k x hx hxr => ?_⟩
    let y : M := (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p_at
    have hy_MB : y ∈ Set.range (W3.toV2.M_B k).disc.framing :=
      ⟨p_at.1, (W3.toV2.M_B k).disc.agrees_boundary p_at⟩
    have hy_car : y ∈ (Qv.Q.transverseSurface k).carrier :=
      Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ ⟨p_at, rfl⟩))
    have hd : |(r x).1 - (r y).1| ≤ L := by
      simpa [Subtype.dist_eq, Real.dist_eq] using
        (W3.toV2.validMB.hSmall k x hx y hy_MB).le.trans (hL _ hxr)
    exact ⟨y, hy_car, by linarith [(abs_le.mp hd).1]⟩
  have hCore_sub_fram : ∀ k : Qv.Q.S.κ,
      Set.range (W3.toV2.M_B k).disc.core ⊆ Set.range (W3.toV2.M_B k).disc.framing := by
    rintro k _ ⟨u, rfl⟩; exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hKMB_cl : IsClosed (v6StepDKMB Qv W3.toV2.M_B) :=
    (hMB_lf.subset hCore_sub_fram).isClosed_iUnion fun k =>
      (isCompact_range (W3.toV2.M_B k).disc.core.continuous).isClosed
  let K_sh_cl : Set M := {y : M | dist (r p₀) (r y) ≤ (9 / 20 : ℝ) * R}
  have hKsh_cpt : IsCompact K_sh_cl :=
    v6attack_isCompact_closedShell hr_proper (extra05_r2WhitRadius η_fill) (9 / 20 : ℝ) p₀
  let S_MB : Set Qv.Q.S.κ :=
    insert capBIdx {k : Qv.Q.S.κ | (Set.range (W3.toV2.M_B k).disc.core ∩ K_sh_cl).Nonempty}
  have hSMB_fin : S_MB.Finite := by
    refine Set.Finite.insert _ ?_
    choose U hU_nhds hU_fin using fun x : M => hMB_lf x
    obtain ⟨t, _, ht_sub⟩ := hKsh_cpt.elim_nhds_subcover U fun x _ => hU_nhds x
    refine (t.finite_toSet.biUnion fun x _ => hU_fin x).subset ?_
    rintro k ⟨y, hyC, hySh⟩
    rcases Set.mem_iUnion₂.mp (ht_sub hySh) with ⟨x, hx, hyU⟩
    exact Set.mem_biUnion hx ⟨y, hCore_sub_fram k hyC, hyU⟩
  let eMB := hSMB_fin.toFinset.equivFin
  let N_B : ℕ := hSMB_fin.toFinset.card
  let idxMB : Fin N_B → Qv.Q.S.κ := fun i => (eMB.symm i).1
  have hidx_inj : Function.Injective idxMB := fun i j h => eMB.symm.injective (Subtype.ext h)
  let k_self_fin : Fin N_B := eMB ⟨capBIdx, hSMB_fin.mem_toFinset.mpr (Set.mem_insert _ _)⟩
  have hkself_eq : idxMB k_self_fin = capBIdx := by
    dsimp only [idxMB, k_self_fin]; rw [eMB.symm_apply_apply]
  have hCover_MB : ∀ k : Qv.Q.S.κ, ∀ y ∈ Set.range (W3.toV2.M_B k).disc.core,
      dist (r p₀) (r y) ≤ (9 / 20 : ℝ) * R → ∃ i : Fin N_B, idxMB i = k := fun k y hy hySh => by
    have hk_mem : k ∈ hSMB_fin.toFinset := hSMB_fin.mem_toFinset.mpr (Or.inr ⟨y, hy, hySh⟩)
    exact ⟨eMB ⟨k, hk_mem⟩, by dsimp only [idxMB]; rw [eMB.symm_apply_apply]⟩
  let B_surf : Fin N_B → Euc 2 → M := fun i => discCoreMap4D (W3.toV2.M_B (idxMB i)).disc
  have hB_cont : ∀ i, Continuous (B_surf i) := fun i =>
    (swarmW03_contMDiff_discCoreMap4D (W3.toV2.M_B (idxMB i)).disc).continuous
  obtain ⟨ρ_1, hρ10, hρ1_le, hρ1_strip, hΦ_disj1, hΦ_sh1, hCol_iso⟩ :=
    Sub32Asm.sub32Asm_collar_B_isolation P.continuous_r hKfull_cl hρc0 hρc1
      hΦ_sm hΦ_inj hΦ_disj_full hΦ_shell hδs0 hδs_lt (B_surf := B_surf) k_self_fin hB_cont
      (fun s t hs ht => by dsimp only [B_surf]; rw [hkself_eq]; exact hΦ_sheetF s t hs ht)
      (fun i v hv s t hs ht hEq => by
        dsimp only [B_surf] at hEq
        rw [discCoreMap4D_eq_core _ ⟨v, hv⟩] at hEq
        obtain ⟨hk_eq, hv_eq⟩ := hF_strip_clean (idxMB i) ⟨v, hv⟩ s t hs ht hEq
        exact ⟨hidx_inj (hk_eq.trans hkself_eq.symm), hv_eq⟩)
      (fun i v hv s hs hEq => by
        dsimp only [B_surf] at hEq
        rw [discCoreMap4D_eq_core _ ⟨v, hv⟩] at hEq
        exact hG_arc_off_B (idxMB i) ⟨v, hv⟩ s hs hEq)
  exact ⟨N_B, idxMB, k_self_fin, ρ_1, hKMB_cl, hidx_inj, hkself_eq, hCover_MB,
    hρ10, hρ1_le, hρ1_strip, hΦ_disj1, hΦ_sh1, hCol_iso⟩

/-- Closedness of the far Stage-2 `GB`-only obstacle `K_GB_far`. -/
lemma r2b_K_GB_far_isClosed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (p₀ : M) :
    IsClosed
      (⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
        if ((S2_r1.GB l j).bodyCarrier ∩
          {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty
        then ∅ else (S2_r1.GB l j).bodyCarrier) := by
  refine ((sub32_s2_lf Qv hLift S1 S2_r1).subset fun l => ?_).isClosed_iUnion fun l =>
    isClosed_iUnion_of_finite fun j => ?_
  · rintro y hy
    rcases Set.mem_iUnion.mp hy with ⟨j, hj⟩
    split_ifs at hj
    · exact hj.elim
    · exact Set.mem_iUnion.mpr ⟨j, Or.inr hj⟩
  · split_ifs
    · exact isClosed_empty
    · exact (S2_r1.GB l j).isCompact_bodyCarrier.isClosed

end Pass2BHelpers

/-! ## Section 2: Unconditional Closure of Pass 2B (`Sub32AsmP4` & `Sub32Piece3B`) -/

section Pass2BClose

set_option maxHeartbeats 1200000 in
/-- **Unconditional One-Pass Closure of `Sub32AsmP4_Pass2BGBOnePassClear` (`r2b_sub32Asm_P4_pass2BGBOnePassClear_uncond`)**:
Clears ALL finitely many remaining near Stage-2 `GB` branches from `b_B`-free `f₂` in ONE simultaneous
vertical-corridor pass inside `< (9/20) * R`, certifying literal `03D2D` `hf_vert_corridor`! -/
theorem r2b_sub32Asm_P4_pass2BGBOnePassClear_uncond :
    Sub32Asm.Sub32AsmP4_Pass2BGBOnePassClear := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
    S2_r1 W3 S' hCapClear p₀ capBIdx ρ_c hρc0 hρc1 Φ_col hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
    φ_F _ _ δ_strip hδs0 hδs_lt _ hΦ_sheetF hF_strip_clean hG_arc_off_B
    R K_GB_far f₂ hf₂_cont hf₂_bdry hf₂_disj hf₂_shell
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  let U_sh : Set M := {y : M | dist (r p₀) (r y) < (9 / 20 : ℝ) * R}
  have hUsh_open : IsOpen U_sh := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  -- 1. Base obstacle `K_base_init` and `K_full := K_base_init ∪ v6StepDKbB Qv`:
  let K_base_init : Set M :=
    v0Stage4Obs_noCapBdy Qv ∪
    (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
    (⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus), (S2_r1.GA l j).bodyCarrier) ∪
    K_GB_far
  have hKGA_cl : IsClosed
      (⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus), (S2_r1.GA l j).bodyCarrier) :=
    ((sub32_s2_lf Qv hLift S1 S2_r1).subset fun l y hy => by
      rcases Set.mem_iUnion.mp hy with ⟨j, hj⟩; exact Set.mem_iUnion.mpr ⟨j, Or.inl hj⟩).isClosed_iUnion fun l =>
      isClosed_iUnion_of_finite fun j => (S2_r1.GA l j).isCompact_bodyCarrier.isClosed
  have hKS1_cl : IsClosed (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) :=
    (sub32_s1_lf Qv hLift S1 S2_r1).isClosed_iUnion fun l => (S1.T l).stage.toThickened.isCompact_thickening.isClosed
  have hKbase_cl : IsClosed K_base_init :=
    (((v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hKS1_cl).union hKGA_cl).union
      (r2b_K_GB_far_isClosed Qv hLift S1 S2_r1 p₀)
  have hKbB_cl : IsClosed (v6StepDKbB Qv) := bdyV2_v6StepDKbB_isClosed Qv
  let K_full : Set M := K_base_init ∪ v6StepDKbB Qv
  have hKfull_cl : IsClosed K_full := hKbase_cl.union hKbB_cl
  have hKfull_sub : K_full ⊆ v0Stage4Obs Qv ∪ s32cStage1Obstacle Qv hLift S1 S2_r1 := by
    rintro y ((((hObs | hS1) | hGA) | hGBf) | hbB)
    · exact Or.inl (v0Stage4Obs_noCapBdy_subset_v0Stage4Obs Qv hObs)
    · exact Or.inr (Or.inl (Or.inr hS1))
    · rcases Set.mem_iUnion.mp hGA with ⟨l, hl⟩; rcases Set.mem_iUnion.mp hl with ⟨j, hj⟩
      exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inl (Set.mem_iUnion.mpr ⟨j, hj⟩)⟩))
    · rcases Set.mem_iUnion.mp hGBf with ⟨l, hl⟩; rcases Set.mem_iUnion.mp hl with ⟨j, hj⟩
      split_ifs at hj
      · exact hj.elim
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩)⟩))
    · rcases Set.mem_iUnion.mp hbB with ⟨m, hm⟩
      exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩)))
  have hΦ_disj_full : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_full :=
    hΦ_disj.mono_right hKfull_sub
  have hΦ_sh920 : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (9 / 20 : ℝ) * R := fun y hy => (hΦ_shell y hy).trans (by linarith)
  have hf₂_disj_full : Disjoint (f₂ '' parabLens2D) K_full := by
    refine hf₂_disj.mono_right ?_
    rintro y ((((hObs | hS1) | hGA) | hGBf) | hbB)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hObs)))
    · exact Or.inl (Or.inl (Or.inr hS1))
    · exact Or.inl (Or.inr hGA)
    · exact Or.inr hGBf
    · exact Or.inl (Or.inl (Or.inl (Or.inr hbB)))
  -- 2. Finite shell-meeting `M_B` enumeration + collar isolation `ρ_1`:
  obtain ⟨N_B, idxMB, k_self_fin, ρ_1, hKMB_cl, hidxMB_inj, hkself_eq, hCover_MB,
    hρ10, hρ1_le, _, hΦ_disj1, hΦ_sh1, hCol_iso_B⟩ :=
    r2b_pass2B_MB_shell_and_collar_iso Qv hLift S1 S2_r1 W3 p₀ capBIdx hKfull_cl hρc0 hρc1
      hΦ_sm hΦ_inj hΦ_disj_full hΦ_sh920 hδs0 hδs_lt hΦ_sheetF hF_strip_clean hG_arc_off_B
  have hρ1_lt4 : ρ_1 < 1 / 4 := lt_of_le_of_lt hρ1_le hρc1
  have hTh1_sub : Metric.thickening ρ_1 parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.thickening_mono hρ1_le parabLensBdry4D
  -- 3. Finite enumeration of ALL near Stage-2 `GB` branches meeting `{dist < (11/100) * R}`:
  let isNearGB (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) : Prop :=
    ((S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ∩
      {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
  let L_fin := (s32c_finite_stage1_stage2_in_shell Qv hLift S1 S2_r1 p₀).toFinset
  let nearGB_fin : Finset (Σ l : Qv.Q.S.κ, Fin (S1.C l).g) :=
    (L_fin.sigma fun l => Finset.univ).filter fun x => isNearGB x.1 x.2
  have hnearGB_mem : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.C l).g),
      isNearGB l j → (⟨l, j⟩ : Σ l, Fin (S1.C l).g) ∈ nearGB_fin := by
    intro l j hN; rcases hN with ⟨y, hyG, hySh⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, Finset.mem_univ j⟩, ⟨y, hyG, hySh⟩⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨j.cast (S1.stage1_basis_props l).1.symm, hyG⟩), ?_⟩
    change dist (r p₀) (r y) ≤ (9 / 20 : ℝ) * R
    linarith [show dist (r p₀) (r y) < (11 / 100 : ℝ) * R from hySh, hRpos]
  let eGB := nearGB_fin.equivFin.symm
  let N_GB : ℕ := nearGB_fin.card
  let idxGB : Fin N_GB → Σ l : Qv.Q.S.κ, Fin (S1.C l).g := fun a => (eGB a).1
  have hIdxGB_inj : Function.Injective idxGB := fun a b h => eGB.injective (Subtype.ext h)
  have hIdxGB_near : ∀ a : Fin N_GB, isNearGB (idxGB a).1 (idxGB a).2 := fun a =>
    (Finset.mem_filter.mp (eGB a).2).2
  let jCast (a : Fin N_GB) : Fin (S1.T (idxGB a).1).stage.toThickened.genus :=
    (idxGB a).2.cast (S1.stage1_basis_props (idxGB a).1).1.symm
  let st (a : Fin N_GB) := (S2_r1.GB (idxGB a).1 (jCast a)).stage
  have hBody_eq : ∀ a : Fin N_GB,
      (S2_r1.GB (idxGB a).1 (jCast a)).bodyCarrier = (st a).toThickened.thickening :=
    fun a => bdyV2_height1_bodyCarrier_eq (S2_r1.GB (idxGB a).1 (jCast a))
  have hSt_pw : Pairwise fun a c : Fin N_GB =>
      Disjoint (st a).toThickened.thickening (st c).toThickened.thickening := fun a c hne => by
    dsimp only; rw [← hBody_eq a, ← hBody_eq c]
    have htag_ne : (⟨(idxGB a).1, Sum.inr (jCast a)⟩ :
        Σ l : Qv.Q.S.κ, Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus) ≠
        ⟨(idxGB c).1, Sum.inr (jCast c)⟩ := by
      intro heq; apply hne; apply hIdxGB_inj
      have hl : (idxGB a).1 = (idxGB c).1 := (Sigma.ext_iff.mp heq).1
      have h2 := (Sigma.ext_iff.mp heq).2
      have hval : (idxGB a).2.1 = (idxGB c).2.1 := by
        have hfn : ∀ (l₁ l₂ : Qv.Q.S.κ)
            (x₁ : Fin (S1.T l₁).stage.toThickened.genus ⊕ Fin (S1.T l₁).stage.toThickened.genus)
            (x₂ : Fin (S1.T l₂).stage.toThickened.genus ⊕ Fin (S1.T l₂).stage.toThickened.genus),
            l₁ = l₂ → HEq x₁ x₂ →
            (match x₁ with | Sum.inl u => u.1 | Sum.inr u => u.1) =
            (match x₂ with | Sum.inl u => u.1 | Sum.inr u => u.1) := by
          rintro l _ x₁ x₂ rfl h; cases eq_of_heq h; rfl
        simpa [jCast] using hfn _ _ _ _ hl h2
      have hEqIdx : ∀ (x y : Σ l : Qv.Q.S.κ, Fin (S1.C l).g),
          x.1 = y.1 → x.2.1 = y.2.1 → x = y := by
        rintro ⟨la, ja⟩ ⟨lc, jc⟩ rfl h; exact congrArg (Sigma.mk la) (Fin.ext h)
      exact hEqIdx _ _ hl hval
    exact S2_r1.branchBodiesDisjoint_global htag_ne
  have hSt_sh : ∀ a : Fin N_GB, (st a).toThickened.thickening ⊆ U_sh := fun a y hy => by
    rw [← hBody_eq a] at hy
    rcases hIdxGB_near a with ⟨y₁, hy₁G, hy₁Sh⟩
    have h920 := s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell
      Qv hLift S1 S2_r1 W3.toV2 S'.toV0SecondSphereFamilyGen
      (idxGB a).1 (jCast a) true (by simpa using hy₁G) hy₁Sh
    exact (h920.1 y (by simpa using hy)).trans (by linarith)
  have hSt_open_disj_base : ∀ a : Fin N_GB,
      Disjoint ((st a).toThickened.thickening \ Set.range ((S1.T (idxGB a).1).stage.toThickened.basisB (jCast a)).map)
        K_base_init := fun a => by
    rw [← hBody_eq a, Set.disjoint_left]
    rintro y ⟨hyG, hynB⟩ (((hObs | hS1) | hGA) | hGBf)
    · exact Set.disjoint_left.mp (sub32_GB_avoid_v0Obs_noCapBdy Qv hLift S1 S2_r1 W3.toV2
        (idxGB a).1 (jCast a)) hyG hObs
    · rcases Set.mem_iUnion.mp hS1 with ⟨m, hm⟩
      by_cases hml : m = (idxGB a).1
      · subst hml; exact hynB (S2_r1.seamB (idxGB a).1 (jCast a) ▸ ⟨hyG, hm⟩)
      · exact Set.disjoint_left.mp
          (S2_r1.branchBodyDisjointForeignStage1 (idxGB a).1 m (Ne.symm hml) (Sum.inr (jCast a))) hyG hm
    · rcases Set.mem_iUnion.mp hGA with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      have hne : (⟨(idxGB a).1, Sum.inr (jCast a)⟩ :
          Σ l : Qv.Q.S.κ, Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus) ≠
          ⟨m, Sum.inl j''⟩ := by intro h; cases h
      exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne) hyG hj''
    · rcases Set.mem_iUnion.mp hGBf with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      split_ifs at hj'' with hNearM
      · exact hj''.elim
      · have hne : (⟨(idxGB a).1, Sum.inr (jCast a)⟩ :
            Σ l : Qv.Q.S.κ, Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus) ≠
            ⟨m, Sum.inr j''⟩ := by
          intro heq
          have hl : (idxGB a).1 = m := congrArg Sigma.fst heq
          subst hl
          have hj : jCast a = j'' := Sum.inr.inj (eq_of_heq (Sigma.ext_iff.mp heq).2)
          rw [← hj] at hNearM
          exact hNearM (hIdxGB_near a)
        exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne) hyG hj''
  have hSt_disj_MB : ∀ a : Fin N_GB, Disjoint (st a).toThickened.thickening (v6StepDKMB Qv W3.toV2.M_B) := fun a => by
    rw [← hBody_eq a]
    exact (Sub32Asm.sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2_r1 W3.toV2 (idxGB a).1 (jCast a) true).2
  have hSt_open_nobB : ∀ a : Fin N_GB,
      Disjoint ((st a).toThickened.thickening \ Set.range ((S1.T (idxGB a).1).stage.toThickened.basisB (jCast a)).map)
        (v6StepDKbB Qv) := fun a => by
    rw [← hBody_eq a]; exact (W3.openBody_clear_v6KbB (idxGB a).1 (jCast a)).2
  -- 4. Per-stage outer rim `K_rim a` + finite smooth 2D disc covers via `03D3A.v6_stage_rim_and_covers_4d`:
  have hRimCov_each : ∀ a : Fin N_GB,
      let A_ret : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧
        ∀ j₂ : Fin (st a).toThickened.genus,
          punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖}
      ∃ (η_r : ℝ) (B_base : ℕ) (surf_base : Fin B_base → Euc 2 → M)
        (B_tor : Fin (st a).toThickened.genus → ℕ)
        (surf_tor : ∀ j₂ : Fin (st a).toThickened.genus, Fin (B_tor j₂) → Euc 2 → M),
        0 < η_r ∧ η_r < 1 / 4 ∧
        (let K_rim : Set M := (st a).baseMap '' (euc2ProdToEuc4 ''
            ({u ∈ A_ret | 1 - 2 * η_r ≤ ‖u‖} ×ˢ Metric.closedBall (0 : Euc 2) 1));
          IsClosed K_rim ∧ Disjoint (f₂ '' parabLens2D) K_rim) ∧
        (∀ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf_base k)) ∧
        (∀ (f : Euc 2 → M) (p : Euc 2),
          (∀ k, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 f (surf_base k) p u) →
          ∀ x ∈ A_ret, ‖x‖ ≤ 1 - η_r →
            IsManifoldTransverseAt 4 (fun u : Euc 2 => (st a).baseMap (euc2ProdToEuc4 (u, 0))) f x p) ∧
        (∀ j₂ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf_tor j₂ k)) ∧
        (∀ j₂ (f : Euc 2 → M) (p : Euc 2),
          (∀ k, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 f (surf_tor j₂ k) p u) →
          ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
            IsManifoldTransverseAt 4
              (fun u : Euc 2 => (st a).torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) f 0 p) := fun a =>
    v6_stage_rim_and_covers_4d (st a) hf₂_cont (hf₂_disj_full.mono_right fun y hy =>
      Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(idxGB a).1,
        (S2_r1.seamB (idxGB a).1 (jCast a) ▸ hy).2⟩)))))
  choose η_r B_base surf_base B_tor surf_tor hηr0 hηr_lt hRim_a hsb_sm hsb_tr hst_sm hst_tr using hRimCov_each
  let K_rim_a (a : Fin N_GB) : Set M := (st a).baseMap '' (euc2ProdToEuc4 ''
    ({u : Euc 2 | (‖u‖ ≤ 1 ∧ ∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖) ∧
      1 - 2 * η_r a ≤ ‖u‖} ×ˢ Metric.closedBall (0 : Euc 2) 1))
  let K_rim_all : Set M := ⋃ a : Fin N_GB, K_rim_a a
  have hKrim_cl : IsClosed K_rim_all := isClosed_iUnion_of_finite fun a => (hRim_a a).1
  have hf₂_cpt : IsCompact (f₂ '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hf₂_cont
  obtain ⟨δ_C0, hδC0, hδC0_sub⟩ := hf₂_cpt.exists_thickening_subset_open hKrim_cl.isOpen_compl
    (Set.disjoint_left.mp (Set.disjoint_iUnion_right.mpr fun a => (hRim_a a).2))
  -- 5. Pack ALL 2D surfaces (`B_surf`, `surf_base`, `surf_tor`) & ALL 1D seam curves, then ONE `03D1B` re-smoothing!
  let SurfIdx := Fin N_B ⊕ (Σ a : Fin N_GB, Fin (B_base a) ⊕ Σ j₂ : Fin (st a).toThickened.genus, Fin (B_tor a j₂))
  let eS : Fin (Fintype.card SurfIdx) ≃ SurfIdx := (Fintype.equivFin SurfIdx).symm
  let surf_all : Fin (Fintype.card SurfIdx) → Euc 2 → M := fun idx =>
    match eS idx with
    | Sum.inl i => discCoreMap4D (W3.toV2.M_B (idxMB i)).disc
    | Sum.inr ⟨a, Sum.inl k⟩ => surf_base a k
    | Sum.inr ⟨a, Sum.inr ⟨j₂, k⟩⟩ => surf_tor a j₂ k
  have hsurf_sm : ∀ idx, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf_all idx) := fun idx => by
    dsimp only [surf_all]; rcases eS idx with i | ⟨a, k | ⟨j₂, k⟩⟩
    · exact swarmW03_contMDiff_discCoreMap4D (W3.toV2.M_B (idxMB i)).disc
    · exact hsb_sm a k
    · exact hst_sm a j₂ k
  let CurveIdx := Σ a : Fin N_GB, Fin (st a).toThickened.genus
  let eC : Fin (Fintype.card CurveIdx) ≃ CurveIdx := (Fintype.equivFin CurveIdx).symm
  let curve_all : Fin (Fintype.card CurveIdx) → Euc 1 → M := fun idx =>
    v6StageSeamCurve (st (eC idx).1) (eC idx).2
  have hcurve_sm : ∀ idx, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve_all idx) := fun idx =>
    v6_stageSeamCurve_contMDiff (st (eC idx).1) (eC idx).2
  let Q_set : Set M := v6StepDKMB Qv W3.toV2.M_B ∪ ⋃ a : Fin N_GB, (st a).toThickened.thickening
  have hQ_cl : IsClosed Q_set := hKMB_cl.union <| isClosed_iUnion_of_finite fun a =>
    (bdyV2_surfaceStage_thickening_isCompact (st a)).isClosed
  have hQ_col_clear : ∀ p ∈ parabLensInt2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_1 parabLensBdry4D →
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ Q_set := by
    intro p hpInt hzTh hmem
    rcases hmem with hMB | hGB
    · rcases Set.mem_iUnion.mp hMB with ⟨k, hk⟩
      have hsh_y : dist (r p₀) (r (Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))) ≤ (9 / 20 : ℝ) * R :=
        (hΦ_sh1 _ ⟨_, hzTh, rfl⟩).le
      obtain ⟨i_k, hi_eq⟩ := hCover_MB k _ hk hsh_y
      rcases hk with ⟨v, hvEq⟩
      have hEq : Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) =
          discCoreMap4D (W3.toV2.M_B (idxMB i_k)).disc v.1 := by
        rw [hi_eq, discCoreMap4D_eq_core _ v]; exact hvEq.symm
      obtain ⟨_, s, t, _, _, hz_eq, _⟩ := hCol_iso_B _ hzTh i_k v.1 v.2 hEq
      have h1 : p 0 = s := by simpa [parabSheetF] using congrArg (fun w : Euc4 => w 1) hz_eq
      have h2 : p 1 = s ^ 2 - 1 := by simpa [parabSheetF] using congrArg (fun w : Euc4 => w 2) hz_eq
      have hlt := hpInt.2.1; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
    · rcases Set.mem_iUnion.mp hGB with ⟨a, ha⟩
      rw [← hBody_eq a] at ha
      exact Set.disjoint_left.mp hΦ_disj ⟨_, hTh1_sub hzTh, rfl⟩
        (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(idxGB a).1, Or.inr (Set.mem_iUnion.mpr ⟨jCast a, ha⟩)⟩)))
  obtain ⟨W, τ, hW_shell, _, hτ2, _, _, hW_tr, _, hW_cur, hW_bandQ, hW_outer_th, hW_c0⟩ :=
    v6attack_resmooth_tubed_whitney_band_margin_shell_c0 P.continuous_r
      (c := (9 / 20 : ℝ)) (L := (1 / 12 : ℝ))
      (by norm_num) (by norm_num) s32c_shell_param_ok (s32c_r2Whit_lipschitz η_fill)
      hKfull_cl hρ10 hρ1_lt4
      (hΦ_sm.mono hTh1_sub) (hΦ_inj.mono hTh1_sub) (fun z hz => hΦ_bij z (hTh1_sub hz))
      hΦ_disj1 hΦ_sh1 hf₂_cont hf₂_bdry hf₂_disj_full hf₂_shell
      hδC0 hQ_cl hQ_col_clear hsurf_sm Set.finite_empty
      (fun _ => isCompact_closedBall (0 : Euc 1) 4) hcurve_sm
  obtain ⟨hUf_open, hLens_Uf, hW_cd⟩ := r2b_wCore_contMDiffOn W
  have hW_bdry : ∀ p ∈ parabLensBdry2D, W.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) :=
    fun p hp => r2b_wCore_bdry_eq W hp
  have hW_disj_full : Disjoint (W.wCore '' parabLens2D) K_full := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hK
    exact Set.disjoint_left.mp W.disj_K ⟨_, hLens_Uf hp, rfl⟩ hK
  have hW_sh : W.wCore '' parabLens2D ⊆ U_sh := by
    rintro _ ⟨p, hp, rfl⟩; exact hW_shell _ ⟨_, hLens_Uf hp, rfl⟩
  have hW_noRim : ∀ a : Fin N_GB, Disjoint (W.wCore '' parabLens2D) (K_rim_a a) := fun a => by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hrim
    have hth : W.wCore p ∈ Metric.thickening δ_C0 (f₂ '' parabLens2D) :=
      Metric.mem_thickening_iff.mpr ⟨f₂ p, ⟨p, hp, rfl⟩, hW_c0 p hp⟩
    exact hδC0_sub hth (Set.mem_iUnion.mpr ⟨a, hrim⟩)
  -- Any `W.wCore p ∈ (st a).toThickened.thickening` must lie in `lensInnerMap W.ε '' closedBall 0 τ`:
  have hW_in_tau_GB : ∀ a : Fin N_GB, ∀ p ∈ parabLens2D,
      W.wCore p ∈ (st a).toThickened.thickening →
      p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ := fun a p hp hst => by
    by_contra hτ
    by_cases hball : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
    · exact hW_bandQ p hball hτ (Or.inr (Set.mem_iUnion.mpr ⟨a, hst⟩))
    · have hct := W.core_outer_eq_collarTwist p hp hball
      change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈ _ at hst
      rw [hct, ← hBody_eq a] at hst
      exact Set.disjoint_left.mp hΦ_disj ⟨_, hTh1_sub (hW_outer_th p hp hball), rfl⟩
        (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(idxGB a).1, Or.inr (Set.mem_iUnion.mpr ⟨jCast a, hst⟩)⟩)))
  -- 6. Finite interior `M_B` hits via `Sub32Asm_04A.sub32Asm_finite_int_MB_hits_of_resmooth` & top-arc clearance:
  let P_MB_int : Set (Euc 2) := {p ∈ parabLensInt2D | W.wCore p ∈ v6StepDKMB Qv W3.toV2.M_B}
  have hPMB_fin : P_MB_int.Finite :=
    Sub32Asm.sub32Asm_finite_int_MB_hits_of_resmooth W hτ2
      (B_surf := fun i => discCoreMap4D (W3.toV2.M_B (idxMB i)).disc) k_self_fin
      (fun i => swarmW03_contMDiff_discCoreMap4D (W3.toV2.M_B (idxMB i)).disc)
      (fun p hpInt hpMB => by
        rcases Set.mem_iUnion.mp hpMB with ⟨k, v, hvEq⟩
        obtain ⟨i, hi_eq⟩ := hCover_MB k (W.wCore p) ⟨v, hvEq⟩
          (hW_sh ⟨p, parabLensInt2D_subset_parabLens2D hpInt, rfl⟩).le
        exact ⟨i, v.1, v.2, by rw [hi_eq, discCoreMap4D_eq_core _ v]; exact hvEq.symm⟩)
      (fun i p hp u hu => by
        have htr := hW_tr (eS.symm (Sum.inl i)) p hp u hu
        have heq : surf_all (eS.symm (Sum.inl i)) = discCoreMap4D (W3.toV2.M_B (idxMB i)).disc := by
          dsimp only [surf_all]; rw [eS.apply_symm_apply]
        rwa [heq] at htr)
      (fun p hpB hpT hpMB => hW_bandQ p hpB hpT (Or.inl hpMB))
      hW_outer_th
      (fun z hz i v hv hEq => by
        obtain ⟨hi, s, t, _, _, hz_eq, _⟩ := hCol_iso_B z hz i v hv hEq
        exact ⟨hi, s, t, hz_eq⟩)
  have hf_top_noMB : ∀ p ∈ parabLens2D, |p 0| < 1 → p 1 = 1 - p 0 ^ 2 →
      W.wCore p ∉ v6StepDKMB Qv W3.toV2.M_B := by
    intro p hpL hlt htop hMB
    have hbd : p ∈ parabLensBdry2D := ⟨hpL.1, Or.inr htop⟩
    rw [hW_bdry p hbd] at hMB
    rcases Set.mem_iUnion.mp hMB with ⟨k, v, hvEq⟩
    have hz_eq : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) =
        parabSheetG (WithLp.toLp 2 ![(0 : ℝ), p 0]) := by
      ext m; fin_cases m <;> simp [parabSheetG, htop]
    rw [hz_eq] at hvEq
    exact hG_arc_off_B k v (p 0) hlt hvEq
  -- 7. Extract finite base & torus core hits for every `a : Fin N_GB` via `03D3A.v6_stage_core_hits_finite_4d`:
  have hHits_each : ∀ a : Fin N_GB,
      ∃ (N_b : ℕ) (p_base x_base : Fin N_b → Euc 2)
        (N_t : Fin (st a).toThickened.genus → ℕ)
        (p_tor : ∀ j₂ : Fin (st a).toThickened.genus, Fin (N_t j₂) → Euc 2)
        (θ_tor φ_tor : ∀ j₂ : Fin (st a).toThickened.genus, Fin (N_t j₂) → BoundaryS1),
        Function.Injective p_base ∧
        (∀ i, p_base i ∈ parabLensInt2D) ∧
        (∀ i, ‖x_base i‖ < 1 - η_r a ∧ ∀ j₂ : Fin (st a).toThickened.genus,
          punctureRadius (st a).toThickened.genus < ‖x_base i - punctureCenter (st a).toThickened.genus j₂‖) ∧
        (∀ i, W.wCore (p_base i) = (st a).baseMap (euc2ProdToEuc4 (x_base i, 0))) ∧
        (∀ i, IsManifoldTransverseAt 4 (fun u : Euc 2 => (st a).baseMap (euc2ProdToEuc4 (u, 0)))
          W.wCore (x_base i) (p_base i)) ∧
        (∀ p ∈ parabLens2D, ∀ x : Euc 2, ‖x‖ ≤ 1 →
          (∀ j₂ : Fin (st a).toThickened.genus,
            punctureRadius (st a).toThickened.genus ≤ ‖x - punctureCenter (st a).toThickened.genus j₂‖) →
          W.wCore p = (st a).baseMap (euc2ProdToEuc4 (x, 0)) → ∃ i : Fin N_b, p = p_base i) ∧
        (∀ j₂, Function.Injective (p_tor j₂)) ∧
        (∀ j₂ i, p_tor j₂ i ∈ parabLensInt2D) ∧
        (∀ j₂ i, 1 / 16 < ‖(θ_tor j₂ i).1 - torusBaseE0‖ ^ 2 + ‖(φ_tor j₂ i).1 - torusBaseE0‖ ^ 2) ∧
        (∀ j₂ i, W.wCore (p_tor j₂ i) = (st a).torusMap j₂ (torusThickMap (θ_tor j₂ i).1 (φ_tor j₂ i).1 0)) ∧
        (∀ j₂ i, IsManifoldTransverseAt 4
          (fun u : Euc 2 => (st a).torusMap j₂ (r2bTorusLocalMap (θ_tor j₂ i) (φ_tor j₂ i) (euc2ProdToEuc4 (u, 0))))
          W.wCore 0 (p_tor j₂ i)) ∧
        (∀ j₂, ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
          W.wCore p = (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0) → ∃ i : Fin (N_t j₂), p = p_tor j₂ i) := fun a => by
    have hW_bdry_miss_a : Disjoint (W.wCore '' parabLensBdry2D) (st a).toThickened.thickening := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hst
      rw [hW_bdry p hp, ← hBody_eq a] at hst
      have hz0 : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D :=
        Metric.self_subset_thickening hρc0 parabLensBdry4D ⟨rfl, rfl, hp.1, hp.2⟩
      exact Set.disjoint_left.mp hΦ_disj ⟨_, hz0, rfl⟩
        (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(idxGB a).1, Or.inr (Set.mem_iUnion.mpr ⟨jCast a, hst⟩)⟩)))
    have hW_noRim_a : Disjoint (W.wCore '' parabLens2D) ((st a).baseMap '' (euc2ProdToEuc4 ''
        ({u : Euc 2 | ‖u‖ ≤ 1 ∧
          (∀ j₂ : Fin (st a).toThickened.genus,
            punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖) ∧
          1 - 2 * η_r a ≤ ‖u‖} ×ˢ Metric.closedBall (0 : Euc 2) 1))) :=
      (hW_noRim a).mono_right (by
        rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨h1, h2, h3⟩, hv⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨(u, v), ⟨⟨⟨h1, h2⟩, h3⟩, hv⟩, rfl⟩, rfl⟩)
    have hW_noSeam_a : ∀ j₂ : Fin (st a).toThickened.genus, ∀ p ∈ parabLens2D,
        ∀ s ∈ Metric.closedBall (0 : Euc 1) 4, W.wCore p ≠ v6StageSeamCurve (st a) j₂ s := fun j₂ p hp s hs hEq => by
      have hmem_st : W.wCore p ∈ (st a).toThickened.thickening := by
        rw [hEq]; exact ((bdyV2_stage_seam_curve_smooth (st a) j₂).2.1 s).1
      have hpτ := hW_in_tau_GB a p hp hmem_st
      have hne := hW_cur (eC.symm ⟨a, j₂⟩) p hpτ s hs
      have hceq : curve_all (eC.symm ⟨a, j₂⟩) = v6StageSeamCurve (st a) j₂ := by
        dsimp only [curve_all]; rw [eC.apply_symm_apply]
      rw [hceq] at hne; exact hne hEq
    have hW_base_tr_a : ∀ p ∈ parabLens2D, ∀ x : Euc 2, ‖x‖ ≤ 1 - η_r a →
        (∀ j₂ : Fin (st a).toThickened.genus,
          punctureRadius (st a).toThickened.genus ≤ ‖x - punctureCenter (st a).toThickened.genus j₂‖) →
        W.wCore p = (st a).baseMap (euc2ProdToEuc4 (x, 0)) →
        IsManifoldTransverseAt 4 (fun u : Euc 2 => (st a).baseMap (euc2ProdToEuc4 (u, 0))) W.wCore x p := by
      intro p hp x hx1 hxp hfx
      have hmem_st : W.wCore p ∈ (st a).toThickened.thickening := by
        rw [hfx, (st a).thickening_eq]; left
        let ph : StandardHandle :=
          (⟨x, mem_closedBall_zero_iff.mpr (by linarith [hηr0 a])⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact ⟨handleToEuc4 ph, ⟨ph, hxp, rfl⟩, rfl⟩
      have hpτ := hW_in_tau_GB a p hp hmem_st
      refine hsb_tr a W.wCore p (fun k u hu => ?_) x ⟨by linarith [hηr0 a], hxp⟩ hx1
      have htr := hW_tr (eS.symm (Sum.inr ⟨a, Sum.inl k⟩)) p hpτ u hu
      have hseq : surf_all (eS.symm (Sum.inr ⟨a, Sum.inl k⟩)) = surf_base a k := by
        dsimp only [surf_all]; rw [eS.apply_symm_apply]
      rwa [hseq] at htr
    have hW_tor_tr_a : ∀ j₂ : Fin (st a).toThickened.genus, ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1,
        (θ, φ) ∈ torusPunctured2D → W.wCore p = (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0) →
        IsManifoldTransverseAt 4
          (fun u : Euc 2 => (st a).torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) W.wCore 0 p := by
      intro j₂ p hp θ φ hq hft
      have hmem_st : W.wCore p ∈ (st a).toThickened.thickening := by
        rw [hft, (st a).thickening_eq]; right
        exact Set.mem_iUnion.mpr ⟨j₂, torusThickMap θ.1 φ.1 0,
          ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩, rfl⟩
      have hpτ := hW_in_tau_GB a p hp hmem_st
      refine hst_tr a j₂ W.wCore p (fun k u hu => ?_) θ φ hq
      have htr := hW_tr (eS.symm (Sum.inr ⟨a, Sum.inr ⟨j₂, k⟩⟩)) p hpτ u hu
      have hseq : surf_all (eS.symm (Sum.inr ⟨a, Sum.inr ⟨j₂, k⟩⟩)) = surf_tor a j₂ k := by
        dsimp only [surf_all]; rw [eS.apply_symm_apply]
      rwa [hseq] at htr
    obtain ⟨hSb_fin, hSb_int, hSb_str, hSt_all, _, _⟩ :=
      v6_stage_core_hits_finite_4d (st a) (hηr0 a) hUf_open hLens_Uf hW_cd
        hW_bdry_miss_a hW_noRim_a hW_noSeam_a hW_base_tr_a hW_tor_tr_a
    let eb := hSb_fin.toFinset.equivFin
    let N_b : ℕ := hSb_fin.toFinset.card
    let p_base : Fin N_b → Euc 2 := fun i => (eb.symm i).1
    have hpb_mem : ∀ i, p_base i ∈ {p ∈ parabLens2D | ∃ x ∈ {u : Euc 2 | ‖u‖ ≤ 1 ∧
        ∀ j₂ : Fin (st a).toThickened.genus,
          punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖},
        W.wCore p = (st a).baseMap (euc2ProdToEuc4 (x, 0))} := fun i => hSb_fin.mem_toFinset.mp (eb.symm i).2
    choose x_base hxb_A hfb_hit using fun i => (hpb_mem i).2
    have hTorEnum : ∀ j₂ : Fin (st a).toThickened.genus,
        ∃ (N_t : ℕ) (p_tor : Fin N_t → Euc 2) (θ_tor φ_tor : Fin N_t → BoundaryS1),
          Function.Injective p_tor ∧ (∀ i, p_tor i ∈ parabLensInt2D) ∧
          (∀ i, 1 / 16 < ‖(θ_tor i).1 - torusBaseE0‖ ^ 2 + ‖(φ_tor i).1 - torusBaseE0‖ ^ 2) ∧
          (∀ i, W.wCore (p_tor i) = (st a).torusMap j₂ (torusThickMap (θ_tor i).1 (φ_tor i).1 0)) ∧
          (∀ i, IsManifoldTransverseAt 4
            (fun u : Euc 2 => (st a).torusMap j₂ (r2bTorusLocalMap (θ_tor i) (φ_tor i) (euc2ProdToEuc4 (u, 0))))
            W.wCore 0 (p_tor i)) ∧
          (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
            W.wCore p = (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0) → ∃ i : Fin N_t, p = p_tor i) := fun j₂ => by
      obtain ⟨hSt_fin, hSt_int, hSt_str⟩ := hSt_all j₂
      let et := hSt_fin.toFinset.equivFin
      let N_t : ℕ := hSt_fin.toFinset.card
      let p_tor : Fin N_t → Euc 2 := fun i => (et.symm i).1
      have hpt_mem : ∀ i, p_tor i ∈ {p ∈ parabLens2D | ∃ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D ∧
          W.wCore p = (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0)} := fun i => hSt_fin.mem_toFinset.mp (et.symm i).2
      choose θ_tor φ_tor hq_mem hft_hit using fun i => (hpt_mem i).2
      refine ⟨N_t, p_tor, θ_tor, φ_tor,
        fun i j h => et.symm.injective (Subtype.ext h),
        fun i => hSt_int (hpt_mem i),
        fun i => hSt_str _ (hpt_mem i) _ _ (hq_mem i) (hft_hit i),
        hft_hit,
        fun i => hW_tor_tr_a j₂ _ (hpt_mem i).1 _ _ (hq_mem i) (hft_hit i),
        fun p hp θ φ hq hEq =>
          ⟨et ⟨p, hSt_fin.mem_toFinset.mpr ⟨hp, θ, φ, hq, hEq⟩⟩,
           by dsimp only [p_tor]; rw [et.symm_apply_apply]⟩⟩
    choose N_t p_tor θ_tor φ_tor hpt_inj hpt_int hqt_str hft_hit hft_tr hft_cov using hTorEnum
    refine ⟨N_b, p_base, x_base, N_t, p_tor, θ_tor, φ_tor,
      fun i j h => eb.symm.injective (Subtype.ext h),
      fun i => hSb_int (hpb_mem i),
      fun i => hSb_str _ (hpb_mem i) _ (hxb_A i) (hfb_hit i),
      hfb_hit,
      fun i => hW_base_tr_a _ (hpb_mem i).1 _ (hSb_str _ (hpb_mem i) _ (hxb_A i) (hfb_hit i)).1.le
        (hxb_A i).2 (hfb_hit i),
      fun p hp x hx1 hxp hEq =>
        ⟨eb ⟨p, hSb_fin.mem_toFinset.mpr ⟨hp, x, ⟨hx1, hxp⟩, hEq⟩⟩,
         by dsimp only [p_base]; rw [eb.symm_apply_apply]⟩,
      hpt_inj, hpt_int, hqt_str, hft_hit, hft_tr, hft_cov⟩
  choose N_b p_base x_base N_t p_tor θ_tor φ_tor hpb_inj hpb_int hxb_str hfb_hit hfb_tr hfb_cov
    hpt_inj hpt_int hqt_str hft_hit hft_tr hft_cov using hHits_each
  -- 8. Corridor cap data inclusion `K_base_init ∪ ⋃ c, (st c).toThickened.thickening ⊆ K_bad`:
  have hSub_Kbad : K_base_init ∪ (⋃ c : Fin N_GB, (st c).toThickened.thickening) ⊆
      v0Stage4Obs_noCapBdy Qv ∪ (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
      (⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) := by
    rintro y ((((hObs | hS1) | hGA) | hGBf) | hGBn)
    · exact Or.inl (Or.inl hObs)
    · exact Or.inl (Or.inr hS1)
    · rcases Set.mem_iUnion.mp hGA with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨j'', Or.inl hj''⟩⟩)
    · rcases Set.mem_iUnion.mp hGBf with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      split_ifs at hj''
      · exact hj''.elim
      · exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨j'', Or.inr hj''⟩⟩)
    · rcases Set.mem_iUnion.mp hGBn with ⟨c, hc⟩
      rw [← hBody_eq c] at hc
      exact Or.inr (Set.mem_iUnion.mpr ⟨(idxGB c).1, Set.mem_iUnion.mpr ⟨jCast c, Or.inr hc⟩⟩)
  -- 9. Invoke `R2B_06B3.r2b_multi_stage_onePass_corridor_clear` ONCE!
  obtain ⟨f_core, hfc_cont, hfc_bdry, hfc_disj, hfc_sh, hfc_vert⟩ :=
    r2b_multi_stage_onePass_corridor_clear st hSt_pw
      hKbase_cl hKbB_cl hKMB_cl hUsh_open hSt_sh hSt_open_disj_base hSt_disj_MB hSt_open_nobB
      hUf_open hLens_Uf hW_cd
      (hW_disj_full.mono_right Set.subset_union_left)
      (hW_disj_full.mono_right Set.subset_union_right)
      hW_sh
      (fun a => by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hst
        rw [hW_bdry p hp, ← hBody_eq a] at hst
        have hz0 : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D :=
          Metric.self_subset_thickening hρc0 parabLensBdry4D ⟨rfl, rfl, hp.1, hp.2⟩
        exact Set.disjoint_left.mp hΦ_disj ⟨_, hz0, rfl⟩
          (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(idxGB a).1, Or.inr (Set.mem_iUnion.mpr ⟨jCast a, hst⟩)⟩))))
      hPMB_fin (fun _ h => h.1) (fun p hp hM => ⟨hp, hM⟩) hf_top_noMB
      η_r hηr0 hηr_lt (fun a => (hW_noRim a).mono_right (by
        rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨h1, h2, h3⟩, hv⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨(u, v), ⟨⟨⟨h1, h2⟩, h3⟩, hv⟩, rfl⟩, rfl⟩))
      N_b p_base x_base hpb_inj hpb_int hxb_str hfb_hit hfb_tr hfb_cov
      N_t p_tor θ_tor φ_tor hpt_inj hpt_int hqt_str hft_hit hft_tr hft_cov
      (fun a i => by
        have hCor := (sub32_nearGB_corridor_data Qv hLift hCorner_pw ownProbe S1 hS1_own
          hTorNS hKind hExt S2_r1 W3 S' hCapClear p₀ (idxGB a).1 (idxGB a).2 (hIdxGB_near a)).1
          (x_base a i) (by linarith [(hxb_str a i).1, hηr0 a]) (hxb_str a i).2
        obtain ⟨rm, hrm0, hD⟩ := hCor
        exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
          obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hD r₀ hr0 hrle
          exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hSub_Kbad, hsh, hMB, hbB, harc⟩⟩)
      (fun a j₂ i => by
        have hCor := (sub32_nearGB_corridor_data Qv hLift hCorner_pw ownProbe S1 hS1_own
          hTorNS hKind hExt S2_r1 W3 S' hCapClear p₀ (idxGB a).1 (idxGB a).2 (hIdxGB_near a)).2.2
          j₂ (θ_tor a j₂ i) (φ_tor a j₂ i) (hqt_str a j₂ i).le
        obtain ⟨rm, hrm0, hD⟩ := hCor
        exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
          obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hD r₀ hr0 hrle
          exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hSub_Kbad, hsh, hMB, hbB, harc⟩⟩)
  refine ⟨f_core, hfc_cont, fun p hp => (hfc_bdry p hp).trans (hW_bdry p hp),
    fun p hp => hfc_sh ⟨p, hp, rfl⟩, hfc_disj.mono_right ?_, hfc_vert⟩
  -- Every point of `s32cStage1Obstacle` lies in `K_base_init ∪ ⋃ a, (st a).toThickened.thickening`:
  rintro y ((hObs | hS1) | hS2)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hObs)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hS1)))
  · rcases Set.mem_iUnion.mp hS2 with ⟨l, hGA | hGB⟩
    · rcases Set.mem_iUnion.mp hGA with ⟨j', hj'⟩
      exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', hj'⟩⟩)))
    · rcases Set.mem_iUnion.mp hGB with ⟨j', hGB'⟩
      let j0 : Fin (S1.C l).g := j'.cast (S1.stage1_basis_props l).1
      have hj'_eq : j' = j0.cast (S1.stage1_basis_props l).1.symm := by ext; rfl
      by_cases hN : isNearGB l j0
      · right
        let a : Fin N_GB := nearGB_fin.equivFin ⟨⟨l, j0⟩, hnearGB_mem l j0 hN⟩
        refine Set.mem_iUnion.mpr ⟨a, ?_⟩
        rw [← hBody_eq a]
        have hea : idxGB a = ⟨l, j0⟩ := congrArg Subtype.val (nearGB_fin.equivFin.symm_apply_apply _)
        have hcast : (S2_r1.GB (idxGB a).1 (jCast a)).bodyCarrier = (S2_r1.GB l j').bodyCarrier := by
          dsimp only [jCast]; rw [hea, ← hj'_eq]
        rwa [hcast]
      · left; right
        refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', ?_⟩⟩
        have hN' : ¬ ((S2_r1.GB l j').bodyCarrier ∩
            {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty := by rwa [hj'_eq]
        change y ∈ if ((S2_r1.GB l j').bodyCarrier ∩
            {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty then ∅ else (S2_r1.GB l j').bodyCarrier
        rw [ite_eq_right hN']; exact hGB'

/-- **Unconditional Closure of `Sub32Piece3B_Pass2BGBClear` (`r2b_sub32Piece3B_pass2BGBClear_uncond`)**:
Immediate corollary of `r2b_sub32Asm_P4_pass2BGBOnePassClear_uncond`! -/
theorem r2b_sub32Piece3B_pass2BGBClear_uncond : Sub32Piece3B_Pass2BGBClear := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
    S2_r1 W3 S' hCapClear p₀ ρ_c hρc0 hρc1 Φ_col hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
    k_self φ_F hφF_cd hφF_inv δ_strip hδs0 hδs_lt hφF_ball hΦ_sheetF hF_strip_clean
    hG_arc_off_B _ R K_GB_far f₂ hf₂_cont hf₂_bdry hf₂_disj hf₂_shell
  exact r2b_sub32Asm_P4_pass2BGBOnePassClear_uncond η_fill Qv hLift hCorner_pw ownProbe S1 hS1_own
    hTorNS hKind hExt S2_r1 W3 S' hCapClear p₀ k_self hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
    φ_F hφF_cd hφF_inv hδs0 hδs_lt hφF_ball hΦ_sheetF
    (fun k v s t hs ht hEq => hF_strip_clean k v.1 v.2 s t hs ht ((discCoreMap4D_eq_core _ v).trans hEq))
    (fun k v s hs hEq => hG_arc_off_B k v.1 v.2 s hs ((discCoreMap4D_eq_core _ v).trans hEq))
    hf₂_cont hf₂_bdry hf₂_disj hf₂_shell

/-- **Unconditional Closure of FULL `Sub32Piece3_Pass2Stage2Clear` (`r2b_sub32Piece3_pass2Stage2Clear_uncond`)**! -/
theorem r2b_sub32Piece3_pass2Stage2Clear_uncond : Sub32Piece3_Pass2Stage2Clear :=
  sub32_pass2_of_pass2B_GB r2b_sub32Piece3B_pass2BGBClear_uncond

/-- **`k = 0` UNCONDITIONAL `ownProbe`-Explicit `Sub3.2` (`r2b_sub32V3_withOwnProbe_uncond`)**! -/
theorem r2b_sub32V3_withOwnProbe_uncond :
    Sub32Asm.Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred :=
  Sub32Asm.sub32V3_withOwnProbe_of_P4 r2b_sub32Asm_P4_pass2BGBOnePassClear_uncond

/-- **`k = 0` UNCONDITIONAL `ownProbe`-Explicit `F3-Sub3` (`r2b_sub3V3_withOwnProbe_uncond`)**! -/
theorem r2b_sub3V3_withOwnProbe_uncond :
    Sub32Asm.Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  Sub32Asm.f3_sub3_v3_withOwnProbe_of_P4 r2b_sub32Asm_P4_pass2BGBOnePassClear_uncond

/-- **`k = 1` Strict `V0_03B` `Sub3.2` Reduction (`r2b_sub32V3_of_P1`: ONLY `P₁` remains!)** -/
theorem r2b_sub32V3_of_P1
    (hP1 : Sub32Piece1_OwnBaseProbeClear) :
    V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred :=
  sub32V3_of_P1_P3B hP1 r2b_sub32Piece3B_pass2BGBClear_uncond

/-- **`k = 1` Strict `V0_03B` `F3-Sub3` Reduction (`r2b_sub3V3_of_P1`: ONLY `P₁` remains!)** -/
theorem r2b_sub3V3_of_P1
    (hP1 : Sub32Piece1_OwnBaseProbeClear) :
    V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  sub3V3_of_P1_P3B hP1 r2b_sub32Piece3B_pass2BGBClear_uncond

end Pass2BClose

#print axioms r2b_pass2B_MB_shell_and_collar_iso
#print axioms r2b_K_GB_far_isClosed
#print axioms r2b_sub32Asm_P4_pass2BGBOnePassClear_uncond
#print axioms r2b_sub32Piece3B_pass2BGBClear_uncond
#print axioms r2b_sub32Piece3_pass2Stage2Clear_uncond
#print axioms r2b_sub32V3_withOwnProbe_uncond
#print axioms r2b_sub3V3_withOwnProbe_uncond
#print axioms r2b_sub32V3_of_P1
#print axioms r2b_sub3V3_of_P1

end Poincare4DModern.Core
