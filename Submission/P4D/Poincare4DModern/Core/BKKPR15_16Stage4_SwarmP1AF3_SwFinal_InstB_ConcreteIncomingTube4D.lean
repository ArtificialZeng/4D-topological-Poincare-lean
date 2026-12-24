/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupB_IncomingTubeFields4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98_MasterAssemblyContract4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03B_GeneralizedExitRimAndSeamReady4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group B Concrete Instantiation → `SwFinal_98.SwFinalInstBPack`
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_ConcreteIncomingTube4D`)

Concrete `SwP1Wire_03B` + `SwFinal_GroupB` + `SwFinal_Room01` + `SwFinal_98` incoming-tube
instantiation on the shared canonical `SwFinalCanonical08F2Good` backbone:
1. **`swFinalInstB_parBdry_clear_retHalf_and_openTor`**, **`swFinalInstB_zeroCores_clear_03B`**,
   and **`swFinalInstB_baseAll_clear_03B`**: proves `swFinalZeroCores G Sel` and any
   `SwFinalInstAPack`-compatible `BaseAll := ⋃ x, swFinalBasePunc C u δ x` are closed and avoid
   both `swP1Wire03BRetHalf` and `swP1Wire03BOpenTor` (`W1`), enabling direct `Z_user` insertion.
2. **`swFinalInstB_W_room`** & **`swFinalInstB_W_room_props`**: canonical open incoming corridor
   inside `swFinalRoom01_N_br Sel R (owner i)` clearing all foreign `exactNeckAndSlab Qv m`
   without blocking own `swFinalE1FullDonor R i`'s pole entry (`#502` #2).
3. **`swFinalInstB_concrete_extFamily_baseClear`**: directly instantiates
   `SwP1Wire_03B.swP1Wire03B_canonical04A_exitRim_to_pole_tubes` to produce concrete `BaseAll`-clear
   exterior tubes `A_ext` closing `#18, #19, #20, #24, #25, #40`, `hExt_disj_allBase`, `#23`
   modulo own `exactNeckAndSlab` (`SwP1Wire_03C`), `V_ent`, `W2` rims, and `W3` sharp exclusions.
4. **`swFinalInstB_concrete_instBPack_of_bends`**: splices flank quarter-bends `A_bend` onto
   reflection-aligned exterior tubes `A_ext` via `SwFinal_GroupB` directly into
   **`SwFinal_98.SwFinalInstBPack`** (ALL 10 Group B ledger fields `#17–#25, #40`) + pole rim
   (`#26`) + `W_in` room (`#37`) + open-annulus containment (`#36`).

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

section InstBConcrete

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

private lemma swFinalInstB_retHalf_sub_retBase
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    swP1Wire03BRetHalf S1 k ⊆ S1.B.swarmRetainedBase S1.ρ k := by
  rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨huHalf, huRet⟩, hv⟩, rfl⟩, rfl⟩
  let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (huHalf.le.trans (by norm_num))⟩, ⟨v, hv⟩)
  exact ⟨handleToEuc4 p, ⟨p, huRet, rfl⟩, rfl⟩

private lemma swFinalInstB_retHalf_sub_stage1
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    swP1Wire03BRetHalf S1 k ⊆ (S1.T k).stage.toThickened.thickening :=
  (swFinalInstB_retHalf_sub_retBase S1 k).trans
    (by rw [S1.stage1_thickening_eq]; exact subset_union_left)

private lemma swFinalInstB_openTor_sub_stage1
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
    swP1Wire03BOpenTor S1 t ⊆ (S1.T t.1).stage.toThickened.thickening := fun _ hy =>
  S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, image_mono sdiff_subset hy⟩)

private lemma swFinalInstB_neckSlab_isClosed (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (k : Qv.Q.S.κ) : IsClosed (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hEq : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k = C.scaledEmbed '' v0ModelNeckAndSlab := by
    ext x; constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr hz, rfl⟩
    · rintro ⟨z, (⟨q, hq, rfl⟩ | hz), rfl⟩
      · exact Or.inl ⟨q, hq, rfl⟩
      · exact Or.inr ⟨z, hz, rfl⟩
  rw [hEq]
  have hne_cl : IsClosed (swarmContractionNeck : Set SphereS2) :=
    isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const
  have h1 : IsCompact v0ModelExactNeck :=
    hne_cl.isCompact.image ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp (continuous_subtype_val.prodMk continuous_const))
  have h2 : IsCompact v0ModelOuterSlab :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact.image swarmModelMeridianB.framing.continuous
  exact ((h1.union h2).image_of_continuousOn ((C.scaledEmbed_continuousOn hR4.le).mono
    fun z hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (v0ModelNeckAndSlab_subset_ball2 hz)))).isClosed

/-! ## Section 1: `W1` Clearance of Parallel Boundaries, `swFinalZeroCores`, and `BaseAll` -/

/-- Every Stage-1 parallel-branch attaching boundary `Set.range (extra05E_sub25_parBdry y).map`
avoids both `swP1Wire03BRetHalf S1 k` and `swP1Wire03BOpenTor S1 t` (`W1`). -/
theorem swFinalInstB_parBdry_clear_retHalf_and_openTor
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
    (∀ k : Qv.Q.S.κ, Disjoint (swP1Wire03BRetHalf S1 k) (Set.range (extra05E_sub25_parBdry y).map)) ∧
    (∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1,
      Disjoint (swP1Wire03BOpenTor S1 t) (Set.range (extra05E_sub25_parBdry y).map)) := by
  obtain ⟨hG, -, hBA, hBB⟩ := S1.stage1_basis_props y.1
  have hMap_mem : ∀ q : attachingRegion, ∃ (j_y : Fin (S1.C y.1).g) (w : Euc4),
      (extra05E_sub25_parBdry y).map q = (S1.t y.1).torusMap j_y w ∧
      w ∈ modelPuncturedTorus4D ∧
      w ∈ Set.range torusBasisAMap ∪ Set.range torusBasisBMap ∧
      w ∉ (fun r : BoundaryS1 × BoundaryS1 × ClosedD2 =>
        torusThickMap r.1.1 r.2.1.1 r.2.2.1) '' {r | (r.1, r.2.1) ∈ torusPuncturedBdry} := fun q => by
    rcases y with ⟨ky, ⟨j | j, hpar⟩⟩
    · let j_c : Fin (S1.C ky).g := j.cast hG
      have hjeq : j_c.cast hG.symm = j := Fin.ext rfl
      refine ⟨j_c, torusBasisAMap q, ?_, (torusBasis_mem_and_not_bdry.1 q).1,
        Or.inl ⟨q, rfl⟩, (torusBasis_mem_and_not_bdry.1 q).2⟩
      have h := hBA j_c q; rw [hjeq] at h; exact h
    · let j_c : Fin (S1.C ky).g := j.cast hG
      have hjeq : j_c.cast hG.symm = j := Fin.ext rfl
      refine ⟨j_c, torusBasisBMap q, ?_, (torusBasis_mem_and_not_bdry.2 q).1,
        Or.inr ⟨q, rfl⟩, (torusBasis_mem_and_not_bdry.2 q).2⟩
      have h := hBB j_c q; rw [hjeq] at h; exact h
  refine ⟨fun k => Set.disjoint_left.mpr ?_, fun t => Set.disjoint_left.mpr ?_⟩
  · rintro pt hRet ⟨q, hq⟩
    obtain ⟨j_y, w, hEq, hw_tor, -, hw_nbd⟩ := hMap_mem q
    have hpt : pt = (S1.t y.1).torusMap j_y w := hq.symm.trans hEq
    have hRetB : pt ∈ S1.B.swarmRetainedBase S1.ρ k := swFinalInstB_retHalf_sub_retBase S1 k hRet
    by_cases hky : y.1 = k
    · subst hky
      have hInt : pt ∈ ((S1.B.base y.1).F (S1.ρ y.1) ''
            (handleToEuc4 '' {p : StandardHandle | ∀ l, (S1.δ y.1).1 l ≤ ‖(p.1 : Euc 2) - (S1.C y.1).u l‖})) ∩
            ((S1.t y.1).torusMap j_y '' modelPuncturedTorus4D) :=
        ⟨hRetB, ⟨w, hw_tor, hpt.symm⟩⟩
      rw [(S1.t y.1).hbase_inter_torus j_y] at hInt
      rcases hInt with ⟨_, ⟨p', hp's, rfl⟩, hEq'⟩
      have hd_pos : 0 < (S1.δ y.1).1 j_y := (S1.C y.1).size_pos (S1.δ y.1) j_y
      let θ' : BoundaryS1 := ⟨((S1.δ y.1).1 j_y)⁻¹ • ((p'.1 : Euc 2) - (S1.C y.1).u j_y),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), hp's, inv_mul_cancel₀ hd_pos.ne'])⟩
      let q_att : attachingRegion :=
        ⟨(⟨θ'.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θ'.2).le⟩, p'.2), θ'.2⟩
      have hp'_eq : (⟨(S1.C y.1).u j_y + (S1.δ y.1).1 j_y • (q_att.1.1 : Euc 2), by
            rw [mem_closedBall_zero_iff]
            calc ‖(S1.C y.1).u j_y + (S1.δ y.1).1 j_y • (q_att.1.1 : Euc 2)‖
                ≤ ‖(S1.C y.1).u j_y‖ + ‖(S1.δ y.1).1 j_y • (q_att.1.1 : Euc 2)‖ := norm_add_le _ _
              _ = ‖(S1.C y.1).u j_y‖ + (S1.δ y.1).1 j_y := by
                  rw [norm_smul, Real.norm_of_nonneg hd_pos.le, mem_sphere_zero_iff_norm.mp q_att.2, mul_one]
              _ ≤ 1 := ((S1.C y.1).size_in (S1.δ y.1) j_y).le⟩, q_att.1.2) = p' := by
        apply Prod.ext
        · apply Subtype.ext; change (S1.C y.1).u j_y + (S1.δ y.1).1 j_y • θ'.1 = p'.1.1
          dsimp only [θ']; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, add_sub_cancel]
        · rfl
      have hGlue := (S1.t y.1).hseam_glue j_y q_att
      rw [hp'_eq] at hGlue
      have hEq_tor : (S1.t y.1).torusMap j_y (torusThickMap ((S1.t y.1).seamParam j_y ⟨q_att.1.1.1, q_att.2⟩).1.1.1
          ((S1.t y.1).seamParam j_y ⟨q_att.1.1.1, q_att.2⟩).1.2.1 q_att.1.2.1) = (S1.t y.1).torusMap j_y w :=
        hGlue.symm.trans (hEq'.trans hpt)
      have hz'_tor : torusThickMap ((S1.t y.1).seamParam j_y ⟨q_att.1.1.1, q_att.2⟩).1.1.1
          ((S1.t y.1).seamParam j_y ⟨q_att.1.1.1, q_att.2⟩).1.2.1 q_att.1.2.1 ∈ modelPuncturedTorus4D :=
        ⟨(((S1.t y.1).seamParam j_y ⟨q_att.1.1.1, q_att.2⟩).1, q_att.1.2),
          ⟨((S1.t y.1).seamParam j_y ⟨q_att.1.1.1, q_att.2⟩).2.ge, trivial⟩, rfl⟩
      have hw_eq := (S1.t y.1).htor_inj j_y hz'_tor hw_tor hEq_tor
      exact hw_nbd ⟨(((S1.t y.1).seamParam j_y ⟨q_att.1.1.1, q_att.2⟩).1.1,
        ((S1.t y.1).seamParam j_y ⟨q_att.1.1.1, q_att.2⟩).1.2, q_att.1.2),
        ((S1.t y.1).seamParam j_y ⟨q_att.1.1.1, q_att.2⟩).2, hw_eq⟩
    · exact Set.disjoint_left.mp (S1.torus_disj_foreign_base y.1 k hky)
        (mem_iUnion.mpr ⟨j_y, w, hw_tor, hpt.symm⟩) hRetB
  · rintro pt ⟨z, ⟨hz_tor, hz_notAB⟩, rfl⟩ ⟨q, hq⟩
    obtain ⟨j_y, w, hEq, hw_tor, hw_AB, -⟩ := hMap_mem q
    have hpt : (S1.t t.1).torusMap t.2.1 z = (S1.t y.1).torusMap j_y w := hq.symm.trans hEq
    by_cases hty : t.1 = y.1
    · rcases t with ⟨kt, jt, hjt⟩; dsimp only at hty hpt; subst hty
      by_cases hjj : jt = j_y
      · subst hjj
        have hzw := (S1.t y.1).htor_inj jt hz_tor hw_tor hpt
        exact hz_notAB (hzw ▸ hw_AB)
      · exact Set.disjoint_left.mp ((S1.t y.1).htor_pw hjj) ⟨z, hz_tor, rfl⟩ ⟨w, hw_tor, hpt.symm⟩
    · exact Set.disjoint_left.mp (S1.torus_pw_cross hty)
        (mem_iUnion.mpr ⟨t.2.1, z, hz_tor, rfl⟩) (mem_iUnion.mpr ⟨j_y, w, hw_tor, hpt.symm⟩)

/-- `swFinalZeroCores G Sel` is unconditionally closed and clears both `swP1Wire03BRetHalf` and
`swP1Wire03BOpenTor` (`W1` `Z_user`-ready!). -/
theorem swFinalInstB_zeroCores_clear_03B
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G) :
    IsClosed (swFinalZeroCores G Sel) ∧
    (∀ k : Qv.Q.S.κ, Disjoint (swP1Wire03BRetHalf S1 k) (swFinalZeroCores G Sel)) ∧
    (∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1,
      Disjoint (swP1Wire03BOpenTor S1 t) (swFinalZeroCores G Sel)) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hCl : IsClosed (swFinalZeroCores G Sel) :=
    ((G.lf.comp_injective Subtype.val_injective).subset fun y => (G.C y.1).disc.range_core_subset).isClosed_iUnion
      fun y => (isCompact_range (G.C y.1).disc.core.continuous).isClosed
  refine ⟨hCl, fun k => disjoint_iUnion_right.mpr fun y => Set.disjoint_left.mpr ?_,
    fun t => disjoint_iUnion_right.mpr fun y => Set.disjoint_left.mpr ?_⟩
  · rintro pt hRet ⟨u, rfl⟩
    by_cases hu : ‖(u : Euc 2)‖ < 1
    · exact G.open_disj y.1 u (mem_ball_zero_iff.mpr hu)
        (Or.inl (Or.inl (mem_iUnion.mpr ⟨k, swFinalInstB_retHalf_sub_stage1 S1 k hRet⟩)))
    · have hu1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      exact Set.disjoint_left.mp ((swFinalInstB_parBdry_clear_retHalf_and_openTor y.1).1 k) hRet
        ⟨q, ((G.C y.1).disc.agrees_boundary q).symm⟩
  · rintro pt hTor ⟨u, rfl⟩
    by_cases hu : ‖(u : Euc 2)‖ < 1
    · exact G.open_disj y.1 u (mem_ball_zero_iff.mpr hu)
        (Or.inl (Or.inl (mem_iUnion.mpr ⟨t.1, swFinalInstB_openTor_sub_stage1 S1 t hTor⟩)))
    · have hu1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      exact Set.disjoint_left.mp ((swFinalInstB_parBdry_clear_retHalf_and_openTor y.1).2 t) hTor
        ⟨q, ((G.C y.1).disc.agrees_boundary q).symm⟩

/-- For ANY base family `(C, u, δ)` satisfying `SwFinalInstAPack`'s `#10 hC_punc_lower`, `#13 hBase_lf`,
and `#14 hBase_P1`, the global union `BaseAll := ⋃ x, swFinalBasePunc C u δ x` is closed and avoids
both `swP1Wire03BRetHalf S1 k` and `swP1Wire03BOpenTor S1 t` (plugs directly into `SwP1Wire_03B`'s
`Z_user` to guarantee `hExt_disj_allBase`!). -/
theorem swFinalInstB_baseAll_clear_03B
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ))
    (hBase_P1 : ∀ x, Disjoint (swFinalBasePunc C u δ x) (swBBPush06ParBranchP1Obs sep x.1)) :
    let BaseAll : Set M := ⋃ x : SwFinalGroupFPosIdx Sel, swFinalBasePunc C u δ x
    IsClosed BaseAll ∧
    (∀ k : Qv.Q.S.κ, Disjoint (swP1Wire03BRetHalf S1 k) BaseAll) ∧
    (∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1, Disjoint (swP1Wire03BOpenTor S1 t) BaseAll) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hBase_cl (x : SwFinalGroupFPosIdx Sel) : IsClosed (swFinalBasePunc C u δ x) := by
    have hS : IsClosed {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} := by
      rw [show {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} =
          ⋂ j : Fin (swFinalGroupF_g Sel x), {p : StandardHandle | δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} by ext p; simp]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    exact (hS.isCompact.image (C x).disc.framing.continuous).isClosed
  have hOpen_clear (x : SwFinalGroupFPosIdx Sel) (k : Qv.Q.S.κ) (p : StandardHandle)
      (hp : ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖)
      (hlt : ‖(p.1 : Euc 2)‖ < 1) :
      (C x).disc.framing p ∉ (S1.T k).stage.toThickened.thickening := by
    by_cases hkx : k = x.1.1
    · subst hkx
      exact Set.disjoint_left.mp (hC_punc_lower x) ⟨p, ⟨mem_ball_zero_iff.mpr hlt, hp⟩, rfl⟩
    · intro hT
      exact Set.disjoint_left.mp (hBase_P1 x) ⟨p, hp, rfl⟩
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨k, hkx⟩, hT⟩))))))
  refine ⟨hBase_lf.isClosed_iUnion hBase_cl,
    fun k => disjoint_iUnion_right.mpr fun x => Set.disjoint_left.mpr ?_,
    fun t => disjoint_iUnion_right.mpr fun x => Set.disjoint_left.mpr ?_⟩
  · rintro pt hRet ⟨p, hp, rfl⟩
    by_cases hlt : ‖(p.1 : Euc 2)‖ < 1
    · exact hOpen_clear x k p hp hlt (swFinalInstB_retHalf_sub_stage1 S1 k hRet)
    · have hu1 : ‖(p.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hu1⟩
      exact Set.disjoint_left.mp ((swFinalInstB_parBdry_clear_retHalf_and_openTor x.1).1 k) hRet
        ⟨q, ((C x).disc.agrees_boundary q).symm⟩
  · rintro pt hTor ⟨p, hp, rfl⟩
    by_cases hlt : ‖(p.1 : Euc 2)‖ < 1
    · exact hOpen_clear x t.1 p hp hlt (swFinalInstB_openTor_sub_stage1 S1 t hTor)
    · have hu1 : ‖(p.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hu1⟩
      exact Set.disjoint_left.mp ((swFinalInstB_parBdry_clear_retHalf_and_openTor x.1).2 t) hTor
        ⟨q, ((C x).disc.agrees_boundary q).symm⟩

/-! ## Section 2: Canonical Open Incoming Corridor `W_room` & Concrete `SwP1Wire_03B` Family -/

/-- Canonical open incoming corridor `W_room i` inside `swFinalRoom01_N_br Sel R (owner i)`
clearing all foreign `exactNeckAndSlab Qv m` (`m ≠ (torOf i).1`) while keeping own full donor's
pole entry unblocked (`#502` #2). -/
def swFinalInstB_W_room
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (W_user : Bool × S2BPuncIdx Sel → Set M)
    (i : Bool × S2BPuncIdx Sel) : Set M :=
  let k_t := (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1
  swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) ∩
    (⋃ m : {m : Qv.Q.S.κ // m ≠ k_t}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1)ᶜ ∩
    W_user i

/-- Openness, `W1` Stage-1 containment, and `N_br`/foreign-neckSlab clearance of `swFinalInstB_W_room`. -/
theorem swFinalInstB_W_room_props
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
    (W_user : Bool × S2BPuncIdx Sel → Set M)
    (hWu_open : ∀ i, IsOpen (W_user i))
    (hWu_retHalf : ∀ i, swP1Wire03BRetHalf S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1 ⊆ W_user i)
    (hWu_torOpen : ∀ i, swP1Wire03BOpenTor S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1) ⊆ W_user i)
    (i : Bool × S2BPuncIdx Sel) :
    let W := swFinalInstB_W_room Sel R W_user i
    let t := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
    IsOpen W ∧
    swP1Wire03BRetHalf S1 t.1 ⊆ W ∧
    swP1Wire03BOpenTor S1 t ⊆ W ∧
    W ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) ∧
    W ⊆ W_user i ∧
    (∀ m : Qv.Q.S.κ, m ≠ t.1 → Disjoint W (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) := by
  intro W t
  have hForNS_cl : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ t.1}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1) :=
    ((hFull.cornerChart_lf.subset (swM1Donor_neckSlab_sub_imgBall (Qv := Qv))).comp_injective
      Subtype.val_injective).isClosed_iUnion fun m => swFinalInstB_neckSlab_isClosed Qv m.1
  have hS1_in_N : (S1.T t.1).stage.toThickened.thickening ⊆
      swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i) := by
    have hBaseEq : cdxAstra25_partnerBase Sel i.2 = t.1 := by
      dsimp only [cdxAstra25_partnerBase, t]
      rcases (Sel.partner i.2.1 i.2.2).1 with ⟨k, ⟨j | j, h⟩⟩ <;> rfl
    rw [← hBaseEq]
    rcases i with ⟨b, ⟨x_val, u⟩⟩
    exact (swFinalRoom01_N_br_props Sel R).2.2.2.2.2.1 ⟨x_val, Finset.ne_empty_of_mem u.2⟩ u
  have hProbe : ∀ l : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe := fun l =>
    (h04A.hClear.1.1.2.2.2.2.1 l).mono_right ((Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_left)
  refine ⟨(((swFinalRoom01_N_br_props Sel R).1 _).inter hForNS_cl.isOpen_compl).inter (hWu_open i),
    fun y hy => ⟨⟨hS1_in_N (swFinalInstB_retHalf_sub_stage1 S1 t.1 hy), ?_⟩, hWu_retHalf i hy⟩,
    fun y hy => ⟨⟨hS1_in_N (swFinalInstB_openTor_sub_stage1 S1 t hy), ?_⟩, hWu_torOpen i hy⟩,
    fun _ h => h.1.1, fun _ h => h.2,
    fun m hm => Set.disjoint_left.mpr fun _ hW hM => hW.1.2 (mem_iUnion.mpr ⟨⟨m, hm⟩, hM⟩)⟩
  · intro hU
    rcases mem_iUnion.mp hU with ⟨⟨m, hm⟩, hM⟩
    exact Set.disjoint_left.mp (extra05E_retBase_clear_foreignNeckSlab_of_probe probe hProbe m t.1 hm)
      (swFinalInstB_retHalf_sub_retBase S1 t.1 hy) hM
  · intro hU
    rcases mem_iUnion.mp hU with ⟨⟨m, hm⟩, hM⟩
    exact Set.disjoint_left.mp ((h04A.hClear.1.1.2.1 m t.1 t.2.1).mono_left (image_mono sdiff_subset)) hy hM

/-- **Concrete `BaseAll`-Clear `SwP1Wire_03B` Exterior-Tube Instantiation
(`swFinalInstB_concrete_extFamily_baseClear`)**:
Directly calls `SwP1Wire_03B.swP1Wire03B_canonical04A_exitRim_to_pole_tubes` on
`SwFinalCanonical08F2Good` with `Z_user := swFinalZeroCores G Sel ∪ BaseAll ∪ Z_extra` and
`W_room := swFinalInstB_W_room Sel R W_user`, producing REAL concrete exterior tubes `A_ext`
closing `#18, #19, #20, #24, #25, #40`, `hExt_disj_allBase`, `#23` modulo own `exactNeckAndSlab`,
`V_ent`, `W2` rims, and `W3` sharp entrance exclusions. -/
theorem swFinalInstB_concrete_extFamily_baseClear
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
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ))
    (hBase_P1 : ∀ x, Disjoint (swFinalBasePunc C u δ x) (swBBPush06ParBranchP1Obs sep x.1))
    (isB sgn flipW : Bool × S2BPuncIdx Sel → Bool)
    (θ_exit φ_exit : Bool × S2BPuncIdx Sel → ℝ)
    (hθ_lo : ∀ i, -Real.pi + 3 / 8 ≤ θ_exit i)
    (hθ_hi : ∀ i, θ_exit i ≤ 7 / 16)
    (hφ_lt : ∀ i, |φ_exit i| < Real.pi - 1 / 4)
    (hout : ∀ i, (1 / 2 : ℝ) ≤ |θ_exit i| ∨ (1 / 2 : ℝ) ≤ |φ_exit i|)
    (ρ_cap R_hi_cap : Bool × S2BPuncIdx Sel → ℝ)
    (hρcap : ∀ i, 0 < ρ_cap i) (hRhicap : ∀ i, 1 < R_hi_cap i)
    (W_user : Bool × S2BPuncIdx Sel → Set M)
    (hWu_open : ∀ i, IsOpen (W_user i))
    (hWu_retHalf : ∀ i, swP1Wire03BRetHalf S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1 ⊆ W_user i)
    (hWu_torOpen : ∀ i, swP1Wire03BOpenTor S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1) ⊆ W_user i)
    {Z_extra : Set M} (hZex_cl : IsClosed Z_extra)
    (hZex_retHalf : ∀ k : Qv.Q.S.κ, Disjoint (swP1Wire03BRetHalf S1 k) Z_extra)
    (hZex_torOpen : ∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1, Disjoint (swP1Wire03BOpenTor S1 t) Z_extra) :
    let J := Bool × S2BPuncIdx Sel
    let torOf (i : J) : SwarmV5.SwarmStage1ParPunctureIdx S1 :=
      s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
    ∃ (z_p : J → ClosedD2) (A_ext : J → Cdx25B2RegularAnnulus M) (b_pole : J → Bool)
      (R_v δ_eff q_eff ρ_eff R_hi : J → ℝ) (V_ent : J → Set M),
      Pairwise (Disjoint on fun i : J => (A_ext i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i : J => (A_ext i).F '' cdx25B_annulus) ∧
      (∀ i j : J, Disjoint ((A_ext i).F '' cdx25B_annulus) (swFinalThinDonor R j)) ∧
      (∀ (i : J) (x : SwFinalGroupFPosIdx Sel),
        Disjoint ((A_ext i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x)) ∧
      (∀ (i : J) (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
        Disjoint ((A_ext i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core)) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)),
        (A_ext (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus ⊆ swFinalRoom01_N_br Sel R x) ∧
      (∀ i j : J, Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_ext j).F '' cdx25B_annulus)) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)),
        Disjoint ((A_ext (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus)
          (swFinalSlotObs sep x.1 \ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv (torOf (swFinalGroupF_slot Sel x j)).1)) ∧
      ∀ i : J,
        let t := torOf i
        let Φ_B := (S1.B.base t.1).F (S1.ρ t.1)
        let s_dir : ℝ := if sgn i then 1 else -1
        let exitAng : ℝ := if isB i then θ_exit i else φ_exit i
        ‖(z_p i).1‖ < Qv.Q.bandStart t.1 ∧
        (Qv.Q.S.whitney t.1).core (z_p i) = ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
        (∀ m : Fin (S1.C t.1).g, (S1.δ t.1).1 m < ‖(z_p i).1 - (S1.C t.1).u m‖) ∧
        1 < R_v i - δ_eff i ∧ R_v i + 2 * δ_eff i < 9 / 8 ∧ 0 < δ_eff i ∧ 0 < q_eff i ∧
        0 < ρ_eff i ∧ ρ_eff i ≤ ρ_cap i ∧ 1 < R_hi i ∧ R_hi i < min (9 / 8) (R_hi_cap i) ∧
        IsOpen (V_ent i) ∧ (A_ext i).F '' cdx25B_annulus ⊆ V_ent i ∧ V_ent i ⊆ W_user i ∧
        (∀ j : J, j ≠ i → Disjoint (V_ent i) ((A_ext j).F '' cdx25B_annulus)) ∧
        Disjoint (V_ent i) Z_extra ∧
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
  intro J torOf
  obtain ⟨hZero_cl, hZero_ret, hZero_tor⟩ := swFinalInstB_zeroCores_clear_03B Sel
  obtain ⟨hBase_cl, hBase_ret, hBase_tor⟩ := swFinalInstB_baseAll_clear_03B hC_punc_lower hBase_lf hBase_P1
  let Z_u : Set M := swFinalZeroCores G Sel ∪ (⋃ x : SwFinalGroupFPosIdx Sel, swFinalBasePunc C u δ x) ∪ Z_extra
  have hZu_cl : IsClosed Z_u := (hZero_cl.union hBase_cl).union hZex_cl
  have hZu_ret (k : Qv.Q.S.κ) : Disjoint (swP1Wire03BRetHalf S1 k) Z_u :=
    ((hZero_ret k).union_right (hBase_ret k)).union_right (hZex_retHalf k)
  have hZu_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Disjoint (swP1Wire03BOpenTor S1 t) Z_u :=
    ((hZero_tor t).union_right (hBase_tor t)).union_right (hZex_torOpen t)
  have hW_props (i : J) := swFinalInstB_W_room_props hFull hGood.h04A W_user hWu_open hWu_retHalf hWu_torOpen i
  obtain ⟨z_p, A_ext, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, V_ent, hPw, hLf, hEach⟩ :=
    swP1Wire03B_canonical04A_exitRim_to_pole_tubes hFull hGood.h04A
      isB sgn flipW θ_exit φ_exit hθ_lo hθ_hi hφ_lt hout ρ_cap R_hi_cap hρcap hRhicap
      (swFinalInstB_W_room Sel R W_user) (fun i => (hW_props i).1)
      (fun i => (hW_props i).2.1) (fun i => (hW_props i).2.2.1) hZu_cl hZu_ret hZu_tor
  refine ⟨z_p, A_ext, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, V_ent, hPw, hLf,
    ?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩
  · intro i j
    exact (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono_right
      ((Set.subset_iUnion (swFinalThinDonor R) j).trans (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)))
  · intro i x
    exact (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono_right
      ((Set.subset_iUnion (swFinalBasePunc C u δ) x).trans
        (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_right)))
  · intro i y
    exact (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono_right
      ((Set.subset_iUnion (fun z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅} =>
          Set.range (G.C z.1).disc.core) y).trans
        (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_right)))
  · intro x j
    have hSub : (A_ext (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus ⊆
        swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel (swFinalGroupF_slot Sel x j)) :=
      ((hEach _).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hEach _).2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans
        (hW_props _).2.2.2.1
    rwa [swFinalGroupF_owner_slot] at hSub
  · intro k i
    refine (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.mono_left ?_
    refine (Set.union_subset_union
      ((Set.image_subset_range _ _).trans (CA_ext k).disc.range_core_subset)
      ((Set.image_subset_range _ _).trans (CB_ext k).disc.range_core_subset)).trans ?_
    exact (Set.subset_iUnion (fun m : J => Set.range (CA_ext m).disc.framing ∪ Set.range (CB_ext m).disc.framing) k).trans
      (Set.subset_union_right.trans (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)))
  · intro x j
    let idx := swFinalGroupF_slot Sel x j
    have hDisj := (hEach idx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hInW : (A_ext idx).F '' cdx25B_annulus ⊆ swFinalInstB_W_room Sel R W_user idx :=
      (hEach idx).2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hEach idx).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine Set.disjoint_left.mpr fun pt hpt ⟨hObs, hNotOwn⟩ => ?_
    have h7 := swFinalGroupB_obs_subset_swP1Wire03_clear sep x.1
      (Z_glob := (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∪ extra05E_crescentUnion Qv)
      Set.subset_union_left Set.subset_union_right hObs
    rcases h7 with ((((((hS1 | hWh) | hM1) | hKbB) | hLoc) | hCol) | (hNS | hCr))
    · exact Set.disjoint_left.mp hDisj hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hS1)))))))))
    · exact Set.disjoint_left.mp hDisj hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hWh)))))))))
    · exact Set.disjoint_left.mp hDisj hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hM1))))))))
    · exact Set.disjoint_left.mp hDisj hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hKbB)))))))
    · exact Set.disjoint_left.mp hDisj hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hLoc))))))
    · exact Set.disjoint_left.mp hDisj hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCol)))))
    · rcases mem_iUnion.mp hNS with ⟨m, hm⟩
      by_cases hmk : m = (torOf idx).1
      · subst hmk; exact hNotOwn hm
      · exact Set.disjoint_left.mp ((hW_props idx).2.2.2.2.2 m hmk) (hInW hpt) hm
    · exact Set.disjoint_left.mp hDisj hpt (Or.inl (Or.inr hCr))
  · rcases hEach i with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hVo, hSubV, hVW, hVoth, hVdisj, hIn, hOut, -, hW3⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hVo, hSubV, hVW.trans (hW_props i).2.2.2.2.1, hVoth,
      hVdisj.mono_right (Set.subset_union_right.trans Set.subset_union_right), hIn, hOut, hW3⟩

/-! ## Section 3: Master `SwFinal_98.SwFinalInstBPack` Concrete Assembly (`10/10` Fields) -/

/-- **Complete `SwFinal_98.SwFinalInstBPack` Concrete Constructor
(`swFinalInstB_concrete_instBPack_of_bends`)**:
Splices flank quarter-bends `A_bend` onto reflection-aligned exterior tubes `A_ext` (from
`swFinalGroupB_precompRefl4D` on `swFinalInstB_concrete_extFamily_baseClear` + `SwP1Wire_03C` +
`SwFinal_SeamAB`) via `SwFinal_GroupB.swFinalGroupB_incomingTubes_fields_17_to_25`, directly
delivering **ALL 10 `SwFinal_98.SwFinalInstBPack` fields (`#17–#25, #40`)** + verbatim pole rim
(`#26`) + room containment `⊆ W_in i` (`#37`) + open-annulus containment (`#36`)! -/
theorem swFinalInstB_concrete_instBPack_of_bends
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
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ))
    (W_in W_seam : Bool × S2BPuncIdx Sel → Set M)
    (hWin_open : ∀ i, IsOpen (W_in i))
    (hWseam_open : ∀ i, IsOpen (W_seam i))
    (A_bend A_ext : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hSeam_be : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_bend i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_ext i).F (handleToEuc4 q.1))
    (hRim_bend : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
      (A_bend (swFinalGroupF_slot Sel x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hBend_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_bend i).F '' cdx25B_annulus))
    (hBend_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_bend i).F '' cdx25B_annulus))
    (hExt_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_ext i).F '' cdx25B_annulus))
    (hExt_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_ext i).F '' cdx25B_annulus))
    (hBend_open_ownExt : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((A_bend i).F '' cdx25B_openAnnulus) ((A_ext i).F '' cdx25B_annulus))
    (hBend_otherExt : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_ext j).F '' cdx25B_annulus))
    (hBend_disj_allD : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint ((A_bend i).F '' cdx25B_annulus) (swFinalThinDonor R j))
    (hExt_disj_allD : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint ((A_ext i).F '' cdx25B_annulus) (swFinalThinDonor R j))
    (hBend_disj_ownBase : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
      Disjoint ((A_bend (swFinalGroupF_slot Sel x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        (swFinalBasePunc C u δ x))
    (hBend_disj_otherBase : ∀ x y (j : Fin (swFinalGroupF_g Sel x)), x ≠ y →
      Disjoint ((A_bend (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalBasePunc C u δ y))
    (hExt_disj_allBase : ∀ (i : Bool × S2BPuncIdx Sel) (x : SwFinalGroupFPosIdx Sel),
      Disjoint ((A_ext i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x))
    (hBend_obs : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
      Disjoint ((A_bend (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalSlotObs sep x.1))
    (hExt_obs : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
      Disjoint ((A_ext (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalSlotObs sep x.1))
    (hBend_zero : ∀ (i : Bool × S2BPuncIdx Sel)
      (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
      Disjoint ((A_bend i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core))
    (hExt_zero : ∀ (i : Bool × S2BPuncIdx Sel)
      (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
      Disjoint ((A_ext i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core))
    (hTop_core_bend : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_bend j).F '' cdx25B_annulus))
    (hTop_core_ext : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_ext j).F '' cdx25B_annulus))
    (hBend_N : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
      (A_bend (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus ⊆ swFinalRoom01_N_br Sel R x)
    (hExt_N : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
      (A_ext (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus ⊆ swFinalRoom01_N_br Sel R x)
    (hBend_W : ∀ i : Bool × S2BPuncIdx Sel, (A_bend i).F '' cdx25B_annulus ⊆ W_in i)
    (hExt_W : ∀ i : Bool × S2BPuncIdx Sel, (A_ext i).F '' cdx25B_annulus ⊆ W_in i)
    (hSeam_in_Wseam : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_ext i).F (handleToEuc4 q.1) ∈ W_seam i) :
    ∃ A_in : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M,
      SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in ∧
      (∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
        (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (A_ext i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      (∀ i : Bool × S2BPuncIdx Sel, (A_in i).F '' cdx25B_annulus ⊆ W_in i) ∧
      (∀ i : Bool × S2BPuncIdx Sel,
        (A_in i).F '' cdx25B_openAnnulus ⊆
          (A_bend i).F '' cdx25B_annulus ∪ (W_in i ∩ W_seam i) ∪ (A_ext i).F '' cdx25B_openAnnulus) := by
  obtain ⟨A_in, hRim, hPole, hPw, hLf, hD, hOwnB, hOthB, hObs, hZero, hN, hTop, hW, hOpen⟩ :=
    swFinalGroupB_incomingTubes_fields_17_to_25 hFull hGood.h04A C (swFinalGroupF_g Sel) u δ
      hBase_lf (swFinalGroupF_slot Sel) (swFinalGroupF_hSlot_inj Sel)
      (swFinalRoom01_N_br Sel R) (swFinalRoom01_N_br_props Sel R).1
      W_in W_seam hWin_open hWseam_open A_bend A_ext hSeam_be hRim_bend
      hBend_pw hBend_lf hExt_pw hExt_lf hBend_open_ownExt hBend_otherExt
      hBend_disj_allD hExt_disj_allD hBend_disj_ownBase hBend_disj_otherBase hExt_disj_allBase
      hBend_obs hExt_obs hBend_zero hExt_zero hTop_core_bend hTop_core_ext
      hBend_N hExt_N hBend_W hExt_W hSeam_in_Wseam
  exact ⟨A_in, ⟨hRim, hPw, hLf, hD, hOwnB, hOthB, hObs, hZero, hN, hTop⟩, hPole, hW, hOpen⟩

end InstBConcrete

end Poincare4DModern.Core
