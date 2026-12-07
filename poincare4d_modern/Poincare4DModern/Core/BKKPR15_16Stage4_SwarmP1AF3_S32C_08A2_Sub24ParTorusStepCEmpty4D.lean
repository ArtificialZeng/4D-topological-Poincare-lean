import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_08A1_Sub24TwoWallClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06B1_ParTorusTrimmedPushDownTwoWall4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D3_StepCExactEmptyDriver4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06C2_UncondStage1AllPushDown4D

/-!
# Frontier #3 `Sub2.4` — Module S32C_08A2: Unconditional `Sub24ParTorStepEmptyExact` & FULL `Sub2.4` Closure (`k = 0`)!
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_08A2_Sub24ParTorusStepCEmpty4D`)

Discharges **`Sub24_05D3.Sub24ParTorStepEmptyExact`** unconditionally (bypassing Obstruction 17C via
exact `K_ext ⊆ s24cStage1Obs Qv hLift S1 ∅`) and plugs straight into compiled
`Sub24_05D3.sub24_v3_closedLoc_noPar_of_parTorStepEmptyExact` to close **ALL of Frontier #3 `Sub2.4`
(`V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar`) unconditionally (`k = 0`)**!

### Exports (ALL `k = 0`, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`)
1. **`s32c_sub24_parTor_disj_v0NoCapBdy_crescent`**: every `.parallelTorus` Stage-1 torus is
   globally disjoint from `v0Stage4Obs_noCapBdy Qv ∪ extra05E_crescentUnion Qv`.
2. **`s32c_sub24_parTor_split_closed_avoid`**: splits any closed `K_ext ⊆ s24cStage1Obs Qv hLift S1 ∅`
   into `K_avoid ∪ v0AllCapBdy Qv` with `K_avoid` closed and disjoint from `G '' ({Q > 1/16} ×ˢ ClosedD2)`.
3. **`s32c_sub24_parTor_meridian_cap_empty`**: Obstruction-14-free & `v0AllCapBdy`-free meridian cap
   factory along any clean path `γ` to `torusPuncturedBdry` via `S24C_04A2`.
4. **`s32c_sub24_parTorStep_empty_exact`**: **unconditional proof of `Sub24ParTorStepEmptyExact`**
   plugging `S32C_08A1` + `S32C_06C1` + `S24C_06B1` + `S24C_06A1` + `S24C_04A2`.
5. **`s32c_sub24_stepC_clear_all_empty_uncond`**, **`s32c_sub24_stepD_finWhitney_empty_uncond`**,
   **`s32c_sub24_stepE1_innerHits_empty_uncond`**: unconditional `K_par = ∅` Steps C, D, E.1.
6. **`s32c_sub24_v3_closedLoc_noPar_uncond : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar`**:
   **UNCONDITIONAL FULL FRONTIER #3 `Sub2.4` CLOSURE (`k = 0`)**!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Disjointness, Closed Obstacle Split, and Meridian Cap Factory (`K_par = ∅`) -/

section ParTorusSplitAndCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma s32c_sub24_parTorus_disj_crescent_model (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    {w z : Euc4} (hw : w ∈ swarmFullThickTorus4D) (hz : z ∈ v0ModelArchedCrescent) :
    swarmParTorusMap sgn α ρ w ≠ z := fun hEq => by
  have hlt := (swarmParTorusMap_norm_bounds sgn hα0 hα hρ0 hρ hw).2.2.2.1
  have hle := (v0ModelArchedCrescent_bounds hz).2.1
  rw [hEq] at hlt; linarith only [hlt, hle]

/-- Every `.parallelTorus` Stage-1 torus `(S1.t l).torusMap j '' modelPuncturedTorus4D` is globally
disjoint from `v0Stage4Obs_noCapBdy Qv ∪ extra05E_crescentUnion Qv`. -/
theorem s32c_sub24_parTor_disj_v0NoCapBdy_crescent
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hpar : S1.isParTorus l j) :
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (v0Stage4Obs_noCapBdy Qv ∪ extra05E_crescentUnion Qv) := by
  rw [Set.disjoint_left]
  rintro y hy (hObs | hCr)
  · rcases hObs with (hW | hCol) | hNS
    · exact Set.disjoint_left.mp ((S1.t l).htor_K j) hy hW
    · rcases Set.mem_iUnion.mp hCol with ⟨k, hk⟩
      by_cases hkl : k = l
      · subst hkl; exact Set.disjoint_left.mp (S1.torus_own_collar k j) hy hk
      · exact Set.disjoint_left.mp (S1.torus_foreign_collar l k (Ne.symm hkl) j) hy
          (Set.image_subset_range _ _ hk)
    · rcases Set.mem_iUnion.mp hNS with ⟨k, hk⟩
      exact Set.disjoint_left.mp (hClearV3.1.1.2.1 k l j) hy hk
  · have hEx := hClearV3.1.1.2.2.2.1 l j
    cases hk : S1.kind l j with
    | localFill =>
      exact False.elim (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar)
    | parallelTorus m sgn α' ρ' hα' hρ0' hρ' hA hB =>
      rw [hk] at hEx
      rcases hEx with ⟨K_n, -, hsub, hKn_disj⟩
      have hpb := hClearV3.1.1.1 ⟨l, j, hpar⟩
      obtain ⟨-, -, hα_eq, hρ_eq⟩ := S1.parTorus_eq_of_kind l j hk hpar
      have hα0 : 0 < α' := by rw [← hα_eq]; exact hpb.1
      have hα200 : α' ≤ 1 / 200 := by rw [← hα_eq]; exact hpb.2.1
      have hρ8 : ρ' ≤ α' / 8 := by rw [← hρ_eq, ← hα_eq]; exact hpb.2.2.1
      rcases hsub hy with hKn | hPT
      · exact Set.disjoint_left.mp hKn_disj hKn (Or.inl (Or.inl (hCresc_sub hCr)))
      · rcases hPT with ⟨w, hwT, hwEq⟩
        rw [(SwarmV5.swarmLiftParTorus Qv hLift m sgn hα' hρ0' hρ').torusMap_eq w] at hwEq
        rcases Set.mem_iUnion.mp hCr with ⟨k, ⟨z, hzC, hzEq⟩⟩
        let w0 : Euc4 := swarmParTorusMap sgn α' ρ' w
        have hwS : w0 ∈ s24cModelParTorusShell :=
          s24c_parTorus_subset_modelParTorusShell sgn hα0 hα200 hρ0' hρ8 ⟨w, hwT, rfl⟩
        have hEqAll : (Qv.Q.cornerChart m).chart.scaledEmbed w0 =
            (Qv.Q.cornerChart k).chart.scaledEmbed z := hwEq.trans hzEq.symm
        by_cases hmk : m = k
        · subst hmk
          have hInj4 := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
          have hweq : w0 = z := hInj4
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (s24cModelParTorusShell_subset_ball2 hwS)))
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (v0ModelArchedCrescent_bounds hzC).2.2.2.2.2.1)) hEqAll
          exact s32c_sub24_parTorus_disj_crescent_model sgn hα0 hα200 hρ0' hρ8 hwT hzC hweq
        · have hwImg : (Qv.Q.cornerChart m).chart.scaledEmbed w0 ∈ (Qv.Q.cornerChart m).chart.imgBall :=
            (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
              ⟨w0, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (s24cModelParTorusShell_subset_ball2 hwS)), rfl⟩
          have hzImg : (Qv.Q.cornerChart k).chart.scaledEmbed z ∈ (Qv.Q.cornerChart k).chart.imgBall :=
            (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
              ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (v0ModelArchedCrescent_bounds hzC).2.2.2.2.2.1), rfl⟩
          exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hmk) hwImg (hEqAll ▸ hzImg)

/-- Splits any closed `K_ext ⊆ s24cStage1Obs Qv hLift S1 ∅` with
`K_ext ∩ G '' modelPuncturedTorus4D ⊆ s24cBaseObs Qv ∅` into `K_avoid ∪ v0AllCapBdy Qv`, where
`K_avoid` is closed, `K_avoid ⊆ K_ext ∪ S1.B.swarmRetainedBase S1.ρ l`, and `K_avoid` is strictly
disjoint from `G '' ({Q > 1/16} ×ˢ ClosedD2)`. -/
theorem s32c_sub24_parTor_split_closed_avoid
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hpar : S1.isParTorus l j)
    {K_ext : Set M} (hK_cl : IsClosed K_ext)
    (hK_sub_empty : K_ext ⊆ s24cStage1Obs Qv hLift S1 ∅)
    (hK_tor : K_ext ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆ s24cBaseObs Qv ∅) :
    ∃ K_avoid : Set M,
      IsClosed K_avoid ∧
      K_avoid ⊆ K_ext ∪ S1.B.swarmRetainedBase S1.ρ l ∧
      K_ext ∪ S1.B.swarmRetainedBase S1.ρ l ⊆ K_avoid ∪ v0AllCapBdy Qv ∧
      ∀ θ φ : BoundaryS1, (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
        ∀ v : ClosedD2, (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ K_avoid := by
  have hRet_cl : IsClosed (S1.B.swarmRetainedBase S1.ρ l) := by
    have : CompactSpace StandardHandle :=
      @instCompactSpaceProd _ _ _ _
        (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1))
        (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1))
    have hcl : IsClosed {p : StandardHandle | ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} := by
      have hEq : {p : StandardHandle | ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} =
          ⋂ m : Fin (S1.C l).g, {p : StandardHandle | (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} := by
        ext p; simp
      rw [hEq]
      exact isClosed_iInter fun m =>
        isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
    exact ((hcl.isCompact.image isEmbedding_handleToEuc4.continuous).image
      (s24c_baseF_continuous S1 l)).isClosed
  have hFor_cl : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, (S1.T m.1).stage.toThickened.thickening) :=
    ((s24c_stage1_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
      (S1.T m.1).stage.toThickened.isCompact_thickening.isClosed
  have hOtherTor_cl : IsClosed (⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j},
      (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D) :=
    isClosed_iUnion_of_finite fun j' =>
      (v0_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t l).htor_cd j'.1).continuousOn.mono ((S1.t l).htor_dom j'.1))).isClosed
  let S_other : Set M :=
    (v0Stage4Obs_noCapBdy Qv ∪ extra05E_crescentUnion Qv) ∪
      s24cLocalFillUnion S1 ∪
      (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, (S1.T m.1).stage.toThickened.thickening) ∪
      S1.B.swarmRetainedBase S1.ρ l ∪
      (⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D)
  have hSother_cl : IsClosed S_other :=
    (((((v0Stage4Obs_noCapBdy_isClosed Qv hLift).union (extra05E_crescentUnion_isClosed Qv hLift hFull)).union
      (s24cLocalFillUnion_isClosed S1)).union hFor_cl).union hRet_cl).union hOtherTor_cl
  let K_avoid : Set M := (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l) ∩ S_other
  have hBase_split : ∀ y ∈ s24cBaseObs Qv ∅,
      y ∈ (v0Stage4Obs_noCapBdy Qv ∪ extra05E_crescentUnion Qv) ∪ v0AllCapBdy Qv := by
    rintro y ((hV0 | hCr) | hEmp)
    · rcases hV0 with (((hW | hCol) | hBdy) | hNS)
      · exact Or.inl (Or.inl (Or.inl (Or.inl hW)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hCol)))
      · exact Or.inr hBdy
      · exact Or.inl (Or.inl (Or.inr hNS))
    · exact Or.inl (Or.inr hCr)
    · exact hEmp.elim
  refine ⟨K_avoid, (hK_cl.union hRet_cl).inter hSother_cl, Set.inter_subset_left, ?_, ?_⟩
  · rintro y (hK | hRet)
    · rcases hK_sub_empty hK with (hB | hS1) | hLoc
      · rcases hBase_split y hB with hS | hBdy
        · exact Or.inl ⟨Or.inl hK, Or.inl (Or.inl (Or.inl (Or.inl hS)))⟩
        · exact Or.inr hBdy
      · rcases Set.mem_iUnion.mp hS1 with ⟨m, hm⟩
        by_cases hml : m = l
        · subst hml
          rw [S1.stage1_thickening_eq m] at hm
          rcases hm with hR | hT
          · exact Or.inl ⟨Or.inl hK, Or.inl (Or.inr hR)⟩
          · rcases Set.mem_iUnion.mp hT with ⟨j', hj'⟩
            by_cases hjj' : j' = j
            · subst hjj'
              rcases hBase_split y (hK_tor ⟨hK, hj'⟩) with hS | hBdy
              · exact Or.inl ⟨Or.inl hK, Or.inl (Or.inl (Or.inl (Or.inl hS)))⟩
              · exact Or.inr hBdy
            · exact Or.inl ⟨Or.inl hK, Or.inr (Set.mem_iUnion.mpr ⟨⟨j', hjj'⟩, hj'⟩)⟩
        · exact Or.inl ⟨Or.inl hK, Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩)))⟩
      · exact Or.inl ⟨Or.inl hK, Or.inl (Or.inl (Or.inl (Or.inr hLoc)))⟩
    · exact Or.inl ⟨Or.inr hRet, Or.inl (Or.inr hRet)⟩
  · intro θ φ hgt v ⟨_, hSo⟩
    have hy_tor : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈
        (S1.t l).torusMap j '' modelPuncturedTorus4D :=
      ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨hgt.le, trivial⟩, rfl⟩, rfl⟩
    have hy_S1 : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy_tor⟩)
    rcases hSo with ((((hObsCr | hLoc) | hFor) | hRet) | hOth)
    · exact Set.disjoint_left.mp
        (s32c_sub24_parTor_disj_v0NoCapBdy_crescent Qv hLift hFull hCresc_sub S1 hClearV3 l j hpar)
        hy_tor hObsCr
    · rcases Set.mem_iUnion.mp hLoc with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨j', hj'⟩
      cases hk : S1.kind m j' with
      | parallelTorus => simp [hk] at hj'
      | localFill =>
        simp only [hk] at hj'
        have hnp : ¬ S1.isParTorus m j' := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
        by_cases hml : m = l
        · subst hml
          exact Set.disjoint_left.mp (hClearV3.2.hLoc_disj_own_parTor m j' j hnp hpar) hj' hy_tor
        · exact Set.disjoint_left.mp (hClearV3.2.hLoc_disj_foreign_stage1 m j' l hnp (Ne.symm hml)) hj' hy_S1
    · rcases Set.mem_iUnion.mp hFor with ⟨⟨m, hml⟩, hm⟩
      exact Set.disjoint_left.mp (S1.stage1_pw hml) hm hy_S1
    · exact s32c_stage1_torus_gt_sixteenth_not_mem_base Qv hLift S1 l j hgt v hRet
    · rcases Set.mem_iUnion.mp hOth with ⟨⟨j', hj'ne⟩, hj'⟩
      exact Set.disjoint_left.mp ((S1.t l).htor_pw hj'ne) hj' hy_tor

/-- Obstruction-14-free & `v0AllCapBdy`-free meridian cap factory for Stage-1 torus `(l, j)` along
any clean path `γ` to `torusPuncturedBdry`, using `S24C_04A2.s24c_stage1_torus_meridian_cap_of_baseCap`
and `S24C_04A2.s24c_stage1_straightened_base_meridian_cap`. -/
theorem s32c_sub24_parTor_meridian_cap_empty
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (γ : C(unitInterval, BoundaryS1 × BoundaryS1))
    (hγ_mem : ∀ s : unitInterval, γ s ∈ torusPunctured2D)
    (hγ1 : γ 1 ∈ torusPuncturedBdry)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint K_ext (Set.range (sph l).sphere.core))
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hSph_shell : Set.range (sph l).sphere.core ⊆ U_shell)
    (hK_ret : K_ext ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
      s24cBaseObs Qv ∅ ∪ s24cLocalFillAt S1 l ∪
        ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D)
    (hγ_avoid : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∉ K_ext) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε') • w.1))) ∧
          Disjoint (Set.range D_tor) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  obtain ⟨ownProbe, hS1_own⟩ := hClearV3.1.2.2.2
  have hS1_for : Disjoint (S1.B.swarmRetainedBase S1.ρ l) (sub24_foreignBodyNeckObs Qv l) :=
    probe.hForce_retBase S1 (fun m => (hClearV3.1.1.2.2.2.2.1 m).mono_right hProbe_sub) l
  obtain ⟨Φ, ε_max, hεmax0, _, hΦ_snd, hΦ_out, hΦ_iff, hBall_in, hΦ_Kret, -, -, -, -, -⟩ :=
    s24c_straightened_baseChart_props Qv hLift ownProbe S1 hS1_own l
  have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
  let F := (S1.B.base l).F (S1.ρ l)
  have hBase_avoid_raw : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      F (euc2ProdToEuc4 (u, v.1)) ∈ K_ext →
        F (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := by
    intro u hu1 hstrict v hK
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v)
    have hret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p_u.1 : Euc 2) - (S1.C l).u m‖ := fun m => (hstrict m).le
    have hy_ret : F (euc2ProdToEuc4 (u, v.1)) ∈ S1.B.swarmRetainedBase S1.ρ l :=
      ⟨handleToEuc4 p_u, ⟨p_u, hret, rfl⟩, rfl⟩
    rcases hK_ret ⟨hK, hy_ret⟩ with (((((((hW | hCol) | hCap) | hNS) | hCr) | hEmp) | hLoc) | hTor)
    · exact absurd hW (Set.disjoint_left.mp ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.2.1 hy_ret)
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml
        exact absurd hm (((S1.B.base m).collarOK (S1.ρ m).1 (S1.ρ m).2.1 (S1.ρ m).2.2).1 p_u hu1)
      · exact absurd (Set.image_subset_range _ _ hm)
          (((S1.B.base l).collarOK (S1.ρ l).1 (S1.ρ l).2.1 (S1.ρ l).2.2).2 m (Ne.symm hml) p_u)
    · rcases Set.mem_iUnion.mp hCap with ⟨m, hA | hB⟩
      · rcases hA with ⟨pa, hpa⟩
        have hmem : F (euc2ProdToEuc4 (u, v.1)) ∈ outCaps.toF3S2.clean.carrierUnion :=
          Set.mem_iUnion.mpr ⟨m, Or.inl ⟨pa.1, ((outCaps.toF3S2.clean.capA m).disc.agrees_boundary pa).trans hpa⟩⟩
        exact absurd (hCar_sub hmem) (Set.disjoint_left.mp (hClearV3.1.1.2.2.2.2.1 l) hy_ret)
      · rcases hB with ⟨pa, hpa⟩
        have hmem : F (euc2ProdToEuc4 (u, v.1)) ∈ outCaps.toF3S2.clean.carrierUnion :=
          Set.mem_iUnion.mpr ⟨m, Or.inr ⟨pa.1, ((outCaps.toF3S2.clean.capB m).disc.agrees_boundary pa).trans hpa⟩⟩
        exact absurd (hCar_sub hmem) (Set.disjoint_left.mp (hClearV3.1.1.2.2.2.2.1 l) hy_ret)
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
      by_cases hml : m = l
      · exact hml ▸ hm
      · exact absurd (show F (euc2ProdToEuc4 (u, v.1)) ∈ sub24_foreignBodyNeckObs Qv l from
          Set.mem_iUnion.mpr ⟨⟨m, hml⟩, Or.inr hm⟩) (Set.disjoint_left.mp hS1_for hy_ret)
    · exact absurd (hCresc_sub hCr) (Set.disjoint_left.mp (hClearV3.1.1.2.2.2.2.1 l) hy_ret)
    · exact hEmp.elim
    · rcases Set.mem_iUnion.mp hLoc with ⟨j', hj'⟩
      cases hk : S1.kind l j' with
      | parallelTorus => simp [hk] at hj'
      | localFill =>
        simp only [hk] at hj'
        have hnot : ¬ S1.isParTorus l j' := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
        rcases hj' with ⟨_, ⟨q, hq, rfl⟩, hqEq⟩
        by_cases hlt : ‖(q.1 : Euc 2) - (S1.C l).u j'‖ < (S1.δ l).1 j'
        · exact absurd hy_ret (Set.disjoint_left.mp (hClearV3.2.hLoc_disj_ret l j' hnot)
            ⟨handleToEuc4 q, ⟨q, hlt, rfl⟩, hqEq⟩)
        · have heq_d : ‖(q.1 : Euc 2) - (S1.C l).u j'‖ = (S1.δ l).1 j' := le_antisymm hq (not_lt.mp hlt)
          have hq_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(q.1 : Euc 2) - (S1.C l).u m‖ := fun m => by
            by_cases hmj : m = j'
            · rw [hmj, heq_d]
            · have htri := norm_sub_norm_le ((S1.C l).u j' - (S1.C l).u m) ((S1.C l).u j' - q.1.1)
              rw [show ((S1.C l).u j' - (S1.C l).u m) - ((S1.C l).u j' - q.1.1) = q.1.1 - (S1.C l).u m by abel,
                norm_sub_rev ((S1.C l).u j') q.1.1, heq_d] at htri
              linarith [(S1.C l).size_gap (S1.δ l) (Ne.symm hmj)]
          have hz_eq := ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.1 ⟨q, hq_ret, rfl⟩ ⟨p_u, hret, rfl⟩ hqEq
          have hu_eq : (q.1 : Euc 2) = u := by
            have := congrArg (fun z => (euc4ToEuc2Prod z).1) hz_eq
            simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p_u] using this
          rw [hu_eq] at heq_d; linarith [hstrict j']
    · rcases Set.mem_iUnion.mp hTor with ⟨⟨j', _⟩, hj'⟩
      have hinter : F (euc2ProdToEuc4 (u, v.1)) ∈
          ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 ''
            {p : StandardHandle | ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
            ((S1.t l).torusMap j' '' modelPuncturedTorus4D) := ⟨hy_ret, hj'⟩
      rw [(S1.t l).hbase_inter_torus j'] at hinter
      rcases hinter with ⟨_, ⟨q, hq, rfl⟩, hqEq⟩
      have hq_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(q.1 : Euc 2) - (S1.C l).u m‖ := fun m => by
        by_cases hmj : m = j'
        · rw [hmj, hq]
        · have htri := norm_sub_norm_le ((S1.C l).u j' - (S1.C l).u m) ((S1.C l).u j' - q.1.1)
          rw [show ((S1.C l).u j' - (S1.C l).u m) - ((S1.C l).u j' - q.1.1) = q.1.1 - (S1.C l).u m by abel,
            norm_sub_rev ((S1.C l).u j') q.1.1, hq] at htri
          linarith [(S1.C l).size_gap (S1.δ l) (Ne.symm hmj)]
      have hz_eq := ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.1 ⟨q, hq_ret, rfl⟩ ⟨p_u, hret, rfl⟩ hqEq
      have hu_eq : (q.1 : Euc 2) = u := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).1) hz_eq
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p_u] using this
      have hq_eq : ‖(q.1 : Euc 2) - (S1.C l).u j'‖ = (S1.δ l).1 j' := hq
      rw [hu_eq] at hq_eq; linarith [hstrict j']
  have hBase_avoid : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → u ≠ (ownProbe.x₀ l).1 →
      ∀ v : ClosedD2, F (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))) ∉ K_ext := by
    intro u hu1 hstrict hne v hK
    let u' := euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v.1)))
    have hΦ_eq : Φ.toEquiv (euc2ProdToEuc4 (u, v.1)) = euc2ProdToEuc4 (u', v.1) := by
      ext i; fin_cases i
      · rfl
      · rfl
      · exact congrArg (fun w : Euc 2 => w 0) (hΦ_snd (euc2ProdToEuc4 (u, v.1)))
      · exact congrArg (fun w : Euc 2 => w 1) (hΦ_snd (euc2ProdToEuc4 (u, v.1)))
    have hu'_props : ‖u'‖ < 1 ∧ ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u' - (S1.C l).u m‖ := by
      by_cases hb : u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l)
      · have hb' : u' ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := by
          by_contra hnot'
          have hfix : Φ.toEquiv (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))) = Φ.toEquiv (euc2ProdToEuc4 (u, v.1)) := by
            rw [hΦ_eq]; exact hΦ_out u' v.1 fun h => hnot' h.1
          have huu' : u' = u := by
            have := congrArg euc4FstCLM (hΦ_eq.symm.trans (Φ.toEquiv.injective hfix))
            simpa [euc4FstCLM] using this
          exact hnot' (huu'.symm ▸ hb)
        exact ⟨(hBall_in u' hb').1, fun m => by linarith [(hBall_in u' hb').2 m, ownProbe.hδ₀_pos l]⟩
      · have hfix : Φ.toEquiv (euc2ProdToEuc4 (u, v.1)) = euc2ProdToEuc4 (u, v.1) :=
          hΦ_out u v.1 fun h => hb h.1
        have huu' : u' = u := by
          have := congrArg euc4FstCLM (hΦ_eq.symm.trans hfix)
          simpa [euc4FstCLM] using this
        rw [huu']; exact ⟨hu1, hstrict⟩
    have hNS : F (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := by
      rw [hΦ_eq] at hK ⊢; exact hBase_avoid_raw u' hu'_props.1 hu'_props.2 v hK
    exact hne ((hΦ_iff u v.1 hu1.le (by linarith [mem_closedBall_zero_iff.mp v.2])).mp hNS)
  refine s24c_stage1_torus_meridian_cap_of_baseCap Qv hLift S1 l j γ hγ_mem hγ1
    hK_cl hU_open hγ_avoid (fun s v => hS1_shell (by
      rw [S1.stage1_thickening_eq l]
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, torusThickMap (γ s).1.1 (γ s).2.1 v.1,
        ⟨(γ s, v), ⟨hγ_mem s, trivial⟩, rfl⟩, rfl⟩))) ?_
  dsimp only
  let z_s : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨γ 1, hγ1⟩
  let u_s : Euc 2 := (S1.C l).u j + (S1.δ l).1 j • z_s.1
  have hu_s_lt1 : ‖u_s‖ < 1 := by
    have htri := norm_add_le ((S1.C l).u j) ((S1.δ l).1 j • z_s.1)
    rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le,
      norm_eq_one_of_boundaryS1 z_s, mul_one] at htri
    linarith [(S1.C l).size_in (S1.δ l) j]
  have hu_s_other : ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u_s - (S1.C l).u m‖ := fun m hmj => by
    have hd : ‖u_s - (S1.C l).u j‖ = (S1.δ l).1 j := by
      dsimp only [u_s]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le,
        norm_eq_one_of_boundaryS1 z_s, mul_one]
    have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) (u_s - (S1.C l).u j)
    rw [show ((S1.C l).u m - (S1.C l).u j) - (u_s - (S1.C l).u j) = (S1.C l).u m - u_s by abel,
      norm_sub_rev ((S1.C l).u m) u_s, hd] at htri
    linarith [(S1.C l).size_gap (S1.δ l) hmj]
  let m_other : ℝ :=
    if h : (Finset.univ.filter (· ≠ j) : Finset (Fin (S1.C l).g)).Nonempty then
      ((Finset.univ.filter (· ≠ j)).image fun m => ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m).min' (h.image _)
    else 1
  have hmo0 : 0 < m_other := by
    dsimp only [m_other]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨m, hmF, rfl⟩
      linarith [hu_s_other m (Finset.mem_filter.mp hmF).2]
    · exact zero_lt_one
  let t_lim : ℝ := min (ownProbe.δ₀ l) (min ((1 - ‖u_s‖) / 2) (m_other / 2))
  have htlim0 : 0 < t_lim := lt_min (ownProbe.hδ₀_pos l) (lt_min (by linarith) (half_pos hmo0))
  refine ⟨t_lim, htlim0, fun t ht0 htt => ?_⟩
  let u₀ : Euc 2 := u_s + t • z_s.1
  have hu₀_lt1 : ‖u₀‖ < 1 := by
    have htri := norm_add_le u_s (t • z_s.1)
    rw [norm_smul, Real.norm_of_nonneg ht0.le, norm_eq_one_of_boundaryS1 z_s, mul_one] at htri
    have ht1 : t ≤ (1 - ‖u_s‖) / 2 := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hu₀_j : ‖u₀ - (S1.C l).u j‖ = (S1.δ l).1 j + t := by
    have hEq : u₀ - (S1.C l).u j = ((S1.δ l).1 j + t) • z_s.1 := by
      dsimp only [u₀, u_s]; rw [add_smul]; abel
    rw [hEq, norm_smul, Real.norm_of_nonneg (by linarith [(S1.C l).size_pos (S1.δ l) j]),
      norm_eq_one_of_boundaryS1 z_s, mul_one]
  have hu₀_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u₀ - (S1.C l).u m‖ := fun m => by
    by_cases hmj : m = j
    · subst hmj; linarith
    · have hmemF : m ∈ (Finset.univ.filter (· ≠ j) : Finset (Fin (S1.C l).g)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmj⟩
      have hne : (Finset.univ.filter (· ≠ j) : Finset (Fin (S1.C l).g)).Nonempty := ⟨m, hmemF⟩
      have hmle : m_other ≤ ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m := by
        dsimp only [m_other]; simp only [hne, ↓reduceDIte]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmemF)
      have ht2 : t ≤ m_other / 2 := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
      have htri := norm_sub_norm_le (u_s - (S1.C l).u m) (-(t • z_s.1))
      rw [sub_neg_eq_add, show u_s - (S1.C l).u m + t • z_s.1 = u₀ - (S1.C l).u m by dsimp only [u₀]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg ht0.le, norm_eq_one_of_boundaryS1 z_s, mul_one] at htri
      linarith
  have hu₀_notBall : u₀ ∉ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := fun hb => by
    have ht0' : t ≤ ownProbe.δ₀ l := htt.trans (min_le_left _ _)
    linarith [(hBall_in u₀ hb).2 j, hu₀_j]
  have hu₀_ne : u₀ ≠ (ownProbe.x₀ l).1 := fun hEq =>
    hu₀_notBall (hEq ▸ Metric.mem_ball_self (by linarith [ownProbe.hδ₀_pos l]))
  have hΦ_fix : ∀ v : Euc 2, Φ.toEquiv (euc2ProdToEuc4 (u₀, v)) = euc2ProdToEuc4 (u₀, v) :=
    fun v => hΦ_out u₀ v fun h => hu₀_notBall h.1
  constructor
  · intro v
    refine ⟨by rw [← hΦ_fix v.1]; exact hBase_avoid u₀ hu₀_lt1 hu₀_ret hu₀_ne v,
      hS1_shell (hRet_sub_S1 ⟨euc2ProdToEuc4 (u₀, v.1),
        ⟨(⟨u₀, mem_closedBall_zero_iff.mpr hu₀_lt1.le⟩, v), fun m => (hu₀_ret m).le, rfl⟩, rfl⟩)⟩
  · obtain ⟨ε_b, hεb0, hDb⟩ :=
      s24c_stage1_straightened_base_meridian_cap Qv hLift ownProbe S1 hS1_own l (sph l)
        Φ ε_max hεmax0 hΦ_snd hΦ_out hΦ_iff hΦ_Kret hK_cl hU_open hSph_avoid.symm hSph_shell
        hBase_avoid (hRet_sub_S1.trans hS1_shell) hu₀_lt1 hu₀_ret hu₀_ne
    refine ⟨ε_b, hεb0, fun ε' hε'0 hε'le => ?_⟩
    obtain ⟨D_b, hDb_bdy, hDb_disj, hDb_sh⟩ := hDb ε' hε'0 hε'le
    exact ⟨D_b, fun w => (hDb_bdy w).trans (congrArg F (hΦ_fix ((1 + ε') • w.1))), hDb_disj, hDb_sh⟩

end ParTorusSplitAndCaps

/-! ## Section 2: Unconditional `Sub24ParTorStepEmptyExact` & FULL `Sub2.4` Closure (`k = 0`) -/

section CloseSub24EmptyExact

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma s32c_sub24_radial_proj_unit_dist (v : Euc 2) (r_max : ℝ) (hr : 0 ≤ r_max) (hv : ‖v‖ ≤ 1 + r_max) :
    ∃ v' : Euc 2, ‖v'‖ ≤ 1 ∧ dist v v' ≤ r_max := by
  by_cases h1 : ‖v‖ ≤ 1
  · exact ⟨v, h1, by simpa using hr⟩
  · push Not at h1
    have hpos : 0 < ‖v‖ := by linarith
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    · rw [dist_eq_norm, show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
        Real.norm_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1.le),
        sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
      linarith

private lemma s32c_sub24_torus_ex_etaQ
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_fc : Set M} (hKfc_cl : IsClosed K_fc)
    (hKfc_disj : Disjoint K_fc (S1.B.swarmRetainedBase S1.ρ l)) :
    ∃ η_Q : ℝ, 0 < η_Q ∧ η_Q < 1 / 32 ∧
      ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
        ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q →
        ∀ v : ClosedD2, (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ K_fc := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let mkP : (BoundaryS1 × BoundaryS1) × ClosedD2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2.1
  have hmkP_c : Continuous mkP := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  let Qfn : BoundaryS1 × BoundaryS1 → ℝ := fun q =>
    ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
  have hQfn_c : Continuous Qfn :=
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)
  let W_s : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
    mkP ⁻¹' ((S1.t l).torusOpenDom j ∩ (S1.t l).torusMap j ⁻¹' K_fcᶜ)
  have hWs_open : IsOpen W_s :=
    (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
      hKfc_cl.isOpen_compl).preimage hmkP_c
  let S_bad : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
    {p | (1 / 16 : ℝ) ≤ Qfn p.1} ∩ W_sᶜ
  have hSbad_cpt : IsCompact S_bad :=
    isCompact_univ.of_isClosed_subset
      ((isClosed_le continuous_const (hQfn_c.comp continuous_fst)).inter hWs_open.isClosed_compl)
      (Set.subset_univ _)
  by_cases hne : S_bad.Nonempty
  · let imgQ : Set ℝ := (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => Qfn p.1) '' S_bad
    have himg_cpt : IsCompact imgQ := hSbad_cpt.image (hQfn_c.comp continuous_fst)
    obtain ⟨p_min, hp_min, hp_eq⟩ := himg_cpt.sInf_mem (hne.image _)
    have hgt : (1 / 16 : ℝ) < Qfn p_min.1 := lt_of_le_of_ne hp_min.1 fun hEq => by
      have hbd : p_min.1 ∈ torusPuncturedBdry := hEq.symm
      have hdom : mkP p_min ∈ (S1.t l).torusOpenDom j :=
        (S1.t l).htor_dom j ⟨p_min, ⟨hbd.ge, trivial⟩, rfl⟩
      have hmem : (S1.t l).torusMap j (mkP p_min) ∈ S1.B.swarmRetainedBase S1.ρ l :=
        s32c_stage1_torus_seam_mem_base Qv hLift S1 l j hbd p_min.2
      exact hp_min.2 ⟨hdom, fun hK => Set.disjoint_left.mp hKfc_disj hK hmem⟩
    let η_Q : ℝ := min (1 / 64 : ℝ) ((Qfn p_min.1 - 1 / 16) / 4)
    refine ⟨η_Q, lt_min (by norm_num) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by norm_num),
      fun θ φ hq hQle v hmem => ?_⟩
    have hnotW : ((θ, φ), v) ∉ W_s := fun hW => hW.2 hmem
    have hmin_le : Qfn p_min.1 ≤ Qfn (θ, φ) := by
      dsimp only at hp_eq
      rw [hp_eq]
      exact csInf_le himg_cpt.bddBelow ⟨((θ, φ), v), ⟨hq, hnotW⟩, rfl⟩
    have hη_le : η_Q ≤ (Qfn p_min.1 - 1 / 16) / 4 := min_le_right _ _
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 64, by norm_num, by norm_num, fun θ φ hq _ v hmem => ?_⟩
    exact Set.eq_empty_iff_forall_notMem.mp hne ((θ, φ), v) ⟨hq, fun hW => hW.2 hmem⟩

set_option maxHeartbeats 2400000 in
/-- **UNCONDITIONAL `Sub24ParTorStepEmptyExact` (`s32c_sub24_parTorStep_empty_exact`)**:
Discharges `Sub24_05D3.Sub24ParTorStepEmptyExact` character-for-character using
`S32C_08A1.s32c_sub24_clear_twoWalls_bAbB_free`, `S32C_06C1.s32c_resmooth_transv_on_lens`,
`S24C_06B1.s24c_parTorus_trimmed_pushdown_twoWall`, `S24C_06A1.s24c_parTorus_punctured_square_path_to_seam`,
`s32c_sub24_parTor_meridian_cap_empty`, and `R2B_05B4A.r2b_lift_meridian_cap_radius`! -/
theorem s32c_sub24_parTorStep_empty_exact
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅) :
    Sub24ParTorStepEmptyExact η_fill Qv hLift S1 sph := by
  classical
  intro l j hpar p₀ ρ_c Φ_col hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
    hS1_shell hSph_shell K_ext hK_cl hBase_sub_K hK_sub_empty hSph_avoid hK_ret hK_tor
    f hf_cont hf_bdry hf_disj hf_shell
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  cases hkind_eq : S1.kind l j with
  | localFill =>
    exact False.elim (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hkind_eq] at hpar)
  | parallelTorus m sgn α_par ρ_par hα hρ0 hρ hA hB =>
    let R_W := extra05_r1SlabClearRadius η_fill
    have hc : (0 : ℝ) < 2 / 5 := by norm_num
    have hL : (0 : ℝ) ≤ 1 / 12 := by norm_num
    have hcL : 2 * (2 / 5 : ℝ) + (2 / 5 : ℝ) * (1 / 12 : ℝ) ≤ 1 := by norm_num
    have hη_lip := s24c_r1SlabClear_lipschitz η_fill
    let U_shell : Set M := {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * R_W (r p₀)}
    have hU_open : IsOpen U_shell :=
      isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
    let G := (S1.t l).torusMap j
    let UG := (S1.t l).torusOpenDom j
    let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
    have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
    let Qfn : BoundaryS1 × BoundaryS1 → ℝ := fun q =>
      ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
    have hQfn_c : Continuous Qfn :=
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)
    have hTor_sub_S1 : G '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]
      exact (Set.subset_iUnion (fun j' => (S1.t l).torusMap j' '' modelPuncturedTorus4D) j).trans Set.subset_union_right
    have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
    have hCapBdy_sub_K : v0AllCapBdy Qv ⊆ K_ext := fun y hy =>
      hBase_sub_K (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hy)))))
    -- Step 1: Split `K_ext ∪ retBase` into `K_avoid ∪ v0AllCapBdy Qv`!
    obtain ⟨K_avoid, hKav_cl, hKav_sub, hK_sub_av, hTor_int_avoid⟩ :=
      s32c_sub24_parTor_split_closed_avoid Qv hLift hFull hCresc_sub S1 hClearV3 l j hpar
        hK_cl hK_sub_empty hK_tor
    have hK_eq_sub : K_avoid ∪ v0AllCapBdy Qv ⊆ K_ext ∪ S1.B.swarmRetainedBase S1.ρ l :=
      Set.union_subset hKav_sub (hCapBdy_sub_K.trans Set.subset_union_left)
    have hKext_sub_emp : K_ext ∪ S1.B.swarmRetainedBase S1.ρ l ⊆ s24cStage1Obs Qv hLift S1 ∅ :=
      Set.union_subset hK_sub_empty fun y hR => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hRet_sub_S1 hR⟩))
    have hΦ_disj_Kav : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
        (K_avoid ∪ v0AllCapBdy Qv) :=
      hΦ_disj.mono_right (hK_eq_sub.trans hKext_sub_emp)
    have hΦ_disj_S1 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
        (S1.T l).stage.toThickened.thickening :=
      hΦ_disj.mono_right fun y hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩))
    -- Step 2: Two-wall (`v0AllCapBdy Qv`-free) parallel-torus clearing via `S32C_08A1`!
    obtain ⟨α₁, α_s, ε_w, hα₁0, hα₁_lt, hαs_lt, hεw0, _, hWallFree_w,
        f_w, hfw_cont, hfw_bdry, hfw_disj, hfw_shell, hfw_noWall⟩ :=
      s32c_sub24_clear_twoWalls_bAbB_free Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
        S1 hClearV3.1.1.2.2.1 hClearV3.1.2.1 l j m sgn α_par ρ_par hα hρ0 hρ hA hB hkind_eq
        hc hL hcL hη_lip hKav_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
        hΦ_disj_Kav (hΦ_disj_S1.mono_right hTor_sub_S1) hΦ_shell
        hf_cont hf_bdry (hf_disj.mono_right hK_eq_sub) hf_shell
        (fun θ φ v hgt => ⟨hTor_int_avoid θ φ (by linarith) v,
          hS1_shell (hTor_sub_S1 ⟨torusThickMap θ.1 φ.1 v.1,
            ⟨((θ, φ), v), ⟨by change (1 / 16 : ℝ) ≤ _; linarith, trivial⟩, rfl⟩, rfl⟩)⟩)
    -- Step 3: Collar radii `ρ'`, `K_col`, `η_Q`, `ε_inj`, `ε_tr`, `ε_wc`!
    let ρ' : ℝ := ρ_c / 2
    have hρ'0 : 0 < ρ' := half_pos hρc0
    have hρ'1 : ρ' < 1 / 4 := by dsimp only [ρ']; linarith
    have hcth_sub : Metric.cthickening ρ' parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.cthickening_subset_thickening' hρc0 (half_lt_self hρc0) parabLensBdry4D
    have hth'_sub : Metric.thickening ρ' parabLensBdry4D ⊆ Metric.cthickening ρ' parabLensBdry4D :=
      Metric.thickening_subset_cthickening ρ' parabLensBdry4D
    let K_col : Set M := Φ_col '' Metric.cthickening ρ' parabLensBdry4D
    have hKcol_cl : IsClosed K_col :=
      (isCompact_parabLensBdry4D.cthickening.image_of_continuousOn (hΦ_sm.continuousOn.mono hcth_sub)).isClosed
    have hKcol_disj_S1 : Disjoint K_col (S1.T l).stage.toThickened.thickening :=
      hΦ_disj_S1.mono_left (Set.image_mono hcth_sub)
    have hKcol_disj_Kav : Disjoint K_col (K_avoid ∪ v0AllCapBdy Qv) :=
      hΦ_disj_Kav.mono_left (Set.image_mono hcth_sub)
    obtain ⟨η_Q, hηQ0, _, hηQ_seam⟩ :=
      s32c_sub24_torus_ex_etaQ Qv hLift S1 l j
        ((isCompact_parabLens2D.image_of_continuousOn hfw_cont).isClosed.union hKcol_cl)
        (Disjoint.union_left
          (hfw_disj.mono_right (Set.subset_union_right.trans hK_sub_av))
          (hKcol_disj_S1.mono_right hRet_sub_S1))
    obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ :=
      r2b_injOn_open_nhds_of_compact ((S1.t l).htor_open j) v0_isCompact_modelPuncturedTorus4D
        ((S1.t l).htor_dom j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
    have hEx_eps_inj : ∃ ε_inj : ℝ, 0 < ε_inj ∧ ε_inj ≤ 1 / 8 ∧
        mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_inj)) ⊆
          Metric.thickening r_inj modelPuncturedTorus4D := by
      have hK0_cpt : IsCompact (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) 1) :=
        (isCompact_univ.of_isClosed_subset (isClosed_le continuous_const hQfn_c) (Set.subset_univ _)).prod
          (isCompact_closedBall (0 : Euc 2) 1)
      have hK0_sub : torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) 1 ⊆
          mkT ⁻¹' Metric.thickening r_inj modelPuncturedTorus4D := by
        rintro ⟨⟨θ, φ⟩, v⟩ ⟨hq, hv⟩
        exact Metric.self_subset_thickening hrinj0 modelPuncturedTorus4D
          ⟨((θ, φ), ⟨v, hv⟩), ⟨hq, trivial⟩, rfl⟩
      obtain ⟨δ, hδ0, hδ_sub⟩ := hK0_cpt.exists_thickening_subset_open
        (Metric.isOpen_thickening.preimage hmkT_c) hK0_sub
      refine ⟨min (1 / 8 : ℝ) (δ / 4), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
      obtain ⟨v', hv'1, hdv⟩ := s32c_sub24_radial_proj_unit_dist v (2 * min (1 / 8 : ℝ) (δ / 4))
        (by positivity) (mem_closedBall_zero_iff.mp hv)
      refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨((θ, φ), v'), ⟨hq, mem_closedBall_zero_iff.mpr hv'1⟩, ?_⟩)
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      have : min (1 / 8 : ℝ) (δ / 4) ≤ δ / 4 := min_le_right _ _
      linarith
    obtain ⟨ε_inj, hεinj0, hεinj8, hεinj_sub⟩ := hEx_eps_inj
    have hEx_trim_eps : ∃ ε_tr : ℝ, 0 < ε_tr ∧ ε_tr ≤ ε_inj ∧
        G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ Qfn q} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε_tr))) ⊆ U_shell ∩ (K_avoid ∪ K_col)ᶜ := by
      let S_tr : Set (BoundaryS1 × BoundaryS1) := {q | 1 / 16 + η_Q / 2 ≤ Qfn q}
      have hStr_cpt : IsCompact S_tr :=
        isCompact_univ.of_isClosed_subset (isClosed_le continuous_const hQfn_c) (Set.subset_univ _)
      let W_tr : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
        mkT ⁻¹' (UG ∩ G ⁻¹' (U_shell ∩ (K_avoid ∪ K_col)ᶜ))
      have hWtr_open : IsOpen W_tr :=
        (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
          (hU_open.inter (hKav_cl.union hKcol_cl).isOpen_compl)).preimage hmkT_c
      have hK_sub : S_tr ×ˢ Metric.closedBall (0 : Euc 2) 1 ⊆ W_tr := by
        rintro ⟨⟨θ, φ⟩, v⟩ ⟨hq, hv⟩
        have hq' : 1 / 16 + η_Q / 2 ≤ Qfn (θ, φ) := hq
        have hq16 : (1 / 16 : ℝ) ≤ Qfn (θ, φ) := by linarith
        have hy_tor : G (torusThickMap θ.1 φ.1 v) ∈ G '' modelPuncturedTorus4D :=
          ⟨torusThickMap θ.1 φ.1 v, ⟨((θ, φ), ⟨v, hv⟩), ⟨hq16, trivial⟩, rfl⟩, rfl⟩
        refine ⟨(S1.t l).htor_dom j ⟨((θ, φ), ⟨v, hv⟩), ⟨hq16, trivial⟩, rfl⟩,
          hS1_shell (hTor_sub_S1 hy_tor), ?_⟩
        rintro (hKa | hKc)
        · exact hTor_int_avoid θ φ (by linarith) ⟨v, hv⟩ hKa
        · exact Set.disjoint_left.mp hKcol_disj_S1 hKc (hTor_sub_S1 hy_tor)
      obtain ⟨δ, hδ0, hδ_sub⟩ := (hStr_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open
        hWtr_open hK_sub
      let ε_tr : ℝ := min ε_inj (δ / 4)
      refine ⟨ε_tr, lt_min hεinj0 (by positivity), min_le_left _ _, ?_⟩
      rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩
      obtain ⟨v', hv'1, hdv⟩ := s32c_sub24_radial_proj_unit_dist v (2 * ε_tr) (by positivity)
        (mem_closedBall_zero_iff.mp hv)
      exact (hδ_sub (Metric.mem_thickening_iff.mpr ⟨((θ, φ), v'), ⟨hq, mem_closedBall_zero_iff.mpr hv'1⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        have : ε_tr ≤ δ / 4 := min_le_right _ _; linarith⟩)).2
    obtain ⟨ε_tr, hεtr0, hεtr_inj, hNtrim_ok⟩ := hEx_trim_eps
    let α_mid : ℝ := (α₁ + α_s) / 2
    have hα₁_mid : α₁ < α_mid := by dsimp only [α_mid]; linarith
    have hαmid_s : α_mid < α_s := by dsimp only [α_mid]; linarith
    let S_w : Set (BoundaryS1 × BoundaryS1) :=
      {q | q ∈ torusPunctured2D ∧
        (r2bThetaAbsAlphaClamped q.1.1 ≤ α_mid ∨ r2bThetaAbsAlphaClamped q.2.1 ≤ α_mid)}
    have hSw_cpt : IsCompact S_w :=
      isCompact_univ.of_isClosed_subset
        ((isClosed_le continuous_const hQfn_c).inter
          ((isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_fst) continuous_const).union
            (isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_snd) continuous_const)))
        (Set.subset_univ _)
    have hEx_eps_wallCol : ∃ ε_wc : ℝ, 0 < ε_wc ∧
        Disjoint K_col (G '' (mkT '' (S_w ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_wc)))) := by
      let W_wc : Set ((BoundaryS1 × BoundaryS1) × Euc 2) := mkT ⁻¹' (UG ∩ G ⁻¹' K_colᶜ)
      have hWwc_open : IsOpen W_wc :=
        (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
          hKcol_cl.isOpen_compl).preimage hmkT_c
      have hSw_sub : S_w ×ˢ Metric.closedBall (0 : Euc 2) 1 ⊆ W_wc := by
        rintro ⟨⟨θ, φ⟩, v⟩ ⟨⟨hq, _⟩, hv⟩
        exact ⟨(S1.t l).htor_dom j ⟨((θ, φ), ⟨v, hv⟩), ⟨hq, trivial⟩, rfl⟩, fun hc =>
          Set.disjoint_left.mp hKcol_disj_S1 hc
            (hTor_sub_S1 ⟨torusThickMap θ.1 φ.1 v, ⟨((θ, φ), ⟨v, hv⟩), ⟨hq, trivial⟩, rfl⟩, rfl⟩)⟩
      obtain ⟨δ, hδ0, hδ_sub⟩ := (hSw_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open
        hWwc_open hSw_sub
      refine ⟨δ / 4, by positivity, ?_⟩
      rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩
      obtain ⟨v', hv'1, hdv⟩ := s32c_sub24_radial_proj_unit_dist v (2 * (δ / 4)) (by positivity)
        (mem_closedBall_zero_iff.mp hv)
      exact (hδ_sub (Metric.mem_thickening_iff.mpr ⟨((θ, φ), v'), ⟨hq, mem_closedBall_zero_iff.mpr hv'1⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; linarith⟩)).2 hy
    obtain ⟨ε_wc, hεwc0, hKcol_disj_wall⟩ := hEx_eps_wallCol
    let ε : ℝ := min (min ε_tr (ε_w / 2)) ε_wc
    have hε0 : 0 < ε := lt_min (lt_min hεtr0 (half_pos hεw0)) hεwc0
    have hε_tr : ε ≤ ε_tr := (min_le_left _ _).trans (min_le_left _ _)
    have hε_w : 2 * ε ≤ ε_w := by have : ε ≤ ε_w / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
    have hε_wc : ε ≤ ε_wc := min_le_right _ _
    have hε_inj : ε ≤ ε_inj := hε_tr.trans hεtr_inj
    have hε_half : ε < 1 / 2 := by linarith
    have hFull_sub : mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ UG :=
      ((Set.image_mono (Set.prod_mono Set.Subset.rfl (Metric.closedBall_subset_closedBall (by linarith)))).trans
        hεinj_sub).trans hrinj_sub
    have hFull_inj : Set.InjOn G (mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
      hrinj.mono ((Set.image_mono (Set.prod_mono Set.Subset.rfl
        (Metric.closedBall_subset_closedBall (by linarith)))).trans hεinj_sub)
    -- Step 4: Re-smooth `f_w` transverse to `G` on `{Q ≥ 1/16 + η_Q}`, keeping `K_avoid ∪ v0AllCapBdy ∪ K_seam ∪ K_wall_cl` clear!
    let K_seam : Set M := G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 |
      q ∈ torusPunctured2D ∧ Qfn q ≤ 1 / 16 + 2 * η_Q} ×ˢ Metric.closedBall (0 : Euc 2) 1))
    have hKseam_cl : IsClosed K_seam := by
      have hS_cpt : IsCompact {q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧ Qfn q ≤ 1 / 16 + 2 * η_Q} :=
        isCompact_univ.of_isClosed_subset
          ((isClosed_le continuous_const hQfn_c).inter (isClosed_le hQfn_c continuous_const)) (Set.subset_univ _)
      refine ((hS_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image hmkT_c |>.image_of_continuousOn
        (((S1.t l).htor_cd j).continuousOn.mono ?_)).isClosed
      rintro _ ⟨⟨q, v⟩, ⟨⟨hq, _⟩, hv⟩, rfl⟩
      exact hFull_sub ⟨(q, v), ⟨hq, Metric.closedBall_subset_closedBall (by linarith) hv⟩, rfl⟩
    let K_wall_cl : Set M := G '' (mkT '' (S_w ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))
    have hKwall_cl : IsClosed K_wall_cl := by
      refine ((hSw_cpt.prod (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε))).image hmkT_c |>.image_of_continuousOn
        (((S1.t l).htor_cd j).continuousOn.mono ?_)).isClosed
      rintro _ ⟨⟨q, v⟩, ⟨⟨hq, _⟩, hv⟩, rfl⟩
      exact hFull_sub ⟨(q, v), ⟨hq, hv⟩, rfl⟩
    let S_cov : Set (BoundaryS1 × BoundaryS1) := {q | 1 / 16 + η_Q ≤ Qfn q}
    have hScov_cpt : IsCompact S_cov :=
      isCompact_univ.of_isClosed_subset (isClosed_le continuous_const hQfn_c) (Set.subset_univ _)
    obtain ⟨B_tr, surf_tr, hsurf_sm, hsurf_cov⟩ :=
      r2b_torus_local_transv_cover ((S1.t l).htor_open j) ((S1.t l).htor_cd j) hScov_cpt fun q hq =>
        hFull_sub ⟨(q, 0), ⟨by change (1 / 16 : ℝ) ≤ Qfn q; linarith [show 1 / 16 + η_Q ≤ Qfn q from hq],
          mem_closedBall_zero_iff.mpr (by simp; linarith)⟩, rfl⟩
    let Q_core : Set M := G '' ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' S_cov)
    have hQcore_cl : IsClosed Q_core := by
      have hc0 : Continuous (fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) :=
        hmkT_c.comp (continuous_id.prodMk continuous_const)
      refine ((hScov_cpt.image hc0).image_of_continuousOn (((S1.t l).htor_cd j).continuousOn.mono ?_)).isClosed
      rintro _ ⟨q, hq, rfl⟩
      exact hFull_sub ⟨(q, 0), ⟨by change (1 / 16 : ℝ) ≤ Qfn q; linarith [show 1 / 16 + η_Q ≤ Qfn q from hq],
        mem_closedBall_zero_iff.mpr (by simp; linarith)⟩, rfl⟩
    have hΦ'_disj_Kfull : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D)
        (K_avoid ∪ v0AllCapBdy Qv ∪ K_seam ∪ K_wall_cl) := by
      rw [Set.disjoint_left]; rintro y hy (((hKa | hKb) | hSm) | hWl)
      · exact Set.disjoint_left.mp hKcol_disj_Kav (Set.image_mono hth'_sub hy) (Or.inl hKa)
      · exact Set.disjoint_left.mp hKcol_disj_Kav (Set.image_mono hth'_sub hy) (Or.inr hKb)
      · rcases hSm with ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hq, hqle⟩, hv⟩, rfl⟩, rfl⟩
        exact hηQ_seam θ φ hq hqle ⟨v, hv⟩ (Or.inr (Set.image_mono hth'_sub hy))
      · exact Set.disjoint_left.mp hKcol_disj_wall (Set.image_mono hth'_sub hy)
          (Set.image_mono (Set.image_mono (Set.prod_mono Set.Subset.rfl
            (Metric.closedBall_subset_closedBall (by linarith)))) hWl)
    have hΦ'_disj_Q : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D) Q_core := by
      rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨θ, φ⟩, hq, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp hKcol_disj_S1 (Set.image_mono hth'_sub hy)
        (hTor_sub_S1 ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩),
          ⟨by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith [show 1 / 16 + η_Q ≤ Qfn (θ, φ) from hq], trivial⟩, rfl⟩, rfl⟩)
    obtain ⟨f_sm, U_f, hUf_open, hLens_Uf, hf_cd, hf_sm_bdry, hf_sm_disj, hf_sm_shell, hf_sm_tr, -⟩ :=
      s32c_resmooth_transv_on_lens P.continuous_r hc hL hcL hη_lip
        (((hKav_cl.union (v0AllCapBdy_isClosed Qv)).union hKseam_cl).union hKwall_cl)
        hρ'0 hρ'1
        (hΦ_sm.mono (hth'_sub.trans hcth_sub))
        (hΦ_inj.mono (hth'_sub.trans hcth_sub))
        (fun z hz => hΦ_bij z (hcth_sub (hth'_sub hz)))
        hΦ'_disj_Kfull
        (fun y hy => hΦ_shell y (Set.image_mono (hth'_sub.trans hcth_sub) hy))
        hfw_cont hfw_bdry
        (Disjoint.union_right (Disjoint.union_right hfw_disj (by
          rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hq, hqle⟩, hv⟩, rfl⟩, rfl⟩
          exact hηQ_seam θ φ hq hqle ⟨v, hv⟩ (Or.inl hy))) (by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨_, halp⟩, hv⟩, rfl⟩, hEq⟩
          exact hfw_noWall p hp θ φ v
            (halp.imp (fun h => lt_of_le_of_lt h hαmid_s) (fun h => lt_of_le_of_lt h hαmid_s))
            ((mem_closedBall_zero_iff.mp hv).trans (by linarith)) hEq.symm))
        hfw_shell zero_lt_one hQcore_cl hΦ'_disj_Q hsurf_sm
    -- Step 5: Two-wall-guarded trimmed torus push-down via `S24C_06B1.s24c_parTorus_trimmed_pushdown_twoWall`!
    have hNtrim_sub_ok : G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ Qfn q} ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell ∩ (K_avoid ∪ K_col)ᶜ :=
      (Set.image_mono (Set.image_mono (Set.prod_mono Set.Subset.rfl
        (Metric.closedBall_subset_closedBall (by linarith))))).trans hNtrim_ok
    have hNoWall_sm : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        (r2bThetaAbsAlphaClamped θ.1 ≤ α_mid ∨ r2bThetaAbsAlphaClamped φ.1 ≤ α_mid) →
        ‖v‖ ≤ 1 + 2 * ε → f_sm p ≠ G (torusThickMap θ.1 φ.1 v) := by
      intro p hp θ φ v hor hv hEq
      have hq_mem : (θ, φ) ∈ torusPunctured2D := by
        change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
        rcases hor with hθ | hφ
        · have := s32c_norm_sub_e0_gt_quarter_of_absAlpha_lt_quarter (θ := θ) (by linarith)
          nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
        · have := s32c_norm_sub_e0_gt_quarter_of_absAlpha_lt_quarter (θ := φ) (by linarith)
          nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
      exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
        (Or.inr ⟨torusThickMap θ.1 φ.1 v, ⟨((θ, φ), v), ⟨⟨hq_mem, hor⟩, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, hEq.symm⟩)
    obtain ⟨f', hf'_cont, hf'_bdry, hf'_disj, hf'_shell⟩ :=
      s24c_parTorus_trimmed_pushdown_twoWall ((S1.t l).htor_open j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j)
        hηQ0 hε0 hε_half hα₁_mid hFull_sub hFull_inj hUf_open hLens_Uf hf_cd
        (K_avoid := K_avoid) (K_wallBad := v0AllCapBdy Qv) (U_shell := U_shell)
        (hf_sm_disj.mono_right (Set.subset_union_left.trans Set.subset_union_left))
        (by rintro _ ⟨p, hp, rfl⟩; exact hf_sm_shell p hp)
        (Set.disjoint_left.mpr fun _ hy hK => (hNtrim_sub_ok hy).2 (Or.inl hK))
        (fun _ hy => (hNtrim_sub_ok hy).1)
        (fun θ φ hαθ hαφ hq v hv => (hWallFree_w θ φ hαθ hαφ hq v (hv.trans (by linarith))).2)
        hNoWall_sm
        (Set.disjoint_left.mpr fun _ ⟨p, hpB, hfp⟩ hy => (hNtrim_sub_ok hy).2 (Or.inr (by
          rw [← hfp, hf_sm_bdry p hpB]
          exact ⟨_, Metric.self_subset_cthickening parabLensBdry4D ⟨by simp, by simp, hpB.1, hpB.2⟩, rfl⟩)))
        (fun p hp θ φ v hq hqlt hEq =>
          Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
            (Or.inl (Or.inr ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v.1), ⟨⟨hq, by linarith⟩, v.2⟩, rfl⟩, hEq.symm⟩)))
        (fun p hp θ φ hq hEq => by
          by_contra hle; push Not at hle
          exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
            (Or.inl (Or.inr ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), 0), ⟨⟨hq, by linarith⟩,
              mem_closedBall_self zero_le_one⟩, rfl⟩, hEq.symm⟩)))
        (fun p hp θ φ hq hEq => by
          have hqgt : 1 / 16 + η_Q < Qfn (θ, φ) := by
            by_contra hle; push Not at hle
            exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
              (Or.inl (Or.inr ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), 0), ⟨⟨hq, by linarith⟩,
                mem_closedBall_self zero_le_one⟩, rfl⟩, hEq.symm⟩))
          exact hsurf_cov f_sm p (hf_sm_tr p hp ⟨torusThickMap θ.1 φ.1 0, ⟨(θ, φ), hqgt.le, rfl⟩, hEq.symm⟩)
            θ φ hqgt.le)
        (fun θ φ hqgt hαθ hαφ => by
          obtain ⟨γ, hγ0, hγ1, hγ_ok⟩ :=
            s24c_parTorus_punctured_square_path_to_seam hα₁0 (by linarith) θ φ
              (by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith) hαθ.le hαφ.le
          have hγ_avoid : ∀ (s : unitInterval) (v : ClosedD2),
              G (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∉ K_ext := fun s v hK => by
            have hy_tor : G (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∈ G '' modelPuncturedTorus4D :=
              ⟨torusThickMap (γ s).1.1 (γ s).2.1 v.1, ⟨(γ s, v), ⟨(hγ_ok s).1, trivial⟩, rfl⟩, rfl⟩
            rcases hK_tor ⟨hK, hy_tor⟩ with (hV0 | hCr) | hEmp
            · rcases hV0 with (((hW | hCol) | hBdy) | hNS)
              · exact Set.disjoint_left.mp
                  (s32c_sub24_parTor_disj_v0NoCapBdy_crescent Qv hLift hFull hCresc_sub S1 hClearV3 l j hpar)
                  hy_tor (Or.inl (Or.inl (Or.inl hW)))
              · exact Set.disjoint_left.mp
                  (s32c_sub24_parTor_disj_v0NoCapBdy_crescent Qv hLift hFull hCresc_sub S1 hClearV3 l j hpar)
                  hy_tor (Or.inl (Or.inl (Or.inr hCol)))
              · exact (hWallFree_w (γ s).1 (γ s).2 (hγ_ok s).2.1 (hγ_ok s).2.2 (hγ_ok s).1 v.1
                  ((mem_closedBall_zero_iff.mp v.2).trans (by linarith))).2 hBdy
              · exact Set.disjoint_left.mp
                  (s32c_sub24_parTor_disj_v0NoCapBdy_crescent Qv hLift hFull hCresc_sub S1 hClearV3 l j hpar)
                  hy_tor (Or.inl (Or.inr hNS))
            · exact Set.disjoint_left.mp
                (s32c_sub24_parTor_disj_v0NoCapBdy_crescent Qv hLift hFull hCresc_sub S1 hClearV3 l j hpar)
                hy_tor (Or.inr hCr)
            · exact hEmp.elim
          have hSmall := s32c_sub24_parTor_meridian_cap_empty Qv hLift outCaps probe
            hCar_sub hProbe_sub hCresc_sub S1 hClearV3 sph l j γ (fun s => (hγ_ok s).1) hγ1
            hK_cl hU_open hSph_avoid hS1_shell hSph_shell hK_ret hγ_avoid
          have hcap_res := r2b_lift_meridian_cap_radius
            (G_rad := fun s w => G (torusThickMap θ.1 φ.1 (min s (1 + ε) • w.1)))
            (K_bad := K_avoid ∪ v0AllCapBdy Qv ∪ G '' modelPuncturedTorus4D) (U_shell := U_shell) ?_ hε0 ?_ ?_
          · rcases hcap_res with ⟨D, hDb, hDd, hDs⟩
            exact ⟨D, fun w => by simpa [min_self] using hDb w, hDd, hDs⟩
          · intro ε₁ ε₂ hε₁0 hε₁₂
            have ht_c : Continuous (fun p : unitInterval × BoundaryS1 =>
                min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε)) :=
              ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
                ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).min continuous_const)
            have hv_c : Continuous (fun p : unitInterval × BoundaryS1 =>
                min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) • p.2.1) :=
              ht_c.smul (continuous_subtype_val.comp continuous_snd)
            have harg : Continuous (fun p : unitInterval × BoundaryS1 =>
                torusThickMap θ.1 φ.1 (min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) • p.2.1)) :=
              hmkT_c.comp ((continuous_const (y := (θ, φ))).prodMk hv_c)
            exact ((S1.t l).htor_cd j).continuousOn.comp_continuous harg fun p =>
              hFull_sub ⟨((θ, φ), _), ⟨by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith,
                mem_closedBall_zero_iff.mpr (by
                  have hpos_m : 0 ≤ min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) :=
                    le_min (by nlinarith [p.1.2.1, p.1.2.2]) (by linarith)
                  rw [norm_smul, norm_eq_one_of_boundaryS1 p.2, mul_one, Real.norm_of_nonneg hpos_m]
                  exact (min_le_right _ _).trans (by linarith))⟩, rfl⟩
          · obtain ⟨ε₀, hε₀0, hD⟩ := hSmall
            refine ⟨min ε₀ ε, lt_min hε₀0 hε0, fun ε' hε'0 hε'le => ?_⟩
            obtain ⟨D, hDb, hDd, hDs⟩ := hD ε' hε'0 (hε'le.trans (min_le_left _ _))
            have hmin_eq : min (1 + ε') (1 + ε) = 1 + ε' := min_eq_left (by linarith [hε'le.trans (min_le_right _ _)])
            refine ⟨D, fun w => by simpa [hγ0, hmin_eq, G] using hDb w, hDd.mono_right ?_, hDs⟩
            rintro y ((hKa | hKb) | hT)
            · rcases hKav_sub hKa with hKe | hR
              · exact Or.inl hKe
              · exact Or.inr (hRet_sub_S1 hR)
            · exact Or.inl (hCapBdy_sub_K hKb)
            · exact Or.inr (hTor_sub_S1 hT)
          · intro s hs1 hs_le w
            rw [min_eq_left hs_le]
            have hns : ‖s • w.1‖ = s := by
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
            have hok := hNtrim_sub_ok ⟨torusThickMap θ.1 φ.1 (s • w.1),
              ⟨((θ, φ), s • w.1), ⟨by change 1 / 16 + η_Q / 2 ≤ Qfn (θ, φ); linarith,
                mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩, rfl⟩
            refine ⟨?_, hok.1⟩
            rintro ((hKa | hKb) | ⟨_, ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq', _⟩, rfl⟩, hEq⟩)
            · exact hok.2 (Or.inl hKa)
            · exact (hWallFree_w θ φ hαθ.le hαφ.le (by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith)
                (s • w.1) (by rw [hns]; linarith)).2 hKb
            · have hz_eq := hFull_inj
                ⟨((θ', φ'), v'.1), ⟨hq', mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp v'.2])⟩, rfl⟩
                ⟨((θ, φ), s • w.1), ⟨by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith,
                  mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩ hEq
              have hb1 : -4 < v'.1 0 ∧ -4 < v'.1 1 := by
                have h1 := mem_closedBall_zero_iff.mp v'.2
                exact ⟨by linarith [(abs_le.mp (show |v'.1 0| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v'.1 0).trans h1)).1],
                  by linarith [(abs_le.mp (show |v'.1 1| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v'.1 1).trans h1)).1]⟩
              have hb2 : -4 < (s • w.1) 0 ∧ -4 < (s • w.1) 1 := by
                have h1 : ‖s • w.1‖ ≤ 2 := by rw [hns]; linarith
                exact ⟨by linarith [(abs_le.mp (show |(s • w.1) 0| ≤ 2 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (s • w.1) 0).trans h1)).1],
                  by linarith [(abs_le.mp (show |(s • w.1) 1| ≤ 2 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (s • w.1) 1).trans h1)).1]⟩
              have hu1 := r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ') hb1.1 hb1.2
              have hu2 := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hb2.1 hb2.2
              have hv_eq : v'.1 = s • w.1 := by dsimp only [mkT] at hz_eq; rw [← hu1.2.1, hz_eq, hu2.2.1]
              have hv1 := mem_closedBall_zero_iff.mp v'.2
              rw [hv_eq, hns] at hv1; linarith)
    refine ⟨f', hf'_cont, fun p hpB => (hf'_bdry p hpB).trans (hf_sm_bdry p hpB),
      hf'_disj.mono_right (Set.union_subset_union_left _ hK_sub_av),
      fun p hp => hf'_shell ⟨p, hp, rfl⟩⟩

/-- **UNCONDITIONAL (`k = 0`) Full Round-1 Step C at `K_par = ∅`**! -/
theorem s32c_sub24_stepC_clear_all_empty_uncond
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅) :
    Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B ∅) :=
  sub24_stepC_clear_all_empty_exact Qv hLift hFull outCaps probe
    hCar_sub hProbe_sub hCresc_sub S1 hClearV3 C0 B sph
    (s32c_sub24_parTorStep_empty_exact Qv hLift hFull outCaps probe
      hCar_sub hProbe_sub hCresc_sub S1 hClearV3 sph)

/-- **UNCONDITIONAL (`k = 0`) Full Round-1 Step D at `K_par = ∅`**! -/
theorem s32c_sub24_stepD_finWhitney_empty_uncond
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅) :
    Nonempty (S24CStepDFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B ∅) := by
  obtain ⟨SC⟩ := s32c_sub24_stepC_clear_all_empty_uncond Qv hLift hFull outCaps probe
    hCar_sub hProbe_sub hCresc_sub S1 hClearV3 C0 B sph
  exact s24c_stepD_finWhitney_sweep Qv hLift hFull outCaps S1 C0 B isClosed_empty SC

/-- **UNCONDITIONAL (`k = 0`) Full Round-1 Steps C + D + E.1 at `K_par = ∅`**! -/
theorem s32c_sub24_stepE1_innerHits_empty_uncond
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅) :
    Nonempty (Sub24InnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B ∅) := by
  obtain ⟨SD⟩ := s32c_sub24_stepD_finWhitney_empty_uncond Qv hLift hFull outCaps probe
    hCar_sub hProbe_sub hCresc_sub S1 hClearV3 C0 B sph
  exact sub24_pullIn_outerAnnulus_hits Qv hLift hFull outCaps S1
    (extra05E_stage1Clear_mono_Z hCar_sub hClearV3.1.1) C0 B isClosed_empty (Set.empty_subset _) SD

end CloseSub24EmptyExact

/-- **UNCONDITIONAL (`k = 0`) FULL FRONTIER #3 `Sub2.4` CLOSURE (`s32c_sub24_v3_closedLoc_noPar_uncond`)**:
Closes ALL of `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar` unconditionally with ZERO remaining
hypotheses (`k = 0`) and axioms strictly `[propext, Classical.choice, Quot.sound]`! -/
theorem s32c_sub24_v3_closedLoc_noPar_uncond :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar := by
  refine sub24_v3_closedLoc_noPar_of_parTorStepEmptyExact ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε _ _ S1 hClearV3 sph
  exact s32c_sub24_parTorStep_empty_exact Qv hLift hFull outCaps probe
    (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
    (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left))
    (Set.subset_union_right.trans Set.subset_union_left)
    S1 hClearV3 sph

#print axioms s32c_sub24_parTor_disj_v0NoCapBdy_crescent
#print axioms s32c_sub24_parTor_split_closed_avoid
#print axioms s32c_sub24_parTor_meridian_cap_empty
#print axioms s32c_sub24_parTorStep_empty_exact
#print axioms s32c_sub24_stepC_clear_all_empty_uncond
#print axioms s32c_sub24_stepD_finWhitney_empty_uncond
#print axioms s32c_sub24_stepE1_innerHits_empty_uncond
#print axioms s32c_sub24_v3_closedLoc_noPar_uncond

end Poincare4DModern.Core
