import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06C3_CloseSub24NoPar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_40_GuardedSweepExactAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module 06C4: Formal Obstruction 19, Open-Shell Double-Point Exclusion & Post-`S1` Exact Guard
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_06C4_ParShellObstructionAndPostGuard4D`)

Provides three completely unconditional, zero-overlap structural theorems for Frontier #3 `Sub2.4`:

1. **Formal Obstruction 19 (Exact Connectedness Audit of Pre-Declared `K_par ⊆ Z_extra` + `Cdx24FullTorProtected`)**:
   - `s24c_06c4_not_fullTorProtected_of_predeclared_punctured`: whenever `l : Qv.Q.S.κ`,
     `S1` satisfies `P1AStage4Stage1Clear ε Z_extra S1`, `K_par ⊆ Z_extra` is closed and
     Whitney-clear, and `Z_punc ⊆ Z_extra` covers punctured parallel tori (`Cdx24_26`), then
     **`¬ Cdx24FullTorProtected S1 K_par`** (contradicting connectedness along the `v = 0` curve
     `t ↦ T_α(rot(t) e₀, e₀, 0)` for `α` below all Stage-1 `.parallelTorus` offsets at `l`!).
   - `s24c_06c4_exists_S1_not_fullTorProtected_of_predeclared`: for **EVERY** pre-declared closed
     Whitney/collar-clear `Z_extra` and **EVERY** closed `K_par ⊆ Z_extra` (with `Nonempty Qv.Q.S.κ`),
     there exists `S1` satisfying `V0Stage1ClearV3_ClosedLoc ε Z_extra S1` such that
     **`¬ Cdx24FullTorProtected S1 K_par`**. Thus `Cdx24_40.cdx24_exact_sep_of_guardedParStep` cannot
     be discharged with any pre-declared `K_par ⊆ Z_extra`: exact protection MUST use a post-`S1`
     guard overlapping `S1` (or step directly into `s24cNarrowParShellClUnion Qv`).

2. **Exact No-Foreign-Whitney & No-Interior-Self-Hit Theorem on `s24cModelParTorusShell`**:
   - `s24c_06c4_foreign_whitney_disj_parShell`: directly from `Qv` (zero `S1`, zero `probe`), every
     foreign Whitney core `m ≠ l` is 100% disjoint from corner `l`'s `s24cModelParTorusShell`.
   - `s24c_06c4_no_selfHit_in_open_parShell` & `s24c_06c4_whitneyBad_disj_open_parShell`: no Whitney
     double point `x ∈ Qv.Q.whitneyBad l` (self or foreign!) ever lies in the open Clifford thickening
     `{z | cliffRhoSq z < cliffR0 ^ 2}` of ANY corner (since `ModelWhitneyQuarter` is 2-dimensional,
     contradicting 4D transversality `Qv.crossGeneric_v4`!).

3. **Unconditional Post-`S1` Exact-Protection Guards & Narrow-Shell Reduction into Frozen `hP1A_v3`**:
   - `s24cPostStage1ShellGuard Qv hLift S1 := s24cParTorusShellUnion Qv \ interior (s24cStage1Obs Qv hLift S1 ∅)`
     unconditionally satisfies `IsClosed`, `⊆ s24cParTorusShellUnion Qv`, `Cdx24FullTorProtected S1`,
     and `s24cStage1Obs Qv hLift S1 (s24cPostStage1ShellGuard Qv hLift S1) = s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)`.
   - `s24cNarrowParShellClUnion Qv` (closure of `cdx24NarrowParShell`, width `1/5120`) unconditionally
     satisfies `IsClosed`, `⊆ s24cParTorusShellUnion Qv`, and `Cdx24FullTorProtected S1`, yielding
     direct reductions `s24c_06c4_sub24_closedLoc_of_narrowShellCl_stepC` and
     `s24c_06c4_hP1A_v3_of_narrowShellCl_stepC_and_sub25` into untouched frozen `Poincare4DModern.Core.hP1A_v3`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

/-! ## Section 1: Formal Obstruction 19 (`K_par ⊆ Z_extra` vs `Cdx24FullTorProtected S1 K_par`) -/

section Obstruction19

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Along `v = 0`, `swarmParTorusMap sgn α ρ (torusThickMap θ φ 0)` satisfies `‖fst‖ + ‖snd‖ = 2`. -/
private lemma s24c_06c4_parTorus_zeroV_norm_sum
    (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {θ φ : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) :
    ‖euc4FstCLM (swarmParTorusMap sgn α ρ (torusThickMap θ φ 0))‖ +
      ‖euc4SndCLM (swarmParTorusMap sgn α ρ (torusThickMap θ φ 0))‖ = 2 := by
  obtain ⟨hn1, hn2⟩ := swarmParTorusMap_norms sgn hα hρ0 hρ hθ hφ (by simp : ‖(0 : Euc 2)‖ ≤ 1)
  have hv0 : (normalStripMap α ρ (swarmParFlipV1 sgn 0)) 0 = 0 := by
    cases sgn <;> simp [normalStripMap, swarmParFlipV1]
  rw [hn1, hn2, hv0]
  ring

/-- Every point of model `basisA` has `‖fst‖ + ‖snd‖ > 2`, and every point of model `basisB`
has `‖fst‖ + ‖snd‖ < 2` (so both avoid `‖fst‖ + ‖snd‖ = 2`). -/
private lemma s24c_06c4_modelCapBdy_norm_sum_ne_two {w : Euc4}
    (hw : w ∈ Set.range (swarmModelStage.toThickened.basisA swarmModelIdx0).map ∪
      Set.range (swarmModelStage.toThickened.basisB swarmModelIdx0).map) :
    ‖euc4FstCLM w‖ + ‖euc4SndCLM w‖ ≠ 2 := by
  have hrot1 (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  have hcos_pos (s : ℝ) (hs : |s| ≤ 1) : (1 / 2 : ℝ) < Real.cos (s / 8) := by
    have hlt : |s / 8| < 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have h1 := Real.one_sub_sq_div_two_le_cos (x := s / 8)
    have hsq : (s / 8) ^ 2 ≤ 1 / 64 := by
      have : s ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hs).1, (abs_le.mp hs).2]
      nlinarith
    linarith
  rcases hw with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [(swarmModelMeridianA.agrees_boundary p).symm]
    change ‖euc4FstCLM (swarmMeridianAExt (handleToEuc4 p.1))‖ +
      ‖euc4SndCLM (swarmMeridianAExt (handleToEuc4 p.1))‖ ≠ 2
    have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hs : |(p.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hc1 := (abs_le.mp (Real.abs_cos_le_one ((p.1.2 : Euc 2) 1 / 8))).1
    have hs1 := (abs_le.mp (Real.abs_sin_le_one ((p.1.2 : Euc 2) 1 / 8))).1
    have hs2 := (abs_le.mp (Real.abs_sin_le_one ((p.1.2 : Euc 2) 1 / 8))).2
    have hcp := hcos_pos _ hs
    unfold swarmMeridianAExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_swarmDiskShift2D, norm_neg,
      hp1, hrot1, mul_one,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 + (Real.cos ((p.1.2 : Euc 2) 1 / 8) + Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64),
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 + (Real.cos ((p.1.2 : Euc 2) 1 / 8) - Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64)]
    linarith
  · rw [(swarmModelMeridianB.agrees_boundary p).symm]
    change ‖euc4FstCLM (swarmMeridianBExt (handleToEuc4 p.1))‖ +
      ‖euc4SndCLM (swarmMeridianBExt (handleToEuc4 p.1))‖ ≠ 2
    have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hs : |(p.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hc2 := (abs_le.mp (Real.abs_cos_le_one ((p.1.2 : Euc 2) 1 / 8))).2
    have hs1 := (abs_le.mp (Real.abs_sin_le_one ((p.1.2 : Euc 2) 1 / 8))).1
    have hs2 := (abs_le.mp (Real.abs_sin_le_one ((p.1.2 : Euc 2) 1 / 8))).2
    have hcp := hcos_pos _ hs
    unfold swarmMeridianBExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_swarmDiskShift2D, norm_neg,
      hp1, hrot1, mul_one,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) + Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64),
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) - Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64)]
    linarith

/-- Any `v = 0` point of a lifted parallel torus `swarmLiftParTorus Qv hLift l sgn α ρ` avoids
the entire static obstacle `s24cBaseObs Qv ∅ = v0Stage4Obs Qv ∪ extra05E_crescentUnion Qv`. -/
theorem s24c_06c4_zeroV_parTorus_avoid_baseObs_empty
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    {θ φ : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) :
    let hα16 := extra05_abs_le_16_of_le hα0 hα200
    let hρ32 := extra05_rho_le_32_of_le hα200 hρ8
    (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32).torusMap (torusThickMap θ φ 0) ∉
      s24cBaseObs Qv ∅ := by
  intro hα16 hρ32 hmem
  let T := SwarmV5.swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32
  have hz : torusThickMap θ φ 0 ∈ swarmFullThickTorus4D := ⟨θ, φ, 0, hθ, hφ, by simp, rfl⟩
  have hTy : T.torusMap (torusThickMap θ φ 0) ∈ T.torusMap '' swarmFullThickTorus4D := ⟨_, hz, rfl⟩
  rcases hmem with ((hV0 | hCr) | hEmp)
  · rcases hV0 with (((hObs | hCol) | hBdy) | hNS)
    · exact Set.disjoint_left.mp T.disjoint_obstacle hTy hObs
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (T.disjoint_collars m) hTy (Set.image_subset_range _ _ hm)
    · rcases Set.mem_iUnion.mp hBdy with ⟨m, hm⟩
      have hBdy_model : T.torusMap (torusThickMap θ φ 0) ∈
          (Qv.Q.cornerChart m).chart.scaledEmbed ''
            (Set.range (swarmModelStage.toThickened.basisA swarmModelIdx0).map ∪
             Set.range (swarmModelStage.toThickened.basisB swarmModelIdx0).map) := by
        rcases hm with ⟨p, hp⟩ | ⟨p, hp⟩
        · exact ⟨_, Or.inl ⟨p, rfl⟩, by rw [← hLift.basisA_map_eq m p]; exact hp⟩
        · exact ⟨_, Or.inr ⟨p, rfl⟩, by rw [← hLift.basisB_map_eq m p]; exact hp⟩
      rcases hBdy_model with ⟨w, hwB, hwEq⟩
      rw [T.torusMap_eq] at hwEq
      have hz4 : swarmParTorusMap sgn α ρ (torusThickMap θ φ 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmParTorusMap_mem_ball2 sgn hα16 hρ0 hρ32 hz))
      have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 := by
        rcases hwB with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · rw [(swarmModelMeridianA.agrees_boundary p).symm]
          exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩))
        · rw [(swarmModelMeridianB.agrees_boundary p).symm]
          exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
      by_cases hlm : l = m
      · subst m
        have heq := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
          hw4 hz4 hwEq
        have hsum := s24c_06c4_parTorus_zeroV_norm_sum sgn hα16 hρ0 hρ32 hθ hφ
        rw [← heq] at hsum
        exact s24c_06c4_modelCapBdy_norm_sum_ne_two hwB hsum
      · exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hlm)
          ((Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le ⟨_, hz4, rfl⟩)
          (hwEq ▸ (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hw4, rfl⟩)
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hNeck | hSlab⟩
      · exact Set.disjoint_left.mp
          (SwarmV5.swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks Qv hLift m l sgn
            hα0 hα200 hρ0 hρ8 (1 / 16)) hTy hNeck
      · rcases hSlab with ⟨_, ⟨p, hp, rfl⟩, hEq⟩
        have hSlab_cap : T.torusMap (torusThickMap θ φ 0) ∈
            (Qv.capSmooth m (extra05_capBIdx Qv m)).disc.framing ''
              {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ ∧ (q.2 : Euc 2) 1 = 0} :=
          ⟨p, hp, by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar m p hp.1]; exact hEq⟩
        exact Set.disjoint_left.mp
          (SwarmV5.swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab Qv hLift m l
            (Qv.capSmooth m (extra05_capBIdx Qv m))
            (fun q hq => by rw [Qv.capSmooth_eq]; exact Qv.capB_matches_model_collar m q hq)
            sgn hα0 hα200 hρ0 hρ8) hTy hSlab_cap
  · exact Set.disjoint_left.mp
      (cdx24_liftParTorus_disj_crescentUnion Qv hLift hFull l sgn hα16 hρ0 hρ32 hα0 hα200 hρ8)
      hTy hCr
  · exact hEmp

/-- **Formal Obstruction 19A (`s24c_06c4_not_fullTorProtected_of_predeclared_punctured`)**:
If `Z_extra` contains ANY punctured-shell cover `Z_punc` (`Cdx24_26`), and `K_par ⊆ Z_extra` is
closed and Whitney-clear, then NO Stage-1 handoff `S1` satisfying `P1AStage4Stage1Clear ε Z_extra S1`
can satisfy `Cdx24FullTorProtected S1 K_par` (whenever `Qv.Q.S.κ` is nonempty).
In particular, `Cdx24_40.cdx24_exact_sep_of_guardedParStep` is unsatisfiable whenever `K_par ⊆ Z_extra`
and `Z_punc ⊆ Z_extra`. -/
theorem s24c_06c4_not_fullTorProtected_of_predeclared_punctured
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (l : Qv.Q.S.κ)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra Z_punc K_par : Set M}
    (hPunc_sub : Z_punc ⊆ Z_extra)
    (hPunc_cov : Cdx24PuncturedShellCover Qv hLift Z_punc)
    (hPar_sub : K_par ⊆ Z_extra)
    (hKcl : IsClosed K_par)
    (hKw : Disjoint (Set.range (Qv.Q.S.whitney l).core) K_par)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1) :
    ¬ Cdx24FullTorProtected S1 K_par := by
  intro hProt
  -- Step 1: Collect the finitely many Stage-1 `.parallelTorus` offsets landing in corner `l`:
  have hFin_m : {m : Qv.Q.S.κ | ((S1.T m).stage.toThickened.thickening ∩
      (Qv.Q.cornerChart l).chart.imgBall).Nonempty}.Finite := by
    have hCpt : IsCompact ((Qv.Q.cornerChart l).chart.imgBall) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((Qv.Q.cornerChart l).chart.e.continuousOn_symm.mono
          (Qv.Q.cornerChart l).chart.closedBall_subset_target)
    exact (s24c_stage1_lf S1).finite_nonempty_inter_compact hCpt
  let L_m : Finset Qv.Q.S.κ := hFin_m.toFinset
  let ParIdx := Σ m : Qv.Q.S.κ, Fin (S1.C m).g
  let S_par : Finset ParIdx :=
    (L_m.sigma fun m => (Finset.univ : Finset (Fin (S1.C m).g))).filter
      fun x => S1.isParTorus x.1 x.2
  let α_of : ParIdx → ℝ := fun x =>
    if h : S1.isParTorus x.1 x.2 then S1.parTorusAlpha x.1 x.2 h else 1 / 200
  have hαof_pos : ∀ x ∈ S_par, 0 < α_of x := fun x hx => by
    have hp : S1.isParTorus x.1 x.2 := (Finset.mem_filter.mp hx).2
    dsimp only [α_of]
    split_ifs
    exact (hClear.1 ⟨x.1, x.2, hp⟩).1
  -- Pick `α ∈ (0, 1/200]` strictly smaller than `α_of x / 4` for every `x ∈ S_par`:
  have hEx_α_gen : ∀ s : Finset ParIdx, (∀ x ∈ s, 0 < α_of x) →
      ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 200 ∧ ∀ x ∈ s, α < α_of x / 4 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨1 / 200, by norm_num, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert a s ha ih =>
      intro hpos
      obtain ⟨α₁, hα₁0, hα₁200, hα₁lt⟩ := ih (fun x hx => hpos x (Finset.mem_insert_of_mem hx))
      have ha0 : 0 < α_of a := hpos a (Finset.mem_insert_self a s)
      refine ⟨min α₁ (α_of a / 8), lt_min hα₁0 (by linarith), (min_le_left _ _).trans hα₁200, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact (min_le_right _ _).trans_lt (by linarith)
      · exact (min_le_left _ _).trans_lt (hα₁lt x hxs)
  obtain ⟨α, hα0, hα200, hα_lt⟩ := hEx_α_gen S_par hαof_pos
  let ρ : ℝ := α / 8
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ8 : ρ ≤ α / 8 := le_rfl
  let hα16 := extra05_abs_le_16_of_le hα0 hα200
  let hρ32 := extra05_rho_le_32_of_le hα200 hρ8
  let T := SwarmV5.swarmLiftParTorus Qv hLift l true hα16 hρ0 hρ32
  -- Step 2: Continuous curve `γ : ℝ → M`, `γ t = T.torusMap (torusThickMap (rotAngle2D t e₀) e₀ 0)`:
  let z_c : ℝ → Euc4 := fun t => torusThickMap (rotAngle2D t torusBaseE0) torusBaseE0 0
  have hz_full (t : ℝ) : z_c t ∈ swarmFullThickTorus4D :=
    ⟨rotAngle2D t torusBaseE0, torusBaseE0, 0,
      by rw [norm_rotAngle2D, norm_torusBaseE0], norm_torusBaseE0, by simp, rfl⟩
  have hrot_c : Continuous (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    simp only [rotAngle2D_torusBaseE0]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have hzc_c : Continuous z_c := by
    have heq : z_c = fun t : ℝ => euc2ProdToEuc4 (rotAngle2D t torusBaseE0, torusBaseE0) := by
      funext t; simp [z_c, torusThickMap]
    rw [heq]; exact euc2ProdToEuc4CLM.continuous.comp (hrot_c.prodMk continuous_const)
  let γ : ℝ → M := T.torusMap ∘ z_c
  have hγ_c : Continuous γ := by
    rw [← continuousOn_univ]
    exact T.htor_cd.continuousOn.comp hzc_c.continuousOn fun t _ => T.htor_dom_full (hz_full t)
  -- Step 3: For EVERY `t : ℝ`, `γ t` avoids every Stage-1 `.parallelTorus` lifted full torus:
  have hγ_disj_stage1_parTor : ∀ (m : Qv.Q.S.κ) (j : Fin (S1.C m).g) (hp : S1.isParTorus m j),
      ∀ (l' : Qv.Q.S.κ) (sgn' : Bool) (α' ρ' : ℝ)
        (hα' : |α'| ≤ 1 / 16) (hρ0' : 0 < ρ') (hρ' : ρ' ≤ 1 / 32) (hA hB),
      S1.kind m j = .parallelTorus l' sgn' α' ρ' hα' hρ0' hρ' hA hB →
      ∀ t : ℝ, γ t ∉ (SwarmV5.swarmLiftParTorus Qv hLift l' sgn' hα' hρ0' hρ').torusMap '' swarmFullThickTorus4D := by
    intro m j hp l' sgn' α' ρ' hα' hρ0' hρ' hA hB hk t hmem
    rcases hmem with ⟨w, hw, hwEq⟩
    have hT_img : γ t ∈ (Qv.Q.cornerChart l).chart.imgBall := by
      change T.torusMap (z_c t) ∈ _
      rw [T.torusMap_eq]
      exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
        ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmParTorusMap_mem_ball2 true hα16 hρ0 hρ32 (hz_full t))), rfl⟩
    by_cases hll' : l = l'
    · subst l'
      have hpb := hClear.1 ⟨m, j, hp⟩
      obtain ⟨-, -, hα_eq, hρ_eq⟩ := S1.parTorus_eq_of_kind m j hk hp
      have hα'0 : 0 < α' := by rw [← hα_eq]; exact hpb.1
      have hα'200 : α' ≤ 1 / 200 := by rw [← hα_eq]; exact hpb.2.1
      have hρ'8 : ρ' ≤ α' / 8 := by rw [← hρ_eq, ← hα_eq]; exact hpb.2.2.1
      -- Show `m ∈ L_m` using any high-angle point of `(S1.t m).torusMap j` inside `cornerChart l .imgBall`:
      have hm_in : m ∈ L_m := by
        refine hFin_m.mem_toFinset.mpr ?_
        -- Pick a point of `modelPuncturedTorus4D` in `(S1.t m).torusMap j` that lands in `T_par`:
        have hEx_kn := hClear.2.2.2.1 m j
        rw [hk] at hEx_kn
        obtain ⟨K_n, _, hsub_kn, hKn_disj⟩ := hEx_kn
        -- Take `(z_c 1)`? Even better, use `hClear.2.2.1` or `S1.T m` directly via `hA` (`basisA`!)
        let p_att : attachingRegion :=
          ⟨(⟨torusBaseE0, sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr norm_torusBaseE0)⟩,
            ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
        have hanti : torusAntiE0 = -torusBaseE0 := by
          ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
        have hba_tor : torusBasisAMap p_att ∈ modelPuncturedTorus4D := by
          refine ⟨((⟨torusBaseE0, mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩,
            ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [hanti, norm_neg]; exact norm_torusBaseE0)⟩),
            ⟨torusBaseE0, sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr norm_torusBaseE0)⟩),
            ⟨?_, Set.mem_univ _⟩, ?_⟩
          · change (1 / 16 : ℝ) ≤ ‖torusBaseE0 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2
            rw [sub_self, norm_zero, hanti, show -torusBaseE0 - torusBaseE0 = (-2 : ℝ) • torusBaseE0 by module,
              norm_smul, norm_torusBaseE0]
            norm_num
          · change torusThickMap torusBaseE0 torusAntiE0 torusBaseE0 =
              torusThickMap torusBaseE0 (rotAngle2D ((1 / 8 : ℝ) * (0 : Euc 2) 0) torusAntiE0)
                (rotAngle2D ((1 / 8 : ℝ) * (0 : Euc 2) 1) torusBaseE0)
            have hrot0 : ∀ u : Euc 2, rotAngle2D 0 u = u := fun u => by
              ext i; fin_cases i <;> simp [rotAngle2D]
            simp only [PiLp.zero_apply, mul_zero, hrot0]
        have hmem_T : (S1.t m).torusMap j (torusBasisAMap p_att) ∈ (S1.T m).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq m]
          exact Or.inr (Set.mem_iUnion.mpr ⟨j, _, hba_tor, rfl⟩)
        have hmem_img : (S1.t m).torusMap j (torusBasisAMap p_att) ∈ (Qv.Q.cornerChart l).chart.imgBall := by
          have heq_a := hA p_att
          have hsub_a := (SwarmV5.swarmLiftParTorus Qv hLift l sgn' hα' hρ0' hρ').basisA_eq p_att
          rw [heq_a, ← hsub_a, (SwarmV5.swarmLiftParTorus Qv hLift l sgn' hα' hρ0' hρ').torusMap_eq]
          exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
            ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmParTorusMap_mem_ball2 sgn' hα' hρ0' hρ'
                (modelPuncturedTorus4D_subset_swarmFullThickTorus4D hba_tor))), rfl⟩
        exact ⟨_, hmem_T, hmem_img⟩
      have hxS : (⟨m, j⟩ : ParIdx) ∈ S_par :=
        Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hm_in, Finset.mem_univ j⟩, hp⟩
      have hα_small : α < α' / 4 := by
        have h := hα_lt ⟨m, j⟩ hxS
        dsimp only [α_of] at h
        split_ifs at h
        rwa [hα_eq] at h
      have hsep : α + 2 * ρ < α' - 2 * ρ' := by dsimp only [ρ]; linarith
      have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
      change (SwarmV5.swarmLiftParTorus Qv hLift l sgn' hα' hρ0' hρ').torusMap w = T.torusMap (z_c t) at hwEq
      rw [T.torusMap_eq, (SwarmV5.swarmLiftParTorus Qv hLift l sgn' hα' hρ0' hρ').torusMap_eq] at hwEq
      have hm1 : swarmParTorusMap true α ρ (z_c t) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmParTorusMap_mem_ball2 true hα16 hρ0 hρ32 (hz_full t)))
      have hm2 : swarmParTorusMap sgn' α' ρ' w ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmParTorusMap_mem_ball2 sgn' hα' hρ0' hρ' hw))
      have heq_m := hInj4 hm2 hm1 hwEq
      exact Set.disjoint_left.mp
        (swarmParTorusMap_disjoint_bands true sgn' hα0 hα200 hρ0 hρ8 hα'0 hα'200 hρ0' hρ'8 hsep)
        ⟨z_c t, hz_full t, rfl⟩ ⟨w, hw, heq_m⟩
    · have hw_img : (SwarmV5.swarmLiftParTorus Qv hLift l' sgn' hα' hρ0' hρ').torusMap w ∈
          (Qv.Q.cornerChart l').chart.imgBall := by
        rw [(SwarmV5.swarmLiftParTorus Qv hLift l' sgn' hα' hρ0' hρ').torusMap_eq]
        exact (Qv.Q.cornerChart l').chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l').scale_four.le
          ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmParTorusMap_mem_ball2 sgn' hα' hρ0' hρ' hw)), rfl⟩
      exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hll')
        hT_img (hwEq ▸ hw_img)
  -- Step 4: For EVERY `t : ℝ`, `γ t ∈ s24cStage1Obs Qv hLift S1 ∅` implies `γ t ∉ Z_extra`:
  have hγ_obs_disj_Z : ∀ t : ℝ, γ t ∈ s24cStage1Obs Qv hLift S1 ∅ → γ t ∉ Z_extra := by
    intro t hObs hZ
    rcases hObs with (hBase | hT) | hLoc
    · exact s24c_06c4_zeroV_parTorus_avoid_baseObs_empty Qv hLift hFull l true hα0 hα200 hρ0 hρ8
        (by rw [norm_rotAngle2D, norm_torusBaseE0]) norm_torusBaseE0 hBase
    · rcases Set.mem_iUnion.mp hT with ⟨m, hm⟩
      rw [S1.stage1_thickening_eq m] at hm
      rcases hm with hRet | hTor
      · exact Set.disjoint_left.mp (hClear.2.2.2.2.1 m) hRet hZ
      · rcases Set.mem_iUnion.mp hTor with ⟨j, hj⟩
        have hEx := hClear.2.2.2.1 m j
        cases hk : S1.kind m j with
        | localFill =>
          rw [hk] at hEx
          exact Set.disjoint_left.mp hEx.2 hj (Or.inl (Or.inl hZ))
        | parallelTorus l' sgn' α' ρ' hα' hρ0' hρ' hA hB =>
          rw [hk] at hEx
          obtain ⟨K_n, _, hsub_kn, hKn_disj⟩ := hEx
          rcases hsub_kn hj with hKn | hPar
          · exact Set.disjoint_left.mp hKn_disj hKn (Or.inl (Or.inl hZ))
          · exact hγ_disj_stage1_parTor m j
              (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk])
              l' sgn' α' ρ' hα' hρ0' hρ' hA hB hk t hPar
    · rcases Set.mem_iUnion.mp hLoc with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
      have hEx := hClear.2.2.2.1 m j
      cases hk : S1.kind m j with
      | parallelTorus => simp [hk] at hj
      | localFill =>
        simp only [hk] at hj hEx
        exact Set.disjoint_left.mp hEx.1 hj (Or.inl (Or.inl hZ))
  -- Step 5: Connectedness contradiction on `Icc (0 : ℝ) 1`!
  let A : Set ℝ := γ ⁻¹' s24cStage1Obs Qv hLift S1 ∅
  let B : Set ℝ := γ ⁻¹' K_par
  have hA_cl : IsClosed A :=
    (s24cStage1Obs_isClosed Qv hLift hFull S1 isClosed_empty).preimage hγ_c
  have hB_cl : IsClosed B := hKcl.preimage hγ_c
  have hCov : Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := fun t _ => by
    have hmem := hProt l true hα0 hα200 hρ0 hρ8 ⟨z_c t, hz_full t, rfl⟩
    rcases hmem with (((hB0 | hP) | hT) | hLoc)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hB0)))
    · exact Or.inr hP
    · exact Or.inl (Or.inl (Or.inr hT))
    · exact Or.inl (Or.inr hLoc)
  have hDisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro t htA htB
    exact hγ_obs_disj_Z t htA (hPar_sub htB)
  have h0A : (0 : ℝ) ∈ A := by
    have h0W : γ 0 ∈ Set.range (Qv.Q.S.whitney l).core := by
      have hsh := s24c_parTorus_subset_modelParTorusShell true hα0 hα200 hρ0 hρ8 ⟨z_c 0, hz_full 0, rfl⟩
      have hq : swarmParTorusMap true α ρ (z_c 0) ∈ DiffTop.ModelWhitneyQuarter := by
        simp only [z_c, rotAngle2D_zero]
        exact (swarmParTorusMap_mem_whitneyQuarter_iff true hα16 hρ0 hρ32 norm_torusBaseE0 norm_torusBaseE0
          (by simp)).2 ⟨rfl, rfl⟩
      change T.torusMap (z_c 0) ∈ _
      rw [T.torusMap_eq]
      exact v5geom_whitney_covers_modelQuarter_in_thickening Qv hLift l hsh.1 hq
    rcases hCov ⟨le_rfl, zero_le_one⟩ with hA0 | hB0
    · exact hA0
    · exact False.elim (Set.disjoint_left.mp hKw h0W hB0)
  have h1B : (1 : ℝ) ∈ B := by
    have hz1_punc : z_c 1 ∈ modelPuncturedTorus4D := by
      refine ⟨((⟨rotAngle2D 1 torusBaseE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩,
        ⟨torusBaseE0, mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩),
        ⟨0, mem_closedBall_self zero_le_one⟩), ⟨?_, Set.mem_univ _⟩, rfl⟩
      change (1 / 16 : ℝ) ≤ ‖rotAngle2D 1 torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖torusBaseE0 - torusBaseE0‖ ^ 2
      have hsin1 : (1 / 2 : ℝ) < Real.sin 1 := by
        have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1)
        linarith
      have hcoord : |(rotAngle2D 1 torusBaseE0 - torusBaseE0) 1| = Real.sin 1 := by
        rw [rotAngle2D_torusBaseE0]
        simp [torusBaseE0, abs_of_pos (by linarith : 0 < Real.sin 1)]
      have hle : Real.sin 1 ≤ ‖rotAngle2D 1 torusBaseE0 - torusBaseE0‖ := by
        rw [← hcoord]
        exact Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1
      nlinarith [sq_nonneg ‖torusBaseE0 - torusBaseE0‖]
    have h1_Z : γ 1 ∈ Z_extra :=
      hPunc_sub (hPunc_cov l true hα0 hα200 hρ0 hρ8 ⟨z_c 1, hz1_punc, rfl⟩)
    rcases hCov ⟨zero_le_one, le_rfl⟩ with hA1 | hB1
    · exact False.elim (hγ_obs_disj_Z 1 hA1 h1_Z)
    · exact hB1
  have hConn := isConnected_Icc (show (0 : ℝ) ≤ 1 by norm_num)
  obtain ⟨t, htI, htAc, htBc⟩ := hConn.isPreconnected Aᶜ Bᶜ hA_cl.isOpen_compl hB_cl.isOpen_compl
    (fun t _ => by
      by_cases htA : t ∈ A
      · exact Or.inr fun htB => Set.disjoint_left.mp hDisj htA htB
      · exact Or.inl htA)
    ⟨1, ⟨zero_le_one, le_rfl⟩, fun hA1 => Set.disjoint_left.mp hDisj hA1 h1B⟩
    ⟨0, ⟨le_rfl, zero_le_one⟩, fun hB0 => Set.disjoint_left.mp hDisj h0A hB0⟩
  rcases hCov htI with htA | htB
  · exact htAc htA
  · exact htBc htB

/-- **Formal Obstruction 19B (`s24c_06c4_exists_S1_not_fullTorProtected_of_predeclared`)**:
For **EVERY** pre-declared closed Whitney/collar-clear `Z_extra` and **EVERY** closed `K_par ⊆ Z_extra`
(whenever `Nonempty Qv.Q.S.κ`), there exists a Stage-1 handoff `S1` satisfying the full strengthened
`V0Stage1ClearV3_ClosedLoc ε Z_extra S1` for which **`¬ Cdx24FullTorProtected S1 K_par`**!
Thus no pre-declared `K_par ⊆ Z_extra` can ever satisfy `Cdx24_40.cdx24_exact_sep_of_guardedParStep`. -/
theorem s24c_06c4_exists_S1_not_fullTorProtected_of_predeclared
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (l : Qv.Q.S.κ)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    {Z_extra K_par : Set M}
    (hZcl : IsClosed Z_extra)
    (hZw : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (hZcol : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra)
    (hKcl : IsClosed K_par) (hKsub : K_par ⊆ Z_extra) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      V0Stage1ClearV3_ClosedLoc ε Z_extra S1 ∧
      ¬ Cdx24FullTorProtected S1 K_par := by
  obtain ⟨Z_punc, hZp_cl, _, hZp_w, hZp_col, hZp_cov⟩ :=
    cdx24_exists_admissible_punctured_shell Qv hLift hFull
  obtain ⟨S1, hClearCL⟩ :=
    v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond η_fill Qv hLift ε hε (Z_extra ∪ Z_punc)
      (hZcl.union hZp_cl) (fun k => (hZw k).union_right (hZp_w k))
      (fun k => (hZcol k).union_right (hZp_col k))
  refine ⟨S1, v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClearCL, ?_⟩
  exact s24c_06c4_not_fullTorProtected_of_predeclared_punctured Qv hLift hFull l
    Set.subset_union_right hZp_cov (hKsub.trans Set.subset_union_left) hKcl
    ((hZw l).mono_right hKsub) S1 hClearCL.1.1

end Obstruction19

/-! ## Section 2: Exact No-Foreign-Whitney & No-Interior-Self-Hit Theorem on `s24cModelParTorusShell` -/

section WhitneyBadOpenShellExclusion

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Directly from `Qv` alone (zero `S1`, zero `probe`), every foreign Whitney core `m ≠ l`
is 100% disjoint from corner `l`'s lifted `s24cModelParTorusShell`. -/
theorem s24c_06c4_foreign_whitney_disj_parShell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {l m : Qv.Q.S.κ} (hml : m ≠ l) :
    Disjoint (Set.range (Qv.Q.S.whitney m).core)
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' s24cModelParTorusShell) := by
  refine Disjoint.mono_right (s24cParTorusShell_sub_carrier Qv hLift l) ?_
  refine Disjoint.union_right (Qv.body_foreign_whitney_clear l m hml.symm).symm ?_
  exact (Qv.Q.puncture_avoids_whitney l).symm.mono_left
    (Set.subset_iUnion (fun k => Set.range (Qv.Q.S.whitney k).core) m)

/-- No self-intersection of `(Qv.Q.S.whitney l).core` can occur inside the open Clifford thickening
`{z | cliffRhoSq z < cliffR0 ^ 2}` of corner `l`: `body_own_whitney_model` forces both local sheets
into the 2-plane `ModelWhitneyQuarter`, contradicting 4D transversality `Qv.crossGeneric_v4`. -/
theorem s24c_06c4_no_selfHit_in_open_parShell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (x y : ClosedD2) (hxy : x ≠ y)
    (hHit : (Qv.Q.S.whitney l).core x = (Qv.Q.S.whitney l).core y)
    {z : Euc4} (hz : cliffRhoSq z < cliffR0 ^ 2) :
    (Qv.Q.S.whitney l).core x ≠ (Qv.Q.cornerChart l).chart.scaledEmbed z := by
  intro hEq
  let C := (Qv.Q.cornerChart l).chart
  let W := Qv.Q.S.whitney l
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart l).scale_four
  have hz_b2 : z ∈ Metric.ball (0 : Euc4) 2 :=
    (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz.le).2.2.2.2
  have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 := Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz_b2
  -- Open neighborhood `U_open` of `C.scaledEmbed z` inside `C.e.source ∩ (body ∪ puncture)`:
  let V_model : Set Euc4 := {w : Euc4 | cliffRhoSq w < cliffR0 ^ 2} ∩ Metric.ball (0 : Euc4) 4
  have hVm_open : IsOpen V_model :=
    (isOpen_lt continuous_cliffRhoSq continuous_const).inter Metric.isOpen_ball
  let V_aff : Set Euc4 := C.scaledAffineHomeo '' V_model
  have hVaff_open : IsOpen V_aff := C.scaledAffineHomeo.isOpenMap V_model hVm_open
  have hVaff_sub_tgt : V_aff ⊆ C.e.target := by
    rintro _ ⟨w, hw, rfl⟩
    refine C.closedBall_subset_target (Metric.mem_closedBall.mpr ?_)
    change dist (C.center + C.scale • w) C.center ≤ C.radius
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg C.scale_pos.le]
    have hw4 : ‖w‖ < 4 := mem_ball_zero_iff.mp hw.2
    nlinarith [C.scale_pos]
  let U_M : Set M := C.e.symm '' V_aff
  have hUM_open : IsOpen U_M := by
    have hpre : U_M = C.e.source ∩ C.e ⁻¹' V_aff := by
      ext q; constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨C.e.map_target (hVaff_sub_tgt ha),
          by change C.e (C.e.symm a) ∈ V_aff; rwa [C.e.right_inv (hVaff_sub_tgt ha)]⟩
      · rintro ⟨hq, hqa⟩
        exact ⟨C.e q, hqa, C.e.left_inv hq⟩
    rw [hpre]
    exact C.e.continuousOn.isOpen_inter_preimage C.e.open_source hVaff_open
  have hz_UM : C.scaledEmbed z ∈ U_M := ⟨C.scaledAffine z, ⟨z, ⟨hz, hz_b4⟩, rfl⟩, rfl⟩
  have hUM_sub_src : U_M ⊆ C.e.source := by
    rintro _ ⟨a, ha, rfl⟩; exact C.e.map_target (hVaff_sub_tgt ha)
  have hUM_sub_BP : U_M ⊆ Qv.swarmClosedTorusCarrier l := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    change C.scaledEmbed w ∈ _
    rcases cliffRhoSq_le_mem_stage_union_puncture hw.1.le with hD | ⟨p, hp⟩
    · left; rw [hLift.body_thickening_eq l]; exact ⟨w, hD, rfl⟩
    · right; exact ⟨p, by rw [hLift.puncture_framing_eq l p, hp]⟩
  -- For any `u` in `OpenD2` with `discCoreMap4D W u ∈ U_M`, `(C.e (discCoreMap4D W u)) 1 = C.center 1`:
  have hCoord1_const : ∀ u : Euc 2, (u ∈ OpenD2 ∧ discCoreMap4D W u ∈ U_M) →
      (C.e (discCoreMap4D W u)) 1 = C.center 1 := by
    intro u ⟨hu_open, hu_UM⟩
    let uD : ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu_open⟩
    have hcore_eq : discCoreMap4D W u = W.core uD := by
      change W.extMap (euc2ProdToEuc4 (u, 0)) = W.framing (uD, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact W.extMap_eq (uD, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hcore_eq] at hu_UM ⊢
    obtain ⟨w, ⟨hwQ, hw4⟩, hwEq⟩ := Qv.body_own_whitney_model l ⟨⟨uD, rfl⟩, hUM_sub_BP hu_UM⟩
    rw [← hwEq]
    have hw_tgt : C.scaledAffine w ∈ C.e.target := by
      refine C.closedBall_subset_target (Metric.mem_closedBall.mpr ?_)
      change dist (C.center + C.scale • w) C.center ≤ C.radius
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg C.scale_pos.le]
      have hwle : ‖w‖ ≤ 4 := mem_closedBall_zero_iff.mp hw4
      nlinarith [C.scale_pos]
    change (C.e (C.e.symm (C.scaledAffine w))) 1 = C.center 1
    rw [C.e.right_inv hw_tgt]
    have hw1 : w 1 = 0 := hwQ.2.1
    change C.center 1 + C.scale * w 1 = C.center 1
    rw [hw1, mul_zero, add_zero]
  -- Smoothness and constancy on neighborhoods of `x.1` and `y.1`:
  have hx_lt : ‖(x : Euc 2)‖ < 1 / 2 := Qv.badCentral l x ⟨l, y, fun h => hxy (congrArg Prod.snd h), hHit⟩
  have hy_lt : ‖(y : Euc 2)‖ < 1 / 2 := Qv.badCentral l y ⟨l, x, fun h => hxy (congrArg Prod.snd h).symm, hHit.symm⟩
  have hCore_cd : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 →
      ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D W) u.1 := fun u _ =>
    (W.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt
  have hCore_eq_pt : ∀ u : ClosedD2, discCoreMap4D W u.1 = W.core u := fun u =>
    W.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hDeriv1_zero : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 → W.core u = C.scaledEmbed z →
      ∀ v : Euc 2, (fderiv ℝ (C.e ∘ discCoreMap4D W) u.1 v) 1 = 0 := by
    intro u hu huEq v
    have hcont : ContinuousAt (discCoreMap4D W) u.1 := (hCore_cd u hu).continuousAt
    have hu_in_open : u.1 ∈ OpenD2 := mem_ball_zero_iff.mpr (hu.trans (by norm_num))
    have hnhds : ∀ᶠ q in 𝓝 u.1, q ∈ OpenD2 ∧ discCoreMap4D W q ∈ U_M :=
      Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hu_in_open)
        (hcont.preimage_mem_nhds (hUM_open.mem_nhds (by rw [hCore_eq_pt u, huEq]; exact hz_UM)))
    have hEq_ev : (fun q => (C.e (discCoreMap4D W q)) 1) =ᶠ[𝓝 u.1] fun _ => C.center 1 :=
      hnhds.mono fun q hq => hCoord1_const q hq
    have hDiff_e : DifferentiableAt ℝ (C.e ∘ discCoreMap4D W) u.1 := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (C.e ∘ discCoreMap4D W) u.1 :=
        ((contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt
          (C.e.open_source.mem_nhds (hUM_sub_src (by rw [hCore_eq_pt u, huEq]; exact hz_UM)))).comp
          u.1 (hCore_cd u hu)
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hProj : HasFDerivAt (fun q => (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))
        ((C.e ∘ discCoreMap4D W) q))
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).comp (fderiv ℝ (C.e ∘ discCoreMap4D W) u.1)) u.1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp u.1 hDiff_e.hasFDerivAt
    have hZero : HasFDerivAt (fun q => (C.e (discCoreMap4D W q)) 1) (0 : Euc 2 →L[ℝ] ℝ) u.1 :=
      (hasFDerivAt_const (C.center 1) u.1).congr_of_eventuallyEq hEq_ev
    have hEqF := hProj.unique hZero
    exact congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) hEqF
  -- Contradict 4D transversality `Qv.crossGeneric_v4.1 l l x y` in chart `C.e`:
  have hTrM : IsManifoldTransverseAt 4 (discCoreMap4D W) (discCoreMap4D W) x.1 y.1 :=
    Qv.crossGeneric_v4.1 l l x y (fun h => hxy (congrArg Prod.snd h))
  have hTrC : IsTransverseAt (C.e ∘ discCoreMap4D W) (C.e ∘ discCoreMap4D W) x.1 y.1 :=
    (isManifoldTransverseAt_iff_chart (hCore_cd x hx_lt) (hCore_cd y hy_lt) C.e_mem_atlas
      (hUM_sub_src (by rw [hCore_eq_pt x, hEq]; exact hz_UM))
      (hUM_sub_src (by rw [hCore_eq_pt y, ← hHit, hEq]; exact hz_UM))).mp hTrM
  have hSpan : LinearMap.range (fderiv ℝ (C.e ∘ discCoreMap4D W) x.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (C.e ∘ discCoreMap4D W) y.1).toLinearMap = ⊤ :=
    hTrC (by rw [Function.comp_apply, Function.comp_apply, hCore_eq_pt x, hCore_eq_pt y, hHit])
  let e1 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]
  have he1_mem : e1 ∈ LinearMap.range (fderiv ℝ (C.e ∘ discCoreMap4D W) x.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (C.e ∘ discCoreMap4D W) y.1).toLinearMap := by
    rw [hSpan]; trivial
  rcases Submodule.mem_sup.mp he1_mem with ⟨w₁, hw₁, w₂, hw₂, hsum⟩
  rcases hw₁ with ⟨v₁, rfl⟩
  rcases hw₂ with ⟨v₂, rfl⟩
  have h1 := congrArg (fun w : Euc4 => w 1) hsum
  change (fderiv ℝ (C.e ∘ discCoreMap4D W) x.1 v₁) 1 +
    (fderiv ℝ (C.e ∘ discCoreMap4D W) y.1 v₂) 1 = 1 at h1
  rw [hDeriv1_zero x hx_lt hEq v₁, hDeriv1_zero y hy_lt (hHit.symm.trans hEq) v₂, add_zero] at h1
  norm_num at h1

/-- **Complete Open-Shell Double-Point Exclusion (`s24c_06c4_whitneyBad_disj_open_parShell`)**:
No genuine Whitney double point `x ∈ Qv.Q.whitneyBad l` (self OR foreign!) can lie inside the
open Clifford thickening `{z | cliffRhoSq z < cliffR0 ^ 2}` of ANY corner `m`! -/
theorem s24c_06c4_whitneyBad_disj_open_parShell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (x : ClosedD2) (hx : x ∈ Qv.Q.whitneyBad l)
    (m : Qv.Q.S.κ) {z : Euc4} (hz : cliffRhoSq z < cliffR0 ^ 2) :
    (Qv.Q.S.whitney l).core x ≠ (Qv.Q.cornerChart m).chart.scaledEmbed z := by
  intro hEq
  by_cases hlm : l = m
  · subst m
    rcases hx with ⟨k, y, hne, hHit⟩
    by_cases hkl : k = l
    · subst k
      exact s24c_06c4_no_selfHit_in_open_parShell Qv hLift l x y
        (fun h => hne (by rw [h])) hHit hz hEq
    · have hBP : (Qv.Q.cornerChart l).chart.scaledEmbed z ∈ Qv.swarmClosedTorusCarrier l := by
        rcases cliffRhoSq_le_mem_stage_union_puncture hz.le with hD | ⟨p, hp⟩
        · left; rw [hLift.body_thickening_eq l]; exact ⟨z, hD, rfl⟩
        · right; exact ⟨p, by rw [hLift.puncture_framing_eq l p, hp]⟩
      have hDisj : Disjoint (Set.range (Qv.Q.S.whitney k).core) (Qv.swarmClosedTorusCarrier l) :=
        Disjoint.union_right (Qv.body_foreign_whitney_clear l k (Ne.symm hkl)).symm
          ((Qv.Q.puncture_avoids_whitney l).symm.mono_left
            (Set.subset_iUnion (fun i => Set.range (Qv.Q.S.whitney i).core) k))
      exact Set.disjoint_left.mp hDisj ⟨y, hHit.symm.trans hEq⟩ hBP
  · have hBP : (Qv.Q.cornerChart m).chart.scaledEmbed z ∈ Qv.swarmClosedTorusCarrier m := by
      rcases cliffRhoSq_le_mem_stage_union_puncture hz.le with hD | ⟨p, hp⟩
      · left; rw [hLift.body_thickening_eq m]; exact ⟨z, hD, rfl⟩
      · right; exact ⟨p, by rw [hLift.puncture_framing_eq m p, hp]⟩
    have hDisj : Disjoint (Set.range (Qv.Q.S.whitney l).core) (Qv.swarmClosedTorusCarrier m) :=
      Disjoint.union_right (Qv.body_foreign_whitney_clear m l (Ne.symm hlm)).symm
        ((Qv.Q.puncture_avoids_whitney m).symm.mono_left
          (Set.subset_iUnion (fun i => Set.range (Qv.Q.S.whitney i).core) l))
    exact Set.disjoint_left.mp hDisj ⟨x, hEq⟩ hBP

end WhitneyBadOpenShellExclusion

/-! ## Section 3: Unconditional Post-`S1` Exact-Protection Guards & Narrow-Shell Reduction -/

section PostStage1Guards

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Post-`S1` closed parallel-shell guard removing `interior (s24cStage1Obs Qv hLift S1 ∅)`. -/
def s24cPostStage1ShellGuard
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  s24cParTorusShellUnion Qv \ interior (s24cStage1Obs Qv hLift S1 ∅)

/-- Closed narrow parallel-torus strip in model space (`0 ≤ ‖fst‖ - ‖snd‖ ≤ 1/5120`). -/
def s24cNarrowParShellCl : Set Euc4 :=
  {z ∈ s24cModelParTorusShell | ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ (1 / 5120 : ℝ)}

/-- Global closed union of narrow parallel-torus strips across all corners. -/
def s24cNarrowParShellClUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ k : Qv.Q.S.κ, (Qv.Q.cornerChart k).chart.scaledEmbed '' s24cNarrowParShellCl

lemma s24cNarrowParShellClUnion_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hCorner_lf : LocallyFinite fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall) :
    IsClosed (s24cNarrowParShellClUnion Qv) := by
  have hCpt : IsCompact s24cNarrowParShellCl :=
    isCompact_s24cModelParTorusShell.of_isClosed_subset
      (isCompact_s24cModelParTorusShell.isClosed.inter
        (isClosed_le (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm) continuous_const))
      Set.inter_subset_left
  refine (hCorner_lf.subset fun k => ?_).isClosed_iUnion fun k => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (s24cModelParTorusShell_subset_ball2 hz.1)), rfl⟩
  · exact (hCpt.image_of_continuousOn
      (((Qv.Q.cornerChart k).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart k).scale_four.le).mono
        fun z hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (s24cModelParTorusShell_subset_ball2 hz.1)))).isClosed

lemma s24cNarrowParShellClUnion_sub_shell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    s24cNarrowParShellClUnion Qv ⊆ s24cParTorusShellUnion Qv :=
  Set.iUnion_mono fun _ => Set.image_mono Set.inter_subset_left

/-- `s24cPostStage1ShellGuard` unconditionally satisfies closedness, shell containment,
`Cdx24FullTorProtected S1`, and exact union equivalence with `s24cParTorusShellUnion Qv`. -/
theorem s24c_06c4_postGuard_protected
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (s24cPostStage1ShellGuard Qv hLift S1) ∧
    s24cPostStage1ShellGuard Qv hLift S1 ⊆ s24cParTorusShellUnion Qv ∧
    Cdx24FullTorProtected S1 (s24cPostStage1ShellGuard Qv hLift S1) ∧
    s24cStage1Obs Qv hLift S1 (s24cPostStage1ShellGuard Qv hLift S1) =
      s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
  refine ⟨(s24cParTorusShellUnion_isClosed Qv hFull.cornerChart_lf).sdiff isOpen_interior,
    Set.sdiff_subset,
    cdx24_fullTorProtected_of_shell_cover S1 (fun y hy => by
      by_cases hi : y ∈ interior (s24cStage1Obs Qv hLift S1 ∅)
      · exact Or.inl (interior_subset hi)
      · exact Or.inr ⟨hy, hi⟩), ?_⟩
  ext y; constructor
  · rintro (((hB | hP) | hT) | hLoc)
    · exact Or.inl (Or.inl (Or.inl hB))
    · exact Or.inl (Or.inl (Or.inr hP.1))
    · exact Or.inl (Or.inr hT)
    · exact Or.inr hLoc
  · rintro (((hB | hP) | hT) | hLoc)
    · exact Or.inl (Or.inl (Or.inl hB))
    · by_cases hi : y ∈ interior (s24cStage1Obs Qv hLift S1 ∅)
      · rcases interior_subset hi with ((hB0 | hEmp) | hT0) | hLoc0
        · exact Or.inl (Or.inl (Or.inl hB0))
        · exact hEmp.elim
        · exact Or.inl (Or.inr hT0)
        · exact Or.inr hLoc0
      · exact Or.inl (Or.inl (Or.inr ⟨hP, hi⟩))
    · exact Or.inl (Or.inr hT)
    · exact Or.inr hLoc

/-- `s24cNarrowParShellClUnion Qv` unconditionally satisfies `Cdx24FullTorProtected S1`
for EVERY Stage-1 handoff `S1` (cutting the protected thickness from `1/(32√2)` to `1/5120`). -/
theorem s24c_06c4_narrowShellCl_protected
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    Cdx24FullTorProtected S1 (s24cNarrowParShellClUnion Qv) := by
  intro l sgn α ρ hα0 hα hρ0 hρ y hy
  rcases hy with ⟨z, hz, rfl⟩
  have hn := cdx24_parTorus_subset_narrowShell sgn hα0 hα hρ0 hρ ⟨z, hz, rfl⟩
  rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn (extra05_abs_le_16_of_le hα0 hα) hρ0
    (extra05_rho_le_32_of_le hα hρ)).torusMap_eq]
  exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, _, ⟨hn.1, hn.2.2⟩, rfl⟩)))

/-- Narrow-shell Step-C target: suffices directly for `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc`
and frozen `Poincare4DModern.Core.hP1A_v3` (zero `Cdx24RestoreSeparatedCaps` and zero `ClosedLocForce`). -/
def S24CNarrowShellClStepCClosedLoc : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift),
      ∃ Z_sub24 : Set M,
        IsClosed Z_sub24 ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_sub24) ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_sub24) ∧
        ∀ {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
          (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4),
          (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
          ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
            (hClearV3 : V0Stage1ClearV3_ClosedLoc ε
              (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
                extra05E_crescentUnion Qv ∪ Z_sub24) S1),
            let F := extra05E_combinedCapFamily hε S1
              (fun x => ⟨(hClearV3.1.1.1 x).2.2.2.1, (hClearV3.1.1.1 x).2.2.2.2⟩)
            ∀ (pair : ∀ a b : F.Idx,
                SwarmV5.SwarmFilledPairing r (sub24_r1PreSlabQuarter η_fill) Qv.Q.bodyObstacle_v4
                  (F.cap a).disc.core (F.cap b).disc.core
                  {p : ClosedD2 × ClosedD2 |
                    (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                    (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
                  (fun p => manifoldTransverseSign4D P.orient
                    (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
              (Z_slab : Set M),
              IsClosed Z_slab →
              Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv) →
              (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
                  (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                  (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
                ∃ D' : C(ClosedD2, M),
                  (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
                    whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                      p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                      ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
                  Set.range D' ⊆ Z_slab ∧
                  HasControlDiameter r (sub24_r1SlabQuarter η_fill) (Set.range D')) →
              ∃ (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
                (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0),
                Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B
                  (s24cNarrowParShellClUnion Qv))

theorem s24c_06c4_sub24_closedLoc_of_narrowShellCl_stepC
    (hStep : S24CNarrowShellClStepCClosedLoc) :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe
  obtain ⟨Z, hZcl, hZw, hZc, hBuild⟩ := hStep η_fill Qv hLift hFull outCaps probe
  refine ⟨Z, hZcl, hZw, hZc, ?_⟩
  intro ε hε hεA S1 hClearCL F pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨C0, B, ⟨SC⟩⟩ := hBuild hε hεA S1 hClearCL pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  have hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv ∪ Z :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  exact cdx24_exact_sep_of_protected_stepC hFull
    (extra05E_stage1Clear_mono_Z hCar_sub hClearCL.1.1)
    hZsl_cl hZsl_disj B
    (s24cNarrowParShellClUnion_isClosed Qv hFull.cornerChart_lf)
    (s24cNarrowParShellClUnion_sub_shell Qv)
    (s24c_06c4_narrowShellCl_protected Qv hLift S1) SC

theorem s24c_06c4_hP1A_v3_of_narrowShellCl_stepC_and_sub25
    (hStep : S24CNarrowShellClStepCClosedLoc)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull
    (s24c_06c4_sub24_closedLoc_of_narrowShellCl_stepC hStep) h25

end PostStage1Guards

#print axioms s24c_06c4_zeroV_parTorus_avoid_baseObs_empty
#print axioms s24c_06c4_not_fullTorProtected_of_predeclared_punctured
#print axioms s24c_06c4_exists_S1_not_fullTorProtected_of_predeclared
#print axioms s24c_06c4_foreign_whitney_disj_parShell
#print axioms s24c_06c4_no_selfHit_in_open_parShell
#print axioms s24c_06c4_whitneyBad_disj_open_parShell
#print axioms s24c_06c4_postGuard_protected
#print axioms s24c_06c4_narrowShellCl_protected
#print axioms s24c_06c4_sub24_closedLoc_of_narrowShellCl_stepC
#print axioms s24c_06c4_hP1A_v3_of_narrowShellCl_stepC_and_sub25

end Poincare4DModern.Core
