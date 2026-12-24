import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_05C_Stage2FullCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B4A_StraightenedStage1Caps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module BdyV2_06A: Obstruction-14-Free Stage-2 Caps, Radial Collar Lifts & Transverse Corridor Square Caps
(`BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06A_Stage2StrOrthoAndRadialLift4D`)

Bridges `BdyV2_05C` (parametric Obstruction-14-free Stage-2 open-base / seam / torus caps) and
`R2B_05B4A` (Obstruction-14-free straightened Stage-1 caps via `S2BOwnBaseProbe`) directly to
uniform-radius normal collars and `V0_03A` / `R2B_05A` vertical-corridor unit-square caps!

All theorems stay strictly parametric over `{K_ext : Set M} (hK_cl : IsClosed K_ext)` (zero direct
reference to `v0Stage4Obs_noCapBdy`), so they instantiate cleanly with `K_ext ⊇ v0Stage4Obs_noCapBdy Qv`
while verifying under `.direct`.

Exports:
1. **Obstruction-14-Free Stage-1 Ortho Caps (`A` and `B`)**:
   - `bdyV2_negQuad_path_disj_v6KbB`
   - `bdyV2_stage1_str_ortho_cap_nobB_A`
   - `bdyV2_stage1_str_ortho_cap_nobB_B`
2. **Obstruction-14-Free Full Stage-2 Caps (`GA` `b_B`-free & `GB` vertical-corridor)**:
   - `bdyV2_stage2_GA_all_caps_str_nobB`
   - `bdyV2_stage2_GB_all_corridor_data_str`
3. **Uniform-Radius Radial Collar Lifts**:
   - `bdyV2_lift_cap_radius`
   - `bdyV2_lift_stage_base_cap_radius`
   - `bdyV2_lift_stage_torus_cap_radius`
   - `bdyV2_lift_corridor_data_radius`
   - `bdyV2_lift_stage_base_corridor_radius`
   - `bdyV2_lift_stage_torus_corridor_radius`
4. **Transverse Hit Circle Homotopy & Orientation-Agnostic Vertical-Corridor Square Cap**:
   - `bdyV2SqLift` (`BoundaryS1 → r2bUnitSqBdry`, right inverse of `r2bProjS1`)
   - `bdyV2_hit_homotopy_to_corridor_cap_sq` (handles both `sgn = true` and `sgn = false` via `S¹` twist!)
   - `bdyV2_transverse_pullback_hit_homotopy` (local `C^∞` transverse pullback → sphere homotopy on `‖v‖ = 1 + ε`)
   - `bdyV2_transverse_pullback_corridor_cap_sq` (one-shot composition for `r2b_parabLens_sq_cut_and_cap_vert_corridor`!)

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace unitInterval Classical

/-! ## Section 1: Obstruction-14-Free Stage-1 Ortho Caps & Full Stage-2 Caps -/

section StrOrthoAndStage2Caps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma bdyV2_str_orthoPath_disj_s2
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (isB : Bool)
    (s : unitInterval) (v : ClosedD2) :
    let γ := if isB then r2bOrthoPathB else r2bOrthoPathA
    (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∉
      (⋃ m : Qv.Q.S.κ, ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier) := by
  obtain ⟨ht0, ht1⟩ := r2bSeamAngle_bounds
  cases isB <;> dsimp only
  · refine s32c_posQuad_disj_stage2_bodies Qv hLift S1 S2_r1 l j
      (r2bOrthoPathA_props.2.2.1 s) ?_ ?_ v
    · let t : ℝ := -(1 - (s : ℝ)) * (Real.pi / 2) - (s : ℝ) * r2bSeamAngle
      change (r2bUnitCircle t : Euc 2) 0 ≥ 0
      rw [(bdyV2_r2bUnitCircle_coords t).1]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by dsimp only [t]; nlinarith [s.2.1, s.2.2], by dsimp only [t]; nlinarith [s.2.1, s.2.2]⟩
    · change (1 : ℝ) ≥ 0; norm_num
  · refine s32c_posQuad_disj_stage2_bodies Qv hLift S1 S2_r1 l j
      (r2bOrthoPathB_props.2.2.1 s) ?_ ?_ v
    · change (1 : ℝ) ≥ 0; norm_num
    · let t : ℝ := (1 - (s : ℝ)) * (Real.pi / 2) + (s : ℝ) * r2bSeamAngle
      change (r2bUnitCircle t : Euc 2) 0 ≥ 0
      rw [(bdyV2_r2bUnitCircle_coords t).1]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by dsimp only [t]; nlinarith [s.2.1, s.2.2], by dsimp only [t]; nlinarith [s.2.1, s.2.2]⟩

/-- Any path `γ` in `torusPunctured2D` whose first angle lies in `[-π/2, 0]` avoids `v6StepDKbB Qv`
on the ENTIRE closed normal fiber `ClosedD2` (both `.localFill` and `.parallelTorus`!). -/
lemma bdyV2_negQuad_path_disj_v6KbB
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (γ : C(unitInterval, BoundaryS1 × BoundaryS1))
    (hγ_mem : ∀ s : unitInterval, γ s ∈ torusPunctured2D)
    (hγ_negQuad : ∀ s : unitInterval, ∃ t : ℝ, -Real.pi / 2 ≤ t ∧ t ≤ 0 ∧ (γ s).1.1 = rotAngle2D t torusBaseE0)
    (s : unitInterval) (v : ClosedD2) :
    (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∉ v6StepDKbB Qv := by
  have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  have hk_kind := hKind l j
  have hk_ext := hExt l j
  cases hk : S1.kind l j with
  | localFill V fill h1 h2 h3 h4 h5 h6 =>
    obtain ⟨ε_lf, hεlf0, _, hlf⟩ :=
      v0_stage1_localFill_collar_clear_capBdy Qv hLift S1 hKind l j V fill h1 h2 h3 h4 h5 h6 hk
    intro hmem
    exact Set.disjoint_left.mp (hlf ε_lf hεlf0 le_rfl).2.2
      ⟨_, ⟨(γ s, v.1), ⟨hγ_mem s, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩, rfl⟩
      (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hmem)
  | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
    rw [hk] at hk_kind hk_ext
    obtain ⟨hα0, hα200, hρ8, _, _⟩ := hk_kind
    obtain ⟨ε_ext, hεext0, hExt_eq⟩ := hk_ext
    intro hmem
    by_cases hQ : ‖(γ s).1.1 - torusBaseE0‖ ^ 2 + ‖(γ s).2.1 - torusBaseE0‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2
    · obtain ⟨ε_in, hεin0, hin⟩ :=
        r2b_stage1_innerQ_collar_disj_all_capBdy Qv hLift hCorner_pw S1 hKind hExt l j
      exact (hin (γ s) v.1 (hγ_mem s) hQ (by linarith)).2
        (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hmem)
    · push Not at hQ
      have hlt54 : ∀ i : Fin 2, |v.1 i| < 5 / 4 := fun i => by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 i).trans hv1
        linarith
      rw [(hExt_eq (γ s).1 (γ s).2 v.1 hQ (by linarith)).2] at hmem
      obtain ⟨t, ht_lo, ht_hi, ht_eq⟩ := hγ_negQuad s
      change (Qv.Q.cornerChart m).chart.scaledEmbed
        (swarmParTorusMap sgn α ρ (torusThickMap (γ s).1.1 (γ s).2.1 v.1)) ∈ _ at hmem
      rw [ht_eq] at hmem
      exact r2b_parTorus_neg_quad_disj_v6KbB Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
        ht_lo ht_hi (γ s).2 (hlt54 0) (hlt54 1) hmem

private lemma bdyV2_stage1_str_negQuad_path_cap_nobB
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (γ : C(unitInterval, BoundaryS1 × BoundaryS1))
    (hγ_mem : ∀ s : unitInterval, γ s ∈ torusPunctured2D)
    (hγ1 : γ 1 ∈ torusPuncturedBdry)
    (hγ_negQuad : ∀ s : unitInterval, ∃ t : ℝ, -Real.pi / 2 ≤ t ∧ t ≤ 0 ∧ (γ s).1.1 = rotAngle2D t torusBaseE0)
    {K_extra U_shell : Set M} (hK_cl : IsClosed K_extra) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_extra)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_extra →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hPath_avoid_extra : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∉ K_extra) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor)
            (K_extra ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  have hSph_nobB : Disjoint (Set.range (S'.sphere l).core) (v6StepDKbB Qv) :=
    (Set.disjoint_iUnion_right.mpr fun k => hS'_cap l k).mono_right (r2b_v6StepDKbB_subset_v0AllCapBdy Qv)
  exact r2b_stage1_str_torus_cap_path_uncond Qv hLift ownProbe S1 hS1_own S2_r1 S' l j γ hγ_mem hγ1
    (hK_cl.union (bdyV2_v6StepDKbB_isClosed Qv)) hU_open
    (hSph_avoid.union_right hSph_nobB) hSph_shell
    (fun u hu hret v hmem => by
      rcases hmem with hKe | hKb
      · exact hBase_avoid_noOwn u hu hret v hKe
      · exfalso
        have hret_mem : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ S1.B.swarmRetainedBase S1.ρ l :=
          ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
            ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩
        rcases Set.mem_iUnion.mp (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hKb) with ⟨k, hk⟩
        exact Set.disjoint_left.mp (W.hRetBase_clear_capBdy k l) hret_mem hk)
    hS1_shell
    (fun s v hmem => hmem.elim (hPath_avoid_extra s v)
      (bdyV2_negQuad_path_disj_v6KbB Qv hLift hCorner_pw S1 hKind hExt l j γ hγ_mem hγ_negQuad s v))

/-- **Obstruction-14-Free `b_B`-Free Stage-1 Ortho Meridian Cap at `(r2bNegOrthoS1, torusBaseE0)` (`GA` anchor)**:
Allows `K_extra` to hit `S1.B.swarmRetainedBase S1.ρ l` on `{‖u‖ = 1}` AND on own-label
`swarmRound2ModelExactNeckAndSlab Qv l` (e.g., `K_extra = v0Stage4Obs_noCapBdy Qv ∪ K_s2`)! -/
theorem bdyV2_stage1_str_ortho_cap_nobB_A
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_extra U_shell : Set M} (hK_cl : IsClosed K_extra) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_extra)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_extra →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hPath_avoid_extra : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (r2bOrthoPathA s).1.1 (r2bOrthoPathA s).2.1 v.1) ∉ K_extra) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap r2bNegOrthoS1.1 torusBaseE0 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor)
            (K_extra ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  obtain ⟨h0, h1, hmem, hnq⟩ := r2bOrthoPathA_props
  obtain ⟨ε₀, hε₀, hcap⟩ := bdyV2_stage1_str_negQuad_path_cap_nobB Qv hLift hCorner_pw ownProbe
    S1 hS1_own hKind hExt S2_r1 W S' hS'_cap l j r2bOrthoPathA hmem h1 hnq
    hK_cl hU_open hSph_avoid hSph_shell hBase_avoid_noOwn hS1_shell hPath_avoid_extra
  exact ⟨ε₀, hε₀, fun ε hε hle => by
    obtain ⟨D, hDb, hDa, hDs⟩ := hcap ε hε hle
    exact ⟨D, fun w => by rw [hDb w, h0]; rfl, hDa, hDs⟩⟩

/-- **Obstruction-14-Free `b_B`-Free Stage-1 Ortho Meridian Cap at `(torusBaseE0, s32cOrthoS1)` (`GB` anchor)**:
Allows `K_extra` to hit `S1.B.swarmRetainedBase S1.ρ l` on `{‖u‖ = 1}` AND on own-label
`swarmRound2ModelExactNeckAndSlab Qv l` (e.g., `K_extra = v0Stage4Obs_noCapBdy Qv ∪ K_s2`)! -/
theorem bdyV2_stage1_str_ortho_cap_nobB_B
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_extra U_shell : Set M} (hK_cl : IsClosed K_extra) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_extra)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_extra →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hPath_avoid_extra : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (r2bOrthoPathB s).1.1 (r2bOrthoPathB s).2.1 v.1) ∉ K_extra) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap torusBaseE0 s32cOrthoS1.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor)
            (K_extra ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  obtain ⟨h0, h1, hmem, hnq⟩ := r2bOrthoPathB_props
  obtain ⟨ε₀, hε₀, hcap⟩ := bdyV2_stage1_str_negQuad_path_cap_nobB Qv hLift hCorner_pw ownProbe
    S1 hS1_own hKind hExt S2_r1 W S' hS'_cap l j r2bOrthoPathB hmem h1
    (fun s => ⟨0, by linarith [Real.pi_pos], le_rfl, hnq s⟩)
    hK_cl hU_open hSph_avoid hSph_shell hBase_avoid_noOwn hS1_shell hPath_avoid_extra
  exact ⟨ε₀, hε₀, fun ε hε hle => by
    obtain ⟨D, hDb, hDa, hDs⟩ := hcap ε hε hle
    exact ⟨D, fun w => by rw [hDb w, h0]; rfl, hDa, hDs⟩⟩

/-- **100% Obstruction-14-Free `b_B`-Free Stage-2 `GA` Full Meridian Caps (Open Base / Seam / Torus)**:
Compatible with `K_ext ⊇ v0Stage4Obs_noCapBdy Qv` (allows own-label `exactNeckAndSlab Qv l` and
`{‖u‖ = 1}` intersections on Stage-1 retained base)! -/
theorem bdyV2_stage2_GA_all_caps_str_nobB
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_ext →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hGA_avoid : Disjoint (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGA_shell : (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GA l j').stage
    let K_bad : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    (∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      let u_s := punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u_s, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) := by
  have hTor_sub : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening :=
    fun y hy => by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  refine bdyV2_stage2_GA_all_caps_nobB_of_orthoCap Qv hLift hCorner_pw S1 hKind hExt S2_r1 W3
    hS2_lf l j hK_cl hU_open hTor_avoid (hTor_sub.trans hS1_shell) hGA_avoid hGA_shell ?_
  refine bdyV2_stage1_str_ortho_cap_nobB_A Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt
    S2_r1 W3.toV2 S' hS'_cap l j
    (hK_cl.union (bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf).1) hU_open
    (hSph_avoid.union_right (Set.disjoint_iUnion_right.mpr fun m =>
      Set.disjoint_iUnion_right.mpr fun j'' => S'.hDisj_s2Body l m j''))
    hSph_shell
    (fun u hu hret v hm => hm.elim (hBase_avoid_noOwn u hu hret v) fun hs2 =>
      (Set.disjoint_left.mp (bdyV2_retainedBase_disj_stage2_bodies Qv hLift S1 S2_r1 l)
        ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
          ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩ hs2).elim)
    hS1_shell
    (fun s v hm => hm.elim
      (Set.disjoint_left.mp hTor_avoid
        ⟨_, ⟨(r2bOrthoPathA s, v), ⟨r2bOrthoPathA_props.2.2.1 s, trivial⟩, rfl⟩, rfl⟩)
      (bdyV2_str_orthoPath_disj_s2 Qv hLift S1 S2_r1 l j false s v))

/-- **100% Obstruction-14-Free Stage-2 `GB` Full Vertical-Corridor Data (Open Base / Seam / Torus)**:
Compatible with `K_ext ⊇ v0Stage4Obs_noCapBdy Qv` (allows own-label `exactNeckAndSlab Qv l` and
`{‖u‖ = 1}` intersections on Stage-1 retained base)! -/
theorem bdyV2_stage2_GB_all_corridor_data_str
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_ext →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hGB_avoid : Disjoint (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGB_shell : (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GB l j').stage
    let K_bad : Set M := K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    let HasCorData (bd : ℝ → BoundaryS1 → M) : Prop :=
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = bd r₀ z) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) (v6StepDKMB Qv W3.toV2.M_B) ∧
          Disjoint (Set.range D_outer) (v6StepDKbB Qv) ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval,
            H_all (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv)
    (∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4
        (punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1,
         (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      HasCorData fun r₀ z => st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) := by
  have hTor_sub : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening :=
    fun y hy => by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  refine bdyV2_stage2_GB_all_corridor_data_of_orthoCap Qv hLift hCorner_pw S1 hKind hExt S2_r1 W3
    hS2_lf l j hK_cl hU_open hTor_avoid (hTor_sub.trans hS1_shell) hGB_avoid hGB_shell ?_
  refine bdyV2_stage1_str_ortho_cap_nobB_B Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt
    S2_r1 W3.toV2 S' hS'_cap l j
    (hK_cl.union (bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf).1) hU_open
    (hSph_avoid.union_right (Set.disjoint_iUnion_right.mpr fun m =>
      Set.disjoint_iUnion_right.mpr fun j'' => S'.hDisj_s2Body l m j''))
    hSph_shell
    (fun u hu hret v hm => hm.elim (hBase_avoid_noOwn u hu hret v) fun hs2 =>
      (Set.disjoint_left.mp (bdyV2_retainedBase_disj_stage2_bodies Qv hLift S1 S2_r1 l)
        ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
          ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩ hs2).elim)
    hS1_shell
    (fun s v hm => hm.elim
      (Set.disjoint_left.mp hTor_avoid
        ⟨_, ⟨(r2bOrthoPathB s, v), ⟨r2bOrthoPathB_props.2.2.1 s, trivial⟩, rfl⟩, rfl⟩)
      (bdyV2_str_orthoPath_disj_s2 Qv hLift S1 S2_r1 l j true s v))

end StrOrthoAndStage2Caps

/-! ## Section 2: Uniform-Radius Radial Collar Lifts (`ClosedD2` & Corridor Data) -/

section RadialCollarLifts

variable {M : Type} [MetricSpace M]

/-- Bounded-target radial-collar lift of ANY `∃ r_max > 0, ∀ 0 < r₀ ≤ r_max` `ClosedD2` meridian cap
to a fixed uniform collar radius `1 + ε_target` (continuity required ONLY on `(1, 1 + ε_target]`)! -/
theorem bdyV2_lift_cap_radius
    {G_rad : ℝ → BoundaryS1 → M}
    {K_bad U_shell : Set M} {ε_target : ℝ} (hεt0 : 0 < ε_target)
    (hG_cont : ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ ε_target →
      Continuous (fun p : unitInterval × BoundaryS1 =>
        G_rad ((1 - (p.1 : ℝ)) * (1 + ε_target) + (p.1 : ℝ) * (1 + ε₁)) p.2))
    (hSmall : ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
      ∃ D : C(ClosedD2, M), (∀ w : BoundaryS1, D (boundaryS1ToD2 w) = G_rad (1 + r₀) w) ∧
        Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell)
    (hCollar : ∀ s : ℝ, 1 < s → s ≤ 1 + ε_target → ∀ w : BoundaryS1,
      G_rad s w ∉ K_bad ∧ G_rad s w ∈ U_shell) :
    ∃ D : C(ClosedD2, M),
      (∀ w : BoundaryS1, D (boundaryS1ToD2 w) = G_rad (1 + ε_target) w) ∧
      Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell := by
  obtain ⟨r_max, hrm0, hD⟩ := hSmall
  let ε₁ := min r_max ε_target
  have hε₁0 : 0 < ε₁ := lt_min hrm0 hεt0
  have hε₁_le : ε₁ ≤ ε_target := min_le_right _ _
  obtain ⟨D₁, hD1_b, hD1_d, hD1_s⟩ := hD ε₁ hε₁0 (min_le_left _ _)
  let rad : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * (1 + ε_target) + (t : ℝ) * (1 + ε₁)
  have hrad_b : ∀ t : unitInterval, 1 < rad t ∧ rad t ≤ 1 + ε_target := fun t => by
    dsimp only [rad]; constructor <;> nlinarith [t.2.1, t.2.2]
  let H_rad : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => G_rad (rad p.1) p.2, hG_cont ε₁ hε₁0 hε₁_le⟩
  have hmatch : ∀ w : BoundaryS1, H_rad (1, w) = D₁ (boundaryS1ToD2 w) := fun w => by
    change G_rad (rad 1) w = D₁ (boundaryS1ToD2 w); simp [rad, hD1_b w]
  let D := bdyV2GlueHomotopyToDisk H_rad D₁ hmatch
  obtain ⟨hDb, hD_sub⟩ := bdyV2GlueHomotopyToDisk_props H_rad D₁ hmatch
  have hH_av : Disjoint (Set.range H_rad) K_bad :=
    Set.disjoint_left.mpr fun _ ⟨⟨t, w⟩, hEq⟩ =>
      hEq ▸ (hCollar (rad t) (hrad_b t).1 (hrad_b t).2 w).1
  have hH_sh : Set.range H_rad ⊆ U_shell := by
    rintro _ ⟨⟨t, w⟩, rfl⟩; exact (hCollar (rad t) (hrad_b t).1 (hrad_b t).2 w).2
  exact ⟨D, fun w => (hDb w).trans (by change G_rad (rad 0) w = _; simp [rad]),
    (hH_av.union_left hD1_d).mono_left hD_sub, hD_sub.trans (Set.union_subset hH_sh hD1_s)⟩

/-- Bounded-target radial-collar lift of ANY `∃ r_max > 0, ∀ 0 < r₀ ≤ r_max` vertical-corridor cap
bundle to a fixed uniform collar radius `1 + ε_target`! -/
theorem bdyV2_lift_corridor_data_radius
    {G_rad : ℝ → BoundaryS1 → M}
    {K_bad K_bB K_MB U_shell : Set M} {ε_target : ℝ} (hεt0 : 0 < ε_target)
    (hG_cont : ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ ε_target →
      Continuous (fun p : unitInterval × BoundaryS1 =>
        G_rad ((1 - (p.1 : ℝ)) * (1 + ε_target) + (p.1 : ℝ) * (1 + ε₁)) p.2))
    (hSmall : ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
      ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
        0 < δ_arc ∧
        (∀ z : BoundaryS1, H_all (0, z) = G_rad (1 + r₀) z) ∧
        (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
        Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
        Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
        Disjoint (Set.range H_all) K_MB ∧
        Disjoint (Set.range D_outer) K_bB ∧
        (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB))
    (hCollar : ∀ s : ℝ, 1 < s → s ≤ 1 + ε_target → ∀ w : BoundaryS1,
      G_rad s w ∉ K_bad ∧ G_rad s w ∉ K_bB ∧ G_rad s w ∉ K_MB ∧ G_rad s w ∈ U_shell) :
    ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
      0 < δ_arc ∧
      (∀ z : BoundaryS1, H_all (0, z) = G_rad (1 + ε_target) z) ∧
      (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
      Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
      Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
      Disjoint (Set.range H_all) K_MB ∧
      Disjoint (Set.range D_outer) K_bB ∧
      (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB) := by
  obtain ⟨r_max, hrm0, hS⟩ := hSmall
  let ε₁ := min r_max ε_target
  have hε₁0 : 0 < ε₁ := lt_min hrm0 hεt0
  have hε₁_le : ε₁ ≤ ε_target := min_le_right _ _
  obtain ⟨H₁, D_out, θ₀, δ_arc, hδa0, hH10, hH11, hHD_av, hHD_sh, hH1_noMB, hD_nobB, hArc⟩ :=
    hS ε₁ hε₁0 (min_le_left _ _)
  let rad : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * (1 + ε_target) + (t : ℝ) * (1 + ε₁)
  have hrad_b : ∀ t : unitInterval, 1 < rad t ∧ rad t ≤ 1 + ε_target := fun t => by
    dsimp only [rad]; constructor <;> nlinarith [t.2.1, t.2.2]
  let H_rad : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => G_rad (rad p.1) p.2, hG_cont ε₁ hε₁0 hε₁_le⟩
  have hmatch : ∀ z : BoundaryS1, H_rad (1, z) = H₁ (0, z) := fun z => by
    change G_rad (rad 1) z = H₁ (0, z); simp [rad, hH10 z]
  let H_new := bdyV2ConcatHomotopy H_rad H₁ hmatch
  obtain ⟨hN0, hN1, hN_m⟩ := bdyV2ConcatHomotopy_props H_rad H₁ hmatch
  have hHnew_sub : Set.range H_new ⊆ Set.range H_rad ∪ Set.range H₁ := by
    rintro _ ⟨⟨s, z⟩, rfl⟩
    rcases hN_m s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; exact Or.inl ⟨(τ, z), hτ⟩
    · dsimp only at hτ; exact Or.inr ⟨(τ, z), hτ⟩
  have hHrad_av : Disjoint (Set.range H_rad) K_bad :=
    Set.disjoint_left.mpr fun _ ⟨⟨t, w⟩, hEq⟩ =>
      hEq ▸ (hCollar (rad t) (hrad_b t).1 (hrad_b t).2 w).1
  have hHrad_noMB : Disjoint (Set.range H_rad) K_MB :=
    Set.disjoint_left.mpr fun _ ⟨⟨t, w⟩, hEq⟩ =>
      hEq ▸ (hCollar (rad t) (hrad_b t).1 (hrad_b t).2 w).2.2.1
  have hHrad_sh : Set.range H_rad ⊆ U_shell := by
    rintro _ ⟨⟨t, w⟩, rfl⟩; exact (hCollar (rad t) (hrad_b t).1 (hrad_b t).2 w).2.2.2
  refine ⟨H_new, D_out, θ₀, δ_arc, hδa0,
    fun z => (hN0 z).trans (by change G_rad (rad 0) z = _; simp [rad]),
    fun z => (hN1 z).trans (hH11 z),
    (hHrad_av.union_left hHD_av).mono_left
      (Set.union_subset (hHnew_sub.trans (Set.union_subset_union_right _ Set.subset_union_left))
        (Set.subset_union_right.trans Set.subset_union_right)),
    Set.union_subset (hHnew_sub.trans (Set.union_subset hHrad_sh (Set.subset_union_left.trans hHD_sh)))
      (Set.subset_union_right.trans hHD_sh),
    (hHrad_noMB.union_left hH1_noMB).mono_left hHnew_sub,
    hD_nobB, fun θ hθ s hb => ?_⟩
  rcases hN_m s (r2bUnitCircle θ) with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
  · dsimp only at hτ; rw [← hτ] at hb
    exact (hCollar (rad τ) (hrad_b τ).1 (hrad_b τ).2 (r2bUnitCircle θ)).2.1 hb
  · dsimp only at hτ; rw [← hτ] at hb
    exact hArc θ hθ τ hb

section StageLifts

variable [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma bdyV2_rad_smul_continuous (ε₁ ε₂ : ℝ) :
    Continuous (fun p : unitInterval × BoundaryS1 =>
      ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) • p.2.1) :=
  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
    (continuous_subtype_val.comp continuous_snd)

/-- Lift a `SmoothModelSurfaceStage4D` base `ClosedD2` meridian cap to uniform radius `1 + ε_target`. -/
lemma bdyV2_lift_stage_base_cap_radius
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {u₀ : Euc 2} {ε_target : ℝ} (hεt0 : 0 < ε_target)
    {K_bad U_shell : Set M}
    (hDom : ∀ s : ℝ, 1 < s → s ≤ 1 + ε_target → ∀ w : BoundaryS1,
      euc2ProdToEuc4 (u₀, s • w.1) ∈ st.baseOpenDom)
    (hCollar : ∀ s : ℝ, 1 < s → s ≤ 1 + ε_target → ∀ w : BoundaryS1,
      st.baseMap (euc2ProdToEuc4 (u₀, s • w.1)) ∉ K_bad ∧
      st.baseMap (euc2ProdToEuc4 (u₀, s • w.1)) ∈ U_shell)
    (hSmall : ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
      ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
        Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) :
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + ε_target) • z.1))) ∧
      Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell :=
  bdyV2_lift_cap_radius (G_rad := fun s w => st.baseMap (euc2ProdToEuc4 (u₀, s • w.1))) hεt0
    (fun ε₁ hε₁ hle => st.contMDiffOn_baseMap.continuousOn.comp_continuous
      (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk (bdyV2_rad_smul_continuous ε₁ ε_target)))
      fun p => hDom _ (by nlinarith [p.1.2.1, p.1.2.2]) (by nlinarith [p.1.2.1, p.1.2.2]) p.2)
    hSmall hCollar

/-- Lift a `SmoothModelSurfaceStage4D` torus `ClosedD2` meridian cap to uniform radius `1 + ε_target`. -/
lemma bdyV2_lift_stage_torus_cap_radius
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) {θ₀ φ₀ : BoundaryS1} {ε_target : ℝ} (hεt0 : 0 < ε_target)
    {K_bad U_shell : Set M}
    (hDom : ∀ s : ℝ, 1 < s → s ≤ 1 + ε_target → ∀ w : BoundaryS1,
      torusThickMap θ₀.1 φ₀.1 (s • w.1) ∈ st.torusOpenDom j₂)
    (hCollar : ∀ s : ℝ, 1 < s → s ≤ 1 + ε_target → ∀ w : BoundaryS1,
      st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 (s • w.1)) ∉ K_bad ∧
      st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 (s • w.1)) ∈ U_shell)
    (hSmall : ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
      ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
        Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) :
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + ε_target) • z.1))) ∧
      Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell :=
  bdyV2_lift_cap_radius (G_rad := fun s w => st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 (s • w.1))) hεt0
    (fun ε₁ hε₁ hle => (st.contMDiffOn_torusMap j₂).continuousOn.comp_continuous
      (s32c_torusThickMap_continuous.comp ((continuous_const.prodMk continuous_const).prodMk (bdyV2_rad_smul_continuous ε₁ ε_target)))
      fun p => hDom _ (by nlinarith [p.1.2.1, p.1.2.2]) (by nlinarith [p.1.2.1, p.1.2.2]) p.2)
    hSmall hCollar

/-- Lift a `SmoothModelSurfaceStage4D` base vertical-corridor cap bundle to uniform radius `1 + ε_target`. -/
lemma bdyV2_lift_stage_base_corridor_radius
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {u₀ : Euc 2} {ε_target : ℝ} (hεt0 : 0 < ε_target)
    {K_bad K_bB K_MB U_shell : Set M}
    (hDom : ∀ s : ℝ, 1 < s → s ≤ 1 + ε_target → ∀ w : BoundaryS1,
      euc2ProdToEuc4 (u₀, s • w.1) ∈ st.baseOpenDom)
    (hCollar : ∀ s : ℝ, 1 < s → s ≤ 1 + ε_target → ∀ w : BoundaryS1,
      st.baseMap (euc2ProdToEuc4 (u₀, s • w.1)) ∉ K_bad ∧
      st.baseMap (euc2ProdToEuc4 (u₀, s • w.1)) ∉ K_bB ∧
      st.baseMap (euc2ProdToEuc4 (u₀, s • w.1)) ∉ K_MB ∧
      st.baseMap (euc2ProdToEuc4 (u₀, s • w.1)) ∈ U_shell)
    (hSmall : ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
      ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
        0 < δ_arc ∧
        (∀ z : BoundaryS1, H_all (0, z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
        (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
        Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
        Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
        Disjoint (Set.range H_all) K_MB ∧
        Disjoint (Set.range D_outer) K_bB ∧
        (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB)) :
    ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
      0 < δ_arc ∧
      (∀ z : BoundaryS1, H_all (0, z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + ε_target) • z.1))) ∧
      (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
      Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
      Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
      Disjoint (Set.range H_all) K_MB ∧
      Disjoint (Set.range D_outer) K_bB ∧
      (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB) :=
  bdyV2_lift_corridor_data_radius (G_rad := fun s w => st.baseMap (euc2ProdToEuc4 (u₀, s • w.1))) hεt0
    (fun ε₁ hε₁ hle => st.contMDiffOn_baseMap.continuousOn.comp_continuous
      (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk (bdyV2_rad_smul_continuous ε₁ ε_target)))
      fun p => hDom _ (by nlinarith [p.1.2.1, p.1.2.2]) (by nlinarith [p.1.2.1, p.1.2.2]) p.2)
    hSmall hCollar

/-- Lift a `SmoothModelSurfaceStage4D` torus vertical-corridor cap bundle to uniform radius `1 + ε_target`. -/
lemma bdyV2_lift_stage_torus_corridor_radius
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) {θ₀ φ₀ : BoundaryS1} {ε_target : ℝ} (hεt0 : 0 < ε_target)
    {K_bad K_bB K_MB U_shell : Set M}
    (hDom : ∀ s : ℝ, 1 < s → s ≤ 1 + ε_target → ∀ w : BoundaryS1,
      torusThickMap θ₀.1 φ₀.1 (s • w.1) ∈ st.torusOpenDom j₂)
    (hCollar : ∀ s : ℝ, 1 < s → s ≤ 1 + ε_target → ∀ w : BoundaryS1,
      st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 (s • w.1)) ∉ K_bad ∧
      st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 (s • w.1)) ∉ K_bB ∧
      st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 (s • w.1)) ∉ K_MB ∧
      st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 (s • w.1)) ∈ U_shell)
    (hSmall : ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
      ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ_c δ_arc : ℝ),
        0 < δ_arc ∧
        (∀ z : BoundaryS1, H_all (0, z) =
          st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
        (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
        Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
        Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
        Disjoint (Set.range H_all) K_MB ∧
        Disjoint (Set.range D_outer) K_bB ∧
        (∀ θ : ℝ, |θ - θ_c| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB)) :
    ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ_c δ_arc : ℝ),
      0 < δ_arc ∧
      (∀ z : BoundaryS1, H_all (0, z) =
        st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + ε_target) • z.1))) ∧
      (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
      Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
      Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
      Disjoint (Set.range H_all) K_MB ∧
      Disjoint (Set.range D_outer) K_bB ∧
      (∀ θ : ℝ, |θ - θ_c| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB) :=
  bdyV2_lift_corridor_data_radius (G_rad := fun s w => st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 (s • w.1))) hεt0
    (fun ε₁ hε₁ hle => (st.contMDiffOn_torusMap j₂).continuousOn.comp_continuous
      (s32c_torusThickMap_continuous.comp ((continuous_const.prodMk continuous_const).prodMk (bdyV2_rad_smul_continuous ε₁ ε_target)))
      fun p => hDom _ (by nlinarith [p.1.2.1, p.1.2.2]) (by nlinarith [p.1.2.1, p.1.2.2]) p.2)
    hSmall hCollar

end StageLifts

end RadialCollarLifts

/-! ## Section 3: Transverse Hit Circle Homotopy & Orientation-Agnostic Corridor Square Caps -/

section TransverseCorridorCaps

variable {M : Type} [MetricSpace M]

/-- Radial lift `BoundaryS1 → r2bUnitSqBdry`, `z ↦ (max |z 0| |z 1|)⁻¹ • z` (exact inverse of `r2bProjS1`). -/
def bdyV2SqLift (z : BoundaryS1) : Euc 2 :=
  (max |z.1 0| |z.1 1|)⁻¹ • z.1

lemma bdyV2_maxAbs_pos_of_boundaryS1 (z : BoundaryS1) : (1 / 2 : ℝ) ≤ max |z.1 0| |z.1 1| := by
  have hsq : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (norm_eq_one_of_boundaryS1 z)
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have h0 : |z.1 0| ≤ max |z.1 0| |z.1 1| := le_max_left _ _
  have h1 : |z.1 1| ≤ max |z.1 0| |z.1 1| := le_max_right _ _
  have hm0 : 0 ≤ max |z.1 0| |z.1 1| := le_trans (abs_nonneg _) h0
  nlinarith [sq_abs (z.1 0), sq_abs (z.1 1), abs_nonneg (z.1 0), abs_nonneg (z.1 1)]

lemma bdyV2_maxAbs_le_one_of_boundaryS1 (z : BoundaryS1) : max |z.1 0| |z.1 1| ≤ 1 := by
  have h1 := norm_eq_one_of_boundaryS1 z
  exact max_le
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z.1 0).trans_eq h1)
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z.1 1).trans_eq h1)

lemma bdyV2SqLift_continuous : Continuous bdyV2SqLift := by
  have hmax : Continuous (fun z : BoundaryS1 => max |z.1 0| |z.1 1|) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val).abs).max
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).abs)
  exact (hmax.inv₀ fun z => by linarith [bdyV2_maxAbs_pos_of_boundaryS1 z]).smul continuous_subtype_val

lemma bdyV2SqLift_mem_bdry (z : BoundaryS1) : bdyV2SqLift z ∈ r2bUnitSqBdry := by
  have hm_pos : 0 < max |z.1 0| |z.1 1| := by linarith [bdyV2_maxAbs_pos_of_boundaryS1 z]
  change max |(max |z.1 0| |z.1 1|)⁻¹ * z.1 0| |(max |z.1 0| |z.1 1|)⁻¹ * z.1 1| = 1
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hm_pos), ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hm_pos.le),
    inv_mul_cancel₀ hm_pos.ne']

lemma bdyV2SqLift_r2bProjS1 {u : Euc 2} (hu : u ∈ r2bUnitSqBdry) :
    bdyV2SqLift (r2bProjS1 u) = u := by
  have hu_ne : u ≠ 0 := by intro h0; subst h0; simp [r2bUnitSqBdry] at hu
  have hun_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hproj : (r2bProjS1 u : Euc 2) = ‖u‖⁻¹ • u := by
    unfold r2bProjS1; split_ifs with h0
    · exact (hu_ne h0).elim
    · rfl
  have hmax_eq : max |(r2bProjS1 u).1 0| |(r2bProjS1 u).1 1| = ‖u‖⁻¹ := by
    rw [hproj]
    change max |‖u‖⁻¹ * u 0| |‖u‖⁻¹ * u 1| = ‖u‖⁻¹
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hun_pos),
      ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hun_pos.le), show max |u 0| |u 1| = 1 from hu, mul_one]
  dsimp only [bdyV2SqLift]
  rw [hmax_eq, inv_inv, hproj, smul_smul, mul_inv_cancel₀ hun_pos.ne', one_smul]

private lemma bdyV2_rotAngle2D_continuous :
    Continuous (fun p : ℝ × Euc 2 => rotAngle2D p.1 p.2) := by
  have hEq : (fun p : ℝ × Euc 2 => rotAngle2D p.1 p.2) =
      fun p => WithLp.toLp 2
        ![Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1,
          Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1] := funext fun _ => rfl
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i => by
    fin_cases i
    · exact ((Real.continuous_cos.comp continuous_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd)).sub
        ((Real.continuous_sin.comp continuous_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd))
    · exact ((Real.continuous_sin.comp continuous_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd)).add
        ((Real.continuous_cos.comp continuous_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd))

/-- **Orientation-Agnostic Hit Homotopy → Vertical-Corridor Square Cap (`bdyV2_hit_homotopy_to_corridor_cap_sq`)**:
Given:
- a continuous circle map `g_col : C(BoundaryS1, M)` (e.g., `z ↦ Ψ(x_hit, (1 + ε) • z)`), avoiding
  `K_bad ∪ K_bB ∪ K_MB` inside `U_shell`,
- a sign `sgn : Bool` (`w_sgn z := if sgn then z else r2bReflS1 z`),
- a hit homotopy `PH : C(unitInterval × BoundaryS1, M)` from `f_bdry (bdyV2SqLift z)` to
  `g_col (w_sgn z)` avoiding `K_bad ∪ K_bB ∪ K_MB` inside `U_shell`,
- vertical-corridor cap data `(H_all, D_outer, θ₀, δ_arc)` starting at `H_all (0, z) = g_col z`,

prepends the 1-line `S¹` twist homotopy `s ↦ g_col (rotAngle2D (s * (θ₀ ± π/2)) (w_sgn z))` and
applies `r2b_corridor_annulus_cap_sq` to produce a continuous square cap `G : r2bUnitSq → M` matching
**`G u = f_bdry u` literally on `r2bUnitSqBdry`** with the **exact `V0_03A` vertical corridor**! -/
theorem bdyV2_hit_homotopy_to_corridor_cap_sq
    (f_bdry : Euc 2 → M)
    (g_col : C(BoundaryS1, M)) (sgn : Bool)
    (PH : C(unitInterval × BoundaryS1, M))
    (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M))
    {θ₀ δ_arc : ℝ} (hδa0 : 0 < δ_arc)
    {K_bad K_bB K_MB U_shell : Set M}
    (hPH0 : ∀ z : BoundaryS1, PH (0, z) = f_bdry (bdyV2SqLift z))
    (hPH1 : ∀ z : BoundaryS1, PH (1, z) = g_col (if sgn then z else r2bReflS1 z))
    (hPH_av : Disjoint (Set.range PH) K_bad)
    (hPH_nobB : Disjoint (Set.range PH) K_bB)
    (hPH_noMB : Disjoint (Set.range PH) K_MB)
    (hPH_sh : Set.range PH ⊆ U_shell)
    (hg_av : Disjoint (Set.range g_col) K_bad)
    (hg_nobB : Disjoint (Set.range g_col) K_bB)
    (hg_noMB : Disjoint (Set.range g_col) K_MB)
    (hg_sh : Set.range g_col ⊆ U_shell)
    (hH0 : ∀ z : BoundaryS1, H_all (0, z) = g_col z)
    (hH1 : ∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z))
    (hHD_av : Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad)
    (hHD_sh : Set.range H_all ∪ Set.range D_outer ⊆ U_shell)
    (hH_noMB : Disjoint (Set.range H_all) K_MB)
    (hD_nobB : Disjoint (Set.range D_outer) K_bB)
    (hArc : ∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB) :
    ∃ G : Euc 2 → M,
      ContinuousOn G r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry, G u = f_bdry u) ∧
      Disjoint (G '' r2bUnitSq) K_bad ∧
      G '' r2bUnitSq ⊆ U_shell ∧
      (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
  let φ : ℝ := if sgn then θ₀ + Real.pi / 2 else θ₀ - Real.pi / 2
  let wSgn : C(BoundaryS1, BoundaryS1) :=
    if sgn then ContinuousMap.id _ else ⟨r2bReflS1, r2bReflS1_continuous⟩
  let wSgnD : C(ClosedD2, ClosedD2) :=
    if sgn then ContinuousMap.id _ else ⟨r2bReflD2, r2bReflD2_continuous⟩
  have hwSgn_eq : ∀ z : BoundaryS1, wSgn z = if sgn then z else r2bReflS1 z := fun z => by
    cases sgn <;> rfl
  have hwSgn_bdry : ∀ z : BoundaryS1, wSgnD (boundaryS1ToD2 z) = boundaryS1ToD2 (wSgn z) := fun z => by
    cases sgn <;> (apply Subtype.ext; ext i; fin_cases i <;> rfl)
  let rotS1 : ℝ → BoundaryS1 → BoundaryS1 := fun a z =>
    ⟨rotAngle2D a z.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
  let rotD2 : ℝ → ClosedD2 → ClosedD2 := fun a w =>
    ⟨rotAngle2D a w.1, by rw [mem_closedBall_zero_iff, norm_rotAngle2D]; exact mem_closedBall_zero_iff.mp w.2⟩
  let H_twist : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => g_col (rotS1 ((p.1 : ℝ) * φ) (wSgn p.2)),
     g_col.continuous.comp (Continuous.subtype_mk
       (bdyV2_rotAngle2D_continuous.comp
         (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
           (continuous_subtype_val.comp (wSgn.continuous.comp continuous_snd)))) _)⟩
  let H_cor : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => H_all (p.1, rotS1 φ (wSgn p.2)),
     H_all.continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk
       (bdyV2_rotAngle2D_continuous.comp
         (continuous_const.prodMk (continuous_subtype_val.comp (wSgn.continuous.comp continuous_snd)))) _))⟩
  let D_out' : C(ClosedD2, M) :=
    ⟨fun w => D_outer (rotD2 φ (wSgnD w)),
     D_outer.continuous.comp (Continuous.subtype_mk
       (bdyV2_rotAngle2D_continuous.comp
         (continuous_const.prodMk (continuous_subtype_val.comp wSgnD.continuous))) _)⟩
  have hrot0 : ∀ z : BoundaryS1, rotS1 0 z = z := fun z => by
    apply Subtype.ext; ext i; fin_cases i <;> simp [rotS1, rotAngle2D]
  have hm1 : ∀ z : BoundaryS1, PH (1, z) = H_twist (0, z) := fun z => by
    rw [hPH1 z]; change g_col _ = g_col (rotS1 ((0 : ℝ) * φ) (wSgn z))
    rw [zero_mul, hrot0, hwSgn_eq]
  let H12 := bdyV2ConcatHomotopy PH H_twist hm1
  obtain ⟨h12_0, h12_1, h12_m⟩ := bdyV2ConcatHomotopy_props PH H_twist hm1
  have hm2 : ∀ z : BoundaryS1, H12 (1, z) = H_cor (0, z) := fun z => by
    rw [h12_1 z]; change g_col (rotS1 ((1 : ℝ) * φ) (wSgn z)) = H_all (0, rotS1 φ (wSgn z))
    rw [one_mul, hH0]
  let H_tot := bdyV2ConcatHomotopy H12 H_cor hm2
  obtain ⟨ht_0, ht_1, ht_m⟩ := bdyV2ConcatHomotopy_props H12 H_cor hm2
  have hHtw_sub : Set.range H_twist ⊆ Set.range g_col := by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  have hHcor_sub : Set.range H_cor ⊆ Set.range H_all := by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  have hD'_sub : Set.range D_out' ⊆ Set.range D_outer := by rintro _ ⟨w, rfl⟩; exact ⟨_, rfl⟩
  have hH12_sub : Set.range H12 ⊆ Set.range PH ∪ Set.range g_col := by
    rintro _ ⟨⟨s, z⟩, rfl⟩
    rcases h12_m s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; exact Or.inl ⟨(τ, z), hτ⟩
    · dsimp only at hτ; exact Or.inr (hHtw_sub ⟨(τ, z), hτ⟩)
  have hHtot_sub : Set.range H_tot ⊆ Set.range PH ∪ Set.range g_col ∪ Set.range H_all := by
    rintro _ ⟨⟨s, z⟩, rfl⟩
    rcases ht_m s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; exact Or.inl (hH12_sub ⟨(τ, z), hτ⟩)
    · dsimp only at hτ; exact Or.inr (hHcor_sub ⟨(τ, z), hτ⟩)
  have hProj_cont : ContinuousOn r2bProjS1 r2bUnitSqBdry :=
    r2bProjS1_continuousOn_ne_zero.mono fun u hu h0 => by
      have : max |u 0| |u 1| = 1 := hu; rw [h0] at this; simp at this
  let δ_bot : ℝ := min (1 / 2 : ℝ) (Real.sin (min δ_arc (Real.pi / 4)))
  have hδb0 : 0 < δ_bot := lt_min (by norm_num) <| Real.sin_pos_of_pos_of_lt_pi
    (lt_min hδa0 (by positivity)) ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
  have hBot : ∀ x ∈ Set.Icc (-δ_bot) δ_bot, ∀ s : unitInterval,
      H_tot (s, r2bProjS1 (WithLp.toLp 2 ![x, -1])) ∉ K_bB := fun x hx s hb => by
    let u : Euc 2 := WithLp.toLp 2 ![x, -1]
    rcases ht_m s (r2bProjS1 u) with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hb
      exact Set.disjoint_left.mp (hPH_nobB.union_left hg_nobB) (hH12_sub ⟨(τ, r2bProjS1 u), rfl⟩) hb
    · dsimp only at hτ; rw [← hτ] at hb
      have hsq : x ^ 2 + 1 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u, Real.norm_eq_abs, sq_abs]
      have hun_pos : 0 < ‖u‖ := by nlinarith [sq_nonneg x, norm_nonneg u]
      have hun_ge1 : 1 ≤ ‖u‖ := by nlinarith [sq_nonneg x, norm_nonneg u]
      let α : ℝ := Real.arcsin (x / ‖u‖)
      have hdiv_le : |x / ‖u‖| ≤ Real.sin (min δ_arc (Real.pi / 4)) := by
        rw [abs_div, abs_of_pos hun_pos]
        exact (div_le_self (abs_nonneg x) hun_ge1).trans ((abs_le.mpr hx).trans (min_le_right _ _))
      have hsin_le1 : Real.sin (min δ_arc (Real.pi / 4)) ≤ 1 := Real.sin_le_one _
      have hα_abs : |α| ≤ δ_arc := by
        have hm_le : min δ_arc (Real.pi / 4) ≤ Real.pi / 2 :=
          (min_le_right _ _).trans (by linarith [Real.pi_pos])
        have hm_nn : 0 ≤ min δ_arc (Real.pi / 4) := le_min hδa0.le (by positivity)
        rw [abs_le]
        have hhi : α ≤ min δ_arc (Real.pi / 4) := by
          rw [← Real.arcsin_sin (x := min δ_arc (Real.pi / 4)) (by linarith) hm_le]
          exact Real.arcsin_le_arcsin (abs_le.mp hdiv_le).2
        have hlo : -(min δ_arc (Real.pi / 4)) ≤ α := by
          rw [← Real.arcsin_sin (x := -(min δ_arc (Real.pi / 4))) (by linarith) (by linarith), Real.sin_neg]
          exact Real.arcsin_le_arcsin (abs_le.mp hdiv_le).1
        exact ⟨by linarith [min_le_left δ_arc (Real.pi / 4)], by linarith [min_le_left δ_arc (Real.pi / 4)]⟩
      have hsin_α : Real.sin α = x / ‖u‖ :=
        Real.sin_arcsin (abs_le.mp (hdiv_le.trans hsin_le1)).1 (abs_le.mp (hdiv_le.trans hsin_le1)).2
      have hcos_α : Real.cos α = 1 / ‖u‖ := by
        have hnn : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc
          ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
        have hcs := Real.cos_sq_add_sin_sq α; rw [hsin_α] at hcs
        have hc2 : Real.cos α ^ 2 = (1 / ‖u‖) ^ 2 := by field_simp [hun_pos.ne'] at hcs ⊢; linarith
        nlinarith [div_nonneg zero_le_one hun_pos.le]
      have hproj : (r2bProjS1 u : Euc 2) = ‖u‖⁻¹ • u := by
        unfold r2bProjS1; split_ifs with h0
        · exact absurd h0 (norm_pos_iff.mp hun_pos)
        · rfl
      cases sgn
      · have hw_eq : rotS1 φ (wSgn (r2bProjS1 u)) = r2bUnitCircle (θ₀ - α) := by
          apply Subtype.ext; ext i; fin_cases i
          · change Real.cos (θ₀ - Real.pi / 2) * (r2bProjS1 u).1 0 -
                Real.sin (θ₀ - Real.pi / 2) * (-(r2bProjS1 u).1 1) = (r2bUnitCircle (θ₀ - α) : Euc 2) 0
            rw [(bdyV2_r2bUnitCircle_coords _).1, hproj, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two,
              Real.cos_sub, hcos_α, hsin_α]
            simp [u, div_eq_inv_mul]; ring
          · change Real.sin (θ₀ - Real.pi / 2) * (r2bProjS1 u).1 0 +
                Real.cos (θ₀ - Real.pi / 2) * (-(r2bProjS1 u).1 1) = (r2bUnitCircle (θ₀ - α) : Euc 2) 1
            rw [(bdyV2_r2bUnitCircle_coords _).2, hproj, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two,
              Real.sin_sub, hcos_α, hsin_α]
            simp [u, div_eq_inv_mul]; ring
        change H_all (τ, rotS1 φ (wSgn (r2bProjS1 u))) ∈ K_bB at hb
        rw [hw_eq] at hb
        exact hArc (θ₀ - α) (by simpa [sub_sub_cancel_left, abs_neg] using hα_abs) τ hb
      · have hw_eq : rotS1 φ (wSgn (r2bProjS1 u)) = r2bUnitCircle (θ₀ + α) := by
          apply Subtype.ext; ext i; fin_cases i
          · change Real.cos (θ₀ + Real.pi / 2) * (r2bProjS1 u).1 0 -
                Real.sin (θ₀ + Real.pi / 2) * (r2bProjS1 u).1 1 = (r2bUnitCircle (θ₀ + α) : Euc 2) 0
            rw [(bdyV2_r2bUnitCircle_coords _).1, hproj, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
              Real.cos_add, hcos_α, hsin_α]
            simp [u, div_eq_inv_mul]; ring
          · change Real.sin (θ₀ + Real.pi / 2) * (r2bProjS1 u).1 0 +
                Real.cos (θ₀ + Real.pi / 2) * (r2bProjS1 u).1 1 = (r2bUnitCircle (θ₀ + α) : Euc 2) 1
            rw [(bdyV2_r2bUnitCircle_coords _).2, hproj, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
              Real.sin_add, hcos_α, hsin_α]
            simp [u, div_eq_inv_mul]; ring
        change H_all (τ, rotS1 φ (wSgn (r2bProjS1 u))) ∈ K_bB at hb
        rw [hw_eq] at hb
        exact hArc (θ₀ + α) (by simpa [add_sub_cancel_left] using hα_abs) τ hb
  obtain ⟨G, hG_c, hG_b, hG_rng, hG_v⟩ := r2b_corridor_annulus_cap_sq H_tot D_out'
    (fun z => by
      rw [ht_1 z]; change H_all (1, rotS1 φ (wSgn z)) = D_outer (rotD2 φ (wSgnD (boundaryS1ToD2 z)))
      rw [hH1, hwSgn_bdry]; rfl)
    (((hPH_noMB.union_left hg_noMB).union_left hH_noMB).mono_left hHtot_sub)
    (hD_nobB.mono_left hD'_sub) r2bProjS1 hProj_cont hδb0 (min_le_left _ _) hBot
  have hRng_sub : Set.range H_tot ∪ Set.range D_out' ⊆
      (Set.range PH ∪ Set.range g_col) ∪ (Set.range H_all ∪ Set.range D_outer) :=
    Set.union_subset
      (hHtot_sub.trans (Set.union_subset_union_right _ Set.subset_union_left))
      (hD'_sub.trans (Set.subset_union_right.trans Set.subset_union_right))
  refine ⟨G, hG_c, fun u hu => ?_,
    (((hPH_av.union_left hg_av).union_left hHD_av).mono_left (hG_rng.trans hRng_sub)),
    (hG_rng.trans hRng_sub).trans (Set.union_subset (Set.union_subset hPH_sh hg_sh) hHD_sh), hG_v⟩
  rw [hG_b u hu, ht_0, h12_0, hPH0, bdyV2SqLift_r2bProjS1 hu]

/-- **Local `C^∞` Transverse Pullback → Unit-Sphere Circle Homotopy (`bdyV2_transverse_pullback_hit_homotopy`)**:
Given an abstract normal-sphere map `Ψ_norm : Euc 2 → BoundaryS1 → M` continuous on `ball x_hit δ_x × univ`
and local transverse pullback coordinates `a, b : Euc 2 → Euc 2` with `a 0 = x_hit`, `b 0 = 0`,
`ContDiffAt ℝ ∞ b 0`, and `Bijective (fderiv ℝ b 0)`, yields `r_tay > 0` and `sgn : Bool` such that
for EVERY `0 < r_sq ≤ r_tay`:
1. `a (r_sq • u) ∈ ball x_hit δ_x` for all `u ∈ r2bUnitSq`,
2. `b (r_sq • u) ≠ 0` for all `u ∈ r2bUnitSq \ {0}`,
3. there is a continuous homotopy `PH : C(unitInterval × BoundaryS1, M)` from
   `Ψ_norm (a (r_sq • bdyV2SqLift z)) (r2bProjS1 (b (r_sq • bdyV2SqLift z)))` to
   `Ψ_norm x_hit (if sgn then z else r2bReflS1 z)` staying inside `Ψ_norm '' (ball x_hit δ_x ×ˢ univ)`!

Reusable for BOTH base charts AND torus charts, AND for BOTH `GA` (`ClosedD2`) and `GB` (corridor)! -/
theorem bdyV2_transverse_pullback_hit_homotopy
    (Ψ_norm : Euc 2 → BoundaryS1 → M) {x_hit : Euc 2} {δ_x : ℝ} (hδx0 : 0 < δ_x)
    (hΨ_cont : ContinuousOn (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2)
      (Metric.ball x_hit δ_x ×ˢ Set.univ))
    {a b : Euc 2 → Euc 2} {r_dom : ℝ} (hrdom0 : 0 < r_dom)
    (ha_cont : ContinuousOn a (Metric.ball (0 : Euc 2) r_dom)) (ha0 : a 0 = x_hit)
    (hb_cont : ContinuousOn b (Metric.ball (0 : Euc 2) r_dom)) (hb0 : b 0 = 0)
    (hb_cd : ContDiffAt ℝ ∞ b 0) (hb_bij : Function.Bijective (fderiv ℝ b 0)) :
    ∃ (r_tay : ℝ) (sgn : Bool), 0 < r_tay ∧ 2 * r_tay < r_dom ∧
      ∀ r_sq : ℝ, 0 < r_sq → r_sq ≤ r_tay →
        (∀ u ∈ r2bUnitSq, a (r_sq • u) ∈ Metric.ball x_hit δ_x) ∧
        (∀ u ∈ r2bUnitSq, u ≠ 0 → b (r_sq • u) ≠ 0) ∧
        ∃ PH : C(unitInterval × BoundaryS1, M),
          (∀ z : BoundaryS1, PH (0, z) =
            Ψ_norm (a (r_sq • bdyV2SqLift z)) (r2bProjS1 (b (r_sq • bdyV2SqLift z)))) ∧
          (∀ z : BoundaryS1, PH (1, z) = Ψ_norm x_hit (if sgn then z else r2bReflS1 z)) ∧
          Set.range PH ⊆ (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2) ''
            (Metric.ball x_hit δ_x ×ˢ Set.univ) := by
  let L : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ b 0
  let L_inv : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective L.toLinearMap hb_bij).toContinuousLinearEquiv
  let c_L : ℝ := (‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)⁻¹
  have hcL0 : 0 < c_L := by positivity
  have hcL_all : ∀ v : Euc 2, c_L * ‖v‖ ≤ ‖L v‖ := fun v => by
    have h1 : ‖v‖ = ‖L_inv.symm (L v)‖ := congrArg norm (L_inv.symm_apply_apply v).symm
    have h2 : ‖L_inv.symm (L v)‖ ≤ (‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1) * ‖L v‖ := by
      have hle : ‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2) (L v)‖ ≤
          ‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖L v‖ :=
        (L_inv.symm : Euc 2 →L[ℝ] Euc 2).le_opNorm (L v)
      change ‖L_inv.symm (L v)‖ ≤ _ at hle
      nlinarith [norm_nonneg (L v)]
    rw [← h1] at h2
    dsimp only [c_L]; rw [inv_mul_le_iff₀ (by positivity)]; exact h2
  have hb_o := (Asymptotics.isLittleO_iff.mp ((hb_cd.differentiableAt (by simp)).hasFDerivAt.isLittleO))
    (show 0 < c_L / 2 by positivity)
  rw [Metric.eventually_nhds_iff] at hb_o
  obtain ⟨r_b, hrb0, hrb⟩ := hb_o
  have ha_at : ContinuousAt a 0 := ha_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrdom0))
  obtain ⟨r_a, hra0, hra⟩ := Metric.continuousAt_iff.mp ha_at δ_x hδx0
  obtain ⟨sgn, H_gl, hgl0, hgl1⟩ := r2b_gl2_circle_homotopy L hb_bij
  let r_tay : ℝ := min (r_dom / 4) (min (r_a / 4) (r_b / 4))
  have hrt0 : 0 < r_tay := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hsq_norm : ∀ u ∈ r2bUnitSq, ‖u‖ ≤ 2 := fun u hu => by
    have h1 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have h0s : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu.1, abs_nonneg (u 0)]
    have h1s : u 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu.2, abs_nonneg (u 1)]
    nlinarith [norm_nonneg u]
  refine ⟨r_tay, sgn, hrt0, by linarith [min_le_left (r_dom / 4) (min (r_a / 4) (r_b / 4))],
    fun r_sq hr0 hrle => ?_⟩
  have hr_dom : 2 * r_sq < r_dom := by linarith [hrle.trans (min_le_left _ _)]
  have hr_a : 2 * r_sq < r_a := by linarith [hrle.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hr_b : 2 * r_sq < r_b := by linarith [hrle.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have hnorm_smul_sq : ∀ u ∈ r2bUnitSq, ‖r_sq • u‖ ≤ 2 * r_sq := fun u hu => by
    rw [norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith [hsq_norm u hu]
  have ha_in : ∀ u ∈ r2bUnitSq, a (r_sq • u) ∈ Metric.ball x_hit δ_x := fun u hu => by
    rw [Metric.mem_ball, ← ha0]
    exact hra (by rw [dist_zero_right]; exact (hnorm_smul_sq u hu).trans_lt hr_a)
  have hb_tay_est : ∀ h : Euc 2, ‖h‖ < r_b → ‖b h - L h‖ ≤ (c_L / 2) * ‖h‖ := fun h hh => by
    simpa [hb0, sub_zero, dist_zero_right] using hrb (by simpa [dist_zero_right] using hh)
  have hb_ne : ∀ u ∈ r2bUnitSq, u ≠ 0 → b (r_sq • u) ≠ 0 := fun u hu hne h0 => by
    have hpos : 0 < ‖r_sq • u‖ := norm_pos_iff.mpr (smul_ne_zero hr0.ne' hne)
    have hlt : ‖r_sq • u‖ < r_b := (hnorm_smul_sq u hu).trans_lt hr_b
    have h1 := hb_tay_est (r_sq • u) hlt
    rw [h0, zero_sub, norm_neg] at h1
    nlinarith [hcL_all (r_sq • u), hcL0, hpos]
  -- Homotopy 1 (`H_sq`): radial pullback from `bdyV2SqLift z` to `z` on `r2bUnitSq \ ball 0 1`!
  let γ_sq : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (1 - (p.1 : ℝ)) • bdyV2SqLift p.2 + (p.1 : ℝ) • p.2.1
  have hγsq_mem : ∀ p, γ_sq p ∈ r2bUnitSq := fun p => by
    have hm := r2bUnitSqBdry_subset (bdyV2SqLift_mem_bdry p.2)
    have hz1 := norm_eq_one_of_boundaryS1 p.2
    have hz0 : |p.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans_eq hz1
    have hz1' : |p.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans_eq hz1
    constructor
    · change |(1 - (p.1 : ℝ)) * (bdyV2SqLift p.2) 0 + (p.1 : ℝ) * p.2.1 0| ≤ 1
      calc |(1 - (p.1 : ℝ)) * (bdyV2SqLift p.2) 0 + (p.1 : ℝ) * p.2.1 0|
          ≤ |(1 - (p.1 : ℝ)) * (bdyV2SqLift p.2) 0| + |(p.1 : ℝ) * p.2.1 0| := abs_add_le _ _
        _ = (1 - (p.1 : ℝ)) * |(bdyV2SqLift p.2) 0| + (p.1 : ℝ) * |p.2.1 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [p.1.2.2]), abs_of_nonneg p.1.2.1]
        _ ≤ (1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * 1 := by nlinarith [hm.1, hz0, p.1.2.1, p.1.2.2]
        _ = 1 := by ring
    · change |(1 - (p.1 : ℝ)) * (bdyV2SqLift p.2) 1 + (p.1 : ℝ) * p.2.1 1| ≤ 1
      calc |(1 - (p.1 : ℝ)) * (bdyV2SqLift p.2) 1 + (p.1 : ℝ) * p.2.1 1|
          ≤ |(1 - (p.1 : ℝ)) * (bdyV2SqLift p.2) 1| + |(p.1 : ℝ) * p.2.1 1| := abs_add_le _ _
        _ = (1 - (p.1 : ℝ)) * |(bdyV2SqLift p.2) 1| + (p.1 : ℝ) * |p.2.1 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [p.1.2.2]), abs_of_nonneg p.1.2.1]
        _ ≤ (1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * 1 := by nlinarith [hm.2, hz1', p.1.2.1, p.1.2.2]
        _ = 1 := by ring
  have hγsq_ne : ∀ p, γ_sq p ≠ 0 := fun p => by
    have hm_pos : 0 < max |p.2.1 0| |p.2.1 1| := by linarith [bdyV2_maxAbs_pos_of_boundaryS1 p.2]
    have hm_le1 : max |p.2.1 0| |p.2.1 1| ≤ 1 := bdyV2_maxAbs_le_one_of_boundaryS1 p.2
    have hinv_ge1 : 1 ≤ (max |p.2.1 0| |p.2.1 1|)⁻¹ := (one_le_inv₀ hm_pos).mpr hm_le1
    have hEq : γ_sq p = ((1 - (p.1 : ℝ)) * (max |p.2.1 0| |p.2.1 1|)⁻¹ + (p.1 : ℝ)) • p.2.1 := by
      dsimp only [γ_sq, bdyV2SqLift]; module
    rw [hEq]
    exact smul_ne_zero (by nlinarith [p.1.2.1, p.1.2.2])
      (norm_ne_zero_iff.mp (by rw [norm_eq_one_of_boundaryS1]; norm_num))
  have hγsq_cont : Continuous γ_sq :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (bdyV2SqLift_continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))
  have hrγ_cont : Continuous (fun p => r_sq • γ_sq p) := hγsq_cont.const_smul r_sq
  have hrγ_ball : ∀ p, r_sq • γ_sq p ∈ Metric.ball (0 : Euc 2) r_dom := fun p => by
    rw [Metric.mem_ball, dist_zero_right]; exact (hnorm_smul_sq _ (hγsq_mem p)).trans_lt hr_dom
  let H_sq : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => Ψ_norm (a (r_sq • γ_sq p)) (r2bProjS1 (b (r_sq • γ_sq p))),
     hΨ_cont.comp_continuous
       ((ha_cont.comp_continuous hrγ_cont hrγ_ball).prodMk
         (r2bProjS1_continuousOn_ne_zero.comp_continuous
           (hb_cont.comp_continuous hrγ_cont hrγ_ball) fun p => hb_ne _ (hγsq_mem p) (hγsq_ne p)))
       fun p => ⟨ha_in _ (hγsq_mem p), trivial⟩⟩
  -- Homotopy 2 (`H_tay`): slide `a(r_sq • z) → x_hit` and `b(r_sq • z) → L(r_sq • z)`!
  have hz_sq : ∀ z : BoundaryS1, z.1 ∈ r2bUnitSq := fun z =>
    ⟨(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z.1 0).trans_eq (norm_eq_one_of_boundaryS1 z),
     (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z.1 1).trans_eq (norm_eq_one_of_boundaryS1 z)⟩
  let a_lin : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (1 - (p.1 : ℝ)) • a (r_sq • p.2.1) + (p.1 : ℝ) • x_hit
  let b_lin : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (1 - (p.1 : ℝ)) • b (r_sq • p.2.1) + (p.1 : ℝ) • L (r_sq • p.2.1)
  have hal_in : ∀ p, a_lin p ∈ Metric.ball x_hit δ_x := fun p => by
    have h1 : a (r_sq • p.2.1) ∈ Metric.ball x_hit δ_x := ha_in _ (hz_sq p.2)
    rw [Metric.mem_ball, dist_eq_norm] at h1 ⊢
    have hsub : a_lin p - x_hit = (1 - (p.1 : ℝ)) • (a (r_sq • p.2.1) - x_hit) := by
      dsimp only [a_lin]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.2])]
    nlinarith [norm_nonneg (a (r_sq • p.2.1) - x_hit), p.1.2.1, p.1.2.2]
  have hbl_ne : ∀ p, b_lin p ≠ 0 := fun p h0 => by
    have hnr : ‖r_sq • p.2.1‖ = r_sq := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_one_of_boundaryS1, mul_one]
    have hest := hb_tay_est (r_sq • p.2.1) (by linarith)
    have hrew : b_lin p = L (r_sq • p.2.1) + (1 - (p.1 : ℝ)) • (b (r_sq • p.2.1) - L (r_sq • p.2.1)) := by
      dsimp only [b_lin]; module
    have hL_eq : L (r_sq • p.2.1) = -((1 - (p.1 : ℝ)) • (b (r_sq • p.2.1) - L (r_sq • p.2.1))) :=
      eq_neg_of_add_eq_zero_left (hrew.symm.trans h0)
    have hLn : ‖L (r_sq • p.2.1)‖ ≤ (c_L / 2) * r_sq := by
      rw [hL_eq, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.2])]
      nlinarith [norm_nonneg (b (r_sq • p.2.1) - L (r_sq • p.2.1)), p.1.2.1, p.1.2.2, hnr]
    have hLlo := hcL_all (r_sq • p.2.1); rw [hnr] at hLlo; nlinarith [hcL0, hr0]
  have hrz_cont : Continuous (fun p : unitInterval × BoundaryS1 => r_sq • p.2.1) :=
    (continuous_subtype_val.comp continuous_snd).const_smul r_sq
  have hrz_ball : ∀ p : unitInterval × BoundaryS1, r_sq • p.2.1 ∈ Metric.ball (0 : Euc 2) r_dom := fun p => by
    rw [Metric.mem_ball, dist_zero_right]; exact (hnorm_smul_sq _ (hz_sq p.2)).trans_lt hr_dom
  let H_tay : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => Ψ_norm (a_lin p) (r2bProjS1 (b_lin p)),
     hΨ_cont.comp_continuous
       ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (ha_cont.comp_continuous hrz_cont hrz_ball)).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).prodMk
         (r2bProjS1_continuousOn_ne_zero.comp_continuous
           (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              (hb_cont.comp_continuous hrz_cont hrz_ball)).add
            ((continuous_subtype_val.comp continuous_fst).smul (L.continuous.comp hrz_cont))) hbl_ne))
       fun p => ⟨hal_in p, trivial⟩⟩
  -- Homotopy 3 (`H_lin`): reverse `r2b_gl2_circle_homotopy` from `‖L z‖⁻¹ • L z` to `w_sgn z`!
  let H_lin : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => Ψ_norm x_hit (H_gl (unitInterval.symm p.1, p.2)),
     hΨ_cont.comp_continuous
       (continuous_const.prodMk
         (H_gl.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)))
       fun _ => ⟨Metric.mem_ball_self hδx0, trivial⟩⟩
  have hm1 : ∀ z : BoundaryS1, H_sq (1, z) = H_tay (0, z) := fun z => by
    change Ψ_norm (a (r_sq • γ_sq (1, z))) (r2bProjS1 (b (r_sq • γ_sq (1, z)))) =
      Ψ_norm (a_lin (0, z)) (r2bProjS1 (b_lin (0, z)))
    simp [γ_sq, a_lin, b_lin]
  let H12 := bdyV2ConcatHomotopy H_sq H_tay hm1
  obtain ⟨h12_0, h12_1, h12_m⟩ := bdyV2ConcatHomotopy_props H_sq H_tay hm1
  have hm2 : ∀ z : BoundaryS1, H12 (1, z) = H_lin (0, z) := fun z => by
    rw [h12_1 z]
    change Ψ_norm (a_lin (1, z)) (r2bProjS1 (b_lin (1, z))) = Ψ_norm x_hit (H_gl (unitInterval.symm 0, z))
    rw [unitInterval.symm_zero]
    have ha1 : a_lin (1, z) = x_hit := by simp [a_lin]
    have hb1 : b_lin (1, z) = r_sq • L z.1 := by simp [b_lin, map_smul]
    have hLz_ne : L z.1 ≠ 0 := by
      have := hcL_all z.1; rw [norm_eq_one_of_boundaryS1, mul_one] at this
      exact norm_pos_iff.mp (by linarith)
    have hproj_eq : r2bProjS1 (r_sq • L z.1) = H_gl (1, z) := by
      apply Subtype.ext; rw [hgl1 z]
      unfold r2bProjS1; split_ifs with h0
      · exact (smul_ne_zero hr0.ne' hLz_ne h0).elim
      · change ‖r_sq • L z.1‖⁻¹ • (r_sq • L z.1) = ‖L z.1‖⁻¹ • L z.1
        rw [norm_smul, Real.norm_of_nonneg hr0.le, smul_smul]
        congr 1; field_simp [hr0.ne', (norm_pos_iff.mpr hLz_ne).ne']
    rw [ha1, hb1, hproj_eq]
  let PH := bdyV2ConcatHomotopy H12 H_lin hm2
  obtain ⟨hP0, hP1, hP_m⟩ := bdyV2ConcatHomotopy_props H12 H_lin hm2
  refine ⟨ha_in, hb_ne, PH,
    fun z => (hP0 z).trans ((h12_0 z).trans (by simp [H_sq, γ_sq])),
    fun z => (hP1 z).trans (by
      change Ψ_norm x_hit (H_gl (unitInterval.symm 1, z)) = _
      rw [unitInterval.symm_one, hgl0 z]), ?_⟩
  rintro _ ⟨⟨s, z⟩, rfl⟩
  rcases hP_m s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
  · dsimp only at hτ; rw [← hτ]
    rcases h12_m τ z with ⟨τ', _, hτ'⟩ | ⟨τ', _, hτ'⟩
    · dsimp only at hτ'; rw [← hτ']
      exact ⟨(a (r_sq • γ_sq (τ', z)), r2bProjS1 (b (r_sq • γ_sq (τ', z)))),
        ⟨ha_in _ (hγsq_mem (τ', z)), trivial⟩, rfl⟩
    · dsimp only at hτ'; rw [← hτ']
      exact ⟨(a_lin (τ', z), r2bProjS1 (b_lin (τ', z))), ⟨hal_in (τ', z), trivial⟩, rfl⟩
  · dsimp only at hτ; rw [← hτ]
    exact ⟨(x_hit, H_gl (unitInterval.symm τ, z)), ⟨Metric.mem_ball_self hδx0, trivial⟩, rfl⟩

/-- **One-Shot Transverse Pullback → Vertical-Corridor Square Cap (`bdyV2_transverse_pullback_corridor_cap_sq`)**:
Directly composes `bdyV2_transverse_pullback_hit_homotopy` with `bdyV2_hit_homotopy_to_corridor_cap_sq`!
Given a chart radial pushout `f_out` satisfying
`f_out (p_hit + r_sq • u) = Ψ_norm (a (r_sq • u)) (r2bProjS1 (b (r_sq • u)))` on `u ∈ r2bUnitSqBdry`
and lifted vertical-corridor cap data `(H_all, D_outer, θ₀, δ_arc)` around `Ψ_norm x_hit`,
outputs `G : Euc 2 → M` ready to plug straight into `r2b_parabLens_sq_cut_and_cap_vert_corridor`! -/
theorem bdyV2_transverse_pullback_corridor_cap_sq
    (Ψ_norm : Euc 2 → BoundaryS1 → M) {x_hit : Euc 2} {δ_x : ℝ} (hδx0 : 0 < δ_x)
    (hΨ_cont : ContinuousOn (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2)
      (Metric.ball x_hit δ_x ×ˢ Set.univ))
    {K_bad K_bB K_MB U_shell : Set M}
    (hΨ_clear : ∀ u ∈ Metric.ball x_hit δ_x, ∀ z : BoundaryS1,
      Ψ_norm u z ∉ K_bad ∧ Ψ_norm u z ∉ K_bB ∧ Ψ_norm u z ∉ K_MB ∧ Ψ_norm u z ∈ U_shell)
    {a b : Euc 2 → Euc 2} {r_dom : ℝ} (hrdom0 : 0 < r_dom)
    (ha_cont : ContinuousOn a (Metric.ball (0 : Euc 2) r_dom)) (ha0 : a 0 = x_hit)
    (hb_cont : ContinuousOn b (Metric.ball (0 : Euc 2) r_dom)) (hb0 : b 0 = 0)
    (hb_cd : ContDiffAt ℝ ∞ b 0) (hb_bij : Function.Bijective (fderiv ℝ b 0))
    (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M))
    {θ₀ δ_arc : ℝ} (hδa0 : 0 < δ_arc)
    (hH0 : ∀ z : BoundaryS1, H_all (0, z) = Ψ_norm x_hit z)
    (hH1 : ∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z))
    (hHD_av : Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad)
    (hHD_sh : Set.range H_all ∪ Set.range D_outer ⊆ U_shell)
    (hH_noMB : Disjoint (Set.range H_all) K_MB)
    (hD_nobB : Disjoint (Set.range D_outer) K_bB)
    (hArc : ∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB) :
    ∃ r_tay : ℝ, 0 < r_tay ∧ 2 * r_tay < r_dom ∧
      ∀ r_sq : ℝ, 0 < r_sq → r_sq ≤ r_tay →
        (∀ u ∈ r2bUnitSq, a (r_sq • u) ∈ Metric.ball x_hit δ_x) ∧
        (∀ u ∈ r2bUnitSq, u ≠ 0 → b (r_sq • u) ≠ 0) ∧
        ∃ G : Euc 2 → M,
          ContinuousOn G r2bUnitSq ∧
          (∀ u ∈ r2bUnitSqBdry, G u = Ψ_norm (a (r_sq • u)) (r2bProjS1 (b (r_sq • u)))) ∧
          Disjoint (G '' r2bUnitSq) K_bad ∧
          G '' r2bUnitSq ⊆ U_shell ∧
          (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
            ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
  obtain ⟨r_tay, sgn, hrt0, hrt_dom, hPull⟩ := bdyV2_transverse_pullback_hit_homotopy
    Ψ_norm hδx0 hΨ_cont hrdom0 ha_cont ha0 hb_cont hb0 hb_cd hb_bij
  let g_col : C(BoundaryS1, M) :=
    ⟨fun z => Ψ_norm x_hit z,
     hΨ_cont.comp_continuous (continuous_const.prodMk continuous_id)
       fun _ => ⟨Metric.mem_ball_self hδx0, trivial⟩⟩
  have hSph_av : Disjoint ((fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2) '' (Metric.ball x_hit δ_x ×ˢ Set.univ)) K_bad :=
    Set.disjoint_left.mpr fun _ ⟨p, hp, hEq⟩ => hEq ▸ (hΨ_clear p.1 hp.1 p.2).1
  have hSph_nobB : Disjoint ((fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2) '' (Metric.ball x_hit δ_x ×ˢ Set.univ)) K_bB :=
    Set.disjoint_left.mpr fun _ ⟨p, hp, hEq⟩ => hEq ▸ (hΨ_clear p.1 hp.1 p.2).2.1
  have hSph_noMB : Disjoint ((fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2) '' (Metric.ball x_hit δ_x ×ˢ Set.univ)) K_MB :=
    Set.disjoint_left.mpr fun _ ⟨p, hp, hEq⟩ => hEq ▸ (hΨ_clear p.1 hp.1 p.2).2.2.1
  have hSph_sh : (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2) '' (Metric.ball x_hit δ_x ×ˢ Set.univ) ⊆ U_shell := by
    rintro _ ⟨p, hp, rfl⟩; exact (hΨ_clear p.1 hp.1 p.2).2.2.2
  have hg_sub : Set.range g_col ⊆ (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2) '' (Metric.ball x_hit δ_x ×ˢ Set.univ) := by
    rintro _ ⟨z, rfl⟩; exact ⟨(x_hit, z), ⟨Metric.mem_ball_self hδx0, trivial⟩, rfl⟩
  refine ⟨r_tay, hrt0, hrt_dom, fun r_sq hr0 hrle => ?_⟩
  obtain ⟨ha_in, hb_ne, PH, hPH0, hPH1, hPH_sub⟩ := hPull r_sq hr0 hrle
  exact ⟨ha_in, hb_ne, bdyV2_hit_homotopy_to_corridor_cap_sq
    (fun u => Ψ_norm (a (r_sq • u)) (r2bProjS1 (b (r_sq • u))))
    g_col sgn PH H_all D_outer hδa0 hPH0 hPH1
    (hSph_av.mono_left hPH_sub) (hSph_nobB.mono_left hPH_sub)
    (hSph_noMB.mono_left hPH_sub) (hPH_sub.trans hSph_sh)
    (hSph_av.mono_left hg_sub) (hSph_nobB.mono_left hg_sub)
    (hSph_noMB.mono_left hg_sub) (hg_sub.trans hSph_sh)
    hH0 hH1 hHD_av hHD_sh hH_noMB hD_nobB hArc⟩

end TransverseCorridorCaps

#print axioms bdyV2_negQuad_path_disj_v6KbB
#print axioms bdyV2_stage1_str_ortho_cap_nobB_A
#print axioms bdyV2_stage1_str_ortho_cap_nobB_B
#print axioms bdyV2_stage2_GA_all_caps_str_nobB
#print axioms bdyV2_stage2_GB_all_corridor_data_str
#print axioms bdyV2_lift_cap_radius
#print axioms bdyV2_lift_corridor_data_radius
#print axioms bdyV2_lift_stage_base_cap_radius
#print axioms bdyV2_lift_stage_torus_cap_radius
#print axioms bdyV2_lift_stage_base_corridor_radius
#print axioms bdyV2_lift_stage_torus_corridor_radius
#print axioms bdyV2SqLift_r2bProjS1
#print axioms bdyV2_hit_homotopy_to_corridor_cap_sq
#print axioms bdyV2_transverse_pullback_hit_homotopy
#print axioms bdyV2_transverse_pullback_corridor_cap_sq

end Poincare4DModern.Core
