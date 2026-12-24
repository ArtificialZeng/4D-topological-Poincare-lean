import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_04_StepCPushDownAndAutoChain4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module 05: Concrete Stage-1 & Stage-2 `(9/20)`-Shell Push-Down Specialization
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_05_Stage1AndStage2TubedPushDown4D`)

Specializes the general Step C push-down engines of `S32C_01`–`S32C_04` directly onto the live
`V0_01B` Stage-1/Stage-2 structures `(Qv, S1, S2_r1, W, S')`:

1. **`s32c_stage1_and_sphere_in_quarter_shell`**:
   From ANY single hit `y₁ ∈ (S1.T l).stage.toThickened.thickening` inside the `(1/10) * R` shell
   around `p₀`, proves `(S1.T l).stage.toThickened.thickening ⊆ (101/1000) * R` shell AND
   `Set.range (S'.sphere l).core ⊆ (23/100) * R` shell (`⊂ (1/4) * R`!).
2. **`s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell`**:
   From ANY single hit `y₁ ∈ (S2_r1.GA l j).bodyCarrier` (resp. `(S2_r1.GB l j).bodyCarrier`)
   inside the `(11/100) * R` shell around `p₀`, proves:
   - `(S2_r1.GA/GB l j).bodyCarrier ⊆ (24/100) * R` shell,
   - `(S1.T l).stage.toThickened.thickening ⊆ (241/1000) * R` shell, AND
   - `Set.range (S'.sphere l).core ⊆ (37/100) * R` shell (`⊂ (9/20) * R`, leaving `8/100 * R` open
     collar headroom for `03D1B` / `03D2A`!).
3. **`s32c_stage1_retainedBase_pushdown_one`**:
   Specializes `S32C_04.s32c_single_chart_transverse_pushdown_cap` directly to `(S1.B.base l).F (S1.ρ l)`
   with `S32C_03.s32c_puncturedDisk_path_avoiding_balls`, `s32c_stage1_hit_meridian_cap_of_exit`, and
   `s32c_stage1_retainedBase_meridian_cap`, clearing `(S1.B.base l).F (S1.ρ l) '' (A_ret ×ˢ ClosedD2)`
   completely off `parabLens2D` inside the `(1/4) * R` shell!
4. **`s32c_stage1_torus_pushdown_one`**:
   Specializes `S32C_04.s32c_single_torus_transverse_pushdown_cap` directly to `(S1.t l).torusMap j`
   with `S32C_03.s32c_stage1_torus_meridian_cap`, clearing `(S1.t l).torusMap j '' modelPuncturedTorus4D`
   completely off `parabLens2D` inside the `(1/4) * R` shell!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

section ConcreteShellContainment

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Stage-1 + Second-Sphere `(1/4)`-Shell Containment (`s32c_stage1_and_sphere_in_quarter_shell`)**:
If ANY point `y₁ ∈ (S1.T l).stage.toThickened.thickening` lies in the `(1/10) * R` shell around `p₀`,
then ALL of `(S1.T l).stage.toThickened.thickening` lies in the `(101/1000) * R` shell AND ALL of
`Set.range (S'.sphere l).core` lies in the `(23/100) * R` shell (`< (1/4) * R`). -/
theorem s32c_stage1_and_sphere_in_quarter_shell
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (S' : V0SecondSphereFamily η_fill Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) {p₀ y₁ : M}
    (hy₁_S1 : y₁ ∈ (S1.T l).stage.toThickened.thickening)
    (hy₁_sh : dist (r p₀) (r y₁) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) :
    (∀ y ∈ (S1.T l).stage.toThickened.thickening,
      dist (r p₀) (r y) < (101 / 1000 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) ∧
    (∀ y ∈ Set.range (S'.sphere l).core,
      dist (r p₀) (r y) < (23 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) := by
  let y_hit : M := (S'.sphere l).core (S'.u_hit l)
  have hy_hit_S1 : y_hit ∈ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]
    exact Or.inl (S'.hHit_mem_base l)
  have hy_hit_sph : y_hit ∈ Set.range (S'.sphere l).framing :=
    (S'.sphere l).range_core_subset ⟨S'.u_hit l, rfl⟩
  have hS1_small := S1.stage1_small_capSep l
  have hSph_small := S'.hSmall l
  constructor
  · intro y hy
    have hSing : HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) ({y} : Set M) :=
      fun a ha b hb => by rw [ha, hb, dist_self]; exact ControlRadius.pos _ _
    exact (s32c_shell_budget_step1 hy₁_sh hy₁_S1 hy hS1_small (Set.mem_singleton y) (Set.mem_singleton y) hSing).1
  · intro y hy
    have hy_fr : y ∈ Set.range (S'.sphere l).framing := (S'.sphere l).range_core_subset hy
    exact (s32c_shell_budget_step1 hy₁_sh hy₁_S1 hy_hit_S1 hS1_small hy_hit_sph hy_fr hSph_small).2

/-- **Stage-2 Body + Stage-1 + Second-Sphere `(9/20)`-Shell Containment (`s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell`)**:
If ANY point `y₁` of `(S2_r1.GA l j).bodyCarrier` (when `isB = false`) or `(S2_r1.GB l j).bodyCarrier`
(when `isB = true`) lies in the `(11/100) * R` shell around `p₀`, then:
- ALL of that Stage-2 `bodyCarrier` lies in `(24/100) * R`,
- ALL of `(S1.T l).stage.toThickened.thickening` lies in `(241/1000) * R`, AND
- ALL of `Set.range (S'.sphere l).core` lies in `(37/100) * R` (`< (9/20) * R`)! -/
theorem s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamily η_fill Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool)
    {p₀ y₁ : M}
    (hy₁_S2 : y₁ ∈ (if isB then (S2_r1.GB l j).bodyCarrier else (S2_r1.GA l j).bodyCarrier))
    (hy₁_sh : dist (r p₀) (r y₁) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) :
    let B_s2 : Set M := if isB then (S2_r1.GB l j).bodyCarrier else (S2_r1.GA l j).bodyCarrier
    (∀ y ∈ B_s2, dist (r p₀) (r y) < (24 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) ∧
    (∀ y ∈ (S1.T l).stage.toThickened.thickening,
      dist (r p₀) (r y) < (241 / 1000 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) ∧
    (∀ y ∈ Set.range (S'.sphere l).core,
      dist (r p₀) (r y) < (37 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) := by
  let B_s2 : Set M := if isB then (S2_r1.GB l j).bodyCarrier else (S2_r1.GA l j).bodyCarrier
  have hB_small : HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) B_s2 := by
    dsimp only [B_s2]; cases isB
    · exact (W.hBody_small l j).1
    · exact (W.hBody_small l j).2
  have hMeet : ∃ y₂, y₂ ∈ B_s2 ∧ y₂ ∈ (S1.T l).stage.toThickened.thickening := by
    let a₀ : attachingRegion :=
      ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    dsimp only [B_s2]; cases isB
    · refine ⟨((S1.T l).stage.toThickened.basisA j).map a₀, ?_, (S1.T l).stage.toThickened.basisA_subset j ⟨a₀, rfl⟩⟩
      exact ((S2_r1.GA l j).stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩
    · refine ⟨((S1.T l).stage.toThickened.basisB j).map a₀, ?_, (S1.T l).stage.toThickened.basisB_subset j ⟨a₀, rfl⟩⟩
      exact ((S2_r1.GB l j).stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩
  obtain ⟨y₂, hy₂_S2, hy₂_S1⟩ := hMeet
  let y_hit : M := (S'.sphere l).core (S'.u_hit l)
  have hy_hit_S1 : y_hit ∈ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]
    exact Or.inl (S'.hHit_mem_base l)
  have hy_hit_sph : y_hit ∈ Set.range (S'.sphere l).framing :=
    (S'.sphere l).range_core_subset ⟨S'.u_hit l, rfl⟩
  have hS1_small := S1.stage1_small_capSep l
  have hSph_small := S'.hSmall l
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have hSing1 : HasControlDiameter r (stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill)) ({y} : Set M) :=
      fun a ha b hb => by rw [ha, hb, dist_self]; exact ControlRadius.pos _ _
    have hSing2 : HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) ({y} : Set M) :=
      fun a ha b hb => by rw [ha, hb, dist_self]; exact ControlRadius.pos _ _
    exact (s32c_shell_budget_step2 hy₁_sh hy₁_S2 hy hB_small (Set.mem_singleton y) (Set.mem_singleton y)
      hSing1 (Set.mem_singleton y) (Set.mem_singleton y) hSing2).1
  · have hSing2 : HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) ({y} : Set M) :=
      fun a ha b hb => by rw [ha, hb, dist_self]; exact ControlRadius.pos _ _
    exact (s32c_shell_budget_step2 hy₁_sh hy₁_S2 hy₂_S2 hB_small hy₂_S1 hy hS1_small
      (Set.mem_singleton y) (Set.mem_singleton y) hSing2).2.1
  · exact (s32c_shell_budget_step2 hy₁_sh hy₁_S2 hy₂_S2 hB_small hy₂_S1 hy_hit_S1 hS1_small hy_hit_sph
      ((S'.sphere l).range_core_subset hy) hSph_small).2.2

end ConcreteShellContainment

section ConcreteStage1PushDown

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Concrete Stage-1 Retained-Base Push-Down & `S'_l` Tubing (`s32c_stage1_retainedBase_pushdown_one`)**:
Wires `s32c_stage1_and_sphere_in_quarter_shell` + `S32C_03.s32c_puncturedDisk_path_avoiding_balls` +
`S32C_03.s32c_stage1_hit_meridian_cap_of_exit` + `S32C_03.s32c_stage1_retainedBase_meridian_cap` +
`S32C_04.s32c_single_chart_transverse_pushdown_cap` directly onto `(S1.B.base l).F (S1.ρ l)`!
Clears `K_avoid ∪ (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2))` completely off
`parabLens2D` while fixing `parabLensBdry2D` and keeping every point inside the `(1/4) * R` shell! -/
theorem s32c_stage1_retainedBase_pushdown_one
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (S' : V0SecondSphereFamily η_fill Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) {p₀ : M}
    {A_ret : Set (Euc 2)} (hA_cpt : IsCompact A_ret) (hA_ne : A_ret.Nonempty)
    (hA_open_ret : ∀ u ∈ A_ret, ‖u‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖)
    {δ_u ε : ℝ} (hδu0 : 0 < δ_u) (hε0 : 0 < ε)
    (hFull_sub : euc2ProdToEuc4 '' (Metric.cthickening δ_u A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
      (S1.B.base l).UF (S1.ρ l))
    (hFull_inj : Set.InjOn ((S1.B.base l).F (S1.ρ l))
      (euc2ProdToEuc4 '' (Metric.cthickening δ_u A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    {K_avoid : Set M}
    (hf_avoid : Disjoint (f '' parabLens2D) K_avoid)
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f p)) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    (hS1_hit_tenth : (∃ p ∈ parabLens2D, ∃ x ∈ A_ret,
      f p = (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (x, 0)) ∧
      dist (r p₀) (r (f p)) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) ∨
      Set.range (S'.sphere l).core ⊆ {y : M | dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)})
    (hNfull_avoid : Disjoint ((S1.B.base l).F (S1.ρ l) ''
      (euc2ProdToEuc4 '' (Metric.cthickening δ_u A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_avoid)
    (hNfull_shell : (S1.B.base l).F (S1.ρ l) ''
      (euc2ProdToEuc4 '' (Metric.cthickening δ_u A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆
      {y : M | dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)})
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D)
      ((S1.B.base l).F (S1.ρ l) ''
        (euc2ProdToEuc4 '' (Metric.cthickening δ_u A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))))
    (hHit_intA : ∀ p ∈ parabLens2D, ∀ x ∈ A_ret,
      f p = (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (x, 0)) → x ∈ interior A_ret)
    (hHit_tr : ∀ p ∈ parabLens2D, ∀ x ∈ A_ret,
      f p = (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (x, 0)) →
      IsManifoldTransverseAt 4 (fun u : Euc 2 => (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, 0))) f x p)
    {r_exit δ_x : ℝ} (hrexit0 : 0 < r_exit) (hδx0 : 0 < δ_x)
    (hCap_exit_avoid : Disjoint ((S'.sphere l).core '' Set.range (puncturedSphereCap (S'.u_hit l) hrexit0))
      (K_avoid ∪ (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2))))
    (hExit_pull : ∃ (a b : Euc 2 → Euc 2),
      ContinuousOn a (Metric.closedBall 0 r_exit) ∧
      ContinuousOn b (Metric.closedBall 0 r_exit) ∧
      a 0 = (S'.x_hit l).1 ∧ b 0 = 0 ∧
      ContDiffAt ℝ ∞ b 0 ∧ Function.Bijective (fderiv ℝ b 0) ∧
      (∀ v : Euc 2, 0 < ‖v‖ → ‖v‖ ≤ r_exit → b v ≠ 0) ∧
      (∀ z : BoundaryS1, a (r_exit • z.1) ∈ Metric.ball (S'.x_hit l).1 δ_x ∧
        1 < ‖b (r_exit • z.1)‖ ∧
        (S'.sphere l).core ⟨sphereReflectTo (S'.u_hit l) (sphereS2HemispherePlus (r_exit • z.1)),
          sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ =
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (a (r_exit • z.1), b (r_exit • z.1)))) ∧
      (∀ u ∈ Metric.ball (S'.x_hit l).1 δ_x, ∀ v : Euc 2, 1 < ‖v‖ →
        (‖v‖ ≤ 1 + ε ∨ ∃ z : BoundaryS1, ‖v‖ ≤ ‖b (r_exit • z.1)‖) →
        euc2ProdToEuc4 (u, v) ∈ (S1.B.base l).UF (S1.ρ l) ∧
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) ∉
          (K_avoid ∪ (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2))) ∧
        dist (r p₀) (r ((S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)))) <
          (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)))
    (hSlide_tube_clear : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) → ∀ z : BoundaryS1,
      euc2ProdToEuc4 (u, (1 + ε) • z.1) ∈ (S1.B.base l).UF (S1.ρ l) ∧
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, (1 + ε) • z.1)) ∉
        (K_avoid ∪ (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2))) ∧
      dist (r p₀) (r ((S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, (1 + ε) • z.1)))) <
        (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D)
        (K_avoid ∪ (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2))) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f' p)) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) := by
  let U_shell : Set M := {y : M | dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}
  have hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell := by
    rcases hS1_hit_tenth with ⟨p, _, x, hxA, hfx, hsh⟩ | hsub
    · have hxS1 : f p ∈ (S1.T l).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq l, hfx]; left
        have hx1 : ‖x‖ ≤ 1 := (hA_open_ret x hxA).1.le
        exact ⟨euc2ProdToEuc4 (x, 0),
          ⟨(⟨x, mem_closedBall_zero_iff.mpr hx1⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
            fun j => (hA_open_ret x hxA).2 j |>.le, rfl⟩, rfl⟩
      have h23 := (s32c_stage1_and_sphere_in_quarter_shell Qv hLift S1 S2_r1 S' l hxS1 hsh).2
      intro y hy
      have hRpos : 0 < extra05_r2WhitRadius η_fill (r p₀) := (extra05_r2WhitRadius η_fill).pos (r p₀)
      have := h23 y hy; change dist (r p₀) (r y) < (1 / 4 : ℝ) * _; linarith
    · exact hsub
  have hD_hit := s32c_stage1_hit_meridian_cap_of_exit Qv hLift S1 S2_r1 S' l hrexit0 hδx0 hε0
    hCap_exit_avoid hSph_shell hExit_pull
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  have hCap : ∀ x ∈ interior A_ret,
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (x, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_avoid ∪ (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2))) ∧
        Set.range D_mer ⊆ U_shell := fun x hxInt => by
    have hxA : x ∈ A_ret := interior_subset hxInt
    obtain ⟨α, hα0, hα1, hα_open⟩ := s32c_puncturedDisk_path_avoiding_balls
      ((S1.C l).size_pos (S1.δ l)) ((S1.C l).size_in (S1.δ l)) ((S1.C l).size_gap (S1.δ l))
      (hA_open_ret x hxA).1 (mem_ball_zero_iff.mp (S'.hx_open l))
      (hA_open_ret x hxA).2 (S'.hx_retained l)
    obtain ⟨D_hit, hDhit_bdry, hDhit_avoid, hDhit_shell⟩ := hD_hit ε hε0 le_rfl
    let F := (S1.B.base l).F (S1.ρ l)
    let H_slide : C(unitInterval × BoundaryS1, M) :=
      ⟨fun p => F (euc2ProdToEuc4 (α p.1, (1 + ε) • p.2.1)),
       hOK.2.1.continuousOn.comp_continuous
         (euc2ProdToEuc4CLM.continuous.comp
           ((α.continuous.comp continuous_fst).prodMk ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
         fun p => (hSlide_tube_clear (α p.1) (hα_open p.1).1 (hα_open p.1).2 p.2).1⟩
    let γ_x : C(BoundaryS1, M) :=
      ⟨fun z => F (euc2ProdToEuc4 (x, (1 + ε) • z.1)),
       H_slide.continuous.comp (continuous_const.prodMk continuous_id) |>.congr fun z => by
         change F (euc2ProdToEuc4 (α 0, (1 + ε) • z.1)) = _; rw [hα0]⟩
    obtain ⟨D_mer, hDmer_bdry, hDmer_sub⟩ :=
      swarm_glue_disc_and_boundary_homotopy D_hit γ_x H_slide
        (fun z => by
          change F (euc2ProdToEuc4 (α 0, (1 + ε) • z.1)) = F (euc2ProdToEuc4 (x, (1 + ε) • z.1))
          rw [hα0])
        (fun z => by
          change F (euc2ProdToEuc4 (α 1, (1 + ε) • z.1)) = D_hit (boundaryS1ToD2 z)
          rw [hα1, hDhit_bdry z])
    refine ⟨D_mer, hDmer_bdry, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
      rcases hDmer_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
      · exact Set.disjoint_left.mp hDhit_avoid ⟨w', hw'⟩ hK
      · rw [← hEq] at hK; exact (hSlide_tube_clear (α t) (hα_open t).1 (hα_open t).2 z).2.1 hK
    · rintro _ ⟨w, rfl⟩
      rcases hDmer_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
      · exact hDhit_shell ⟨w', hw'⟩
      · rw [← hEq]; exact (hSlide_tube_clear (α t) (hα_open t).1 (hα_open t).2 z).2.2
  obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_sh, -⟩ :=
    s32c_single_chart_transverse_pushdown_cap hOK.1 hOK.2.1 hOK.2.2.1 hA_cpt hA_ne hδu0 hε0
      hFull_sub hFull_inj hUf_open hLens_Uf hf_cd hf_avoid
      (by rintro _ ⟨p, hp, rfl⟩; exact hf_shell p hp)
      hNfull_avoid hNfull_shell hf_bdry_miss hHit_intA hHit_tr hCap
  exact ⟨f', hf'_c, hf'_b, hf'_d, fun p hp => hf'_sh ⟨p, hp, rfl⟩⟩

/-- **Concrete Stage-1 Punctured-Torus Push-Down & `S'_l` Tubing (`s32c_stage1_torus_pushdown_one`)**:
Wires `s32c_stage1_and_sphere_in_quarter_shell` + `S32C_03.s32c_stage1_torus_meridian_cap` +
`S32C_04.s32c_single_torus_transverse_pushdown_cap` directly onto `(S1.t l).torusMap j`!
Clears `K_avoid ∪ (S1.t l).torusMap j '' modelPuncturedTorus4D` completely off `parabLens2D`
while fixing `parabLensBdry2D` and keeping every point inside the `(1/4) * R` shell! -/
theorem s32c_stage1_torus_pushdown_one
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) {p₀ : M}
    {η_Q ε : ℝ} (hηQ0 : 0 < η_Q) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hFull_sub : (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ (S1.t l).torusOpenDom j)
    (hFull_inj : Set.InjOn ((S1.t l).torusMap j)
        ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    {K_avoid : Set M}
    (hf_avoid : Disjoint (f '' parabLens2D) K_avoid)
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f p)) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    (hNfull_avoid : Disjoint ((S1.t l).torusMap j ''
        ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_avoid)
    (hNfull_shell : (S1.t l).torusMap j ''
        ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆
        {y : M | dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)})
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D)
      ((S1.t l).torusMap j ''
        ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))))
    (hNoSeam : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
      (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 + η_Q →
      f p ≠ (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1))
    (hHit_strictQ : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1,
      (θ, φ) ∈ torusPunctured2D → f p = (S1.t l).torusMap j (torusThickMap θ.1 φ.1 0) →
      1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2)
    (hHit_tr : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1,
      (θ, φ) ∈ torusPunctured2D → f p = (S1.t l).torusMap j (torusThickMap θ.1 φ.1 0) →
      IsManifoldTransverseAt 4
        (fun u : Euc 2 => (S1.t l).torusMap j (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) f 0 p)
    (hCap_tor : ∀ θ φ : BoundaryS1,
      1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = (S1.t l).torusMap j (torusThickMap θ.1 φ.1 ((1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_avoid ∪ (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
        Set.range D_mer ⊆ {y : M | dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D) (K_avoid ∪ (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f' p)) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) := by
  obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_sh, -⟩ :=
    s32c_single_torus_transverse_pushdown_cap ((S1.t l).htor_open j) ((S1.t l).htor_cd j)
      ((S1.t l).htor_bij j) hηQ0 hε0 hε1 hFull_sub hFull_inj hUf_open hLens_Uf hf_cd hf_avoid
      (by rintro _ ⟨p, hp, rfl⟩; exact hf_shell p hp)
      hNfull_avoid hNfull_shell hf_bdry_miss hNoSeam hHit_strictQ hHit_tr hCap_tor
  exact ⟨f', hf'_c, hf'_b, hf'_d, fun p hp => hf'_sh ⟨p, hp, rfl⟩⟩

end ConcreteStage1PushDown

#print axioms s32c_stage1_and_sphere_in_quarter_shell
#print axioms s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell
#print axioms s32c_stage1_retainedBase_pushdown_one
#print axioms s32c_stage1_torus_pushdown_one

end Poincare4DModern.Core
