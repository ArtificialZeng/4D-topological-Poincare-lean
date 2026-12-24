import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_01B_Round1Spheres4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_03A2_Stage0ParCapFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_03B_OwnProbeAndGraphShear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_01_ShellBudgetAndObstruction124D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2A_ShellAndSmoothHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Accelerator — Module 03A: Round-1 `(9/20)`-Shell Budget, Closed Obstacles & Sphere/Probe Setup
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_03A_Round1BudgetAndObstacles4D`)

Establishes the clean, modular foundation connecting compiled `Sub24_03A2` (`Sub24Stage0CleanFamily`),
`S24C_01B` (`S24CRound1SphereOne`), `S2B_03B` (`S2BOwnBaseProbe`), and `05E_01`
(`P1AExtraSub2_4_Round1CapSeparation_V2`):

1. **Round-1 `(9/20, 1/12)` Shell Budget** for `R_W := extra05_r1SlabClearRadius η_fill`
   (`= chainControlRadius (extra05_r1WhitRadius η_fill) 3 = r1Whit / 12`):
   - `s24c_r1SlabClear_lipschitz` (`(1/12)`-Lipschitz) and `s24c_r1_shell_param_ok`,
   - `s24c_r1_rawFill_in_shell` (`sub24_r1SlabQuarter = R_W / 4`),
   - `s24c_r1_preSlab2_le_div` (`sub24_r1PreSlab2 = R_W / 144`),
   - `s24c_r1_stage1_and_sphere_in_shell`: any Stage-1 thickening `S1.T l` or closed `.localFill`
     ball meeting the `(3/10) * R_W` shell forces ALL of `S1.T l`, ALL closed `.localFill` balls of `l`,
     and ALL of `Set.range (sph l).sphere.core` strictly inside `(2/5) * R_W < (9/20) * R_W`!
2. **Parametric Closed Round-1 Obstacles**:
   - `s24cLocalFillBall S1 l j`, `s24cLocalFillUnion S1` (closed + locally finite),
   - `s24cBaseObs Qv K_par := v0Stage4Obs Qv ∪ extra05E_crescentUnion Qv ∪ K_par`,
   - `s24cStage1Obs Qv hLift S1 K_par` (closed, contains all full `outerCollar l` ranges,
     all `v5cStage1ExtObstacle S1 k`, and all `v0Stage4Obs Qv`),
   - `s24c_stage1_and_localFill_lf` and `s24c_finite_stage1_in_shell`.
3. **1-Call `Z_sub24` Sphere & Straightened-Base Setup**:
   - `s24cSub24ZExtra Qv ownProbe := s24cAngZoneUnion Qv ∪ ownProbe.Z_own_probe`
     (closed, disjoint from all Whitney cores and outer collars),
   - `s24c_sphere_family_from_hClear` (unpacks `S24C_01B.s24c_exists_round1Spheres_all`),
   - `S24CStage1NeckPathClear` (parametric neck-path clearance for `K_par = s24cParTorusShellUnion Qv`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Round-1 `(9/20, 1/12)` Shell Budget (`R_W = extra05_r1SlabClearRadius η_fill`) -/

section Round1ShellBudget

variable {M : Type} [MetricSpace M]

/-- `extra05_r1SlabClearRadius η_fill` is `(1/12)`-Lipschitz. -/
lemma s24c_r1SlabClear_lipschitz (η_fill : ControlRadius) (x y : HalfLine) :
    |extra05_r1SlabClearRadius η_fill x - extra05_r1SlabClearRadius η_fill y| ≤
      (1 / 12 : ℝ) * dist x y :=
  s32c_chain3_lipschitz_twelfth (extra05_r1WhitRadius η_fill) x y

/-- `extra05_r1SlabClearRadius η_fill` is `1`-Lipschitz. -/
lemma s24c_r1SlabClear_one_lipschitz (η_fill : ControlRadius) (x y : HalfLine) :
    |extra05_r1SlabClearRadius η_fill x - extra05_r1SlabClearRadius η_fill y| ≤ dist x y :=
  (s24c_r1SlabClear_lipschitz η_fill x y).trans (by nlinarith [dist_nonneg (x := x) (y := y)])

/-- Exact `(1/12)`-Lipschitz upper bound inside any open `c * R_W` shell. -/
lemma s24c_r1SlabClear_le_of_shell {r : M → HalfLine} {η_fill : ControlRadius} {p₀ y : M} {c : ℝ}
    (hy : dist (r p₀) (r y) < c * extra05_r1SlabClearRadius η_fill (r p₀)) :
    extra05_r1SlabClearRadius η_fill (r y) <
      (1 + c / 12) * extra05_r1SlabClearRadius η_fill (r p₀) := by
  have hlip := (abs_le.mp (s24c_r1SlabClear_lipschitz η_fill (r y) (r p₀))).2
  rw [dist_comm] at hlip
  linarith

/-- Exact division: `sub24_r1SlabQuarter η_fill t = extra05_r1SlabClearRadius η_fill t / 4`. -/
lemma s24c_r1SlabQuarter_eq_div (η_fill : ControlRadius) (t : HalfLine) :
    sub24_r1SlabQuarter η_fill t = extra05_r1SlabClearRadius η_fill t / 4 := by
  unfold sub24_r1SlabQuarter
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (s24c_r1SlabClear_one_lipschitz η_fill)]
  norm_num

/-- Exact division: `extra05_r1PreSlabRadius η_fill t = extra05_r1SlabClearRadius η_fill t / 12`. -/
lemma s24c_r1PreSlab_eq_div (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1PreSlabRadius η_fill t = extra05_r1SlabClearRadius η_fill t / 12 := by
  unfold extra05_r1PreSlabRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (s24c_r1SlabClear_one_lipschitz η_fill)]
  norm_num

/-- Exact division: `sub24_r1PreSlab2 η_fill t = extra05_r1SlabClearRadius η_fill t / 144`. -/
lemma s24c_r1PreSlab2_eq_div (η_fill : ControlRadius) (t : HalfLine) :
    sub24_r1PreSlab2 η_fill t = extra05_r1SlabClearRadius η_fill t / 144 := by
  have h1 : ∀ x y : HalfLine,
      |extra05_r1PreSlabRadius η_fill x - extra05_r1PreSlabRadius η_fill y| ≤ dist x y :=
    chainControlRadius_one_lipschitz (extra05_r1SlabClearRadius η_fill) (by omega)
  unfold sub24_r1PreSlab2
  rw [chainControlRadius_eq_div_of_one_lipschitz _ h1, s24c_r1PreSlab_eq_div]
  norm_num; ring

/-- Exact division: `chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 _ t = R_W t / 96`. -/
lemma s24c_r1SphRadius_eq_div (η_fill : ControlRadius) (t : HalfLine) :
    chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega) t =
      extra05_r1SlabClearRadius η_fill t / 96 := by
  have h1 : ∀ x y : HalfLine,
      |extra05_r1PreSlabRadius η_fill x - extra05_r1PreSlabRadius η_fill y| ≤ dist x y :=
    chainControlRadius_one_lipschitz (extra05_r1SlabClearRadius η_fill) (by omega)
  rw [chainControlRadius_eq_div_of_one_lipschitz _ h1, s24c_r1PreSlab_eq_div]
  norm_num; ring

/-- Stage-1 `stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill)` is at most `R_W / 144`. -/
lemma s24c_stage1_capSep_le_r1SlabClear_div (η_fill : ControlRadius) (t : HalfLine) :
    stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05_r1SlabClearRadius η_fill t / 144 := by
  have h1 : stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ stage4TwoRoundEta_v4 η_fill t :=
    (stage4CapSepRadius_le_target_A3 _ t).trans (stage4TargetRadius_lt_etaFill_A3 _ t).le
  have h2 := sub24_twoRoundEta_le_preSlab2 η_fill t
  rw [s24c_r1PreSlab2_eq_div] at h2
  exact h1.trans h2

/-- Stage-1 `stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill)` is at most `R_W / 144`. -/
lemma s24c_stage1_loopFill_le_r1SlabClear_div (η_fill : ControlRadius) (t : HalfLine) :
    stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05_r1SlabClearRadius η_fill t / 144 := by
  have h1 : stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      stage4TwoRoundEta_v4 η_fill t :=
    (stage4LoopFillRadius_le_capSep_A3 _ t).trans
      ((stage4CapSepRadius_le_target_A3 _ t).trans (stage4TargetRadius_lt_etaFill_A3 _ t).le)
  have h2 := sub24_twoRoundEta_le_preSlab2 η_fill t
  rw [s24c_r1PreSlab2_eq_div] at h2
  exact h1.trans h2

/-- `sub24_r1PreSlab2 η_fill ≤ chainControlRadius (extra05_r1WhitRadius η_fill) 3`. -/
lemma s24c_r1PreSlab2_le_chain3_r1Whit (η_fill : ControlRadius) (t : HalfLine) :
    sub24_r1PreSlab2 η_fill t ≤
      chainControlRadius (extra05_r1WhitRadius η_fill) 3 (by omega) t := by
  change sub24_r1PreSlab2 η_fill t ≤ extra05_r1SlabClearRadius η_fill t
  rw [s24c_r1PreSlab2_eq_div]
  linarith [(extra05_r1SlabClearRadius η_fill).pos t]

/-- Any `sub24_r1SlabQuarter`-small set containing `p₀` sits in the open `(1/4) * R_W` shell. -/
lemma s24c_r1_rawFill_in_shell {r : M → HalfLine} {η_fill : ControlRadius} {p₀ : M} {S : Set M}
    (hp₀ : p₀ ∈ S) (hS : HasControlDiameter r (sub24_r1SlabQuarter η_fill) S) :
    ∀ y ∈ S, dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀) := by
  intro y hy
  have h := hS p₀ hp₀ y hy
  rw [s24c_r1SlabQuarter_eq_div] at h
  linarith

/-- **Round-1 Single-Step Shell Budget (`s24c_r1_shell_budget`)**:
If `y₁` in `S_1` (`stage4CapSepRadius`-small, e.g. `S1.T l` or a `whitney l` framing) sits inside
the open `(3/10) * R_W` shell around `p₀`, and `S_sph` (`r1PreSlab / 8`-small, e.g. `sph l`) meets
`S_1` at `y₂`, then EVERY `y₂ ∈ S_1` lies inside `(31/100) * R_W` and EVERY `y₃ ∈ S_sph` lies
inside `(2/5) * R_W < (9/20) * R_W`! -/
theorem s24c_r1_shell_budget {r : M → HalfLine} {η_fill : ControlRadius} {p₀ y₁ y₂ y₃ : M}
    {S_1 S_sph : Set M}
    (hy₁ : dist (r p₀) (r y₁) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    (hy₁_S1 : y₁ ∈ S_1) (hy₂_S1 : y₂ ∈ S_1)
    (hS1 : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) S_1)
    (hy₂_sph : y₂ ∈ S_sph) (hy₃_sph : y₃ ∈ S_sph)
    (hSph : HasControlDiameter r (chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega)) S_sph) :
    dist (r p₀) (r y₂) < (31 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀) ∧
    dist (r p₀) (r y₃) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀) := by
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hη₁ : extra05_r1SlabClearRadius η_fill (r y₁) < (1 + (3 / 10 : ℝ) / 12) * R :=
    s24c_r1SlabClear_le_of_shell hy₁
  have hd12 : dist (r y₁) (r y₂) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
    have h := (hS1 y₁ hy₁_S1 y₂ hy₂_S1).trans_le (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
    rwa [s24c_r1PreSlab2_eq_div] at h
  have hy₂ : dist (r p₀) (r y₂) < (31 / 100 : ℝ) * R := by
    have htri := dist_triangle (r p₀) (r y₁) (r y₂)
    linarith
  have hη₂ : extra05_r1SlabClearRadius η_fill (r y₂) < (1 + (31 / 100 : ℝ) / 12) * R :=
    s24c_r1SlabClear_le_of_shell hy₂
  have hd23 : dist (r y₂) (r y₃) < extra05_r1SlabClearRadius η_fill (r y₂) / 96 := by
    have h := hSph y₂ hy₂_sph y₃ hy₃_sph
    rwa [s24c_r1SphRadius_eq_div] at h
  have hy₃ : dist (r p₀) (r y₃) < (2 / 5 : ℝ) * R := by
    have htri := dist_triangle (r p₀) (r y₂) (r y₃)
    linarith
  exact ⟨hy₂, hy₃⟩

/-- Star-union Round-1 shell budget for `S_1 ∪ S_1'` (e.g. a `.localFill` closed ball touching `S1.T l`
along `‖u - u j‖ = δ j`!): if any point of `S_1 ∪ S_1'` sits inside `(7/20) * R_W`, then `S_1`, `S_1'`,
and `S_sph` all sit inside `(2/5) * R_W < (9/20) * R_W`! -/
theorem s24c_r1_shell_budget_two {r : M → HalfLine} {η_fill : ControlRadius} {p₀ y₁ y₂ y₃ y₄ : M}
    {S_0 S_1 S_sph : Set M}
    (hy₁ : dist (r p₀) (r y₁) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    (hy₁_S0 : y₁ ∈ S_0) (hy₂_S0 : y₂ ∈ S_0)
    (hS0 : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) S_0)
    (hy₂_S1 : y₂ ∈ S_1) (hy₃_S1 : y₃ ∈ S_1)
    (hS1 : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) S_1)
    (hy₃_sph : y₃ ∈ S_sph) (hy₄_sph : y₄ ∈ S_sph)
    (hSph : HasControlDiameter r (chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega)) S_sph) :
    dist (r p₀) (r y₂) < (36 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀) ∧
    dist (r p₀) (r y₃) < (37 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀) ∧
    dist (r p₀) (r y₄) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀) := by
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hη₁ := s24c_r1SlabClear_le_of_shell hy₁
  have hd12 : dist (r y₁) (r y₂) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
    have h := (hS0 y₁ hy₁_S0 y₂ hy₂_S0).trans_le (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
    rwa [s24c_r1PreSlab2_eq_div] at h
  have hy₂ : dist (r p₀) (r y₂) < (36 / 100 : ℝ) * R := by
    have := dist_triangle (r p₀) (r y₁) (r y₂); linarith
  have hη₂ := s24c_r1SlabClear_le_of_shell hy₂
  have hd23 : dist (r y₂) (r y₃) < extra05_r1SlabClearRadius η_fill (r y₂) / 144 := by
    have h := (hS1 y₂ hy₂_S1 y₃ hy₃_S1).trans_le (sub24_twoRoundEta_le_preSlab2 η_fill (r y₂))
    rwa [s24c_r1PreSlab2_eq_div] at h
  have hy₃ : dist (r p₀) (r y₃) < (37 / 100 : ℝ) * R := by
    have := dist_triangle (r p₀) (r y₂) (r y₃); linarith
  have hη₃ := s24c_r1SlabClear_le_of_shell hy₃
  have hd34 : dist (r y₃) (r y₄) < extra05_r1SlabClearRadius η_fill (r y₃) / 96 := by
    have h := hSph y₃ hy₃_sph y₄ hy₄_sph
    rwa [s24c_r1SphRadius_eq_div] at h
  have hy₄ : dist (r p₀) (r y₄) < (2 / 5 : ℝ) * R := by
    have := dist_triangle (r p₀) (r y₃) (r y₄); linarith
  exact ⟨hy₂, hy₃, hy₄⟩

end Round1ShellBudget

/-! ## Section 2: Parametric Closed Round-1 Obstacles, Containment & Local Finiteness -/

section Round1Obstacles

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Closed 4D puncture ball for Stage-1 puncture `(l, j)`. -/
def s24cPunctureClosedBall
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) : Set M :=
  (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
    ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j})

/-- Union of all closed `.localFill` 4D puncture balls at label `l`. -/
def s24cLocalFillAt
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) : Set M :=
  ⋃ j : Fin (S1.C l).g, match S1.kind l j with
    | .localFill .. => s24cPunctureClosedBall S1 l j
    | .parallelTorus .. => ∅

/-- Global union of all closed `.localFill` 4D puncture balls across all `l : Qv.Q.S.κ`. -/
def s24cLocalFillUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  ⋃ l : Qv.Q.S.κ, s24cLocalFillAt S1 l

lemma s24c_baseF_continuous
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    Continuous ((S1.B.base l).F (S1.ρ l)) := by
  have ha_room := S1.B.a_room l
  have ha_pos : 0 < S1.B.a l := lt_trans (Qv.Q.bandStart_pos l) ha_room.1
  have hPrep_cd : ContDiff ℝ ∞ (preparedThinMap (S1.ρ l).1 (S1.B.a l)) :=
    (contDiff_affDisc4DInv 0 2).comp
      ((contDiff_thinNormalMap4D (by linarith) (by linarith)).comp (contDiff_affDisc4D 0 2))
  exact (Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp hPrep_cd.continuous

lemma s24c_baseF_handle_subset_whitney
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) (p : StandardHandle) :
    (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈ Set.range (Qv.Q.S.whitney l).framing := by
  let s : ℝ := thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖(p.1 : Euc 2)‖)
  have hρle1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
  have hs0 : 0 ≤ s := le_trans (S1.ρ l).2.1.le (thinNormalScale_bounds hρle1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρle1 _).2
  let q : StandardHandle := (p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩)
  refine ⟨q, ?_⟩
  rw [← (Qv.Q.S.whitney l).extMap_eq q]
  change (Qv.Q.S.whitney l).extMap (handleToEuc4 q) =
    (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p))
  congr 1
  rw [show handleToEuc4 p = euc2ProdToEuc4 (p.1.1, p.2.1) from rfl,
    preparedThinMap_product_eq_v3]
  rfl

lemma s24cPunctureClosedBall_isCompact
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    IsCompact (s24cPunctureClosedBall S1 l j) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hcl : IsClosed {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j} :=
    isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const
  exact (hcl.isCompact.image isEmbedding_handleToEuc4.continuous).image (s24c_baseF_continuous S1 l)

lemma s24cPunctureClosedBall_subset_whitney
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    s24cPunctureClosedBall S1 l j ⊆ Set.range (Qv.Q.S.whitney l).framing := by
  rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
  exact s24c_baseF_handle_subset_whitney S1 l p

lemma s24cLocalFillAt_isCompact
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    IsCompact (s24cLocalFillAt S1 l) := by
  refine isCompact_iUnion fun j => ?_
  cases S1.kind l j with
  | localFill => exact s24cPunctureClosedBall_isCompact S1 l j
  | parallelTorus => exact isCompact_empty

lemma s24cLocalFillAt_subset_whitney
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    s24cLocalFillAt S1 l ⊆ Set.range (Qv.Q.S.whitney l).framing := by
  refine iUnion_subset fun j => ?_
  cases S1.kind l j with
  | localFill => exact s24cPunctureClosedBall_subset_whitney S1 l j
  | parallelTorus => exact empty_subset _

lemma s24cLocalFillAt_lf
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    LocallyFinite (s24cLocalFillAt S1) :=
  Qv.Q.S.whitney_lf.subset (s24cLocalFillAt_subset_whitney S1)

lemma s24cLocalFillUnion_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (s24cLocalFillUnion S1) :=
  (s24cLocalFillAt_lf S1).isClosed_iUnion fun l => (s24cLocalFillAt_isCompact S1 l).isClosed

/-- Local finiteness of `l ↦ (S1.T l).stage.toThickened.thickening`. -/
lemma s24c_stage1_lf
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    LocallyFinite (fun l : Qv.Q.S.κ => (S1.T l).stage.toThickened.thickening) := by
  let a₀ : attachingRegion :=
    ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hr_prop : IsProperMap r := isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  intro x
  let U : Set M := r ⁻¹' Metric.ball (r x) 1
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage P.continuous_r
  have hxU : x ∈ U := by simp [U]
  obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic (stage4CapSepRadius_A3 η) ((r x).1 + 1)
  have hK_cpt : IsCompact (r ⁻¹' {t : HalfLine | t.1 ≤ (r x).1 + 1 + C}) := by
    refine hr_prop.isCompact_preimage ?_
    have hsub : ((↑) : HalfLine → ℝ) '' {t : HalfLine | t.1 ≤ (r x).1 + 1 + C} =
        Set.Icc (0 : ℝ) ((r x).1 + 1 + C) := by
      ext s; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t.2, ht⟩
      · rintro ⟨hs0, hs1⟩; exact ⟨⟨s, hs0⟩, hs1, rfl⟩
    exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (hsub ▸ isCompact_Icc)
  refine ⟨U, hU_open.mem_nhds hxU,
    (Qv.Q.S.whitney_lf.finite_nonempty_inter_compact hK_cpt).subset fun l ⟨y, hyT, hyU⟩ => ?_⟩
  refine ⟨(Qv.Q.S.b_W l).map a₀, ⟨a₀.1, (Qv.Q.S.whitney l).agrees_boundary a₀⟩, ?_⟩
  have hyr : (r y).1 ≤ (r x).1 + 1 := by
    have hd : dist (r y) (r x) < 1 := hyU
    rw [Subtype.dist_eq, Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hd' : |(r y).1 - (r ((Qv.Q.S.b_W l).map a₀)).1| ≤ C := by
    have h := S1.stage1_small_capSep l y hyT ((Qv.Q.S.b_W l).map a₀)
      ((S1.T l).stage.toThickened.bdry_subset ⟨a₀, rfl⟩)
    simpa [Subtype.dist_eq, Real.dist_eq] using h.le.trans (hC _ hyr)
  change (r ((Qv.Q.S.b_W l).map a₀)).1 ≤ (r x).1 + 1 + C
  linarith [(abs_le.mp hd').1]

/-- Local finiteness of `l ↦ (S1.T l).stage.toThickened.thickening ∪ s24cLocalFillAt S1 l`. -/
lemma s24c_stage1_and_localFill_lf
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    LocallyFinite (fun l : Qv.Q.S.κ =>
      (S1.T l).stage.toThickened.thickening ∪ s24cLocalFillAt S1 l) := fun x => by
  obtain ⟨U₁, hU₁, hfin₁⟩ := s24c_stage1_lf S1 x
  obtain ⟨U₂, hU₂, hfin₂⟩ := s24cLocalFillAt_lf S1 x
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hfin₁.union hfin₂).subset fun l hl => ?_⟩
  rcases hl with ⟨y, hyl | hyl, hy1, hy2⟩
  · exact Or.inl ⟨y, hyl, hy1⟩
  · exact Or.inr ⟨y, hyl, hy2⟩

/-- Parametric static Round-1 base obstacle (`K_base = v0Stage4Obs ∪ crescentUnion ∪ K_par`). -/
def s24cBaseObs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (K_par : Set M) : Set M :=
  v0Stage4Obs Qv ∪ extra05E_crescentUnion Qv ∪ K_par

/-- Parametric full Round-1 Stage-1 obstacle (adding all Stage-1 thickenings & closed `.localFill`
balls; automatically contains all full `outerCollar l` ranges and all `v5cStage1ExtObstacle S1 k`). -/
def s24cStage1Obs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (K_par : Set M) : Set M :=
  s24cBaseObs Qv K_par ∪
    (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
    s24cLocalFillUnion S1

lemma s24cBaseObs_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {K_par : Set M} (hKpar_cl : IsClosed K_par) :
    IsClosed (s24cBaseObs Qv K_par) :=
  ((v0Stage4Obs_isClosed Qv hLift).union (extra05E_crescentUnion_isClosed Qv hLift hFull)).union
    hKpar_cl

lemma s24cStage1Obs_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {K_par : Set M} (hKpar_cl : IsClosed K_par) :
    IsClosed (s24cStage1Obs Qv hLift S1 K_par) :=
  ((s24cBaseObs_isClosed Qv hLift hFull hKpar_cl).union
    ((s24c_stage1_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed)).union
    (s24cLocalFillUnion_isClosed S1)

lemma s24cBaseObs_subset_bodyAndNeckSlab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {K_par : Set M} (hKpar_sub : K_par ⊆ s24cParTorusShellUnion Qv) :
    s24cBaseObs Qv K_par ⊆ extra05_bodyAndNeckSlabObs Qv := by
  rintro x ((hV0 | hCr) | hP)
  · exact v0Stage4Obs_subset_extra05 Qv hV0
  · rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, extra05E_crescent_sub_body_union_punc Qv hLift m hm⟩))
  · rcases Set.mem_iUnion.mp (hKpar_sub hP) with ⟨m, hm⟩
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, s24cParTorusShell_sub_carrier Qv hLift m hm⟩))

/-- Every full outer collar `Set.range (Qv.Q.S.outerCollar l).collarMap` sits inside
`v0Stage4Obs Qv ∪ (S1.T l).stage.toThickened.thickening ⊆ s24cStage1Obs`. -/
theorem s24c_outerCollar_subset_stage1Obs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (K_par : Set M) (l : Qv.Q.S.κ) :
    Set.range (Qv.Q.S.outerCollar l).collarMap ⊆ s24cStage1Obs Qv hLift S1 K_par := by
  rintro _ ⟨p, rfl⟩
  by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖
  · left; left; left; left; left; left; right
    exact Set.mem_iUnion.mpr ⟨l, p, hp, rfl⟩
  · push Not at hp
    left; right
    refine Set.mem_iUnion.mpr ⟨l, ?_⟩
    rw [S1.stage1_thickening_eq l]; left
    rw [(S1.B.base l).closed_inward_match (S1.ρ l) (S1.B.a_room l).2 p hp.le]
    let u2 : ClosedD2 := ⟨(2 : ℝ) • p.1.1.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith⟩
    refine ⟨handleToEuc4 (u2, p.1.2), ⟨(u2, p.1.2), fun j => ?_, rfl⟩, rfl⟩
    have hp_ge : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2
    have hu2_ge : (1 / 2 : ℝ) ≤ ‖(u2 : Euc 2)‖ := by
      change (1 / 2 : ℝ) ≤ ‖(2 : ℝ) • p.1.1.1‖
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    have hhalf := (S1.C l).size_half (S1.δ l) j
    have htri : ‖(u2 : Euc 2)‖ - ‖(S1.C l).u j‖ ≤ ‖(u2 : Euc 2) - (S1.C l).u j‖ :=
      norm_sub_norm_le _ _
    change (S1.δ l).1 j ≤ ‖(u2 : Euc 2) - (S1.C l).u j‖; linarith

/-- Every `v5cStage1ExtObstacle S1 k` sits inside `s24cStage1Obs Qv hLift S1 K_par`. -/
theorem s24c_v5cExt_subset_stage1Obs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (K_par : Set M) (k : Qv.Q.S.κ) :
    SwarmV5Close.v5cStage1ExtObstacle S1 k ⊆ s24cStage1Obs Qv hLift S1 K_par := by
  rintro x ((hFor | hLoc) | (hOwnCol | hForCol))
  · rcases Set.mem_iUnion.mp hFor with ⟨l, hl⟩
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l.1, hl⟩))
  · exact Or.inr hLoc
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hOwnCol⟩)))))))
  · rcases Set.mem_iUnion.mp hForCol with ⟨l, hl⟩
    exact s24c_outerCollar_subset_stage1Obs Qv hLift S1 K_par l.1 hl

/-- Only finitely many Stage-1 labels `l` have `S1.T l ∪ s24cLocalFillAt S1 l` meeting any closed
`c * R_W` shell around `p₀`. -/
theorem s24c_finite_stage1_in_shell
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (p₀ : M) (c : ℝ) :
    {l : Qv.Q.S.κ |
      (((S1.T l).stage.toThickened.thickening ∪ s24cLocalFillAt S1 l) ∩
        {y : M | dist (r p₀) (r y) ≤ c * extra05_r1SlabClearRadius η_fill (r p₀)}).Nonempty}.Finite :=
  (s24c_stage1_and_localFill_lf S1).finite_nonempty_inter_compact <| by
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    have hr_prop : IsProperMap r := isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
    have hEq : {y : M | dist (r p₀) (r y) ≤ c * extra05_r1SlabClearRadius η_fill (r p₀)} =
        r ⁻¹' Metric.closedBall (r p₀) (c * extra05_r1SlabClearRadius η_fill (r p₀)) := by
      ext y; simp [Metric.mem_closedBall, dist_comm]
    rw [hEq]
    refine hr_prop.isCompact_preimage ?_
    have hsub : ((↑) : HalfLine → ℝ) ''
        Metric.closedBall (r p₀) (c * extra05_r1SlabClearRadius η_fill (r p₀)) =
        Set.Ici (0 : ℝ) ∩ Metric.closedBall ((r p₀ : HalfLine) : ℝ)
          (c * extra05_r1SlabClearRadius η_fill (r p₀)) := by
      ext s; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t.2, ht⟩
      · rintro ⟨hs0, hs1⟩; exact ⟨⟨s, hs0⟩, hs1, rfl⟩
    exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
      (hsub ▸ (isCompact_closedBall _ _).inter_left isClosed_Ici)

/-- Every closed `.localFill` ball `s24cPunctureClosedBall S1 l j` meets `S1.B.swarmRetainedBase S1.ρ l`
along `‖u - u j‖ = δ j`. -/
lemma s24c_punctureClosedBall_meets_retBase
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    (s24cPunctureClosedBall S1 l j ∩ S1.B.swarmRetainedBase S1.ρ l).Nonempty := by
  let u_s : Euc 2 := (S1.C l).u j + (S1.δ l).1 j • torusBaseE0
  have hu_dist : ‖u_s - (S1.C l).u j‖ = (S1.δ l).1 j := by
    simp [u_s, norm_smul, norm_torusBaseE0, abs_of_pos ((S1.C l).size_pos (S1.δ l) j)]
  have hu_norm : ‖u_s‖ ≤ 1 := by
    calc ‖u_s‖ ≤ ‖(S1.C l).u j‖ + ‖(S1.δ l).1 j • torusBaseE0‖ := norm_add_le _ _
      _ = ‖(S1.C l).u j‖ + (S1.δ l).1 j := by
        rw [norm_smul, norm_torusBaseE0, mul_one, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le]
      _ ≤ 1 := ((S1.C l).size_in (S1.δ l) j).le
  let p : StandardHandle := (⟨u_s, mem_closedBall_zero_iff.mpr hu_norm⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  refine ⟨(S1.B.base l).F (S1.ρ l) (handleToEuc4 p), ⟨handleToEuc4 p, ⟨p, hu_dist.le, rfl⟩, rfl⟩,
    ⟨handleToEuc4 p, ⟨p, fun m => ?_, rfl⟩, rfl⟩⟩
  by_cases hmj : m = j
  · subst hmj; exact hu_dist.ge
  · have hgap := (S1.C l).size_gap (S1.δ l) hmj
    have htri : ‖(S1.C l).u j - (S1.C l).u m‖ ≤ ‖u_s - (S1.C l).u j‖ + ‖u_s - (S1.C l).u m‖ := by
      have : (S1.C l).u j - (S1.C l).u m = -(u_s - (S1.C l).u j) + (u_s - (S1.C l).u m) := by abel
      rw [this]
      calc ‖-(u_s - (S1.C l).u j) + (u_s - (S1.C l).u m)‖
          ≤ ‖-(u_s - (S1.C l).u j)‖ + ‖u_s - (S1.C l).u m‖ := norm_add_le _ _
        _ = ‖u_s - (S1.C l).u j‖ + ‖u_s - (S1.C l).u m‖ := by rw [norm_neg]
    have hrev : ‖(S1.C l).u m - (S1.C l).u j‖ = ‖(S1.C l).u j - (S1.C l).u m‖ := norm_sub_rev _ _
    change (S1.δ l).1 m ≤ ‖u_s - (S1.C l).u m‖
    linarith

/-- Every `.localFill` closed ball of `l` is `stage4TwoRoundEta_v4`-small (via `whitney l`). -/
lemma s24c_punctureClosedBall_small
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (s24cPunctureClosedBall S1 l j) := by
  have hle : ∀ t : HalfLine, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      stage4TwoRoundEta_v4 η_fill t := fun t => by
    rw [stage4PieceRadius_eq_div_A3]
    have hlt := stage4TargetRadius_lt_etaFill_A3 (stage4TwoRoundEta_v4 η_fill) t
    linarith [(stage4TwoRoundEta_v4 η_fill).pos t]
  exact (hasControlDiameter_mono_radius hle (Qv.Q.S.whitney_small l)).mono
    (s24cPunctureClosedBall_subset_whitney S1 l j)

/-- Concrete Round-1 shell containment for `S1.T l`, `s24cLocalFillAt S1 l`, and `sph l`. -/
theorem s24c_stage1_localFill_and_sphere_in_shell
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (l : Qv.Q.S.κ) {p₀ : M}
    (hHit : ∃ y ∈ (S1.T l).stage.toThickened.thickening ∪ s24cLocalFillAt S1 l,
      dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} ∧
    s24cLocalFillAt S1 l ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} ∧
    Set.range (sph l).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  have hS1_sm : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S1.T l).stage.toThickened.thickening :=
    hasControlDiameter_mono_radius
      (fun t => (stage4CapSepRadius_le_target_A3 _ t).trans (stage4TargetRadius_lt_etaFill_A3 _ t).le)
      (S1.stage1_small_capSep l)
  have hSph_sm : HasControlDiameter r (chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega))
      (Set.range (sph l).sphere.core) :=
    (sph l).small.mono (sph l).sphere.range_core_subset
  have hRet_sub : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact subset_union_left
  have hHit_in_S1 : (sph l).sphere.core swarmContractionHitPole ∈ (S1.T l).stage.toThickened.thickening :=
    hRet_sub (sph l).hit_in_base
  have hHit_S1_pt : ∃ y₂ ∈ (S1.T l).stage.toThickened.thickening,
      dist (r p₀) (r y₂) < (36 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀) := by
    rcases hHit with ⟨y, hyT | hyL, hy_sh⟩
    · exact ⟨y, hyT, hy_sh.trans (by nlinarith [(extra05_r1SlabClearRadius η_fill).pos (r p₀)])⟩
    · rcases Set.mem_iUnion.mp hyL with ⟨j, hj⟩
      cases hk : S1.kind l j with
      | parallelTorus => simp [hk] at hj
      | localFill =>
        simp only [hk] at hj
        obtain ⟨y₂, hy₂B, hy₂R⟩ := s24c_punctureClosedBall_meets_retBase S1 l j
        have h := (s24c_r1_shell_budget_two hy_sh hj hy₂B (s24c_punctureClosedBall_small Qv hLift S1 l j)
          (hRet_sub hy₂R) hHit_in_S1 hS1_sm
          (Set.mem_range_self swarmContractionHitPole)
          (Set.mem_range_self swarmContractionHitPole) hSph_sm).1
        exact ⟨y₂, hRet_sub hy₂R, h⟩
  obtain ⟨y₂, hy₂T, hy₂_sh⟩ := hHit_S1_pt
  have hT_37 : ∀ y ∈ (S1.T l).stage.toThickened.thickening,
      dist (r p₀) (r y) < (37 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀) := fun y hy => by
    have hR : 0 < extra05_r1SlabClearRadius η_fill (r p₀) := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
    have hη₂ := s24c_r1SlabClear_le_of_shell hy₂_sh
    have hd : dist (r y₂) (r y) < extra05_r1SlabClearRadius η_fill (r y₂) / 144 := by
      have h := (hS1_sm y₂ hy₂T y hy).trans_le (sub24_twoRoundEta_le_preSlab2 η_fill (r y₂))
      rwa [s24c_r1PreSlab2_eq_div] at h
    have htri := dist_triangle (r p₀) (r y₂) (r y); linarith
  refine ⟨fun y hy => (hT_37 y hy).trans (by nlinarith [(extra05_r1SlabClearRadius η_fill).pos (r p₀)]),
    fun y hy => ?_, fun y hy => ?_⟩
  · rcases Set.mem_iUnion.mp hy with ⟨j, hj⟩
    cases hk : S1.kind l j with
    | parallelTorus => simp [hk] at hj
    | localFill =>
      simp only [hk] at hj
      obtain ⟨y₃, hy₃B, hy₃R⟩ := s24c_punctureClosedBall_meets_retBase S1 l j
      have hy₃_sh := hT_37 y₃ (hRet_sub hy₃R)
      have hR : 0 < extra05_r1SlabClearRadius η_fill (r p₀) := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
      have hη₃ := s24c_r1SlabClear_le_of_shell hy₃_sh
      have hd : dist (r y₃) (r y) < extra05_r1SlabClearRadius η_fill (r y₃) / 144 := by
        have h := (s24c_punctureClosedBall_small Qv hLift S1 l j y₃ hy₃B y hj).trans_le
          (sub24_twoRoundEta_le_preSlab2 η_fill (r y₃))
        rwa [s24c_r1PreSlab2_eq_div] at h
      have htri := dist_triangle (r p₀) (r y₃) (r y)
      change dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)
      linarith
  · have hy₃_sh := hT_37 _ hHit_in_S1
    have hR : 0 < extra05_r1SlabClearRadius η_fill (r p₀) := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
    have hη₃ := s24c_r1SlabClear_le_of_shell hy₃_sh
    have hd : dist (r ((sph l).sphere.core swarmContractionHitPole)) (r y) <
        extra05_r1SlabClearRadius η_fill (r ((sph l).sphere.core swarmContractionHitPole)) / 96 := by
      have h := hSph_sm _ (Set.mem_range_self swarmContractionHitPole) y hy
      rwa [s24c_r1SphRadius_eq_div] at h
    have htri := dist_triangle (r p₀) (r ((sph l).sphere.core swarmContractionHitPole)) (r y)
    change dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)
    linarith

end Round1Obstacles

/-! ## Section 3: `Z_sub24` Obstacle, Sphere Factory Adapter & Parametric Neck-Path Predicate -/

section Sub24ZExtraAndSpheres

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Authoritative closed Whitney/collar-clear extra Stage-1 obstacle for `Sub2.4`:
`s24cAngZoneUnion Qv ∪ ownProbe.Z_own_probe`. -/
def s24cSub24ZExtra
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ownProbe : S2BOwnBaseProbe Qv hLift) : Set M :=
  s24cAngZoneUnion Qv ∪ ownProbe.Z_own_probe

lemma s24cSub24ZExtra_props
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift) :
    IsClosed (s24cSub24ZExtra Qv hLift ownProbe) ∧
    (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) (s24cSub24ZExtra Qv hLift ownProbe)) ∧
    (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (s24cSub24ZExtra Qv hLift ownProbe)) :=
  ⟨(s24cAngZoneUnion_isClosed Qv hFull.cornerChart_lf).union ownProbe.hZ_closed,
   fun k => (s24cAngZoneUnion_disj_whitney Qv hLift k).union_right (ownProbe.hZ_whitney k),
   fun k => (s24cAngZoneUnion_disj_collar Qv hLift k).union_right (ownProbe.hZ_collar k)⟩

/-- Converts `P1AStage4Stage1Clear` over `outCaps ∪ probe ∪ crescent ∪ s24cSub24ZExtra` directly into
a global family of Round-1 contraction spheres `∀ m, S24CRound1SphereOne Qv hLift S1 m ∅`! -/
theorem s24c_sphere_family_from_hClear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cSub24ZExtra Qv hLift ownProbe) S1) :
    Nonempty (∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅) := by
  have hClr_oc := extra05E_stage1Clear_mono_Z
    (subset_union_left.trans (subset_union_left.trans subset_union_left)) hClear
  have hClr_pr := extra05E_stage1Clear_mono_Z
    (subset_union_right.trans (subset_union_left.trans subset_union_left)) hClear
  have hClr_ang := extra05E_stage1Clear_mono_Z
    (subset_union_left.trans subset_union_right) hClear
  have hS1 : F3S2Stage1ClearHyp outCaps.toF3S2.clean ε S1 := {
    par_bounds := hClr_oc.1
    tor_exact_clear := hClr_oc.2.1
    kind_clear := hClr_oc.2.2.1
    extra_clear := hClr_oc.2.2.2.1
    retained_disj_outCaps := hClr_oc.2.2.2.2.1
    retained_disj_origCaps := hClr_oc.2.2.2.2.2
  }
  exact s24c_exists_round1Spheres_all Qv hLift hFull outCaps probe S1 hS1
    hClr_pr.2.2.2.2.1 hClr_ang.2.2.2.1 (fun _ => ∅)
    (fun _ => isClosed_empty) (fun _ => disjoint_empty _) (fun _ => disjoint_empty _)
    (fun _ => disjoint_empty _)

/-- **Exact Neck-Path Seam Property (`S24CStage1NeckPathClear`)** for a Stage-1 handoff `S1`:
every point on a `.parallelTorus` core lying outside `s24cParTorusShellUnion Qv` connects inside
`torusPunctured2D` to the seam `torusPuncturedBdry` without entering `s24cParTorusShellUnion Qv`
(hence automatically staying inside the neck compactum `K_n`, avoiding `v0AllCapBdy Qv`,
`exactNeckAndSlab`, `extra05E_crescentUnion Qv`, and all `swarmLiftParTorus`!). -/
def S24CStage1NeckPathClear
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Prop :=
  ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), S1.isParTorus k j →
    ∀ (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      (S1.t k).torusMap j (torusThickMap θ₀.1 φ₀.1 0) ∉ s24cParTorusShellUnion Qv →
      ∃ γ : C(unitInterval, BoundaryS1 × BoundaryS1),
        (∀ s : unitInterval, γ s ∈ torusPunctured2D) ∧
        γ 0 = (θ₀, φ₀) ∧
        γ 1 ∈ torusPuncturedBdry ∧
        ∀ s : unitInterval,
          (S1.t k).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 0) ∉ s24cParTorusShellUnion Qv

/-- Every point of a `.parallelTorus` Stage-1 torus outside `s24cParTorusShellUnion Qv` automatically
avoids `v0Stage4Obs Qv ∪ extra05E_crescentUnion Qv`! -/
lemma s24c_parTorus_off_shell_clear_obs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} (hpar : S1.isParTorus k j)
    {z : Euc4} (hz : z ∈ modelPuncturedTorus4D)
    (hOff : (S1.t k).torusMap j z ∉ s24cParTorusShellUnion Qv) :
    (S1.t k).torusMap j z ∉ v0Stage4Obs Qv ∪ extra05E_crescentUnion Qv := by
  have hEx := hClear.2.2.2.1 k j
  have hKd := hClear.2.2.1 k j
  cases hk : S1.kind k j with
  | localFill =>
    simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
    rw [hk] at hEx hKd
    obtain ⟨K_n, _, hsub, hKn_disj⟩ := hEx
    obtain ⟨hα0, hα200, hρ8, _, _⟩ := hKd
    have hy_Kn : (S1.t k).torusMap j z ∈ K_n := by
      rcases hsub ⟨z, hz, rfl⟩ with h1 | ⟨w, hw, hwEq⟩
      · exact h1
      · exfalso; apply hOff
        rw [← hwEq, (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap_eq w]
        exact Set.mem_iUnion.mpr ⟨l, swarmParTorusMap sgn α ρ w,
          s24c_parTorus_subset_modelParTorusShell sgn hα0 hα200 hρ0 hρ8 ⟨w, hw, rfl⟩, rfl⟩
    rintro ((((hW | hCol) | hBdy) | hNS) | hCr)
    · exact Set.disjoint_left.mp ((S1.t k).htor_K j) ⟨z, hz, rfl⟩ hW
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      by_cases hmk : m = k
      · subst hmk; exact Set.disjoint_left.mp (S1.torus_own_collar m j) ⟨z, hz, rfl⟩ hm
      · exact Set.disjoint_left.mp (S1.torus_foreign_collar k m (Ne.symm hmk) j) ⟨z, hz, rfl⟩
          (Set.image_subset_range _ _ hm)
    · rcases Set.mem_iUnion.mp hBdy with ⟨m, hA | hB⟩
      · rcases hA with ⟨p, hp⟩
        exact Set.disjoint_left.mp hKn_disj hy_Kn
          (Or.inr (Set.mem_iUnion₂.mpr ⟨m, extra05_capAIdx Qv m, p.1,
            ((Qv.capSmooth m (extra05_capAIdx Qv m)).disc.agrees_boundary p).trans hp⟩))
      · rcases hB with ⟨p, hp⟩
        exact Set.disjoint_left.mp hKn_disj hy_Kn
          (Or.inr (Set.mem_iUnion₂.mpr ⟨m, extra05_capBIdx Qv m, p.1,
            ((Qv.capSmooth m (extra05_capBIdx Qv m)).disc.agrees_boundary p).trans hp⟩))
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
      exact Set.disjoint_left.mp (hClear.2.1 m k j) ⟨z, hz, rfl⟩ hm
    · exact Set.disjoint_left.mp hKn_disj hy_Kn (Or.inl (Or.inl (hCr_sub hCr)))

end Sub24ZExtraAndSpheres

#print axioms s24c_r1SlabClear_lipschitz
#print axioms s24c_r1_shell_budget
#print axioms s24c_r1_shell_budget_two
#print axioms s24cLocalFillUnion_isClosed
#print axioms s24c_stage1_and_localFill_lf
#print axioms s24cStage1Obs_isClosed
#print axioms s24cBaseObs_subset_bodyAndNeckSlab
#print axioms s24c_outerCollar_subset_stage1Obs
#print axioms s24c_v5cExt_subset_stage1Obs
#print axioms s24c_finite_stage1_in_shell
#print axioms s24c_stage1_localFill_and_sphere_in_shell
#print axioms s24cSub24ZExtra_props
#print axioms s24c_sphere_family_from_hClear
#print axioms s24c_parTorus_off_shell_clear_obs

end Poincare4DModern.Core
