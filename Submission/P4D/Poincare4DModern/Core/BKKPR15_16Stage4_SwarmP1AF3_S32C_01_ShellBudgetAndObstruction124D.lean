import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01B_Sub3V2InterfaceAndReduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module 01: `(9/20)`-Shell Budget, Stage-1/Stage-2 Obstacle Closedness, and Obstruction 12 Audit
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_01_ShellBudgetAndObstruction124D`)

Establishes the quantitative radius, closedness, and topological foundations for Step C
(continuous push-down of raw Round-2 Whitney discs + `S'_m` tubing into the `(9/20)`-shell of
`extra05_r2WhitRadius η_fill`, plugging directly into `03D2A.v6attack_resmooth_tubed_whitney_band_margin_shell`
with `c = 9/20, L = 1/12`):

1. **Exact `(9/20)`-Shell Budget Arithmetic** (`η_r2W := extra05_r2WhitRadius η_fill`,
   `(1/12)`-Lipschitz by `v6attack_chain3_lipschitz_twelfth`):
   - `s32c_r2Whit_lipschitz`: `|η_r2W x - η_r2W y| ≤ (1 / 12) * dist x y`.
   - `s32c_stage1_capSep_le_r2Whit_div`:
     `stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ η_r2W t / 10000`.
   - `s32c_chain2_r2Whit_eq_div`:
     `chainControlRadius η_r2W 2 _ t = η_r2W t / 8`.
   - `s32c_shell_budget_step1`: starting from `y₁` in the `(1/10) * R` shell (`W_raw`),
     traversing `S1.T l` (`stage4CapSepRadius_A3`) and `S'.sphere l` (`η_r2W / 8`) plus a collar
     tolerance stays strictly inside the `(1/4) * R` shell (`0.25 * R`).
   - `s32c_shell_budget_step2`: starting from `y₁` in the `(11/100) * R` shell (`W_mid ∩ S2`),
     traversing `S2_r1.GA/GB l j` (`η_r2W / 8`), `S1.T l` (`stage4CapSepRadius_A3`), and
     `S'.sphere l` (`η_r2W / 8`) stays strictly inside `(37 / 100) * R` (`< (9/20) * R = 0.45 * R`!),
     leaving `8 / 100 * R` of open-collar headroom for `03D2A`'s `(9/20, 1/12)`-shell re-smoothing.
   - `s32c_exists_open_nbhd_in_shell`: every compact subset of an open `c * R` shell admits an open
     neighborhood strictly inside the open `c * R` shell.
2. **Obstacle Definitions, Closedness & Exact Containment**:
   - `s32cStage1Obstacle Qv hLift S1 S2_r1`:
     `v0Stage4Obs_noCapBdy Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪ (⋃ l, (⋃ j, (S2_r1.GA l j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB l j).bodyCarrier))`.
   - `s32c_outerCollar_subset_stage1Obstacle`: proves EVERY `Set.range (Qv.Q.S.outerCollar l).collarMap`
     is ALREADY contained in `v0Stage4Obs_noCapBdy Qv ∪ (S1.T l).stage.toThickened.thickening`!
   - `s32c_retainedCore_subset_stage1Obstacle`: every retained Whitney core point
     `(Qv.Q.S.whitney l).core u` (`∀ j, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖`) lies in
     `S1.B.swarmRetainedBase S1.ρ l ⊆ s32cStage1Obstacle`.
   - `s32c_stage1Obstacle_isClosed` and `s32c_fullObstacle_isClosed`.
3. **Formal Audit of Obstruction 12 (`D_punct ∪ T_core`)**:
   - `s32c_puncturedDisc_enters_torus4DInt`: proves directly from `hseam_open` and `retained_core`
     that for EVERY label `l` and puncture `j`, the deleted puncture disk interior
     `D_punct°(l, j) ⊆ Set.range (Qv.Q.S.whitney l).core` necessarily enters
     `(S1.t l).torusMap j '' modelPuncturedTorus4DInt`.
   - `s32c_secondSphere_disj_puncturedDisc`: proves that EVERY second sphere `S'.sphere m` of any
     `V0SecondSphereFamilyGen` is 100% disjoint from BOTH `(S1.t l).torusMap j '' modelPuncturedTorus4D`
     AND every closed puncture disk `D_punct(l, j)`, documenting why single-hit meridian capping along
     `T_punct(l, j)` via `S'_l` cleanly avoids `s32cStage1Obstacle` (including all retained Whitney
     cores) while necessarily meeting deleted puncture interiors `D_punct°(l, j)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ShellBudgetArithmetic

variable {M : Type} [MetricSpace M]

/-- `chainControlRadius ε 3` is `(1/12)`-Lipschitz. -/
lemma s32c_chain3_lipschitz_twelfth (ε : ControlRadius) (x y : HalfLine) :
    |chainControlRadius ε 3 (by omega) x - chainControlRadius ε 3 (by omega) y| ≤
      (1 / 12 : ℝ) * dist x y := by
  have h := chainControlRadius_lipschitz ε (N := 3) (by omega) x y
  norm_num at h
  exact h

/-- `extra05_r2WhitRadius η_fill` is `(1/12)`-Lipschitz. -/
lemma s32c_r2Whit_lipschitz (η_fill : ControlRadius) (x y : HalfLine) :
    |extra05_r2WhitRadius η_fill x - extra05_r2WhitRadius η_fill y| ≤ (1 / 12 : ℝ) * dist x y :=
  s32c_chain3_lipschitz_twelfth (extra05_topCapRadius η_fill) x y

/-- `extra05_r2WhitRadius η_fill` is `1`-Lipschitz. -/
lemma s32c_r2Whit_one_lipschitz (η_fill : ControlRadius) (x y : HalfLine) :
    |extra05_r2WhitRadius η_fill x - extra05_r2WhitRadius η_fill y| ≤ dist x y :=
  (s32c_r2Whit_lipschitz η_fill x y).trans (by nlinarith [dist_nonneg (x := x) (y := y)])

/-- Exact evaluation `chainControlRadius (extra05_r2WhitRadius η_fill) 2 _ t = extra05_r2WhitRadius η_fill t / 8`. -/
lemma s32c_chain2_r2Whit_eq_div (η_fill : ControlRadius) (t : HalfLine) :
    chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t =
      extra05_r2WhitRadius η_fill t / 8 := by
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (s32c_r2Whit_one_lipschitz η_fill)]
  norm_num

/-- Stage-1 `stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill)` is at most
`extra05_r2WhitRadius η_fill / 10000` (in fact `≤ / 12^5 = / 248832`). -/
lemma s32c_stage1_capSep_le_r2Whit_div (η_fill : ControlRadius) (t : HalfLine) :
    stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05_r2WhitRadius η_fill t / 10000 := by
  have h1 : stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      stage4TwoRoundEta_v4 η_fill t :=
    (stage4CapSepRadius_le_target_A3 _ t).trans (stage4TargetRadius_lt_etaFill_A3 _ t).le
  have h2 : stage4TwoRoundEta_v4 η_fill t ≤
      chainControlRadius (extra05_r1PreSlabRadius η_fill) 3 (by omega) t :=
    extra05_twoRoundEta_le_chain3_r1PreSlab η_fill t
  have hstep (ε : ControlRadius) (h1lip : ∀ x y : HalfLine, |ε x - ε y| ≤ dist x y) :
      chainControlRadius ε 3 (by omega) t = ε t / 12 := by
    rw [chainControlRadius_eq_div_of_one_lipschitz _ h1lip]; norm_num
  have h3a : chainControlRadius (extra05_r1PreSlabRadius η_fill) 3 (by omega) t =
      extra05_r1PreSlabRadius η_fill t / 12 :=
    hstep _ (chainControlRadius_one_lipschitz _ (by omega))
  have h3b : extra05_r1PreSlabRadius η_fill t = extra05_r1SlabClearRadius η_fill t / 12 :=
    hstep _ (chainControlRadius_one_lipschitz _ (by omega))
  have h3c : extra05_r1SlabClearRadius η_fill t = extra05_r1WhitRadius η_fill t / 12 :=
    hstep _ (chainControlRadius_one_lipschitz _ (by omega))
  have h3d : extra05_r1WhitRadius η_fill t = extra05_r1CapRadius η_fill t / 12 :=
    hstep _ (chainControlRadius_one_lipschitz _ (by omega))
  have h3e : extra05_r1CapRadius η_fill t = extra05_r2WhitRadius η_fill t / 12 :=
    hstep _ (s32c_r2Whit_one_lipschitz η_fill)
  have hpos : 0 < extra05_r2WhitRadius η_fill t := (extra05_r2WhitRadius η_fill).pos t
  linarith

omit [MetricSpace M] in
/-- Lipschitz upper bound on `extra05_r2WhitRadius η_fill (r y)` from a shell bound `dist (r p₀) (r y) < c * R`. -/
lemma s32c_r2Whit_le_of_shell {r : M → HalfLine} {η_fill : ControlRadius} {p₀ y : M} {c : ℝ}
    (hy : dist (r p₀) (r y) < c * extra05_r2WhitRadius η_fill (r p₀)) :
    extra05_r2WhitRadius η_fill (r y) < (1 + c / 12) * extra05_r2WhitRadius η_fill (r p₀) := by
  have hlip := (abs_le.mp (s32c_r2Whit_lipschitz η_fill (r y) (r p₀))).2
  rw [dist_comm] at hlip
  linarith

/-- **Step-1 Shell Budget (`W_raw` → `S1.T l` → `S'.sphere l` inside `(1/4) * R`)**:
Starting from any hit `y₁` with `dist (r p₀) (r y₁) < (1/10) * R`, traversing a Stage-1 set
`S_1` of `stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill)` diameter to `y₂` and a second sphere
`S_sph` of `chainControlRadius η_r2W 2` (`= η_r2W / 8`) diameter to `y₃` keeps `y₂` inside
`(101 / 1000) * R` and `y₃` strictly inside `(23 / 100) * R < (1 / 4) * R`! -/
theorem s32c_shell_budget_step1
    {r : M → HalfLine} {η_fill : ControlRadius} {p₀ y₁ y₂ y₃ : M}
    {S_1 S_sph : Set M}
    (hy₁ : dist (r p₀) (r y₁) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    (hy₁_S1 : y₁ ∈ S_1) (hy₂_S1 : y₂ ∈ S_1)
    (hS1 : HasControlDiameter r (stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill)) S_1)
    (hy₂_sph : y₂ ∈ S_sph) (hy₃_sph : y₃ ∈ S_sph)
    (hSph : HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) S_sph) :
    dist (r p₀) (r y₂) < (101 / 1000 : ℝ) * extra05_r2WhitRadius η_fill (r p₀) ∧
    dist (r p₀) (r y₃) < (23 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀) := by
  set R := extra05_r2WhitRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  have hη₁ : extra05_r2WhitRadius η_fill (r y₁) < (1 + (1 / 10 : ℝ) / 12) * R :=
    s32c_r2Whit_le_of_shell hy₁
  have hd12 : dist (r y₁) (r y₂) < extra05_r2WhitRadius η_fill (r y₁) / 10000 :=
    (hS1 y₁ hy₁_S1 y₂ hy₂_S1).trans_le (s32c_stage1_capSep_le_r2Whit_div η_fill (r y₁))
  have hy₂ : dist (r p₀) (r y₂) < (101 / 1000 : ℝ) * R := by
    have htri := dist_triangle (r p₀) (r y₁) (r y₂)
    linarith
  have hη₂ : extra05_r2WhitRadius η_fill (r y₂) < (1 + (101 / 1000 : ℝ) / 12) * R :=
    s32c_r2Whit_le_of_shell hy₂
  have hd23 : dist (r y₂) (r y₃) < extra05_r2WhitRadius η_fill (r y₂) / 8 := by
    have h := hSph y₂ hy₂_sph y₃ hy₃_sph
    rwa [s32c_chain2_r2Whit_eq_div] at h
  have hy₃ : dist (r p₀) (r y₃) < (23 / 100 : ℝ) * R := by
    have htri := dist_triangle (r p₀) (r y₂) (r y₃)
    linarith
  exact ⟨hy₂, hy₃⟩

/-- **Step-2 Shell Budget (`W_mid ∩ S2` → `S2.bodyCarrier` → `S1.T l` → `S'.sphere l` strictly inside `(37/100) * R < (9/20) * R`)**:
Starting from any hit `y₁` with `dist (r p₀) (r y₁) < (11 / 100) * R` (covering `W_raw` at `1/10 * R`
plus Stage-1 `S1.T l` at `101/1000 * R` plus open collar tolerance!), traversing a Stage-2 body
`S_2` (`η_r2W / 8`) to `y₂`, attached Stage-1 `S_1` (`stage4CapSepRadius_A3`) to `y₃`, and second
sphere `S_sph` (`η_r2W / 8`) to `y₄` satisfies:
- `dist (r p₀) (r y₂) < (24 / 100) * R`,
- `dist (r p₀) (r y₃) < (241 / 1000) * R`,
- `dist (r p₀) (r y₄) < (37 / 100) * R < (9 / 20) * R`!
This leaves a full `(8 / 100) * R` open-collar margin below `03D2A`'s `(9/20, 1/12)`-shell cap. -/
theorem s32c_shell_budget_step2
    {r : M → HalfLine} {η_fill : ControlRadius} {p₀ y₁ y₂ y₃ y₄ : M}
    {S_2 S_1 S_sph : Set M}
    (hy₁ : dist (r p₀) (r y₁) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    (hy₁_S2 : y₁ ∈ S_2) (hy₂_S2 : y₂ ∈ S_2)
    (hS2 : HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) S_2)
    (hy₂_S1 : y₂ ∈ S_1) (hy₃_S1 : y₃ ∈ S_1)
    (hS1 : HasControlDiameter r (stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill)) S_1)
    (hy₃_sph : y₃ ∈ S_sph) (hy₄_sph : y₄ ∈ S_sph)
    (hSph : HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) S_sph) :
    dist (r p₀) (r y₂) < (24 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀) ∧
    dist (r p₀) (r y₃) < (241 / 1000 : ℝ) * extra05_r2WhitRadius η_fill (r p₀) ∧
    dist (r p₀) (r y₄) < (37 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀) := by
  set R := extra05_r2WhitRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  have hη₁ : extra05_r2WhitRadius η_fill (r y₁) < (1 + (11 / 100 : ℝ) / 12) * R :=
    s32c_r2Whit_le_of_shell hy₁
  have hd12 : dist (r y₁) (r y₂) < extra05_r2WhitRadius η_fill (r y₁) / 8 := by
    have h := hS2 y₁ hy₁_S2 y₂ hy₂_S2
    rwa [s32c_chain2_r2Whit_eq_div] at h
  have hy₂ : dist (r p₀) (r y₂) < (24 / 100 : ℝ) * R := by
    have htri := dist_triangle (r p₀) (r y₁) (r y₂)
    linarith
  have hη₂ : extra05_r2WhitRadius η_fill (r y₂) < (1 + (24 / 100 : ℝ) / 12) * R :=
    s32c_r2Whit_le_of_shell hy₂
  have hd23 : dist (r y₂) (r y₃) < extra05_r2WhitRadius η_fill (r y₂) / 10000 :=
    (hS1 y₂ hy₂_S1 y₃ hy₃_S1).trans_le (s32c_stage1_capSep_le_r2Whit_div η_fill (r y₂))
  have hy₃ : dist (r p₀) (r y₃) < (241 / 1000 : ℝ) * R := by
    have htri := dist_triangle (r p₀) (r y₂) (r y₃)
    linarith
  have hη₃ : extra05_r2WhitRadius η_fill (r y₃) < (1 + (241 / 1000 : ℝ) / 12) * R :=
    s32c_r2Whit_le_of_shell hy₃
  have hd34 : dist (r y₃) (r y₄) < extra05_r2WhitRadius η_fill (r y₃) / 8 := by
    have h := hSph y₃ hy₃_sph y₄ hy₄_sph
    rwa [s32c_chain2_r2Whit_eq_div] at h
  have hy₄ : dist (r p₀) (r y₄) < (37 / 100 : ℝ) * R := by
    have htri := dist_triangle (r p₀) (r y₃) (r y₄)
    linarith
  exact ⟨hy₂, hy₃, hy₄⟩

/-- The `(9/20, 1/12)` shell parameter satisfies `03D2A`'s `2 * c + c * L ≤ 1` condition (`15/16 ≤ 1`). -/
lemma s32c_shell_param_ok : (2 : ℝ) * (9 / 20) + (9 / 20) * (1 / 12) ≤ 1 := by norm_num

/-- Every open `c * R` shell around `p₀` is open in `M`. -/
lemma s32c_isOpen_shell {r : M → HalfLine} (hr : Continuous r)
    (η : ControlRadius) (c : ℝ) (p₀ : M) :
    IsOpen {y : M | dist (r p₀) (r y) < c * η (r p₀)} :=
  isOpen_lt (continuous_const.dist hr) continuous_const

/-- Any compact subset `C` contained in the open `c * R` shell admits an open neighborhood inside
the same open shell and disjoint from any closed obstacle `Z` disjoint from `C`. -/
lemma s32c_exists_open_nbhd_in_shell {r : M → HalfLine} (hr : Continuous r)
    {η : ControlRadius} {c : ℝ} {p₀ : M} {C Z : Set M}
    (hZ : IsClosed Z) (hC_shell : ∀ y ∈ C, dist (r p₀) (r y) < c * η (r p₀))
    (hCZ : Disjoint C Z) :
    ∃ U : Set M, IsOpen U ∧ C ⊆ U ∧ Disjoint U Z ∧
      (∀ y ∈ U, dist (r p₀) (r y) < c * η (r p₀)) := by
  refine ⟨{y : M | dist (r p₀) (r y) < c * η (r p₀)} ∩ Zᶜ,
    (s32c_isOpen_shell hr η c p₀).inter hZ.isOpen_compl,
    fun y hy => ⟨hC_shell y hy, Set.disjoint_left.mp hCZ hy⟩,
    Set.disjoint_left.mpr fun _ hy hZ' => hy.2 hZ',
    fun _ hy => hy.1⟩

end ShellBudgetArithmetic

/-! ## Section 2: Stage-1 / Stage-2 Obstacles, Containment & Closedness -/

section Stage4Obstacles

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- The Stage-1 + Stage-2 post-tubing obstacle `K_stage1`:
`v0Stage4Obs_noCapBdy Qv` union all Stage-1 thickenings `(S1.T l).stage.toThickened.thickening`
and all Stage-2 branch bodies `(S2_r1.GA/GB l j).bodyCarrier`.
Automatically contains ALL `Set.range (Qv.Q.S.outerCollar l).collarMap` AND all retained Whitney
cores `(Qv.Q.S.whitney l).core '' {u | ∀ j, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}`! -/
def s32cStage1Obstacle
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Set M :=
  v0Stage4Obs_noCapBdy Qv ∪
    (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
    (⋃ l : Qv.Q.S.κ,
      (⋃ j, (S2_r1.GA l j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB l j).bodyCarrier))

/-- The full `V0_01B` obstacle `K_full = s32cStage1Obstacle ∪ ⋃ l, Set.range (Qv.Q.S.whitney l).core`. -/
def s32cFullObstacle
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Set M :=
  s32cStage1Obstacle Qv hLift S1 S2_r1 ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core)

/-- Every outer collar `Set.range (Qv.Q.S.outerCollar l).collarMap` is ALREADY contained in
`v0Stage4Obs_noCapBdy Qv ∪ (S1.T l).stage.toThickened.thickening` (outer half in
`v0Stage4Obs_noCapBdy`, inner half in `S1.B.swarmRetainedBase S1.ρ l` by `closed_inward_match`!). -/
theorem s32c_outerCollar_subset_stage1Obstacle
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) :
    Set.range (Qv.Q.S.outerCollar l).collarMap ⊆ s32cStage1Obstacle Qv hLift S1 S2_r1 := by
  rintro _ ⟨p, rfl⟩
  by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖
  · left; left; left; right
    exact Set.mem_iUnion.mpr ⟨l, p, hp, rfl⟩
  · push Not at hp
    left; right
    refine Set.mem_iUnion.mpr ⟨l, ?_⟩
    rw [S1.stage1_thickening_eq l]
    left
    rw [(S1.B.base l).closed_inward_match (S1.ρ l) (S1.B.a_room l).2 p hp.le]
    let u2 : ClosedD2 := ⟨(2 : ℝ) • p.1.1.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith⟩
    refine ⟨handleToEuc4 (u2, p.1.2), ⟨(u2, p.1.2), fun j => ?_, rfl⟩, rfl⟩
    have hp_ge : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2
    have hu2_ge : (1 / 2 : ℝ) ≤ ‖(u2 : Euc 2)‖ := by
      change (1 / 2 : ℝ) ≤ ‖(2 : ℝ) • p.1.1.1‖
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hhalf := (S1.C l).size_half (S1.δ l) j
    have htri : ‖(u2 : Euc 2)‖ - ‖(S1.C l).u j‖ ≤ ‖(u2 : Euc 2) - (S1.C l).u j‖ :=
      norm_sub_norm_le _ _
    change (S1.δ l).1 j ≤ ‖(u2 : Euc 2) - (S1.C l).u j‖
    linarith

/-- On `v = 0`, the thinned Stage-1 base chart `(S1.B.base l).F (S1.ρ l)` agrees identically with
`(Qv.Q.S.whitney l).core` for EVERY `u : ClosedD2`. -/
lemma s32c_baseF_zero_eq_whitney_core
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (u : ClosedD2) :
    (S1.B.base l).F (S1.ρ l) (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      (Qv.Q.S.whitney l).core u := by
  change (Qv.Q.S.whitney l).extMap
    (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (u.1, (0 : Euc 2)))) = _
  rw [preparedThinMap_product_eq_v3, smul_zero]
  exact (Qv.Q.S.whitney l).extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)

/-- Every retained Whitney core point (`∀ j, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖`) lies inside
`S1.B.swarmRetainedBase S1.ρ l ⊆ s32cStage1Obstacle`. -/
lemma s32c_retainedCore_subset_stage1Obstacle
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (u : ClosedD2)
    (hret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(u : Euc 2) - (S1.C l).u j‖) :
    (Qv.Q.S.whitney l).core u ∈ s32cStage1Obstacle Qv hLift S1 S2_r1 := by
  left; right
  refine Set.mem_iUnion.mpr ⟨l, ?_⟩
  rw [S1.stage1_thickening_eq l]
  left
  rw [← s32c_baseF_zero_eq_whitney_core Qv hLift S1 l u]
  exact ⟨handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩),
    ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hret, rfl⟩, rfl⟩

/-- `s32cStage1Obstacle` is closed in `M` (at canonical `stage4TwoRoundEta_v4 η_fill` /
`swarmGuidePieceRadius η_fill`). -/
theorem s32c_stage1Obstacle_isClosed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) :
    IsClosed (s32cStage1Obstacle Qv hLift S1 S2_r1) := by
  have hObs := SwarmV5.swarm_twoRound_candidate_grope_lf_and_closed S1 S2_r1
    (fun k j => (S2_r1.GA k j).childA) (fun k j => (S2_r1.GA k j).childB)
    (fun k j => (S2_r1.GB k j).childA) (fun k j => (S2_r1.GB k j).childB)
    (fun k j => S2_r1.branchSmall k (.inl j)) (fun k j => S2_r1.branchSmall k (.inr j))
  have hUnion_eq : s32cStage1Obstacle Qv hLift S1 S2_r1 =
      v0Stage4Obs_noCapBdy Qv ∪
        ⋃ k : Qv.Q.S.κ,
          ((S1.T k).stage.toThickened.thickening ∪
            (⋃ j, (S2_r1.GA k j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB k j).bodyCarrier)) := by
    ext x; unfold s32cStage1Obstacle
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ((h0 | ⟨k, h1⟩) | ⟨k, ⟨j, h2⟩ | ⟨j, h3⟩⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨k, Or.inl (Or.inl h1)⟩
      · exact Or.inr ⟨k, Or.inl (Or.inr ⟨j, h2⟩)⟩
      · exact Or.inr ⟨k, Or.inr ⟨j, h3⟩⟩
    · rintro (h0 | ⟨k, (h1 | ⟨j, h2⟩) | ⟨j, h3⟩⟩)
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr ⟨k, h1⟩)
      · exact Or.inr ⟨k, Or.inl ⟨j, h2⟩⟩
      · exact Or.inr ⟨k, Or.inr ⟨j, h3⟩⟩
  rw [hUnion_eq]
  exact (v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hObs.1

/-- `s32cFullObstacle` is closed in `M`. -/
theorem s32c_fullObstacle_isClosed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) :
    IsClosed (s32cFullObstacle Qv hLift S1 S2_r1) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  refine (s32c_stage1Obstacle_isClosed Qv hLift S1 S2_r1).union ?_
  exact (Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).isClosed_iUnion
    fun l => (isCompact_range (Qv.Q.S.whitney l).core.continuous).isClosed

private lemma s32c_isCompact_closedBall_halfLine (t : HalfLine) (R : ℝ) :
    IsCompact (Metric.closedBall t R) := by
  have hsub : ((↑) : HalfLine → ℝ) '' Metric.closedBall t R =
      Set.Ici (0 : ℝ) ∩ Metric.closedBall (t : ℝ) R := by
    ext x; constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨s.2, hs⟩
    · rintro ⟨hx0, hxB⟩; exact ⟨⟨x, hx0⟩, hxB, rfl⟩
  exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
    (hsub ▸ (isCompact_closedBall (t : ℝ) R).inter_left isClosed_Ici)

/-- Local finiteness of the Stage-1 + Stage-2 body family `k ↦ bodyK k` directly from
`IsProperMap r` (`P.proper_r`), `swarm_guide_stage2_and_pieceControl`, and `outerCollar_lf`! -/
theorem s32c_stage1_and_s2_body_lf
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) :
    LocallyFinite (fun k : Qv.Q.S.κ =>
      (S1.T k).stage.toThickened.thickening ∪
        (⋃ j, (S2_r1.GA k j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB k j).bodyCarrier)) := by
  obtain ⟨A, -, -, hBodyEq, -, -, hSmall⟩ := SwarmV5.swarm_guide_stage2_and_pieceControl S1 S2_r1
  let a₀ : attachingRegion :=
    ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  let p₀ : Qv.Q.S.κ → M := fun k => (Qv.Q.S.b_W k).map a₀
  have hp₀_in_body (k : Qv.Q.S.κ) : p₀ k ∈ (A k).grope.bodyCarrier := by
    rw [hBodyEq k]; left; left
    exact (S1.T k).stage.toThickened.bdry_subset ⟨a₀, rfl⟩
  have hp₀_in_collar (k : Qv.Q.S.κ) : p₀ k ∈ Set.range (Qv.Q.S.outerCollar k).collarMap := by
    have hbw : p₀ k = (Qv.Q.S.whitney k).framing a₀.1 := ((Qv.Q.S.whitney k).agrees_boundary a₀).symm
    rw [hbw]
    exact Qv.Q.protected_band_subset_collar k ⟨a₀.1, by
      change (1 / 2 : ℝ) ≤ ‖(basePointS1 : Euc 2)‖
      rw [norm_eq_one_of_boundaryS1 basePointS1]; norm_num, rfl⟩
  let η_t := SwarmV5.swarmGuideGropeTightRadius η_fill
  have hη_lip : ∀ x y : HalfLine, |η_t x - η_t y| ≤ (1 / 12 : ℝ) * dist x y :=
    s32c_chain3_lipschitz_twelfth (stage4GropeTargetRadius_A3 η_fill)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hr_proper : IsProperMap r :=
    isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  intro x
  let U : Set M := r ⁻¹' Metric.ball (r x) 1
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage hr_proper.continuous
  have hxU : x ∈ U := by simp [U]
  have hJ_cpt : IsCompact (Metric.closedBall (r x) 1) := s32c_isCompact_closedBall_halfLine (r x) 1
  obtain ⟨M₀, hM₀⟩ := (hJ_cpt.image η_t.continuous_toFun).isBounded.subset_closedBall (0 : ℝ)
  let M₁ : ℝ := max M₀ 1
  have hη_le : ∀ t ∈ Metric.closedBall (r x) 1, η_t t ≤ M₁ := fun t ht => by
    have hm := hM₀ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (η_t.pos t).le] at hm
    exact hm.trans (le_max_left _ _)
  let B₁ : ℝ := 12 / 11 * M₁
  let B₃ : ℝ := 1 + B₁
  let K_big : Set M := r ⁻¹' Metric.closedBall (r x) B₃
  have hKbig_cpt : IsCompact K_big := hr_proper.isCompact_preimage (s32c_isCompact_closedBall_halfLine (r x) B₃)
  have hfin_big : {k : Qv.Q.S.κ | (Set.range (Qv.Q.S.outerCollar k).collarMap ∩ K_big).Nonempty}.Finite :=
    Qv.Q.S.outerCollar_lf.finite_nonempty_inter_compact hKbig_cpt
  refine ⟨U, hU_open.mem_nhds hxU, hfin_big.subset fun k ⟨y, hyB, hyU⟩ => ?_⟩
  have hry_ball : r y ∈ Metric.closedBall (r x) 1 := Metric.ball_subset_closedBall hyU
  have hηy : η_t (r y) ≤ M₁ := hη_le (r y) hry_ball
  have hdy : dist (r (p₀ k)) (r y) < η_t (r (p₀ k)) :=
    hSmall k (p₀ k) (Or.inl (hp₀_in_body k)) y (Or.inl (hBodyEq k ▸ hyB))
  have hlip := (abs_le.mp (hη_lip (r (p₀ k)) (r y))).2
  have hdist_py : dist (r (p₀ k)) (r y) ≤ B₁ := by dsimp only [B₁]; linarith
  refine ⟨p₀ k, hp₀_in_collar k, ?_⟩
  change dist (r (p₀ k)) (r x) ≤ B₃
  have htri := dist_triangle (r (p₀ k)) (r y) (r x)
  have hyx : dist (r y) (r x) ≤ 1 := Metric.mem_closedBall.mp hry_ball
  dsimp only [B₃]; linarith

end Stage4Obstacles

/-! ## Section 3: Formal Audit of Obstruction 12 (`D_punct ∪ T_core` vs `S'_m`) -/

section Obstruction12Audit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Obstruction 12 Witness 1 (`s32c_puncturedDisc_enters_torus4DInt`)**:
For EVERY label `l` and puncture `j` of `S1`, the deleted puncture disk interior
`D_punct°(l, j) := {(Qv.Q.S.whitney l).core u | ‖u - (S1.C l).u j‖ < (S1.δ l).1 j}`
necessarily enters the 4D open interior `(S1.t l).torusMap j '' modelPuncturedTorus4DInt`
immediately inside the seam `‖u - (S1.C l).u j‖ = (S1.δ l).1 j`! -/
theorem s32c_puncturedDisc_enters_torus4DInt
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    ∃ u : ClosedD2,
      ‖(u : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧
      (Qv.Q.S.whitney l).core u ∈ (S1.t l).torusMap j '' modelPuncturedTorus4DInt := by
  let u0 : Euc 2 := (S1.C l).u j
  let δj : ℝ := (S1.δ l).1 j
  have hδ0 : 0 < δj := (S1.C l).size_pos (S1.δ l) j
  have hu_in : ‖u0‖ + δj < 1 := (S1.C l).size_in (S1.δ l) j
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he0 : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [e0]
    nlinarith [norm_nonneg e0]
  let u_s : ClosedD2 := ⟨u0 + δj • e0, by
    rw [mem_closedBall_zero_iff]
    calc ‖u0 + δj • e0‖ ≤ ‖u0‖ + ‖δj • e0‖ := norm_add_le _ _
      _ = ‖u0‖ + δj := by rw [norm_smul, Real.norm_of_nonneg hδ0.le, he0, mul_one]
      _ ≤ 1 := hu_in.le⟩
  let p_s : StandardHandle := (u_s, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hps_dist : ‖(p_s.1 : Euc 2) - u0‖ = δj := by
    change ‖u0 + δj • e0 - u0‖ = δj
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le, he0, mul_one]
  have hps_v : (p_s.2 : Euc 2) ∈ OpenD2 := by
    change (0 : Euc 2) ∈ Metric.ball (0 : Euc 2) 1
    exact Metric.mem_ball_self zero_lt_one
  obtain ⟨W, hW_open, hpsW, hW_sub⟩ := (S1.t l).hseam_open j p_s hps_dist hps_v
  rw [s32c_baseF_zero_eq_whitney_core Qv hLift S1 l u_s] at hpsW
  -- Extend `F := (S1.B.base l).F (S1.ρ l)` injectively to an open `r_inj`-thickening of `K_ret`:
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let K_ret : Set Euc4 :=
    handleToEuc4 '' {p : StandardHandle | ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖}
  have hKret_cpt : IsCompact K_ret := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hcl : IsClosed {p : StandardHandle | ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} := by
      rw [show {p : StandardHandle | ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} =
          ⋂ m : Fin (S1.C l).g, {p : StandardHandle | (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} by
        ext p; simp]
      exact isClosed_iInter fun m => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    exact hcl.isCompact.image (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_inj, hr_inj0, -, hr_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hOK.1 hKret_cpt hOK.2.2.2.1 hOK.2.1 hOK.2.2.1 hOK.2.2.2.2.1
  -- Take a point `u₁` approaching `u_s` strictly inside `‖u - u0‖ < δj` and within `r_inj` of `u_s`:
  let γ : ℝ → Euc 2 := fun t => u0 + ((1 - t) * δj) • e0
  have hγ_cont : Continuous γ :=
    continuous_const.add (((continuous_const.sub continuous_id).mul continuous_const).smul continuous_const)
  have hγ0 : γ 0 = u_s.1 := by simp [γ, u_s]
  have hγ_in_D2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1 := fun t ⟨ht0, ht1⟩ => by
    calc ‖u0 + ((1 - t) * δj) • e0‖ ≤ ‖u0‖ + ‖((1 - t) * δj) • e0‖ := norm_add_le _ _
      _ = ‖u0‖ + (1 - t) * δj := by
          rw [norm_smul, Real.norm_of_nonneg (by nlinarith), he0, mul_one]
      _ ≤ ‖u0‖ + δj := by nlinarith
      _ ≤ 1 := hu_in.le
  have hW_pre : IsOpen ((fun x : Euc 2 => discCoreMap4D (Qv.Q.S.whitney l) x) ⁻¹' W) :=
    hW_open.preimage ((Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))
  have hu_s_pre : u_s.1 ∈ (fun x : Euc 2 => discCoreMap4D (Qv.Q.S.whitney l) x) ⁻¹' W := by
    change discCoreMap4D (Qv.Q.S.whitney l) u_s.1 ∈ W
    rwa [discCoreMap4D_eq_core]
  obtain ⟨ε, hε0, hε_sub⟩ := Metric.isOpen_iff.mp (hW_pre.preimage hγ_cont) 0 (by simpa [hγ0] using hu_s_pre)
  let t₁ : ℝ := min (min (ε / 2) (1 / 2)) (r_inj / (2 * δj))
  have ht1_pos : 0 < t₁ := lt_min (lt_min (half_pos hε0) (by norm_num)) (by positivity)
  have ht1_lt1 : t₁ < 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  have ht1_lt_eps : t₁ < ε := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε0)
  have ht1_mul : t₁ * δj < r_inj := by
    have hle : t₁ ≤ r_inj / (2 * δj) := min_le_right _ _
    have hmul : t₁ * (2 * δj) ≤ r_inj := (le_div_iff₀ (by positivity : 0 < 2 * δj)).mp hle
    nlinarith
  let u₁ : ClosedD2 := ⟨γ t₁, mem_closedBall_zero_iff.mpr (hγ_in_D2 t₁ ⟨ht1_pos.le, ht1_lt1.le⟩)⟩
  have hu₁_dist : ‖(u₁ : Euc 2) - u0‖ < δj := by
    change ‖u0 + ((1 - t₁) * δj) • e0 - u0‖ < δj
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by nlinarith), he0, mul_one]
    nlinarith
  have hu₁_in_W : (Qv.Q.S.whitney l).core u₁ ∈ W := by
    have hmem : t₁ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht1_pos.le]
      exact ht1_lt_eps
    have hW1 := hε_sub hmem
    change discCoreMap4D (Qv.Q.S.whitney l) u₁.1 ∈ W at hW1
    rwa [discCoreMap4D_eq_core] at hW1
  have hps_in_Kret : handleToEuc4 p_s ∈ K_ret := by
    refine ⟨p_s, fun m => ?_, rfl⟩
    by_cases hmj : m = j
    · subst hmj; exact hps_dist.ge
    · have hgap : (S1.δ l).1 m + (S1.δ l).1 j < ‖(S1.C l).u m - u0‖ := (S1.C l).size_gap (S1.δ l) hmj
      have htri : ‖(S1.C l).u m - u0‖ - ‖(p_s.1 : Euc 2) - u0‖ ≤
          ‖((S1.C l).u m - u0) - ((p_s.1 : Euc 2) - u0)‖ := norm_sub_norm_le _ _
      rw [show ((S1.C l).u m - u0) - ((p_s.1 : Euc 2) - u0) = (S1.C l).u m - (p_s.1 : Euc 2) by abel,
        norm_sub_rev ((S1.C l).u m) p_s.1, hps_dist] at htri
      linarith
  let p₁ : StandardHandle := (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hp₁_in_thick : handleToEuc4 p₁ ∈ Metric.thickening r_inj K_ret := by
    refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p_s, hps_in_Kret, ?_⟩
    rw [dist_eq_norm]
    have hsub : handleToEuc4 p₁ - handleToEuc4 p_s = euc2ProdToEuc4 ((-(t₁ * δj)) • e0, 0) := by
      ext i; fin_cases i <;> simp [handleToEuc4, p₁, p_s, u₁, u_s, γ, e0, euc2ProdToEuc4] <;> ring
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((-(t₁ * δj)) • e0, (0 : Euc 2))‖ ^ 2 = (t₁ * δj) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [euc2ProdToEuc4, e0, Real.norm_eq_abs, abs_of_pos ht1_pos, abs_of_pos hδ0]
    have hnorm_eq : ‖euc2ProdToEuc4 ((-(t₁ * δj)) • e0, (0 : Euc 2))‖ = t₁ * δj := by
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((-(t₁ * δj)) • e0, (0 : Euc 2))), mul_pos ht1_pos hδ0]
    rwa [hnorm_eq]
  have hnot_F_ret : ∀ q : StandardHandle,
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(q.1 : Euc 2) - (S1.C l).u m‖) →
      F (handleToEuc4 q) ≠ (Qv.Q.S.whitney l).core u₁ := by
    intro q hq hEq
    rw [← s32c_baseF_zero_eq_whitney_core Qv hLift S1 l u₁] at hEq
    have hq_thick : handleToEuc4 q ∈ Metric.thickening r_inj K_ret :=
      Metric.self_subset_thickening hr_inj0 K_ret ⟨q, hq, rfl⟩
    have hz_eq : handleToEuc4 q = handleToEuc4 p₁ := hr_inj hq_thick hp₁_in_thick hEq
    have hu_eq : (q.1 : Euc 2) = (u₁ : Euc 2) := by
      have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hz_eq
      simpa [handleToEuc4, p₁, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
    have hge := hq j
    rw [hu_eq] at hge
    exact not_lt_of_ge hge hu₁_dist
  refine ⟨u₁, hu₁_dist, ?_⟩
  rcases hW_sub hu₁_in_W with (hRet | hTor) | hSeam
  · rcases hRet with ⟨_, ⟨q, ⟨_, hq_gt⟩, rfl⟩, hEq⟩
    exact False.elim (hnot_F_ret q (fun m => (hq_gt m).le) hEq)
  · exact hTor
  · rcases hSeam with ⟨_, ⟨q, ⟨hq_eq, _⟩, rfl⟩, hEq⟩
    refine False.elim (hnot_F_ret q (fun m => ?_) hEq)
    by_cases hmj : m = j
    · subst hmj; exact hq_eq.ge
    · have hgap : (S1.δ l).1 m + (S1.δ l).1 j < ‖(S1.C l).u m - u0‖ := (S1.C l).size_gap (S1.δ l) hmj
      have htri : ‖(S1.C l).u m - u0‖ - ‖(q.1 : Euc 2) - u0‖ ≤
          ‖((S1.C l).u m - u0) - ((q.1 : Euc 2) - u0)‖ := norm_sub_norm_le _ _
      rw [show ((S1.C l).u m - u0) - ((q.1 : Euc 2) - u0) = (S1.C l).u m - (q.1 : Euc 2) by abel,
        norm_sub_rev ((S1.C l).u m) q.1, hq_eq] at htri
      linarith

/-- **Obstruction 12 Witness 2 (`s32c_secondSphere_disj_puncturedDisc`)**:
Every second transverse sphere `S'.sphere m` of ANY `V0SecondSphereFamilyGen` is 100% disjoint
from BOTH `(S1.t l).torusMap j '' modelPuncturedTorus4D` AND the closed puncture disk
`D_punct(l, j) := (Qv.Q.S.whitney l).core '' {u : ClosedD2 | ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j}`
for ALL `m, l, j`!
Hence `S'.sphere m` has zero intersection with the closed 2-torus `T_core(l, j) ∪ (-D_punct(l, j))`! -/
theorem s32c_secondSphere_disj_puncturedDisc
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (m l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    Disjoint (Set.range (S'.sphere m).core)
      ((S1.t l).torusMap j '' modelPuncturedTorus4D ∪
        (Qv.Q.S.whitney l).core '' {u : ClosedD2 | ‖(u : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}) := by
  refine Disjoint.union_right (S'.hDisj_tor m l j) ?_
  by_cases hml : m = l
  · subst hml
    rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨u, hu, heq⟩
    have hy : y = S'.u_hit m := S'.hHit_unique m y ⟨u, heq⟩
    rw [hy, S'.hHit_eq m] at heq
    have hret_eq := (S1.C m).retained_core (S1.δ m) (S'.x_hit m) m u
      (fun j' => (S'.hx_retained m j').le) heq.symm
    have hu_eq : u = S'.x_hit m := (Prod.mk.inj hret_eq).2.symm
    rw [hu_eq] at hu
    exact not_lt_of_ge hu (S'.hx_retained m j)
  · exact (S'.hDisj_foreignWhitney m l hml).mono_right (Set.image_subset_range _ _)

end Obstruction12Audit

#print axioms s32c_shell_budget_step1
#print axioms s32c_shell_budget_step2
#print axioms s32c_outerCollar_subset_stage1Obstacle
#print axioms s32c_stage1Obstacle_isClosed
#print axioms s32c_fullObstacle_isClosed
#print axioms s32c_stage1_and_s2_body_lf
#print axioms s32c_puncturedDisc_enters_torus4DInt
#print axioms s32c_secondSphere_disj_puncturedDisc

end Poincare4DModern.Core
