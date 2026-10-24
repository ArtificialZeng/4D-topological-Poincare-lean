import BoundaryAvoidCapTarget
import OppBoundary
import FixedCurveCapCore

/-! # CL-RESUME-OPPOSING-BOUNDARY-AVOIDING-CAP: the proof

1. **Margin.** `a = min ε 1 / 2`, so `0 < a < ε` and `a < 1`. Set `S = closedBall 0 1`, `U = ball 0 (1 - a/2)`,
   `A = ∅`.
2. **One fixed curve.** Take `κ = Unit`, `c = boundaryCurve T w g` (my `b8c1bd4b3`) and `K = Icc 0 (2π)`.
   - For `t ∈ K`, `R e^{it} ∈ sphere 0 R ⊆ closedBall 0 R = OriginalExpandedDisk T w` (`circle_image`).
   - A point `z ∈ S \ U` has `1 - a/2 ≤ ‖z‖ ≤ 1`, so `|‖z‖ - 1| < ε`.
   - The ACTUAL collar input then gives `d z ≠ c t`.
3. **Open control.** `B = closedBall 0 1 ∩ {1 - a ≤ ‖z‖}` is compact. `O = (g '' OriginalExpandedDisk)ᶜ` is open,
   since `g` is continuous, the disk is compact and the space is T2. `MapsTo d B O` again holds by the collar input,
   because `1 - a ≤ ‖z‖ ≤ 1` implies `|‖z‖ - 1| < ε`.
4. **Codex-4.** `fixedCurveCapAvoidanceTarget_holds` returns ONE `β` with the same regularity,
   `RelativeReplacement d β U`, `Disjoint (β '' S) (c '' K)` and `MapsTo β B O`.
5. **Read-back.**
   - The exact image `c '' K = g '' sphere 0 R` (my producer) gives the whole-boundary disjointness.
   - Off the compact `C ⊆ U`, `β` is eventually equal to `d`. The annulus `|‖z‖ - 1| < a/2` misses `U`, so there
     `β = d`, which avoids `g(K)` by the collar input.
   - `MapsTo β B O` is the closed-band avoidance. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOpposingBoundaryAvoidingCap
open Set Metric Function Topology Filter
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence (t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualImmersionSelfPairs (NativeSelfTransverse)
open ActualFiniteTripleExclusion (selfTriples)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk)
open ActualOriginalOpposingBoundaryCurve (boundaryRadius boundaryCurve)

/-- The cap side of the fixed-curve hypothesis: `S \ U` lies in the actual collar. -/
theorem collar_of_outside {a ε : ℝ} (haε : a < ε) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1 \ ball 0 (1 - a / 2)) :
    |‖z‖ - 1| < ε := by
  have h1 := mem_closedBall_zero_iff.mp hz.1
  have h2 : ¬ ‖z‖ < 1 - a / 2 := fun h => hz.2 (mem_ball_zero_iff.mpr h)
  rw [abs_lt]
  constructor <;> linarith

/-- The closed outer band lies in the actual collar. -/
theorem collar_of_band {a ε : ℝ} (haε : a < ε) {z : ℂ} (h1 : 1 - a ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) : |‖z‖ - 1| < ε := by
  rw [abs_lt]
  constructor <;> linarith

/-- The genuine annulus lies in the actual collar and misses `U`. -/
theorem annulus_facts {a ε : ℝ} (ha : 0 < a) (haε : a < ε) {z : ℂ} (hz : |‖z‖ - 1| < a / 2) :
    |‖z‖ - 1| < ε ∧ z ∉ ball (0 : ℂ) (1 - a / 2) := by
  rw [abs_lt] at hz
  refine ⟨?_, fun h => ?_⟩
  · rw [abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  · have := mem_ball_zero_iff.mp h
    linarith [hz.1]

/-- **The frozen target holds.** -/
theorem opposingBoundaryAvoidingCapTarget_holds : opposingBoundaryAvoidingCapTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g d hg hd hrank hint htrans htriple ε hε hcollar
  obtain ⟨hK, hR, -, hcurve⟩ := ActualOriginalOpposingBoundaryCurve.opposingBoundaryCurveTarget_holds T hT w
  obtain ⟨hγ, himg, -, -, -⟩ := hcurve g hg
  have hm : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨a, ha, haε, ha1⟩ : ∃ a : ℝ, 0 < a ∧ a < ε ∧ a < 1 :=
    ⟨min ε 1 / 2, half_pos hm, (half_lt_self hm).trans_le (min_le_left _ _),
      (half_lt_self hm).trans_le (min_le_right _ _)⟩
  have hKc : IsCompact (g '' (OriginalExpandedDisk T w : Set ℂ)) :=
    (ProperSpace.isCompact_closedBall _ _).image hg.continuous
  -- the single fixed curve stays in the original disk
  have hfixed : ∀ i : Unit, ∀ z ∈ closedBall (0 : ℂ) 1 \ ball 0 (1 - a / 2), ∀ t ∈ Icc 0 (2 * Real.pi),
      d z ≠ boundaryCurve T w g t := by
    intro _ z hz t ht
    have hs : (boundaryRadius T w : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ sphere (0 : ℂ) (boundaryRadius T w) := by
      rw [← ActualOriginalOpposingBoundaryCurve.circle_image hR]
      exact ⟨t, ht, rfl⟩
    have hy : (boundaryRadius T w : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ (OriginalExpandedDisk T w : Set ℂ) := by
      rw [hK]
      exact sphere_subset_closedBall hs
    exact hcollar z (collar_of_outside haε hz) ⟨_, hy⟩
  -- the wider closed outer band and the complement of the whole opposing disk
  let B : Set ℂ := closedBall (0 : ℂ) 1 ∩ {z | 1 - a ≤ ‖z‖}
  let O : Set (ieSet T (T.children 1 w).1) := (g '' (OriginalExpandedDisk T w : Set ℂ))ᶜ
  have hB : IsCompact B := (ProperSpace.isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hO : IsOpen O := hKc.isClosed.isOpen_compl
  have hdBO : MapsTo d B O := by
    rintro z ⟨hz1, hz2⟩ ⟨y, hy, hyz⟩
    exact hcollar z (collar_of_band haε hz2 (mem_closedBall_zero_iff.mp hz1)) ⟨y, hy⟩ hyz.symm
  obtain ⟨β, hβ, hrankβ, hintβ, htransβ, htripleβ, -, hrel, hdisj, hBO⟩ :=
    ActualFixedCurveCapAvoidance.fixedCurveCapAvoidanceTarget_holds (ieSet T (T.children 1 w).1) Unit
      (fun _ => boundaryCurve T w g) (fun _ => Icc 0 (2 * Real.pi)) d (fun _ => hγ) (fun _ => isCompact_Icc) hd
      (closedBall 0 1) (ball 0 (1 - a / 2)) ∅ B O (ProperSpace.isCompact_closedBall _ _) isOpen_ball isCompact_empty
      (empty_subset _) hrank hint htrans htriple (fun x hx => ((mem_empty_iff_false x).mp hx).elim) hfixed hB hO hdBO
  refine ⟨a, ha, haε, ha1, β, hβ, hrankβ, hintβ, htransβ, htripleβ, hrel, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzε, hzU⟩ := annulus_facts ha haε hz
    obtain ⟨-, C, -, hCU, hfar, -⟩ := hrel
    have heq : β z = d z := (hfar z (fun hC => hzU (hCU hC))).eq_of_nhds
    refine ⟨heq, fun y => ?_⟩
    rw [heq]
    exact hcollar z hzε y
  · intro z hz1 hz2 y hβy
    exact hBO ⟨mem_closedBall_zero_iff.mpr hz2, hz1⟩ ⟨y, y.2, hβy.symm⟩
  · have h := hdisj ()
    change Disjoint (β '' closedBall 0 1) (boundaryCurve T w g '' Icc 0 (2 * Real.pi)) at h
    rw [himg] at h
    exact h

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem opposingBoundaryAvoidingCap_exact : opposingBoundaryAvoidingCapTarget :=
  opposingBoundaryAvoidingCapExactRaw opposingBoundaryAvoidingCapTarget_holds

end Poincare4D.ActualOpposingBoundaryAvoidingCap
#print axioms Poincare4D.ActualOpposingBoundaryAvoidingCap.opposingBoundaryAvoidingCapTarget_holds
