import H1Assembly
import ActualFullLevelSmoothStructure

/-!
# H1: reduction of `neatPieceTarget` to a frontier identity (PROVED reduction)

The accepted regular-level-with-boundary supplier
`ActualRegularMiddleLevelSmooth.exists_actual_full_level_smooth_structure` has exactly
the three regularity hypotheses of `NeatFrontier`. What remains OPEN is only
`neatLevelTarget`: the frontier of `{c ≤ ρ}` is the whole level `{ρ = c}`.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- OPEN leaf (no Freedman content): a three-stratum regular value is not a local
minimum value, so the frontier of the superlevel set is the full level. -/
def neatLevelTarget (U : Opens P) : Prop :=
  ∀ (A : Set (W U)) (N : NeatFrontier U A), frontier A = {x | N.ρ x = N.c}

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The easy inclusion, by continuity alone. -/
theorem NeatFrontier.frontier_subset {A : Set (W U)} (N : NeatFrontier U A) :
    frontier A ⊆ {x | N.ρ x = N.c} := by
  have hcont : Continuous N.ρ := N.smooth.continuous
  intro x hx
  rw [frontier_eq_closure_inter_closure] at hx
  have hA : ∀ y, y ∈ A ↔ N.c ≤ N.ρ y := fun y => Set.ext_iff.mp N.eq y
  have h1 : x ∈ {y : W U | N.c ≤ N.ρ y} :=
    closure_minimal (fun y hy => (hA y).mp hy) (isClosed_le continuous_const hcont) hx.1
  have h2 : x ∈ {y : W U | N.ρ y ≤ N.c} :=
    closure_minimal (s := Aᶜ) (fun y (hy : y ∉ A) => le_of_lt (not_le.mp fun hc => hy ((hA y).mpr hc)))
      (isClosed_le hcont continuous_const) hx.2
  exact le_antisymm h2 h1

omit [T2Space P] in
theorem neatPieceTarget_of_level (h : neatLevelTarget U) : neatPieceTarget U := by
  intro A N
  obtain ⟨cs,hM,hS,-⟩ :=
    ActualRegularMiddleLevelSmooth.exists_actual_full_level_smooth_structure U N.ρ N.smooth N.c
      (fun w _ => N.regular w.val w.property) N.bottom_regular N.top_regular
  rw [h A N]
  exact ⟨⟨cs,hM,hS⟩⟩

/-- ASSEMBLY REDUCTION, second form: five improvements and the frontier identity. -/
theorem h1Target_of_leaves (R : OriginalRealization U)
    (h : ∀ k, k < 5 → improveTarget R k) (hN : neatLevelTarget U) : H1Target R :=
  h1Target_of_subtargets R h (neatPieceTarget_of_level hN)

end Poincare4D.H1
