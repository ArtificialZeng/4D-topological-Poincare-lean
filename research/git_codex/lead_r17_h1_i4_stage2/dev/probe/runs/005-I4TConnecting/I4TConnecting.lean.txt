import I4TRouteEvidence
import I4CTriple

/-!
# LEAD-R17-H1-I4S2, T1: the obstruction to the interior residue, made exact

`G₀ = range (H₂(X, Fr X) → H₂(X, ∂⁻X))` equals the kernel of the triple connecting
map `∂ : H₂(X, ∂⁻X) → H₁(∂⁻X, Fr X)` (`range_frontier_eq_ker`, exactness of the triple
`(X, ∂⁻X, Fr X)`).  The R16 residue, on any tail meeting its hypotheses, forces `∂ = 0`
as soon as interior-killable classes lie in `ker ∂` (`controlled_step_forces_connecting_zero`);
contrapositively a single actual tail with `∂ ≠ 0` refutes it
(`not_controlled_step_of_connecting_ne_zero`).  The premise "interior kills lie in
`ker ∂`" is the geometric fact that an interior two-handle core is a disk with its whole
boundary on `Fr X`; it is NOT compiled here.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.H1.Handle.I4T
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The frontier of a tail, inside the tail. -/
def frontierIn (X : Set (W U)) : Set X := {x : X | x.val ∈ frontier X}

theorem frontierIn_subset_minusBoundary (n : ℕ) (X : Set (W U)) :
    frontierIn X ⊆ minusBoundary n X :=
  fun _ hx => Or.inl hx

/-- The triple connecting map `∂ : H₂(X, ∂⁻X) → H₁(∂⁻X, Fr X)`. -/
def minusConnecting (n : ℕ) (X : Set (W U)) :
    integralRelativeHomology (1 + 1) (minusBoundary n X) →ₗ[ℤ]
      integralRelativeHomology 1 (subOfSubset (frontierIn X) (minusBoundary n X)) :=
  integralTripleConnecting (frontierIn X) (minusBoundary n X)
    (frontierIn_subset_minusBoundary n X) 1

/-- `G₀ = ker ∂`: a class comes from `H₂(X, Fr X)` iff its connecting image vanishes. -/
theorem range_frontier_eq_ker (n : ℕ) (X : Set (W U)) :
    LinearMap.range (integralRelativeHomologyMap (1 + 1) (ContinuousMap.id X)
      (frontierIn_subset_minusBoundary n X)) = LinearMap.ker (minusConnecting n X) := by
  have hex := integralTriple_exact_right (frontierIn X) (minusBoundary n X)
    (frontierIn_subset_minusBoundary n X) 1
  ext y
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  exact (hex y).symm

/-- The residue forces `∂ = 0` on every tail meeting its hypotheses, given that
interior-killable classes lie in `ker ∂`. -/
theorem controlled_step_forces_connecting_zero (R : OriginalRealization U)
    (hStep : I4Stage2ControlledGeneratorStep R) {m n b₂ : ℕ} (hn : 0 < n)
    {X : Set (W U)} (N : NeatFrontier U X) (hX : IsClosed X)
    (hAbove : X ⊆ {x | R.inputs.level m < R.function x}) (hInv : InvUpTo 3 n X)
    (hMeet : ComponentsMeetFrontier U (minusSide n) X)
    (hFront : FrontierComponentsMeetSide U (minusSide n) X)
    (hState : Stage2BandState R m n b₂ X)
    (hNZ : ¬ Subsingleton (integralRelativeHomology 2 (minusBoundary n X)))
    {r : ℕ} (hGen : H2GenBound n r X)
    (hKill : ∀ g, InteriorKillable R m n b₂ X N g → minusConnecting n X g = 0) :
    minusConnecting n X = 0 :=
  LinearMap.ker_eq_top.mp (controlled_step_forces_top R hStep hn N hX hAbove hInv hMeet
    hFront hState hNZ hGen (LinearMap.ker (minusConnecting n X)) hKill)

/-- Equivalently every relative class comes from `H₂(X, Fr X)`. -/
theorem controlled_step_forces_frontier_surjective (R : OriginalRealization U)
    (hStep : I4Stage2ControlledGeneratorStep R) {m n b₂ : ℕ} (hn : 0 < n)
    {X : Set (W U)} (N : NeatFrontier U X) (hX : IsClosed X)
    (hAbove : X ⊆ {x | R.inputs.level m < R.function x}) (hInv : InvUpTo 3 n X)
    (hMeet : ComponentsMeetFrontier U (minusSide n) X)
    (hFront : FrontierComponentsMeetSide U (minusSide n) X)
    (hState : Stage2BandState R m n b₂ X)
    (hNZ : ¬ Subsingleton (integralRelativeHomology 2 (minusBoundary n X)))
    {r : ℕ} (hGen : H2GenBound n r X)
    (hKill : ∀ g, InteriorKillable R m n b₂ X N g → minusConnecting n X g = 0) :
    Surjective (integralRelativeHomologyMap (1 + 1) (ContinuousMap.id X)
      (frontierIn_subset_minusBoundary n X)) := by
  have h0 := controlled_step_forces_connecting_zero R hStep hn N hX hAbove hInv hMeet hFront
    hState hNZ hGen hKill
  intro y
  have hy : y ∈ LinearMap.ker (minusConnecting n X) := by
    rw [LinearMap.mem_ker, h0, LinearMap.zero_apply]
  rw [← range_frontier_eq_ker] at hy
  exact hy

/-- Refutation schema: ONE actual tail meeting the hypotheses with `∂ ≠ 0`, on which
interior kills lie in `ker ∂`, refutes the R16 residue. -/
theorem not_controlled_step_of_connecting_ne_zero (R : OriginalRealization U)
    {m n b₂ : ℕ} (hn : 0 < n)
    {X : Set (W U)} (N : NeatFrontier U X) (hX : IsClosed X)
    (hAbove : X ⊆ {x | R.inputs.level m < R.function x}) (hInv : InvUpTo 3 n X)
    (hMeet : ComponentsMeetFrontier U (minusSide n) X)
    (hFront : FrontierComponentsMeetSide U (minusSide n) X)
    (hState : Stage2BandState R m n b₂ X)
    (hNZ : ¬ Subsingleton (integralRelativeHomology 2 (minusBoundary n X)))
    {r : ℕ} (hGen : H2GenBound n r X)
    (hKill : ∀ g, InteriorKillable R m n b₂ X N g → minusConnecting n X g = 0)
    (hne : minusConnecting n X ≠ 0) : ¬ I4Stage2ControlledGeneratorStep R := fun hStep =>
  hne (controlled_step_forces_connecting_zero R hStep hn N hX hAbove hInv hMeet hFront
    hState hNZ hGen hKill)

end Poincare4D.H1.Handle.I4T
