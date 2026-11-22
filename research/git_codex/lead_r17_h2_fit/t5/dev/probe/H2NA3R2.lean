import H2NSlabRolesR2
import H2NChamberCollarsR2

/-! T3 — A3 gate roots on the adopted R2 layout `jointLayoutR2 O B X`:
closed `jointMarkSupplyR2` and `a3_on_jointR2` with zero extra hypotheses beyond `O`, `B`, `X`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Closed `JointMarkSupply` on the canonical R2 layout `jointLayoutR2 O B X`. -/
def jointMarkSupplyR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    JointMarkSupply (jointLayoutR2 O B X) :=
  jointMarkSupplyR2OfChambers O B X
    (fun i => Classical.choice (yChamber_collarData_exists O i))
    (fun i => Classical.choice (qChamber_collarData_exists O i))

/-- Full conclusion of `a3_from_jointMarkSupply` on the adopted R2 layout `jointLayoutR2 O B X`:
frozen `A3Target` with the two families of rounded inputs plus both seed-and-admissibility clauses. -/
theorem a3_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    ∃ (YR : ∀ i, RoundedInput ((jointLayoutR2 O B X).Yplus i))
      (QR : ∀ i, RoundedInput ((jointLayoutR2 O B X).Qplus i)),
      A3Target (jointLayoutR2 O B X) YR QR ∧
      (∀ i, Nonempty (AdmissibleInputR3 (YR i).boundaryData) ∧
        ∃ p, p ∈ interior ((jointLayoutR2 O B X).Yplus i).carrier \ closure (YR i).boundaryData.N) ∧
      (∀ i, Nonempty (AdmissibleInputR3 (QR i).boundaryData) ∧
        ∃ p, p ∈ interior ((jointLayoutR2 O B X).Qplus i).carrier \ closure (QR i).boundaryData.N) :=
  a3_from_jointMarkSupply (jointMarkSupplyR2 O B X)

end Poincare4D.H2N
