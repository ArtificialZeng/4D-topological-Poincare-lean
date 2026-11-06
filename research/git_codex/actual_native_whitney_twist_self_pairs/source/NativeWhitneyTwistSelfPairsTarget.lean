import NativeWhitneySignedBoundaryProtectedRoomTarget
import NativeWhitneyGlobalIntegerTwistTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistSelfPairs
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneyMiddleEdgeRooms (sphereDoubleImages)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel lowerTwistBaseline)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistDiskRoom lowerTwistOriginalSource)
open ActualNativeWhitneyGlobalIntegerTwist
  (GlobalIntegerTwistData lowerTwistActualDisk lowerTwistActualDomain)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualImmersionSelfPairs (selfPairs NativeSelfTransverse ActualPairInvolution doublePointImages)
open ActualFiniteTripleExclusion (selfTriples)
open OriginalRawGenericWhitneyFilling (IsolatedDoublePointPacket)

/-- The same actual fitted replacement retains exactly the original self-pairs
and has a genuine isolated double-point packet on that exact new map. -/
def nativeWhitneyTwistSelfPairsTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (ε r δ : ℝ) (V : Set X) (m : ℤ),
    (∀ t ∈ ball (1/2 : ℝ) ε, ∀ s ∈ ball (0 : ℝ) ε,
      Ψ.symm (D.β (lowerTwistOriginalSource (t,s))) = lowerTwistBaseline t s) →
    Disjoint V (D.β '' (complexLens \ lowerTwistDiskRoom ε)) →
    GlobalIntegerTwistData D.β Ψ r V (range S)
      (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S) δ m →
    let β' := lowerTwistActualDisk D.β Ψ δ m
    selfPairs β' complexLens = selfPairs D.β complexLens ∧
    (∀ p ∈ selfPairs D.β complexLens,
      p.1 ∉ lowerTwistActualDomain δ ∧ p.2 ∉ lowerTwistActualDomain δ ∧
      β' =ᶠ[𝓝 p.1] D.β ∧ β' =ᶠ[𝓝 p.2] D.β) ∧
    NativeSelfTransverse β' complexLens ∧ selfTriples β' complexLens = ∅ ∧
    (selfPairs β' complexLens).Finite ∧ ActualPairInvolution β' complexLens ∧
    doublePointImages β' complexLens = doublePointImages D.β complexLens ∧
    (doublePointImages β' complexLens).Finite ∧
    ∃ P : IsolatedDoublePointPacket β' complexLens,
      ∀ p : P.representatives, p.val.val.1 ∈ interior complexLens ∧
        p.val.val.2 ∈ interior complexLens

end Poincare4D.ActualNativeWhitneyTwistSelfPairs
#print axioms Poincare4D.ActualNativeWhitneyTwistSelfPairs.nativeWhitneyTwistSelfPairsTarget
