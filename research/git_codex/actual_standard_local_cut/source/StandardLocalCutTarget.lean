import StrictCutTarget
import LocalSignedTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualStandardLocalCut
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualPlumbingCollisionClassification
open ActualRealizedPlumbingCut ActualLocalSignedQuotient DifferentialGeometry.Topology

/-- SAME original packet and prescribed source-cut radius. One actual radius,
realized SAME-H cut and one common radial map are OUTPUT, not successful inputs.
The signed transition equality remains an explicit geometric supplier premise. -/
def standardLocalCutTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (hS : IsCompact S)
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (σ : P.representatives → Bool),
    (∀ i, plumbingTransition (G.jets.left i).change (G.jets.right i).change =
      KinkyPlumbing.signedSwap (σ i)) →
    ∀ (a : ℝ) (ha : CutRadius G a) (rmax : ℝ), 0<rmax →
    ∃ r : ℝ, 0<r ∧ r<min rmax G.rho ∧ r/2<a ∧
      ∃ (_R : RealizedCut G a r ha) (ψ : ℂ ≃ₜ ℂ),
        ψ 0=0 ∧
        ψ '' closedBall 0 a = closedBall 0 GlobalSelfPlumbing.portRadius ∧
        ψ '' closedBall 0 (r/2) = closedBall 0 GlobalSelfPlumbing.normalRadius ∧
        (∀ z : ℂ, ψ (Complex.conjCLE z)=Complex.conjCLE (ψ z)) ∧
        (∀ z : ℂ, ‖z‖≤r/2 → ψ z=((1/8:ℝ)/(r/2)) • z) ∧
        Nonempty (∀ i : P.representatives, LocalSignedComparison G i a r ha (σ i) ψ)

#check @standardLocalCutTarget
#print axioms standardLocalCutTarget
end Poincare4D.ActualStandardLocalCut
