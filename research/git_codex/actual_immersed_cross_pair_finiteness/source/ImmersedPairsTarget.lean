import ActualSelfPairsFinal
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualImmersedCrossPairFiniteness
open Set Function Metric Filter Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour)
/-- A finite list of cap source hits becomes the ACTUAL finite set of BOTH
source coordinates, using the opposing map's genuine compact-source immersion.
No self-transversality or target/source global injectivity is assumed. -/
def compactImmersedCrossPairsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (g : ℂ → X), ContMDiff IPlane JFour ∞ g →
    ∀ (K : Set ℂ), IsCompact K →
    (∀ z∈K, Injective (mfderiv IPlane JFour g z)) →
    (∀ z∈K, JFour.IsInteriorPoint (g z)) →
    (∀ x : X, {z : ℂ | z∈K ∧ g z=x}.Finite) ∧
    ∀ (Y : Type) (f : Y→X) (A : Set Y),
      {y : Y | y∈A ∧ f y∈g '' K}.Finite →
      {p : Y × ℂ | p.1∈A ∧ p.2∈K ∧ f p.1=g p.2}.Finite
end Poincare4D.ActualImmersedCrossPairFiniteness
#print axioms Poincare4D.ActualImmersedCrossPairFiniteness.compactImmersedCrossPairsTarget
