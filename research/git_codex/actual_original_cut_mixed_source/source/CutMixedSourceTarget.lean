import OriginalCutOpposingSelfForget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalCutMixedSource
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs

/-- Actually shrink and RETYPE the old right source to C, keeping native normal
form and a genuine old subcell. Entire right closed foot lies in interior C;
whole-S/C recognition is freshly proved, never relabeled from old K. -/
def cutMixedRightTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : ℂ → X), ContMDiff IPlane JFour ∞ f → ContMDiff IPlane JFour ∞ g →
    ∀ (S K C : Set ℂ), IsCompact K → C⊆K → ∀ (x y : ℂ) (q : X)
      (P : IsolatedMixedPlumbing f g S K x y q), g y=q → y∈interior C →
    ∃ Pc : IsolatedMixedPlumbing f g S C x y q,
      Pc.plumbing.normalForm=P.plumbing.normalForm ∧ Pc.plumbing.radius<P.plumbing.radius ∧
      Pc.neighborhood⊆P.neighborhood∩(g '' (K\interior C))ᶜ ∧ mixedCell Pc⊆mixedCell P ∧
      closedBall y Pc.plumbing.radius⊆interior C ∧ Nonempty (ClosedMixedPairRecognition Pc)

/-- Finite SAME-source family can be shrunk into an actual caller open set.
No successful confined family is input; all charts remain same and radii shrink. -/
def finiteMixedConfinementTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : ℂ → X), ContMDiff IPlane JFour ∞ f → ContMDiff IPlane JFour ∞ g →
    ∀ (S K : Set ℂ) (Q : FiniteMixedPlumbingFamily f g S K) (A : Set X),
      IsOpen A → (∀ p : MixedPairs f g S K, f p.val.1∈A) →
    ∃ Q' : FiniteMixedPlumbingFamily f g S K,
      ∀ p : MixedPairs f g S K,
        (Q'.localData p).plumbing.normalForm=(Q.localData p).plumbing.normalForm ∧
        (Q'.localData p).plumbing.radius<(Q.localData p).plumbing.radius ∧
        (Q'.localData p).neighborhood⊆(Q.localData p).neighborhood∩A ∧
        mixedCell (Q'.localData p)⊆mixedCell (Q.localData p)

end Poincare4D.ActualOriginalCutMixedSource
#print axioms Poincare4D.ActualOriginalCutMixedSource.cutMixedRightTarget
#print axioms Poincare4D.ActualOriginalCutMixedSource.finiteMixedConfinementTarget
