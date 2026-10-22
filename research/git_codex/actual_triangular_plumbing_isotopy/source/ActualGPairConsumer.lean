import SignedPlumbingConsumers
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Determinant

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
open Set Function
open scoped ContDiff
namespace Poincare4D.ActualTriangularPlumbingIsotopy
open ActualGlobalPlumbingCompatibility

open ManifoldRelativeImmersion ActualImmersionSelfPairs OriginalRawGenericWhitneyFilling
open scoped Manifold
theorem rawActualGPairSignedTransitionConsumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ)
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (i : P.representatives),
    ∃ L R : ℝ → (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ),
      (ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => L p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => (L p.1).symm p.2) ∧
      (∀ t, t ≤ 0 → L t = ((G.jets.left i).change).Lambda) ∧
      (∀ t, 1 ≤ t → L t = L 1) ∧
      (∀ t u, L t (u,0) = (u,0)) ∧
      (∀ u w, L 1 (u,w) = (u,reflection ((G.jets.left i).change) w)) ∧
      ∃ N : ℝ → ℂ ≃L[ℝ] ℂ,
        ContDiff ℝ ∞ (fun p : ℝ × ℂ => N p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ × ℂ => (N p.1).symm p.2) ∧
        (∀ t u w, L t (u,w) =
          (u + (1 - Real.smoothTransition t) • ((G.jets.left i).change).A w,N t w)) ∧
        (∀ t, t ≤ 0 → N t = ((G.jets.left i).change).B) ∧
        (∀ t, 1 ≤ t → N t = reflection ((G.jets.left i).change))) ∧
      (ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => R p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => (R p.1).symm p.2) ∧
      (∀ t, t ≤ 0 → R t = ((G.jets.right i).change).Lambda) ∧
      (∀ t, 1 ≤ t → R t = R 1) ∧
      (∀ t u, R t (u,0) = (u,0)) ∧
      (∀ u w, R 1 (u,w) = (u,reflection ((G.jets.right i).change) w)) ∧
      ∃ N : ℝ → ℂ ≃L[ℝ] ℂ,
        ContDiff ℝ ∞ (fun p : ℝ × ℂ => N p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ × ℂ => (N p.1).symm p.2) ∧
        (∀ t u w, R t (u,w) =
          (u + (1 - Real.smoothTransition t) • ((G.jets.right i).change).A w,N t w)) ∧
        (∀ t, t ≤ 0 → N t = ((G.jets.right i).change).B) ∧
        (∀ t, 1 ≤ t → N t = reflection ((G.jets.right i).change))) ∧
      ∃ T : ℝ → (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ),
        ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => T p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => (T p.1).symm p.2) ∧
        (∀ t p, T t p = (R t).symm ((L t p).swap)) ∧
        (∀ t, t ≤ 0 → T t = plumbingTransition ((G.jets.left i).change) ((G.jets.right i).change)) ∧
        (∀ t, 1 ≤ t → T t = T 1) ∧
        (∀ u w, T 1 (u,w) = (reflection ((G.jets.left i).change) w,reflection ((G.jets.right i).change) u)) := by
  intro X _ _ _ _ d S P G i
  exact signedPlumbingTransitionFinal (G.jets.left i).change (G.jets.right i).change

end Poincare4D.ActualTriangularPlumbingIsotopy
#print axioms Poincare4D.ActualTriangularPlumbingIsotopy.rawActualGPairSignedTransitionConsumer
