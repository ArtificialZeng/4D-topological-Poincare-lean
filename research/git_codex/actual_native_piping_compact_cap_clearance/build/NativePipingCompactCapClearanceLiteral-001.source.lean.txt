import NativePipingCompactCapClearanceTarget

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology Manifold
open scoped ContDiff Manifold

namespace Poincare4D.ActualNativePipingCompactCapClearance
open ManifoldRelativeImmersion (JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open CleanArcRealization (axis)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)
open CoreReembedding

theorem nativePipingCompactCapClearanceTarget_literal : nativePipingCompactCapClearanceTarget ↔ (
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (R : ℝ) (g : ℂ → X),
    ContMDiff 𝓘(ℝ,ℂ) JFour ∞ g →
    (∀ x ∈ closedBall (0 : ℂ) R, Injective (mfderiv 𝓘(ℝ,ℂ) JFour g x)) →
    (∀ x ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g x)) →
    ∀ (a b : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞),
    (0 : ℂ) ∈ a.target → (0 : ℂ) ∈ b.target →
    a.source ⊆ ball (0 : ℂ) R → b.source ⊆ ball (0 : ℂ) R →
    Disjoint a.source b.source →
    ∀ (D : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞),
    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ D.source) →
    closedBall (0 : ℂ) R ∩ g ⁻¹' D.target ⊆ a.source ∪ b.source →
    (∀ x ∈ a.source, startAxis (a x) ∈ D.source ∧ g x = D (startAxis (a x))) →
    (∀ x ∈ b.source, exitAxis (b x) ∈ D.source ∧ g x = D (exitAxis (b x))) →
    ∀ (β : ℂ → X) (p y : ℂ) (Q : Set X),
    (∀ z ∈ complexLens, β z ∈ D.target →
      ∃ v : ℂ, (v,0) ∈ D.source ∧ v.re ≤ 1 ∧ β z = D (v,0)) →
    p ∈ interior complexLens → y ∈ a.source ∩ closedBall (0 : ℂ) R → β p = g y →
    (∀ z ∈ interior complexLens, ∀ x ∈ a.source ∩ closedBall (0 : ℂ) R,
      β z = g x → z = p ∧ x = y) →
    D.target ⊆ Qᶜ →
    ∃ (Rsrc r : ℝ) (hr : 0 < r) (Pmove : Set ℂ) (H : ℝ → ℂ → X),
      0 < Rsrc ∧ 4*r < Rsrc ∧ r < 1 ∧
      closedBall (0 : ℂ) Rsrc ⊆ a.target ∩ b.target ∧
      (∀ s ∈ Icc (0 : ℝ) (1+r^2), ∀ w : ℂ, ‖w‖ ≤ 4*r → ((s : ℂ),w) ∈ D.source) ∧
      Pmove = a.symm '' closedBall (0 : ℂ) (4*r) ∧ IsCompact Pmove ∧ Pmove ⊆ a.source ∧
      ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℂ)) JFour ∞ (fun q : ℝ × ℂ => H q.1 q.2) ∧
      H 0 = g ∧ (∀ t : ℝ, EqOn (H t) g Pmoveᶜ) ∧
      (∀ (t : ℝ) (x : ℂ), x ∈ closedBall (0 : ℂ) R →
        Injective (mfderiv 𝓘(ℝ,ℂ) JFour (H t) x) ∧ JFour.IsInteriorPoint (H t x)) ∧
      (∀ (t : ℝ) (x : ℂ), x ∈ a.source →
        StraightArcCassonMove.move r hr t (a x) ∈ D.source ∧
        H t x = D (StraightArcCassonMove.move r hr t (a x))) ∧
      (∀ x ∈ closedBall (0 : ℂ) R, ∀ x' ∈ closedBall (0 : ℂ) R, H 1 x = H 1 x' ↔ g x = g x' ∨
        (x ∈ a.source ∧ x' ∈ b.source ∧
          ((a x = (r : ℂ) ∧ b x' = (r : ℂ)*Complex.I) ∨
            (a x = (-r : ℂ) ∧ b x' = (-r : ℂ)*Complex.I))) ∨
        (x' ∈ a.source ∧ x ∈ b.source ∧
          ((a x' = (r : ℂ) ∧ b x = (r : ℂ)*Complex.I) ∨
            (a x' = (-r : ℂ) ∧ b x = (-r : ℂ)*Complex.I)))) ∧
      (∀ x ∈ closedBall (0 : ℂ) R, ∀ z ∈ complexLens, H 1 x = β z ↔ x ∉ a.source ∧ g x = β z) ∧
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ closedBall (0 : ℂ) R ∧ β q.1 = H 1 q.2} =
        {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ closedBall (0 : ℂ) R ∧ β q.1 = g q.2} \ {(p,y)} ∧
      ∀ t : ℝ, Disjoint ((H t) '' Pmove) Q ∧
        closedBall (0 : ℂ) R ∩ (H t) ⁻¹' Q = closedBall (0 : ℂ) R ∩ g ⁻¹' Q ∧
        ((H t) '' closedBall (0 : ℂ) R) ∩ Q = (g '' closedBall (0 : ℂ) R) ∩ Q) := Iff.rfl

end Poincare4D.ActualNativePipingCompactCapClearance

#print axioms Poincare4D.ActualNativePipingCompactCapClearance.nativePipingCompactCapClearanceTarget_literal
