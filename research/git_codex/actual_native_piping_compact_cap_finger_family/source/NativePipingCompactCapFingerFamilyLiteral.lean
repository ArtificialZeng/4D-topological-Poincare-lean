import NativePipingCompactCapFingerFamilyTarget

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology Manifold
open scoped ContDiff Manifold

namespace Poincare4D.ActualNativePipingCompactCapFingerFamily
open ManifoldRelativeImmersion (JFour)
open CleanArcRealization (axis)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)
open CoreReembedding

theorem nativePipingCompactCapFingerFamilyTarget_literal : nativePipingCompactCapFingerFamilyTarget ↔ (
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (R : ℝ) (g : ℂ → X),
    let K := closedBall (0 : ℂ) R
    ContMDiff 𝓘(ℝ,ℂ) JFour ∞ g →
    (∀ x ∈ K, Injective (mfderiv 𝓘(ℝ,ℂ) JFour g x)) →
    (∀ x ∈ K, JFour.IsInteriorPoint (g x)) →
    ∀ (a b : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞),
    (0 : ℂ) ∈ a.target → (0 : ℂ) ∈ b.target →
    a.source ⊆ ball (0 : ℂ) R → b.source ⊆ ball (0 : ℂ) R →
    Disjoint a.source b.source →
    ∀ (D : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞),
    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ D.source) →
    K ∩ g ⁻¹' D.target ⊆ a.source ∪ b.source →
    (∀ x ∈ a.source, startAxis (a x) ∈ D.source ∧ g x = D (startAxis (a x))) →
    (∀ x ∈ b.source, exitAxis (b x) ∈ D.source ∧ g x = D (exitAxis (b x))) →
    ∃ (Rsrc r : ℝ) (hr : 0 < r) (Pmove : Set ℂ) (H : ℝ → ℂ → X),
      0 < Rsrc ∧ 4*r < Rsrc ∧ r < 1 ∧
      closedBall (0 : ℂ) Rsrc ⊆ a.target ∩ b.target ∧
      (∀ s ∈ Icc (0 : ℝ) (1+r^2), ∀ w : ℂ, ‖w‖ ≤ 4*r → ((s : ℂ),w) ∈ D.source) ∧
      Pmove = a.symm '' closedBall (0 : ℂ) (4*r) ∧ IsCompact Pmove ∧ Pmove ⊆ a.source ∧
      ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℂ)) JFour ∞ (fun q : ℝ × ℂ => H q.1 q.2) ∧
      H 0 = g ∧ (∀ t : ℝ, EqOn (H t) g Pmoveᶜ) ∧
      (∀ (t : ℝ) (x : ℂ), x ∈ K →
        Injective (mfderiv 𝓘(ℝ,ℂ) JFour (H t) x) ∧ JFour.IsInteriorPoint (H t x)) ∧
      (∀ (t : ℝ) (x : ℂ), x ∈ a.source →
        StraightArcCassonMove.move r hr t (a x) ∈ D.source ∧
        H t x = D (StraightArcCassonMove.move r hr t (a x))) ∧
      ∀ x ∈ K, ∀ y ∈ K, H 1 x = H 1 y ↔ g x = g y ∨
        (x ∈ a.source ∧ y ∈ b.source ∧
          ((a x = (r : ℂ) ∧ b y = (r : ℂ)*Complex.I) ∨
            (a x = (-r : ℂ) ∧ b y = (-r : ℂ)*Complex.I))) ∨
        (y ∈ a.source ∧ x ∈ b.source ∧
          ((a y = (r : ℂ) ∧ b x = (r : ℂ)*Complex.I) ∨
            (a y = (-r : ℂ) ∧ b x = (-r : ℂ)*Complex.I)))) := Iff.rfl

end Poincare4D.ActualNativePipingCompactCapFingerFamily

#print axioms Poincare4D.ActualNativePipingCompactCapFingerFamily.nativePipingCompactCapFingerFamilyTarget_literal
