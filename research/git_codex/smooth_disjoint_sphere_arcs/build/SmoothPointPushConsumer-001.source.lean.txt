import SmoothFiniteObstaclePush

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.SmoothDisjointSphereArcs
open CleanSphereArcs

/-- Expanded raw CP1 consumer with an actual smooth diffeomorphism as output. -/
theorem actualSmoothPointPushConsumer (F : Set Plane) (hF : F.Finite)
    (p q : Plane) (hp : p∉F) (hq : q∉F) :
    ∃ h : Diffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane (⊤ : ℕ∞),
      EqOn h id F ∧ h p=q :=
  smoothPointMoveTarget_holds F hF p q hp hq

end Poincare4D.SmoothDisjointSphereArcs

#print axioms Poincare4D.SmoothDisjointSphereArcs.actualSmoothPointPushConsumer
