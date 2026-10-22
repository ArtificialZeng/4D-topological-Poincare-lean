import NormalQuotientAlgebra

noncomputable section
set_option autoImplicit false
open Set Function
namespace Poincare4D.ActualNormalTransition
open ActualMorseSphereNormalFraming
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def swapSplitting (E : (ℂ × ℂ) ≃L[ℝ] V) : (ℂ × ℂ) ≃L[ℝ] V :=
  (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).trans E

def normalCoordinate (E : (ℂ × ℂ) ≃L[ℝ] V) : V →L[ℝ] ℂ :=
  normalProjection (swapSplitting E)

def normalColumn (E : (ℂ × ℂ) ≃L[ℝ] V) : ℂ →L[ℝ] V :=
  normalPart (swapSplitting E)

/-- Literal change from E-normal coordinates to F-normal coordinates. -/
def normalChange (E F : (ℂ × ℂ) ≃L[ℝ] V) : ℂ →L[ℝ] ℂ :=
  (normalCoordinate F).comp (normalColumn E)

/-- The same ACTUAL tangent derivative, rather than independently chosen
abstract quotient spaces, determines the normal transition cocycle. -/
def normalTransitionTarget : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℂ →L[ℝ] V) (E F G : (ℂ × ℂ) ≃L[ℝ] V)
    (_hE : ∀ u, E (u,0)=A u) (_hF : ∀ u, F (u,0)=A u) (_hG : ∀ u, G (u,0)=A u),
    (∃ C : ℂ ≃L[ℝ] ℂ, C.toContinuousLinearMap=normalChange E F) ∧
    (∀ z, normalCoordinate F z=normalChange E F (normalCoordinate E z)) ∧
    normalChange E E=ContinuousLinearMap.id ℝ ℂ ∧
    (normalChange F G).comp (normalChange E F)=normalChange E G ∧
    (normalCoordinate E).ker=A.range

end Poincare4D.ActualNormalTransition
