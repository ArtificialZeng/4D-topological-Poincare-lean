import NegativeBlowupMain
import C3NegPieceCover
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNegativeCornerBlowup
open ThreeStageSmoothAtlas BoundaryPeriodicLocal
open scoped ContDiff

def radiusClamp : ℝ → ℝ := ActualC3NegativePieceCover.clamp 0 (Real.pi/8) (Real.pi/4)
  (by positivity) (by linarith [Real.pi_pos])

def rawBlowupPoint (inner right : Bool) (R A : ℝ) : ℂ × ℂ :=
  let b := blowupBase inner right (R,A)
  (⟨(b.1-leftParameter true)/(rightParameter true-leftParameter true)/2,-R*Real.sin A⟩,
   ⟨b.2,0⟩)

def blowupPlane (inner right : Bool) (z : ℂ) : ℂ × ℂ :=
  rawBlowupPoint inner right (radiusClamp z.re) z.im

/-- Global smooth source planes agreeing with actual inverse coordinates on a
compact radius interval. Literal original crossParent realization is retained. -/
def negativeBlowupPlaneTarget : Prop :=
  (∀ inner right, ContDiff ℝ ∞ (blowupPlane inner right)) ∧
  (∀ (inner right : Bool) (R A : ℝ), 0≤R → R≤Real.pi/8 →
    blowupPlane inner right (⟨R,A⟩:ℂ)=rawBlowupPoint inner right R A ∧
    crossParent true (blowupPlane inner right (⟨R,A⟩:ℂ))=
      (collarRadius1 (R*Real.sin A) (phaseSigma inner right R A).1 •
        (Circle.exp (phaseSigma inner right R A).2:ℂ),
       collarRadius2 (R*Real.sin A) (phaseSigma inner right R A).1 •
        (Circle.exp (phaseSigma inner right R A).2:ℂ))) ∧
  (∀ inner right A, blowupPlane inner right (⟨0,A⟩:ℂ)=
    (⟨((if right then 3*Real.pi/2 else Real.pi/2)-leftParameter true)/
       (rightParameter true-leftParameter true)/2,0⟩,0)) ∧
  (∀ (k d : ℝ), 0≤k → 0≤d →
    ∃ R A:ℝ,0≤R ∧ A∈Set.Icc 0 (Real.pi/2) ∧ k=R*Real.cos A ∧ d=R*Real.sin A ∧
      R=Real.sqrt (k^2+d^2) ∧ R≤k+d)
end Poincare4D.ActualNegativeCornerBlowup
#print axioms Poincare4D.ActualNegativeCornerBlowup.negativeBlowupPlaneTarget
