import HalfCollarAlgebra
import HalfCollar
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNegativeCornerBlowup
open Set Function
open scoped ContDiff
open ThreeStageSmoothAtlas

/-- Outer fixed-phase or inner rotating-phase branch, at the left or right
original negative local-arc corner. This labels the original geometry. -/
def phaseSigma (inner right : Bool) (R A : ℝ) : ℝ × ℝ :=
  if inner then (0, if right then 3*Real.pi/2-R*Real.cos A else Real.pi/2+R*Real.cos A)
  else (if right then -R*Real.cos A else R*Real.cos A,
    if right then 3*Real.pi/2 else Real.pi/2)

def blowupU (inner right : Bool) (R A : ℝ) : ℝ :=
  let u := if inner then
    2*R*Real.cos A-Real.pi-R+Real.sqrt (Real.pi^2-2*Real.pi*R*Real.cos A+R^2)
  else Real.sqrt (Real.pi^2+2*Real.pi*R*Real.cos A+R^2)-R-Real.pi
  if right then -u else u

def blowupBase (inner right : Bool) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((phaseSigma inner right x.1 x.2).2-(phaseSigma inner right x.1 x.2).1-
     blowupU inner right x.1 x.2/2, blowupU inner right x.1 x.2)

/-- Both corner charts equal the literal original regularized collar base
inverse, including R=0. No supplied inverse/equality or smoothness premise. -/
def negativeBlowupTarget : Prop :=
  (∀ (inner right : Bool) (R A : ℝ), 0≤R →
    collarBaseInv true (R*Real.sin A) (phaseSigma inner right R A) =
      blowupBase inner right (R,A)) ∧
  (∀ (inner right : Bool) (x : ℝ × ℝ), |x.1|<Real.pi/2 →
    ContDiffAt ℝ ∞ (blowupBase inner right) x) ∧
  (∀ (inner right : Bool) (R A : ℝ), 0≤R →
    collarBase true (R*Real.sin A) (blowupBase inner right (R,A)) =
      phaseSigma inner right R A) ∧
  (∀ inner right A, blowupBase inner right (0,A)=
    (if right then 3*Real.pi/2 else Real.pi/2,0))
end Poincare4D.ActualNegativeCornerBlowup
#print axioms Poincare4D.ActualNegativeCornerBlowup.negativeBlowupTarget
