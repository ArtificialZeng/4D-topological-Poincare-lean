import IntegerFrequencyFinal
import WholePatchReading

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Classical ContDiff

namespace Poincare4D.ActualIntegerFrequencyQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip
open ActualIntegerFrequencyTwistPatch

abbrev MultiQ (m : ℤ) (q : Plane) := Four ⧸ (fderiv ℝ (multiPatch m) q).range

def uColumn (m : ℤ) (q : Plane) : Four := fderiv ℝ (multiPatch m) q (1,0)
def vColumn (m : ℤ) (q : Plane) : Four := fderiv ℝ (multiPatch m) q (0,1)
def aCoeff (m : ℤ) (q : Plane) : ℝ := vColumn m q 1
def bCoeff (m : ℤ) (q : Plane) : ℝ := vColumn m q 2
def dCoeff (m : ℤ) (q : Plane) : ℝ := vColumn m q 3
def lengthV (m : ℤ) (q : Plane) : ℝ :=
  Real.sqrt (aCoeff m q ^ 2 + bCoeff m q ^ 2 + dCoeff m q ^ 2)

def shear (m : ℤ) (q : Plane) : Four →L[ℝ] Four :=
  ContinuousLinearMap.id ℝ Four -
    (ContinuousLinearMap.proj 0).smulRight (uColumn m q - ActualWholePatchQuotient.e0)
def unshear (m : ℤ) (q : Plane) : Four →L[ℝ] Four :=
  ContinuousLinearMap.id ℝ Four +
    (ContinuousLinearMap.proj 0).smulRight (uColumn m q - ActualWholePatchQuotient.e0)

def normalReflect (m : ℤ) (q : Plane) : Four →L[ℝ] Four :=
  ActualWholePatchQuotient.reflect (aCoeff m q) (bCoeff m q) (dCoeff m q) (lengthV m q)

/-- Literal old Householder formula with the TRUE new multiPatch derivative. -/
def multiReading (m : ℤ) (q : Plane) : Four →L[ℝ] ℂ :=
  ActualWholePatchQuotient.out.comp ((normalReflect m q).comp (shear m q))

def outLift : ℂ →L[ℝ] Four :=
  ContinuousLinearMap.pi ![0, -Complex.imCLM, Complex.reCLM, 0]

/-- An explicit real-linear right inverse, not a chosen surjectivity certificate. -/
def multiRightInverse (m : ℤ) (q : Plane) : ℂ →L[ℝ] Four :=
  (unshear m q).comp ((normalReflect m q).comp outLift)

def bottomLength (m : ℤ) (u : ℝ) : ℝ :=
  Real.sqrt (1 + Real.sin (angle_m m u) ^ 2 / 4)
def bottomDenominator (m : ℤ) (u : ℝ) : ℝ :=
  bottomLength m u * (bottomLength m u - Real.sin (angle_m m u) / 2)
def bottomReading (m : ℤ) (u : ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm
    (-Real.sin (angle_m m u) * Real.cos (angle_m m u) / bottomDenominator m u,
     -1 + Real.sin (angle_m m u) ^ 2 / bottomDenominator m u)

/-- CP1: explicit whole rectangle quotient coordinates of the actual new tangent plane. -/
def integerFrequencyQuotientTarget : Prop := ∀ m : ℤ,
  (∀ q ∈ ClosedBoundaryTwistPatch.rectangle,
    0 < lengthV m q ∧ 0 < lengthV m q + dCoeff m q ∧
    (multiReading m q).ker = (fderiv ℝ (multiPatch m) q).range ∧
    (multiReading m q).comp (multiRightInverse m q) = ContinuousLinearMap.id ℝ ℂ ∧
    ∃ E : MultiQ m q ≃L[ℝ] ℂ,
      ∀ w : Four, E (Submodule.Quotient.mk w) = multiReading m q w) ∧
  ContinuousOn (multiReading m) ClosedBoundaryTwistPatch.rectangle ∧
  ContinuousOn (multiRightInverse m) ClosedBoundaryTwistPatch.rectangle

/-- CP2: the actual e1 quotient class on ALL four edges, not a sheet-normal ellipse. -/
def integerFrequencyBoundaryTarget : Prop := ∀ m : ℤ,
  (∀ u : ℝ, 0 < bottomDenominator m u ∧
    multiReading m (u,0) ClosedBoundaryTwistPatch.e1 = bottomReading m u ∧
    bottomReading m u ≠ 0) ∧
  (∀ v ∈ Icc (0 : ℝ) 2,
    multiReading m (0,v) ClosedBoundaryTwistPatch.e1 = -Complex.I ∧
    multiReading m (1,v) ClosedBoundaryTwistPatch.e1 = -Complex.I) ∧
  (∀ u ∈ Icc (0 : ℝ) 1,
    multiReading m (u,2) ClosedBoundaryTwistPatch.e1 = -Complex.I) ∧
  (∀ q ∈ frontier ClosedBoundaryTwistPatch.rectangle,
    multiReading m q ClosedBoundaryTwistPatch.e1 ≠ 0)

/-- No winding, local degree, successful frame or surjectivity is a raw input. -/
def integerFrequencyFullQuotientTarget : Prop :=
  integerFrequencyQuotientTarget ∧ integerFrequencyBoundaryTarget

end Poincare4D.ActualIntegerFrequencyQuotient
