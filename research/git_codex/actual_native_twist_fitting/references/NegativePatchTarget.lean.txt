import NegativeLocalTarget
import PatchZeroDifferential
import PatchReadingSmooth
import PatchActualQuotient
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualNegativeLocalWinding
open ActualIntegerFramingObstruction ActualFramingCoordinateNaturality
open ActualBoundaryTwistStrip EndpointFlatTwistStrip
open ClosedBoundaryTwistPatch

def complexify (q : Plane) : ℂ := Complex.equivRealProdCLM.symm q
def patchSection (z : ℂ) : ℂ := complexify (sectionReading (z.re,z.im))
def center (τ : ℝ) : ℂ := (τ:ℂ)+(1/4:ℂ)*Complex.I
def smallParameter (τ r : ℝ) (z : Circle) : Plane := (τ+r*(z:ℂ).re,1/4+r*(z:ℂ).im)

/-- Literal SAME completePatch quotient section, actual local orientation, and small-circle index. -/
def negativePatchCircleTarget : Prop :=
  ∀ τ : ℝ, 1/4<τ → τ<3/4 → flatTime τ=1/4 → 0<deriv flatTime τ →
    Matrix.det (orientedMatrix (τ,1/4))=1 ∧
    (∀ q : Plane, ∀ ha : aCoeff q≠0,
      ClosedBoundaryTwistPatch.quotientEquiv q ha
        (Submodule.Quotient.mk ClosedBoundaryTwistPatch.e1)=sectionReading q) ∧
    ∃ ε : ℝ, 0<ε ∧ ∀ r : ℝ, 0<r → r<ε →
      (∀ z : Circle, smallParameter τ r z∈interior rectangle ∧ aCoeff (smallParameter τ r z)≠0) ∧
      ∃ c : C(Circle,Punctured),
        (∀ z : Circle, (c z).val=complexify (sectionReading (smallParameter τ r z))) ∧
        integerWinding c= -1
end Poincare4D.ActualNegativeLocalWinding
