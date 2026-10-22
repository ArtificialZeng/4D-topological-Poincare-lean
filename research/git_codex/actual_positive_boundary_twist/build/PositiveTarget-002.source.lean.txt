import ClosedPatchFinal
import NegativePatchSelected
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualPositiveBoundaryTwist
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFramingObstruction ActualFramingCoordinateNaturality ActualNegativeLocalWinding

def T : Four →L[ℝ] Four := ContinuousLinearMap.pi fun i =>
  if i=1 then -ContinuousLinearMap.proj i else ContinuousLinearMap.proj i

def C : Plane →L[ℝ] Plane :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
def J : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
def Fplus (q : Plane) : Four := T (completePatch q)
def sheetReadingPlus (q : Plane) : Plane := (Fplus q 2,Fplus q 3)
abbrev Qplus (q : Plane) := Four ⧸ (fderiv ℝ Fplus q).range
def readingPlus (q : Plane) : Four →L[ℝ] Plane := C.comp ((ClosedBoundaryTwistPatch.reading q).comp T)
def sectionReadingPlus (q : Plane) : Plane := J (sectionReading q)
def orientedMatrixPlus (q : Plane) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.transpose ![T (uColumn q),T (vColumn q),-ClosedBoundaryTwistPatch.e2,ClosedBoundaryTwistPatch.e3]

def positiveGeometryAt (τ : ℝ) : Prop :=
  ContDiff ℝ ∞ Fplus ∧
  (∀ q, Injective (fderiv ℝ Fplus q)) ∧
  InjOn Fplus {q | 0≤q.2} ∧
  EqOn Fplus straightBaseline {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2} ∧
  (∀ q, 0≤q.2 → Fplus q≠straightBaseline q → q∈supportContainer) ∧
  (∀ u, Fplus (u,0)=![u,0,0,0]) ∧
  (∀ u a, fderiv ℝ Fplus (u,0) (a,0)=![a,0,0,0]) ∧
  (∀ u, fderiv ℝ Fplus (u,0) (0,1)=
    ![0,-Real.sin (angle u),Real.cos (angle u),-Real.sin (angle u)/2]) ∧
  (∀ u v, 0≤u → u≤1 → 0≤v → v≤2 →
    (Fplus (u,v)∈sheet ↔ v=0 ∨ (u=τ ∧ v=1/2))) ∧
  Fplus (τ,1/2)=![τ,-1/2,0,0] ∧
  (∀ a b, fderiv ℝ sheetReadingPlus (τ,1/2) (a,b)=
    (-Real.pi*deriv flatTime τ*a,Real.pi*deriv flatTime τ*a/2+b/2)) ∧
  Bijective (fderiv ℝ sheetReadingPlus (τ,1/2))

def positiveNormalAt (τ : ℝ) : Prop :=
  (∀ q, ∃ E : ClosedBoundaryTwistPatch.Q q ≃ₗ[ℝ] Qplus q,
    ∀ w, E (Submodule.Quotient.mk w)=Submodule.Quotient.mk (T w)) ∧
  (∀ u v, 0≤u → u≤1 → 0≤v → v≤2 →
    ((Submodule.Quotient.mk ClosedBoundaryTwistPatch.e1 : Qplus (u,v))=0 ↔ u=τ ∧ v=1/4)) ∧
  (∀ q, aCoeff q≠0 →
    (readingPlus q).ker=(fderiv ℝ Fplus q).range ∧ Surjective (readingPlus q) ∧
    ∃ E : Qplus q ≃L[ℝ] Plane,
      (∀ w, E (Submodule.Quotient.mk w)=readingPlus q w) ∧
      E (Submodule.Quotient.mk (-ClosedBoundaryTwistPatch.e2))=(1,0) ∧
      E (Submodule.Quotient.mk ClosedBoundaryTwistPatch.e3)=(0,1) ∧
      E (Submodule.Quotient.mk ClosedBoundaryTwistPatch.e1)=sectionReadingPlus q) ∧
  IsOpen {q | aCoeff q≠0} ∧
  ContDiffOn ℝ ∞ (fun z : Plane × Four => readingPlus z.1 z.2) {z | aCoeff z.1≠0} ∧
  sectionReadingPlus (τ,1/4)=0 ∧
  (∀ A B, fderiv ℝ sectionReadingPlus (τ,1/4) (A,B)=
    (2*Real.pi*deriv flatTime τ*A,Real.pi*deriv flatTime τ*A+2*B)) ∧
  Bijective (fderiv ℝ sectionReadingPlus (τ,1/4)) ∧
  Matrix.det (orientedMatrixPlus (τ,1/4))=1 ∧
  Matrix.det (!![2*Real.pi*deriv flatTime τ,0;Real.pi*deriv flatTime τ,2]) =
    4*Real.pi*deriv flatTime τ ∧ 0<4*Real.pi*deriv flatTime τ

def positiveCircleAt (τ : ℝ) : Prop :=
  ∃ ε : ℝ, 0<ε ∧ ∀ r : ℝ, 0<r → r<ε →
    (∀ z : Circle, smallParameter τ r z∈interior rectangle ∧ aCoeff (smallParameter τ r z)≠0) ∧
    ∃ c : C(Circle,Punctured),
      (∀ z : Circle, (c z).val=complexify (readingPlus (smallParameter τ r z) ClosedBoundaryTwistPatch.e1)) ∧
      integerWinding c=1

def positiveBoundaryTwistTarget : Prop :=
  (∀ w, T (T w)=w) ∧ (∀ w, T w∈sheet ↔ w∈sheet) ∧
  (∀ q, T (straightBaseline q)=straightBaseline q) ∧
  ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
    positiveGeometryAt τ ∧ positiveNormalAt τ ∧ positiveCircleAt τ
end Poincare4D.ActualPositiveBoundaryTwist
