import FlatScalar

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ClosedBoundaryTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip

def cutoff (v : ℝ) : ℝ := 1 - Real.smoothTransition (2*v-1)
def amplitude (v : ℝ) : ℝ := v * cutoff v
def straightBaseline (q : Plane) : Four := ![q.1,0,q.2,0]
def completePatch (q : Plane) : Four :=
  let s := Real.sin (angle q.1)
  let c := Real.cos (angle q.1)
  let p := amplitude q.2
  ![q.1,p*s,q.2+p*(c-1),-p*s/2+q.2*p*(1-c)]
def sheetReading (q : Plane) : Plane := ((completePatch q) 2,(completePatch q) 3)
def rectangle : Set Plane := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 2
def supportContainer : Set Plane := Icc (1/4:ℝ) (3/4) ×ˢ Icc (0:ℝ) 1

def completePatchGeometryTarget : Prop :=
  ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
    ContDiff ℝ ∞ completePatch ∧
    (∀ q, Injective (fderiv ℝ completePatch q)) ∧
    InjOn completePatch {q | 0≤q.2} ∧
    EqOn completePatch straightBaseline {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2} ∧
    (∀ q, 0≤q.2 → completePatch q≠straightBaseline q → q∈supportContainer) ∧
    (∀ u, completePatch (u,0)=![u,0,0,0]) ∧
    (∀ u a, fderiv ℝ completePatch (u,0) (a,0)=![a,0,0,0]) ∧
    (∀ u, fderiv ℝ completePatch (u,0) (0,1)=
      ![0,Real.sin (angle u),Real.cos (angle u),-Real.sin (angle u)/2]) ∧
    (∀ u v, 0≤u → u≤1 → 0≤v → v≤2 →
      (completePatch (u,v)∈sheet ↔ v=0 ∨ (u=τ ∧ v=1/2))) ∧
    completePatch (τ,1/2)=![τ,1/2,0,0] ∧
    (∀ a b, fderiv ℝ sheetReading (τ,1/2) (a,b)=
      (-Real.pi*deriv flatTime τ*a,Real.pi*deriv flatTime τ*a/2+b/2)) ∧
    Bijective (fderiv ℝ sheetReading (τ,1/2))

abbrev Q (q : Plane) := Four ⧸ (fderiv ℝ completePatch q).range
def e1 : Four := ![0,1,0,0]
def e2 : Four := ![0,0,1,0]
def e3 : Four := ![0,0,0,1]
def uColumn (q : Plane) : Four := fderiv ℝ completePatch q (1,0)
def vColumn (q : Plane) : Four := fderiv ℝ completePatch q (0,1)
def aCoeff (q : Plane) : ℝ := vColumn q 1
def bCoeff (q : Plane) : ℝ := vColumn q 2
def dCoeff (q : Plane) : ℝ := vColumn q 3
def reading (q : Plane) : Four →L[ℝ] Plane :=
  let W (i : Fin 4) : Four →L[ℝ] ℝ :=
    ContinuousLinearMap.proj i - (uColumn q i) • ContinuousLinearMap.proj 0
  (W 2 - (bCoeff q/aCoeff q) • W 1).prod
    (W 3 - (dCoeff q/aCoeff q) • W 1)
def sectionReading (q : Plane) : Plane := (-bCoeff q/aCoeff q,-dCoeff q/aCoeff q)
def orientedMatrix (q : Plane) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.transpose ![uColumn q,vColumn q,e2,e3]

def actualNormalZeroTarget : Prop :=
  ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
    (∀ u v, 0≤u → u≤1 → 0≤v → v≤2 →
      ((Submodule.Quotient.mk e1 : Q (u,v))=0 ↔ u=τ ∧ v=1/4)) ∧
    (∀ q, aCoeff q≠0 →
      (reading q).ker=(fderiv ℝ completePatch q).range ∧ Surjective (reading q) ∧
      ∃ E : Q q ≃L[ℝ] Plane,
        (∀ w, E (Submodule.Quotient.mk w)=reading q w) ∧
        E (Submodule.Quotient.mk e2)=(1,0) ∧
        E (Submodule.Quotient.mk e3)=(0,1) ∧
        E (Submodule.Quotient.mk e1)=sectionReading q) ∧
    IsOpen {q | aCoeff q≠0} ∧
    ContDiffOn ℝ ∞ (fun z : Plane × Four => reading z.1 z.2) {z | aCoeff z.1≠0} ∧
    sectionReading (τ,1/4)=0 ∧
    (∀ A B, fderiv ℝ sectionReading (τ,1/4) (A,B)=
      (2*Real.pi*deriv flatTime τ*A,-Real.pi*deriv flatTime τ*A-2*B)) ∧
    Bijective (fderiv ℝ sectionReading (τ,1/4)) ∧
    Matrix.det (orientedMatrix (τ,1/4))=1 ∧
    Matrix.det (!![2*Real.pi*deriv flatTime τ,0;
      -Real.pi*deriv flatTime τ,-2]) = -4*Real.pi*deriv flatTime τ ∧
    -4*Real.pi*deriv flatTime τ<0
end Poincare4D.ClosedBoundaryTwistPatch
