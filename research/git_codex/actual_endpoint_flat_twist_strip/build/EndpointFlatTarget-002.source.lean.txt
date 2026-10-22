import StripBoundaryGeometry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Quotient

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.EndpointFlatTwistStrip
open ActualBoundaryTwistStrip

def flatTime (u : ℝ) : ℝ := Real.smoothTransition (2*u-1/2)
def angle (u : ℝ) : ℝ := 2*Real.pi*flatTime u
def flatStrip (p : Plane) : Four :=
  ![p.1,p.2*Real.sin (angle p.1),p.2*Real.cos (angle p.1),
    p.2^2-p.2*Real.sin (angle p.1)/2]
def flatNormal (p : Plane) : Plane := ((flatStrip p) 2,(flatStrip p) 3)

def endpointFlatStripTarget : Prop :=
  ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
    ContDiff ℝ ∞ flatStrip ∧ Injective flatStrip ∧
    (∀ p, Injective (fderiv ℝ flatStrip p)) ∧
    EqOn flatStrip baseline {p | p.1<1/4 ∨ 3/4<p.1} ∧
    (∀ u, flatStrip (u,0)=![u,0,0,0]) ∧
    (∀ u a, fderiv ℝ flatStrip (u,0) (a,0)=![a,0,0,0]) ∧
    (∀ u v, 0≤u → u≤1 → 0≤v → v≤1 →
      (flatStrip (u,v)∈sheet ↔ v=0 ∨ (u=τ ∧ v=1/2))) ∧
    flatStrip (τ,1/2)=![τ,1/2,0,0] ∧
    (∀ a b, fderiv ℝ flatNormal (τ,1/2) (a,b)=(-Real.pi*deriv flatTime τ*a,b/2)) ∧
    Bijective (fderiv ℝ flatNormal (τ,1/2)) ∧
    (∀ u, fderiv ℝ flatNormal (u,0) (0,1)=
      (Real.cos (angle u),-Real.sin (angle u)/2)) ∧
    flatStrip (τ,1)≠baseline (τ,1)

abbrev Q (p : Plane) := Four ⧸ (fderiv ℝ flatStrip p).range

def e1 : Four := ![0,1,0,0]
def e3 : Four := ![0,0,0,1]
def n1 (p : Plane) : Four := ![0,Real.cos (angle p.1),-Real.sin (angle p.1),0]
def reading (p : Plane) : Four →L[ℝ] Plane :=
  let s := Real.sin (angle p.1)
  let c := Real.cos (angle p.1)
  let dt := 2*Real.pi*deriv flatTime p.1
  let A : Four →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 4)
  let B : Four →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 4)
  let C : Four →L[ℝ] ℝ := ContinuousLinearMap.proj (2 : Fin 4)
  let D : Four →L[ℝ] ℝ := ContinuousLinearMap.proj (3 : Fin 4)
  (c • B-s • C-(p.2*dt) • A).prod
    (D+(p.2*dt*c/2) • A-(2*p.2-s/2) • (s • B+c • C))

def bottomClass (u : ℝ) : Plane := reading (u,0) e1
def nullHomotopy (p : ℝ × ℝ) : Plane :=
  ((1-p.1)*Real.cos (angle p.2),(1-p.1)*Real.sin (angle p.2)^2/2+p.1)

/-- Genuine normal-to-DISK quotient, coherent joint reading, and actual bottom null homotopy. -/
def actualDiskQuotientTarget : Prop :=
  (∀ p : Plane,
    (reading p).ker = (fderiv ℝ flatStrip p).range ∧ Surjective (reading p) ∧
    ∃ E : Q p ≃L[ℝ] Plane,
      (∀ w : Four, E (Submodule.Quotient.mk w) = reading p w) ∧
      E (Submodule.Quotient.mk (n1 p)) = (1,0) ∧
      E (Submodule.Quotient.mk e3) = (0,1) ∧
      E (Submodule.Quotient.mk e1) =
        (Real.cos (angle p.1),Real.sin (angle p.1)^2/2-2*p.2*Real.sin (angle p.1))) ∧
  (∀ (p : Plane) (w : Four),
    w = w 0 • (fderiv ℝ flatStrip p (1,0)) +
      (Real.sin (angle p.1)*w 1+Real.cos (angle p.1)*w 2) • (fderiv ℝ flatStrip p (0,1)) +
      (reading p w).1 • n1 p + (reading p w).2 • e3) ∧
  Continuous (fun p : Plane × Four => reading p.1 p.2) ∧
  (∀ u, bottomClass u = (Real.cos (angle u),Real.sin (angle u)^2/2)) ∧
  (∀ u, bottomClass u ≠ 0) ∧ Continuous nullHomotopy ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, nullHomotopy (t,u) ≠ 0) ∧
  (∀ u, nullHomotopy (0,u) = bottomClass u) ∧
  (∀ u, nullHomotopy (1,u) = (0,1)) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, nullHomotopy (t,0) = nullHomotopy (t,1))

end Poincare4D.EndpointFlatTwistStrip
