import UnitBoundaryPolarMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitSourcePolarCoordinates
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
abbrev Plane := ℝ × ℝ
abbrev planeModel := 𝓘(ℝ,Plane)
def sourceCenter : Plane := (1/2,0)
def sourcePolar (theta0 : Circle) (q : Plane) : ℂ :=
  (theta0 : ℂ)*Complex.exp (Complex.I*((q.1 : ℂ)-1/2))*(1-(q.2 : ℂ))
def sourceScale (eps : ℝ) (q : Plane) : Plane :=
  (1/2+eps*(q.1-1/2),eps*q.2)
def scaledSourcePolar (theta0 : Circle) (eps : ℝ) (q : Plane) : ℂ :=
  sourcePolar theta0 (sourceScale eps q)

/-- The actual inverse chart of the unit cap source, not a lens source adapter. -/
structure SourcePolarData (theta0 : Circle) (a : ℝ) where
  chart : PartialDiffeomorph planeModel (𝓘(ℝ,ℂ)) Plane ℂ ∞
  formula : ∀ q,chart q=sourcePolar theta0 q
  center_source : sourceCenter∈chart.source
  center_value : chart sourceCenter=(theta0 : ℂ)
  clock : ∀ q∈chart.source,|q.2|<min (a/2) (1/2)
  norm_formula : ∀ q∈chart.source,‖chart q‖=1-q.2
  disk_iff : ∀ q∈chart.source,chart q∈closedBall (0 : ℂ) 1 ↔ 0≤q.2
  interior_iff : ∀ q∈chart.source,chart q∈ball (0 : ℂ) 1 ↔ 0<q.2
  boundary_iff : ∀ q∈chart.source,chart q∈sphere (0 : ℂ) 1 ↔ q.2=0

def unitSourcePolarTarget : Prop :=
  ∀ (theta0 : Circle) (a : ℝ),0<a → Nonempty (SourcePolarData theta0 a)

/-- The WHOLE scaled old rectangle fits the actual unit source inverse. -/
def unitSourceScaledFitTarget : Prop :=
  ∀ (theta0 : Circle) (a : ℝ) (D : SourcePolarData theta0 a)
    (bound : ℝ),0<bound →
    ∃ eps : ℝ,0<eps ∧ eps<bound ∧ eps<1/4 ∧
    ∃ V : Set Plane, IsOpen V ∧ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2)⊆V ∧
      (∀ q∈V,sourceScale eps q∈D.chart.source) ∧
      (∀ q∈V,D.chart (sourceScale eps q)=scaledSourcePolar theta0 eps q) ∧
      (∀ q∈V,D.chart.symm (scaledSourcePolar theta0 eps q)=sourceScale eps q) ∧
      InjOn (scaledSourcePolar theta0 eps) V ∧
      (∀ q∈V,scaledSourcePolar theta0 eps q∈closedBall (0 : ℂ) 1 ↔ 0≤q.2) ∧
      (∀ q∈V,scaledSourcePolar theta0 eps q∈ball (0 : ℂ) 1 ↔ 0<q.2) ∧
      (∀ q∈V,scaledSourcePolar theta0 eps q∈sphere (0 : ℂ) 1 ↔ q.2=0)
end Poincare4D.ActualUnitSourcePolarCoordinates
#print axioms Poincare4D.ActualUnitSourcePolarCoordinates.unitSourcePolarTarget
#print axioms Poincare4D.ActualUnitSourcePolarCoordinates.unitSourceScaledFitTarget
