import LevelPathMain
import Mathlib.Topology.Path

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.SmoothLevelTargets

/-- Genuine whole-real smooth curve in the specified OPEN set. A single
positive width makes both whole endpoint half-lines stationary on OPEN rooms. -/
structure StationaryCurve {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace N] [ChartedSpace H N]
    (V : Set N) (x y : N) (alpha : ℝ→N) : Prop where
  smooth : ContMDiff 𝓘(ℝ,ℝ) I ∞ alpha
  range : Set.range alpha⊆V
  stationary : ∃ eps : ℝ,0<eps ∧
    (∀t<eps,alpha t=x) ∧ (∀t,1-eps<t→alpha t=y)

/-- Reusable raw theorem on ACTUAL interior points of a manifold, including
manifolds with boundary. No desired smoothing, finite chain or smooth path input. -/
def stationarySmoothPathTarget : Prop :=
  ∀ (E H N : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    (V : Opens N) (hInterior : ∀z∈V,I.IsInteriorPoint z)
    (x y : N) (p : Path x y) (hp : Set.range p⊆V),
    ∃ alpha : ℝ→N,StationaryCurve I V x y alpha

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets
open RegularLevelSmoothTransport LevelPathTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Entire real curve stays in the SAME actual interior level g=c. -/
structure StationaryLevelPath (g : CappedCylinder (U:Set P)→ℝ) (c : ℝ)
    (x0 x1 : CappedCylinder (U:Set P)) (alpha : ℝ→CappedCylinder (U:Set P)) : Prop where
  path : LevelPath g c alpha x0 x1
  level : ∀t,g (alpha t)=c
  interior : ∀t,nativeModel.IsInteriorPoint (alpha t)
  stationary : ∃ eps : ℝ,0<eps ∧
    (∀t<eps,alpha t=x0) ∧ (∀t,1-eps<t→alpha t=x1)

def actualSmoothLevelPathTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁) (l h c : ℝ)
    (R : RegularBand U g l h) (hc : c∈Icc l h)
    (x0 x1 : CappedCylinder (U:Set P)) (p : Path x0 x1)
    (hpLevel : ∀t : unitInterval,g (p t)=c)
    (hpInterior : ∀t : unitInterval,nativeModel.IsInteriorPoint (p t)),
    ∃ alpha : ℝ→CappedCylinder (U:Set P),StationaryLevelPath g c x0 x1 alpha

def actualContinuousLevelProtectedTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁) (l h a b c : ℝ)
    (R : RegularBand U g l h) (B : SmoothTransportFamily U g D₀.smooth l h R)
    (hla : l<a) (hab : a<b) (hbh : b<h) (hc : c∈Icc l h)
    (x0 x1 : CappedCylinder (U:Set P)) (p : Path x0 x1)
    (hpLevel : ∀t : unitInterval,g (p t)=c)
    (hpInterior : ∀t : unitInterval,nativeModel.IsInteriorPoint (p t))
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (H0 H1 : Set (CappedCylinder (U:Set P)))
    (hPlacement : EndpointPlacement B.dynamics a b c x0 x1 X0 X1 H0 H1),
    ∃ (alpha : ℝ→CappedCylinder (U:Set P)) (delta eta : ℝ)
      (U0 U1 : Set (CappedCylinder (U:Set P))),
      StationaryLevelPath g c x0 x1 alpha ∧
      DerivedConnector B.dynamics a b c delta alpha x0 x1 ∧ U0⊆H0 ∧ U1⊆H1 ∧
      OriginalEndpointGerms g (bandRoom g l h) a b eta
        (connectorCurve B.dynamics a b c alpha) X0 X1 U0 U1 ∧
      ∃ (A : ProtectedField g (bandRoom g l h) a b eta
          (connectorCurve B.dynamics a b c alpha) X0 X1 U0 U1)
        (F : CompleteProtectedFlow A),ProtectedPassage A F

#print stationarySmoothPathTarget
#print actualSmoothLevelPathTarget
#print actualContinuousLevelProtectedTarget
end Poincare4D.SmoothLevelTargets
