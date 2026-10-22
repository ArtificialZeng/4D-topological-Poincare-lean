import ProtectedConnectorMain
import ActualSmoothLevelTransport
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.LevelPathTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets
open RegularLevelSmoothTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- The actual interior part of the original open regular band. -/
def bandRoom (g : CappedCylinder (U:Set P)→ℝ) (l h : ℝ) : Set (CappedCylinder (U:Set P)) :=
  g ⁻¹' Ioo l h ∩ nativeModel.interior _

def plateauWidth (a b : ℝ) : ℝ := (b-a)/4

def connectorStep (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t-(a+plateauWidth a b))/((b-a)/2))

/-- Literal required curve; B is the dynamics of the actual band transport. -/
def connectorCurve {l h : ℝ} (B : SmoothRegularFlow U g l h) (a b c : ℝ)
    (alpha : ℝ→CappedCylinder (U:Set P)) (t : ℝ) : CappedCylinder (U:Set P) :=
  B.flow (alpha (connectorStep a b t)) (c-t)

/-- Ordinary path placement in ONE reference level, not a monotone curve. -/
structure LevelPath (g : CappedCylinder (U:Set P)→ℝ) (c : ℝ)
    (alpha : ℝ→CappedCylinder (U:Set P)) (x0 x1 : CappedCylinder (U:Set P)) : Prop where
  smooth : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ alpha
  level : ∀ u∈Icc (0:ℝ) 1,g (alpha u)=c
  interior : ∀ u∈Icc (0:ℝ) 1,nativeModel.IsInteriorPoint (alpha u)
  start : alpha 0=x0
  finish : alpha 1=x1

/-- The true derived arc, including open-extension height/rank and whole
open endpoint plateaus. No desired curve is an input. -/
structure DerivedConnector {l h : ℝ} (B : SmoothRegularFlow U g l h)
    (a b c delta : ℝ) (alpha : ℝ→CappedCylinder (U:Set P))
    (x0 x1 : CappedCylinder (U:Set P)) : Prop where
  width : 0<plateauWidth a b
  short : 2*plateauWidth a b<b-a
  stepSmooth : ContDiff ℝ ∞ (connectorStep a b)
  stepRange : ∀ t,connectorStep a b t∈Icc (0:ℝ) 1
  stepZero : ∀ t<a+plateauWidth a b,connectorStep a b t=0
  stepOne : ∀ t>b-plateauWidth a b,connectorStep a b t=1
  smooth : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ (connectorCurve B a b c alpha)
  arc : MonotoneArc g (bandRoom g l h) a b delta (connectorCurve B a b c alpha)
  height : ∀ t∈Ioo l h,g (connectorCurve B a b c alpha t)=t
  inside : ∀ t∈Ioo l h,connectorCurve B a b c alpha t∈bandRoom g l h
  injective : InjOn (connectorCurve B a b c alpha) (Ioo l h)
  unit : ∀ t∈Ioo l h,
    (mfderiv nativeModel 𝓘(ℝ,ℝ) g (connectorCurve B a b c alpha t)
      (mfderiv 𝓘(ℝ,ℝ) nativeModel (connectorCurve B a b c alpha) t (1:ℝ)) : ℝ)=1
  rankOne : ∀ t∈Ioo l h,Function.Injective
    (mfderiv 𝓘(ℝ,ℝ) nativeModel (connectorCurve B a b c alpha) t)
  endpoint0 : ∀ t<a+plateauWidth a b,
    connectorCurve B a b c alpha t=B.flow x0 (c-t)
  endpoint1 : ∀ t>b-plateauWidth a b,
    connectorCurve B a b c alpha t=B.flow x1 (c-t)
  velocity0 : ∀ t<a+plateauWidth a b,
    mfderiv 𝓘(ℝ,ℝ) nativeModel (connectorCurve B a b c alpha) t (1:ℝ)=
      -B.field (connectorCurve B a b c alpha t)
  velocity1 : ∀ t>b-plateauWidth a b,
    mfderiv 𝓘(ℝ,ℝ) nativeModel (connectorCurve B a b c alpha) t (1:ℝ)=
      -B.field (connectorCurve B a b c alpha t)

/-- Only honest original-field placement is supplied. Compatibility with
our new curve, the short intervals and OriginalEndpointGerms are OUTPUTS. -/
structure EndpointPlacement {l h : ℝ} (B : SmoothRegularFlow U g l h)
    (a b c : ℝ) (x0 x1 : CappedCylinder (U:Set P))
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (H0 H1 : Set (CappedCylinder (U:Set P))) : Prop where
  smooth0 : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x=>(⟨x,X0 x⟩ : TangentBundle nativeModel _))
  smooth1 : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x=>(⟨x,X1 x⟩ : TangentBundle nativeModel _))
  open0 : IsOpen H0
  open1 : IsOpen H1
  disjoint : Disjoint H0 H1
  contains0 : B.flow x0 (c-a)∈H0
  contains1 : B.flow x1 (c-b)∈H1
  agrees0 : ∀ x∈H0,X0 x=B.field x
  agrees1 : ∀ x∈H1,X1 x=B.field x

def actualLevelPathConnectorTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁) (l h a b c : ℝ)
    (R : RegularBand U g l h) (B : SmoothTransportFamily U g D₀.smooth l h R)
    (hla : l<a) (hab : a<b) (hbh : b<h) (hc : c∈Icc l h)
    (alpha : ℝ→CappedCylinder (U:Set P)) (x0 x1 : CappedCylinder (U:Set P))
    (hPath : LevelPath g c alpha x0 x1),
    ∃ delta : ℝ,DerivedConnector B.dynamics a b c delta alpha x0 x1

def actualLevelPathProtectedTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁) (l h a b c : ℝ)
    (R : RegularBand U g l h) (B : SmoothTransportFamily U g D₀.smooth l h R)
    (hla : l<a) (hab : a<b) (hbh : b<h) (hc : c∈Icc l h)
    (alpha : ℝ→CappedCylinder (U:Set P)) (x0 x1 : CappedCylinder (U:Set P))
    (hPath : LevelPath g c alpha x0 x1)
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (H0 H1 : Set (CappedCylinder (U:Set P)))
    (hPlacement : EndpointPlacement B.dynamics a b c x0 x1 X0 X1 H0 H1),
    ∃ (delta eta : ℝ) (U0 U1 : Set (CappedCylinder (U:Set P))),
      DerivedConnector B.dynamics a b c delta alpha x0 x1 ∧ U0⊆H0 ∧ U1⊆H1 ∧
      OriginalEndpointGerms g (bandRoom g l h) a b eta
        (connectorCurve B.dynamics a b c alpha) X0 X1 U0 U1 ∧
      ∃ (A : ProtectedField g (bandRoom g l h) a b eta
          (connectorCurve B.dynamics a b c alpha) X0 X1 U0 U1)
        (F : CompleteProtectedFlow A),ProtectedPassage A F

#print actualLevelPathConnectorTarget
#print actualLevelPathProtectedTarget
end Poincare4D.LevelPathTargets
