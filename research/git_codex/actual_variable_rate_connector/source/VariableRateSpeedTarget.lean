import VariableRateMain
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Classical
namespace Poincare4D.VariableRateSpeedTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets
open RegularLevelSmoothTransport LevelPathTargets VariableRateTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

def modelSpeed (g : CappedCylinder (U:Set P)→ℝ)
    (X : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (x : CappedCylinder (U:Set P)) : ℝ := -mfderiv nativeModel 𝓘(ℝ,ℝ) g x (X x)

/-- Honest normalized-model placement. Actual Xi may have any positive
speed r_i=-dgXi; Xi itself is NEVER replaced by its normalization. -/
structure RatePlacement {l h : ℝ} (B : SmoothRegularFlow U g l h)
    (a b c : ℝ) (x0 x1 : CappedCylinder (U:Set P))
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (H0 H1 : Set (CappedCylinder (U:Set P))) : Prop where
  smooth0 : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,X0 x⟩ : TangentBundle nativeModel _))
  smooth1 : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,X1 x⟩ : TangentBundle nativeModel _))
  open0 : IsOpen H0
  open1 : IsOpen H1
  disjoint : Disjoint H0 H1
  contains0 : B.flow x0 (c-a)∈H0
  contains1 : B.flow x1 (c-b)∈H1
  positive0 : ∀x∈H0,0<modelSpeed g X0 x
  positive1 : ∀x∈H1,0<modelSpeed g X1 x
  agrees0 : ∀x∈H0,X0 x=modelSpeed g X0 x • B.field x
  agrees1 : ∀x∈H1,X1 x=modelSpeed g X1 x • B.field x

/-- OUTPUT positive interpolation, exactly matching both OLD model speeds
on actual OPEN endpoint-height rooms and unit outside compact support. -/
structure SpeedProfile (g : CappedCylinder (U:Set P)→ℝ) (a b : ℝ)
    (gamma0 : ℝ→CappedCylinder (U:Set P))
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (H0 H1 : Set (CappedCylinder (U:Set P))) where
  speed : ℝ→ℝ
  smooth : ContDiff ℝ ∞ speed
  positive : ∀u,0<speed u
  compact : IsCompact (tsupport (fun u=>speed u-1))
  E0 : Set ℝ
  open0 : IsOpen E0
  contains0 : a∈E0
  room0 : ∀u∈E0,gamma0 u∈H0 ∧ u<a+plateauWidth a b
  matches0 : ∀u∈E0,speed u=modelSpeed g X0 (gamma0 u)
  E1 : Set ℝ
  open1 : IsOpen E1
  contains1 : b∈E1
  room1 : ∀u∈E1,gamma0 u∈H1 ∧ b-plateauWidth a b<u
  matches1 : ∀u∈E1,speed u=modelSpeed g X1 (gamma0 u)

structure IntegralClock (speed : ℝ→ℝ) (a : ℝ) (tau lam : ℝ→ℝ) : Prop where
  formula : ∀u,tau u=∫v in a..u,(speed v)⁻¹
  smoothTau : ContDiff ℝ ∞ tau
  smoothLam : ContDiff ℝ ∞ lam
  strictTau : StrictMono tau
  strictLam : StrictMono lam
  right : ∀t,tau (lam t)=t
  left : ∀u,lam (tau u)=u
  initialTau : tau a=0
  initialLam : lam 0=a
  derivative : ∀t,HasDerivAt lam (speed (lam t)) t

def actualRateMatchedProtectedTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁) (l h a b c delta0 : ℝ)
    (R : RegularBand U g l h) (B : SmoothTransportFamily U g D₀.smooth l h R)
    (alpha : ℝ→CappedCylinder (U:Set P)) (x0 x1 : CappedCylinder (U:Set P))
    (D : DerivedConnector B.dynamics a b c delta0 alpha x0 x1)
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (H0 H1 : Set (CappedCylinder (U:Set P)))
    (hp : RatePlacement B.dynamics a b c x0 x1 X0 X1 H0 H1),
    ∃(S : SpeedProfile g a b (connectorCurve B.dynamics a b c alpha) X0 X1 H0 H1)
      (tau lam : ℝ→ℝ) (T delta eta : ℝ) (U0 U1 : Set (CappedCylinder (U:Set P))),
      IntegralClock S.speed a tau lam ∧ T=tau b ∧ 0<T ∧ lam T=b ∧
      PositiveArc g (bandRoom g l h) 0 T delta ((connectorCurve B.dynamics a b c alpha) ∘ lam) ∧
      U0⊆H0 ∧ U1⊆H1 ∧
      OriginalEndpointGerms g (bandRoom g l h) 0 T eta
        ((connectorCurve B.dynamics a b c alpha) ∘ lam) X0 X1 U0 U1 ∧
      ∃(A : ProtectedField g (bandRoom g l h) 0 T eta
          ((connectorCurve B.dynamics a b c alpha) ∘ lam) X0 X1 U0 U1)
        (F : CompleteProtectedFlow A),VariablePassage A F

#print actualRateMatchedProtectedTarget
end Poincare4D.VariableRateSpeedTargets
