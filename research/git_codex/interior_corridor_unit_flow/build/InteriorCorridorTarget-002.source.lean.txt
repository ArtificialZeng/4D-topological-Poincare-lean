import NativeLocalRateCutoff
import NativeRelativeGradientFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.InteriorCorridorTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- OUTPUT only: actual compact field on SAME W, with exact native AND
five-model unit derivative on an actual open neighbourhood of K. -/
structure InteriorField (g : CappedCylinder (U:Set P)→ℝ)
    (K O : Set (CappedCylinder (U:Set P))) where
  V : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x
  smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x=>(⟨x,V x⟩ : TangentBundle nativeModel _))
  compact : IsCompact (tsupport V)
  support : tsupport V⊆O
  N : Set (CappedCylinder (U:Set P))
  openN : IsOpen N
  contains : K⊆N
  subset : N⊆O
  unitNative : ∀ x∈N,(mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x) : ℝ)=1
  unitFive : ∀ x∈N,dfV fiveModel g (toFiveField V) x=1
  endOpen : Set (CappedCylinder (U:Set P))
  openEnd : IsOpen endOpen
  containsEnds : range (bottom (U:Set P))∪range (top (U:Set P))⊆endOpen
  zeroEnds : ∀ x∈endOpen,V x=0

/-- OUTPUT actual complete flow: integral curves for ALL real times,
smooth continuous action in both original models, and actual stationarity. -/
structure CompleteCorridorFlow {K O : Set (CappedCylinder (U:Set P))} (A : InteriorField g K O) where
  flow : ℝ→CappedCylinder (U:Set P)→CappedCylinder (U:Set P)
  initial : ∀ x,flow 0 x=x
  integral : ∀ x,IsMIntegralCurve (fun t=>flow t x) A.V
  integralFive : ∀ x,IsMIntegralCurve (fun t=>flow t x) (toFiveField A.V)
  add : ∀ x s t,flow t (flow s x)=flow (s+t) x
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
    (fun z : ℝ×CappedCylinder (U:Set P)=>flow z.1 z.2)
  smoothFive : ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
    (fun z : ℝ×CappedCylinder (U:Set P)=>flow z.1 z.2)
  stationary : ∀ x,x∉tsupport A.V→∀ t,flow t x=x
  fixedEnds : ∀ x∈range (bottom (U:Set P))∪range (top (U:Set P)),∀ t,flow t x=x

structure UniformCorridor {K O : Set (CappedCylinder (U:Set P))}
    (A : InteriorField g K O) (F : CompleteCorridorFlow A) (T : ℝ) : Prop where
  positive : 0<T
  stay : ∀ x∈K,∀ s : ℝ,|s|≤T→F.flow s x∈A.N
  whole : ∀ x∈K,∀ t : ℝ,|t|≤T→∀ s∈uIcc 0 t,F.flow s x∈A.N
  height : ∀ x∈K,∀ t : ℝ,|t|≤T→g (F.flow t x)=g x+t

/-- TRUE field checkpoint; empty K is allowed. No desired field, chart
covering all K, all-band regularity or Boundaryless W is a premise. -/
def interiorCorridorUnitFieldTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁)
    (K : Set (CappedCylinder (U:Set P))) (hK : IsCompact K)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O) (hKO : K⊆O)
    (hInt : ∀ x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀ x∈O,¬IsCriticalPointAt nativeModel g x),
    Nonempty (InteriorField g K O)

/-- TRUE raw Final. Complete dynamics, open unit-rate room, ONE uniform
time tube and exact original-g height law are all internally produced. -/
def interiorCorridorUnitFlowTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁)
    (K : Set (CappedCylinder (U:Set P))) (hK : IsCompact K)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O) (hKO : K⊆O)
    (hInt : ∀ x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀ x∈O,¬IsCriticalPointAt nativeModel g x),
    ∃ (A : InteriorField g K O) (F : CompleteCorridorFlow A) (T : ℝ),UniformCorridor A F T

#print interiorCorridorUnitFieldTarget
#print interiorCorridorUnitFlowTarget
end Poincare4D.InteriorCorridorTargets
