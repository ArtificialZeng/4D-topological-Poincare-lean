import SmoothLevelMain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.VariableRateTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Honest geometric monotonicity in the ORIGINAL curve parameter.
There is no unit-height equation and no unit-speed condition. -/
structure PositiveArc (g : CappedCylinder (U:Set P)→ℝ)
    (O : Set (CappedCylinder (U:Set P))) (a b delta : ℝ)
    (gamma : ℝ→CappedCylinder (U:Set P)) : Prop where
  ordered : a<b
  margin : 0<delta
  smooth : ContMDiffOn 𝓘(ℝ,ℝ) nativeModel ∞ gamma (Ioo (a-delta) (b+delta))
  inside : ∀t∈Ioo (a-delta) (b+delta),gamma t∈O
  positive : ∀t∈Ioo (a-delta) (b+delta),LT.lt (α:=ℝ) 0
    (mfderiv nativeModel 𝓘(ℝ,ℝ) g (gamma t)
      (mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)))

/-- Whole exact-time passage with the GENUINE old-height clock. -/
structure VariablePassage {O U0 U1 : Set (CappedCylinder (U:Set P))}
    {a b eta : ℝ} {gamma : ℝ→CappedCylinder (U:Set P)}
    {X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x}
    (A : ProtectedField g O a b eta gamma X0 X1 U0 U1) (F : CompleteProtectedFlow A) : Prop where
  monotone : StrictMonoOn (g ∘ gamma) (Icc a b)
  orbit : ∀s∈Icc a b,∀t∈Icc a b,F.flow (s-t) (gamma s)=gamma t
  whole : ∀s∈Icc a b,∀t∈Icc a b,∀r∈uIcc 0 (s-t),
    s-r∈Icc a b ∧ F.flow r (gamma s)=gamma (s-r) ∧
      g (F.flow r (gamma s))=g (gamma (s-r))
  first : ∀s∈Ioc a b,0<s-a ∧ F.flow (s-a) (gamma s)=gamma a ∧
    (∀r∈Icc 0 (s-a),F.flow r (gamma s)∈gamma '' Icc a b) ∧
    (∀r∈Ico 0 (s-a),g (gamma a)<g (F.flow r (gamma s)))

def actualVariableRateFieldTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O)
    (hInt : ∀x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀x∈O,¬IsCriticalPointAt nativeModel g x)
    (a b delta : ℝ) (gamma : ℝ→CappedCylinder (U:Set P))
    (hArc : PositiveArc g O a b delta gamma)
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (U0 U1 : Set (CappedCylinder (U:Set P))) (eta : ℝ)
    (hGerms : OriginalEndpointGerms g O a b eta gamma X0 X1 U0 U1),
    Nonempty (ProtectedField g O a b eta gamma X0 X1 U0 U1)

def actualVariableRateProtectedTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O)
    (hInt : ∀x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀x∈O,¬IsCriticalPointAt nativeModel g x)
    (a b delta : ℝ) (gamma : ℝ→CappedCylinder (U:Set P))
    (hArc : PositiveArc g O a b delta gamma)
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (U0 U1 : Set (CappedCylinder (U:Set P))) (eta : ℝ)
    (hGerms : OriginalEndpointGerms g O a b eta gamma X0 X1 U0 U1),
    ∃(A : ProtectedField g O a b eta gamma X0 X1 U0 U1)
      (F : CompleteProtectedFlow A),VariablePassage A F

#print actualVariableRateFieldTarget
#print actualVariableRateProtectedTarget
end Poincare4D.VariableRateTargets
