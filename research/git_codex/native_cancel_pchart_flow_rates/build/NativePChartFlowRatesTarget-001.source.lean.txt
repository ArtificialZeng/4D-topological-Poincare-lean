import NativeCancelFlowLaws
import NativePChartRadialDefect

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.PChartFlowRates
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Exactly the already proved pullback of the actual assembled field; no new field. -/
def actualPVelocity {p q : CappedCylinder (U:Set P)}
    {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
    {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
    {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))}
    (k : NativeCancelFieldAssembly.Parameters D F hp hq) (y : Fin 5→ℝ) : Fin 5→ℝ :=
  ModelField.modelField 0 k.rp y+k.pModel y+
    (if (D.chart p hp).χ y∈k.middle.orientedTube then
      (2*(k.middle.β ((D.chart p hp).χ y)*k.middle.ψ ((D.chart p hp).χ y))) •
        (-ModelField.modelField 0 k.rp y)+
      (2*(k.middle.lam*(k.middle.β' ((D.chart p hp).χ y)*k.middle.ψ' ((D.chart p hp).χ y)))) •
        k.pChartZ y
    else 0)

/-- The original W, raw data and literal canonical C determine the SAME S.
The sole dynamical input is an arbitrary actual Flow of this field. The open
p-ball includes its origin; no norm derivative or nonzero input is assumed. -/
def pChartFlowRatesTarget : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q)
    (C : CanonicalCancelConsts.CanonicalFullCancelConsts D F hp hq ε)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))),
    let k := NativeCancelOutsideTargets.canonicalFieldParameters D F hp hq hg hε hchart hlt C
    (∀z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
    ∀ (x : CappedCylinder (U:Set P)) (s : ℝ),
      Φ s x∈(D.chart p hp).χ '' {y | morseNorm 5 y^2<3*ε} →
      let y : ℝ→Fin 5→ℝ := fun t=>(D.chart p hp).χ.symm (Φ t x)
      HasDerivAt y (actualPVelocity k (y s)) s ∧
      HasDerivAt (fun t=>NativePChartRadialDefect.radialDefect k.e₁ (y t))
        (NativePChartRadialDefect.radialDefectRate k.e₁ (y s) (actualPVelocity k (y s))) s

#check @actualPVelocity
#check @pChartFlowRatesTarget
#print pChartFlowRatesTarget
end Poincare4D.NativeRelativeCriticalSwap.PChartFlowRates
