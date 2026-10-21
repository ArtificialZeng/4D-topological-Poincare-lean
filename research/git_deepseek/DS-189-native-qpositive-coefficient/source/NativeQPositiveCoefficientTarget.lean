import NativeCancelOutsideTarget

/-! OPEN DS189 target only. The coefficient is on the SAME actual canonical
field parameters. No qZ formula, hstay, coefficient sign, lower bound or
desired nonzero assertion is accepted as an additional input.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveCoefficientTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets CanonicalCancelConsts NativeCancelOutsideTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Literal positive-coordinate coefficient from the actual q-ball total
field expression, with actual canonical beta/psi/lambda and actual zeta. -/
def qPositiveCoefficient {crit : Finset (CappedCylinder (U:Set P))}
    {D : GradientLikeStrip fiveModel g a b crit} {F : RelativeGradientFlow D}
    {q : CappedCylinder (U:Set P)} {hq : q∈crit}
    (M : NativeMiddleField.Parameters D F hq) (y : Fin 5→ℝ) : ℝ :=
  let x := (D.chart q hq).χ y
  let theta := ModelField.theta (D.chart q hq).r₀ y
  let zetaSq := ‖nativeTransverseZeta F hq M.c₂ x‖^2
  let kappa := (2*zetaSq+2*M.ν)/(zetaSq+2*M.ν)
  let uSq := ‖negPart (D.chart q hq).hk y‖^2
  let vSq := ‖posPart (D.chart q hq).hk y‖^2
  (-theta) + (-(2 * (M.β x * M.ψ x) * (-theta))) +
    2 * (M.lam * (M.β' x * M.ψ' x)) * ((-kappa) * (uSq / (uSq + vSq)))

/-- The actual coefficient never vanishes throughout the q-ball inside the
actual canonical oriented middle tube. Even posPart(y) != 0 is unnecessary
for this coefficient statement and is deliberately not an input. -/
def nativeQPositiveCoefficientTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q)
    (C : CanonicalFullCancelConsts D F hp hq ε),
    let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
    ∀ y : Fin 5→ℝ, morseNorm 5 y^2<3*ε →
    (D.chart q hq).χ y∈k.middle.orientedTube →
    qPositiveCoefficient k.middle y≠0

#check @nativeQPositiveCoefficientTarget
#check @qPositiveCoefficient
end Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveCoefficientTargets
