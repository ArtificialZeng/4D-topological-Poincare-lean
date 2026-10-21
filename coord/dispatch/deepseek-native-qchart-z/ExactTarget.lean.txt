import NativeTransverseField

/-! OPEN specification for DS187. The real next q-ball producer is the
q-chart expression of the actual native transverse field. Whole flow-segment
containment is a conclusion from the raw radius/level data, never an input.
No root middle-field definition or chart-push producer is duplicated here.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQChartZTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Literal coordinate pullback of the already produced actual Z. -/
def qChartZ {crit : Finset (CappedCylinder (U:Set P))}
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit) (c₂ ν : ℝ)
    (y : Fin 5→ℝ) : Fin 5→ℝ :=
  mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart q hq).χ.symm ((D.chart q hq).χ y)
    (nativeTransverseField F hq c₂ ν ((D.chart q hq).χ y))

/-- The literal reference kappa, evaluated on the actual transverse coordinate. -/
def qTransportKappa {crit : Finset (CappedCylinder (U:Set P))}
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit) (c₂ ν : ℝ)
    (x : CappedCylinder (U:Set P)) : ℝ :=
  (2*‖nativeTransverseZeta F hq c₂ x‖^2+2*ν) /
    (‖nativeTransverseZeta F hq c₂ x‖^2+2*ν)

/-- Canonical raw DS184 buffer levels, actual tube and actual field.
The desired whole-segment containment, qChartZ transport expression and
positive scalar relation to zeta are all OUTPUTS. Smoothness/support of a
future middle perturbation and the desired q-ball nonzero claim are absent.
The explicit strip/regular premises are available from the buffer supplier;
they are retained rather than silently inferred in this specification. -/
def nativeQChartZTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D),
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g →
    ∀ (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
      (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))),
    (D.chart q hq).k=1 →
    ∀ {ε : ℝ}, 0<ε →
    (∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2) →
    g p+2*ε<g q →
    let ε₁ := ((D.chart p hp).r₀^2/2+ε)/2
    let ν := ((D.chart q hq).r₀^2/2+ε)/2
    let c₁ := g p+ε₁
    let c₂ := g q-ν
    let η := min (ε₁-(D.chart p hp).r₀^2/2) (ν-(D.chart q hq).r₀^2/2)/2
    let lo := c₁-η
    let hi := c₂+η
    c₂∈Ioo a b →
    (g ⁻¹' Ioo lo hi⊆F.regularFlowDomain c₂) →
    ∀ y : Fin 5→ℝ, morseNorm 5 y^2<3*ε →
    let x := (D.chart q hq).χ y
    x∈nativeTransverseTube F hq lo hi c₂ →
    (∀ s∈uIcc 0 (g x-c₂), F.flow s x∈
      (D.chart q hq).χ '' {z | morseNorm 5 z<D.rm q hq}) ∧
    (∃ μ : ℝ, 0<μ ∧ nativeTransverseZeta F hq c₂ x=μ • posPart (D.chart q hq).hk y) ∧
    qChartZ F hq c₂ ν y =
      recombine (D.chart q hq).hk
        ((-qTransportKappa F hq c₂ ν x *
          (‖posPart (D.chart q hq).hk y‖^2 /
            (‖negPart (D.chart q hq).hk y‖^2+‖posPart (D.chart q hq).hk y‖^2))) •
          negPart (D.chart q hq).hk y)
        ((-qTransportKappa F hq c₂ ν x *
          (‖negPart (D.chart q hq).hk y‖^2 /
            (‖negPart (D.chart q hq).hk y‖^2+‖posPart (D.chart q hq).hk y‖^2))) •
          posPart (D.chart q hq).hk y)

#check @nativeQChartZTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeQChartZTargets
