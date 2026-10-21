import NativeFullCancelConsts
import NativeCancelBufferCone
import NativeCancelModel

/-! OPEN target only. This is the literal actual p-chart cancellation
formula, before the root ambient field is connected by its pullback theorem.
Canonical C and the actual full constants are already produced inputs.
No successful axis-of-zeta-zero or nonzero assertion is an input.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativePBallNonzeroTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeLevelTransitionTargets
open NativeFullCancelConstsTargets CancelBufferCone
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Literal reference p-pullback model with the canonical annuli, canonical
cutoffs, exact outer plateau and actual native Z. No ambient field is invented. -/
def pChartCancellationModel
    {p q : CappedCylinder (U:Set P)}
    {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
    {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
    {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}
    (C : CanonicalBufferCone D F hp hq ε)
    (k : NativeFullCancelConsts C.data C.σ ε) (y : Fin 5→ℝ) : Fin 5→ℝ :=
  let rp := (D.chart p hp).r₀
  let rq := (D.chart q hq).r₀
  let m' := 3/rp+3/rq+1
  let η := bufferEta D hp hq ε
  let c₁ := g p+C.data.γ
  let c₂ := g q-C.data.ν
  let lo₁ := c₁-η/4
  let lo₂ := c₁+η/4
  let hi₁ := c₂-η/4
  let hi₂ := c₂+η/4
  let x := (D.chart p hp).χ y
  let zetaSq := ‖nativeTransverseZeta F hq c₂ x‖^2
  let βm := CancelModel.cut (k.δ^2) ((2*k.δ)^2) zetaSq
  let βm' := CancelModel.cut ((2*k.δ)^2) (k.δ'^2) zetaSq
  let ψm := CancelModel.plateau lo₁ lo₂ hi₁ hi₂ (g x)
  let ψm' := CancelModel.plateau (c₁-η/2) lo₁ hi₂ (c₂+η/2) (g x)
  let lam := 1/(C.data.ν-η)+1
  ModelField.modelField 0 rp y +
    CancelModel.pPerturbationField m' k.δ k.τ C.data.ρA C.data.ρB C.e₁ y +
    (if x∈C.data.orientedTube C.σ then
      (2*(βm*ψm)) • (-ModelField.modelField 0 rp y) +
        (2*(lam*(βm'*ψm'))) • pChartZ F hp hq c₂ C.data.ν y
    else 0)

/-- The actual local formula is nonzero on the WHOLE p-ball. T2 is bound
explicitly so Lean retains the original native flow's Hausdorff premise.
No total ambient field, positive-lambda certificate or axis identification is input. -/
def nativePBallNonzeroTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D),
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g →
    ∀ (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
      (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ},
    0<ε → (∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2) →
    g p+2*ε<g q →
    ∀ (C : CanonicalBufferCone D F hp hq ε)
      (k : NativeFullCancelConsts C.data C.σ ε),
    ∀ y : Fin 5→ℝ, morseNorm 5 y^2<3*ε → pChartCancellationModel C k y≠0

#check @nativePBallNonzeroTarget
#check @pChartCancellationModel
end Poincare4D.NativeRelativeCriticalSwap.NativePBallNonzeroTargets
