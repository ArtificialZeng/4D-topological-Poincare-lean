import NativeTransverseField

/-! SPECIFICATION ONLY. The next actual geometric producer, after Z.
The two coordinate vectors and their genuine fixed-time flow equality are
raw geometric data. No transition smoothness, derivative-injectivity,
positive-inner, cone, support-compactness or desired-field certificate is input.
NativeCancellationTransit produces such data at nu=gamma=epsilon; the later
buffer-level specialization remains explicit rather than silently assumed. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLevelTransitionTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}

-- Identical structural instance adapter already used by NativeTransverseFieldTarget.
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

def transitionSheet {D : GradientLikeStrip fiveModel g a b crit}
    {q : CappedCylinder (U:Set P)} (hq : q∈crit) (ν : ℝ) (u₀ : Fin 5→ℝ)
    (v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) : Fin 5→ℝ :=
  recombine (D.chart q hq).hk
    ((Real.sqrt (2*ν+‖v‖^2)/Real.sqrt (2*ν)) • negPart (D.chart q hq).hk u₀) v

def flowedTransitionSheet {D : GradientLikeStrip fiveModel g a b crit}
    (F : RelativeGradientFlow D) {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    (c₁ c₂ ν : ℝ) (u₀ : Fin 5→ℝ)
    (v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) : CappedCylinder (U:Set P) :=
  F.flow (c₂-c₁) ((D.chart q hq).χ (transitionSheet hq ν u₀ v))

def pChartTransition {D : GradientLikeStrip fiveModel g a b crit}
    (F : RelativeGradientFlow D) {p q : CappedCylinder (U:Set P)}
    (hp : p∈crit) (hq : q∈crit) (c₁ c₂ ν : ℝ) (u₀ : Fin 5→ℝ)
    (v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) : Fin 5→ℝ :=
  (D.chart p hp).χ.symm (flowedTransitionSheet F hq c₁ c₂ ν u₀ v)

def reverseTransitionProjection {D : GradientLikeStrip fiveModel g a b crit}
    (F : RelativeGradientFlow D) {p q : CappedCylinder (U:Set P)}
    (hp : p∈crit) (hq : q∈crit) (c₁ c₂ : ℝ) (y : Fin 5→ℝ) :
    EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)) :=
  posPart (D.chart q hq).hk
    ((D.chart q hq).χ.symm (F.flow (c₁-c₂) ((D.chart p hp).χ y)))

/-- Literal reference CancelModel dot/axial convention, without importing the
unbuilt reference cancellation-field bank. This is only a definition. -/
def transitionAxial (e₁ y : Fin 5→ℝ) : ℝ :=
  ⟪(EuclideanSpace.equiv (Fin 5) ℝ).symm y,
    (EuclideanSpace.equiv (Fin 5) ℝ).symm e₁⟫

def transitionPerp (e₁ y : Fin 5→ℝ) : Fin 5→ℝ := y-transitionAxial e₁ y • e₁

def transitionAxis (y₀ : Fin 5→ℝ) : Fin 5→ℝ := (morseNorm 5 y₀)⁻¹ • y₀

def transverseTransition {D : GradientLikeStrip fiveModel g a b crit}
    (F : RelativeGradientFlow D) {p q : CappedCylinder (U:Set P)}
    (hp : p∈crit) (hq : q∈crit) (c₁ c₂ ν : ℝ) (u₀ y₀ : Fin 5→ℝ)
    (v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) : EuclideanSpace ℝ (Fin 5) :=
  (EuclideanSpace.equiv (Fin 5) ℝ).symm
    (transitionPerp (transitionAxis y₀) (pChartTransition F hp hq c₁ c₂ ν u₀ v))

def pChartZ {D : GradientLikeStrip fiveModel g a b crit}
    (F : RelativeGradientFlow D) {p q : CappedCylinder (U:Set P)}
    (hp : p∈crit) (hq : q∈crit) (c₂ ν : ℝ) (y : Fin 5→ℝ) : Fin 5→ℝ :=
  mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart p hp).χ.symm ((D.chart p hp).χ y)
    (nativeTransverseField F hq c₂ ν ((D.chart p hp).χ y))

/-- Raw local holonomy geometry produces the transition and cone input.
This does not assert CancelConsts, hdB on a whole tube, hcone, compact support,
or the cancellation field. It includes the genuine Z derivative identity. -/
def nativeLevelTransitionTarget : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D),
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g →
    ∀ (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
      (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))),
    (D.chart p hp).k=0 → (D.chart q hq).k=1 →
    ∀ {ν γ lo hi : ℝ}, 0<ν → 0<γ →
    let c₁ := g p+γ
    let c₂ := g q-ν
    lo<c₁ ∧ c₁<c₂ ∧ c₂<hi → c₁∈Ioo a b → c₂∈Ioo a b →
    (g ⁻¹' Ioo lo hi⊆F.regularFlowDomain c₂) →
    ∀ (u₀ y₀ : Fin 5→ℝ),
    morseNorm 5 u₀<D.rm q hq → posPart (D.chart q hq).hk u₀=0 →
    morseNorm 5 u₀^2=2*ν → morseNorm 5 y₀<D.rm p hp →
    morseNorm 5 y₀^2=2*γ →
    F.flow (c₂-c₁) ((D.chart q hq).χ u₀)=(D.chart p hp).χ y₀ →
    let E := EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))
    let Y := pChartTransition F hp hq c₁ c₂ ν u₀
    let H := flowedTransitionSheet F hq c₁ c₂ ν u₀
    let Q := reverseTransitionProjection F hp hq c₁ c₂
    let e₁ := transitionAxis y₀
    let T := transverseTransition F hp hq c₁ c₂ ν u₀ y₀
    Y 0=y₀ ∧ morseNorm 5 e₁=1 ∧ T 0=0 ∧
    ∃ r : ℝ, 0<r ∧
      ContDiffOn ℝ ∞ Y (Metric.ball 0 r) ∧
      ContDiffOn ℝ ∞ T (Metric.ball 0 r) ∧
      (∀ v : E, ‖v‖<r →
        morseNorm 5 (transitionSheet hq ν u₀ v)<D.rm q hq ∧
        H v∈(D.chart p hp).χ '' {y | morseNorm 5 y<D.rm p hp} ∧
        morseNorm 5 (Y v)^2=2*γ ∧ Q (Y v)=v ∧
        nativeTransverseZeta F hq c₂ (H v)=v ∧
        pChartZ F hp hq c₂ ν (Y v)= -(fderiv ℝ Y v v)) ∧
      Function.Injective (fderiv ℝ Y 0) ∧
      (∀ w : E, transitionAxial e₁ (fderiv ℝ Y 0 w)=0) ∧
      Function.Injective (fderiv ℝ T 0) ∧
      ∃ δ₀ : ℝ, 0<δ₀ ∧ δ₀≤r ∧
        ∀ v : E, v≠0 → ‖v‖<δ₀ → 0<⟪T v,fderiv ℝ T v v⟫

#check @nativeLevelTransitionTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeLevelTransitionTargets
