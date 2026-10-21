import NativeCancelModel

/-! SPECIFICATION ONLY: canonical Euclidean p/q perturbations are pushed to
the actual original native W. DS185 supplies the quantitative support bounds;
NativeCancelModel preserves the original reference model proofs verbatim.
No chosen field, successful support or nonzero certificate is an input. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelPushTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The literal p/q bump pushes have compact interior support and remove
zeros on the two inner model balls. No assertion about the middle region,
a new function's critical points or the full cancellation is included. -/
def nativeCancelPushTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q})
    (_F : RelativeGradientFlow D), ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g →
    ∀ (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
      (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))),
    (D.chart p hp).k=0 → ∀ hkq : (D.chart q hq).k=1,
    ∀ {ε : ℝ}, 0<ε →
    (∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2) →
    g p+2*ε<g q →
    let rp := (D.chart p hp).r₀
    let rq := (D.chart q hq).r₀
    let ε₁ := (rp^2/2+ε)/2
    let ε₂ := (rq^2/2+ε)/2
    let η := min (ε₁-rp^2/2) (ε₂-rq^2/2)/2
    let m' := 3/rp+3/rq+1
    let ρA := Real.sqrt (2*ε₁-η/2)
    let ρB := Real.sqrt (2*ε₁+η/2)
    let uA := Real.sqrt (2*ε₂-η/2)
    let uB := Real.sqrt (2*ε₂+η/2)
    ∀ (δ τ σ : ℝ) (e₁ : Fin 5→ℝ), 0<δ → 4*δ^2<ε →
      0<τ → τ^2≤1/4 → morseNorm 5 e₁=1 → (σ=1 ∨ σ=-1) →
    let Yp := CancelModel.pPerturbationField m' δ τ ρA ρB e₁
    let Yq := CancelModel.qPerturbationField (D.chart q hq).hk hkq δ τ σ m' uA uB
    let Pp := (D.chart p hp).push Yp
    let Qq := (D.chart q hq).push Yq
    let Kp := NativeCancelSupportTargets.pSupportRegion δ τ e₁ ρB
    let Kq := NativeCancelSupportTargets.qSupportRegion (D.chart q hq).hk hkq δ τ σ uB
    let K := (D.chart p hp).χ '' Kp ∪ (D.chart q hq).χ '' Kq
    let Vpq := fun x => D.V x+Pp x+Qq x
    ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5→ℝ)) ∞
      (fun x => (⟨x,Pp x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) ∧
    ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5→ℝ)) ∞
      (fun x => (⟨x,Qq x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) ∧
    ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5→ℝ)) ∞
      (fun x => (⟨x,Vpq x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) ∧
    IsCompact (tsupport Pp) ∧ IsCompact (tsupport Qq) ∧ IsCompact (tsupport Vpq) ∧
    tsupport Pp ⊆ (D.chart p hp).χ '' Kp ∧
    tsupport Qq ⊆ (D.chart q hq).χ '' Kq ∧
    IsCompact K ∧ (∀ x∈K, nativeModel.IsInteriorPoint x) ∧
    (∀ x∉K, Pp x=0 ∧ Qq x=0 ∧ Vpq x=D.V x) ∧
    (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)), Pp x=0 ∧ Qq x=0) ∧
    (∀ y : Fin 5→ℝ, morseNorm 5 y≤ρA → Vpq ((D.chart p hp).χ y)≠0) ∧
    (∀ y : Fin 5→ℝ, morseNorm 5 y≤uA → Vpq ((D.chart q hq).χ y)≠0)

set_option pp.deepTerms true
#check @nativeCancelPushTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelPushTargets
