import CancelledSlabGeometry

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelledSlabConsumer
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeRegularSlabProduct
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

theorem exact_original_boundary_regular
    (D₀ : OriginalMorseData U g f₀ f₁) (a b : ℝ) {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (ε : ℝ) (hε : 0<ε) (good : F.nativeGoodPairAt ε p q hp hq)
    (chart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (gap : g p+2*ε<g q) :
    (∀ x, f₀ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x) ∧
    (∀ x, f₁ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) := by
  exact CancelledEndRegularity.nativeOriginalEndBandRegularTarget_holds D₀ a b {
    p := p, q := q, D := D, F := F, hp := hp, hq := hq, ε := ε,
    hε := hε, good := good, chart := chart, gap := gap }

theorem exact_cancelled_native_data
    (D₀ : OriginalMorseData U g f₀ f₁) (a b : ℝ) {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (ε : ℝ) (hε : 0<ε) (good : F.nativeGoodPairAt ε p q hp hq)
    (chart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (gap : g p+2*ε<g q) :
    ∃ h : CappedCylinder (U:Set P)→ℝ,
      ModifiedWithin g a b h ∧
      ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ h ∧
      (∀ c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | h x≤c}) ∧
      (∀ x : P, h (bottom (U:Set P) x)=f₀ x) ∧
      (∀ x : U, h (top (U:Set P) x)=f₁ x) ∧
      (∀ x, h x∈Icc a b → ¬IsCriticalPointAt nativeModel h x) ∧
      HasNativeRegularSlabProduct U h a b := by
  exact CancelledSlabData.nativeCancelledSlabDataTarget_holds D₀ a b {
    p := p, q := q, D := D, F := F, hp := hp, hq := hq, ε := ε,
    hε := hε, good := good, chart := chart, gap := gap }

theorem exact_original_slab_product
    (D₀ : OriginalMorseData U g f₀ f₁) (a b : ℝ) {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (ε : ℝ) (hε : 0<ε) (good : F.nativeGoodPairAt ε p q hp hq)
    (chart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (gap : g p+2*ε<g q) :
    ∃ h : CappedCylinder (U:Set P)→ℝ,
      (ModifiedWithin g a b h ∧
      ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ h ∧
      (∀ c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | h x≤c}) ∧
      (∀ x : P, h (bottom (U:Set P) x)=f₀ x) ∧
      (∀ x : U, h (top (U:Set P) x)=f₁ x) ∧
      (∀ x, h x∈Icc a b → ¬IsCriticalPointAt nativeModel h x) ∧
      HasNativeRegularSlabProduct U h a b) ∧
      ∃ H :({x : CappedCylinder (U:Set P)//g x=a} × {t : ℝ//t∈Icc a b}) ≃ₜ
      {x : CappedCylinder (U:Set P)//g x∈Icc a b},
    (∀ q, h (H q).val=q.2.val) ∧
    (∀ z, (H.symm z).2.val=h z.val) ∧
    (∀ q, q.2.val=a → (H q).val=q.1.val) ∧
    (∀ q, g (H q).val=a ↔ q.2.val=a) ∧
    (∀ q, g (H q).val=b ↔ q.2.val=b) ∧
    (∀ q, (H q).val∈range (bottom (U:Set P)) ↔ q.1.val∈range (bottom (U:Set P))) ∧
    (∀ q, (H q).val∈range (top (U:Set P)) ↔ q.1.val∈range (top (U:Set P))) := by
  exact CancelledSlabGeometry.nativeCancelledOriginalSlabProductTarget_holds D₀ a b {
    p := p, q := q, D := D, F := F, hp := hp, hq := hq, ε := ε,
    hε := hε, good := good, chart := chart, gap := gap }

end Poincare4D.NativeRelativeCriticalSwap.CancelledSlabConsumer
