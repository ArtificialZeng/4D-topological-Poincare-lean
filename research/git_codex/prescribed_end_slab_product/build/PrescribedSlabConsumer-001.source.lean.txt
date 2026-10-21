import PrescribedSlabFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabConsumer
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open PrescribedEndSlabTargets NativeFiniteDisjointCancelTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

theorem exact_raw_prescribed_field (D₀ : OriginalMorseData U g f₀ f₁)
    (a b : ℝ) (data : RawCancelPair (U:=U) g a b) :
    ∃ h, RelativeCancelledHeight (g:=g) (f₀:=f₀) (f₁:=f₁) a b h ∧
      Nonempty (PrescribedField data h) :=
  PrescribedFieldPatch.nativePrescribedUnitFieldTarget_holds D₀ a b data

theorem exact_raw_prescribed_product (D₀ : OriginalMorseData U g f₀ f₁)
    (a b : ℝ) (data : RawCancelPair (U:=U) g a b) :
    ∃ h, RelativeCancelledHeight (g:=g) (f₀:=f₀) (f₁:=f₁) a b h ∧
      PrescribedOriginalSlabProduct data h :=
  PrescribedSlabFinal.nativePrescribedEndSlabProductTarget_holds D₀ a b data

/-- No successful cancellation, prescribed field, flow-compatibility
certificate or desired H is an input: only the expanded ORIGINAL pair. -/
theorem exact_expanded_original_flow_product
    (D₀ : OriginalMorseData U g f₀ f₁) (a b : ℝ) {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (ε : ℝ) (hε : 0<ε) (good : F.nativeGoodPairAt ε p q hp hq)
    (chart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (gap : g p+2*ε<g q) :
    ∃ h : CappedCylinder (U:Set P)→ℝ,
      (ModifiedWithin g a b h ∧ MorseStrip fiveModel h a b ∧
      (∀ x, h x∈Ioo a b → ¬IsCriticalPointAt fiveModel h x) ∧
      ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ h ∧
      (∀ c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | h x≤c}) ∧
      (∀ x : P, h (bottom (U:Set P) x)=f₀ x) ∧
      (∀ x : U, h (top (U:Set P) x)=f₁ x) ∧
      (∀ x, h x∈Icc a b → ¬IsCriticalPointAt nativeModel h x) ∧
      ∃ O : Set (CappedCylinder (U:Set P)), IsOpen O ∧
        range (bottom (U:Set P))∪range (top (U:Set P))⊆O ∧ EqOn h g O) ∧
      ∃ H : ({x : CappedCylinder (U:Set P)//g x=a} × {t : ℝ//t∈Icc a b}) ≃ₜ
          {x : CappedCylinder (U:Set P)//g x∈Icc a b},
        (∀ z, h (H z).val=z.2.val) ∧
        (∀ z, (H.symm z).2.val=h z.val) ∧
        (∀ z, z.2.val=a → (H z).val=z.1.val) ∧
        (∀ z, g (H z).val=a ↔ z.2.val=a) ∧
        (∀ z, g (H z).val=b ↔ z.2.val=b) ∧
        (∀ z, (H z).val∈range (bottom (U:Set P)) ↔ z.1.val∈range (bottom (U:Set P))) ∧
        (∀ z, (H z).val∈range (top (U:Set P)) ↔ z.1.val∈range (top (U:Set P))) ∧
        (∀ z, z.1.val∈range (bottom (U:Set P))∪range (top (U:Set P)) →
          (H z).val=F.flow (a-z.2.val) z.1.val) := by
  exact PrescribedSlabFinal.nativePrescribedEndSlabProductTarget_holds D₀ a b {
    p:=p, q:=q, D:=D, F:=F, hp:=hp, hq:=hq, ε:=ε,
    hε:=hε, good:=good, chart:=chart, gap:=gap }

end Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabConsumer
