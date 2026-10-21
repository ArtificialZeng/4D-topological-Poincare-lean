import CancelledSlabGeometry

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PrescribedEndSlabTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFiniteDisjointCancelTargets NativeFlow NativeBoundaryFlow
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The actual original-data cancellation, retaining its open end agreement. -/
def RelativeCancelledHeight (a b : ℝ) (h : CappedCylinder (U:Set P)→ℝ) : Prop :=
  ModifiedWithin g a b h ∧ MorseStrip fiveModel h a b ∧
  (∀ x, h x∈Ioo a b → ¬IsCriticalPointAt fiveModel h x) ∧
  ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ h ∧
  (∀ c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | h x≤c}) ∧
  (∀ x : P, h (bottom (U:Set P) x)=f₀ x) ∧
  (∀ x : U, h (top (U:Set P) x)=f₁ x) ∧
  (∀ x, h x∈Icc a b → ¬IsCriticalPointAt nativeModel h x) ∧
  ∃ O : Set (CappedCylinder (U:Set P)), IsOpen O ∧
    range (bottom (U:Set P))∪range (top (U:Set P))⊆O ∧ EqOn h g O

/-- A native compact unit field with the prescribed OLD field on the real
physical-end band. This is a producer output, never a raw Final input. -/
structure PrescribedField {a b : ℝ} (data : RawCancelPair (U:=U) g a b)
    (h : CappedCylinder (U:Set P)→ℝ) where
  V : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x
  smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x=>(⟨x,V x⟩ : TangentBundle nativeModel _))
  compact : IsCompact (tsupport V)
  rate : ∀ x, h x∈Icc a b →
    NormedSpace.fromTangentSpace (h x) (mfderiv nativeModel 𝓘(ℝ,ℝ) h x (V x)) = -1
  bounds : ∀ x, -1≤NormedSpace.fromTangentSpace (h x) (mfderiv nativeModel 𝓘(ℝ,ℝ) h x (V x)) ∧
    NormedSpace.fromTangentSpace (h x) (mfderiv nativeModel 𝓘(ℝ,ℝ) h x (V x))≤0
  tangent : TangentToEnds U V
  complete : HasNativeCompleteSolutionFamily U V
  prescribed : ∀ x, x∈range (bottom (U:Set P))∪range (top (U:Set P)) →
    h x∈Icc a b → V x=toNativeField data.D.V x

def nativePrescribedUnitFieldTarget : Prop :=
  ∀ (_D₀ : OriginalMorseData U g f₀ f₁) (a b : ℝ) (data : RawCancelPair (U:=U) g a b),
    ∃ h : CappedCylinder (U:Set P)→ℝ,
      RelativeCancelledHeight (g:=g) (f₀:=f₀) (f₁:=f₁) a b h ∧
      Nonempty (PrescribedField data h)

/-- SAME original lower-level/slab carriers; NEW h is the height. The last
clause prescribes actual OLD F points for every time on both physical ends. -/
def PrescribedOriginalSlabProduct {a b : ℝ} (data : RawCancelPair (U:=U) g a b)
    (h : CappedCylinder (U:Set P)→ℝ) : Prop :=
  ∃ H : ({x : CappedCylinder (U:Set P)//g x=a} × {t : ℝ//t∈Icc a b}) ≃ₜ
      {x : CappedCylinder (U:Set P)//g x∈Icc a b},
    (∀ q, h (H q).val=q.2.val) ∧
    (∀ z, (H.symm z).2.val=h z.val) ∧
    (∀ q, q.2.val=a → (H q).val=q.1.val) ∧
    (∀ q, g (H q).val=a ↔ q.2.val=a) ∧
    (∀ q, g (H q).val=b ↔ q.2.val=b) ∧
    (∀ q, (H q).val∈range (bottom (U:Set P)) ↔ q.1.val∈range (bottom (U:Set P))) ∧
    (∀ q, (H q).val∈range (top (U:Set P)) ↔ q.1.val∈range (top (U:Set P))) ∧
    (∀ q, q.1.val∈range (bottom (U:Set P))∪range (top (U:Set P)) →
      (H q).val=data.F.flow (a-q.2.val) q.1.val)

def nativePrescribedEndSlabProductTarget : Prop :=
  ∀ (_D₀ : OriginalMorseData U g f₀ f₁) (a b : ℝ) (data : RawCancelPair (U:=U) g a b),
    ∃ h : CappedCylinder (U:Set P)→ℝ,
      RelativeCancelledHeight (g:=g) (f₀:=f₀) (f₁:=f₁) a b h ∧
      PrescribedOriginalSlabProduct data h

end Poincare4D.NativeRelativeCriticalSwap.PrescribedEndSlabTargets
