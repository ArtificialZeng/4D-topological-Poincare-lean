import ActualMorseInputs
import NativeOpenEndPairTarget
import ActualNativeSlabProductsSupplier

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelledNativeSlabTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFiniteDisjointCancelTargets NativeRegularSlabProduct
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

def nativeOriginalEndBandRegularTarget : Prop :=
  ∀ (_D₀ : OriginalMorseData U g f₀ f₁) (a b : ℝ) (_pair : RawCancelPair (U:=U) g a b),
    (∀ x, f₀ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x) ∧
    (∀ x, f₁ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)

/-- Existing entire-native-slab product, with all its true field/flow clauses,
for a cancelled height on the SAME capped cylinder. -/
def CancelledSlabData (a b : ℝ) (h : CappedCylinder (U:Set P)→ℝ) : Prop :=
  ModifiedWithin g a b h ∧
  ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ h ∧
  (∀ c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | h x≤c}) ∧
  (∀ x : P, h (bottom (U:Set P) x)=f₀ x) ∧
  (∀ x : U, h (top (U:Set P) x)=f₁ x) ∧
  (∀ x, h x∈Icc a b → ¬IsCriticalPointAt nativeModel h x) ∧
  HasNativeRegularSlabProduct U h a b

/-- Geometry is on the literal ORIGINAL g carrier and original lower level.
Its height coordinate is h. Physical-end faces are preserved setwise. -/
def OriginalSlabProduct (a b : ℝ) (h : CappedCylinder (U:Set P)→ℝ) : Prop :=
  ∃ H : ({x : CappedCylinder (U:Set P)//g x=a} × {t : ℝ//t∈Icc a b}) ≃ₜ
      {x : CappedCylinder (U:Set P)//g x∈Icc a b},
    (∀ q, h (H q).val=q.2.val) ∧
    (∀ z, (H.symm z).2.val=h z.val) ∧
    (∀ q, q.2.val=a → (H q).val=q.1.val) ∧
    (∀ q, g (H q).val=a ↔ q.2.val=a) ∧
    (∀ q, g (H q).val=b ↔ q.2.val=b) ∧
    (∀ q, (H q).val∈range (bottom (U:Set P)) ↔ q.1.val∈range (bottom (U:Set P))) ∧
    (∀ q, (H q).val∈range (top (U:Set P)) ↔ q.1.val∈range (top (U:Set P)))

def nativeCancelledSlabDataTarget : Prop :=
  ∀ (_D₀ : OriginalMorseData U g f₀ f₁) (a b : ℝ) (_pair : RawCancelPair (U:=U) g a b),
    ∃ h : CappedCylinder (U:Set P)→ℝ, CancelledSlabData (g:=g) (f₀:=f₀) (f₁:=f₁) a b h

def nativeCancelledOriginalSlabProductTarget : Prop :=
  ∀ (_D₀ : OriginalMorseData U g f₀ f₁) (a b : ℝ) (_pair : RawCancelPair (U:=U) g a b),
    ∃ h : CappedCylinder (U:Set P)→ℝ,
      CancelledSlabData (g:=g) (f₀:=f₀) (f₁:=f₁) a b h ∧ OriginalSlabProduct (g:=g) a b h

end Poincare4D.NativeRelativeCriticalSwap.CancelledNativeSlabTargets
