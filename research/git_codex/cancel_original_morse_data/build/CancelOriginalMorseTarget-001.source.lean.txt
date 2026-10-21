import NativeLocallyFiniteCancelFinal
import ActualMorseInputs
import Mathlib.Topology.Order.Compact

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFiniteDisjointCancelTargets NativeLocallyFiniteCancelCore
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Local OUTPUTS, never additional raw-family hypotheses in the Finals. -/
def LocalOutputs (g : CappedCylinder (U:Set P)→ℝ) (a b : ℕ→ℝ)
    (f : ℕ→CappedCylinder (U:Set P)→ℝ) : Prop :=
  (∀ i, ModifiedWithin g (a i) (b i) (f i)) ∧
  (∀ i, MorseStrip fiveModel (f i) (a i) (b i)) ∧
  ∀ i x, f i x∈Ioo (a i) (b i) → ¬IsCriticalPointAt fiveModel (f i) x

/-- Full ambient preservation of the literal assembled function. -/
structure AmbientPreserved (g h : CappedCylinder (U:Set P)→ℝ) (a b : ℕ→ℝ) : Prop where
  smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ h
  proper : IsProperMap h
  sublevels : ∀ c : ℝ, IsCompact {x | h x≤c}
  critical : ∀ x, IsCriticalPointAt nativeModel h x ↔
    IsCriticalPointAt nativeModel g x ∧ ∀ i, g x∉Ioo (a i) (b i)
  germ : ∀ x, IsCriticalPointAt nativeModel h x → h=ᶠ[𝓝 x] g
  morse : ∀ x, IsCriticalPointAt nativeModel h x → IsNondegenerateCriticalPointAt nativeModel h x
  finite : ∀ K : Set (CappedCylinder (U:Set P)), IsCompact K →
    {x | x∈K ∧ IsCriticalPointAt nativeModel h x}.Finite

/-- Temporary exact supplier request. Root must supply the genuine open-end
single-pair producer; pointwise equality of physical-end values is insufficient. -/
def singlePairOpenEndTarget : Prop :=
  ∀ (a b : ℝ) (data : RawCancelPair (U:=U) g a b),
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g →
    ∃ h : CappedCylinder (U:Set P)→ℝ,
      ModifiedWithin g a b h ∧ MorseStrip fiveModel h a b ∧
      (∀ x, h x∈Ioo a b → ¬IsCriticalPointAt fiveModel h x) ∧
      ∃ O : Set (CappedCylinder (U:Set P)), IsOpen O ∧
        range (bottom (U:Set P)) ∪ range (top (U:Set P)) ⊆ O ∧ EqOn h g O

/-- Raw checkpoint1: no lower-bound or successful-modification input. -/
def cancelSublevelsTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁) (a b : ℕ→ℝ)
    (data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hlf : LocallyFinite (fun i => Icc (a i) (b i))),
    ∃ f : ℕ→CappedCylinder (U:Set P)→ℝ,
      LocalOutputs g a b f ∧ BatchConclusion (g:=g) a b (assemble g f) ∧
      IsProperMap (assemble g f) ∧ ∀ c : ℝ, IsCompact {x | assemble g f x≤c}

/-- Raw checkpoint2: same actual assembly, full ambient critical/Morse control. -/
def cancelAmbientTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁) (a b : ℕ→ℝ)
    (data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hlf : LocallyFinite (fun i => Icc (a i) (b i))),
    ∃ f : ℕ→CappedCylinder (U:Set P)→ℝ,
      LocalOutputs g a b f ∧ BatchConclusion (g:=g) a b (assemble g f) ∧
      AmbientPreserved g (assemble g f) a b

/-- Raw checkpoint3 Core: ONE visible missing per-pair open-neighbourhood
Prop. The output is the existing literal OriginalMorseData, not a substitute. -/
def cancelOriginalMorseCoreTarget : Prop :=
  singlePairOpenEndTarget (U:=U) (g:=g) →
  ∀ (D₀ : OriginalMorseData U g f₀ f₁) (a b : ℕ→ℝ)
    (data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hlf : LocallyFinite (fun i => Icc (a i) (b i))),
    ∃ f : ℕ→CappedCylinder (U:Set P)→ℝ,
      LocalOutputs g a b f ∧ BatchConclusion (g:=g) a b (assemble g f) ∧
      AmbientPreserved g (assemble g f) a b ∧
      Nonempty (OriginalMorseData U (assemble g f) f₀ f₁) ∧
      ∃ O : Set (CappedCylinder (U:Set P)), IsOpen O ∧
        range (bottom (U:Set P)) ∪ range (top (U:Set P)) ⊆ O ∧ EqOn (assemble g f) g O

end Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse
