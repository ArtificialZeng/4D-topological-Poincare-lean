import CancelOriginalMorseTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFiniteDisjointCancelTargets NativeLocallyFiniteCancelCore
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Raw Final after the exact root supplier landed: no temporary open-end or
successful-modification premise, and the actual countable assembly is retained. -/
def cancelOriginalMorseTarget : Prop :=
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
