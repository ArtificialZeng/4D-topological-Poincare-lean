import NativeFiniteDisjointCancelTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeFiniteRelativeCancelTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFiniteDisjointCancelTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The old finite-batch output together with literal equality on BOTH
original physical ends, including heights inside the original open windows. -/
def RelativeBatchConclusion {ι : Type} (a b : ι→ℝ)
    (g' : CappedCylinder (U:Set P)→ℝ) : Prop :=
  BatchConclusion (g:=g) a b g' ∧
  EqOn g' g (range (bottom (U:Set P))∪range (top (U:Set P)))

/-- Exact actual critical set and actual Morse index at every remaining
original critical point. No endpoint regularity is assumed in the raw Target. -/
def CriticalBatchConclusion {ι : Type} (a b : ι→ℝ)
    (g' : CappedCylinder (U:Set P)→ℝ) : Prop :=
  RelativeBatchConclusion (g:=g) a b g' ∧
  (∀ x, IsCriticalPointAt fiveModel g' x ↔
    IsCriticalPointAt fiveModel g x ∧ g x∉(⋃ i, Ioo (a i) (b i))) ∧
  ∀ x, IsCriticalPointAt fiveModel g x → g x∉(⋃ i, Ioo (a i) (b i)) →
    morseIndex fiveModel g' x=morseIndex fiveModel g x

def nativeFiniteRelativeCancelTarget : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ι→ℝ)
    (_data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (_hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (_hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))),
    ∃ g' : CappedCylinder (U:Set P)→ℝ, RelativeBatchConclusion (g:=g) a b g'

def nativeFiniteCriticalSetTarget : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ι→ℝ)
    (_data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (_hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (_hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))),
    ∃ g' : CappedCylinder (U:Set P)→ℝ, CriticalBatchConclusion (g:=g) a b g'

end Poincare4D.NativeRelativeCriticalSwap.NativeFiniteRelativeCancelTargets
