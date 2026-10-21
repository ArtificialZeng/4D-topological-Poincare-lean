import NativeFiniteDisjointCancelTarget
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Frozen original-data countable cancellation target. RawCancelPair and
BatchConclusion are the identical C2 types on the literal original W. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFiniteDisjointCancelTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}

/-- One smooth function simultaneously cancels an already selected locally
finite family of original pairs. Properness is derived, not assumed for g'. -/
def nativeLocallyFiniteCancelTarget : Prop :=
  ∀ (a b : ℕ→ℝ)
    (_data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (_hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (_disjoint : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (_locallyFinite : LocallyFinite (fun i => Icc (a i) (b i))),
    ∃ g' : CappedCylinder (U:Set P)→ℝ,
      BatchConclusion (g:=g) a b g' ∧ (IsProperMap g → IsProperMap g')

end Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelTargets

#check @Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelTargets.nativeLocallyFiniteCancelTarget
