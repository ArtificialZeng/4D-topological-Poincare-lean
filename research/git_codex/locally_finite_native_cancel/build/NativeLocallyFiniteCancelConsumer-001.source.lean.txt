import NativeLocallyFiniteCancelFinal

/-! Exact frozen Target plus expanded original D_i/F_i/good/chart/gap consumer.
The expanded consumer exposes the full countable conclusion and properness. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelConsumer
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFiniteDisjointCancelTargets NativeLocallyFiniteCancelTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

theorem exactRawConsumer : nativeLocallyFiniteCancelTarget (P:=P) (U:=U) (g:=g) :=
  NativeLocallyFiniteCancelFinal.nativeLocallyFiniteCancelTarget_holds

/-- All original raw per-pair fields and all batch conclusions expanded.
There is no successful-modification/reach/Flow hypothesis in this consumer. -/
theorem expandedRawConsumer
    (a b : ℕ→ℝ) (p q : ℕ→CappedCylinder (U:Set P))
    (D : ∀ i, GradientLikeStrip fiveModel g (a i) (b i) {p i,q i})
    (F : ∀ i, RelativeGradientFlow (D i))
    (hp : ∀ i, p i∈({p i,q i}:Finset (CappedCylinder (U:Set P))))
    (hq : ∀ i, q i∈({p i,q i}:Finset (CappedCylinder (U:Set P))))
    (ε : ℕ→ℝ) (hε : ∀ i, 0<ε i)
    (hgood : ∀ i, (F i).nativeGoodPairAt (ε i) (p i) (q i) (hp i) (hq i))
    (hchart : ∀ i r hr, ((D i).chart r hr).r₀^2<2*ε i ∧ 8*ε i<(D i).rm r hr^2)
    (hgap : ∀ i, g (p i)+2*ε i<g (q i))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hlf : LocallyFinite (fun i => Icc (a i) (b i))) :
    ∃ g' : CappedCylinder (U:Set P)→ℝ,
      (ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g' ∧
      EqOn g' g (g ⁻¹' (⋃ i, Ioo (a i) (b i)))ᶜ ∧
      (∀ i, g' ⁻¹' Ioo (a i) (b i)=g ⁻¹' Ioo (a i) (b i) ∧
        g' ⁻¹' Icc (a i) (b i)=g ⁻¹' Icc (a i) (b i)) ∧
      (∀ i, MorseStrip fiveModel g' (a i) (b i)) ∧
      ∀ x, g' x∈(⋃ i, Ioo (a i) (b i)) → ¬ IsCriticalPointAt fiveModel g' x) ∧
      (IsProperMap g → IsProperMap g') := by
  let data : ∀ i, RawCancelPair (U:=U) g (a i) (b i) := fun i =>
    { p := p i, q := q i, D := D i, F := F i, hp := hp i, hq := hq i,
      ε := ε i, hε := hε i, good := hgood i, chart := hchart i, gap := hgap i }
  exact NativeLocallyFiniteCancelFinal.nativeLocallyFiniteCancelTarget_holds a b data hg hd hlf

end Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelConsumer

#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelConsumer.exactRawConsumer
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelConsumer.expandedRawConsumer
