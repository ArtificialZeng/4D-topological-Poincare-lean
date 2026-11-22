import I5XStatements
import H1I2CompactFrontier

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem ambientContractionsTarget_holds (R : OriginalRealization U) :
    ambientContractionsTarget R := by
  classical
  intro m h X hX hdeep G
  have hfamily (i : Fin G.count) :
      ∃ F : (G.ambient i).Homotopy (.refl (G.base i).val),
        ∀ z, F z ∉ R.exhaustion m := by
    apply (R.control m).2.2.1 _ (G.ambient i)
    intro t ht
    have hsrc : R.inputs.level (m+1) < R.function (G.ambient i t) :=
      hdeep (hX.frontier_subset (G.loop i t).property)
    rw [R.exhaustion_eq] at ht
    exact (not_le.mpr hsrc) ht
  choose F hF using hfamily
  have hc : IsCompact (⋃ i, range (F i)) :=
    isCompact_iUnion (fun i => isCompact_range (F i).continuous)
  obtain ⟨k, hk⟩ := R.exhaustion.exists_superset_of_isCompact hc
  refine ⟨max h (k+1), le_max_left _ _, F, ?_⟩
  intro i z
  have hlo := hF i z
  have hhi := hk (mem_iUnion.mpr ⟨i, mem_range_self z⟩)
  rw [R.exhaustion_eq] at hlo hhi
  have hkb : k < max h (k+1) := (Nat.lt_succ_self k).trans_le (le_max_right _ _)
  exact ⟨not_le.mp hlo, lt_of_le_of_lt hhi (level_strictMono R hkb)⟩

theorem isOpen_band (R : OriginalRealization U) (m b : ℕ) :
    IsOpen (band R m b) :=
  (isOpen_lt continuous_const R.data.smooth.continuous).inter
    (isOpen_lt R.data.smooth.continuous continuous_const)

theorem isCompact_closure_band (R : OriginalRealization U) (m b : ℕ) :
    IsCompact (closure (band R m b)) := by
  apply (R.exhaustion.isCompact b).of_isClosed_subset isClosed_closure
  refine closure_minimal (fun x hx => ?_) (R.exhaustion.isCompact b).isClosed
  rw [R.exhaustion_eq]
  exact hx.2.le

end Poincare4D.H1.Handle.I5X
