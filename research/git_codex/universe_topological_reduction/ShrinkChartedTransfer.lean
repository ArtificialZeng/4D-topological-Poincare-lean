import CompactChartedSmall
import Mathlib.Topology.Instances.Shrink
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homotopy.Equiv

noncomputable section

open scoped ContinuousMap

namespace Poincare4D.UniverseTopologicalReduction

universe u v w

/-- The genuine Shrink homeomorphism transports the original atlas, not new geometry. -/
@[instance_reducible]
def shrinkChartedSpace (H : Type v) (M : Type u)
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [Small.{v} M] : ChartedSpace H (Shrink.{v} M) :=
  (Shrink.homeomorph M).chartedSpace

/-- Genuine sphere-homotopy data transfers through the same actual homeomorphism. -/
def shrinkHomotopyEquiv {M : Type u} {S : Type w}
    [TopologicalSpace M] [TopologicalSpace S] [Small.{v} M]
    (h : M ≃ₕ S) : Shrink.{v} M ≃ₕ S :=
  (Shrink.homeomorph M).symm.toHomotopyEquiv.trans h

/-- A theorem for small-universe charted spaces applies to any compact original space.
The asserted homeomorphism is obtained by composition with the genuine Shrink homeomorphism. -/
theorem lift_compact_charted_homeomorph
    (H : Type v) (S : Type w) [TopologicalSpace H] [TopologicalSpace S]
    (solve : ∀ (N : Type v) [TopologicalSpace N] [T2Space N]
      [ChartedSpace H N], (N ≃ₕ S) → Nonempty (N ≃ₜ S))
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] [CompactSpace M] (h : M ≃ₕ S) :
    Nonempty (M ≃ₜ S) := by
  let : Small.{v} M := compactChartedSpace_small H M
  let e : M ≃ₜ Shrink.{v} M := Shrink.homeomorph M
  let : T2Space (Shrink.{v} M) := e.t2Space
  let : ChartedSpace H (Shrink.{v} M) := shrinkChartedSpace H M
  obtain ⟨f⟩ := solve (Shrink.{v} M) (shrinkHomotopyEquiv h)
  exact ⟨e.trans f⟩

/-- Both original compactness and Hausdorff separation are available on the genuine Shrink. -/
theorem shrink_compact_t2 (H : Type v) (M : Type u)
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] [T2Space M] :
    let : Small.{v} M := compactChartedSpace_small H M
    CompactSpace (Shrink.{v} M) ∧ T2Space (Shrink.{v} M) := by
  let : Small.{v} M := compactChartedSpace_small H M
  exact ⟨(Shrink.homeomorph M).compactSpace, (Shrink.homeomorph M).t2Space⟩

end Poincare4D.UniverseTopologicalReduction
