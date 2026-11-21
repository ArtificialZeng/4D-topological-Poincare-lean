import I3UContourComponent
import I3CInnermostCircle

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}

/-- The interior update counter-instance has exactly the supplied closed
contour. In particular its disk cannot satisfy the boundary-encounter premise. -/
theorem interior_counter_state_misses_boundary
    (S : ExchangeState B n N) (hOne : S.complexity = 1)
    (i : Fin S.geometry.presentation.count) (C : InteriorCutCircle N (S.geometry.disk i).read) :
    (diskFrontierPreimage N (S.geometry.disk i).read).Nonempty ∧
      diskFrontierPreimage N (S.geometry.disk i).read ⊆ cutBall := by
  obtain ⟨p,hp⟩ := C.connected_level.1
  have hpZ := I3U.cut_contour_subset_level C hp
  have hSub := I3U.all_contours_agree_at_complexity_one S hOne
  refine ⟨⟨p,hpZ⟩,?_⟩
  intro z hz
  let pC : S.geometry.Components := ⟨i,_,p,hpZ,rfl⟩
  let zC : S.geometry.Components := ⟨i,_,z,hz,rfl⟩
  have hEq := congrArg (fun c : S.geometry.Components => c.2.val) (hSub.elim zC pC)
  change connectedComponentIn _ z = connectedComponentIn _ p at hEq
  rw [I3U.cut_contour_is_component C hp] at hEq
  have h := hEq ▸ mem_connectedComponentIn hz
  exact C.window_in_disk h.1

/-- The half update counter-instance supplies the boundary-cut branch
directly. Neither statement uses a comparison to the presentation marks. -/
theorem half_counter_state_supplies_selection (S : ExchangeState B n N)
    (C : BoundaryCut S.geometry) :
    SettledExchange n X ∨
      (∃ i : Fin S.geometry.presentation.count, Nonempty (InteriorCutCircle N (S.geometry.disk i).read)) ∨
      Nonempty (BoundaryCut S.geometry) :=
  Or.inr (Or.inr ⟨C⟩)

end Poincare4D.H1.Handle.I3C
