import I3CActualInteriorWindow

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

private def signedCutSet (X D : Set (W U)) (mode : Mode) : Prop :=
  match mode with
  | .attach => ¬ D ⊆ X
  | .subtract => D ⊆ X

private theorem signedCutSet.request {B X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (Q : InteriorDiskRequest B X N mode) : signedCutSet X (Q.seed '' cutDisk) mode := by
  cases mode with
  | attach =>
      intro h
      have hz : (0 : Disk 2) ∈ cutBall := mem_ball_self zero_lt_one
      exact (Q.side hz) (h (mem_image_of_mem _ (ball_subset_closedBall hz)))
  | subtract =>
      rintro _ ⟨z,hz,rfl⟩
      by_cases h : z ∈ cutBall
      · exact interior_subset (Q.side h)
      · have hh : z ∈ cutCircle := mem_sphere_zero_iff_norm.mpr
          (le_antisymm (mem_closedBall_zero_iff.mp hz) (le_of_not_gt fun e => h (mem_ball_zero_iff.mpr e)))
        exact frontier_subset_closure.trans ((neat_isClosed N).closure_eq.subset)
          (Q.attaching hh)

private theorem signedCutSet.site {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (S : HandleSiteR2 X N mode) (hp : S.placement = .interior) :
    signedCutSet X S.disk mode := by
  cases mode with
  | attach =>
      intro h
      have hD : (0 : Disk S.k) ∈ coreDom S.placement S.k := by rw [hp]; simp [coreDom]
      have hA : (0 : Disk S.k) ∉ attachArc S.placement S.k := by rw [hp]; simp [attachArc]
      exact (S.side ⟨0,⟨hD,hA⟩,rfl⟩) (h (mem_image_of_mem _ hD))
  | subtract =>
      rintro _ ⟨z,hz,rfl⟩
      by_cases h : z ∈ attachArc S.placement S.k
      · exact frontier_subset_closure.trans ((neat_isClosed N).closure_eq.subset)
          (S.attaching ⟨z,h,rfl⟩)
      · exact interior_subset (S.side ⟨z,⟨hz,h⟩,rfl⟩)

private theorem signedCutSet.unique {X D : Set (W U)} {a b : Mode}
    (ha : signedCutSet X D a) (hb : signedCutSet X D b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (ha hb).elim
  · exact (hb ha).elim
  · rfl

/-- Every supplied request for the same literal cut has the exchange's sign.
The resulting supported site realizes that exact request at every handle result. -/
theorem isolated_exchange_of_requested_cut {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (hB : IsOpen B) (i : Fin E.presentation.count)
    (C : InteriorCutCircle N (E.disk i).read) {mode : Mode}
    (Q : InteriorDiskRequest B X N mode)
    (hCut : Q.seed '' cutDisk = (E.disk i).read '' C.closedCut) :
    ∃ M : InteriorExchange B N, M.mode = mode ∧ M.site.disk = Q.seed '' cutDisk ∧
      ∀ r : M.Result, E.observed ∩ frontier r.tail = E.observed ∩ (frontier X \ M.site.disk) := by
  obtain ⟨M,hM,_,hOut⟩ := isolated_exchange_of_actual_interior_cut E hB i C
  have hSame := hM.trans hCut.symm
  have hSite := signedCutSet.site M.site M.placement
  rw [hSame] at hSite
  have hMode := signedCutSet.unique hSite (signedCutSet.request Q)
  exact ⟨M,hMode,hSame,hOut⟩

end Poincare4D.H1.Handle.I3C
