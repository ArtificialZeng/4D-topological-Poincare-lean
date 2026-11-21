import I3CExchangeCloseBoundary
import I3CActualInteriorWindow
import I3CInteriorCutWitness

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem closed_cut_misses_source_boundary {X : Set (W U)} {N : NeatFrontier U X}
    {f : Disk 2 → W U} (C : InteriorCutCircle N f) :
    Disjoint C.closedCut cutCircle := by
  apply disjoint_left.mpr
  intro z hz hs
  exact (mem_ball_zero_iff.mp (C.inside_in_disk hz)).ne (mem_sphere_zero_iff_norm.mp hs)

theorem cut_image_misses_source_boundary {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (i : Fin E.presentation.count)
    (C : InteriorCutCircle N (E.disk i).read) :
    Disjoint ((E.disk i).read '' C.closedCut) ((E.disk i).read '' cutCircle) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  have hxy := (E.disk i).injOn (ball_subset_closedBall (C.inside_in_disk hx))
    (sphere_subset_closedBall hy) h.symm
  exact disjoint_left.mp (closed_cut_misses_source_boundary C) hx (hxy.symm ▸ hy)

theorem state_complexity_positive_of_level {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (i : Fin S.geometry.presentation.count)
    {z : Disk 2} (hz : z ∈ diskFrontierPreimage N (S.geometry.disk i).read) :
    0 < S.complexity :=
  Nat.card_pos_iff.mpr ⟨⟨⟨i,⟨_,z,hz,rfl⟩⟩⟩,S.finite_contours⟩

theorem interior_cut_forces_positive_complexity {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (i : Fin S.geometry.presentation.count)
    (C : InteriorCutCircle N (S.geometry.disk i).read) :
    0 < S.complexity := by
  obtain ⟨z,hz⟩ := C.connected_level.nonempty
  exact state_complexity_positive_of_level S i
    ⟨ball_subset_closedBall (C.window_in_disk hz.1),hz.2⟩

theorem boundary_cut_forces_positive_complexity {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (C : BoundaryCut S.geometry) :
    0 < S.complexity :=
  state_complexity_positive_of_level S C.i (C.curved_level 0)

theorem all_contours_agree_at_complexity_one {B X : Set (W U)}
    {N : NeatFrontier U X} {n : ℕ} (S : ExchangeState B n N)
    (h : S.complexity = 1) : Subsingleton S.geometry.Components :=
  (Nat.card_eq_one_iff_unique.mp h).1

theorem strictly_smaller_than_one_is_settled {B X Y : Set (W U)} {N : NeatFrontier U X}
    {NY : NeatFrontier U Y} {n : ℕ} (S : ExchangeState B n N) (T : ExchangeState B n NY)
    (h : S.complexity = 1) (hLT : T.complexity < S.complexity) : SettledExchange n Y := by
  apply exchange_state_settled_of_zero T
  omega

/-- The exact existing cylinder request has a strictly internal contour and an actual result. -/
theorem cylinder_internal_cut_nonvacuity :
    ∃ M : InteriorExchange univ I5X.boundaryWitnessNeat,
      M.site.disk = cutWitnessResult.read '' cutWitnessCircle.closedCut ∧ Nonempty M.Result :=
  cut_witness_has_literal_exchange_result

end Poincare4D.H1.Handle.I3U
