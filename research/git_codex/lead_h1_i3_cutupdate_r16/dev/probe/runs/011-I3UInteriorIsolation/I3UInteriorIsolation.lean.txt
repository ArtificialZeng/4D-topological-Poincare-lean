import I3UCutChecks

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

def observedDiskBoundaries {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) : Set (W U) :=
  ⋃ j, (E.disk j).read '' cutCircle

theorem observed_disk_boundaries_compact {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) : IsCompact (observedDiskBoundaries E) := by
  apply isCompact_iUnion
  intro j
  exact (isCompact_sphere (0 : Disk 2) 1).image_of_continuousOn
    ((E.disk j).smooth.continuousOn.mono sphere_subset_closedBall)

theorem cut_image_misses_observed_boundaries {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (i : Fin E.presentation.count)
    (C : InteriorCutCircle N (E.disk i).read) :
    Disjoint ((E.disk i).read '' C.closedCut) (observedDiskBoundaries E) := by
  apply disjoint_left.mpr
  intro x hx hB
  obtain ⟨j,hj⟩ := mem_iUnion.mp hB
  by_cases h : i = j
  · subst j
    exact disjoint_left.mp (cut_image_misses_source_boundary E i C) hx hj
  · exact disjoint_left.mp (E.disjoint h)
      (image_mono (C.inside_in_disk.trans ball_subset_closedBall) hx)
      (image_mono sphere_subset_closedBall hj)

private theorem mode_eq_of_shared_core {B X : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} (Q : InteriorDiskRequest B X N mode) (M : InteriorExchange B N)
    (h : M.site.disk = Q.seed '' cutDisk) : M.mode = mode := by
  have hxD : Q.seed 0 ∈ M.site.disk := h.symm ▸ mem_image_of_mem _ (mem_closedBall_self zero_le_one)
  have hMode : Q.seed 0 ∈ coreSide X mode := Q.side (mem_ball_self zero_lt_one)
  have hNotF : Q.seed 0 ∉ frontier X := by
    cases mode
    · intro hz
      exact hMode (Eq.mpr (congrArg (fun T : Set (W U) => Q.seed 0 ∈ T) N.eq)
        (N.frontier_subset hz).ge)
    · exact fun hz => hz.2 hMode
  obtain ⟨z,hz,he⟩ := hxD
  have hM : Q.seed 0 ∈ coreSide X M.mode :=
    he ▸ M.site.side ⟨z,⟨hz,fun ha => hNotF (he ▸ M.site.attaching ⟨z,ha,rfl⟩)⟩,rfl⟩
  cases hmode : M.mode <;> cases mode
  · rfl
  · rw [hmode] at hM
    exact (hM (interior_subset hMode)).elim
  · rw [hmode] at hM
    exact (hMode (interior_subset hM)).elim
  · rfl

/-- The exact interior exchange can be supported away from every marked
boundary and every surviving old frontier point of the observed reads. -/
theorem isolated_signed_interior_exchange {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (hB : IsOpen B) (i : Fin E.presentation.count)
    (C : InteriorCutCircle N (E.disk i).read) (mode : Mode)
    (Q : InteriorDiskRequest B X N mode)
    (hQ : Q.seed '' cutDisk = (E.disk i).read '' C.closedCut) :
    ∃ M : InteriorExchange B N, M.mode = mode ∧ M.site.disk = Q.seed '' cutDisk ∧
      closure M.window ⊆ interiorStratum U ∧
      Disjoint (observedDiskBoundaries E) (closure M.window) ∧
      (E.observed ∩ closure M.window ⊆ M.site.disk ∪ exchangeSafe M.mode X) ∧
      ∀ r : M.Result,
        E.observed ∩ frontier r.tail = E.observed ∩ (frontier X \ M.site.disk) := by
  obtain ⟨M,hD,hClear,_⟩ := isolated_exchange_of_actual_interior_cut E hB i C
  have hActual : M.site.disk = Q.seed '' cutDisk := hD.trans hQ.symm
  have hMode := mode_eq_of_shared_core Q M hActual
  have hCompact : IsCompact M.site.disk := by
    rw [hActual]
    exact (isCompact_closedBall (0 : Disk 2) 1).image Q.continuous
  let V := M.window ∩ (interiorStratum U \ observedDiskBoundaries E)
  have hV : IsOpen V := M.open_window.inter
    (DGP.interior_open.sdiff (observed_disk_boundaries_compact E).isClosed)
  have hSV : M.site.disk ⊆ V := by
    intro x hx
    refine ⟨M.disk_in hx,?_⟩
    refine ⟨?_,fun h => disjoint_left.mp (cut_image_misses_observed_boundaries E i C) (hD ▸ hx) h⟩
    rw [hActual] at hx
    exact Q.stratum.image_subset hx
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let : LocallyCompactSpace (W U) := (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace
  obtain ⟨O,hO,hDO,hOV,_⟩ := exists_open_between_and_isCompact_closure hCompact hV hSV
  let M' : InteriorExchange B N := { M with
    window := O
    open_window := hO
    disk_in := hDO
    band_in := subset_closure.trans (hOV.trans (inter_subset_left.trans M.band_in)) }
  have hClear' : E.observed ∩ closure M'.window ⊆ M'.site.disk ∪ exchangeSafe M'.mode X :=
    fun _ h => hClear ⟨h.1,subset_closure (hOV h.2).1⟩
  exact ⟨M',hMode,hActual,fun _ h => (hOV h).2.1,
    disjoint_left.mpr (fun _ hx hy => (hOV hy).2.2 hx),hClear',
    fun r => M'.frontier_on_isolated_disks r hClear'⟩

end Poincare4D.H1.Handle.I3U
