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

private theorem frontier_eq_on_open_unaffected {X Y T O : Set (W U)}
    (hT : IsOpen T) (hDisj : Disjoint T O) (hOutside : Y \ O = X \ O) :
    frontier Y ∩ T = frontier X ∩ T := by
  have he : Y ∩ T = X ∩ T := by
    ext z
    constructor
    · rintro ⟨hz,hzT⟩
      exact ⟨(hOutside ▸ (show z ∈ Y \ O from
        ⟨hz,fun hzO => disjoint_left.mp hDisj hzT hzO⟩)).1,hzT⟩
    · rintro ⟨hz,hzT⟩
      exact ⟨(hOutside.symm ▸ (show z ∈ X \ O from
        ⟨hz,fun hzO => disjoint_left.mp hDisj hzT hzO⟩)).1,hzT⟩
  rw [← frontier_inter_open_inter hT,he,frontier_inter_open_inter hT]

/-- Choose the half index-one window without touching any other embedded
marked disk. Their frontier observations are unchanged for every result. -/
theorem isolated_half_exchange_of_boundary_cut {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (hB : IsOpen B) (C : BoundaryCut E) :
    ∃ M : HalfExchange B N,
      M.side = (E.presentation.mark C.i).side ∧
      M.site.disk = (E.boundary C.i).upper '' Icc C.a C.d ∧
      (∀ j, j ≠ C.i → Disjoint ((E.disk j).read '' cutDisk) (closure M.window)) ∧
      ∀ (r : M.Result) j, j ≠ C.i →
        diskFrontierPreimage r.neat (E.disk j).read = diskFrontierPreimage N (E.disk j).read := by
  obtain ⟨M,hSide,hDisk⟩ := C.supplies_half_index_one hB
  let Bad : Set (W U) := ⋃ j : {j : Fin E.presentation.count // j ≠ C.i}, (E.disk j.val).read '' cutDisk
  have hBad : IsCompact Bad :=
    isCompact_iUnion (fun j => (isCompact_closedBall (0 : Disk 2) 1).image_of_continuousOn
      (E.disk j.val).smooth.continuousOn)
  have hCore : M.site.disk ⊆ (E.disk C.i).read '' cutDisk := by
    rw [hDisk]
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨C.edge ⟨t,ht⟩,sphere_subset_closedBall (C.edge_on_circle ⟨t,ht⟩),C.edge_read ⟨t,ht⟩⟩
  have hClear : Disjoint M.site.disk Bad := by
    rw [disjoint_left]
    intro z hz hzB
    obtain ⟨j,hj⟩ := mem_iUnion.mp hzB
    exact disjoint_left.mp (E.disjoint j.property.symm) (hCore hz) hj
  have hCoreK : IsCompact M.site.disk := by
    rw [hDisk]
    exact isCompact_Icc.image (E.boundary C.i).upper_smooth.continuous
  have hGoal : M.site.disk ⊆ B \ Bad := fun _ hz =>
    ⟨M.band_in (M.disk_in hz),fun h => disjoint_left.mp hClear hz h⟩
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let : LocallyCompactSpace (W U) := (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace
  obtain ⟨O,hO,hCO,hOB,_⟩ := exists_open_between_and_isCompact_closure hCoreK
    (hB.sdiff hBad.isClosed) hGoal
  let M' : HalfExchange B N := { M with
    window := O
    open_window := hO
    disk_in := hCO
    band_in := fun _ hy => (hOB (subset_closure hy)).1 }
  have hOther (j : Fin E.presentation.count) (hj : j ≠ C.i) :
      Disjoint ((E.disk j).read '' cutDisk) (closure O) := by
    rw [disjoint_left]
    exact fun _ h h' => (hOB h').2 (mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)
  refine ⟨M',hSide,hDisk,hOther,?_⟩
  intro r j hj
  let T := (closure O)ᶜ
  have hT : IsOpen T := isClosed_closure.isOpen_compl
  have hDisj : Disjoint T O := disjoint_left.mpr (fun _ hz h => hz (subset_closure h))
  have hF := frontier_eq_on_open_unaffected hT hDisj r.outside
  have hRead (z : Disk 2) (hz : z ∈ cutDisk) : (E.disk j).read z ∈ T :=
    fun he => disjoint_left.mp (hOther j hj) (mem_image_of_mem _ hz) he
  have hLevel {Y : Set (W U)} (NY : NeatFrontier U Y) (w : W U) :
      w ∈ frontier Y ↔ NY.ρ w = NY.c := by
    have he := congrArg (fun S : Set (W U) => w ∈ S) (neat_frontier_eq NY)
    exact ⟨Eq.mp he,Eq.mpr he⟩
  ext z
  constructor
  · rintro ⟨hz,hzF⟩
    refine ⟨hz,?_⟩
    have hh : (E.disk j).read z ∈ frontier r.tail := (neat_frontier_eq r.neat).symm ▸ hzF
    exact (hLevel N _).mp (hF ▸ (show (E.disk j).read z ∈ frontier r.tail ∩ T from ⟨hh,hRead z hz⟩)).1
  · rintro ⟨hz,hzF⟩
    refine ⟨hz,?_⟩
    have hh : (E.disk j).read z ∈ frontier X := (neat_frontier_eq N).symm ▸ hzF
    exact (hLevel r.neat _).mp (hF.symm ▸ (show (E.disk j).read z ∈ frontier X ∩ T from ⟨hh,hRead z hz⟩)).1

end Poincare4D.H1.Handle.I3C
