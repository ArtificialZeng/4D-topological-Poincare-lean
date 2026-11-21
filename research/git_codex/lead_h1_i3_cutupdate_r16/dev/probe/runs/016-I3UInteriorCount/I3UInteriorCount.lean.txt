import I3UInteriorIsolation
import I3UContourCount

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

theorem diskFrontierPreimage_eq {X : Set (W U)} {N : NeatFrontier U X} {f : Disk 2 → W U} :
    diskFrontierPreimage N f = cutDisk ∩ f ⁻¹' frontier X := by
  rw [neat_frontier_eq N]
  rfl

private theorem coreSide_not_frontier {X : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} {w : W U} (hw : w ∈ coreSide X mode) : w ∉ frontier X := by
  cases mode
  · intro hf
    apply hw
    rw [N.eq]
    exact (N.frontier_subset hf).ge
  · exact fun hf => hf.2 hw

/-- The geometric cut contains exactly its selected level component. -/
theorem cut_inter_level_eq_contour {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (hB : IsOpen B) (i : Fin E.presentation.count)
    (C : InteriorCutCircle N (E.disk i).read) :
    C.closedCut ∩ diskFrontierPreimage N (E.disk i).read = cutContour C := by
  let f := (E.disk i).read
  obtain ⟨mode,Q,hCut,hCircle⟩ := interior_request_of_actual_circle_cut (E.disk i) hB
    (fun _ hw => (E.inV i hw).2) C
  have hKC := C.inside_in_disk.trans ball_subset_closedBall
  ext z
  rw [diskFrontierPreimage_eq]
  constructor
  · rintro ⟨hz,_,hfz⟩
    have hw : f z ∈ Q.seed '' cutDisk := hCut.symm ▸ mem_image_of_mem f hz
    obtain ⟨u,hu,he⟩ := hw
    have hs : u ∈ cutCircle := by
      have hb := mem_closedBall_zero_iff.mp hu
      apply mem_sphere_zero_iff_norm.mpr
      exact hb.eq_of_not_lt (fun h =>
        coreSide_not_frontier (N := N) (Q.side (mem_ball_zero_iff.mpr h)) (he ▸ hfz))
    have hout : f z ∈ f '' cutContour C := hCircle ▸ ⟨u,hs,he⟩
    obtain ⟨v,hv,hvEq⟩ := hout
    exact ((E.disk i).injOn (cut_contour_subset_level C hv).1 (hKC hz) hvEq) ▸ hv
  · intro hz
    have hZ := cut_contour_subset_level C hz
    have hfC : f z ∈ Q.seed '' cutCircle := hCircle.symm ▸ mem_image_of_mem f hz
    have hfD : f z ∈ f '' C.closedCut := hCut ▸ image_mono sphere_subset_closedBall hfC
    obtain ⟨v,hv,he⟩ := hfD
    refine ⟨(E.disk i).injOn (hKC hv) hZ.1 he ▸ hv,?_⟩
    rw [← diskFrontierPreimage_eq]
    exact hZ

/-- On unchanged parameter disks the new frontier is the old one minus
the single selected contour. The intersection of a disk with the new
tail can have multiple components. -/
theorem preimages_after_isolated_interior {B X Y : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (hB : IsOpen B) {L : NeatFrontier U Y}
    (i : Fin E.presentation.count) (C : InteriorCutCircle N (E.disk i).read)
    (h : E.observed ∩ frontier Y =
      E.observed ∩ (frontier X \ (E.disk i).read '' C.closedCut)) :
    diskFrontierPreimage L (E.disk i).read =
        diskFrontierPreimage N (E.disk i).read \ cutContour C ∧
      ∀ j, j ≠ i → diskFrontierPreimage L (E.disk j).read =
        diskFrontierPreimage N (E.disk j).read := by
  have hobs (j : Fin E.presentation.count) {z : Disk 2} (hz : z ∈ cutDisk) :
      (E.disk j).read z ∈ frontier Y ↔
      (E.disk j).read z ∈ frontier X \ (E.disk i).read '' C.closedCut := by
    have hObs : (E.disk j).read z ∈ E.observed :=
      mem_iUnion.mpr ⟨j,mem_image_of_mem _ hz⟩
    exact ⟨fun hf => (h ▸ (show _ ∈ E.observed ∩ frontier Y from ⟨hObs,hf⟩)).2,
      fun hf => (h.symm ▸ (show _ ∈ _ ∩ (frontier X \ (E.disk i).read '' C.closedCut)
        from ⟨hObs,hf⟩)).2⟩
  have hCore (z : Disk 2) (hz : z ∈ cutDisk) :
      (E.disk i).read z ∈ (E.disk i).read '' C.closedCut ↔ z ∈ C.closedCut := by
    constructor
    · rintro ⟨v,hv,he⟩
      exact (E.disk i).injOn (ball_subset_closedBall (C.inside_in_disk hv)) hz he ▸ hv
    · exact mem_image_of_mem _
  constructor
  · ext z
    rw [diskFrontierPreimage_eq (N := L),diskFrontierPreimage_eq (N := N)]
    constructor
    · rintro ⟨hz,hf⟩
      obtain ⟨hOld,hNo⟩ := (hobs i hz).mp hf
      exact ⟨⟨hz,hOld⟩,fun hzC =>
        hNo ((hCore z hz).mpr ((cut_inter_level_eq_contour E hB i C).symm ▸ hzC).1)⟩
    · rintro ⟨⟨hz,hOld⟩,hNo⟩
      refine ⟨hz,(hobs i hz).mpr ⟨hOld,fun hcore => hNo ?_⟩⟩
      rw [← cut_inter_level_eq_contour E hB i C]
      exact ⟨(hCore z hz).mp hcore,(diskFrontierPreimage_eq (N := N)).symm ▸ ⟨hz,hOld⟩⟩
  · intro j hj
    ext z
    rw [diskFrontierPreimage_eq (N := L),diskFrontierPreimage_eq (N := N)]
    constructor
    · exact fun ⟨hz,hf⟩ => ⟨hz,((hobs j hz).mp hf).1⟩
    · rintro ⟨hz,hf⟩
      refine ⟨hz,(hobs j hz).mpr ⟨hf,?_⟩⟩
      intro hl
      exact disjoint_left.mp (E.disjoint hj) (mem_image_of_mem _ hz)
        (image_mono (C.inside_in_disk.trans ball_subset_closedBall) hl)

theorem survivor_contours_finite_and_smaller {B X Y : Set (W U)} {N : NeatFrontier U X}
    {n : ℕ} (S : ExchangeState B n N) (hB : IsOpen B) {L : NeatFrontier U Y}
    (i : Fin S.geometry.presentation.count) (C : InteriorCutCircle N (S.geometry.disk i).read)
    (h : S.geometry.observed ∩ frontier Y =
      S.geometry.observed ∩ (frontier X \ (S.geometry.disk i).read '' C.closedCut)) :
    let F := IndexedContours (fun j => diskFrontierPreimage L (S.geometry.disk j).read)
    Finite F ∧ Nat.card F < S.complexity := by
  obtain ⟨hI,hOther⟩ := preimages_after_isolated_interior S.geometry hB i C h
  obtain ⟨p,hp⟩ := C.connected_level.nonempty
  exact contour_count_strictly_drops (i := i) (cut_contour_subset_level C hp)
    S.finite_contours (hI.trans (by rw [cut_contour_is_component C hp])) hOther

end Poincare4D.H1.Handle.I3U
