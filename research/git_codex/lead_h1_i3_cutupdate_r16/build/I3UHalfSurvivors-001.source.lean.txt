import I3UHalfIsolation
import I3UInteriorRegular

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3DiskSource

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A disk entirely off the support keeps every contour and its regularity. -/
theorem disk_survives_off_exchange {B V X Y O : Set (W U)}
    {N : NeatFrontier U X} {L : NeatFrontier U Y}
    (h : Y \ O = X \ O) {Q : DGP.AdmittedDisk N B V (Disk 2)}
    (G : DGP.RelativeDiskResult Q)
    (hDisj : Disjoint (G.read '' cutDisk) (closure O)) :
    diskFrontierPreimage L G.read = diskFrontierPreimage N G.read ∧
      DiskRegularAt L G.read := by
  have hNo (z : Disk 2) (hz : z ∈ cutDisk) : G.read z ∉ closure O :=
    fun h => disjoint_left.mp hDisj (mem_image_of_mem _ hz) h
  constructor
  · rw [diskFrontierPreimage_eq (N := L),diskFrontierPreimage_eq (N := N)]
    ext z
    constructor
    · exact fun ⟨hz,hf⟩ => ⟨hz,(frontier_eq_off_exchange_closure h _ (hNo z hz)).mpr hf⟩
    · exact fun ⟨hz,hf⟩ => ⟨hz,(frontier_eq_off_exchange_closure h _ (hNo z hz)).mp hf⟩
  · intro z hz hl
    have hY : G.read z ∈ frontier Y := by rwa [neat_frontier_eq L]
    have hX := (frontier_eq_off_exchange_closure h _ (hNo z hz)).mpr hY
    exact scalar_regularity_within_off_exchange h
      ((G.smooth z hz).mdifferentiableWithinAt (by simp)) (DGP.disk_uniqueMDiff z hz) hX (hNo z hz)
      (G.regular z hz (by simpa only [neat_frontier_eq N,mem_ofPred_eq] using hX))

/-- Result-by-result, untouched disks admit the same read, and the lower
boundary of the selected disk remains strictly inside the tail. -/
theorem unchanged_marked_reads_after_half {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCut E) (M : HalfExchange B N) (r : M.Result)
    (hOther : ∀ j, j ≠ C.i → Disjoint ((E.disk j).read '' cutDisk) (closure M.window))
    (hLower : Disjoint (range (lowerBoundaryRead E C.i)) (closure M.window)) :
    (∀ j, j ≠ C.i → diskFrontierPreimage r.neat (E.disk j).read =
      diskFrontierPreimage N (E.disk j).read ∧ DiskRegularAt r.neat (E.disk j).read) ∧
      ∀ t : unitInterval, r.neat.c < r.neat.ρ (lowerBoundaryRead E C.i t) := by
  refine ⟨fun j hj => disk_survives_off_exchange r.outside (E.disk j) (hOther j hj),?_⟩
  intro t
  exact (strict_level_eq_off_exchange_closure N r.neat r.outside
    (fun ho => disjoint_left.mp hLower (mem_range_self t) ho)).mp ((E.boundary C.i).lower_strict t)

end Poincare4D.H1.Handle.I3U
