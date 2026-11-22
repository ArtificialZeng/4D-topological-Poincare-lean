import I3CContourErasure
import I3CActualInteriorWindow

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport PlanarJordan
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

private theorem actual_cut_level_intersection {X : Set (W U)} {N : NeatFrontier U X}
    {B V : Set (W U)} {Q : DGP.AdmittedDisk N B V (Disk 2)} (G : DGP.RelativeDiskResult Q)
    (C : InteriorCutCircle N G.read) :
    diskFrontierPreimage N G.read ∩ C.closedCut =
      {z | z ∈ C.window ∧ N.ρ (G.read z) = N.c} := by
  let L := {z | z ∈ C.window ∧ N.ρ (G.read z) = N.c}
  let f := N.ρ ∘ G.read
  have hDiff : ContDiffOn ℝ ∞ f C.window := contMDiffOn_iff_contDiffOn.mp
    (N.smooth.comp_contMDiffOn (G.smooth.mono (fun _ hz => ball_subset_closedBall (C.window_in_disk hz))))
  have hR (z : Disk 2) (hz : z ∈ C.window) (h : f z = N.c) : fderiv ℝ f z ≠ 0 := by
    have hh := G.regular z (ball_subset_closedBall (C.window_in_disk hz)) h
    rwa [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds (C.window_in_disk hz))
      ball_subset_closedBall)] at hh
  obtain ⟨γ,hγ,hγL⟩ := exists_circle_embedding_of_isCompact_isConnected_regular_level
    (E := Disk 2) (f := f) (U := C.window) (a := N.c) (by simp [Disk]) C.open_window
    hDiff C.compact_level C.connected_level hR
  obtain ⟨F,hF,_,_⟩ := smooth_schoenflies hγ
  have he : F '' cutCircle = L := hF.trans hγL
  have hJ : Schoenflies.IsJordanCurve L := by
    rw [← he]
    exact isJordanCurve_image_sphere F.toHomeomorph 0 zero_lt_one
  have hC : C.closedCut = Schoenflies.inside L ∪ L :=
    (Schoenflies.IsRegionOf.inside L).closure_eq (Schoenflies.jordan_curve_theorem hJ)
  ext z
  constructor
  · rintro ⟨hz,hzC⟩
    rw [hC] at hzC
    exact hzC.resolve_left (fun h => C.inside_clear z h hz.2)
  · intro hz
    refine ⟨⟨ball_subset_closedBall (C.window_in_disk hz.1),hz.2⟩,?_⟩
    rw [hC]
    exact Or.inr hz

private theorem frontier_iff_level {X : Set (W U)} (N : NeatFrontier U X) (w : W U) :
    w ∈ frontier X ↔ N.ρ w = N.c := by
  have he := congrArg (fun A : Set (W U) => w ∈ A) (neat_frontier_eq N)
  exact ⟨Eq.mp he,Eq.mpr he⟩

/-- The supported interior cut reduces the actual contour count observed
on its unchanged disk read for every allowed result. -/
theorem isolated_interior_cut_strictly_decreases_observed_count {B X : Set (W U)}
    {N : NeatFrontier U X} (E : ExchangeGeometry B N) (hB : IsOpen B)
    (i : Fin E.presentation.count) [Finite (contourComponents N (E.disk i).read)]
    (C : InteriorCutCircle N (E.disk i).read) :
    ∃ M : InteriorExchange B N, M.site.disk = (E.disk i).read '' C.closedCut ∧
      ∀ r : M.Result,
        Nat.card (contourComponents r.neat (E.disk i).read) <
          Nat.card (contourComponents N (E.disk i).read) := by
  let F := (E.disk i).read
  let L := {z | z ∈ C.window ∧ N.ρ (F z) = N.c}
  obtain ⟨M,hM,_,hObs⟩ := isolated_exchange_of_actual_interior_cut E hB i C
  refine ⟨M,hM,?_⟩
  intro r
  have hZ := actual_cut_level_intersection (E.disk i) C
  have hIm (z : Disk 2) (hz : z ∈ cutDisk) : F z ∈ E.observed :=
    mem_iUnion.mpr ⟨i,mem_image_of_mem _ hz⟩
  have hCore (z : Disk 2) (hz : z ∈ cutDisk) : F z ∈ M.site.disk ↔ z ∈ C.closedCut := by
    rw [hM]
    constructor
    · rintro ⟨u,hu,he⟩
      have h := (E.disk i).injOn (ball_subset_closedBall (C.inside_in_disk hu)) hz he
      exact h ▸ hu
    · exact fun h => mem_image_of_mem F h
  have hEq : diskFrontierPreimage r.neat F = diskFrontierPreimage N F \ L := by
    ext z
    constructor
    · rintro ⟨hz,hr⟩
      have hnew := (frontier_iff_level r.neat (F z)).mpr hr
      have hold : F z ∈ frontier X \ M.site.disk :=
        (hObs r ▸ (show F z ∈ E.observed ∩ frontier r.tail from ⟨hIm z hz,hnew⟩)).2
      have hOld : z ∈ diskFrontierPreimage N F := ⟨hz,(frontier_iff_level N (F z)).mp hold.1⟩
      refine ⟨hOld,?_⟩
      intro hL
      have hf : z ∈ diskFrontierPreimage N F ∩ C.closedCut := by
        rw [hZ]
        exact hL
      exact hold.2 ((hCore z hz).mpr hf.2)
    · rintro ⟨hOld,hL⟩
      have hOldF : F z ∈ frontier X := (frontier_iff_level N (F z)).mpr hOld.2
      have hnCore : F z ∉ M.site.disk := by
        intro h
        apply hL
        change z ∈ {w | w ∈ C.window ∧ N.ρ (F w) = N.c}
        rw [← hZ]
        exact ⟨hOld,(hCore z hOld.1).mp h⟩
      have hnew : F z ∈ frontier r.tail :=
        ((hObs r).symm ▸ (show F z ∈ E.observed ∩ (frontier X \ M.site.disk) from
          ⟨hIm z hOld.1,hOldF,hnCore⟩)).2
      exact ⟨hOld.1,(frontier_iff_level r.neat (F z)).mp hnew⟩
  change Nat.card (contourComponentsOfSet (diskFrontierPreimage r.neat F)) <
    Nat.card (contourComponents N F)
  rw [hEq]
  exact interior_cut_erasure_has_strictly_fewer_components C

end Poincare4D.H1.Handle.I3C
