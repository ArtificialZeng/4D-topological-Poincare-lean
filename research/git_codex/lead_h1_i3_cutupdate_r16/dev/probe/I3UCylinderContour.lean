import I3UContourComponent
import I3CInteriorCutWitness

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I5X

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem cylinder_cut_full_level :
    diskFrontierPreimage boundaryWitnessNeat cutWitnessResult.read = cutContour cutWitnessCircle := by
  ext z
  constructor
  · intro hz
    have h : witnessCoord 0 ((‖z‖ ^ 2 - 1/4) • witnessNormal +
        z 0 • EuclideanSpace.single (1 : Fin 4) 1 + z 1 • EuclideanSpace.single (2 : Fin 4) 1) = 0 := hz.2
    have hE : ‖z‖ ^ 2 - 1/4 = 0 := by
      simpa [witnessNormal,witnessCoord] using h
    have hR : ‖z‖ = 1/2 := by nlinarith [norm_nonneg z]
    refine ⟨mem_ball_zero_iff.mpr ?_,hz.2⟩
    change ‖z‖ < 3/4
    rw [hR]
    norm_num
  · exact fun hz => cut_contour_subset_level cutWitnessCircle hz

theorem cylinder_cut_has_one_contour :
    Nat.card (contourComponents boundaryWitnessNeat cutWitnessResult.read) = 1 := by
  obtain ⟨p,hp⟩ := cutWitnessCircle.connected_level.nonempty
  let q : contourComponents boundaryWitnessNeat cutWitnessResult.read :=
    ⟨cutContour cutWitnessCircle,p,cut_contour_subset_level cutWitnessCircle hp,
      (cut_contour_is_component cutWitnessCircle hp).symm⟩
  have only (r : contourComponents boundaryWitnessNeat cutWitnessResult.read) : q = r := by
    obtain ⟨u,hu,he⟩ := r.property
    have hc := cut_contour_is_component cutWitnessCircle (cylinder_cut_full_level ▸ hu)
    exact Subtype.ext ((he.trans hc).symm)
  let e : contourComponents boundaryWitnessNeat cutWitnessResult.read ≃ Fin 1 :=
    ⟨fun _ => 0,fun _ => q,only,fun _ => Subsingleton.elim _ _⟩
  rw [Nat.card_congr e]
  simp

end Poincare4D.H1.Handle.I3U
