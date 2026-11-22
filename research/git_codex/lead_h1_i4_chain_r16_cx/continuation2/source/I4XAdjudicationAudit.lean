import I4XRadialTube
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import Lean

open Lean Elab Command
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X.AdjudicationAudit
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

example (R : OriginalRealization U) :
    i4GeometryWR21 R = improvementGeometryIf R 3
      (fun n X => ComponentsMeetFrontier U (minusSide n) X) (seqProg (stepW i4Allowed)) := rfl

example (R : OriginalRealization U) :
    (∀ d, AdmissibleObstructedTail R d) → ¬ i4GeometryWR21 R :=
  not_i4GeometryWR21_of_obstructed_at_all_depths R

example (R : OriginalRealization U) (d : ℕ) :
    AdmissibleObstructedTail R d → ¬ I4GeometryAtDepth R d :=
  not_i4GeometryAtDepth_of_admissible_obstruction R

example (R : OriginalRealization U) (d : ℕ) :
    AdmissibleObstructedTail R d → ¬ ConnectingDiskImageLeaf R :=
  not_connectingDiskImageLeaf_of_admissible_obstruction R

example (R : OriginalRealization U) :
    CompactSideBufferLeaf R → CompactSideAbsoluteFiniteLeaf R →
    AbsoluteDiskImageLeaf R → ConnectingDiskImageLeaf R → InteriorBatchRealizationLeaf R →
    CorePairH1Leaf R → CocoreRemovalPreserveLeaf R → i4GeometryWR21 R :=
  i4GeometryWR21_of_interior_leaves R

example :
    (stepW i4Allowed : Program U) = stepW i4AllowedNonmixed :=
  stepW_i4Allowed_eq_nonmixed

example (R : OriginalRealization U) :
    i2GeometryW R → i3GeometryW R → i4GeometryPrepared R → i5GeometryW R →
    stagesMeetFrontier R → ∀ k, k < 5 → improveTarget R k :=
  improveTargets_of_geometry_prepared R

example : SimplyConnectedSpace (Metric.sphere (0 : Euclidean4) 1) :=
  sphereThreeSimplyConnectedSpace

run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let roots := #[
    ``i4GeometryWR21, ``I3C.mixed_handleSiteR2_impossible,
    ``I4C.not_seqProg_i4Allowed_of_clopen_obstruction,
    ``clopenObstructionMap_kills_connected_boundary, ``obstruction_of_matching_boundary_classes,
    ``not_connectingDiskImageLeaf_of_admissible_obstruction,
    ``not_i4GeometryAtDepth_of_admissible_obstruction,
    ``not_i4GeometryWR21_of_obstructed_at_all_depths,
    ``hasClopenObstruction_of_detected, ``i4GeometryWR21_of_interior_leaves,
    ``i4GeometryWR21_iff_nonmixed, ``invUpTo_three_after_drilling,
    ``tailInput_after_interior_drilling, ``zeroLevel_clopen_frontier_cutTail,
    ``admissibleObstructedTail_of_detected_cut, ``not_frontierComponentsMeetSide_cutTail,
    ``drillingCover_reflectsPathHomotopy, ``improveTargets_of_geometry_prepared,
    ``cover_left_pathConnected, ``overlap_right_iso_of_product_charts,
    ``admissibleObstructedTail_of_detected_cut_cover, ``radialDrillingCover,
    ``admissibleObstructedTail_of_radial_tube]
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    for ax in ← Lean.collectAxioms root do
      unless allowed.contains ax do
        throwError "Nonstandard axiom in {root}: {ax}"
      axioms := axioms.insert ax
  liftIO <| IO.println s!"I4X_ADJUDICATION_AUDIT PASS. ROOTS {roots.size}. AXIOMS {axioms.toArray}"

end Poincare4D.H1.Handle.I4X.AdjudicationAudit
