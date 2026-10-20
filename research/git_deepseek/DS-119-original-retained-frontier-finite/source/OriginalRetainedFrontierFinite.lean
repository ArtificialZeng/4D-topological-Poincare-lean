import ActualClosedCompactComponentDeletion
import FullLevelTopologicalAtlas
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.OriginalRetainedFrontierFinite

open ProperCobordism OriginalCountableMorseDecomposition CountableMorseSupplier
  ActualClosedTailCompactRegion ActualClosedCompactComponentDeletion
  ActualRegularMiddleLevelBoundary

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {U : Opens P} (R : OriginalRealization U) (n : ℕ)

/-- The actual original full level, with the genuine charted half-space atlas
already produced from the same original R and regular band, is locally
connected. No auxiliary local-connectedness hypothesis is added. -/
theorem original_full_level_locallyConnected :
    LocallyConnectedSpace (FullLevel U R.function (R.inputs.level n)) := by
  letI : ChartedSpace (EuclideanHalfSpace 4)
      (FullLevel U R.function (R.inputs.level n)) :=
    fullLevelHalfspaceChartedSpace U R.function R.data.smooth (R.inputs.level n)
      (fun w _ => R.inputs.regular n w.val
        ⟨by rw [w.property], by rw [w.property]; exact (R.inputs.lower n).le⟩)
      (fun p hp => by
        have hfun : (fun x : P => R.function (bottom (U:Set P) x)) =
            R.bottom_function := funext R.bottom_baseline
        rw [hfun]
        exact R.inputs.bottom_regular n p
          ⟨by rw [← R.bottom_baseline p, hp],
           by rw [← R.bottom_baseline p, hp]; exact (R.inputs.lower n).le⟩)
      (fun p hp => by
        have hfun : (fun x : U => R.function (top (U:Set P) x)) =
            R.top_function := funext R.top_baseline
        rw [hfun]
        exact R.inputs.top_regular n p
          ⟨by rw [← R.top_baseline p, hp],
           by rw [← R.top_baseline p, hp]; exact (R.inputs.lower n).le⟩)
  exact ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 4) _

/-- The retained locus on that literal level is compact, as a closed subset of
the actual compact full level. -/
theorem original_retained_frontier_compact :
    CompactSpace {q : FullLevel U R.function (R.inputs.level n) //
      q.val ∈ retainedSet R n} := by
  let L := FullLevel U R.function (R.inputs.level n)
  let K : Set L := {q | q.val ∈ retainedSet R n}
  have hclosed : IsClosed
      {x : CappedCylinder (U:Set P) | R.function x = R.inputs.level n} :=
    isClosed_eq R.data.smooth.continuous continuous_const
  have hsub : {x : CappedCylinder (U:Set P) | R.function x = R.inputs.level n} ⊆
      {x : CappedCylinder (U:Set P) | R.function x ≤ R.inputs.level n} := by
    intro x hx
    exact hx.le
  have hcompact : IsCompact
      {x : CappedCylinder (U:Set P) | R.function x = R.inputs.level n} :=
    IsCompact.of_isClosed_subset (R.data.sublevels (R.inputs.level n)) hclosed hsub
  have hcompactL : IsCompact (univ : Set L) :=
    isCompact_iff_isCompact_univ.mp hcompact
  haveI : CompactSpace L := isCompact_univ_iff.mp hcompactL
  have hKclosed : IsClosed K := (original_retention_topology R n).2.2.1
  have hKcompact : IsCompact K :=
    IsCompact.of_isClosed_subset hcompactL hKclosed (subset_univ K)
  change CompactSpace K
  exact isCompact_univ_iff.mp (isCompact_iff_isCompact_univ.mp hKcompact)

/-- The retained locus is locally connected under the actual full-level charted
topology, using its literal open-subset instance from the proved clopen
retention topology. -/
theorem original_retained_frontier_locallyConnected :
    LocallyConnectedSpace {q : FullLevel U R.function (R.inputs.level n) //
      q.val ∈ retainedSet R n} := by
  let L := FullLevel U R.function (R.inputs.level n)
  let K : Set L := {q | q.val ∈ retainedSet R n}
  haveI : LocallyConnectedSpace L := original_full_level_locallyConnected R n
  have hKopen : IsOpen K := (original_retention_topology R n).2.2.2
  change LocallyConnectedSpace K
  exact hKopen.locallyConnectedSpace

/-- Mathlib's existing compact locally connected finite-components instance,
applied to the actual retained frontier. -/
theorem original_retained_frontier_finite_components :
    Finite (ConnectedComponents {q : FullLevel U R.function (R.inputs.level n) //
      q.val ∈ retainedSet R n}) := by
  let F := {q : FullLevel U R.function (R.inputs.level n) //
    q.val ∈ retainedSet R n}
  haveI : CompactSpace F := original_retained_frontier_compact R n
  haveI : LocallyConnectedSpace F := original_retained_frontier_locallyConnected R n
  change Finite (ConnectedComponents F)
  infer_instance

end Poincare4D.OriginalRetainedFrontierFinite
