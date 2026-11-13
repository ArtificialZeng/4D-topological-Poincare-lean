import H1HandleTargetR21
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
lemma hc_fc_continuous {k : ℕ} : Continuous (fc (k := k)) := by
  unfold fc
  split_ifs <;> fun_prop
lemma hc_coreDom_isCompact (p : Placement) (k : ℕ) : IsCompact (coreDom p k) := by
  cases p with
  | interior => exact isCompact_closedBall 0 1
  | half s => exact isCompact_closedBall 0 1
  | mixed s =>
      exact (isCompact_closedBall 0 1).inter_right
        (isClosed_le continuous_const hc_fc_continuous)
omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
lemma HandleSiteR2.hc_disk_isCompact {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (S : HandleSiteR2 X N mode) : IsCompact S.disk :=
  (hc_coreDom_isCompact S.placement S.k).image S.smooth.continuous
lemma hc_cores_isCompact {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach) : IsCompact (⋃ i, (S i).disk) :=
  isCompact_iUnion fun i => (S i).hc_disk_isCompact
lemma hc_compact_neighbourhood {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach) {O : Set (W U)} (hO : IsOpen O)
    (hSO : ∀ i, (S i).disk ⊆ O) :
    ∃ G : Set (W U), IsOpen G ∧ IsCompact (closure G) ∧ (∀ i, (S i).disk ⊆ G) ∧
      closure G ⊆ O := by
  haveI := nativeModel.locallyCompactSpace
  haveI : LocallyCompactSpace (W U) := ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨G, hG, hSG, hGO, hcG⟩ := exists_open_between_and_isCompact_closure
    (hc_cores_isCompact S) hO (iUnion_subset hSO)
  exact ⟨G, hG, hcG, fun i => (subset_iUnion _ i).trans hSG, hGO⟩
end Poincare4D.H1.Handle
