import I4TTwoStepStage2
import I4DStage15Assembly
import I4SPairedSquare
import I4SFullBoundaryDisk
import I4TArchConnecting

#print Poincare4D.H1.NeatFrontier
#print Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization
#print Poincare4D.OriginalCountableMorseDecomposition.OriginalInputs
#print Poincare4D.ProperCobordism.CompactExhaustion

namespace TestR24
open Set Function Topology TopologicalSpace Metric ContinuousMap
open Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C Poincare4D.H1.Handle.I4T
open Poincare4D.Section10Skeleton Poincare4D.OriginalCountableMorseDecomposition
open Poincare4D.ProperCobordism Poincare4D.DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
  [IsManifold 𝓘(ℝ, Poincare4D.Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem test_conn_frontier {s : Side} {Y : Set (W U)}
    (hFront : FrontierComponentsMeetSide U s Y)
    (hSubSide : Subsingleton (ConnectedComponents (frontierSide s Y))) :
    Subsingleton (ConnectedComponents (frontier Y)) := by
  have liftSide (z : frontier Y) :
      ∃ w : frontierSide s Y,
        ConnectedComponents.mk z = ccMap (inclFrontierSide s Y) (ConnectedComponents.mk w) := by
    obtain ⟨w, hw_cc, _, hws⟩ := hFront z.val z.property
    have hwf : w ∈ frontier Y := connectedComponentIn_subset (frontier Y) z.val hw_cc
    refine ⟨⟨w, hwf, hws⟩, ?_⟩
    rw [ccMap_mk]; apply ConnectedComponents.coe_eq_coe.mpr
    rw [connectedComponentIn_eq_image z.property] at hw_cc
    obtain ⟨z', hz', hzw⟩ := hw_cc
    have : z' = inclFrontierSide s Y ⟨w, hwf, hws⟩ := Subtype.ext hzw
    rw [← this]; exact connectedComponent_eq hz'
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := cc_exists_mk a
  obtain ⟨y, rfl⟩ := cc_exists_mk b
  obtain ⟨wx, hwx⟩ := liftSide x
  obtain ⟨wy, hwy⟩ := liftSide y
  rw [hwx, hwy, hSubSide.allEq (ConnectedComponents.mk wx) (ConnectedComponents.mk wy)]

theorem test_stage1_r24 (R : OriginalRealization U) : I4Stage1ConnectedR24 R := by
  intro m n hn X N hX hInv hQ4 habove h hdeep
  obtain ⟨b₁, r, L₁, hb₁, hprog⟩ :=
    i4Stage1ArchFree_connectedFrontierSide R m n hn X N hX hInv hQ4 habove h hdeep
  refine ⟨b₁, r, L₁, hb₁, iterProg_stepW_mono Subset.rfl ?_ hprog⟩
  rintro Y NY ⟨h1, h2, h3, h4, h5, h6, h7, hsubSide, h8, h9, h10, h11⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, test_conn_frontier h7 hsubSide, h9, h10, h11⟩

theorem test_t3 (R : OriginalRealization U) :
    I4Stage2ConnectedHalfPrepLeaf R → i4GeometryWR22 R := fun hPrep =>
  i4GeometryWR22_of_stage1_stage2_R24 R (test_stage1_r24 R)
    (i4Stage2ConnectedR24_of_half_prep_leaf R hPrep)

end TestR24
