import Poincare4D.DumbbellBoundaryPieces
import Poincare4D.FootAwayHalfSpace

/-! Exhaustive geometric coverage of the actual marked dumbbell boundary.
The cases use the original complete feet, original attaching circles, and
the original tube at strictly interior times. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.DumbbellBoundaryCover
open Set Metric Topology unitInterval
open ActualParentKirbyBridge
abbrev S3 := CocoreSphereChart.S3

theorem foot_subset_ball (negative b : Bool) :
    CocoreBallNeighborhood.foot negative b ⊆ range (CutDumbbell.sphereBall negative) := by
  intro x hx
  exact (CutSeamLocalization.mem_range_sphereBall_iff negative x).mpr (Or.inr ⟨b,hx⟩)

/-- A point of an actual foot on the whole union's frontier cannot lie in
the ambient interior of that foot. Its original co-core parameter is thus
on the actual co-core boundary. -/
theorem foot_boundaryPredicate_of_mem_frontier (negative b : Bool) (p : Cocore)
    (hp : CutParentCocore.sphereCocore negative b p ∈
      frontier (range (CutDumbbell.sphereBall negative))) :
    CocoreBall.boundaryPredicate p := by
  have hf : CutParentCocore.sphereCocore negative b p ∈
      frontier (CocoreBallNeighborhood.foot negative b) := by
    rw [(CocoreBallNeighborhood.isClosed_foot negative b).frontier_eq]
    refine ⟨mem_range_self p,?_⟩
    intro hi
    exact disjoint_left.mp disjoint_interior_frontier
      (interior_mono (foot_subset_ball negative b) hi) hp
  rw [← FootAwayHalfSpace.ambientChart_homeomorph negative b p] at hf
  have hs : (CocoreBall.homeomorph p : CocoreBall.E3) ∈
      CocoreBallNeighborhood.ambientChart negative b ⁻¹'
        frontier (CocoreBallNeighborhood.foot negative b) := hf
  rw [CocoreBallNeighborhood.preimage_frontier_foot] at hs
  exact (CocoreBall.homeomorph_mem_sphere_iff p).mp hs

/-- Every point of the entire ambient frontier belongs to one of the three
actual chart families. No coverage or local-flatness premise is supplied. -/
theorem frontier_cases (negative : Bool) (x : S3)
    (hx : x ∈ frontier (range (CutDumbbell.sphereBall negative))) :
    (∃ (b : Bool) (p : Cocore), CocoreBall.boundaryPredicate p ∧
      p ∉ range (tubeCutDisk negative) ∧ CutParentCocore.sphereCocore negative b p = x) ∨
    (∃ (b : Bool) (w : sphere (0 : GlobalSelfPlumbing.Plane) (ExplicitPeriodicTube.radius negative)),
      CutParentCocore.sphereCocore negative b
        (tubeCutDisk negative ⟨w.val,sphere_subset_closedBall w.property⟩) = x) ∨
    (∃ (t : I) (w : sphere (0 : GlobalSelfPlumbing.Plane) (ExplicitPeriodicTube.radius negative)),
      0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧
      CutTubeBoundary.sphereTube negative
        (t,⟨w.val,sphere_subset_closedBall w.property⟩) = x) := by
  have hr := (CutDumbbell.isClosedEmbedding_sphereBall negative).isClosed_range.frontier_subset hx
  rcases (CutSeamLocalization.mem_range_sphereBall_iff negative x).mp hr with ht | ⟨b,hf⟩
  · obtain ⟨⟨t,w⟩,rfl⟩ := ht
    have hw := (CutDumbbell.sphereTube_mem_frontier_iff negative (t,w)).mp hx
    let z : sphere (0 : GlobalSelfPlumbing.Plane) (ExplicitPeriodicTube.radius negative) :=
      ⟨w.val,mem_sphere_zero_iff_norm.mpr hw⟩
    by_cases h0 : t = 0
    · right; left
      refine ⟨false,z,?_⟩
      rw [h0,CutTubeBoundary.sphereTube_zero]
    by_cases h1 : t = 1
    · right; left
      refine ⟨true,z,?_⟩
      rw [h1,CutTubeBoundary.sphereTube_one]
    · right; right
      refine ⟨t,z,?_,?_,rfl⟩
      · exact lt_of_le_of_ne t.property.1 (fun he => h0 (Subtype.ext he.symm))
      · exact lt_of_le_of_ne t.property.2 (fun he => h1 (Subtype.ext he))
  · obtain ⟨p,rfl⟩ := hf
    by_cases ha : p ∈ range (tubeCutDisk negative)
    · obtain ⟨w,rfl⟩ := ha
      have ht : CutTubeBoundary.sphereTube negative
          (CutDumbbell.endInclusion negative (b,w)) ∈
            frontier (range (CutDumbbell.sphereBall negative)) := by
        rwa [CutSeamLocalization.sphereTube_end]
      have hw := (CutDumbbell.sphereTube_mem_frontier_iff negative
        (CutDumbbell.endInclusion negative (b,w))).mp ht
      right; left
      exact ⟨b,⟨w.val,mem_sphere_zero_iff_norm.mpr hw⟩,rfl⟩
    · exact Or.inl ⟨b,p,foot_boundaryPredicate_of_mem_frontier negative b p hx,ha,rfl⟩

end Poincare4D.DumbbellBoundaryCover
