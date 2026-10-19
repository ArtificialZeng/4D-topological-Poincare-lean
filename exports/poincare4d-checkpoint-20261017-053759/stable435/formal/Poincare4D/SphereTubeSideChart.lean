import Poincare4D.TubeFoldParameters
import Poincare4D.FoldBoundaryHomeomorph
import Poincare4D.PeriodicTubeSideHalfSpace
import Poincare4D.CutSeamLocalization

/-! Genuine S3 tube-side half-space charts at every strict interior cut
time. The complete two feet are removed, and the whole actual dumbbell
predicate is transported by the same actual fold homeomorphism. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SphereTubeSideChart
open Set Metric Topology unitInterval
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs ActualParentKirbyBridge
open CutFoldBoundaryHomeomorph

theorem sphereFold_sphereTube (negative : Bool) (t : I) (w : Disk negative) :
    sphereFold negative (CutTubeBoundary.sphereTube negative (t,w)) =
      (ExplicitPeriodicTube.tube negative (circleTime t,w):Space negative) :=
  ballFold_sphereTube negative t w

theorem sphereTube_mem_sphereAway (negative : Bool) (t : I)
    (h0 : 0 < (t:ℝ)) (h1 : (t:ℝ) < 1) (w : Disk negative) :
    CutTubeBoundary.sphereTube negative (t,w) ∈ sphereAway negative := by
  rw [sphereAway_eq_compl_feet]
  exact sphereTube_not_mem_feet negative t h0 h1 w

def tubeAwayPoint (negative : Bool) (t : I) (h0 : 0 < (t:ℝ)) (h1 : (t:ℝ) < 1)
    (w : Disk negative) : sphereAway negative :=
  ⟨CutTubeBoundary.sphereTube negative (t,w),sphereTube_mem_sphereAway negative t h0 h1 w⟩

def foldBoundary (negative : Bool) : sphereAway negative → BoundarySpace negative :=
  fun p => foldAwayBoundaryHomeomorph negative p

theorem foldBoundary_value (negative : Bool) (p : sphereAway negative) :
    (foldBoundary negative p:Space negative) = sphereFold negative p := rfl

theorem isOpenEmbedding_foldBoundary (negative : Bool) : IsOpenEmbedding (foldBoundary negative) :=
  (isOpen_boundarySpaceAway negative).isOpenEmbedding_subtypeVal.comp
    (foldAwayBoundaryHomeomorph negative).isOpenEmbedding

theorem foldBoundary_tubeAwayPoint (negative : Bool) (t : I)
    (h0 : 0 < (t:ℝ)) (h1 : (t:ℝ) < 1) (w : Disk negative) :
    foldBoundary negative (tubeAwayPoint negative t h0 h1 w) =
      ExplicitPeriodicTube.tube negative (circleTime t,w) := by
  apply Subtype.ext
  exact sphereFold_sphereTube negative t w

/-- The complete actual sphere-ball image, rather than only its tube part,
is characterized by the original tube after folding off both whole feet. -/
theorem mem_sphereBall_iff_foldBoundary_mem_tube (negative : Bool) (p : sphereAway negative) :
    (p:S3) ∈ range (CutDumbbell.sphereBall negative) ↔
      foldBoundary negative p ∈ range (ExplicitPeriodicTube.tube negative) := by
  rw [CutSeamLocalization.mem_range_sphereBall_iff]
  constructor
  · rintro (⟨⟨t,w⟩,h⟩ | ⟨b,h⟩)
    · refine ⟨(circleTime t,w),?_⟩
      apply Subtype.ext
      change (ExplicitPeriodicTube.tube negative (circleTime t,w):Space negative) =
        sphereFold negative p
      rw [←h]
      exact (sphereFold_sphereTube negative t w).symm
    · have hp : (p:S3) ∉ range (CutParentCocore.sphereCocore negative false) ∪
          range (CutParentCocore.sphereCocore negative true) := by
        simpa only [sphereAway_eq_compl_feet,Set.mem_compl_iff] using p.property
      cases b
      · exact (hp (Or.inl h)).elim
      · exact (hp (Or.inr h)).elim
  · rintro ⟨⟨z,w⟩,h⟩
    obtain ⟨t,ht⟩ := circleTime_surjective z
    let y : S3 := CutTubeBoundary.sphereTube negative (t,w)
    have hf : sphereFold negative y = sphereFold negative p := by
      change sphereFold negative (CutTubeBoundary.sphereTube negative (t,w)) = _
      rw [sphereFold_sphereTube,ht]
      exact congrArg (fun q : BoundarySpace negative => (q:Space negative)) h
    have hy : y ∈ sphereAway negative := by
      change sphereFold negative y ∈ parentAway negative
      rw [hf]
      exact p.property
    have he : foldBoundary negative ⟨y,hy⟩ = foldBoundary negative p := by
      apply Subtype.ext
      exact hf
    have hp : y = (p:S3) := congrArg Subtype.val
      ((isOpenEmbedding_foldBoundary negative).injective he)
    exact Or.inl ⟨(t,w),hp⟩

private def basePoint (negative : Bool) : sphereAway negative :=
  tubeAwayPoint negative halfTime (by norm_num [halfTime]) (by norm_num [halfTime])
    (ExplicitPeriodicTube.center negative)

def foldComparison (negative : Bool) : OpenPartialHomeomorph S3 (BoundarySpace negative) := by
  letI : Nonempty (sphereAway negative) := ⟨basePoint negative⟩
  exact OpenCoordinateComparison.comparison (fun p : sphereAway negative => (p:S3))
    (foldBoundary negative) (isOpen_sphereAway negative).isOpenEmbedding_subtypeVal
    (isOpenEmbedding_foldBoundary negative)

theorem foldComparison_source (negative : Bool) :
    (foldComparison negative).source = sphereAway negative := by
  let : Nonempty (sphereAway negative) := ⟨basePoint negative⟩
  unfold foldComparison
  rw [OpenCoordinateComparison.comparison_source]
  exact Subtype.range_val

theorem foldComparison_apply (negative : Bool) (p : sphereAway negative) :
    foldComparison negative p = foldBoundary negative p := by
  let : Nonempty (sphereAway negative) := ⟨basePoint negative⟩
  exact OpenCoordinateComparison.comparison_apply _ _ _ _ p

theorem foldComparison_sphereTube (negative : Bool) (t : I)
    (h0 : 0 < (t:ℝ)) (h1 : (t:ℝ) < 1) (w : Disk negative) :
    foldComparison negative (CutTubeBoundary.sphereTube negative (t,w)) =
      ExplicitPeriodicTube.tube negative (circleTime t,w) :=
  (foldComparison_apply negative (tubeAwayPoint negative t h0 h1 w)).trans
    (foldBoundary_tubeAwayPoint negative t h0 h1 w)

def transportChart (negative : Bool) (e : OpenPartialHomeomorph (BoundarySpace negative) Spatial) :
    OpenPartialHomeomorph S3 Spatial := (foldComparison negative).trans e

theorem transportChart_source (negative : Bool)
    (e : OpenPartialHomeomorph (BoundarySpace negative) Spatial) :
    (transportChart negative e).source =
      sphereAway negative ∩ foldComparison negative ⁻¹' e.source := by
  rw [transportChart,OpenPartialHomeomorph.trans_source,foldComparison_source]

/-- Every transported source really avoids both complete feet. -/
theorem transportChart_source_subset_sphereAway (negative : Bool)
    (e : OpenPartialHomeomorph (BoundarySpace negative) Spatial) :
    (transportChart negative e).source ⊆ sphereAway negative := by
  rw [transportChart_source]
  exact inter_subset_left

/-- A same-object S3 half-space chart along every original tube lateral
point at strict interior cut time, with a whole-source dumbbell predicate. -/
theorem exists_sphereTube_side_halfSpace_chart (negative : Bool) (t : I)
    (h0 : 0 < (t:ℝ)) (h1 : (t:ℝ) < 1)
    (w : sphere (0:Plane) (ExplicitPeriodicTube.radius negative)) :
    ∃ e : OpenPartialHomeomorph S3 Spatial,
      CutTubeBoundary.sphereTube negative
        (t,⟨w.val,sphere_subset_closedBall w.property⟩) ∈ e.source ∧
      e (CutTubeBoundary.sphereTube negative
        (t,⟨w.val,sphere_subset_closedBall w.property⟩)) = ((0,0),0) ∧
      ∀ x ∈ e.source, x ∈ range (CutDumbbell.sphereBall negative) ↔ 0 ≤ (e x).1.2 := by
  let w₀ : Disk negative := ⟨w.val,sphere_subset_closedBall w.property⟩
  obtain ⟨e,he,hzero,hmember⟩ := PeriodicTubeSideHalfSpace.exists_tube_side_halfSpace_chart
    negative (circleTime t) w
  refine ⟨transportChart negative e,?_,?_,?_⟩
  · rw [transportChart_source]
    refine ⟨sphereTube_mem_sphereAway negative t h0 h1 w₀,?_⟩
    change foldComparison negative (CutTubeBoundary.sphereTube negative (t,w₀)) ∈ e.source
    rw [foldComparison_sphereTube negative t h0 h1 w₀]
    exact he
  · change e (foldComparison negative (CutTubeBoundary.sphereTube negative (t,w₀))) = _
    rw [foldComparison_sphereTube negative t h0 h1 w₀]
    exact hzero
  · intro x hx
    rw [transportChart_source] at hx
    let p : sphereAway negative := ⟨x,hx.1⟩
    have hf : foldComparison negative x = foldBoundary negative p := foldComparison_apply negative p
    have hy : foldBoundary negative p ∈ e.source := by
      have hh := hx.2
      change foldComparison negative x ∈ e.source at hh
      rwa [hf] at hh
    calc
      x ∈ range (CutDumbbell.sphereBall negative) ↔
          foldBoundary negative p ∈ range (ExplicitPeriodicTube.tube negative) :=
        mem_sphereBall_iff_foldBoundary_mem_tube negative p
      _ ↔ 0 ≤ (e (foldBoundary negative p)).1.2 := hmember _ hy
      _ ↔ 0 ≤ (transportChart negative e x).1.2 := by
        change 0 ≤ (e (foldBoundary negative p)).1.2 ↔
          0 ≤ (e (foldComparison negative x)).1.2
        rw [hf]

end Poincare4D.SphereTubeSideChart
