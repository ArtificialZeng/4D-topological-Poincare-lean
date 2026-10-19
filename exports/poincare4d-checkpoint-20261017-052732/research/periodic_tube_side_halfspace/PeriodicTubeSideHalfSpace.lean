import Poincare4D.PeriodicCylinderHalfSpace
import Poincare4D.ExplicitPeriodicTube

/-! Actual lateral half-space charts for the literal periodic tube at its
same public radius, using the retained open extension of that whole tube. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.PeriodicTubeSideHalfSpace
open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
abbrev Base := PeriodicCylinderHalfSpace.Base
abbrev Spatial := PeriodicCylinderHalfSpace.Spatial
abbrev AmbientParameters (negative : Bool) := Base × ExplicitPeriodicTube.normalNeighborhood negative

def parameterInclusion (negative : Bool) : AmbientParameters negative → Base × ℂ :=
  fun p => (p.1,(p.2:ℂ))

theorem isOpenEmbedding_parameterInclusion (negative : Bool) :
    IsOpenEmbedding (parameterInclusion negative) :=
  (Homeomorph.refl Base).isOpenEmbedding.prodMap
    (ExplicitPeriodicTube.isOpen_normalNeighborhood negative).isOpenEmbedding_subtypeVal

def zeroParameters (negative : Bool) : AmbientParameters negative :=
  (0,⟨(ExplicitPeriodicTube.center negative:ℂ),
    ExplicitPeriodicTube.closedBall_subset_normalNeighborhood negative
      (ExplicitPeriodicTube.center negative).property⟩)

/-- The entire literal closed tube, in its actual ambient extension, is
characterized by the closed normal-disk bound. -/
theorem ambientTube_mem_range_tube_iff (negative : Bool) (p : AmbientParameters negative) :
    ExplicitPeriodicTube.ambientTube negative p ∈ range (ExplicitPeriodicTube.tube negative) ↔
      ‖(p.2:ℂ)‖ ≤ ExplicitPeriodicTube.radius negative := by
  constructor
  · rintro ⟨⟨z,w⟩,hw⟩
    have he := (ExplicitPeriodicTube.ambientTube_restrict negative z w).trans hw
    have hp := (ExplicitPeriodicTube.isOpenEmbedding_ambientTube negative).injective he
    have hn := congrArg (fun q : AmbientParameters negative => (q.2:ℂ)) hp
    rw [←hn]
    exact mem_closedBall_zero_iff.mp w.property
  · intro hn
    let w : closedBall (0:ℂ) (ExplicitPeriodicTube.radius negative) :=
      ⟨(p.2:ℂ),mem_closedBall_zero_iff.mpr hn⟩
    refine ⟨(p.1,w),?_⟩
    rw [←ExplicitPeriodicTube.ambientTube_restrict negative p.1 w]

def ambientComparison (negative : Bool) :
    OpenPartialHomeomorph (BoundarySpace negative) (Base × ℂ) := by
  letI : Nonempty (AmbientParameters negative) := ⟨zeroParameters negative⟩
  exact OpenCoordinateComparison.comparison (ExplicitPeriodicTube.ambientTube negative)
    (parameterInclusion negative) (ExplicitPeriodicTube.isOpenEmbedding_ambientTube negative)
    (isOpenEmbedding_parameterInclusion negative)

theorem ambientComparison_source (negative : Bool) :
    (ambientComparison negative).source = range (ExplicitPeriodicTube.ambientTube negative) := by
  let : Nonempty (AmbientParameters negative) := ⟨zeroParameters negative⟩
  exact OpenCoordinateComparison.comparison_source _ _ _ _

theorem ambientComparison_apply (negative : Bool) (p : AmbientParameters negative) :
    ambientComparison negative (ExplicitPeriodicTube.ambientTube negative p) = (p.1,(p.2:ℂ)) := by
  let : Nonempty (AmbientParameters negative) := ⟨zeroParameters negative⟩
  exact OpenCoordinateComparison.comparison_apply _ _ _ _ p

/-- Every original lateral closed-disk edge point has a true ambient
boundary-space chart, with full-source membership in the same literal tube
equivalent to a nonnegative normal coordinate. -/
theorem exists_tube_side_halfSpace_chart (negative : Bool) (z : Base)
    (w : sphere (0:ℂ) (ExplicitPeriodicTube.radius negative)) :
    ∃ e : OpenPartialHomeomorph (BoundarySpace negative) Spatial,
      ExplicitPeriodicTube.tube negative
        (z,⟨w.val,sphere_subset_closedBall w.property⟩) ∈ e.source ∧
      e (ExplicitPeriodicTube.tube negative
        (z,⟨w.val,sphere_subset_closedBall w.property⟩)) = ((0,0),0) ∧
      ∀ x ∈ e.source, x ∈ range (ExplicitPeriodicTube.tube negative) ↔ 0 ≤ (e x).1.2 := by
  let w₀ : closedBall (0:ℂ) (ExplicitPeriodicTube.radius negative) :=
    ⟨w.val,sphere_subset_closedBall w.property⟩
  let p₀ : AmbientParameters negative :=
    (z,⟨(w₀:ℂ),ExplicitPeriodicTube.closedBall_subset_normalNeighborhood negative w₀.property⟩)
  have hp₀ : ExplicitPeriodicTube.ambientTube negative p₀ = ExplicitPeriodicTube.tube negative (z,w₀) :=
    ExplicitPeriodicTube.ambientTube_restrict negative z w₀
  obtain ⟨e,he,hzero,hmember⟩ := PeriodicCylinderHalfSpace.exists_cylinder_halfSpace_chart
    (ExplicitPeriodicTube.radius negative) (ExplicitPeriodicTube.radius_pos negative) z w
  refine ⟨(ambientComparison negative).trans e,?_,?_,?_⟩
  · rw [←hp₀,OpenPartialHomeomorph.trans_source,ambientComparison_source]
    refine ⟨mem_range_self p₀,?_⟩
    change ambientComparison negative (ExplicitPeriodicTube.ambientTube negative p₀) ∈ e.source
    rw [ambientComparison_apply]
    exact he
  · change e (ambientComparison negative (ExplicitPeriodicTube.tube negative (z,w₀))) = _
    rw [←hp₀,ambientComparison_apply]
    exact hzero
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    have hr := hx.1
    rw [ambientComparison_source] at hr
    obtain ⟨p,rfl⟩ := hr
    have hp : (p.1,(p.2:ℂ)) ∈ e.source := by
      have hh := hx.2
      change ambientComparison negative (ExplicitPeriodicTube.ambientTube negative p) ∈ e.source at hh
      rwa [ambientComparison_apply] at hh
    rw [ambientTube_mem_range_tube_iff]
    change ‖(p.2:ℂ)‖ ≤ ExplicitPeriodicTube.radius negative ↔
      0 ≤ (e (ambientComparison negative (ExplicitPeriodicTube.ambientTube negative p))).1.2
    rw [ambientComparison_apply]
    exact hmember _ hp

end Poincare4D.PeriodicTubeSideHalfSpace
