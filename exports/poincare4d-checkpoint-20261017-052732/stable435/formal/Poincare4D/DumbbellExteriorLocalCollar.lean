import Poincare4D.HalfSpaceLocalCollar
import Poincare4D.DumbbellLocalFlatness

/-! Actual exterior local collars on the entire original marked dumbbell
boundary. Only the local chart theorem is consumed; there is no collar input. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.DumbbellExteriorLocalCollar
open Set Metric Topology unitInterval
abbrev S3 := DumbbellLocalFlatness.S3

def ballImage (negative : Bool) : Set S3 := range (CutDumbbell.sphereBall negative)
abbrev Boundary (negative : Bool) := frontier (ballImage negative)
abbrev Exterior (negative : Bool) := (interior (ballImage negative))ᶜ

theorem boundary_eq_marked (negative : Bool) :
    Boundary negative = range (CutDumbbell.sphereBoundary negative) :=
  (CutDumbbell.range_sphereBoundary negative).symm

def boundaryInclusion (negative : Bool) : Boundary negative → Exterior negative :=
  HalfSpaceLocalCollar.boundaryInclusion (ballImage negative)

theorem continuous_boundaryInclusion (negative : Bool) : Continuous (boundaryInclusion negative) :=
  HalfSpaceLocalCollar.continuous_boundaryInclusion (ballImage negative)

instance compactBoundary (negative : Bool) : CompactSpace (Boundary negative) := by
  apply isCompact_iff_compactSpace.mp
  rw [boundary_eq_marked]
  exact isCompact_range (CutDumbbell.sphereBoundary negative).continuous

instance compactExterior (negative : Bool) : CompactSpace (Exterior negative) :=
  isCompact_iff_compactSpace.mp isOpen_interior.isClosed_compl.isCompact

theorem isClosedEmbedding_boundaryInclusion (negative : Bool) :
    IsClosedEmbedding (boundaryInclusion negative) :=
  (continuous_boundaryInclusion negative).isClosedEmbedding (fun _ _ h =>
    Subtype.ext (congrArg (fun z : Exterior negative => (z:S3)) h))

theorem mem_range_boundaryInclusion_iff (negative : Bool) (y : Exterior negative) :
    y ∈ range (boundaryInclusion negative) ↔ y.val ∈ range (CutDumbbell.sphereBoundary negative) := by
  rw [←boundary_eq_marked]
  exact HalfSpaceLocalCollar.mem_range_boundaryInclusion_iff (ballImage negative) y

/-- Every original boundary point has the full local collar data needed
for actual collar patching, with the unaltered boundary inclusion. -/
theorem exists_exterior_local_collar (negative : Bool) (x : Boundary negative) :
    ∃ U : Set (Boundary negative), IsOpen U ∧ x ∈ U ∧
      ∃ h : ContinuousMap (closure U × I) (Exterior negative),
        IsClosedEmbedding h ∧
        (∀ q : closure U, h (q,0) = boundaryInclusion negative q.val) ∧
        (∀ p : closure U × I,
          (h p:S3) ∈ range (CutDumbbell.sphereBoundary negative) ↔ p.2 = 0) ∧
        IsOpen (h '' {p : closure U × I | p.1.val ∈ U ∧ (p.2:ℝ) < 1}) := by
  obtain ⟨e,he,hzero,hA⟩ := DumbbellLocalFlatness.exists_frontier_halfSpace_chart negative x.val x.property
  obtain ⟨U,hU,hx,h,hh,hzero,hboundary,hopen⟩ :=
    HalfSpaceLocalCollar.exists_local_collar_of_chart e (ballImage negative) x he hzero hA
  refine ⟨U,hU,hx,h,hh,hzero,?_,hopen⟩
  intro p
  rw [←boundary_eq_marked]
  exact hboundary p

/-- Coverage stated on the literal marked S2 image, with no boundary
coordinate or collar datum supplied by the caller. -/
theorem exists_exterior_local_collar_at_marked (negative : Bool) (x : S3)
    (hx : x ∈ range (CutDumbbell.sphereBoundary negative)) :
    ∃ U : Set (Boundary negative), IsOpen U ∧ x ∈ Subtype.val '' U ∧
      ∃ h : ContinuousMap (closure U × I) (Exterior negative),
        IsClosedEmbedding h ∧
        (∀ q : closure U, h (q,0) = boundaryInclusion negative q.val) ∧
        (∀ p : closure U × I,
          (h p:S3) ∈ range (CutDumbbell.sphereBoundary negative) ↔ p.2 = 0) ∧
        IsOpen (h '' {p : closure U × I | p.1.val ∈ U ∧ (p.2:ℝ) < 1}) := by
  have hx' : x ∈ Boundary negative := by rwa [boundary_eq_marked]
  obtain ⟨U,hU,hxU,h,hh,hzero,hboundary,hopen⟩ :=
    exists_exterior_local_collar negative ⟨x,hx'⟩
  exact ⟨U,hU,⟨⟨x,hx'⟩,hxU,rfl⟩,h,hh,hzero,hboundary,hopen⟩

end Poincare4D.DumbbellExteriorLocalCollar
