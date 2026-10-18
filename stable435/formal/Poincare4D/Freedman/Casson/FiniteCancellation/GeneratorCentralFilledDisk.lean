import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorFilledBandBoundary

/-! The ENTIRE actual central disk maps homeomorphically to the actual
filled outside ribbon disk, with all four original marked arcs retained.
This is the whole-piece map used for the original compression gluing. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorCentralFilledDisk
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open GeneratorCentralCompression GeneratorCentralBoundaryCurve GeneratorCentralBoundaryRecognition
open GeneratorOutsideCutQuad GeneratorOutsideFilledBand GeneratorFilledBandBoundary
open GeneratorMarkedQuadrilateral
abbrev E2 := Schoenflies.Plane
variable {r : ℝ}

theorem exists_marked_filled_disk_map (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    ∃F : E2≃ₜE2,
      (∀i : Side,∀t : unitInterval,F (boundaryCurve negative hr0 hr hstrip i t)=
        quadSide (outsideQuad hr0 hrpi hstrip) i t) ∧
      F '' Schoenflies.Plane.closedSquare (0:E2) 1=GeneratorOutsideCutQuad.repr '' filledBand hstrip := by
  obtain ⟨F,hF⟩ := exists_boundary_matching negative hr0 hrpi hr hstrip
  have ha (i : Side) : F '' range (boundaryCurve negative hr0 hr hstrip i)=
      range (quadSide (outsideQuad hr0 hrpi hstrip) i) := by
    ext x
    constructor
    · rintro ⟨y,⟨t,rfl⟩,rfl⟩
      exact ⟨t,(hF i t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨_,mem_range_self t,hF i t⟩
  have hc : F '' Schoenflies.modelCurve=contour hr0 hrpi hstrip := by
    rw [←centralContour_eq_modelCurve negative hr0 hrpi hr hstrip,
      centralContour,Quad.loop_image,image_union,image_union,image_union,
      contour,Quad.loop_image]
    change (F '' range (boundaryCurve negative hr0 hr hstrip (false,false)) ∪
      F '' range (boundaryCurve negative hr0 hr hstrip (false,true))) ∪
      (F '' range (boundaryCurve negative hr0 hr hstrip (true,false)) ∪
      F '' range (boundaryCurve negative hr0 hr hstrip (true,true)))=_
    rw [ha,ha,ha,ha]
    rfl
  refine ⟨F,hF,?_⟩
  have hd := PlanarJordan.image_closedBall_eq_closure_inside_image_sphere
    (GeneratorCapSquare.capPlaneHomeomorph.trans F) 0 (by norm_num : (0:ℝ)<1)
  change (F∘GeneratorCapSquare.capPlaneHomeomorph) '' closedBall (0:E2) 1=
    closure (Schoenflies.inside ((F∘GeneratorCapSquare.capPlaneHomeomorph) '' sphere (0:E2) 1)) at hd
  have hcomp (A : Set E2) : (F∘GeneratorCapSquare.capPlaneHomeomorph) '' A=
      F '' (GeneratorCapSquare.capPlaneHomeomorph '' A) := by
    exact (Set.image_image F GeneratorCapSquare.capPlaneHomeomorph A).symm
  rw [hcomp,hcomp,GeneratorCapSquare.capPlaneHomeomorph_closedBall,
    GeneratorCapSquare.capPlaneHomeomorph_sphere,hc] at hd
  exact hd.trans (filledBand_eq_closedRegion hr0 hrpi hstrip).symm

def filledDiskPlaneHomeomorph (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) : E2≃ₜE2 :=
  (exists_marked_filled_disk_map negative hr0 hrpi hr hstrip).choose

theorem filledDiskPlaneHomeomorph_boundary (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (i : Side) (t : unitInterval) :
    filledDiskPlaneHomeomorph negative hr0 hrpi hr hstrip (boundaryCurve negative hr0 hr hstrip i t)=
      quadSide (outsideQuad hr0 hrpi hstrip) i t :=
  (exists_marked_filled_disk_map negative hr0 hrpi hr hstrip).choose_spec.1 i t

theorem filledDiskPlaneHomeomorph_image (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    filledDiskPlaneHomeomorph negative hr0 hrpi hr hstrip '' Schoenflies.Plane.closedSquare (0:E2) 1=
      GeneratorOutsideCutQuad.repr '' filledBand hstrip :=
  (exists_marked_filled_disk_map negative hr0 hrpi hr hstrip).choose_spec.2

/-- A whole disk-to-disk homeomorphism, rather than a boundary matching
or a chart germ. Its target is the literal two holes plus outside ribbon. -/
def centralToFilledDisk (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Central negative hr0 hr ≃ₜ filledBand hstrip :=
  (squareModel negative hr0 hr hstrip).trans
    (((filledDiskPlaneHomeomorph negative hr0 hrpi hr hstrip).image _).trans
      ((Homeomorph.setCongr (filledDiskPlaneHomeomorph_image negative hr0 hrpi hr hstrip)).trans
        (GeneratorOutsideCutQuad.repr.image (filledBand hstrip)).symm))

theorem centralToFilledDisk_value (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : Central negative hr0 hr) :
    GeneratorOutsideCutQuad.repr (centralToFilledDisk negative hr0 hrpi hr hstrip p : Plane)=
      filledDiskPlaneHomeomorph negative hr0 hrpi hr hstrip (centralPlane negative hr0 hr hstrip p) := by
  exact GeneratorOutsideCutQuad.repr.apply_symm_apply _

/-- Full original seam/cap/port parameters are preserved by this SAME
whole-disk homeomorphism, including both corners of every arc. -/
theorem centralToFilledDisk_boundary (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (i : Side) (t : unitInterval) :
    (centralToFilledDisk negative hr0 hrpi hr hstrip (boundaryPoint negative hr0 hr hstrip i t) : Plane)=
      ((outsideBoundary negative hr0 hr hstrip i t).val:Plane) := by
  apply GeneratorOutsideCutQuad.repr.injective
  rw [centralToFilledDisk_value,outsideBoundary_value negative hr0 hrpi hr hstrip i t]
  exact filledDiskPlaneHomeomorph_boundary negative hr0 hrpi hr hstrip i t

end Poincare4D.CoreFramedTubeBridge.GeneratorCentralFilledDisk
