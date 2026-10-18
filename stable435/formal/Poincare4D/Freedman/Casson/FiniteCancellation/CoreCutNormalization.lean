import Poincare4D.Freedman.Casson.FiniteCancellation.StandardCutTriangularCoordinates
import Poincare4D.Freedman.Casson.FiniteCancellation.TriangularBodyBall
import Poincare4D.GnomonicFaceChart
import Poincare4D.StandardFoldComparison

/-!
Actual fully marked normalization of the independent dotted complement's
cut-space. The same centered radial ball coordinates, actual gnomonic chart,
proved whole-chart sphere straightening and Alexander extension retain both
entire feet and every reference-tube parameter. No desired marked ambient
homeomorphism or framing comparison is an input.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.StandardSliceNormalization
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology StandardDottedComplement

abbrev LongCylinder (r : ℝ) := Icc (0 : ℝ) 3 × closedBall (0 : ℂ) r

/-- The complete horizontal marked face in the actual triangular product. -/
def face (r : ℝ) (p : LongCylinder r) : StandardCutTriangularCoordinates.triangularProduct r :=
  ⟨(((p.1 : ℝ), 0), (p.2 : ℂ)),
    (TriangularBodyBall.coordinates_mem_body_iff r _).mp
      (TriangularBodyBall.facePoint_mem_body p.1.property.1 p.1.property.2
        (mem_closedBall_zero_iff.mp p.2.property))⟩

/-- The same explicit centered gauge coordinates on the entire actual body. -/
def triangleToBall {r : ℝ} (hr : 0 < r) :
    StandardCutTriangularCoordinates.triangularProduct r ≃ₜ StandardFoldComparison.Ball4 :=
  (TriangularBodyBall.coordinates.image
    (StandardCutTriangularCoordinates.triangularProduct r)).trans
      (TriangularBodyBall.ballCoordinates hr)

/-- On the whole marked face, the actual gauge normalization is literally
this marked gnomonic chart, with the existing long-cylinder ball parameter. -/
theorem triangleToBall_face {r : ℝ} (hr : 0 < r) (p : LongCylinder r) :
    triangleToBall hr (face r p) = StandardFoldComparison.boundaryInclusion
      (GnomonicFaceChart.markedChart hr
        (CocoreCylinderCoordinates.longCylinderBall hr p : CocoreBall.E3)) := by
  apply Subtype.ext
  change TriangularBodyBall.radialHomeomorph hr
    (TriangularBodyBall.facePoint (p.1 : ℝ) (p.2 : ℂ)) =
      (GnomonicFaceChart.markedChart hr
        (CocoreCylinderCoordinates.longCylinderBall hr p : CocoreBall.E3) :
          GnomonicFaceChart.E4)
  rw [TriangularBodyBall.radialHomeomorph_facePoint hr p.1.property.1 p.1.property.2
    (mem_closedBall_zero_iff.mp p.2.property), GnomonicFaceChart.markedChart_longCylinder]
  have he : TriangularBodyBall.facePoint (p.1 : ℝ) (p.2 : ℂ) - TriangularBodyBall.center =
      GnomonicFaceChart.lift (1 / 3)
        (CocoreBall.linearCoordinates ((p.1 : ℝ) - 3 / 2, (p.2 : ℂ))) := by
    rw [TriangularBodyBall.facePoint_sub_center]
    rfl
  rw [he]

/-- The sphere map was genuinely constructed from the whole gnomonic chart;
its Alexander extension is an actual self-homeomorphism of the entire ball. -/
def triangleNormalization {r : ℝ} (hr : 0 < r) :
    StandardCutTriangularCoordinates.triangularProduct r ≃ₜ StandardFoldComparison.Ball4 :=
  (triangleToBall hr).trans
    (StandardFoldComparison.ballExtension (GnomonicFaceChart.straightening hr))

/-- Every parameter of the entire face has the same standard hemisphere
value after the single constructed ball normalization. -/
theorem triangleNormalization_face {r : ℝ} (hr : 0 < r) (p : LongCylinder r) :
    triangleNormalization hr (face r p) = StandardFoldComparison.boundaryInclusion
      (lowerHemisphere 2 (CocoreCylinderCoordinates.longCylinderBall hr p)) := by
  change StandardFoldComparison.ballExtension (GnomonicFaceChart.straightening hr)
    (triangleToBall hr (face r p)) = _
  rw [triangleToBall_face, StandardFoldComparison.ballExtension_boundary,
    GnomonicFaceChart.straightening_longCylinder]

/-- The complete foot length parameters agree with the existing standard
joining convention, including the reversed right-hand interval. -/
theorem face_foot (r : ℝ) (b : Bool) (q : StandardFoldComparison.FootParameters r) :
    face r (StandardJoiningCylinder.feetMap (StandardFoldComparison.NormalDisk r) (b,q)) =
      StandardCutTriangularCoordinates.triangleFoot r b q :=
  Subtype.ext rfl

theorem face_tube (r : ℝ) (q : I × closedBall (0 : ℂ) r) :
    face r (StandardJoiningCylinder.tubeMap (StandardFoldComparison.NormalDisk r) q) =
      StandardCutTriangularCoordinates.triangleTube r q :=
  Subtype.ext rfl

theorem triangleNormalization_foot {r : ℝ} (hr : 0 < r) (b : Bool)
    (q : StandardFoldComparison.FootParameters r) :
    triangleNormalization hr (StandardCutTriangularCoordinates.triangleFoot r b q) =
      StandardFoldComparison.standardFoot hr b q := by
  rw [← face_foot, triangleNormalization_face]
  rfl

theorem triangleNormalization_tube {r : ℝ} (hr : 0 < r) (q : I × closedBall (0 : ℂ) r) :
    triangleNormalization hr (StandardCutTriangularCoordinates.triangleTube r q) =
      StandardFoldComparison.standardTube hr q := by
  rw [← face_tube, triangleNormalization_face]
  rfl

/-- The desired whole cut-space homeomorphism, constructed with only natural
strict numeric margins and the actual previously proved geometric maps. -/
def normalization {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hr : 0 < r)
    (hsmall : ε ^ 2 + r ^ 2 < 1) :
    StandardSliceCut.CutSpace ε ≃ₜ StandardFoldComparison.Ball4 :=
  (StandardCutTriangularCoordinates.coordinates hε hε1 hr hsmall).trans
    (triangleNormalization hr)

/-- Both entire original cut feet use the same proved cap marking. -/
theorem normalization_feet {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hr : 0 < r)
    (hsmall : ε ^ 2 + r ^ 2 < 1) (b : Bool) (p : radialBody ε) :
    normalization hε hε1 hr hsmall (StandardSliceCut.feet ε b p) =
      StandardFoldComparison.standardFoot hr b
        (StandardCapAttachment.markedCoordinates hε hε1 hr hsmall p) := by
  change triangleNormalization hr
    (StandardCutTriangularCoordinates.coordinates hε hε1 hr hsmall
      (StandardSliceCut.feet ε b p)) = _
  rw [StandardCutTriangularCoordinates.coordinates_feet, triangleNormalization_foot]

/-- The tube-radius upper bound is derived from the strict geometric margin. -/
theorem radius_lt_one {ε r : ℝ} (hr : 0 < r) (hsmall : ε ^ 2 + r ^ 2 < 1) : r < 1 := by
  nlinarith [sq_nonneg ε]

/-- The entire original tube, not just its center or boundary, has the exact
standard value with its positive cut time and complex transverse parameter. -/
theorem normalization_tubeLift {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hr : 0 < r)
    (hsmall : ε ^ 2 + r ^ 2 < 1) (q : I × closedBall (0 : ℂ) r) :
    normalization hε hε1 hr hsmall
      (StandardSliceCut.tubeLift hε hr (radius_lt_one hr hsmall) hsmall.le q) =
        StandardFoldComparison.standardTube hr q := by
  change triangleNormalization hr
    (StandardCutTriangularCoordinates.coordinates hε hε1 hr hsmall
      (StandardSliceCut.tubeLift hε hr (radius_lt_one hr hsmall) hsmall.le q)) = _
  rw [StandardCutTriangularCoordinates.coordinates_tubeLift, triangleNormalization_tube]

end Poincare4D.StandardSliceNormalization
