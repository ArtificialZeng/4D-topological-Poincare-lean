import NativeChartMixedCoefficientTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeChartMixedCoefficient
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualCompressionCapSign ActualCompressionHemisphereRank ActualCompressionCapPairing
open ActualSmoothMorseNormalProducts (E2)

/-- Literal model-coordinate basis, used only to prove change-of-source laws. -/
def sourceBasis0 : E2 := !₂[1,0]
def sourceBasis1 : E2 := !₂[0,1]
def sourceFrameCoordinates (u w : E2) : ActualIntersectionSign.SourceMatrix :=
  !![u 0,w 0;u 1,w 1]

theorem source_vector_coordinates (u : E2) :
    u=u 0 • sourceBasis0+u 1 • sourceBasis1 := by
  ext i
  fin_cases i <;> simp [sourceBasis0,sourceBasis1]

/-- The complex coordinate columns of ANY two genuine native source vectors. -/
def complexCoordinateFrame (L : E2 →L[ℝ] ℂ) (u w : E2) :
    ActualIntersectionSign.SourceMatrix :=
  !![(L u).re,(L w).re;(L u).im,(L w).im]

theorem complexCoordinateFrame_source_mul (L : E2 →L[ℝ] ℂ) (u w : E2) :
    complexCoordinateFrame L u w=
      complexCoordinateFrame L sourceBasis0 sourceBasis1 * sourceFrameCoordinates u w := by
  have hu : L u=u 0 • L sourceBasis0+u 1 • L sourceBasis1 := by
    calc L u=L (u 0 • sourceBasis0+u 1 • sourceBasis1) := congrArg L (source_vector_coordinates u)
         _=u 0 • L sourceBasis0+u 1 • L sourceBasis1 := by simp
  have hw : L w=w 0 • L sourceBasis0+w 1 • L sourceBasis1 := by
    calc L w=L (w 0 • sourceBasis0+w 1 • sourceBasis1) := congrArg L (source_vector_coordinates w)
         _=w 0 • L sourceBasis0+w 1 • L sourceBasis1 := by simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexCoordinateFrame,sourceFrameCoordinates,Matrix.mul_apply,Fin.sum_univ_two,hu,hw] <;> ring

/-- Outward orientation is alternating bilinear in the two ACTUAL tangent
vectors, with its original normal column kept fixed. -/
theorem outwardDet_source_factor (p : CellBoundary 3) (u w : E2) :
    outwardDet p (inclusionD p u) (inclusionD p w)=
      outwardDet p (inclusionD p sourceBasis0) (inclusionD p sourceBasis1) *
        (sourceFrameCoordinates u w).det := by
  have hu : inclusionD p u=u 0 • inclusionD p sourceBasis0+u 1 • inclusionD p sourceBasis1 := by
    calc inclusionD p u=inclusionD p (u 0 • sourceBasis0+u 1 • sourceBasis1) :=
           congrArg (inclusionD p) (source_vector_coordinates u)
         _=u 0 • inclusionD p sourceBasis0+u 1 • inclusionD p sourceBasis1 := by simp
  have hw : inclusionD p w=w 0 • inclusionD p sourceBasis0+w 1 • inclusionD p sourceBasis1 := by
    calc inclusionD p w=inclusionD p (w 0 • sourceBasis0+w 1 • sourceBasis1) :=
           congrArg (inclusionD p) (source_vector_coordinates w)
         _=w 0 • inclusionD p sourceBasis0+w 1 • inclusionD p sourceBasis1 := by simp
  rw [hu,hw]
  simp [outwardDet,sourceFrameCoordinates,Matrix.det_fin_three,Matrix.det_fin_two]
  ring

/-- Comparing two actual source frames requires no chosen global sphere frame. -/
theorem coordinate_outward_cross (p : CellBoundary 3) (L : E2 →L[ℝ] ℂ)
    (u w r s : E2) :
    (complexCoordinateFrame L u w).det * outwardDet p (inclusionD p r) (inclusionD p s)=
      (complexCoordinateFrame L r s).det * outwardDet p (inclusionD p u) (inclusionD p w) := by
  rw [complexCoordinateFrame_source_mul L u w,complexCoordinateFrame_source_mul L r s,
    Matrix.det_mul,Matrix.det_mul,outwardDet_source_factor p r s,outwardDet_source_factor p u w]
  ring

/-- Existing outward-positive source frames and their actual cap jets. The
lower frame is reused verbatim, and the existing upper tangent jets are used
at the SAME source point; no physical endpoint identification occurs. -/
theorem cap_reference_frame (p : CellBoundary 3) (hp : CompressionSphere.sh p≠0) :
    ∃ r s : E2,positiveFrame p r s ∧
      (mfderiv SphereModel IPlane CompressionSphere.capCoord p) r=(2/Real.sqrt 3:ℝ) • (1:ℂ) ∧
      (mfderiv SphereModel IPlane CompressionSphere.capCoord p) s=
        (if CompressionSphere.sh p<0 then (-1:ℝ) else 1) •
          ((2/Real.sqrt 3:ℝ) • Complex.I) := by
  by_cases hn : CompressionSphere.sh p<0
  · obtain ⟨r,s,r',s',hrs,_,hr,hs,_,_⟩ := paired_positive_frames p hn
    refine ⟨r,s,hrs,hr,?_⟩
    simpa only [ite_eq_left hn,neg_one_smul] using hs
  · have hpos : 0<CompressionSphere.sh p := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hp)
    have hz : p.val 2≠0 := hp
    obtain ⟨r,hr⟩ := lift_tangent p (tangentX p) (tangentX_orthogonal p hz)
    obtain ⟨s,hs⟩ := lift_tangent p (tangentY p) (tangentY_orthogonal p hz)
    refine ⟨r,s,?_,capD_of_X p r hr,?_⟩
    · change 0<outwardDet p (inclusionD p r) (inclusionD p s)
      rw [hr,hs,outward_tangent_det p hz]
      exact div_pos zero_lt_one hpos
    · simpa only [ite_eq_right hn,one_smul] using capD_of_Y p s hs

/-- EVERY outward-positive frame has the correct cap-coordinate determinant
sign. It is derived from the real native jets and positive-frame comparison. -/
theorem capCoordinateFrame_det_sign (p : CellBoundary 3)
    (hp : CompressionSphere.sh p≠0) (u w : E2) (hpositive : positiveFrame p u w) :
    (CompressionSphere.sh p<0 →
      (complexCoordinateFrame (mfderiv SphereModel IPlane CompressionSphere.capCoord p) u w).det<0) ∧
    (0<CompressionSphere.sh p →
      0<(complexCoordinateFrame (mfderiv SphereModel IPlane CompressionSphere.capCoord p) u w).det) := by
  obtain ⟨r,s,hrs,hr,hs⟩ := cap_reference_frame p hp
  have hc := coordinate_outward_cross p
    (mfderiv SphereModel IPlane CompressionSphere.capCoord p) u w r s
  have hP : 0<outwardDet p (inclusionD p u) (inclusionD p w) := hpositive
  have hR : 0<outwardDet p (inclusionD p r) (inclusionD p s) := hrs
  constructor
  · intro hn
    have hd : (complexCoordinateFrame
        (mfderiv SphereModel IPlane CompressionSphere.capCoord p) r s).det<0 := by
      rw [complexCoordinateFrame,Matrix.det_fin_two]
      change (mfderiv SphereModel IPlane CompressionSphere.capCoord p r).re *
          (mfderiv SphereModel IPlane CompressionSphere.capCoord p s).im -
        (mfderiv SphereModel IPlane CompressionSphere.capCoord p s).re *
          (mfderiv SphereModel IPlane CompressionSphere.capCoord p r).im<0
      rw [hr,hs]
      simp [hn]
    have hm : (complexCoordinateFrame
        (mfderiv SphereModel IPlane CompressionSphere.capCoord p) u w).det *
        outwardDet p (inclusionD p r) (inclusionD p s)<0 := by
      rw [hc]
      exact mul_neg_of_neg_of_pos hd hP
    by_contra hz
    have hnon : 0≤(complexCoordinateFrame
        (mfderiv SphereModel IPlane CompressionSphere.capCoord p) u w).det := le_of_not_gt hz
    exact (not_le_of_gt hm) (mul_nonneg hnon hR.le)
  · intro hpos
    have hn : ¬CompressionSphere.sh p<0 := not_lt.mpr hpos.le
    have hd : 0<(complexCoordinateFrame
        (mfderiv SphereModel IPlane CompressionSphere.capCoord p) r s).det := by
      rw [complexCoordinateFrame,Matrix.det_fin_two]
      change 0<(mfderiv SphereModel IPlane CompressionSphere.capCoord p r).re *
          (mfderiv SphereModel IPlane CompressionSphere.capCoord p s).im -
        (mfderiv SphereModel IPlane CompressionSphere.capCoord p s).re *
          (mfderiv SphereModel IPlane CompressionSphere.capCoord p r).im
      rw [hr,hs]
      simp [hn]
    have hm : 0<(complexCoordinateFrame
        (mfderiv SphereModel IPlane CompressionSphere.capCoord p) u w).det *
        outwardDet p (inclusionD p r) (inclusionD p s) := by
      rw [hc]
      exact mul_pos hd hP
    by_contra hz
    have hnon : (complexCoordinateFrame
        (mfderiv SphereModel IPlane CompressionSphere.capCoord p) u w).det≤0 := le_of_not_gt hz
    exact (not_le_of_gt hm) (mul_nonpos_of_nonpos_of_nonneg hnon hR.le)

end Poincare4D.ActualNativeChartMixedCoefficient
#print axioms Poincare4D.ActualNativeChartMixedCoefficient.capCoordinateFrame_det_sign
