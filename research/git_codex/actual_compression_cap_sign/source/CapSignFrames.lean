import CapSignRaw

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
namespace Poincare4D.ActualCompressionCapSign
open Set Function
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane)
open ActualCompressionCapPairing ActualCompressionHemisphereRank CanonicalSphereArcNormal

def tangentX (p : CellBoundary 3) : E3 := !₂[1,0,-p.val 0/p.val 2]
def tangentY (p : CellBoundary 3) : E3 := !₂[0,1,-p.val 1/p.val 2]

theorem tangentX_orthogonal (p : CellBoundary 3) (h : p.val 2≠0) :
    ⟪p.val,tangentX p⟫_ℝ=0 := by
  rw [real_inner_dot]
  simp [dotProduct,Fin.sum_univ_three,tangentX]
  field_simp
  ring

theorem tangentY_orthogonal (p : CellBoundary 3) (h : p.val 2≠0) :
    ⟪p.val,tangentY p⟫_ℝ=0 := by
  rw [real_inner_dot]
  simp [dotProduct,Fin.sum_univ_three,tangentY]
  field_simp
  ring

theorem outward_tangent_det (p : CellBoundary 3) (h : p.val 2≠0) :
    outwardDet p (tangentX p) (tangentY p)=1/p.val 2 := by
  have hs := CompressionSphere.sphere_eq p
  change p.val 0^2+p.val 1^2+p.val 2^2=1 at hs
  simp [outwardDet,tangentX,tangentY,Matrix.det_fin_three]
  field_simp
  nlinarith [hs]

theorem outward_neg_tangent_det (p : CellBoundary 3) :
    outwardDet p (tangentX p) (-tangentY p)=
      -outwardDet p (tangentX p) (tangentY p) := by
  simp [outwardDet,tangentX,tangentY,Matrix.det_fin_three]
  ring

theorem lift_tangent (p : CellBoundary 3) (v : E3) (h : ⟪p.val,v⟫_ℝ=0) :
    ∃ u:E2, inclusionD p u=v := by
  have hv : v∈(ℝ ∙ p.val)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h
  rw [←cell_sphere_inclusion_range p] at hv
  exact hv

theorem capD_of_X (p : CellBoundary 3) (u:E2) (hu:inclusionD p u=tangentX p) :
    mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p u=
      (2/Real.sqrt 3:ℝ) • (1:ℂ) := by
  rw [original_capCoord_native_derivative]
  change capProjection (inclusionD p u)=_
  rw [hu]
  simp [capProjection,horizontalProjection_apply,tangentX]
  rfl

theorem capD_of_Y (p : CellBoundary 3) (u:E2) (hu:inclusionD p u=tangentY p) :
    mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p u=
      (2/Real.sqrt 3:ℝ) • Complex.I := by
  rw [original_capCoord_native_derivative]
  change capProjection (inclusionD p u)=_
  rw [hu]
  simp [capProjection,horizontalProjection_apply,tangentY]
  rfl

theorem capD_of_negY (p : CellBoundary 3) (u:E2) (hu:inclusionD p u= -tangentY p) :
    mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p u=
      -((2/Real.sqrt 3:ℝ) • Complex.I) := by
  rw [original_capCoord_native_derivative]
  change capProjection (inclusionD p u)=_
  rw [hu,map_neg]
  simp [capProjection,horizontalProjection_apply,tangentY]
  rfl

/-- Positive frames for the TRUE sphere orientation. Their cap-coordinate
readouts have opposite second columns; this sign is computed, not assumed. -/
theorem paired_positive_frames (p : CellBoundary 3) (hp:CompressionSphere.sh p<0) :
    ∃ u w u' w':E2,
      positiveFrame p u w ∧ positiveFrame (capReflect p) u' w' ∧
      mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p u=(2/Real.sqrt 3:ℝ) • (1:ℂ) ∧
      mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p w= -((2/Real.sqrt 3:ℝ) • Complex.I) ∧
      mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord (capReflect p) u'=(2/Real.sqrt 3:ℝ) • (1:ℂ) ∧
      mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord (capReflect p) w'=(2/Real.sqrt 3:ℝ) • Complex.I := by
  have hn:p.val 2<0:=hp
  have hpn:p.val 2≠0:=ne_of_lt hn
  have hrn:0<(capReflect p).val 2 := by change 0< -p.val 2; linarith
  have hrz:(capReflect p).val 2≠0:=ne_of_gt hrn
  obtain ⟨u,hu⟩:=lift_tangent p (tangentX p) (tangentX_orthogonal p hpn)
  obtain ⟨w,hw⟩:=lift_tangent p (-tangentY p) (by rw [inner_neg_right,tangentY_orthogonal p hpn,neg_zero])
  obtain ⟨u',hu'⟩:=lift_tangent (capReflect p) (tangentX (capReflect p))
    (tangentX_orthogonal _ hrz)
  obtain ⟨w',hw'⟩:=lift_tangent (capReflect p) (tangentY (capReflect p))
    (tangentY_orthogonal _ hrz)
  refine ⟨u,w,u',w',?_,?_,capD_of_X p u hu,capD_of_negY p w hw,
    capD_of_X _ _ hu',capD_of_Y _ _ hw'⟩
  · change 0<outwardDet p (inclusionD p u) (inclusionD p w)
    rw [hu,hw,outward_neg_tangent_det,outward_tangent_det p hpn]
    exact neg_pos.mpr (div_neg_of_pos_of_neg zero_lt_one hn)
  · change 0<outwardDet (capReflect p) (inclusionD (capReflect p) u') (inclusionD (capReflect p) w')
    rw [hu',hw',outward_tangent_det _ hrz]
    exact div_pos zero_lt_one hrn

end Poincare4D.ActualCompressionCapSign
