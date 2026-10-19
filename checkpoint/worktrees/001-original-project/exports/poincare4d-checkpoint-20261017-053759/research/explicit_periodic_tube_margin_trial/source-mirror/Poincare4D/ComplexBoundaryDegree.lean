import Poincare4D.BallBoundaryDegree
import Poincare4D.ComplexNormalIndex
import Poincare4D.PuncturedNormalWinding
import DifferentialGeometry.Topology.FundamentalGroup.Sphere

/-! The finite regular complex normal index is the degree of its actual
normalized boundary map. Circle coordinates use the same real linear
isometry on source and target, with a pointwise phase formula. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ComplexBoundaryDegree
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.LocalDegree
open ComplexNormalIndex FiniteOuterTorusTwist

attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid

def ballMap {r : ℝ} {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 r)) :
    C(closedBall (0 : E) r, E) :=
  ⟨fun x => euclideanMap f x.val, (continuousOn_euclideanMap hf).domRestrict⟩

theorem ballMap_boundary_nonzero {r : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall 0 r)) (hb : ∀ z ∈ sphere 0 r, f z ≠ 0) :
    ∀ x : closedBall (0 : E) r, x.val ∈ sphere 0 r → ballMap hf x ≠ 0 :=
  fun x hx => euclidean_boundary_nonzero hb x.val hx

def boundarySphereMap {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r)) (hb : ∀ z ∈ sphere 0 r, f z ≠ 0) :
    C(EuclideanSphere 1, EuclideanSphere 1) :=
  BallBoundaryDegree.normalizedBoundaryMap 0 r hr (ballMap hf) (ballMap_boundary_nonzero hf hb)

theorem boundarySphereMap_apply {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r)) (hb : ∀ z ∈ sphere 0 r, f z ≠ 0)
    (v : EuclideanSphere 1) :
    (boundarySphereMap hr hf hb v : E) =
      coordinates (‖f (r • coordinates.symm v.val)‖⁻¹ • f (r • coordinates.symm v.val)) := by
  rw [boundarySphereMap, BallBoundaryDegree.normalizedBoundaryMap_apply]
  change ‖coordinates (f (coordinates.symm (0 + r • v.val)))‖⁻¹ •
    coordinates (f (coordinates.symm (0 + r • v.val))) = _
  simp only [zero_add, map_smul, LinearIsometryEquiv.norm_map]

theorem normalIndex_eq_ballDegree {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r)) (hfinite : (zeroSet r f).Finite)
    (hb : ∀ z ∈ sphere 0 r, f z ≠ 0)
    (hd : ∀ z ∈ zeroSet r f, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ zeroSet r f, (fderiv ℝ f z).toLinearMap.det ≠ 0) :
    normalIndex r f = euclideanBallDegree hr (ballMap hf) (ballMap_boundary_nonzero hf hb) := by
  rw [normalIndex_eq_euclidean_localDegrees hf hfinite hb hd hdet]
  exact (euclideanBallDegree_eq_finsum_localDegrees hr
    (continuousOn_euclideanMap hf) (euclideanZeroSet_finite hfinite)
    (euclidean_boundary_nonzero hb)).symm

theorem normalIndex_eq_boundarySphereDegree {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r)) (hfinite : (zeroSet r f).Finite)
    (hb : ∀ z ∈ sphere 0 r, f z ≠ 0)
    (hd : ∀ z ∈ zeroSet r f, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ zeroSet r f, (fderiv ℝ f z).toLinearMap.det ≠ 0) :
    normalIndex r f = euclideanSphereDegree (boundarySphereMap hr hf hb) :=
  (normalIndex_eq_ballDegree hr hf hfinite hb hd hdet).trans
    (BallBoundaryDegree.euclideanBallDegree_eq_normalizedBoundaryDegree 0 r hr
      (ballMap hf) (ballMap_boundary_nonzero hf hb))

def circleCoordinates : loopCircle ≃ₜ EuclideanSphere 1 :=
  phaseCoordinate.trans circleSphereOneHomeomorph

theorem circleCoordinates_apply (θ : loopCircle) :
    (circleCoordinates θ : E) = coordinates (phaseCoordinate θ : ℂ) := rfl

def boundaryAngle {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r)) (hb : ∀ z ∈ sphere 0 r, f z ≠ 0) :
    C(loopCircle, loopCircle) :=
  (circleCoordinates.symm : C(EuclideanSphere 1, loopCircle)).comp
    ((boundarySphereMap hr hf hb).comp (circleCoordinates : C(loopCircle, EuclideanSphere 1)))

theorem boundarySphereMap_circleCoordinates {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r)) (hb : ∀ z ∈ sphere 0 r, f z ≠ 0)
    (θ : loopCircle) :
    boundarySphereMap hr hf hb (circleCoordinates θ) =
      circleCoordinates (boundaryAngle hr hf hb θ) :=
  (circleCoordinates.apply_symm_apply _).symm

theorem boundary_value_ne_zero {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hb : ∀ z ∈ sphere 0 r, f z ≠ 0) (θ : loopCircle) :
    f (r • (phaseCoordinate θ : ℂ)) ≠ 0 := by
  apply hb
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    Circle.norm_coe, mul_one]

theorem boundaryAngle_apply {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r)) (hb : ∀ z ∈ sphere 0 r, f z ≠ 0)
    (θ : loopCircle) :
    boundaryAngle hr hf hb θ = phaseCoordinate.symm
      (FramingInvariant.phase (f (r • (phaseCoordinate θ : ℂ)))
        (boundary_value_ne_zero hr hb θ)) := by
  apply circleCoordinates.injective
  rw [← boundarySphereMap_circleCoordinates]
  apply Subtype.ext
  simp only [boundarySphereMap_apply, circleCoordinates_apply,
    LinearIsometryEquiv.symm_apply_apply, Homeomorph.apply_symm_apply]
  congr 1
  rw [FramingInvariant.phase_coe, Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv]
  exact mul_comm _ _

theorem boundarySphereMap_eq_conjugate {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r)) (hb : ∀ z ∈ sphere 0 r, f z ≠ 0) :
    boundarySphereMap hr hf hb =
      (circleCoordinates : C(loopCircle, EuclideanSphere 1)).comp
        ((boundaryAngle hr hf hb).comp
          (circleCoordinates.symm : C(EuclideanSphere 1, loopCircle))) := by
  apply ContinuousMap.ext
  intro v
  have h := boundarySphereMap_circleCoordinates hr hf hb (circleCoordinates.symm v)
  rw [Homeomorph.apply_symm_apply] at h
  simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_coe] using h

def boundaryWinding {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r)) (hb : ∀ z ∈ sphere 0 r, f z ≠ 0) : ℤ := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact AddCircle.windingNumber
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (FramingInvariant.baseCircleLoop.map (boundaryAngle hr hf hb).continuous)))

end Poincare4D.ComplexBoundaryDegree
