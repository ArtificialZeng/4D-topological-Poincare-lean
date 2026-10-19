import Poincare4D.CircleHomologyAction
import Poincare4D.NativeWindingTransport
import Poincare4D.ComplexBoundaryDegree

/-! The degree/native-winding comparison for arbitrary circle maps, with
no target-basepoint restriction, and its actual complex boundary consumer. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CircleDegreeWinding
open Set Metric Topology
open scoped unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.LocalDegree
open NativeWindingTransport CircleHomologyWinding

def centeringHomotopy {p : ℝ} [Fact (0 < p)]
    (ρ : C(AddCircle p, AddCircle p)) : ρ.Homotopy (centeredCircleMap ρ) where
  toFun q := ρ q.2 - (((q.1 : ℝ) * (AddCircle.equivIco p 0 (ρ 0) : ℝ) : ℝ) : AddCircle p)
  continuous_toFun := by fun_prop
  map_zero_left z := by simp
  map_one_left z := by
    change ρ z - (((1 : ℝ) * (AddCircle.equivIco p 0 (ρ 0) : ℝ) : ℝ) : AddCircle p) = _
    rw [one_mul, AddCircle.coe_equivIco]
    rfl

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def conjugateCenteringHomotopy (e : loopCircle ≃ₜ EuclideanSphere 1)
    (ρ : C(loopCircle, loopCircle)) :
    (conjugateMap e ρ).Homotopy (conjugateMap e (centeredCircleMap ρ)) :=
  (ContinuousMap.Homotopy.refl (e : C(loopCircle, EuclideanSphere 1))).comp
    ((centeringHomotopy ρ).comp
      (ContinuousMap.Homotopy.refl (e.symm : C(EuclideanSphere 1, loopCircle))))

theorem degree_eq_native_winding (e : loopCircle ≃ₜ EuclideanSphere 1)
    (ρ : C(loopCircle, loopCircle)) :
    euclideanSphereDegree (conjugateMap e ρ) =
      AddCircle.windingNumber (FundamentalGroup.fromPath
        ⟦TwoKinkFundamentalGroup.standardCircleLoop.map ρ.continuous⟧) := by
  rw [euclideanSphereDegree_eq_of_homotopy (conjugateCenteringHomotopy e ρ),
    euclideanSphereDegree_conjugate_native e (centeredCircleMap ρ) (centeredCircleMap_zero ρ)]
  exact (NativeWindingTransport.windingNumber_cast
    (TwoKinkFundamentalGroup.standardCircleLoop.map (centeredCircleMap ρ).continuous)
    (centeredCircleMap_zero ρ).symm).symm.trans
      (windingNumber_centeredCircleMap ρ TwoKinkFundamentalGroup.standardCircleLoop)

theorem standardCircleLoop_eq_baseCircleLoop :
    TwoKinkFundamentalGroup.standardCircleLoop = FramingInvariant.baseCircleLoop := by
  ext t
  exact (FramingInvariant.baseCircleLoop_apply t).symm

theorem boundarySphereDegree_eq_winding {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r)) (hb : ∀ z ∈ sphere 0 r, f z ≠ 0) :
    euclideanSphereDegree (ComplexBoundaryDegree.boundarySphereMap hr hf hb) =
      ComplexBoundaryDegree.boundaryWinding hr hf hb := by
  have h := degree_eq_native_winding ComplexBoundaryDegree.circleCoordinates
    (ComplexBoundaryDegree.boundaryAngle hr hf hb)
  rw [standardCircleLoop_eq_baseCircleLoop] at h
  rw [ComplexBoundaryDegree.boundarySphereMap_eq_conjugate]
  exact h

theorem normalIndex_eq_boundaryWinding {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r)) (hfinite : (ComplexNormalIndex.zeroSet r f).Finite)
    (hb : ∀ z ∈ sphere 0 r, f z ≠ 0)
    (hd : ∀ z ∈ ComplexNormalIndex.zeroSet r f, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ ComplexNormalIndex.zeroSet r f, (fderiv ℝ f z).toLinearMap.det ≠ 0) :
    ComplexNormalIndex.normalIndex r f = ComplexBoundaryDegree.boundaryWinding hr hf hb :=
  (ComplexBoundaryDegree.normalIndex_eq_boundarySphereDegree hr hf hfinite hb hd hdet).trans
    (boundarySphereDegree_eq_winding hr hf hb)

end Poincare4D.CircleDegreeWinding
