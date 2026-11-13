import TriadR5ModelTransfer
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace WithLp
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR5.Cylinder
abbrev E1 := EuclideanSpace ℝ (Fin 1)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev H0 := ModelProd (EuclideanHalfSpace 1) E3
abbrev I0 := (𝓡∂ 1).prod (𝓡 3)

def coordinateLinear : (E1 × E3) ≃ₗ[ℝ] E4 where
  toFun := fun x => toLp 2 (Fin.cons (x.1 0) (fun i => x.2 i))
  invFun := fun x => (toLp 2 (fun _ => x 0),toLp 2 (fun i => x i.succ))
  left_inv := by
    intro x
    apply Prod.ext
    · ext i; fin_cases i; rfl
    · ext i; rfl
  right_inv := by
    intro x
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  map_add' := by
    intro x y
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  map_smul' := by
    intro c x
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

def coordinates : (E1 × E3) ≃L[ℝ] E4 := coordinateLinear.toContinuousLinearEquiv

def halfCoordinates : H0 ≃ₜ EuclideanHalfSpace 4 where
  toFun := fun x => ⟨coordinates (x.1.val,x.2),x.1.property⟩
  invFun := fun x => (⟨(coordinates.symm x.val).1,x.property⟩,(coordinates.symm x.val).2)
  left_inv := by
    rintro ⟨⟨a,ha⟩,b⟩
    apply Prod.ext
    · apply Subtype.ext
      ext i; fin_cases i; rfl
    · rfl
  right_inv := by
    intro x
    apply Subtype.ext
    exact coordinates.apply_symm_apply x.val
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

abbrev I4 := I0.transContinuousLinearEquiv coordinates

theorem forward (x : H0) : (𝓡∂ 4) (halfCoordinates x) = I4 x := rfl

theorem inverse (x : E4) : halfCoordinates (I4.symm x) = (𝓡∂ 4).symm x := by
  apply Subtype.ext
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (Function.update (fun _ : Fin 1 => x 0) 0 (max (x 0) 0)) 0 =
      (Function.update x.ofLp 0 (max (x 0) 0)) 0
    simp
  · change x j.succ = (Function.update x.ofLp 0 (max (x 0) 0)) j.succ
    simp

abbrev Sphere3 := Metric.sphere (0 : E4) 1
abbrev P := unitInterval × Sphere3
instance originalManifold : IsManifold I0 ∞ P := inferInstance

def charts : ChartedSpace (EuclideanHalfSpace 4) P := changeModelCharts halfCoordinates

theorem manifold : letI := charts; IsManifold (𝓡∂ 4) ∞ P :=
  changeModel_isManifold I4 (𝓡∂ 4) halfCoordinates forward inverse

attribute [instance] charts
instance cylinderManifold : IsManifold (𝓡∂ 4) ∞ P := manifold

def modelDiffeomorph : P ≃ₘ^∞⟮I0, 𝓡∂ 4⟯ P :=
  (ContinuousLinearEquiv.toTransContinuousLinearEquiv I0 P coordinates).trans
    { toEquiv := Equiv.refl P
      contMDiff_toFun := (changeModel_id_smooth I4 (𝓡∂ 4)
        halfCoordinates forward inverse).1
      contMDiff_invFun := (changeModel_id_smooth I4 (𝓡∂ 4)
        halfCoordinates forward inverse).2 }

end Poincare4D.TriadContractR5.Cylinder
