import DifferentialGeometry.Topology.LocalDegree.Product
import DifferentialGeometry.Topology.LocalDegree.SphereSuspension.RadialExtension
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonCapFreeBoundary
open Set Metric Topology Function
open DifferentialGeometry.LocalDegree

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)

private def pairReshuffle : ((E2 × ℝ) × ℝ) ≃L[ℝ] (ℂ × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => (Complex.equivRealProdCLM.symm (p.1.2,p.2),
      Complex.orthonormalBasisOneI.repr.symm p.1.1)
    invFun := fun p => ((Complex.orthonormalBasisOneI.repr p.2,p.1.re),p.1.im)
    left_inv := by
      intro p
      apply Prod.ext
      · apply Prod.ext
        · exact Complex.orthonormalBasisOneI.repr.apply_symm_apply _
        · simp [Complex.equivRealProdCLM_symm_apply]
      · simp [Complex.equivRealProdCLM_symm_apply]
    right_inv := by
      intro p
      apply Prod.ext
      · exact Complex.equivRealProdCLM.symm_apply_apply p.1
      · exact Complex.orthonormalBasisOneI.repr.symm_apply_apply _
    map_add' := by
      intro p q
      apply Prod.ext
      · exact map_add Complex.equivRealProdCLM.symm (p.1.2,p.2) (q.1.2,q.2)
      · exact map_add Complex.orthonormalBasisOneI.repr.symm _ _
    map_smul' := by
      intro a p
      apply Prod.ext
      · exact map_smul Complex.equivRealProdCLM.symm a (p.1.2,p.2)
      · exact map_smul Complex.orthonormalBasisOneI.repr.symm a _ }

/-- Coordinates adapted to the TWO actual native product-degree operations.
No chosen orthonormal equator is identified with a literal coordinate plane. -/
def coneProductChart : E4 ≃L[ℝ] (ℂ × ℂ) :=
  (euclideanProductChart 2).trans
    (((euclideanProductChart 1).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans pairReshuffle)

private theorem coneProductChart_symm (z w : ℂ) :
    coneProductChart.symm (z,w) =
      euclideanProductPoint 2
        (euclideanProductPoint 1 (Complex.orthonormalBasisOneI.repr w) z.re) z.im := rfl

/-- The continuous norm-preserving cone on an actual circle map. -/
def complexCone (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) : C(ℂ,ℂ) :=
  ⟨fun w => Complex.orthonormalBasisOneI.repr.symm
      (sphereRadialExtension ρ (Complex.orthonormalBasisOneI.repr w)),
    Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      ((sphereRadialExtension ρ).continuous.comp Complex.orthonormalBasisOneI.repr.continuous)⟩

@[simp] theorem complexCone_norm (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) (w : ℂ) :
    ‖complexCone ρ w‖ = ‖w‖ := by
  change ‖Complex.orthonormalBasisOneI.repr.symm
    (sphereRadialExtension ρ (Complex.orthonormalBasisOneI.repr w))‖ = ‖w‖
  rw [LinearIsometryEquiv.norm_map,sphereRadialExtension_norm,LinearIsometryEquiv.norm_map]

@[simp] theorem complexCone_zero (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) :
    complexCone ρ 0 = 0 := by simp [complexCone]

private theorem radialExtension_smul_nonneg
    (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) {a : ℝ} (ha : 0 ≤ a) (x : E2) :
    sphereRadialExtension ρ (a • x) = a • sphereRadialExtension ρ x := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hx : x = 0
  · simp [hx]
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  rw [sphereRadialExtension_apply_of_ne_zero ρ (smul_ne_zero ha0 hx),
    sphereRadialExtension_apply_of_ne_zero ρ hx,norm_smul,Real.norm_eq_abs,abs_of_pos hapos]
  have he : ((homeomorphUnitSphereProd E2) ⟨a • x,smul_ne_zero ha0 hx⟩).1 =
      ((homeomorphUnitSphereProd E2) ⟨x,hx⟩).1 := by
    apply Subtype.ext
    simp only [homeomorphUnitSphereProd_apply_fst_coe,norm_smul,Real.norm_eq_abs,abs_of_pos hapos,
      mul_inv_rev,smul_smul]
    rw [mul_assoc,inv_mul_cancel₀ ha0,mul_one]
  rw [he,mul_smul]

theorem complexCone_smul_nonneg
    (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) {a : ℝ} (ha : 0 ≤ a) (w : ℂ) :
    complexCone ρ (a • w) = a • complexCone ρ w := by
  simp only [complexCone,ContinuousMap.coe_mk,map_smul]
  rw [radialExtension_smul_nonneg ρ ha,map_smul]

/-- The original native four-dimensional field, not a postulated suspension. -/
def doubleProductField (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) : E4 → E4 :=
  euclideanProductField (euclideanProductField (sphereRadialExtension ρ))

theorem doubleProductField_coordinates
    (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) (p : ℂ × ℂ) :
    doubleProductField ρ (coneProductChart.symm p) =
      coneProductChart.symm (p.1,complexCone ρ p.2) := by
  rw [coneProductChart_symm,coneProductChart_symm]
  simp only [doubleProductField,euclideanProductField_point,complexCone,ContinuousMap.coe_mk,
    LinearIsometryEquiv.apply_symm_apply]

private theorem cone_isolatingRadius
    (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) :
    IsolatingRadius (sphereRadialExtension ρ) 0 1 := by
  refine ⟨zero_lt_one,(sphereRadialExtension ρ).continuous.continuousOn,?_⟩
  intro x _
  constructor
  · intro h
    have hh := congrArg norm h
    simpa only [sphereRadialExtension_norm,norm_zero,norm_eq_zero] using hh
  · rintro rfl
    exact sphereRadialExtension_zero ρ

/-- TWO applications of the proved product theorem preserve the circle degree. -/
theorem doubleProductField_degree
    (ρ : C(EuclideanSphere 1,EuclideanSphere 1)) :
    euclideanLocalDegree (doubleProductField ρ) 0
        (isolatedZero_euclideanProduct (isolatedZero_euclideanProduct ⟨1,cone_isolatingRadius ρ⟩)) =
      euclideanSphereDegree ρ := by
  unfold doubleProductField
  rw [euclideanLocalDegree_product_zero
    (isolatedZero_euclideanProduct ⟨1,cone_isolatingRadius ρ⟩),
    euclideanLocalDegree_product_zero ⟨1,cone_isolatingRadius ρ⟩]
  rw [euclideanLocalDegree_eq_sphereDegree _ (cone_isolatingRadius ρ) ⟨1,zero_lt_one,le_rfl⟩]
  congr 1
  ext x
  simp [sphereMap_apply,sphereRadialExtension_sphere,norm_eq_of_mem_sphere]

end Poincare4D.CassonCapFreeBoundary
