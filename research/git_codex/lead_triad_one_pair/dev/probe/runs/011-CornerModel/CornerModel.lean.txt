import LocalCornerObstruction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology
namespace Poincare4D.TriadContractR3.OnePair.CornerObstruction

/-- The usual local corner smoothing in two normal coordinates, times R^3. -/
def cornerMap (x : E) : E := ![x 0 * x 1, x 0 - x 1, x 2, x 3, x 4]

def oldPatch : F →L[ℝ] E := ContinuousLinearMap.pi
  ![0, -(ContinuousLinearMap.proj 0), ContinuousLinearMap.proj 1,
    ContinuousLinearMap.proj 2, ContinuousLinearMap.proj 3]

theorem cornerMap_differentiable : Differentiable ℝ cornerMap := by
  apply differentiable_pi.2
  intro i
  fin_cases i <;> dsimp [cornerMap] <;> fun_prop

theorem cornerMap_nonnegative (x : E) (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1) :
    0 ≤ normal (cornerMap x) := by
  exact mul_nonneg h0 h1

theorem cornerMap_free (x : E) (h : x 1 = 0) : normal (cornerMap x) = 0 := by
  simp [normal, cornerMap, h]

theorem cornerMap_foot (w : F) :
    cornerMap (Fin.cases 0 w) = oldPatch w := by
  ext i
  fin_cases i <;> simp [cornerMap,oldPatch] <;> rfl

theorem cornerMap_injective_on_quadrant :
    InjOn cornerMap {x : E | 0 ≤ x 0 ∧ 0 ≤ x 1} := by
  intro x hx y hy hxy
  have hp : x 0 * x 1 = y 0 * y 1 := congrFun hxy 0
  have hd : x 0 - x 1 = y 0 - y 1 := congrFun hxy 1
  have hds := congrArg (fun r : ℝ => r ^ 2) hd
  have hs : (x 0 + x 1) ^ 2 = (y 0 + y 1) ^ 2 := by nlinarith [hds]
  have hs' : x 0 + x 1 = y 0 + y 1 :=
    (sq_eq_sq₀ (by linarith [hx.1,hx.2]) (by linarith [hy.1,hy.2])).mp hs
  ext i
  fin_cases i
  · change x 0 = y 0
    linarith
  · change x 1 = y 1
    linarith
  · exact congrFun hxy 2
  · exact congrFun hxy 3
  · exact congrFun hxy 4

/-- The geometric seam/free-face conditions are consistent, with rank loss. -/
theorem cornerMap_not_immersed : ¬ Injective (fderiv ℝ cornerMap 0) := by
  apply no_immersed_last_handle_corner cornerMap (fderiv ℝ cornerMap 0)
    oldPatch oldPatch cornerMap_differentiable.differentiableAt.hasFDerivAt
    oldPatch.hasFDerivAt
  · ext i
    fin_cases i <;> simp [cornerMap,oldPatch]
  · simp [normal,cornerMap]
  · exact Eventually.of_forall (by intro w; simp [normal,oldPatch])
  · exact Eventually.of_forall (by intro t; simp [normal,cornerMap])
  · intro i
    apply Eventually.of_forall
    intro t
    ext j
    fin_cases i <;> fin_cases j <;> simp [cornerMap,oldPatch]


open scoped Manifold
open CompactTriadInterface
variable {A B X L U : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace L] [TopologicalSpace U]
  [ChartedSpace Poincare4D.TriadContractR3.H X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]

/-- The frozen full-free-face equation puts the corner on the final boundary. -/
theorem full_free_face_forced_boundary (T : OneTriad A B X L U)
    (j : Fin T.filtration.three) (q : Handle 3) (hq : q ∈ FreeFace 3) :
    T.filtration.threeLayer.cells (j,q) ∈ Model.boundary X := by
  rw [T.boundary_eq]
  apply Or.inr
  rw [T.filtration.threeLayer.upper_eq]
  exact Or.inr ⟨(j,q),hq,rfl⟩

/-- Its boundary defining coordinate is zero in the actual final upper collar. -/
theorem full_free_face_forced_normal_zero (T : OneTriad A B X L U)
    (j : Fin T.filtration.three) (q : Handle 3) (hq : q ∈ FreeFace 3)
    (hs : T.filtration.threeLayer.cells (j,q) ∈ T.upperCollar.collar.source) :
    (T.upperCollar.collar (T.filtration.threeLayer.cells (j,q))).2.val 0 = 0 := by
  apply (T.upperCollar.face_iff _ hs).mp
  rw [T.filtration.threeLayer.upper_eq]
  exact Or.inr ⟨(j,q),hq,rfl⟩

end Poincare4D.TriadContractR3.OnePair.CornerObstruction
