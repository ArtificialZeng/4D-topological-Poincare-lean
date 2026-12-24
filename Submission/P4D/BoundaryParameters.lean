import Submission.P4D.Port436
import Submission.P4D.RegularGermSSet
import Submission.P4D.RegularBoundaryPasting
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The literal affine parameters of abstract boundary simplices land in the
geometric whole boundary. This is the parameter bridge for the regular-germ
boundary cylinder; no membership or naturality is assumed. -/
noncomputable section
open CategoryTheory Opposite
open scoped Simplicial ContinuousMap
open LashofRegularGermSSet LashofRegularBoundaryPasting

namespace LashofBoundaryParameters
universe u

theorem parameterMap_mem_boundary {m : ℕ} {n : SimplexCategory}
    (θ : (SSet.boundary.{u} (m + 1)).obj (op n)) (x : Parameter n) :
    parameterMap (SSet.stdSimplex.objEquiv θ.val) x ∈ Boundary m := by
  classical
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range θ.val).mp θ.property
  refine ⟨j, ?_⟩
  change FunOnFinite.linearMap ℝ ℝ
    (SSet.stdSimplex.objEquiv θ.val).toOrderHom x.val j = 0
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro k hk
  exact (hj ⟨k, (Finset.mem_filter.mp hk).2⟩).elim

/-- The original affine parameter map, with its proved boundary codomain. -/
def boundaryParameter {m : ℕ} {n : SimplexCategory}
    (θ : (SSet.boundary.{u} (m + 1)).obj (op n)) :
    C(Parameter n, Boundary m) :=
  ⟨fun x => ⟨parameterMap (SSet.stdSimplex.objEquiv θ.val) x,
    parameterMap_mem_boundary θ x⟩,
    (parameterMap (SSet.stdSimplex.objEquiv θ.val)).continuous.subtype_mk _⟩

@[simp] theorem boundaryInclusion_boundaryParameter {m : ℕ} {n : SimplexCategory}
    (θ : (SSet.boundary.{u} (m + 1)).obj (op n)) :
    (boundaryInclusion m).comp (boundaryParameter θ) =
      parameterMap (SSet.stdSimplex.objEquiv θ.val) := rfl

@[simp] theorem boundaryParameter_natural {m : ℕ} {n n' : SimplexCategory}
    (a : n' ⟶ n) (θ : (SSet.boundary.{u} (m + 1)).obj (op n)) :
    boundaryParameter ((SSet.boundary (m + 1)).toSSet.map a.op θ) =
      (boundaryParameter θ).comp (parameterMap a) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change parameterMap (a ≫ SSet.stdSimplex.objEquiv θ.val) x =
    parameterMap (SSet.stdSimplex.objEquiv θ.val) (parameterMap a x)
  rw [parameterMap_comp]
  rfl

end LashofBoundaryParameters
#print axioms LashofBoundaryParameters.parameterMap_mem_boundary
#print axioms LashofBoundaryParameters.boundaryParameter
#print axioms LashofBoundaryParameters.boundaryInclusion_boundaryParameter
#print axioms LashofBoundaryParameters.boundaryParameter_natural
