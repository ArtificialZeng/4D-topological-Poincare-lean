import Submission.P4D.Port436
import Submission.P4D.ActualCompactConvexDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set CategoryTheory

namespace LashofNormedCompactConvexDifferential
variable {E : Type*} [oldNorm : NormedAddCommGroup E] [oldSpace : NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E}

/-- The original differential on an arbitrary compact convex carrier in a
four-dimensional real normed space. The local Hilbert renorming below preserves
the original topology definitionally and does not alter the original set K. -/
theorem actual_compact_convex_differential_homotopy_equivalence
    (h4 : Module.finrank ℝ E = 4) (hK : IsCompact K) (hconv : Convex ℝ K)
    (p : E) (hpK : p ∈ K) :
    ∃ r : LashofFormalGermSSet.formal (E := E) E E K ⟶
        LashofRegularGermSSet.regular E E K,
      Nonempty (SSet.Homotopy (LashofFormalGermSSet.differential (E := E) E E K ≫ r)
        (𝟙 (LashofRegularGermSSet.regular E E K))) ∧
      Nonempty (SSet.Homotopy (r ≫ LashofFormalGermSSet.differential (E := E) E E K)
        (𝟙 (LashofFormalGermSSet.formal (E := E) E E K))) := by
  let originalFormal := LashofFormalGermSSet.formal (E := E) E E K
  let originalDifferential := LashofFormalGermSSet.differential (E := E) E E K
  let originalTopology : TopologicalSpace E := inferInstance
  let originalModule : Module ℝ E := oldSpace.toModule
  let H := EuclideanSpace ℝ (Fin 4)
  let e : E ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq (by simpa [H] using h4)
  let pulled : NormedAddCommGroup E := NormedAddCommGroup.induced E H e e.injective
  let : TopologicalSpace E := originalTopology
  have htop : oldNorm.toMetricSpace.toUniformSpace.toTopologicalSpace =
      pulled.toMetricSpace.toUniformSpace.toTopologicalSpace :=
    e.toHomeomorph.isEmbedding.eq_induced
  let newNorm : NormedAddCommGroup E :=
    { pulled with toMetricSpace := @MetricSpace.replaceTopology E originalTopology pulled.toMetricSpace htop }
  let : Module ℝ E := originalModule
  let newSpace : NormedSpace ℝ E :=
    { oldSpace.toModule with
      norm_smul_le := by
        intro a x
        change ‖e (a • x)‖ ≤ ‖a‖ * ‖e x‖
        rw [map_smul]
        exact norm_smul_le a (e x) }
  let newInner : InnerProductSpace ℝ E :=
    { newSpace with
      inner := fun x y => inner ℝ (e x) (e y)
      norm_sq_eq_re_inner := by intro x; exact norm_sq_eq_re_inner (e x)
      conj_inner_symm := by intro x y; exact inner_conj_symm (e x) (e y)
      add_left := by intro x y z; change inner ℝ (e (x+y)) (e z) = _; rw [map_add,inner_add_left]
      smul_left := by intro x y r; change inner ℝ (e (r • x)) (e y) = _; rw [map_smul,inner_smul_left] }
  have _topology_unchanged : (inferInstance : TopologicalSpace E) = originalTopology := rfl
  have _module_unchanged : newInner.toModule = originalModule := rfl
  have _formal_unchanged : LashofFormalGermSSet.formal (E := E) E E K = originalFormal := rfl
  have _differential_unchanged :
      LashofFormalGermSSet.differential (E := E) E E K = originalDifferential := rfl
  exact LashofActualCompactConvexDifferential.actual_compact_convex_differential_homotopy_equivalence
    h4 hK hconv p hpK

#print axioms actual_compact_convex_differential_homotopy_equivalence
end LashofNormedCompactConvexDifferential
