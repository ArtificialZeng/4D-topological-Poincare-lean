import C2AReduce

namespace Poincare4D.H2.C2Algebra
open Matrix

/-- Handle-slide coordinates identify the full integer kernel with a coordinate summand. -/
theorem kernelBasisTarget_holds : kernelBasisTarget := by
  classical
  intro n m A
  obtain ⟨L, r, hr, hz, hI⟩ := columnReductionTarget_holds n m A
  refine ⟨L, r, hr, colOpsMatrix_invertible L, ?_⟩
  intro v
  constructor
  · intro hv0
    let w := (colOpsMatrix (inverseOps L)).mulVec v
    have hv : v = (colOpsMatrix L).mulVec w := by
      dsimp [w]
      rw [mulVec_mulVec, colOpsMatrix_mul_inverse, one_mulVec]
    have hw0 : (A * colOpsMatrix L).mulVec w = 0 := by
      rw [← mulVec_mulVec, ← hv]
      exact hv0
    exact ⟨w, (reduced_kernel_iff _ r hz hI w).mp hw0, hv⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mulVec_mulVec]
    exact (reduced_kernel_iff _ r hz hI w).mpr hw

end Poincare4D.H2.C2Algebra
