import PrescribedFramedTarget

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedFramedNeighborhood
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersedNormalThickening

/-- Dimension four turns an actually injective block into a real CLE. -/
theorem four_block_equiv (F : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hi : Injective F) :
    ∃ L : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4), F = L.toContinuousLinearMap := by
  have hdim : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp
  exact ⟨(F.toLinearMap.linearEquivOfInjective hi hdim).toContinuousLinearEquiv,rfl⟩

/-- Independence of the GIVEN quotient columns proves injection of the actual
horizontal/normal block. No quotient basis or full-jet equivalence is assumed. -/
theorem prescribed_block_injective
    (A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) (hA : Injective A)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 4))
    (hind : LinearIndependent ℝ
      (fun i => (Submodule.Quotient.mk (v i) : (EuclideanSpace ℝ (Fin 4)) ⧸ A.range))) :
    Injective (A.coprod (frameColumn v).toContinuousLinearMap) := by
  let q := A.range.mkQ
  let N : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := (frameColumn v).toContinuousLinearMap
  have hqA (a : ℂ) : q (A a) = 0 :=
    (Submodule.Quotient.mk_eq_zero A.range).mpr ⟨a,rfl⟩
  have hqN (a : ℂ) : q (N a) = ∑ i : Fin 2, Complex.basisOneI.repr a i • q (v i) := by
    change q (frameColumn v a) = _
    rw [frameColumn_eq_sum]
    simp only [map_sum,map_smul]
  have hNi : Injective (q.comp N.toLinearMap) := by
    intro w t h
    apply Complex.basisOneI.repr.injective
    have he : ∑ i : Fin 2, (Complex.basisOneI.repr w i - Complex.basisOneI.repr t i) • q (v i) = 0 := by
      change q (N w) = q (N t) at h
      rw [hqN,hqN] at h
      simpa only [sub_smul,Finset.sum_sub_distrib] using sub_eq_zero.mpr h
    ext i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hind _ he i)
  let F := A.coprod N
  have hFq (p : ℂ × ℂ) : q (F p) = q (N p.2) := by
    change q (A p.1 + N p.2) = _
    rw [map_add,hqA,zero_add]
  intro p t h
  have hv : p.2 = t.2 := hNi ((hFq p).symm.trans ((congrArg q h).trans (hFq t)))
  have hh : A p.1 = A t.1 := by
    change A p.1 + N p.2 = A t.1 + N t.2 at h
    rw [hv] at h
    exact add_right_cancel h
  exact Prod.ext (hA hh) hv

end Poincare4D.ActualPrescribedFramedNeighborhood
