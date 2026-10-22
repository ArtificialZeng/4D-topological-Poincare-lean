import ImmersedNormalThickeningTarget

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace Poincare4D.ActualImmersedNormalThickening

theorem frameColumn_apply_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : Fin 2→V) (i : Fin 2) : frameColumn v (Complex.basisOneI i)=v i := by
  simp only [frameColumn,Module.Basis.constr_basis]

theorem frameColumn_eq_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : Fin 2→V) (w : ℂ) :
    frameColumn v w=∑ i : Fin 2, Complex.basisOneI.repr w i • v i := by
  simpa only [frameColumn,Module.Basis.equivFun_apply] using Complex.basisOneI.constr_apply_fintype ℝ v w

/-- Literal quotient-basis columns, together with the injective actual
horizontal derivative, determine an actual block continuous-linear equivalence.
No complement, splitting or dimension-four equivalence is supplied as input. -/
theorem quotient_basis_block_equiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℂ→L[ℝ] V) (hA : Injective A) (v : Fin 2→V)
    (b : Module.Basis (Fin 2) ℝ (V ⧸ A.range))
    (hb : ∀ i, b i=(Submodule.Quotient.mk (v i) : V ⧸ A.range)) :
    ∃ L : (ℂ × ℂ) ≃L[ℝ] V,
      (∀ a : ℂ, L (a,0)=A a) ∧
      (∀ w : ℂ, L (0,w)=frameColumn v w) := by
  let q : V→ₗ[ℝ] (V ⧸ A.range) := A.range.mkQ
  let N : ℂ→ₗ[ℝ] V := frameColumn v
  let Q : ℂ ≃ₗ[ℝ] (V ⧸ A.range) := Complex.basisOneI.repr.trans b.repr.symm
  have hqN : q.comp N=Q.toLinearMap := by
    apply Complex.basisOneI.ext
    intro i
    change q (frameColumn v (Complex.basisOneI i))=Q (Complex.basisOneI i)
    rw [frameColumn_apply_basis]
    change (Submodule.Quotient.mk (v i) : V ⧸ A.range)=_
    rw [←hb i]
    change b i=b.repr.symm (Complex.basisOneI.repr (Complex.basisOneI i))
    rw [Complex.basisOneI.repr_self,b.repr_symm_single_one]
  have hqA : ∀ a, q (A a)=0 := by
    intro a
    change (Submodule.Quotient.mk (A a) : V ⧸ A.range)=0
    exact (Submodule.Quotient.mk_eq_zero A.range).mpr ⟨a,rfl⟩
  let F : (ℂ × ℂ)→ₗ[ℝ] V := A.toLinearMap.coprod N
  have hFq : ∀ p : ℂ × ℂ, q (F p)=Q p.2 := by
    intro p
    change q (A p.1+N p.2)=_
    rw [map_add,hqA,zero_add]
    exact congrArg (fun f : ℂ→ₗ[ℝ] (V ⧸ A.range)=>f p.2) hqN
  have hF : Injective F := by
    intro p r he
    have hv : p.2=r.2 := Q.injective ((hFq p).symm.trans ((congrArg q he).trans (hFq r)))
    have hh : A p.1=A r.1 := by
      change A p.1+N p.2=A r.1+N r.2 at he
      rw [hv] at he
      exact add_right_cancel he
    exact Prod.ext (hA hh) hv
  have hFs : Surjective F := by
    intro y
    let w := Q.symm (q y)
    have hy : q (y-N w)=0 := by
      rw [map_sub]
      have hNw : q (N w)=Q w := congrArg (fun f : ℂ→ₗ[ℝ] (V ⧸ A.range)=>f w) hqN
      rw [hNw]
      simp only [w,LinearEquiv.apply_symm_apply,sub_self]
    have hm : y-N w∈A.range := (Submodule.Quotient.mk_eq_zero A.range).mp hy
    obtain ⟨a,ha⟩ := hm
    change A a=y-N w at ha
    refine ⟨(a,w),?_⟩
    change A a+N w=y
    rw [ha]
    exact sub_add_cancel y (N w)
  let L := (LinearEquiv.ofBijective F ⟨hF,hFs⟩).toContinuousLinearEquiv
  refine ⟨L,?_,?_⟩
  · intro a
    change A a+N 0=A a
    simp only [map_zero,add_zero]
  · intro w
    change A 0+N w=N w
    simp only [map_zero,zero_add]

end Poincare4D.ActualImmersedNormalThickening
