import C2AMain
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section
set_option autoImplicit false
open Function Set Matrix
open scoped Matrix

namespace Poincare4D.H2F
open H2.C2Algebra

/-- Restrict the proved column coordinates to the zero-column summand.
Both directions use the actual kernel of the original integer matrix. -/
theorem finite_matrix_kernel_basis_R3 {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    ∃ r : ℕ, Nonempty (Module.Basis (Fin r) ℤ (LinearMap.ker A.mulVecLin)) := by
  obtain ⟨L,r,hr,⟨V,_,hV⟩,hK⟩ := kernelBasisTarget_holds n m A
  let g : (Fin r → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
    { toFun := fun u j => if h : j.val < r then u ⟨j.val,h⟩ else 0
      map_add' := by
        intro u v
        funext j
        by_cases hj : j.val < r <;> simp [hj]
      map_smul' := by
        intro a u
        funext j
        by_cases hj : j.val < r <;> simp [hj] }
  let M := colOpsMatrix L
  let T : (Fin r → ℤ) →ₗ[ℤ] LinearMap.ker A.mulVecLin :=
    (M.mulVecLin.comp g).codRestrict _ (by
      intro u
      apply LinearMap.mem_ker.mpr
      change A.mulVec (M.mulVec (g u)) = 0
      apply (hK _).2
      refine ⟨g u,?_,rfl⟩
      intro j hj
      change (if h : j.val < r then u ⟨j.val,h⟩ else 0) = 0
      rw [dif_neg (not_lt_of_ge hj)])
  have hg : Injective g := by
    intro u v he
    funext j
    have eq := congrFun he (⟨j.val,j.isLt.trans_le hr⟩ : Fin m)
    simpa [g,j.isLt] using eq
  have hM : Injective M.mulVecLin := by
    intro u v h
    change M.mulVec u = M.mulVec v at h
    have hh := congrArg V.mulVec h
    rw [mulVec_mulVec,mulVec_mulVec,hV,one_mulVec,one_mulVec] at hh
    exact hh
  have hi : Injective T := by
    intro u v h
    exact hg (hM (congrArg Subtype.val h))
  have hs : Surjective T := by
    intro x
    have hx : A.mulVec x.val = 0 := x.property
    obtain ⟨w,hw,he⟩ := (hK x.val).1 hx
    let u : Fin r → ℤ := fun j => w ⟨j.val,j.isLt.trans_le hr⟩
    have hgu : g u = w := by
      funext j
      by_cases hj : j.val < r
      · simp [g,u,hj]
      · simp [g,hj,hw j (Nat.le_of_not_gt hj)]
    refine ⟨u,Subtype.ext ?_⟩
    change M.mulVec (g u) = x.val
    rw [hgu,← he]
  exact ⟨r,⟨(Pi.basisFun ℤ (Fin r)).map (LinearEquiv.ofBijective T ⟨hi,hs⟩)⟩⟩

/-- Actual nontrivial kernel used to exercise the finite-basis producer. -/
theorem finite_kernel_basis_model_R3 :
    Nontrivial (LinearMap.ker (0 : Matrix (Fin 1) (Fin 1) ℤ).mulVecLin) ∧
      ∃ r : ℕ, Nonempty (Module.Basis (Fin r) ℤ
        (LinearMap.ker (0 : Matrix (Fin 1) (Fin 1) ℤ).mulVecLin)) := by
  constructor
  · let a : LinearMap.ker (0 : Matrix (Fin 1) (Fin 1) ℤ).mulVecLin :=
      ⟨fun _ => 1,by simp⟩
    exact ⟨⟨a,0,fun h => by
      have h0 := congrFun (congrArg Subtype.val h) 0
      change (1 : ℤ) = 0 at h0
      exact one_ne_zero h0⟩⟩
  · exact finite_matrix_kernel_basis_R3 0

end Poincare4D.H2F
