import Poincare4D.CyclicFreeProduct
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct

/-! Explicit successor decomposition of a free group, with generator formulas.
No freeness input or topological conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkFundamentalGroup

abbrev SuccessorFactor (n:ℕ) : Bool→Type
  | false=>FreeGroup (Fin n)
  | true=>Multiplicative ℤ

@[reducible] instance successorFactorGroup (n:ℕ) (b:Bool) : Group (SuccessorFactor n b) := by
  cases b <;> dsimp [SuccessorFactor] <;> infer_instance

abbrev SuccessorProduct (n:ℕ) := Monoid.CoprodI (SuccessorFactor n)

def successorToFree (n:ℕ) : SuccessorProduct n→*FreeGroup (Fin (n+1)) :=
  Monoid.CoprodI.lift (fun b=>match b with
    | false=>FreeGroup.map Fin.castSucc
    | true=>CyclicFreeProduct.cyclicHom (FreeGroup.of (Fin.last n)))

theorem successorToFree_left (n:ℕ) (g:FreeGroup (Fin n)) :
    successorToFree n (Monoid.CoprodI.of (M:=SuccessorFactor n) (i:=false) g)=FreeGroup.map Fin.castSucc g := by
  exact Monoid.CoprodI.lift_of _ _

theorem successorToFree_right (n:ℕ) (z:Multiplicative ℤ) :
    successorToFree n (Monoid.CoprodI.of (M:=SuccessorFactor n) (i:=true) z)=
      FreeGroup.of (Fin.last n)^Multiplicative.toAdd z := by
  exact Monoid.CoprodI.lift_of _ _

def successorFromFree (n:ℕ) : FreeGroup (Fin (n+1))→*SuccessorProduct n :=
  FreeGroup.lift (Fin.lastCases
    (Monoid.CoprodI.of (M:=SuccessorFactor n) (i:=true) (Multiplicative.ofAdd (1:ℤ)))
    (fun k=>Monoid.CoprodI.of (M:=SuccessorFactor n) (i:=false) (FreeGroup.of k)))

theorem successorFromFree_castSucc (n:ℕ) (k:Fin n) :
    successorFromFree n (FreeGroup.of k.castSucc)=
      Monoid.CoprodI.of (M:=SuccessorFactor n) (i:=false) (FreeGroup.of k) := by
  simp [successorFromFree]

theorem successorFromFree_last (n:ℕ) :
    successorFromFree n (FreeGroup.of (Fin.last n))=
      Monoid.CoprodI.of (M:=SuccessorFactor n) (i:=true) (Multiplicative.ofAdd (1:ℤ)) := by
  simp [successorFromFree]

theorem successorToFree_fromFree (n:ℕ) (x:FreeGroup (Fin (n+1))) :
    successorToFree n (successorFromFree n x)=x := by
  have he:(successorToFree n).comp (successorFromFree n)=MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro k
    refine Fin.lastCases ?_ (fun j=>?_) k
    · change successorToFree n (successorFromFree n (FreeGroup.of (Fin.last n)))=FreeGroup.of (Fin.last n)
      rw [successorFromFree_last,successorToFree_right]
      simp
    · change successorToFree n (successorFromFree n (FreeGroup.of j.castSucc))=FreeGroup.of j.castSucc
      rw [successorFromFree_castSucc,successorToFree_left,FreeGroup.map.of]
  exact DFunLike.congr_fun he x

theorem successorFromFree_toFree (n:ℕ) (x:SuccessorProduct n) :
    successorFromFree n (successorToFree n x)=x := by
  have he:(successorFromFree n).comp (successorToFree n)=MonoidHom.id _ := by
    apply Monoid.CoprodI.ext_hom
    intro b
    cases b
    · apply FreeGroup.ext_hom
      intro k
      change successorFromFree n (successorToFree n (Monoid.CoprodI.of (M:=SuccessorFactor n) (i:=false) (FreeGroup.of k)))=_
      rw [successorToFree_left,FreeGroup.map.of,successorFromFree_castSucc]
      rfl
    · apply MonoidHom.ext
      intro z
      change successorFromFree n (successorToFree n (Monoid.CoprodI.of (M:=SuccessorFactor n) (i:=true) z))=
        Monoid.CoprodI.of (M:=SuccessorFactor n) (i:=true) z
      rw [successorToFree_right]
      rw [map_zpow,successorFromFree_last,←map_zpow]
      congr 1
      exact (ofAdd_zsmul (Multiplicative.toAdd z) (1:ℤ)).symm.trans (by simp)
  exact DFunLike.congr_fun he x

def freeSuccessorEquiv (n:ℕ) : FreeGroup (Fin (n+1))≃*SuccessorProduct n where
  toFun:=successorFromFree n
  invFun:=successorToFree n
  left_inv:=successorToFree_fromFree n
  right_inv:=successorFromFree_toFree n
  map_mul':=(successorFromFree n).map_mul
end Poincare4D.FiniteKinkFundamentalGroup
