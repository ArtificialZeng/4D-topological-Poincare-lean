import Poincare4D.FinitePinchedRecursion

/-! Actual connector-loop formulas for every free letter of the recursively
computed finite-kink fundamental group. All basepoint changes are retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteKinkFundamentalGroup
open Set Topology ContinuousMap Function unitInterval
open DifferentialGeometry.Topology
open DifferentialGeometry.Algebra.Group
open FiniteKinkCoreGraph

def leftToAmbient (n:ℕ) : C(leftOpen n,PinchedInterval (n+1)) := ⟨Subtype.val,continuous_subtype_val⟩
def rightToAmbient (n:ℕ) : C(rightOpen n,PinchedInterval (n+1)) := ⟨Subtype.val,continuous_subtype_val⟩

theorem leftToAmbient_basepoint (n:ℕ) : leftToAmbient n (leftBasepoint n)=overlapBasepoint n := rfl
theorem rightToAmbient_basepoint (n:ℕ) : rightToAmbient n (rightBasepoint n)=overlapBasepoint n := rfl

theorem splitEquiv_factor (n:ℕ) (b:Bool) (g:SplitFactor n b) :
    splitEquiv n (Monoid.CoprodI.of (M:=SplitFactor n) (i:=b) g)=
      (match b with
        | false=>FundamentalGroup.mapOfEq (leftToAmbient n) (leftToAmbient_basepoint n) (prefixFactorEquiv n g)
        | true=>FundamentalGroup.mapOfEq (rightToAmbient n) (rightToAmbient_basepoint n) (lastFactorEquiv n g)) := by
  have he:=DFunLike.congr_fun
    (coprodIMulEquiv_comp_of (SplitFactor n)
      (VanKampen.fundamentalGroupFactor (leftOpen n) (rightOpen n)
        (overlapBasepoint n) (overlapBasepoint_mem n)) (splitFactorEquiv n) b) g
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom] at he
  change VanKampen.fundamentalGroupEquivFreeProduct
    (leftOpen n) (rightOpen n) (isOpen_leftOpen n) (isOpen_rightOpen n) (open_cover n)
    (overlapBasepoint n) (overlapBasepoint_mem n)
    (coprodIMulEquiv (SplitFactor n)
      (VanKampen.fundamentalGroupFactor (leftOpen n) (rightOpen n)
        (overlapBasepoint n) (overlapBasepoint_mem n)) (splitFactorEquiv n)
      (Monoid.CoprodI.of (M:=SplitFactor n) (i:=b) g))=_
  refine (congrArg (VanKampen.fundamentalGroupEquivFreeProduct
    (leftOpen n) (rightOpen n) (isOpen_leftOpen n) (isOpen_rightOpen n) (open_cover n)
    (overlapBasepoint n) (overlapBasepoint_mem n)) he).trans ?_
  cases b
  · exact DFunLike.congr_fun (VanKampen.fundamentalGroupEquivFreeProduct_comp_left
      (leftOpen n) (rightOpen n) (isOpen_leftOpen n) (isOpen_rightOpen n) (open_cover n)
      (overlapBasepoint n) (overlapBasepoint_mem n)) (prefixFactorEquiv n g)
  · exact DFunLike.congr_fun (VanKampen.fundamentalGroupEquivFreeProduct_comp_right
      (leftOpen n) (rightOpen n) (isOpen_leftOpen n) (isOpen_rightOpen n) (open_cover n)
      (overlapBasepoint n) (overlapBasepoint_mem n)) (lastFactorEquiv n g)

theorem recursionStep_castSucc (n:ℕ)
    (e:FreeGroup (Fin n)≃*FundamentalGroup (PinchedInterval n) (basepoint n)) (k:Fin n) :
    recursionStep n e (FreeGroup.of k.castSucc)=
      fundamentalGroupChangeBasepoint (ambientConnector n)
        (FundamentalGroup.mapOfEq (leftToAmbient n) (leftToAmbient_basepoint n) (prefixFactorEquiv n (e (FreeGroup.of k)))) := by
  have he:=DFunLike.congr_fun
    (coprodIMulEquiv_comp_of (SuccessorFactor n) (SplitFactor n) (successorFactorEquiv n e) false)
    (FreeGroup.of k)
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom] at he
  change fundamentalGroupChangeBasepoint (ambientConnector n)
    (splitEquiv n (coprodIMulEquiv (SuccessorFactor n) (SplitFactor n) (successorFactorEquiv n e)
      (successorFromFree n (FreeGroup.of k.castSucc))))=_
  rw [successorFromFree_castSucc]
  refine (congrArg (fun g=>fundamentalGroupChangeBasepoint (ambientConnector n) (splitEquiv n g)) he).trans ?_
  rw [splitEquiv_factor]
  rfl

theorem recursionStep_last (n:ℕ)
    (e:FreeGroup (Fin n)≃*FundamentalGroup (PinchedInterval n) (basepoint n)) :
    recursionStep n e (FreeGroup.of (Fin.last n))=
      fundamentalGroupChangeBasepoint (ambientConnector n)
        (FundamentalGroup.mapOfEq (rightToAmbient n) (rightToAmbient_basepoint n)
          (lastFactorEquiv n (FundamentalGroup.fromPath ⟦TwoKinkFundamentalGroup.standardCircleLoop⟧))) := by
  have he:=DFunLike.congr_fun
    (coprodIMulEquiv_comp_of (SuccessorFactor n) (SplitFactor n) (successorFactorEquiv n e) true)
    (Multiplicative.ofAdd (1:ℤ))
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom] at he
  change fundamentalGroupChangeBasepoint (ambientConnector n)
    (splitEquiv n (coprodIMulEquiv (SuccessorFactor n) (SplitFactor n) (successorFactorEquiv n e)
      (successorFromFree n (FreeGroup.of (Fin.last n)))))=_
  rw [successorFromFree_last]
  refine (congrArg (fun g=>fundamentalGroupChangeBasepoint (ambientConnector n) (splitEquiv n g)) he).trans ?_
  rw [splitEquiv_factor]
  change fundamentalGroupChangeBasepoint (ambientConnector n)
    (FundamentalGroup.mapOfEq (rightToAmbient n) (rightToAmbient_basepoint n)
      (lastFactorEquiv n (fundamentalGroupUnitAddCircleEquivInt.symm (Multiplicative.ofAdd (1:ℤ)))))=_
  rw [←TwoKinkFundamentalGroup.standardCircleLoop_index,MulEquiv.symm_apply_apply]

def prefixBasedLoop (n:ℕ) (γ:Path (basepoint n) (basepoint n)) : Path (leftBasepoint n) (leftBasepoint n) :=
  ((prefixConnector n).trans (γ.map (prefixForward n).continuous)).trans (prefixConnector n).symm

def lastBasedLoop (n:ℕ) : Path (rightBasepoint n) (rightBasepoint n) :=
  ((lastConnector n).trans
    (TwoKinkFundamentalGroup.standardCircleLoop.map (lastCircle n).continuous)).trans (lastConnector n).symm

def liftPrefixLoop (n:ℕ) (γ:Path (basepoint n) (basepoint n)) : Path (basepoint (n+1)) (basepoint (n+1)) :=
  ((ambientConnector n).trans ((prefixBasedLoop n γ).map (leftToAmbient n).continuous)).trans (ambientConnector n).symm

def liftLastLoop (n:ℕ) : Path (basepoint (n+1)) (basepoint (n+1)) :=
  ((ambientConnector n).trans ((lastBasedLoop n).map (rightToAmbient n).continuous)).trans (ambientConnector n).symm

theorem prefixFactorEquiv_loop (n:ℕ) (γ:Path (basepoint n) (basepoint n)) :
    prefixFactorEquiv n (FundamentalGroup.fromPath ⟦γ⟧)=FundamentalGroup.fromPath ⟦prefixBasedLoop n γ⟧ := by
  change fundamentalGroupChangeBasepoint (prefixConnector n)
    (FundamentalGroup.mapOfEq (prefixForward n) rfl (FundamentalGroup.fromPath ⟦γ⟧))=_
  rw [FundamentalGroup.mapOfEq_apply,fundamentalGroupChangeBasepoint_apply]
  apply CategoryTheory.End.ext
  rfl

theorem lastFactorEquiv_loop (n:ℕ) :
    lastFactorEquiv n (FundamentalGroup.fromPath ⟦TwoKinkFundamentalGroup.standardCircleLoop⟧)=
      FundamentalGroup.fromPath ⟦lastBasedLoop n⟧ := by
  change fundamentalGroupChangeBasepoint (lastConnector n)
    (FundamentalGroup.mapOfEq (lastCircle n) rfl
      (FundamentalGroup.fromPath ⟦TwoKinkFundamentalGroup.standardCircleLoop⟧))=_
  rw [FundamentalGroup.mapOfEq_apply,fundamentalGroupChangeBasepoint_apply]
  apply CategoryTheory.End.ext
  rfl

theorem liftPrefixLoop_class (n:ℕ) (γ:Path (basepoint n) (basepoint n)) :
    fundamentalGroupChangeBasepoint (ambientConnector n)
      (FundamentalGroup.mapOfEq (leftToAmbient n) (leftToAmbient_basepoint n)
        (prefixFactorEquiv n (FundamentalGroup.fromPath ⟦γ⟧)))=
      FundamentalGroup.fromPath ⟦liftPrefixLoop n γ⟧ := by
  rw [prefixFactorEquiv_loop,FundamentalGroup.mapOfEq_apply,fundamentalGroupChangeBasepoint_apply]
  apply CategoryTheory.End.ext
  rfl

theorem liftLastLoop_class (n:ℕ) :
    fundamentalGroupChangeBasepoint (ambientConnector n)
      (FundamentalGroup.mapOfEq (rightToAmbient n) (rightToAmbient_basepoint n)
        (lastFactorEquiv n (FundamentalGroup.fromPath ⟦TwoKinkFundamentalGroup.standardCircleLoop⟧)))=
      FundamentalGroup.fromPath ⟦liftLastLoop n⟧ := by
  rw [lastFactorEquiv_loop,FundamentalGroup.mapOfEq_apply,fundamentalGroupChangeBasepoint_apply]
  apply CategoryTheory.End.ext
  rfl

/-- All loops are actual paths, built recursively from the actual connector
paths and the positive unit-speed last circle; no loop class is supplied. -/
def pinchedBasedLoop : ∀n:ℕ,Fin n→Path (basepoint n) (basepoint n)
  | 0,k=>Fin.elim0 k
  | n+1,k=>Fin.lastCases (liftLastLoop n) (fun j=>liftPrefixLoop n (pinchedBasedLoop n j)) k

theorem freeGroupEquivPinched_generator_loop : ∀(n:ℕ)(k:Fin n),
    freeGroupEquivPinched n (FreeGroup.of k)=FundamentalGroup.fromPath ⟦pinchedBasedLoop n k⟧
  | 0,k=>Fin.elim0 k
  | n+1,k=>by
      refine Fin.lastCases ?_ (fun j=>?_) k
      · change recursionStep n (freeGroupEquivPinched n) (FreeGroup.of (Fin.last n))=_
        rw [recursionStep_last,liftLastLoop_class]
        simp only [pinchedBasedLoop,Fin.lastCases_last]
      · change recursionStep n (freeGroupEquivPinched n) (FreeGroup.of j.castSucc)=_
        rw [recursionStep_castSucc,freeGroupEquivPinched_generator_loop n j,liftPrefixLoop_class]
        simp only [pinchedBasedLoop,Fin.lastCases_castSucc]

def actualBasedLoop {n:ℕ} (sign:Fin n→Bool) (k:Fin n) : Path (actualBasepoint sign) (actualBasepoint sign) :=
  (pinchedBasedLoop n k).map (FiniteKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun.continuous

/-- Every free letter is the displayed based loop on the entire actual
finite-kink plumbing space. This is a based equality, not a free homotopy. -/
theorem freeGroupEquivActual_generator_loop {n:ℕ} (sign:Fin n→Bool) (k:Fin n) :
    freeGroupEquivActual sign (FreeGroup.of k)=FundamentalGroup.fromPath ⟦actualBasedLoop sign k⟧ := by
  change FundamentalGroup.mapOfEq
    (FiniteKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun rfl
    (freeGroupEquivPinched n (FreeGroup.of k))=_
  rw [freeGroupEquivPinched_generator_loop,FundamentalGroup.mapOfEq_apply]
  apply CategoryTheory.End.ext
  rfl
end Poincare4D.FiniteKinkFundamentalGroup
