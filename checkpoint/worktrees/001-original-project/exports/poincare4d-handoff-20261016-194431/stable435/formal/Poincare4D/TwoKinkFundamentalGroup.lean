import Poincare4D.PinchedIntervalConnectors
import Poincare4D.CircleGeneratorIndex
import Poincare4D.CyclicFreeProduct
import DifferentialGeometry.Topology.VanKampen.FreeProduct
import DifferentialGeometry.Topology.FundamentalGroup.BasepointChange

/-! Van Kampen for the proved actual interval cover, with the actual two
circle factors, and transport to the entire actual plumbing space. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkFundamentalGroup
open Set Topology ContinuousMap Function
open DifferentialGeometry.Topology
open DifferentialGeometry.Algebra.Group
open TwoKinkCoreGraph

instance leftOpenPathConnected : PathConnectedSpace leftOpen := sidePathConnected false
instance rightOpenPathConnected : PathConnectedSpace rightOpen := sidePathConnected true

abbrev CircleGroup := FundamentalGroup loopCircle 0

def sideToAmbient (k : Bool) : C(sideOpen k,PinchedInterval) := ⟨Subtype.val,continuous_subtype_val⟩

theorem sideToAmbient_basepoint (k : Bool) : sideToAmbient k (sideBasepoint k)=basepoint := rfl

def sideFactorEquiv (k : Bool) : CircleGroup ≃* FundamentalGroup (sideOpen k) (sideBasepoint k) :=
  (fundamentalGroupMulEquivOfHomotopyEquiv (circleSideEquiv k) 0 (sideCircle k 0) rfl).trans
    (fundamentalGroupChangeBasepoint (bridgeConnector k))

def factorEquiv : ∀k, CircleGroup ≃*
    VanKampen.fundamentalGroupFactor leftOpen rightOpen basepoint basepoint_mem_overlap k
  | false=>sideFactorEquiv false
  | true=>sideFactorEquiv true

def circleFreeProductEquiv : Monoid.CoprodI (fun _:Bool=>CircleGroup) ≃*
    FundamentalGroup PinchedInterval basepoint :=
  (coprodIMulEquiv (fun _:Bool=>CircleGroup)
    (VanKampen.fundamentalGroupFactor leftOpen rightOpen basepoint basepoint_mem_overlap) factorEquiv).trans
    (VanKampen.fundamentalGroupEquivFreeProduct leftOpen rightOpen isOpen_leftOpen isOpen_rightOpen
      open_cover basepoint basepoint_mem_overlap)

theorem circleFreeProductEquiv_factor (k : Bool) (g : CircleGroup) :
    circleFreeProductEquiv (Monoid.CoprodI.of (i:=k) g)=
      FundamentalGroup.mapOfEq (sideToAmbient k) (sideToAmbient_basepoint k) (sideFactorEquiv k g) := by
  have he:=DFunLike.congr_fun
    (coprodIMulEquiv_comp_of (fun _:Bool=>CircleGroup)
      (VanKampen.fundamentalGroupFactor leftOpen rightOpen basepoint basepoint_mem_overlap) factorEquiv k) g
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom] at he
  change VanKampen.fundamentalGroupEquivFreeProduct leftOpen rightOpen isOpen_leftOpen isOpen_rightOpen
    open_cover basepoint basepoint_mem_overlap
    (coprodIMulEquiv (fun _:Bool=>CircleGroup)
      (VanKampen.fundamentalGroupFactor leftOpen rightOpen basepoint basepoint_mem_overlap) factorEquiv
      (Monoid.CoprodI.of (M:=fun _:Bool=>CircleGroup) (i:=k) g))=_
  refine (congrArg (VanKampen.fundamentalGroupEquivFreeProduct leftOpen rightOpen
    isOpen_leftOpen isOpen_rightOpen open_cover basepoint basepoint_mem_overlap) he).trans ?_
  cases k
  · exact DFunLike.congr_fun (VanKampen.fundamentalGroupEquivFreeProduct_comp_left
      leftOpen rightOpen isOpen_leftOpen isOpen_rightOpen open_cover basepoint basepoint_mem_overlap)
      (sideFactorEquiv false g)
  · exact DFunLike.congr_fun (VanKampen.fundamentalGroupEquivFreeProduct_comp_right
      leftOpen rightOpen isOpen_leftOpen isOpen_rightOpen open_cover basepoint basepoint_mem_overlap)
      (sideFactorEquiv true g)

def integerFreeProductEquiv : CyclicFreeProduct.CyclicProduct Bool ≃*
    FundamentalGroup PinchedInterval basepoint :=
  (coprodIMulEquiv (fun _:Bool=>Multiplicative ℤ) (fun _:Bool=>CircleGroup)
    (fun _=>fundamentalGroupUnitAddCircleEquivInt.symm)).trans circleFreeProductEquiv

theorem integerFreeProductEquiv_factor (k : Bool) (n : Multiplicative ℤ) :
    integerFreeProductEquiv (Monoid.CoprodI.of (M:=fun _:Bool=>Multiplicative ℤ) (i:=k) n)=
      FundamentalGroup.mapOfEq (sideToAmbient k) (sideToAmbient_basepoint k)
        (sideFactorEquiv k (fundamentalGroupUnitAddCircleEquivInt.symm n)) := by
  have he:=DFunLike.congr_fun
    (coprodIMulEquiv_comp_of (fun _:Bool=>Multiplicative ℤ) (fun _:Bool=>CircleGroup)
      (fun _=>fundamentalGroupUnitAddCircleEquivInt.symm) k) n
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom] at he
  change circleFreeProductEquiv
    (coprodIMulEquiv (fun _:Bool=>Multiplicative ℤ) (fun _:Bool=>CircleGroup)
      (fun _=>fundamentalGroupUnitAddCircleEquivInt.symm)
      (Monoid.CoprodI.of (M:=fun _:Bool=>Multiplicative ℤ) (i:=k) n))=_
  exact (congrArg circleFreeProductEquiv he).trans (circleFreeProductEquiv_factor k _)

def freeGroupEquivPinched : FreeGroup Bool ≃* FundamentalGroup PinchedInterval basepoint :=
  (CyclicFreeProduct.equivFreeGroup Bool).symm.trans integerFreeProductEquiv

def pinchedGenerator (k : Bool) : FundamentalGroup PinchedInterval basepoint :=
  FundamentalGroup.mapOfEq (sideToAmbient k) (sideToAmbient_basepoint k)
    (sideFactorEquiv k (FundamentalGroup.fromPath ⟦standardCircleLoop⟧))

theorem freeGroupEquivPinched_generator (k : Bool) :
    freeGroupEquivPinched (FreeGroup.of k)=pinchedGenerator k := by
  change integerFreeProductEquiv (CyclicFreeProduct.fromFree Bool (FreeGroup.of k))=_
  rw [CyclicFreeProduct.fromFree_of,integerFreeProductEquiv_factor]
  rw [←standardCircleLoop_index,MulEquiv.symm_apply_apply]
  rfl

def actualBasepoint (sign : Bool→Bool) : TwoKinkPlumbing.Space sign :=
  (TwoKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun basepoint

theorem actualBasepoint_formula (sign : Bool→Bool) :
    actualBasepoint sign=TwoKinkCore.coreDisk sign (axisInclusion zeroParameter) :=
  TwoKinkHomotopyType.inverse_quotient_mk sign zeroParameter

def pinchedToActualEquiv (sign : Bool→Bool) : FundamentalGroup PinchedInterval basepoint ≃*
    FundamentalGroup (TwoKinkPlumbing.Space sign) (actualBasepoint sign) :=
  fundamentalGroupMulEquivOfHomotopyEquiv
    (TwoKinkHomotopyType.homotopyEquivPinchedInterval sign).symm basepoint (actualBasepoint sign) rfl

def freeGroupEquivActual (sign : Bool→Bool) : FreeGroup Bool ≃*
    FundamentalGroup (TwoKinkPlumbing.Space sign) (actualBasepoint sign) :=
  freeGroupEquivPinched.trans (pinchedToActualEquiv sign)

def actualGenerator (sign : Bool→Bool) (k : Bool) :
    FundamentalGroup (TwoKinkPlumbing.Space sign) (actualBasepoint sign) :=
  pinchedToActualEquiv sign (pinchedGenerator k)

theorem freeGroupEquivActual_generator (sign : Bool→Bool) (k : Bool) :
    freeGroupEquivActual sign (FreeGroup.of k)=actualGenerator sign k := by
  change pinchedToActualEquiv sign (freeGroupEquivPinched (FreeGroup.of k))=_
  rw [freeGroupEquivPinched_generator]
  rfl
end Poincare4D.TwoKinkFundamentalGroup
