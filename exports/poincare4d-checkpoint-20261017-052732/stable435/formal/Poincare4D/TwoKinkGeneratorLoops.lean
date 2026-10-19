import Poincare4D.TwoKinkFundamentalGroup

/-! The two free letters correspond to explicit connector-circle-connector
loops on the actual plumbing space; no abstract circle basis is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkFundamentalGroup
open Set Topology ContinuousMap Function
open DifferentialGeometry.Topology
open TwoKinkCoreGraph

def sideBasedLoop (k : Bool) : Path (sideBasepoint k) (sideBasepoint k) :=
  ((bridgeConnector k).trans (standardCircleLoop.map (sideCircle k).continuous)).trans
    (bridgeConnector k).symm

theorem sideFactorEquiv_generator_loop (k : Bool) :
    sideFactorEquiv k (FundamentalGroup.fromPath ⟦standardCircleLoop⟧)=
      FundamentalGroup.fromPath ⟦sideBasedLoop k⟧ := by
  change fundamentalGroupChangeBasepoint (bridgeConnector k)
    (FundamentalGroup.mapOfEq (sideCircle k) rfl (FundamentalGroup.fromPath ⟦standardCircleLoop⟧))=_
  rw [FundamentalGroup.mapOfEq_apply,fundamentalGroupChangeBasepoint_apply]
  apply CategoryTheory.End.ext
  rfl

def pinchedBasedLoop (k : Bool) : Path basepoint basepoint :=
  (sideBasedLoop k).map (sideToAmbient k).continuous

theorem pinchedGenerator_loop (k : Bool) :
    pinchedGenerator k=FundamentalGroup.fromPath ⟦pinchedBasedLoop k⟧ := by
  unfold pinchedGenerator
  rw [sideFactorEquiv_generator_loop,FundamentalGroup.mapOfEq_apply]
  apply CategoryTheory.End.ext
  rfl

def actualBasedLoop (sign : Bool→Bool) (k : Bool) :
    Path (actualBasepoint sign) (actualBasepoint sign) :=
  (pinchedBasedLoop k).map (TwoKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun.continuous

theorem actualGenerator_loop (sign : Bool→Bool) (k : Bool) :
    actualGenerator sign k=FundamentalGroup.fromPath ⟦actualBasedLoop sign k⟧ := by
  change FundamentalGroup.mapOfEq
    (TwoKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun rfl (pinchedGenerator k)=_
  rw [pinchedGenerator_loop,FundamentalGroup.mapOfEq_apply]
  apply CategoryTheory.End.ext
  rfl

theorem freeGroupEquivActual_generator_loop (sign : Bool→Bool) (k : Bool) :
    freeGroupEquivActual sign (FreeGroup.of k)=FundamentalGroup.fromPath ⟦actualBasedLoop sign k⟧ := by
  rw [freeGroupEquivActual_generator,actualGenerator_loop]

/-- The middle arc of the displayed conjugated loop is precisely the
previously constructed actual core circle at its unit-speed parameter. -/
theorem actual_middle_arc (sign : Bool→Bool) (k : Bool) (t : unitInterval) :
    (TwoKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun
      (sideToAmbient k (sideCircle k (standardCircleLoop t)))=
      TwoKinkCoreCircles.loopPath sign k t := by
  have he:=congrArg (fun f : C(DifferentialGeometry.Topology.loopCircle,TwoKinkPlumbing.Space sign)=>
    f ((t:ℝ):DifferentialGeometry.Topology.loopCircle)) (actual_circle_factorization sign k)
  exact he.trans (TwoKinkCoreCircles.circleMap_interval sign k t)
end Poincare4D.TwoKinkFundamentalGroup
