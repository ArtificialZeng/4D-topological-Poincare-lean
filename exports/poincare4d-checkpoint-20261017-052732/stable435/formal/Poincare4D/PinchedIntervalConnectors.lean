import Poincare4D.PinchedIntervalCircleSides
import Poincare4D.TwoKinkHomotopyType

/-! The bridge supplies actual common basepoint connectors, and the circle
maps transport exactly to the two already constructed actual core circles. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkFundamentalGroup
open Set Topology ContinuousMap Function unitInterval
open DifferentialGeometry.Topology
open TwoKinkCoreGraph

instance sidePathConnected (k : Bool) : PathConnectedSpace (sideOpen k) where
  nonempty:=⟨sideCircle k 0⟩
  joined x y:=⟨((sideMotionHomotopy k).evalAt x).trans
    (((PathConnectedSpace.somePath (sideCircleRetraction k x) (sideCircleRetraction k y)).map
      (sideCircle k).continuous).trans ((sideMotionHomotopy k).evalAt y).symm)⟩

def zeroParameter : AxisInterval := ⟨0,by norm_num,by norm_num⟩
def basepoint : PinchedInterval := quotientMap zeroParameter

theorem basepoint_mem_side (k : Bool) : basepoint∈sideOpen k := by
  cases k
  · exact (quotientMap_mem_left _).mpr (by norm_num [zeroParameter])
  · exact (quotientMap_mem_right _).mpr (by norm_num [zeroParameter])

theorem basepoint_mem_overlap : basepoint∈leftOpen∩rightOpen :=
  ⟨basepoint_mem_side false,basepoint_mem_side true⟩

def sideBasepoint (k : Bool) : sideOpen k := ⟨basepoint,basepoint_mem_side k⟩

def connectorPoint (k : Bool) (t : I) : AxisInterval :=
  ⟨(t:ℝ)*(if k then 1/2 else -(1/2)),by
    cases k <;> constructor <;> dsimp <;> linarith [t.2.1,t.2.2]⟩

theorem connectorPoint_mem_side (k : Bool) (t : I) : quotientMap (connectorPoint k t)∈sideOpen k := by
  cases k
  · rw [show sideOpen false=leftOpen from rfl,quotientMap_mem_left]
    change (t:ℝ)*(-(1/2))<1/4
    linarith [t.2.1]
  · rw [show sideOpen true=rightOpen from rfl,quotientMap_mem_right]
    change -(1/4)<(t:ℝ)*(1/2)
    linarith [t.2.1]

theorem connectorPoint_one (k : Bool) : connectorPoint k 1=centerParameter (k,!k) := by
  apply Subtype.ext
  rw [centerParameter_value]
  cases k <;> norm_num [connectorPoint,TwoKinkPorts.center]

theorem pinchedCircle_zero (k : Bool) : pinchedCircle k 0=quotientMap (centerParameter (k,false)) := by
  have h:=pinchedCircle_interval k 0
  rw [parameterPoint_zero] at h
  exact h

def bridgeConnector (k : Bool) : Path (sideBasepoint k) (sideCircle k 0) where
  toFun t:=⟨quotientMap (connectorPoint k t),connectorPoint_mem_side k t⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    apply quotientMap.continuous.comp
    apply Continuous.subtype_mk
    exact continuous_subtype_val.mul continuous_const
  source':=by
    apply Subtype.ext
    change quotientMap (connectorPoint k 0)=quotientMap zeroParameter
    congr 1
    apply Subtype.ext
    simp [connectorPoint,zeroParameter]
  target':=by
    apply Subtype.ext
    change quotientMap (connectorPoint k 1)=pinchedCircle k 0
    rw [connectorPoint_one,pinchedCircle_zero]
    cases k
    · exact Quotient.sound (Or.inr ⟨false,true,rfl,rfl⟩)
    · rfl

theorem axisInclusion_parameterPoint (k : Bool) (t : I) :
    axisInclusion (parameterPoint k t)=TwoKinkCoreCircles.connector k t := by
  apply Subtype.ext
  rw [TwoKinkCoreCircles.connector_coe]
  rfl

theorem actual_circle_factorization (sign : Bool→Bool) (k : Bool) :
    (TwoKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun.comp (pinchedCircle k)=
      TwoKinkCoreCircles.circleMap sign k := by
  ext z
  obtain ⟨t,rfl⟩:=unitInterval_to_loopCircle_surjective z
  change (TwoKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun
    (pinchedCircle k ((t:ℝ):loopCircle))=TwoKinkCoreCircles.circleMap sign k ((t:ℝ):loopCircle)
  rw [pinchedCircle_interval]
  change (TwoKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun
    (Quotient.mk intervalSetoid (parameterPoint k t))=_
  rw [TwoKinkHomotopyType.inverse_quotient_mk,
    TwoKinkCoreCircles.circleMap_interval,axisInclusion_parameterPoint]
end Poincare4D.TwoKinkFundamentalGroup
