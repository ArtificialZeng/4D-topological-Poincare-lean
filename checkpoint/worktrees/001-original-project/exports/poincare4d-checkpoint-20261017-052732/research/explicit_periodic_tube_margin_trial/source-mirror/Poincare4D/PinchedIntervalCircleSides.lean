import Poincare4D.PinchedIntervalSides

/-! Actual circle maps, inverse circle coordinates, and the two derived
homotopy equivalences for the genuine saturated open cover. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkFundamentalGroup
open Set Topology ContinuousMap Function unitInterval
open DifferentialGeometry.Topology
open TwoKinkCoreGraph

def circleOffset (k : Bool) : ℝ := (if k then 1 else -1)-1/2

def parameterPoint (k : Bool) (t : I) : AxisInterval :=
  ⟨circleOffset k+(t:ℝ),by cases k <;> constructor <;> dsimp [circleOffset] <;> linarith [t.2.1,t.2.2]⟩

theorem continuous_parameterPoint (k : Bool) : Continuous (parameterPoint k) :=
  (continuous_const.add continuous_subtype_val).subtype_mk _

theorem parameterPoint_zero (k : Bool) : parameterPoint k 0=centerParameter (k,false) := by
  apply Subtype.ext
  rw [centerParameter_value]
  cases k <;> norm_num [parameterPoint,circleOffset,TwoKinkPorts.center]

theorem parameterPoint_one (k : Bool) : parameterPoint k 1=centerParameter (k,true) := by
  apply Subtype.ext
  rw [centerParameter_value]
  cases k <;> norm_num [parameterPoint,circleOffset,TwoKinkPorts.center]

def circlePath (k : Bool) : Path (quotientMap (centerParameter (k,false)))
    (quotientMap (centerParameter (k,false))) where
  toFun t:=quotientMap (parameterPoint k t)
  continuous_toFun:=quotientMap.continuous.comp (continuous_parameterPoint k)
  source':=by rw [parameterPoint_zero]
  target':=by rw [parameterPoint_one];exact Quotient.sound (Or.inr ⟨k,true,rfl,rfl⟩)

def pinchedCircle (k : Bool) : C(loopCircle,PinchedInterval) := pathToCircle (circlePath k)

theorem pinchedCircle_interval (k : Bool) (t : I) :
    pinchedCircle k ((t:ℝ):loopCircle)=quotientMap (parameterPoint k t) := pathToCircle_coe _ _

theorem pinchedCircle_mem_side (k : Bool) (z : loopCircle) : pinchedCircle k z∈sideOpen k := by
  obtain ⟨t,rfl⟩:=unitInterval_to_loopCircle_surjective z
  rw [pinchedCircle_interval]
  cases k
  · rw [show sideOpen false=leftOpen from rfl,quotientMap_mem_left]
    change circleOffset false+(t:ℝ)<1/4
    dsimp [circleOffset]
    linarith [t.2.2]
  · rw [show sideOpen true=rightOpen from rfl,quotientMap_mem_right]
    change -(1/4)<circleOffset true+(t:ℝ)
    dsimp [circleOffset]
    linarith [t.2.1]

def sideCircle (k : Bool) : C(loopCircle,sideOpen k) :=
  ⟨fun z=>⟨pinchedCircle k z,pinchedCircle_mem_side k z⟩,(pinchedCircle k).continuous.subtype_mk _⟩

theorem endpointPoint_parameterPoint (k : Bool) (t : I) :
    endpointPoint k (parameterPoint k t)=parameterPoint k t := by
  apply Subtype.ext
  cases k
  · change min (-(1/2)) (circleOffset false+(t:ℝ))=circleOffset false+(t:ℝ)
    exact min_eq_right (by dsimp [circleOffset];linarith [t.2.2])
  · change max (1/2) (circleOffset true+(t:ℝ))=circleOffset true+(t:ℝ)
    exact max_eq_right (by dsimp [circleOffset];linarith [t.2.1])

theorem coordinate_centers (k j b : Bool) :
    ((sideEndpoint k (centerParameter (j,b):ℝ)-circleOffset k:ℝ):loopCircle)=
    ((sideEndpoint k (centerParameter (j,!b):ℝ)-circleOffset k:ℝ):loopCircle) := by
  rw [centerParameter_value,centerParameter_value]
  cases k <;> cases j <;> cases b <;>
    norm_num [sideEndpoint,circleOffset,TwoKinkPorts.center,AddCircle.coe_period]

def circleCoordinate (k : Bool) : C(PinchedInterval,loopCircle) :=
  ⟨Quotient.lift (fun s : AxisInterval=>((sideEndpoint k s-circleOffset k:ℝ):loopCircle))
    (by
      intro s t h
      rcases h with rfl|⟨j,b,rfl,rfl⟩
      · rfl
      · exact coordinate_centers k j b),
   (((AddCircle.continuous_mk' (1:ℝ)).comp
     (((continuous_sideEndpoint k).comp continuous_subtype_val).sub continuous_const))).quotient_lift _⟩

theorem circleCoordinate_mk (k : Bool) (s : AxisInterval) :
    circleCoordinate k (quotientMap s)=((sideEndpoint k s-circleOffset k:ℝ):loopCircle) := rfl

def sideCircleRetraction (k : Bool) : C(sideOpen k,loopCircle) :=
  (circleCoordinate k).comp ⟨Subtype.val,continuous_subtype_val⟩

theorem sideCircleRetraction_circle (k : Bool) (z : loopCircle) :
    sideCircleRetraction k (sideCircle k z)=z := by
  obtain ⟨t,rfl⟩:=unitInterval_to_loopCircle_surjective z
  change circleCoordinate k (pinchedCircle k ((t:ℝ):loopCircle))=((t:ℝ):loopCircle)
  rw [pinchedCircle_interval,circleCoordinate_mk]
  have he:=congrArg (fun s : AxisInterval=>(s:ℝ)) (endpointPoint_parameterPoint k t)
  change sideEndpoint k (circleOffset k+(t:ℝ))=circleOffset k+(t:ℝ) at he
  change ((sideEndpoint k (circleOffset k+(t:ℝ))-circleOffset k:ℝ):loopCircle)=((t:ℝ):loopCircle)
  rw [he]
  congr 1
  ring

theorem coordinate_parameter_mem (k : Bool) (s : AxisInterval) :
    sideEndpoint k (s:ℝ)-circleOffset k∈Icc (0:ℝ) 1 := by
  cases k
  · change min (-(1/2)) (s:ℝ)-(-1-1/2)∈Icc (0:ℝ) 1
    constructor
    · have h:=le_min (show -(3/2:ℝ)≤ -(1/2) by norm_num) s.2.1
      linarith
    · linarith [min_le_left (-(1/2):ℝ) (s:ℝ)]
  · change max (1/2) (s:ℝ)-(1-1/2)∈Icc (0:ℝ) 1
    constructor
    · linarith [le_max_left (1/2:ℝ) (s:ℝ)]
    · have h:=max_le (show (1/2:ℝ)≤3/2 by norm_num) s.2.2
      linarith

theorem pinchedCircle_coordinate (k : Bool) (s : AxisInterval) :
    pinchedCircle k (circleCoordinate k (quotientMap s))=quotientMap (endpointPoint k s) := by
  let t : I:=⟨sideEndpoint k s-circleOffset k,coordinate_parameter_mem k s⟩
  change pinchedCircle k ((t:ℝ):loopCircle)=_
  rw [pinchedCircle_interval]
  congr 1
  apply Subtype.ext
  change circleOffset k+(sideEndpoint k (s:ℝ)-circleOffset k)=sideEndpoint k (s:ℝ)
  ring

theorem sideMotion_one (k : Bool) (q : sideOpen k) :
    sideMotion k (1,q)=sideCircle k (sideCircleRetraction k q) := by
  obtain ⟨s,rfl⟩:=(isQuotientMap_sideQuotient k).surjective q
  rw [sideMotion_quotient]
  apply Subtype.ext
  change quotientMap (movingPoint k 1 s.1)=pinchedCircle k (circleCoordinate k (quotientMap s.1))
  rw [pinchedCircle_coordinate]
  congr 1
  apply Subtype.ext
  change (1-(1:ℝ))*(s.1:ℝ)+(1:ℝ)*(endpointPoint k s:ℝ)=(endpointPoint k s:ℝ)
  ring

def sideMotionHomotopy (k : Bool) :
    (ContinuousMap.id (sideOpen k)).Homotopy ((sideCircle k).comp (sideCircleRetraction k)) where
  toFun := sideMotion k
  continuous_toFun := continuous_sideMotion k
  map_zero_left := sideMotion_zero k
  map_one_left := sideMotion_one k

def circleSideEquiv (k : Bool) : loopCircle ≃ₕ sideOpen k where
  toFun:=sideCircle k
  invFun:=sideCircleRetraction k
  left_inv:=by
    have he:(sideCircleRetraction k).comp (sideCircle k)=ContinuousMap.id _ := by
      ext z
      exact sideCircleRetraction_circle k z
    rw [he]
  right_inv := ⟨(sideMotionHomotopy k).symm⟩
end Poincare4D.TwoKinkFundamentalGroup
