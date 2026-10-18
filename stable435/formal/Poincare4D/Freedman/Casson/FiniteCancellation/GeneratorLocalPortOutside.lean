import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorOutsideKeptHomeomorph

/-! Exact whole-port reads used when matching the central disk to the
actual outside annulus. Both plumbing signs are included. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorLocalPortOutside
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicLocal GeneratorCompressionDisk GeneratorAnnulusCut GeneratorSeifertSurface
variable {r : ℝ}

def longPhase (negative b : Bool) (c : Circle) : Circle :=
  if b then Circle.exp (phaseConstant negative)*c⁻¹ else c

def shortPhase (negative b : Bool) (c : Circle) : Plane :=
  if b then KinkyPlumbing.planeTwist negative (c:Plane)
  else KinkyPlumbing.planeTwist negative (Circle.exp (phaseConstant negative)*c⁻¹:Circle)

theorem norm_shortPhase (negative b : Bool) (c : Circle) : ‖shortPhase negative b c‖=1 := by
  cases b <;> simp only [shortPhase,Bool.false_eq_true,↓reduceIte,KinkyPlumbing.norm_planeTwist,Circle.norm_coe]

def portParameter (negative b : Bool) (c : Circle) : Ports :=
  (b,⟨portRadius • (longPhase negative b c:Plane),mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0≤portRadius),Circle.norm_coe,mul_one])⟩,
    ⟨normalRadius • shortPhase negative b c,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0≤normalRadius),norm_shortPhase,mul_one])⟩)

theorem annulusMap_portParameter (negative b : Bool) (c : Circle) :
    (annulusMap negative (portSigma b,c)).val=localPorts negative (portParameter negative b c) := by
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius≤portRadius)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization negative (by norm_num) (annulusMap negative (portSigma b,c)).val=
    KinkyPlumbing.closedRealization negative (by norm_num) (localPorts negative (portParameter negative b c))
  rw [annulusMap_realization,GlobalPlumbingCore.localPorts_realization]
  cases b
  · simp only [portParameter,Bool.false_eq_true,↓reduceIte,longPhase,shortPhase,annulusPhysical,portSigma]
    congr 1 <;> norm_num [LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius,gap,portRadius,normalRadius]
  · simp only [portParameter,↓reduceIte,longPhase,shortPhase,annulusPhysical,portSigma,
      KinkyPlumbing.signedSwap_apply,map_smul,KinkyPlumbing.planeTwist_involutive]
    congr 1 <;> norm_num [LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius,gap,portRadius,normalRadius]

def basePoint (negative b : Bool) (c : Circle) : outsideBase := (outsidePorts (portParameter negative b c)).1

theorem basePoint_value (negative b : Bool) (c : Circle) :
    (basePoint negative b c:Plane)=GlobalSelfPlumbing.center b+portRadius • (longPhase negative b c:Plane) := rfl

theorem annulus_port_outsideSurface (negative b : Bool) (c : Circle) :
    annulusInclusion negative (portSigma b,c)=GeneratorOutsideSurface.outsideSurface negative (basePoint negative b c) := by
  let a := portParameter negative b c
  have hlocal : localCondition negative (localPorts negative a) :=
    (annulusMap_portParameter negative b c) ▸ (annulusMap negative (portSigma b,c)).property
  have hout : outsideCondition negative (outsidePorts a) := (condition_port_iff negative a).mp hlocal
  apply Subtype.ext
  change localInclusion negative (annulusMap negative (portSigma b,c)).val=_
  rw [annulusMap_portParameter]
  change adjunctionCell (localPorts negative) outsidePorts (localPorts negative (portParameter negative b c))=_
  rw [adjunction_coherence]
  apply congrArg (outsideInclusion negative)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact hout


private theorem exp_pi_half : (Circle.exp (Real.pi/2):Plane)=Complex.I := by
  apply Complex.ext
  · rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Real.cos_pi_div_two]
    rfl
  · rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_two]
    rfl

private theorem exp_half_add (a : ℝ) : (Circle.exp (Real.pi/2+a):Plane)=Complex.I*(Circle.exp a:Plane) := by
  rw [Circle.exp_add,Circle.coe_mul,exp_pi_half]

def outsideLongBase (b : Bool) (r : ℝ) (t : unitInterval) : outsideBase :=
  GeneratorOutsideSurface.portBase b
    ⟨GeneratorOutsideCutQuad.longArc (r:=r) b t,mem_sphere.mpr (GeneratorOutsideCutQuad.norm_longArc b t)⟩

theorem outsideLongBase_value (b : Bool) (r : ℝ) (t : unitInterval) :
    (outsideLongBase b r t:Plane)=GeneratorOutsideCutQuad.longArc (r:=r) b t := rfl

/-- The true left port reverses its angular parameter. The signed swap is
accounted for in portParameter; there is no omitted negative-kink case. -/
theorem basePoint_portLong (negative b : Bool) (r : ℝ) (t : unitInterval) :
    basePoint negative b (portLong negative r b t).2=
      outsideLongBase b r (if b then unitInterval.symm t else t) := by
  apply Subtype.ext
  rw [basePoint_value,outsideLongBase_value]
  cases b
  · change GlobalSelfPlumbing.center false+portRadius • (Circle.exp (portAngle negative false+r/2+(2*Real.pi-r)*(t:ℝ)):Plane)=
      GlobalSelfPlumbing.center false+portRadius • (Complex.I*(Circle.exp (r/2+(2*Real.pi-r)*(t:ℝ)):Plane))
    rw [show portAngle negative false+r/2+(2*Real.pi-r)*(t:ℝ)=Real.pi/2+(r/2+(2*Real.pi-r)*(t:ℝ)) by simp only [portAngle,Bool.false_and,Bool.false_eq_true,↓reduceIte]; ring,
      exp_half_add]
  · change GlobalSelfPlumbing.center true+portRadius •
      ((Circle.exp (phaseConstant negative)* (Circle.exp (portAngle negative true+r/2+(2*Real.pi-r)*(t:ℝ)))⁻¹:Circle):Plane)=
      GlobalSelfPlumbing.center true+portRadius • (Complex.I*(Circle.exp (r/2+(2*Real.pi-r)*(unitInterval.symm t:ℝ)):Plane))
    rw [←exp_half_add]
    apply congrArg (fun z : Circle=>GlobalSelfPlumbing.center true+portRadius • (z:Plane))
    rw [←Circle.exp_neg,←Circle.exp_add]
    apply Circle.exp_eq_exp.mpr
    refine ⟨if negative then (-2:ℤ) else -1,?_⟩
    cases negative <;> simp only [phaseConstant,portAngle,Bool.true_and,Bool.false_eq_true,↓reduceIte,
      unitInterval.coe_symm_eq,Int.cast_neg,Int.cast_ofNat,Int.cast_one] <;> ring

theorem localPortLong_outsideSurface (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (b : Bool) (t : unitInterval) :
    annulusInclusion negative (localPortLong negative hr0 hr hstrip b t).val=
      GeneratorOutsideSurface.outsideSurface negative (outsideLongBase b r (if b then unitInterval.symm t else t)) := by
  change annulusInclusion negative (portSigma b,(portLong negative r b t).2)=_
  rw [annulus_port_outsideSurface,basePoint_portLong]
end Poincare4D.CoreFramedTubeBridge.GeneratorLocalPortOutside
