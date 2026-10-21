import ActualSeifertAbelianConsumer
import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCompressionDisk

/-! Actual marked boundary-word geometry on the existing quotient Seifert
candidate. The final abelian-null theorem is not asserted until proved. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.PreferredFramingSurfaceBoundaryWord
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing FramingInvariant
open CoreFramedTubeBridge GeneratorSeifertSurface GeneratorCompressionDisk
open BoundaryPeriodicLocal ActualCorrectedLongitudeAbelianNull

def hopfPhase (s : Bool) : Circle := Circle.exp (phaseConstant s)

/-- The literal outside graph, lifted into the existing source surface. -/
def outsideGraph (s : Bool) : C(outsideBase,surfaceSet s) where
  toFun z := ⟨(GeneratorOutsideSurface.outsideSurface s z : Space s),by
    change outsideCondition s _
    rfl⟩
  continuous_toFun :=
    (continuous_subtype_val.comp (GeneratorOutsideSurface.outsideSurface s).continuous).subtype_mk _

/-- The entire already recognized local Hopf annulus, in the SAME source. -/
def sourceHopfAnnulus (s : Bool) : C(Annulus,surfaceSet s) where
  toFun a := ⟨localInclusion s (localAnnulusHomeomorph s a).val,
    (localInclusion_mem_surfaceSet s _).mpr (localAnnulusHomeomorph s a).property⟩
  continuous_toFun := ((isClosedEmbedding_localInclusion s).continuous.comp
    (continuous_subtype_val.comp (localAnnulusHomeomorph s).continuous)).subtype_mk _

def portCoordinate (z : Circle) : sphere (0 : Plane) portRadius :=
  ⟨portRadius • (z : Plane),by
    rw [mem_sphere_zero_iff_norm,norm_smul,
      Real.norm_of_nonneg (by norm_num : 0≤portRadius),Circle.norm_coe,mul_one]⟩

def sourcePortCircle (b : Bool) (z : Circle) : sphere (center b) portRadius :=
  ⟨center b+(portCoordinate z : Plane),by
    rw [mem_sphere,dist_eq_norm,add_sub_cancel_left]
    exact mem_sphere_zero_iff_norm.mp (portCoordinate z).property⟩

def sourcePortBase (b : Bool) : C(Circle,outsideBase) where
  toFun z := GeneratorOutsideSurface.portBase b (sourcePortCircle b z)
  continuous_toFun := (continuous_const.add
    (continuous_subtype_val.const_smul portRadius)).subtype_mk _

theorem sourcePortCircle_sub_ne (b : Bool) (z : Circle) :
    (sourcePortCircle b z : Plane)-center b ≠ 0 := by
  have hn : ‖(sourcePortCircle b z : Plane)-center b‖=portRadius := by
    simpa only [←dist_eq_norm] using mem_sphere.mp (sourcePortCircle b z).property
  exact norm_ne_zero_iff.mp (by rw [hn]; norm_num [portRadius])

theorem phase_sourcePortCircle (b : Bool) (z : Circle) :
    phase ((sourcePortCircle b z : Plane)-center b)
      (sourcePortCircle_sub_ne b z) = z := by
  apply Subtype.ext
  change ((center b+portRadius • (z : Plane))-center b) /
    (‖(center b+portRadius • (z : Plane))-center b‖ : Plane) = (z : Plane)
  rw [add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (by norm_num : 0≤portRadius),Circle.norm_coe,mul_one]
  simp only [Complex.real_smul]
  field_simp

theorem surfacePhase_sourcePortBase (s b : Bool) (z : Circle) :
    GeneratorOutsideSurface.surfacePhase s (sourcePortBase b z) =
      hopfPhase s*(if s then z else z⁻¹) := by
  rw [show sourcePortBase b z =
    GeneratorOutsideSurface.portBase b (sourcePortCircle b z) from rfl,
    GeneratorOutsideSurface.surfacePhase_port,phase_sourcePortCircle]
  rfl

def portNormal (s : Bool) (z : Circle) : GlobalPlumbingPushOff.NormalDisk :=
  ⟨normalRadius • ((hopfPhase s*(if s then z else z⁻¹) : Circle) : Plane),by
    rw [mem_closedBall_zero_iff,norm_smul,
      Real.norm_of_nonneg (by norm_num : 0≤normalRadius),Circle.norm_coe,mul_one]⟩

theorem outsideGraph_port (s b : Bool) (z : Circle) :
    (outsideGraph s (sourcePortBase b z) : Space s) =
      outsideInclusion s (outsidePort b (portCoordinate z,portNormal s z)) := by
  apply congrArg (outsideInclusion s)
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · apply Subtype.ext
    change normalRadius •
      (GeneratorOutsideSurface.surfacePhase s (sourcePortBase b z) : Plane) = _
    rw [surfacePhase_sourcePortBase]
    rfl

theorem twist_hopf_inverse (s : Bool) (z : Circle) :
    KinkyPlumbing.planeTwist s ((hopfPhase s*z⁻¹ : Circle) : Plane) =
      ((hopfPhase s*(if s then z else z⁻¹) : Circle) : Plane) := by
  cases s
  · rfl
  · simp only [hopfPhase,phaseConstant,ite_true,Circle.exp_zero,one_mul]
    change (starRingEnd ℂ) ((z⁻¹ : Circle) : Plane) = (z : Plane)
    simpa only [inv_inv] using (Circle.coe_inv_eq_conj (z⁻¹)).symm

theorem twist_portNormal_reversed (s : Bool) (z : Circle) :
    KinkyPlumbing.planeTwist s (portNormal s (hopfPhase s*z⁻¹) : Plane) =
      normalRadius • (z : Plane) := by
  cases s
  · change normalRadius •
      ((hopfPhase false*(hopfPhase false*z⁻¹)⁻¹ : Circle) : Plane) = _
    simp [mul_inv_rev,mul_comm,mul_left_comm]
  · change KinkyPlumbing.planeTwist true
      (normalRadius • ((hopfPhase true*(hopfPhase true*z⁻¹) : Circle) : Plane)) = _
    simp only [hopfPhase,phaseConstant,ite_true,Circle.exp_zero,one_mul]
    rw [map_smul]
    exact congrArg (fun w : Plane => normalRadius • w)
      (by simpa only [hopfPhase,phaseConstant,ite_true,Circle.exp_zero,one_mul] using
        twist_hopf_inverse true z)

def upperEnd (z : Circle) : Annulus :=
  (⟨gap,by constructor <;> norm_num [gap,portRadius,normalRadius]⟩,z)

def lowerEnd (z : Circle) : Annulus :=
  (⟨-gap,by constructor <;> norm_num [gap,portRadius,normalRadius]⟩,z)

/-- Whole upper port circle, retaining every phase and the exact graph normal. -/
theorem sourceHopfAnnulus_upper (s : Bool) (z : Circle) :
    sourceHopfAnnulus s (upperEnd z) = outsideGraph s (sourcePortBase false z) := by
  apply Subtype.ext
  rw [outsideGraph_port]
  refine Eq.trans ?_ (innerPort_coherence s (false,(portCoordinate z,portNormal s z)))
  apply congrArg (localInclusion s)
  apply (KinkyPlumbing.closedPlumbingHomeomorph s
    (by norm_num : normalRadius≤portRadius)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization s _ (annulusMap s (upperEnd z)).val =
    KinkyPlumbing.closedRealization s _ (localPorts s (false,(portCoordinate z,portNormal s z)))
  rw [annulusMap_realization,GlobalPlumbingCore.localPorts_realization]
  change annulusPhysical s (upperEnd z) = ((portCoordinate z : Plane),(portNormal s z : Plane))
  apply Prod.ext
  · norm_num [annulusPhysical,upperEnd,LocalPlumbingBoundary.firstRadius,
      gap,portRadius,normalRadius,portCoordinate]
  · change LocalPlumbingBoundary.secondRadius normalRadius gap •
      KinkyPlumbing.planeTwist s ((hopfPhase s*z⁻¹ : Circle) : Plane) = _
    rw [twist_hopf_inverse]
    norm_num [LocalPlumbingBoundary.secondRadius,gap,portRadius,normalRadius,portNormal]

/-- Whole other port circle: its actual phase is c*z⁻¹ for BOTH signs.
The negative case uses the literal signed swap, not a winding certificate. -/
theorem sourceHopfAnnulus_lower (s : Bool) (z : Circle) :
    sourceHopfAnnulus s (lowerEnd z) =
      outsideGraph s (sourcePortBase true (hopfPhase s*z⁻¹)) := by
  apply Subtype.ext
  rw [outsideGraph_port]
  refine Eq.trans ?_ (innerPort_coherence s
    (true,(portCoordinate (hopfPhase s*z⁻¹),portNormal s (hopfPhase s*z⁻¹))))
  apply congrArg (localInclusion s)
  apply (KinkyPlumbing.closedPlumbingHomeomorph s
    (by norm_num : normalRadius≤portRadius)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization s _ (annulusMap s (lowerEnd z)).val =
    KinkyPlumbing.closedRealization s _
      (localPorts s (true,(portCoordinate (hopfPhase s*z⁻¹),portNormal s (hopfPhase s*z⁻¹))))
  rw [annulusMap_realization,GlobalPlumbingCore.localPorts_realization]
  change annulusPhysical s (lowerEnd z) =
    KinkyPlumbing.signedSwap s
      ((portCoordinate (hopfPhase s*z⁻¹) : Plane),(portNormal s (hopfPhase s*z⁻¹) : Plane))
  rw [KinkyPlumbing.signedSwap_apply]
  apply Prod.ext
  · rw [twist_portNormal_reversed]
    norm_num [annulusPhysical,lowerEnd,LocalPlumbingBoundary.firstRadius,
      gap,portRadius,normalRadius]
  · change LocalPlumbingBoundary.secondRadius normalRadius (-gap) •
      KinkyPlumbing.planeTwist s ((hopfPhase s*z⁻¹ : Circle) : Plane) =
        KinkyPlumbing.planeTwist s (portRadius • ((hopfPhase s*z⁻¹ : Circle) : Plane))
    rw [map_smul]
    norm_num [LocalPlumbingBoundary.secondRadius,gap,portRadius,normalRadius]

/-- Circle parametrizations on the two original outside port graphs. -/
def portCircleMap (s b : Bool) : C(Circle,surfaceSet s) :=
  (outsideGraph s).comp (sourcePortBase b)

def reversedPhase (s : Bool) : C(Circle,Circle) :=
  ⟨fun z => hopfPhase s*z⁻¹,continuous_const.mul continuous_inv⟩

def annulusTime (t : unitInterval) : Icc (-gap) gap :=
  ⟨(1-2*(t : ℝ))*gap,by
    have ht0 := t.property.1
    have ht1 := t.property.2
    norm_num only [gap,portRadius,normalRadius] at *
    constructor <;> linarith⟩

@[simp] theorem annulusTime_zero : annulusTime 0 = (upperEnd 1).1 := by
  apply Subtype.ext
  norm_num [annulusTime,upperEnd]

@[simp] theorem annulusTime_one : annulusTime 1 = (lowerEnd 1).1 := by
  apply Subtype.ext
  norm_num [annulusTime,lowerEnd]

/-- Actual free annulus between BOTH WHOLE port circles, in the old source. -/
def portCircleHomotopy (s : Bool) :
    (portCircleMap s false).Homotopy ((portCircleMap s true).comp (reversedPhase s)) where
  toFun p := sourceHopfAnnulus s (annulusTime p.1,p.2)
  continuous_toFun := (sourceHopfAnnulus s).continuous.comp
    (((continuous_const.sub (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst))).mul continuous_const).subtype_mk _ |>.prodMk continuous_snd)
  map_zero_left z := by
    change sourceHopfAnnulus s (annulusTime 0,z) = _
    rw [annulusTime_zero]
    exact sourceHopfAnnulus_upper s z
  map_one_left z := by
    change sourceHopfAnnulus s (annulusTime 1,z) = _
    rw [annulusTime_one]
    exact sourceHopfAnnulus_lower s z

/-- The ACTUAL moving basepoint, from phase 1 on false port to phase c on true port. -/
def annulusConnector (s : Bool) :
    Path (portCircleMap s false 1) (portCircleMap s true (hopfPhase s)) where
  toFun t := sourceHopfAnnulus s (annulusTime t,1)
  continuous_toFun := (sourceHopfAnnulus s).continuous.comp
    (((continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul
      continuous_const).subtype_mk _ |>.prodMk continuous_const)
  source' := by
    rw [annulusTime_zero]
    exact sourceHopfAnnulus_upper s 1
  target' := by
    rw [annulusTime_one]
    change sourceHopfAnnulus s (lowerEnd 1) = _
    rw [sourceHopfAnnulus_lower]
    simp only [inv_one,mul_one]
    rfl

/-- The proposed boundary-word source uses literally the already frozen outer
circle and basepoint; no freely chosen replacement longitude is introduced. -/
theorem outsideGraph_outer (s : Bool) (θ : loopCircle) :
    outsideGraph s (GeneratorOutsideSurface.outerBase (BoundaryTubeMarking.circleCoordinate.symm θ)) =
      sourceBoundaryCircle s θ := rfl

end Poincare4D.PreferredFramingSurfaceBoundaryWord
