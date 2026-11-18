import ActualWhiteheadPeripheralLift
import ActualWhiteheadMeridianWinding

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Metric Real Topology
open scoped unitInterval
open BingShrinking.Whitehead (spanEdge locθ₀)
open ActualSignedRamifiedDesignBridge (Parameters)

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- The exact transverse phase normal of the established original meridian. -/
def originalMeridianNormal (u : Real.Angle) : LongitudeNormal :=
  ⟨((meridianMarkedParam u).2 : ℂ),mem_sphere_zero_iff_norm.mpr (meridianMarkedParam_norm u)⟩

theorem originalMeridianNormal_read (u : Real.Angle) :
    (originalMeridianNormal u : ℂ) =
      (2 : ℂ) * (((u - (locθ₀ + locθ₀)).toCircle : Circle) : ℂ) := rfl

theorem continuous_originalMeridianNormal : Continuous originalMeridianNormal :=
  (continuous_subtype_val.comp (continuous_snd.comp continuous_meridianMarkedParam)).subtype_mk _

private theorem originalMeridianNormal_bijective : Function.Bijective originalMeridianNormal := by
  constructor
  · intro u v hv
    have he := congrArg (Subtype.val : LongitudeNormal → ℂ) hv
    rw [originalMeridianNormal_read,originalMeridianNormal_read] at he
    have hphase : u - (locθ₀ + locθ₀) = v - (locθ₀ + locθ₀) := by
      apply AddCircle.homeomorphCircle'.injective
      rw [AddCircle.homeomorphCircle'_apply,AddCircle.homeomorphCircle'_apply]
      exact Subtype.ext (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) he)
    simpa only [sub_add_cancel] using congrArg (fun q : Real.Angle => q + (locθ₀ + locθ₀)) hphase
  · intro w
    let z : Circle := ⟨w.val / 2,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div,mem_sphere_zero_iff_norm.mp w.property,show ‖(2 : ℂ)‖ = 2 by norm_num]
      norm_num)⟩
    let a : Real.Angle := AddCircle.homeomorphCircle'.symm z
    let u : Real.Angle := a + (locθ₀ + locθ₀)
    refine ⟨u, Subtype.ext ?_⟩
    rw [originalMeridianNormal_read,show u - (locθ₀ + locθ₀) = a by
      exact add_sub_cancel_right _ _,← AddCircle.homeomorphCircle'_apply]
    have hz : AddCircle.homeomorphCircle' a = z := Homeomorph.apply_symm_apply _ _
    rw [hz]
    change (2 : ℂ) * (w.val / 2) = w.val
    ring

def originalMeridianNormalHomeomorph : Real.Angle ≃ₜ LongitudeNormal :=
  continuous_originalMeridianNormal.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective originalMeridianNormal originalMeridianNormal_bijective)

def originalInnerPhaseHomeomorph : (Real.Angle × Real.Angle) ≃ₜ InnerBoundaryParameters :=
  (Homeomorph.refl Real.Angle).prodCongr originalMeridianNormalHomeomorph

theorem originalInnerPhaseHomeomorph_read (q : Real.Angle × Real.Angle) :
    originalInnerPhaseHomeomorph q = (q.1,originalMeridianNormal q.2) := rfl

def innerPeripheralPhaseBase : Real.Angle × Real.Angle := (locθ₀,meridianPhase 0)
def innerPeripheralBase : InnerBoundaryParameters := originalInnerPhaseHomeomorph innerPeripheralPhaseBase

theorem wholeInnerBoundary_meridian_read (u : Real.Angle) :
    wholeInnerBoundaryParameter (originalInnerPhaseHomeomorph (locθ₀,u)) =
      meridianMarkedParam u := rfl

theorem wholeInnerBoundary_longitude_read (u : Real.Angle) :
    wholeInnerBoundaryParameter (originalInnerPhaseHomeomorph (u,meridianPhase 0)) =
      longitudeParam (originalMeridianNormal (meridianPhase 0)) u := rfl

private def signedDetectorMap (b : Bool) : C(SignedLiftComplement b,Real.Angle) :=
  ⟨signedAngleDetector b,by
    let p : SignedLiftComplement b → ↥((liftedSpan '' spanEdge)ᶜ) :=
      fun x => ⟨(mirrorLift b).symm x.val,fun h =>
        x.property ⟨_,h,(mirrorLift b).apply_symm_apply x.val⟩⟩
    have hp : Continuous p := ((mirrorLift b).symm.continuous.comp continuous_subtype_val).subtype_mk _
    let q : SignedLiftComplement b → Real.Angle :=
      AddCircle.homeomorphCircle'.symm ∘ normalizedLiftDetector ∘ p
    have hq : Continuous q :=
      AddCircle.homeomorphCircle'.symm.continuous.comp (normalizedLiftDetector.continuous.comp hp)
    cases b
    · exact hq
    · exact hq.neg⟩

theorem continuous_signedAngleDetector (b : Bool) : Continuous (signedAngleDetector b) :=
  (signedDetectorMap b).continuous

/-- The signed detector of the fixed different old core, evaluated on the
actual lifted exterior. -/
def oldCoreExteriorDetector (b : Bool) : C(prototypeLiftedExterior b,Real.Angle) :=
  (signedDetectorMap b).comp ⟨fun x => ⟨x.val,liftedExterior_avoids_oldCore b x⟩,
    continuous_subtype_val.subtype_mk _⟩

private theorem unshift_liftedExterior_avoids_oldCore (b : Bool) (x : prototypeLiftedExterior b) :
    unshiftPeriod x.val ∉ mirrorLift b '' (liftedSpan '' spanEdge) := by
  rintro ⟨_,⟨p,hp,rfl⟩,h⟩
  let u := capsuleEdgeCoordinates ⟨p,hp⟩
  have he : (capsuleEdgeCoordinates.symm u).val = p :=
    congrArg Subtype.val (capsuleEdgeCoordinates.symm_apply_apply ⟨p,hp⟩)
  have ht := oldTubeLift_core b u
  rw [he] at ht
  change unshiftPeriod (continuousLiftedTube b (zeroTubeParam u)) = _ at ht
  have hx := congrArg shiftPeriod (ht.trans h)
  rw [shiftPeriod_unshiftPeriod,shiftPeriod_unshiftPeriod,continuousLiftedTube_core] at hx
  exact liftedExterior_avoids_adjacentCore b x ⟨u,hx⟩

/-- Read the own core of the chosen adjacent tube, using the same signed
detector translated exactly by the covering period. -/
def ownCoreExteriorDetector (b : Bool) : C(prototypeLiftedExterior b,Real.Angle) :=
  (signedDetectorMap b).comp
    ⟨fun x => ⟨unshiftPeriod x.val,unshift_liftedExterior_avoids_oldCore b x⟩,
      (((continuous_fst.sub continuous_const).prodMk continuous_snd).comp
        continuous_subtype_val).subtype_mk _⟩

theorem ownCoreExteriorDetector_meridian_read (b : Bool) (u : Real.Angle) :
    ownCoreExteriorDetector b (liftedInnerBoundary b (originalInnerPhaseHomeomorph (locθ₀,u))) =
      signedAngleDetector b (meridianLift b u) := rfl

end Poincare4D.ActualDesignDatum
