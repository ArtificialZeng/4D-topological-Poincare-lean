import ActualWhiteheadPeripheralGroup
import ActualWhiteheadPeripheralMatrixReads

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Real Topology
open scoped unitInterval

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

private def oldCorePhaseWind (b : Bool) :
    FundamentalGroup (Real.Angle × Real.Angle) innerPeripheralPhaseBase →* Multiplicative ℤ :=
  (angleWindingHom (oldCorePhaseDetector b innerPeripheralPhaseBase)).comp
    (FundamentalGroup.map (oldCorePhaseDetector b) innerPeripheralPhaseBase)

private def ownCorePhaseWind (b : Bool) :
    FundamentalGroup (Real.Angle × Real.Angle) innerPeripheralPhaseBase →* Multiplicative ℤ :=
  (angleWindingHom (ownCorePhaseDetector b innerPeripheralPhaseBase)).comp
    (FundamentalGroup.map (ownCorePhaseDetector b) innerPeripheralPhaseBase)

private theorem oldCorePhaseWind_longitude (b : Bool) :
    oldCorePhaseWind b innerLongitudeClass = Multiplicative.ofAdd (if b then 1 else -1) := by
  change Multiplicative.ofAdd (angularLoopWinding (innerLongitudeGenerator.map
    (oldCorePhaseDetector b).continuous)) = _
  rw [oldCore_longitude_winding]

private theorem oldCorePhaseWind_meridian (b : Bool) :
    oldCorePhaseWind b innerMeridianClass = 1 := by
  change Multiplicative.ofAdd (angularLoopWinding (innerMeridianGenerator.map
    (oldCorePhaseDetector b).continuous)) = _
  rw [oldCore_meridian_winding_zero]
  rfl

private theorem ownCorePhaseWind_meridian (b : Bool) :
    ownCorePhaseWind b innerMeridianClass = Multiplicative.ofAdd (if b then -1 else 1) := by
  change Multiplicative.ofAdd (angularLoopWinding (innerMeridianGenerator.map
    (ownCorePhaseDetector b).continuous)) = _
  rw [ownCore_meridian_winding]

/-- The old-core row first forces the longitude exponent to vanish.
The own-core row then forces the meridian exponent to vanish. -/
theorem phaseLiftedInnerBoundary_pi1_injective (b : Bool) :
    Function.Injective (FundamentalGroup.map (phaseLiftedInnerBoundary b) innerPeripheralPhaseBase) := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  have hOld : oldCorePhaseWind b a = 1 := by
    change angleWindingHom _ (FundamentalGroup.map ((oldCoreExteriorDetector b).comp
      (phaseLiftedInnerBoundary b)) innerPeripheralPhaseBase a) = _
    rw [fundamentalGroup_map_comp_apply,ha,map_one,map_one]
  have hOwn : ownCorePhaseWind b a = 1 := by
    change angleWindingHom _ (FundamentalGroup.map ((ownCoreExteriorDetector b).comp
      (phaseLiftedInnerBoundary b)) innerPeripheralPhaseBase a) = _
    rw [fundamentalGroup_map_comp_apply,ha,map_one,map_one]
  let n := (firstPhaseWind innerPeripheralPhaseBase a).toAdd
  let m := (secondPhaseWind innerPeripheralPhaseBase a).toAdd
  have he : a = innerLongitudeClass ^ n * innerMeridianClass ^ m := innerPeripheral_generators a
  rw [he,map_mul,map_zpow,map_zpow,oldCorePhaseWind_longitude,oldCorePhaseWind_meridian,
    one_zpow,mul_one,multiplicative_int_zpow] at hOld
  have hn : n = 0 := by
    have hz := congrArg Multiplicative.toAdd hOld
    change n * (if b then 1 else -1) = (0 : ℤ) at hz
    cases b <;> simpa using hz
  rw [he,hn,zpow_zero,one_mul,map_zpow,ownCorePhaseWind_meridian,multiplicative_int_zpow] at hOwn
  have hm : m = 0 := by
    have hz := congrArg Multiplicative.toAdd hOwn
    change m * (if b then -1 else 1) = (0 : ℤ) at hz
    cases b <;> simpa using hz
  rw [he,hn,hm,zpow_zero,zpow_zero,mul_one]

private def phaseHomeoMap : C(Real.Angle × Real.Angle,InnerBoundaryParameters) :=
  ⟨originalInnerPhaseHomeomorph,originalInnerPhaseHomeomorph.continuous⟩

private theorem phaseHomeoMap_pi1_surjective :
    Function.Surjective (FundamentalGroup.map phaseHomeoMap innerPeripheralPhaseBase) := by
  intro a
  obtain ⟨p,hp⟩ := Quotient.mk_surjective a.toPath
  have he : FundamentalGroup.fromPath ⟦p⟧ = a := by rw [hp]
  have hb : innerPeripheralPhaseBase = originalInnerPhaseHomeomorph.symm innerPeripheralBase :=
    (originalInnerPhaseHomeomorph.symm_apply_apply _).symm
  let q := (p.map originalInnerPhaseHomeomorph.symm.continuous).cast hb hb
  refine ⟨FundamentalGroup.fromPath ⟦q⟧,?_⟩
  rw [← he]
  change FundamentalGroup.fromPath ⟦q.map phaseHomeoMap.continuous⟧ = _
  apply congrArg (fun p => FundamentalGroup.fromPath ⟦p⟧)
  apply Path.ext
  funext t
  exact originalInnerPhaseHomeomorph.apply_symm_apply (p t)

/-- Inclusion of the actual, pointwise marked inner boundary into the
literal signed Whitehead tube exterior is π₁-injective. -/
theorem actualInnerBoundary_pi1_injective (b : Bool) :
    Function.Injective (FundamentalGroup.map (actualInnerBoundary b) innerPeripheralBase) := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  have hTransport (f : C(InnerBoundaryParameters,prototypeExterior b))
      (hf : f = actualInnerBoundary b) : FundamentalGroup.map f innerPeripheralBase a = 1 := by
    subst f
    exact ha
  have hLift : FundamentalGroup.map (liftedInnerBoundary b) innerPeripheralBase a = 1 := by
    apply exteriorProjection_pi1_injective b (liftedInnerBoundary b innerPeripheralBase)
    rw [← fundamentalGroup_map_comp_apply,map_one]
    exact hTransport _ (actualInnerBoundary_factors b).symm
  obtain ⟨z,hz⟩ := phaseHomeoMap_pi1_surjective a
  have hPhase : z = 1 := by
    apply phaseLiftedInnerBoundary_pi1_injective b
    rw [map_one]
    change FundamentalGroup.map ((liftedInnerBoundary b).comp phaseHomeoMap) innerPeripheralPhaseBase z = 1
    rw [fundamentalGroup_map_comp_apply]
    change FundamentalGroup.map (liftedInnerBoundary b) innerPeripheralBase
      (FundamentalGroup.map phaseHomeoMap innerPeripheralPhaseBase z) = 1
    rw [hz]
    exact hLift
  exact hz.symm.trans ((congrArg (FundamentalGroup.map phaseHomeoMap innerPeripheralPhaseBase) hPhase).trans
    (map_one (FundamentalGroup.map phaseHomeoMap innerPeripheralPhaseBase)))

end Poincare4D.ActualDesignDatum
