import ActualWhiteheadExteriorLiftNull

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Topology Real Metric
open ActualBoundaryPsi (continuous_signedTubeParam₀)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)

theorem exteriorProjection_pi1_injective (b : Bool) (x : prototypeLiftedExterior b) :
    Function.Injective (FundamentalGroup.map (exteriorProjection b) x) := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  obtain ⟨γ,hγ⟩ := Quotient.mk_surjective a.toPath
  have hread : FundamentalGroup.fromPath ⟦γ⟧ = a := by
    rw [hγ]
  rw [← hread] at ha ⊢
  have he := congrArg (fun c => FundamentalGroup.toPath c) ha
  change ⟦γ.map (exteriorProjection b).continuous⟧ = ⟦Path.refl (exteriorProjection b x)⟧ at he
  obtain ⟨H⟩ := Quotient.exact he
  obtain ⟨L,_⟩ := lift_exterior_null_homotopy γ H
  exact congrArg (fun c => FundamentalGroup.fromPath c) (Quotient.sound (show γ.Homotopic (.refl x) from ⟨L⟩))

abbrev InnerBoundaryParameters := Real.Angle × LongitudeNormal

def wholeInnerBoundaryParameter (q : InnerBoundaryParameters) : Parameters := longitudeParam q.2 q.1

theorem continuous_wholeInnerBoundaryParameter : Continuous wholeInnerBoundaryParameter :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

theorem wholeInnerBoundary_mem_exterior (b : Bool) (q : InnerBoundaryParameters) :
    signedTubeParam₀ b (wholeInnerBoundaryParameter q) ∈ prototypeExterior b :=
  signedTube_mark_mem_exterior b _ (mem_sphere_zero_iff_norm.mp q.2.property)

def actualInnerBoundary (b : Bool) : C(InnerBoundaryParameters,prototypeExterior b) :=
  ⟨fun q => ⟨signedTubeParam₀ b (wholeInnerBoundaryParameter q),wholeInnerBoundary_mem_exterior b q⟩,
    ((continuous_signedTubeParam₀ b).comp continuous_wholeInnerBoundaryParameter).subtype_mk _⟩

/-- The entire inner torus lifts jointly with its actual original phase
parameters, to the same adjacent tube that supplies the longitude. -/
def liftedInnerBoundary (b : Bool) : C(InnerBoundaryParameters,prototypeLiftedExterior b) :=
  ⟨fun q => ⟨continuousLiftedTube b (wholeInnerBoundaryParameter q),
      liftedTubePoint_of_exterior b _ (wholeInnerBoundary_mem_exterior b q)⟩,
    ((continuousLiftedTube b).continuous.comp continuous_wholeInnerBoundaryParameter).subtype_mk _⟩

theorem actualInnerBoundary_factors (b : Bool) :
    actualInnerBoundary b = (exteriorProjection b).comp (liftedInnerBoundary b) := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  apply injective_toPair_parameter
  exact (continuousLiftedTube_project b (wholeInnerBoundaryParameter q)).symm

end Poincare4D.ActualDesignDatum
