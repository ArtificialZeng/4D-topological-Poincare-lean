import PlanarRadialControlCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology unitInterval

/-- The actual literal radial collar and strong deformation, including EMPTY
holes, inside ANY caller-open neighborhood of the original punctured disk. -/
theorem planarStrongCollarTargetV2_holds : planarStrongCollarTargetV2 := by
  intro outer ι P W hW hAW
  obtain ⟨delta,hd0,hdo,hdh,hdW⟩ := controlled_delta P hW hAW
  have hinc := residual_in_collar P hd0
  let f : planarCollar P delta → planarResidual P := fun z =>
    ⟨radialRetractionV2 P z.val,(radial_range_distance P hd0 hdh z.property).1⟩
  have hrad : Continuous (fun z : planarCollar P delta => radialRetractionV2 P z.val) :=
    (radial_continuous_on_collar P hdh).domRestrict
  have hf : Continuous f := hrad.subtype_mk _
  let theta : I × planarCollar P delta → planarCollar P delta := fun p =>
    ⟨planarLine (p.1:ℝ) p.2.val (radialRetractionV2 P p.2.val),
      radial_line_in_collar P hd0 hdh p.2.property p.1.property.1 p.1.property.2⟩
  have ht : Continuous (fun p : I × planarCollar P delta => (p.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hz : Continuous (fun p : I × planarCollar P delta => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hb : Continuous (fun p : I × planarCollar P delta => radialRetractionV2 P p.2.val) :=
    hrad.comp continuous_snd
  have hline : Continuous (fun p : I × planarCollar P delta =>
      planarLine (p.1:ℝ) p.2.val (radialRetractionV2 P p.2.val)) :=
    ((continuous_const.sub ht).smul hz).add (ht.smul hb)
  have htheta : Continuous theta := hline.subtype_mk _
  refine ⟨{
    delta := delta
    delta_pos := hd0
    delta_outer := hdo
    delta_holes := hdh
    residual_compact := residual_compact P
    base_open := collar_open P delta
    residual_in := hinc
    base_in := hdW
    retract := f
    retract_continuous := hf
    retract_value := fun _ => rfl
    retract_fixed := ?_
    homotopy := theta
    homotopy_continuous := htheta
    homotopy_line := fun _ => rfl
    homotopy_zero := ?_
    homotopy_one := ?_
    homotopy_fixed := ?_
  }⟩
  · intro z
    exact radial_residual_fixed P z.property
  · intro z
    apply Subtype.ext
    change planarLine 0 z.val (radialRetractionV2 P z.val)=z.val
    simp [planarLine]
  · intro z
    change planarLine 1 z.val (radialRetractionV2 P z.val)=radialRetractionV2 P z.val
    simp [planarLine]
  · intro t z
    change planarLine (t:ℝ) z.val (radialRetractionV2 P z.val)=z.val
    rw [radial_residual_fixed P z.property,planar_line_fixed]

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.planarStrongCollarTargetV2_holds
