import UnitUniformFitCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitUniformIntegerInsertion
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualIntegerFrequencyTwistPatch ActualIntegerGlobalInsertionSpec ActualIntegerGlobalInsertion
open ActualGlobalBoundaryTwistInsertion ClosedBoundaryTwistPatch
open ActualUnitSourcePolarCoordinates ActualUnitPolarTwistPatch

/-- Actual chosen-data assembly with ONE physical/source scale outside forall m.
Final Main supplies the genuinely proved uniform physical factory. -/
theorem unitUniformInsertion_of_physical (hPhysical : unitUniformPhysicalTarget) :
    unitUniformInsertionTarget := by
  intro X _ _ _ _ cap hc himm c theta0 beta a U E caller hcaller
  have hclock := E.source_clock _ E.center_source
  have ha : 0<a := by
    have hh := hclock.trans_le (min_le_left _ _)
    linarith [abs_nonneg (ActualUnitBoundaryPolarRoom.nativeCenter 2)]
  obtain ⟨D⟩ := actual_unit_source_polar theta0 a ha
  obtain ⟨b,hb,hbquarter,hfitall⟩ := actual_unit_source_uniform_fit theta0 a D
  obtain ⟨epsilon,he,hbelow,_hquarter,hall⟩ :=
    hPhysical X cap c theta0 beta a U E (min caller b) (lt_min hcaller hb)
  refine ⟨D,b,epsilon,hb,hbquarter,he,hbelow,?_⟩
  intro m
  obtain ⟨P,hPeps⟩ := hall m
  let S := scaledSourceChart D P.epsilon P.positive.ne'
  have hrectS : rectangle⊆S.source := by
    intro q hq
    change q∈(scaledSourceChart D P.epsilon P.positive.ne').source
    rw [scaled_chart_source]
    exact hfitall P.epsilon P.positive (P.below_caller.trans_le (min_le_right _ _)) q hq
  obtain ⟨eta,heta,V,hV,hrect,hKV,hVS,hVP,hcut⟩ := actual_extension_domain E P S hrectS
  have hform : ∀ q,S q=unitSource theta0 P.epsilon q :=
    scaled_chart_formula D P.epsilon P.positive.ne'
  have hbase : ∀ q∈V,physicalBaseline E P.epsilon q=cap (S q) := by
    intro q hq
    rw [hform q]
    exact P.baseline_formula q (hVP hq)
  have hdisk : ∀ q∈V,S q∈closedBall (0 : ℂ) 1 ↔ 0≤q.2 := by
    intro q hq
    exact scaled_chart_disk D P.epsilon P.positive q (hVS hq)
  have hboundary : ∀ q∈V,S q∈sphere (0 : ℂ) 1 ↔ q.2=0 := by
    intro q hq
    exact scaled_chart_boundary D P.epsilon P.positive q (hVS hq)
  refine ⟨{
    D := D
    commonBound := b
    common_pos := hb
    common_quarter := hbquarter
    uniform_source_fit := hfitall
    P := P
    sourceChart := S
    source_formula := hform
    source_domain := scaled_chart_source D P.epsilon P.positive.ne'
    source_target := scaled_chart_target D P.epsilon P.positive.ne'
    inverse_formula := scaled_chart_inverse D P.epsilon P.positive.ne'
    eta := eta
    eta_pos := heta
    V := V
    open_V := hV
    rectangle_in := hrect
    support_in := hKV
    V_source := hVS
    V_physical := hVP
    cut_fit := hcut
    cut_values_U := fun q hq=>E.source_values _ (hcut q hq)
    baseline := hbase
    source_disk_iff := hdisk
    source_boundary_iff := hboundary
    capNew := pastedCap E P.epsilon eta m S V
    paste_formula := fun _=>rfl
    smooth := paste_smooth E m S hc heta hV hVS hKV hbase hcut
    immersion := paste_disk_rank E P S himm heta hV hVS hKV hVP hbase hdisk
    attaching_circle := paste_attaching_circle E m S hVS hbase hboundary
    rectangle_formula := paste_entire_rectangle E m S heta hVS hrect hform
    footprint_compact := footprint_compact_actual S hVS hKV
    footprint_inside := image_mono hKV
    outside_value := paste_old E m S heta hVS hbase
    outside_germ := paste_outside_germ E m S heta hVS hKV hbase
    changed_in_U := paste_changed_in_U E m S hVS hcut
    plateau_germ := paste_plateau_germ E m S heta hV hVS },rfl,rfl,hPeps⟩
end Poincare4D.ActualUnitUniformIntegerInsertion
#print axioms Poincare4D.ActualUnitUniformIntegerInsertion.unitUniformInsertion_of_physical
