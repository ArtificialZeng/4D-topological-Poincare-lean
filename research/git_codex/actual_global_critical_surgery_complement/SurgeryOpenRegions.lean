import OriginalOuterCollarConsumer
import CanonicalOpenComplements

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualGlobalCriticalSurgeryComplement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualRadialExteriorPatch ActualCriticalComplementInverse ActualSmoothMorseNormalProducts
open ActualRadialOuterCollarAgreement ActualCriticalSmoothComplementTransport
open ProperCobordism NativeComparisonTransport CountableMorseSupplier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ : ℝ}
  (Dq : MorseChart 5 2 two_le_five c fiveModel g)

/-- The original local incoming complement, cut off strictly inside the outer shell. -/
def incomingLocal : Set (AttachingLevel Dq) :=
  {x | x∈incomingActualRegion Dq (ρ/2) ∧
    morseNorm 5 (Dq.χ.symm x.val)<outerShellRadius Dq ρ}

/-- The local outgoing complement has the genuine asymmetric cutoff
`(rho/2)^2+h/2` in its negative coordinates. -/
def outgoingLocal : Set (BeltLevel Dq) :=
  {x | x∈outgoingActualRegion Dq (ρ/2) ∧
    morseNorm 5 (Dq.χ.symm x.val)<outerShellRadius Dq ρ}

theorem incomingLocal_eq : incomingLocal Dq (ρ:=ρ) =
    {x : AttachingLevel Dq | x.val∈Dq.χ.target ∧
      (ρ/2)^2<‖posPart two_le_five (Dq.χ.symm x.val)‖^2 ∧
      morseNorm 5 (Dq.χ.symm x.val)^2<(chartComplementRadius Dq)^2 ∧
      morseNorm 5 (Dq.χ.symm x.val)<outerShellRadius Dq ρ} := by
  ext x
  simp only [incomingLocal,incomingActualRegion_eq,mem_ofPred_eq]
  tauto

theorem outgoingLocal_eq : outgoingLocal Dq (ρ:=ρ) =
    {x : BeltLevel Dq | x.val∈Dq.χ.target ∧
      (ρ/2)^2+handleHeight Dq/2<‖negPart two_le_five (Dq.χ.symm x.val)‖^2 ∧
      morseNorm 5 (Dq.χ.symm x.val)^2<(chartComplementRadius Dq)^2 ∧
      morseNorm 5 (Dq.χ.symm x.val)<outerShellRadius Dq ρ} := by
  ext x
  simp only [outgoingLocal,outgoingActualRegion_eq,mem_ofPred_eq]
  tauto

theorem isOpen_incomingLocal : IsOpen (incomingLocal Dq (ρ:=ρ)) := by
  have hc : ContinuousOn (fun x : AttachingLevel Dq => Dq.χ.symm x.val)
      (incomingActualRegion Dq (ρ/2)) :=
    Dq.χ.symm.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hx=>hx.1)
  have hn : Continuous (morseNorm 5) := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  exact hc.isOpen_inter_preimage (isOpen_incomingActualRegion Dq (ρ/2))
    (isOpen_lt hn continuous_const)

theorem isOpen_outgoingLocal : IsOpen (outgoingLocal Dq (ρ:=ρ)) := by
  have hc : ContinuousOn (fun x : BeltLevel Dq => Dq.χ.symm x.val)
      (outgoingActualRegion Dq (ρ/2)) :=
    Dq.χ.symm.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hx=>hx.1)
  have hn : Continuous (morseNorm 5) := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  exact hc.isOpen_inter_preimage (isOpen_outgoingActualRegion Dq (ρ/2))
    (isOpen_lt hn continuous_const)

theorem localComplement_norm (η : ℝ) (x : incomingActualRegion Dq η) :
    morseNorm 5 (Dq.χ.symm (actualMorseComplementHomeomorph Dq η x).val.val)=
      morseNorm 5 (Dq.χ.symm x.val.val) := by
  have hs := actualMorseComplement_morseNorm_sq Dq η x
  nlinarith [show 0≤morseNorm 5 (Dq.χ.symm (actualMorseComplementHomeomorph Dq η x).val.val)
    from norm_nonneg _,show 0≤morseNorm 5 (Dq.χ.symm x.val.val) from norm_nonneg _]

/-- Restriction of the actual SAME-chart homeomorphism. Both directions
land in the stated outer cutoffs by the proved exact norm law. -/
def localComplementHomeomorph : incomingLocal Dq (ρ:=ρ) ≃ₜ outgoingLocal Dq (ρ:=ρ) where
  toFun x := ⟨(actualMorseComplementHomeomorph Dq (ρ/2) ⟨x.val,x.property.1⟩).val,
    (actualMorseComplementHomeomorph Dq (ρ/2) ⟨x.val,x.property.1⟩).property,
    by rw [localComplement_norm]; exact x.property.2⟩
  invFun y := ⟨((actualMorseComplementHomeomorph Dq (ρ/2)).symm ⟨y.val,y.property.1⟩).val,
    ((actualMorseComplementHomeomorph Dq (ρ/2)).symm ⟨y.val,y.property.1⟩).property,by
      have hn := localComplement_norm Dq (ρ/2)
        ((actualMorseComplementHomeomorph Dq (ρ/2)).symm ⟨y.val,y.property.1⟩)
      rw [Homeomorph.apply_symm_apply] at hn
      rw [←hn]
      exact y.property.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : incomingActualRegion Dq (ρ/2)=>z.val.val)
      ((actualMorseComplementHomeomorph Dq (ρ/2)).symm_apply_apply
      ⟨x.val,x.property.1⟩)
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : outgoingActualRegion Dq (ρ/2)=>z.val.val)
      ((actualMorseComplementHomeomorph Dq (ρ/2)).apply_symm_apply
      ⟨y.val,y.property.1⟩)
  continuous_toFun := (continuous_subtype_val.comp
    ((actualMorseComplementHomeomorph Dq (ρ/2)).continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp
    ((actualMorseComplementHomeomorph Dq (ρ/2)).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _

@[simp] theorem localComplementHomeomorph_apply_val (x : incomingLocal Dq (ρ:=ρ)) :
    (localComplementHomeomorph Dq x).val.val=
      (actualMorseComplementHomeomorph Dq (ρ/2) ⟨x.val,x.property.1⟩).val.val := rfl

@[simp] theorem localComplementHomeomorph_symm_apply_val (y : outgoingLocal Dq (ρ:=ρ)) :
    ((localComplementHomeomorph Dq).symm y).val.val=
      ((actualMorseComplementHomeomorph Dq (ρ/2)).symm ⟨y.val,y.property.1⟩).val.val := rfl

/-- The genuine global branch domains: complements of the SAME CLOSED rb ball. -/
def incomingExterior : Set (AttachingLevel Dq) :=
  {x | x.val∉closedChartBall Dq (barrierRadius Dq ρ)}

def outgoingExterior : Set (BeltLevel Dq) :=
  {x | x.val∉closedChartBall Dq (barrierRadius Dq ρ)}

variable {Dq} (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
include hρ hρr

theorem isOpen_incomingExterior [T2Space P] : IsOpen (incomingExterior Dq (ρ:=ρ)) :=
  ((closedChartBall_closed Dq (barrierRadius_lt_chart_radii Dq hρ hρr).1.le).isOpen_compl.preimage
    continuous_subtype_val)

theorem isOpen_outgoingExterior [T2Space P] : IsOpen (outgoingExterior Dq (ρ:=ρ)) :=
  ((closedChartBall_closed Dq (barrierRadius_lt_chart_radii Dq hρ hρr).1.le).isOpen_compl.preimage
    continuous_subtype_val)

theorem exterior_iff_radius {x : CappedCylinder (U:Set P)} (hx : x∈Dq.χ.target) :
    x∉closedChartBall Dq (barrierRadius Dq ρ) ↔
      barrierRadius Dq ρ<morseNorm 5 (Dq.χ.symm x) := by
  rw [closedChartBall_eq_inverse Dq (barrierRadius_lt_chart_radii Dq hρ hρr).1.le]
  simp only [mem_ofPred_eq,hx,true_and,not_le]

theorem incoming_overlap_eq :
    incomingExterior Dq (ρ:=ρ) ∩ incomingLocal Dq (ρ:=ρ)=incomingOuterCollar Dq ρ := by
  ext x
  constructor
  · rintro ⟨he,hl⟩
    exact ⟨Dq.χ.symm x.val,⟨(exterior_iff_radius hρ hρr hl.1.1).mp he,hl.2⟩,
      Dq.χ.right_inv hl.1.1⟩
  · intro hx
    have hn := outerMatchingCollar_norm_bounds hρ hρr x.val hx
    have hm := outerCollarIncoming_mem_complement hρ hρr x hx
    exact ⟨(exterior_iff_radius hρ hρr hm.1).mpr hn.1,hm,hn.2⟩

theorem localComplement_exterior_iff (x : incomingLocal Dq (ρ:=ρ)) :
    (localComplementHomeomorph Dq x).val∈outgoingExterior Dq (ρ:=ρ) ↔
      x.val∈incomingExterior Dq (ρ:=ρ) := by
  rw [show (localComplementHomeomorph Dq x).val∈outgoingExterior Dq (ρ:=ρ) ↔
      barrierRadius Dq ρ<morseNorm 5 (Dq.χ.symm (localComplementHomeomorph Dq x).val.val)
    from exterior_iff_radius hρ hρr (localComplementHomeomorph Dq x).property.1.1]
  rw [localComplementHomeomorph_apply_val,localComplement_norm]
  exact (exterior_iff_radius hρ hρr x.property.1.1).symm

/-- The SAME outgoing collar satisfies the transformed negative cutoff. -/
theorem outerCollarOutgoing_mem_complement (y : BeltLevel Dq)
    (hy : y.val∈outerMatchingCollar Dq ρ) : y∈outgoingActualRegion Dq (ρ/2) := by
  obtain ⟨z,hz,hzy⟩ := hy
  have hr := (outerShellRadius_lt_chartRadii Dq hρ hρr).1
  have hs : z∈Dq.χ.source := Dq.closedBall_subset_source z (hz.2.le.trans hr.le)
  have hi : Dq.χ.symm y.val=z := by rw [←hzy,Dq.χ.left_inv hs]
  have hf := Dq.normalForm_on z (hz.2.le.trans hr.le)
  rw [morseNormalForm_split,hzy,y.property,←handleHeight_eq_radius_sq Dq] at hf
  have hn := morseNorm_sq_eq_negPart_add_posPart two_le_five z
  have ho := shellRadii_order Dq hρ hρr
  have hlow : (barrierRadius Dq ρ)^2<morseNorm 5 z^2 := by
    nlinarith [hz.1,barrierRadius_pos Dq ρ,show 0≤morseNorm 5 z from norm_nonneg _]
  have hhigh : morseNorm 5 z^2<(chartComplementRadius Dq)^2 := by
    nlinarith [hz.2,ho.2.2.2,outerShellRadius_pos Dq ρ,chartComplementRadius_pos Dq,
      show 0≤morseNorm 5 z from norm_nonneg _]
  rw [outgoingActualRegion_eq]
  refine ⟨?_,?_,?_⟩
  · rw [←hzy]
    exact Dq.χ.map_source hs
  · rw [hi]
    nlinarith [sq_pos_of_pos hρ,barrierRadius_sq Dq ρ]
  · rw [hi]
    exact hhigh

theorem outgoing_overlap_eq :
    outgoingExterior Dq (ρ:=ρ) ∩ outgoingLocal Dq (ρ:=ρ)=outgoingOuterCollar Dq ρ := by
  ext y
  constructor
  · rintro ⟨he,hl⟩
    exact ⟨Dq.χ.symm y.val,⟨(exterior_iff_radius hρ hρr hl.1.1).mp he,hl.2⟩,
      Dq.χ.right_inv hl.1.1⟩
  · intro hy
    have hn := outerMatchingCollar_norm_bounds hρ hρr y.val hy
    have hm := outerCollarOutgoing_mem_complement hρ hρr y hy
    exact ⟨(exterior_iff_radius hρ hρr hm.1).mpr hn.1,hm,hn.2⟩

omit hρ hρr in
def incomingUnion : Set (AttachingLevel Dq) := incomingExterior Dq (ρ:=ρ) ∪ incomingLocal Dq (ρ:=ρ)

omit hρ hρr in
def outgoingUnion : Set (BeltLevel Dq) := outgoingExterior Dq (ρ:=ρ) ∪ outgoingLocal Dq (ρ:=ρ)

theorem isOpen_incomingUnion [T2Space P] : IsOpen (incomingUnion (Dq:=Dq) (ρ:=ρ)) :=
  (isOpen_incomingExterior hρ hρr).union (isOpen_incomingLocal Dq)

theorem isOpen_outgoingUnion [T2Space P] : IsOpen (outgoingUnion (Dq:=Dq) (ρ:=ρ)) :=
  (isOpen_outgoingExterior hρ hρr).union (isOpen_outgoingLocal Dq)

end Poincare4D.ActualGlobalCriticalSurgeryComplement
