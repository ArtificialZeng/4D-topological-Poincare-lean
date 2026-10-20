import SurgeryOpenRegions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualLiteralCriticalTubeComplements
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualSmoothMorseNormalProducts ActualGlobalCriticalSurgeryComplement
open ProperCobordism NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ : ℝ}
  (Dq : MorseChart 5 2 two_le_five c fiveModel g)

/-- Literal closed normal-subdisk image of the ORIGINAL attaching tube map. -/
def closedAttachingTubeImage (s : ℝ) : Set (AttachingLevel Dq) :=
  attachingTubeMap Dq '' {w : AttachingTubeDomain Dq | ‖w.1.val‖≤ s}

/-- Literal closed normal-subdisk image of the ORIGINAL belt tube map. -/
def closedBeltTubeImage (s : ℝ) : Set (BeltLevel Dq) :=
  beltTubeMap Dq '' {w : BeltTubeDomain Dq | ‖w.1.val‖≤ s}

/-- The actual upper normal radius forced by the asymmetric endpoint levels. -/
def outgoingTubeRadius (ρ : ℝ) : ℝ := Real.sqrt ((ρ/2)^2+handleHeight Dq/2)

theorem outgoingTubeRadius_sq : (outgoingTubeRadius Dq ρ)^2=(ρ/2)^2+handleHeight Dq/2 :=
  Real.sq_sqrt (by positivity [attachingHeight_pos Dq])

theorem outgoingTubeRadius_pos : 0<outgoingTubeRadius Dq ρ :=
  Real.sqrt_pos.mpr (by positivity [attachingHeight_pos Dq])

theorem attachingTubeMap_pos (w : AttachingTubeDomain Dq) :
    posPart two_le_five (Dq.χ.symm (attachingTubeMap Dq w).val)=w.1.val := by
  change posPart two_le_five (Dq.χ.symm (Dq.χ
    (attachingModelPoint two_le_five (attachingNormalScale Dq) w.1.val w.2)))=w.1.val
  rw [Dq.χ.left_inv (attachingModelPoint_mem_source Dq w),attachingModelPoint_positive]

theorem beltTubeMap_neg (w : BeltTubeDomain Dq) :
    negPart two_le_five (Dq.χ.symm (beltTubeMap Dq w).val)=w.1.val := by
  change negPart two_le_five (Dq.χ.symm (Dq.χ
    (beltModelPoint two_le_five (handleRadius Dq) w.1.val w.2)))=w.1.val
  rw [Dq.χ.left_inv (beltModelPoint_mem_source Dq w),beltModelPoint_negative]

theorem attachingTubeMap_norm_sq (w : AttachingTubeDomain Dq) :
    morseNorm 5 (Dq.χ.symm (attachingTubeMap Dq w).val)^2=
      2*handleHeight Dq+2*‖w.1.val‖^2 := by
  change morseNorm 5 (Dq.χ.symm (Dq.χ
    (attachingModelPoint two_le_five (attachingNormalScale Dq) w.1.val w.2)))^2=_
  rw [Dq.χ.left_inv (attachingModelPoint_mem_source Dq w),
    attachingModelPoint_norm_sq,attachingNormalScale_sq]

theorem beltTubeMap_norm_sq (w : BeltTubeDomain Dq) :
    morseNorm 5 (Dq.χ.symm (beltTubeMap Dq w).val)^2=
      handleHeight Dq+2*‖w.1.val‖^2 := by
  change morseNorm 5 (Dq.χ.symm (Dq.χ
    (beltModelPoint two_le_five (handleRadius Dq) w.1.val w.2)))^2=_
  rw [Dq.χ.left_inv (beltModelPoint_mem_source Dq w),beltModelPoint_norm_sq,
    handleHeight_eq_radius_sq]

/-- Exact image identification using the original tube inverse, including
the original tube's genuine total-norm and chart-target restrictions. -/
theorem closedAttachingTubeImage_eq (s : ℝ) : closedAttachingTubeImage Dq s=
    {x : AttachingLevel Dq | x∈attachingTubeSet Dq ∧
      ‖posPart two_le_five (Dq.χ.symm x.val)‖≤ s} := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨attachingTubeMap_mem Dq w,by rw [attachingTubeMap_pos];exact hw⟩
  · rintro ⟨ht,hn⟩
    let z : attachingTubeSet Dq := ⟨x,ht⟩
    refine ⟨attachingTubeInverse Dq z,hn,?_⟩
    exact congrArg (fun z : attachingTubeSet Dq=>z.val) (attachingTube_right_inv Dq z)

theorem closedBeltTubeImage_eq (s : ℝ) : closedBeltTubeImage Dq s=
    {x : BeltLevel Dq | x∈beltTubeSet Dq ∧
      ‖negPart two_le_five (Dq.χ.symm x.val)‖≤ s} := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨beltTubeMap_mem Dq w,by rw [beltTubeMap_neg];exact hw⟩
  · rintro ⟨ht,hn⟩
    let z : beltTubeSet Dq := ⟨x,ht⟩
    refine ⟨beltTubeInverse Dq z,hn,?_⟩
    exact congrArg (fun z : beltTubeSet Dq=>z.val) (beltTube_right_inv Dq z)

/-- Literal complements in the ENTIRE original lower and upper levels. -/
def incomingTubeComplement : Set (AttachingLevel Dq) := (closedAttachingTubeImage Dq (ρ/2))ᶜ

def outgoingTubeComplement : Set (BeltLevel Dq) :=
  (closedBeltTubeImage Dq (outgoingTubeRadius Dq ρ))ᶜ

variable {Dq} (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
include hρ hρr

theorem outgoingTubeRadius_lt_handleRadius : outgoingTubeRadius Dq ρ<handleRadius Dq := by
  have hρsq : ρ^2<(handleRadius Dq)^2 := by nlinarith [beltNormalRadius_pos Dq]
  nlinarith [outgoingTubeRadius_sq Dq (ρ:=ρ),outgoingTubeRadius_pos Dq (ρ:=ρ),
    handleHeight_eq_radius_sq Dq,beltNormalRadius_pos Dq]

theorem closedAttachingTubeImage_subset_barrier (x : AttachingLevel Dq)
    (hx : x∈closedAttachingTubeImage Dq (ρ/2)) :
    x.val∈closedChartBall Dq (barrierRadius Dq ρ) := by
  obtain ⟨w,hw,rfl⟩ := hx
  change ‖w.1.val‖≤ρ/2 at hw
  have hs := attachingTubeMap_norm_sq Dq w
  have hwsq : ‖w.1.val‖^2≤(ρ/2)^2 := by nlinarith [show 0≤‖w.1.val‖ from norm_nonneg _]
  have hr : morseNorm 5 (Dq.χ.symm (attachingTubeMap Dq w).val)≤barrierRadius Dq ρ := by
    nlinarith [barrierRadius_sq Dq ρ,barrierRadius_pos Dq ρ,
      show 0≤morseNorm 5 (Dq.χ.symm (attachingTubeMap Dq w).val) from norm_nonneg _]
  rw [closedChartBall_eq_inverse Dq (barrierRadius_lt_chart_radii Dq hρ hρr).1.le]
  exact ⟨(attachingTubeMap_mem Dq w).1,hr⟩

theorem closedBeltTubeImage_subset_barrier (y : BeltLevel Dq)
    (hy : y∈closedBeltTubeImage Dq (outgoingTubeRadius Dq ρ)) :
    y.val∈closedChartBall Dq (barrierRadius Dq ρ) := by
  obtain ⟨w,hw,rfl⟩ := hy
  change ‖w.1.val‖≤outgoingTubeRadius Dq ρ at hw
  have hs := beltTubeMap_norm_sq Dq w
  have hwsq : ‖w.1.val‖^2≤(outgoingTubeRadius Dq ρ)^2 := by
    nlinarith [show 0≤‖w.1.val‖ from norm_nonneg _]
  have hr : morseNorm 5 (Dq.χ.symm (beltTubeMap Dq w).val)≤barrierRadius Dq ρ := by
    nlinarith [barrierRadius_sq Dq ρ,barrierRadius_pos Dq ρ,
      outgoingTubeRadius_sq Dq (ρ:=ρ),
      show 0≤morseNorm 5 (Dq.χ.symm (beltTubeMap Dq w).val) from norm_nonneg _]
  rw [closedChartBall_eq_inverse Dq (barrierRadius_lt_chart_radii Dq hρ hρr).1.le]
  exact ⟨(beltTubeMap_mem Dq w).1,hr⟩

/-- Every original point not removed by the literal closed attaching tube
belongs to the proved exterior/local cover; no image equality is an input. -/
theorem incomingUnion_eq_tubeComplement :
    incomingUnion (Dq:=Dq) (ρ:=ρ)=incomingTubeComplement Dq (ρ:=ρ) := by
  ext x
  change (x∈incomingExterior Dq (ρ:=ρ) ∨ x∈incomingLocal Dq (ρ:=ρ)) ↔
    x∉closedAttachingTubeImage Dq (ρ/2)
  constructor
  · rintro (he|hl) ht
    · exact he (closedAttachingTubeImage_subset_barrier hρ hρr x ht)
    · rw [closedAttachingTubeImage_eq] at ht
      rw [incomingLocal_eq] at hl
      nlinarith [hl.2.1,ht.2,norm_nonneg (posPart two_le_five (Dq.χ.symm x.val))]
  · intro hn
    by_cases he : x∈incomingExterior Dq (ρ:=ρ)
    · exact Or.inl he
    · have hb : x.val∈closedChartBall Dq (barrierRadius Dq ρ) := by
        simpa only [incomingExterior,mem_ofPred_eq,not_not] using he
      have hi := (closedChartBall_eq_inverse Dq
        (barrierRadius_lt_chart_radii Dq hρ hρr).1.le ▸ hb)
      have ho : morseNorm 5 (Dq.χ.symm x.val)<outerShellRadius Dq ρ :=
        hi.2.trans_lt (shellRadii_order Dq hρ hρr).2.2.1
      have hL : morseNorm 5 (Dq.χ.symm x.val)<chartComplementRadius Dq :=
        ho.trans (shellRadii_order Dq hρ hρr).2.2.2
      have hcut : ρ/2<‖posPart two_le_five (Dq.χ.symm x.val)‖ := by
        by_contra hc
        have hle := le_of_not_gt hc
        apply hn
        rw [closedAttachingTubeImage_eq]
        exact ⟨⟨hi.1,hL,hle.trans_lt ((half_lt_self hρ).trans hρr)⟩,hle⟩
      refine Or.inr ?_
      rw [incomingLocal_eq]
      exact ⟨hi.1,by nlinarith [hρ,norm_nonneg (posPart two_le_five (Dq.χ.symm x.val))],
        by nlinarith [show 0≤morseNorm 5 (Dq.χ.symm x.val) from norm_nonneg _,chartComplementRadius_pos Dq],ho⟩

/-- The outgoing equality uses the derived beta, not a symmetric cutoff. -/
theorem outgoingUnion_eq_tubeComplement :
    outgoingUnion (Dq:=Dq) (ρ:=ρ)=outgoingTubeComplement Dq (ρ:=ρ) := by
  ext y
  change (y∈outgoingExterior Dq (ρ:=ρ) ∨ y∈outgoingLocal Dq (ρ:=ρ)) ↔
    y∉closedBeltTubeImage Dq (outgoingTubeRadius Dq ρ)
  constructor
  · rintro (he|hl) ht
    · exact he (closedBeltTubeImage_subset_barrier hρ hρr y ht)
    · rw [closedBeltTubeImage_eq] at ht
      rw [outgoingLocal_eq] at hl
      nlinarith [hl.2.1,ht.2,outgoingTubeRadius_sq Dq (ρ:=ρ),
        outgoingTubeRadius_pos Dq (ρ:=ρ),norm_nonneg (negPart two_le_five (Dq.χ.symm y.val))]
  · intro hn
    by_cases he : y∈outgoingExterior Dq (ρ:=ρ)
    · exact Or.inl he
    · have hb : y.val∈closedChartBall Dq (barrierRadius Dq ρ) := by
        simpa only [outgoingExterior,mem_ofPred_eq,not_not] using he
      have hi := (closedChartBall_eq_inverse Dq
        (barrierRadius_lt_chart_radii Dq hρ hρr).1.le ▸ hb)
      have ho : morseNorm 5 (Dq.χ.symm y.val)<outerShellRadius Dq ρ :=
        hi.2.trans_lt (shellRadii_order Dq hρ hρr).2.2.1
      have hL : morseNorm 5 (Dq.χ.symm y.val)<chartComplementRadius Dq :=
        ho.trans (shellRadii_order Dq hρ hρr).2.2.2
      have hcut : outgoingTubeRadius Dq ρ<‖negPart two_le_five (Dq.χ.symm y.val)‖ := by
        by_contra hc
        have hle := le_of_not_gt hc
        apply hn
        rw [closedBeltTubeImage_eq]
        exact ⟨⟨hi.1,hL,hle.trans_lt (outgoingTubeRadius_lt_handleRadius hρ hρr)⟩,hle⟩
      refine Or.inr ?_
      rw [outgoingLocal_eq]
      exact ⟨hi.1,by nlinarith [outgoingTubeRadius_sq Dq (ρ:=ρ),
          outgoingTubeRadius_pos Dq (ρ:=ρ),norm_nonneg (negPart two_le_five (Dq.χ.symm y.val))],
        by nlinarith [show 0≤morseNorm 5 (Dq.χ.symm y.val) from norm_nonneg _,chartComplementRadius_pos Dq],ho⟩

theorem isClosed_closedAttachingTubeImage [T2Space P] :
    IsClosed (closedAttachingTubeImage Dq (ρ/2)) := by
  have hc := (isOpen_incomingUnion hρ hρr).isClosed_compl
  rw [incomingUnion_eq_tubeComplement hρ hρr] at hc
  simpa only [incomingTubeComplement,compl_compl] using hc

theorem isClosed_closedBeltTubeImage [T2Space P] :
    IsClosed (closedBeltTubeImage Dq (outgoingTubeRadius Dq ρ)) := by
  have hc := (isOpen_outgoingUnion hρ hρr).isClosed_compl
  rw [outgoingUnion_eq_tubeComplement hρ hρr] at hc
  simpa only [outgoingTubeComplement,compl_compl] using hc

end Poincare4D.ActualLiteralCriticalTubeComplements
