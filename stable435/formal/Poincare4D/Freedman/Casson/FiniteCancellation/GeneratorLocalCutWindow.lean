import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorLocalCutBoundary

/-! A whole open angular chart controlling the actual kept annulus's
planar frontier, rather than only a compact injection into the plane. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorLocalCutWindow
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicLocal GeneratorCompressionDisk GeneratorCompression GeneratorAnnulusCut GeneratorLocalCutBoundary
variable {r : ℝ}
abbrev Window := ℝ × BoundaryPhaseCoordinates.AngleWindow

def phaseShear (negative : Bool) (r : ℝ) : (ℝ×Circle) ≃ₜ (ℝ×Circle) where
  toFun p := (p.1,Circle.exp (Real.pi-sectionAngle negative r p.1)*p.2)
  invFun p := (p.1,Circle.exp (sectionAngle negative r p.1-Real.pi)*p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    change Circle.exp (sectionAngle negative r p.1-Real.pi)*(Circle.exp (Real.pi-sectionAngle negative r p.1)*p.2)=p.2
    rw [←mul_assoc,←Circle.exp_add,show sectionAngle negative r p.1-Real.pi+(Real.pi-sectionAngle negative r p.1)=0 by ring]
    simp
  right_inv p := by
    apply Prod.ext
    · rfl
    change Circle.exp (Real.pi-sectionAngle negative r p.1)*(Circle.exp (sectionAngle negative r p.1-Real.pi)*p.2)=p.2
    rw [←mul_assoc,←Circle.exp_add,show Real.pi-sectionAngle negative r p.1+(sectionAngle negative r p.1-Real.pi)=0 by ring]
    simp
  continuous_toFun := continuous_fst.prodMk ((Circle.exp.continuous.comp
    (continuous_const.sub ((continuous_sectionAngle negative r).comp continuous_fst))).mul continuous_snd)
  continuous_invFun := continuous_fst.prodMk ((Circle.exp.continuous.comp
    (((continuous_sectionAngle negative r).comp continuous_fst).sub continuous_const)).mul continuous_snd)

def wrapMap (negative : Bool) (r : ℝ) (p : Window) : ℝ×Circle :=
  (phaseShear negative r).symm (p.1,Circle.exp p.2)

theorem isOpenEmbedding_wrapMap (negative : Bool) (r : ℝ) : IsOpenEmbedding (wrapMap negative r) := by
  have he : IsOpenEmbedding (fun t : BoundaryPhaseCoordinates.AngleWindow =>Circle.exp (t:ℝ)) := by
    have h := BoundaryPhaseCoordinates.phaseCircleHomeomorph.isOpenEmbedding.comp
      (BoundaryPhaseCoordinates.isOpenEmbedding_phaseWindow 0)
    change IsOpenEmbedding (fun t : BoundaryPhaseCoordinates.AngleWindow=>Circle.exp (0+(t:ℝ))) at h
    simpa only [zero_add] using h
  exact (phaseShear negative r).symm.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap he)

def angleInclusion (p : Window) : ℝ×ℝ := (p.1,p.2)

theorem isOpenEmbedding_angleInclusion : IsOpenEmbedding angleInclusion :=
  IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal

def coordinates (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative) :
    C(LocalKept negative hr,Window) where
  toFun p := ((cutCoordinates negative hr0 hr p).1,
    ⟨(cutCoordinates negative hr0 hr p).2,cutCoordinates_snd_mem negative hr0 hr p⟩)
  continuous_toFun := (continuous_fst.comp (cutCoordinates negative hr0 hr).continuous).prodMk
    ((continuous_snd.comp (cutCoordinates negative hr0 hr).continuous).subtype_mk _)

def annulusEmbedding (p : Annulus) : ℝ×Circle := (p.1,p.2)

theorem isClosedEmbedding_annulusEmbedding : IsClosedEmbedding annulusEmbedding :=
  isClosed_Icc.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id

theorem wrapMap_coordinates (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (p : LocalKept negative hr) :
    wrapMap negative r (coordinates negative hr0 hr p)=annulusEmbedding p.val := by
  apply (phaseShear negative r).injective
  change (phaseShear negative r) ((phaseShear negative r).symm _)=_
  rw [(phaseShear negative r).apply_symm_apply]
  apply Prod.ext
  · rfl
  exact Circle.exp_arg _

def interiorWindow : Set Window := {q | q.1∈Ioo (-gap) gap}

theorem isOpen_interiorWindow : IsOpen interiorWindow := isOpen_Ioo.preimage continuous_fst

def fromWindow (negative : Bool) (r : ℝ) (q : interiorWindow) : Annulus :=
  (⟨q.val.1,⟨q.property.1.le,q.property.2.le⟩⟩,(wrapMap negative r q.val).2)

theorem continuous_fromWindow (negative : Bool) (r : ℝ) : Continuous (fromWindow negative r) :=
  ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp ((isOpenEmbedding_wrapMap negative r).continuous.comp continuous_subtype_val))

theorem annulusEmbedding_fromWindow (negative : Bool) (r : ℝ) (q : interiorWindow) :
    annulusEmbedding (fromWindow negative r q)=wrapMap negative r q.val := rfl

theorem isOpenEmbedding_fromWindow (negative : Bool) (r : ℝ) : IsOpenEmbedding (fromWindow negative r) := by
  have hf : IsOpenEmbedding (annulusEmbedding ∘ fromWindow negative r) :=
    (isOpenEmbedding_wrapMap negative r).comp isOpen_interiorWindow.isOpenEmbedding_subtypeVal
  refine ⟨(isClosedEmbedding_annulusEmbedding.isEmbedding.of_comp_iff).mp hf.isEmbedding,?_⟩
  have he : range (fromWindow negative r)=annulusEmbedding ⁻¹' range (annulusEmbedding ∘ fromWindow negative r) := by
    rw [range_comp,isClosedEmbedding_annulusEmbedding.injective.preimage_image]
  rw [he]
  exact hf.isOpen_range.preimage isClosedEmbedding_annulusEmbedding.continuous

theorem fromWindow_preimage_coordinates (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (q : interiorWindow) :
    q.val∈range (coordinates negative hr0 hr) ↔ fromWindow negative r q∈localKeptSet negative hr := by
  constructor
  · rintro ⟨p,hp⟩
    have he : fromWindow negative r q=p.val := by
      apply isClosedEmbedding_annulusEmbedding.injective
      rw [annulusEmbedding_fromWindow,←hp,wrapMap_coordinates]
    rw [he]
    exact p.property
  · intro hq
    let p : LocalKept negative hr := ⟨fromWindow negative r q,hq⟩
    refine ⟨p,?_⟩
    apply (isOpenEmbedding_wrapMap negative r).injective
    rw [wrapMap_coordinates]
    rfl

theorem planeMap_eq (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (p : LocalKept negative hr) :
    planeMap negative hr0 hr p=planeCoordinates (angleInclusion (coordinates negative hr0 hr p)) := rfl


theorem isClosedEmbedding_coordinates (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) : IsClosedEmbedding (coordinates negative hr0 hr) := by
  apply (coordinates negative hr0 hr).continuous.isClosedEmbedding
  intro p q he
  apply (isClosedEmbedding_planeMap negative hr0 hr).injective
  rw [planeMap_eq,planeMap_eq,he]

def windowPlaneMap : Window→Schoenflies.Plane := planeCoordinates ∘ angleInclusion

theorem isOpenEmbedding_windowPlaneMap : IsOpenEmbedding windowPlaneMap :=
  planeCoordinates.isOpenEmbedding.comp isOpenEmbedding_angleInclusion

theorem range_planeMap_eq (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) :
    range (planeMap negative hr0 hr)=windowPlaneMap '' range (coordinates negative hr0 hr) := by
  rw [←range_comp]
  rfl

theorem preimage_range_planeMap (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) :
    windowPlaneMap ⁻¹' range (planeMap negative hr0 hr)=range (coordinates negative hr0 hr) := by
  rw [range_planeMap_eq,isOpenEmbedding_windowPlaneMap.injective.preimage_image]

/-- No extra planar boundary components occur: every point of the whole
planar frontier is on one of the four previously computed actual arcs. -/
theorem frontier_planeMap_subset (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    frontier (range (planeMap negative hr0 hr)) ⊆ boundaryCurveSet negative hr0 hr hstrip := by
  intro y hy
  have hyD : y∈range (planeMap negative hr0 hr) :=
    (isClosedEmbedding_planeMap negative hr0 hr).isClosed_range.closure_eq ▸ frontier_subset_closure hy
  obtain ⟨p,rfl⟩ := hyD
  by_cases hs : (p.val.1:ℝ)∈Ioo (-gap) gap
  · have hq : coordinates negative hr0 hr p∈frontier (range (coordinates negative hr0 hr)) := by
      change coordinates negative hr0 hr p∈windowPlaneMap ⁻¹' frontier (range (planeMap negative hr0 hr)) at hy
      rwa [isOpenEmbedding_windowPlaneMap.isOpenMap.preimage_frontier_eq_frontier_preimage
        isOpenEmbedding_windowPlaneMap.continuous,preimage_range_planeMap] at hy
    let q : interiorWindow := ⟨coordinates negative hr0 hr p,hs⟩
    have hpre : Subtype.val ⁻¹' range (coordinates negative hr0 hr)=
        (fromWindow negative r) ⁻¹' localKeptSet negative hr := by
      ext z
      exact fromWindow_preimage_coordinates negative hr0 hr z
    have hqfront : q∈frontier ((fromWindow negative r) ⁻¹' localKeptSet negative hr) := by
      rw [←hpre,←isOpen_interiorWindow.isOpenEmbedding_subtypeVal.isOpenMap.preimage_frontier_eq_frontier_preimage
        continuous_subtype_val]
      exact hq
    have hfrom : fromWindow negative r q∈frontier (localKeptSet negative hr) := by
      change q∈(fromWindow negative r) ⁻¹' frontier (localKeptSet negative hr)
      rw [(isOpenEmbedding_fromWindow negative r).isOpenMap.preimage_frontier_eq_frontier_preimage
        (continuous_fromWindow negative r)]
      exact hqfront
    have he : fromWindow negative r q=p.val := by
      apply isClosedEmbedding_annulusEmbedding.injective
      rw [annulusEmbedding_fromWindow]
      exact wrapMap_coordinates negative hr0 hr p
    rw [he] at hfrom
    rcases frontier_localKept_subset_seams negative hr0 hr hstrip hfrom with ⟨t,ht⟩|⟨t,ht⟩
    · left
      refine ⟨t,?_⟩
      change planeMap negative hr0 hr (localSeam negative hr0 hr false t)=planeMap negative hr0 hr p
      exact congrArg (planeMap negative hr0 hr) (Subtype.ext ht)
    · right
      left
      right
      refine ⟨t,?_⟩
      change planeMap negative hr0 hr (localSeam negative hr0 hr true t)=planeMap negative hr0 hr p
      exact congrArg (planeMap negative hr0 hr) (Subtype.ext ht)
  · have hedge : (p.val.1:ℝ)= -gap ∨ (p.val.1:ℝ)=gap := by
      have hb := p.val.1.property
      by_cases hl : (p.val.1:ℝ)= -gap
      · exact Or.inl hl
      · right
        have hlt : -gap<(p.val.1:ℝ) := lt_of_le_of_ne hb.1 (Ne.symm hl)
        exact le_antisymm hb.2 (le_of_not_gt (fun h=>hs ⟨hlt,h⟩))
    rcases hedge with hedge|hedge
    · have hσ : p.val.1=portSigma true := Subtype.ext hedge
      obtain ⟨t,ht⟩ := port_mem_range_localPortLong negative hr0 hr hstrip true p hσ
      right
      right
      exact ⟨t,congrArg (planeMap negative hr0 hr) ht⟩
    · have hσ : p.val.1=portSigma false := Subtype.ext hedge
      obtain ⟨t,ht⟩ := port_mem_range_localPortLong negative hr0 hr hstrip false p hσ
      right
      left
      left
      exact ⟨t,congrArg (planeMap negative hr0 hr) ht⟩

end Poincare4D.CoreFramedTubeBridge.GeneratorLocalCutWindow
