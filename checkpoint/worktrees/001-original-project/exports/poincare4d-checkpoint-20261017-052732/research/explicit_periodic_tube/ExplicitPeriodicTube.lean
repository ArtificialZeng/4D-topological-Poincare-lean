import Poincare4D.BoundaryPeriodicTube

/-! A genuine small tube whose entire transverse coordinate formula is retained.
Only its radius is chosen: its map is literally the actual periodic family at
(Re w, Im w). No preferred-framing integer or zero-framing comparison is asserted. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ExplicitPeriodicTube
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicFamily
open BoundaryPeriodicDiskRestriction

theorem re_mem_width {δ : ℝ} (hδw : δ < width) (w : closedBall (0:Plane) δ) :
    (w:Plane).re ∈ Ioo (-width) width :=
  abs_lt.mp ((Complex.abs_re_le_norm (w:Plane)).trans_lt
    ((mem_closedBall_zero_iff.mp w.property).trans_lt hδw))

def transverseCoordinates {δ : ℝ} (hδw : δ < width) :
    closedBall (0:Plane) δ → Transverse :=
  fun w => (⟨(w:Plane).re,re_mem_width hδw w⟩,(w:Plane).im)

theorem transverseCoordinates_re {δ : ℝ} (hδw : δ < width)
    (w : closedBall (0:Plane) δ) :
    ((transverseCoordinates hδw w).1:ℝ)=(w:Plane).re := rfl

theorem transverseCoordinates_im {δ : ℝ} (hδw : δ < width)
    (w : closedBall (0:Plane) δ) :
    (transverseCoordinates hδw w).2=(w:Plane).im := rfl

theorem continuous_transverseCoordinates {δ : ℝ} (hδw : δ < width) :
    Continuous (transverseCoordinates hδw) :=
  ((Complex.continuous_re.comp continuous_subtype_val).subtype_mk _).prodMk
    (Complex.continuous_im.comp continuous_subtype_val)

theorem planeCoordinates_transverseCoordinates {δ : ℝ} (hδw : δ < width)
    (w : closedBall (0:Plane) δ) :
    planeCoordinates (transverseCoordinates hδw w)=(w:Plane) :=
  Complex.equivRealProdCLM.symm_apply_apply (w:Plane)

theorem injective_transverseCoordinates {δ : ℝ} (hδw : δ < width) :
    Injective (transverseCoordinates hδw) := by
  intro x y h
  apply Subtype.ext
  exact (planeCoordinates_transverseCoordinates hδw x).symm.trans
    ((congrArg planeCoordinates h).trans (planeCoordinates_transverseCoordinates hδw y))

def diskMap (negative : Bool) {δ : ℝ} (hδw : δ < width) :
    C(loopCircle × closedBall (0:Plane) δ,BoundarySpace negative) :=
  (periodicFamily negative).comp
    ⟨fun p => (p.1,transverseCoordinates hδw p.2),
      continuous_fst.prodMk ((continuous_transverseCoordinates hδw).comp continuous_snd)⟩

theorem diskMap_apply (negative : Bool) {δ : ℝ} (hδw : δ < width)
    (z : loopCircle) (w : closedBall (0:Plane) δ) :
    diskMap negative hδw (z,w)=periodicFamily negative
      (z,(⟨(w:Plane).re,re_mem_width hδw w⟩,(w:Plane).im)) := rfl

def diskInteriorMap (negative : Bool) {δ : ℝ} (hδw : δ < width) :
    loopCircle × ball (0:Plane) δ → BoundarySpace negative :=
  fun p => diskMap negative hδw (p.1,⟨p.2,ball_subset_closedBall p.2.2⟩)

/-- A small radius for this literal coordinate formula follows from the proved
uniform inverse neighborhood of the same actual periodic family. -/
theorem exists_radius (negative : Bool) :
    ∃δ : ℝ,0<δ ∧ ∃hδw : δ<width,
      IsClosedEmbedding (diskMap negative hδw) ∧
      IsOpenEmbedding (diskInteriorMap negative hδw) := by
  obtain ⟨V,hV,hzero,hF⟩ := CompactCoreTube.exists_uniform_openEmbedding
    (periodicFamily negative) zeroTransverse
    (BoundaryPeriodicCore.injective_coreCircle negative)
    (BoundaryPeriodicTube.core_mem_inverseLocus negative)
  let c : V → Plane := planeCoordinatesOn
  have hc : IsOpenEmbedding c := isOpenEmbedding_planeCoordinatesOn hV
  have h0 : (0:Plane)∈range c := ⟨⟨zeroTransverse,hzero⟩,planeCoordinates_zero⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hc.isOpen_range 0 h0
  let δ := min (ε/2) (width/2)
  have hδ : 0<δ := lt_min (half_pos hε) (half_pos width_pos)
  have hδw : δ<width :=
    (min_le_right _ _).trans_lt (half_lt_self width_pos)
  have hd : closedBall (0:Plane) δ⊆range c := by
    intro w hw
    apply hball
    exact (mem_closedBall.mp hw).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hmem (w : closedBall (0:Plane) δ) : transverseCoordinates hδw w∈V := by
    obtain ⟨q,hq⟩ := hd w.property
    have he : (q:Transverse)=transverseCoordinates hδw w :=
      isOpenEmbedding_planeCoordinates.injective
        (hq.trans (planeCoordinates_transverseCoordinates hδw w).symm)
    exact he ▸ q.property
  let d : closedBall (0:Plane) δ → V :=
    fun w => ⟨transverseCoordinates hδw w,hmem w⟩
  have hcd (w : closedBall (0:Plane) δ) : c (d w)=(w:Plane) :=
    planeCoordinates_transverseCoordinates hδw w
  refine ⟨δ,hδ,hδw,?_,?_⟩
  · apply (diskMap negative hδw).continuous.isClosedEmbedding
    intro p q hpq
    have he := hF.injective
      (a₁:=⟨(p.1,transverseCoordinates hδw p.2),mem_univ _,hmem p.2⟩)
      (a₂:=⟨(q.1,transverseCoordinates hδw q.2),mem_univ _,hmem q.2⟩) hpq
    have hh : (p.1,transverseCoordinates hδw p.2)=
        (q.1,transverseCoordinates hδw q.2) := congrArg Subtype.val he
    exact Prod.ext (congrArg (fun x : loopCircle × Transverse => x.1) hh)
      (injective_transverseCoordinates hδw
        (congrArg (fun x : loopCircle × Transverse => x.2) hh))
  · let d' : ball (0:Plane) δ → V :=
      fun w => d ⟨w,ball_subset_closedBall w.2⟩
    have hd' : IsOpenEmbedding d' := by
      apply hc.of_comp d'
      convert isOpen_ball.isOpenEmbedding_subtypeVal using 1
      funext w
      exact hcd ⟨w,ball_subset_closedBall w.2⟩
    let j : loopCircle × V → (univ ×ˢ V : Set (loopCircle × Transverse)) :=
      fun p => ⟨(p.1,(p.2:Transverse)),mem_univ _,p.2.2⟩
    have hj : IsOpenEmbedding j := by
      apply (isOpen_univ.prod hV).isOpenEmbedding_subtypeVal.of_comp j
      exact (Homeomorph.refl loopCircle).isOpenEmbedding.prodMap
        hV.isOpenEmbedding_subtypeVal
    exact hF.comp (hj.comp ((Homeomorph.refl loopCircle).isOpenEmbedding.prodMap hd'))

def radius (negative : Bool) : ℝ := (exists_radius negative).choose

theorem radius_pos (negative : Bool) : 0<radius negative :=
  (exists_radius negative).choose_spec.1

theorem radius_lt_width (negative : Bool) : radius negative<width :=
  (exists_radius negative).choose_spec.2.choose

abbrev SolidTorus (negative : Bool) := loopCircle × closedBall (0:Plane) (radius negative)

def tube (negative : Bool) : C(SolidTorus negative,BoundarySpace negative) :=
  diskMap negative (radius_lt_width negative)

theorem tube_apply (negative : Bool) (z : loopCircle)
    (w : closedBall (0:Plane) (radius negative)) :
    tube negative (z,w)=periodicFamily negative
      (z,(⟨(w:Plane).re,re_mem_width (radius_lt_width negative) w⟩,(w:Plane).im)) := rfl

theorem isClosedEmbedding_tube (negative : Bool) : IsClosedEmbedding (tube negative) :=
  (exists_radius negative).choose_spec.2.choose_spec.1

def center (negative : Bool) : closedBall (0:Plane) (radius negative) :=
  ⟨0,by simp [(radius_pos negative).le]⟩

theorem tube_center (negative : Bool) (z : loopCircle) :
    tube negative (z,center negative)=coreCircle negative z := by
  have h : transverseCoordinates (radius_lt_width negative) (center negative)=zeroTransverse :=
    isOpenEmbedding_planeCoordinates.injective
      ((planeCoordinates_transverseCoordinates _ _).trans planeCoordinates_zero.symm)
  change periodicFamily negative (z,transverseCoordinates _ _)=_
  rw [h]
  rfl

def interiorTube (negative : Bool) :
    loopCircle × ball (0:Plane) (radius negative) → BoundarySpace negative :=
  diskInteriorMap negative (radius_lt_width negative)

theorem isOpenEmbedding_interiorTube (negative : Bool) :
    IsOpenEmbedding (interiorTube negative) :=
  (exists_radius negative).choose_spec.2.choose_spec.2

def pushOff (negative : Bool) (w : closedBall (0:Plane) (radius negative)) :
    C(loopCircle,BoundarySpace negative) :=
  (tube negative).comp ⟨fun z => (z,w),continuous_id.prodMk continuous_const⟩

theorem pushOff_apply (negative : Bool) (w : closedBall (0:Plane) (radius negative))
    (z : loopCircle) :
    pushOff negative w z=periodicFamily negative
      (z,(⟨(w:Plane).re,re_mem_width (radius_lt_width negative) w⟩,(w:Plane).im)) := rfl

theorem pushOff_disjoint_core (negative : Bool)
    (w : closedBall (0:Plane) (radius negative)) (hw : (w:Plane)≠0) :
    Disjoint (range (pushOff negative w)) (range (coreCircle negative)) := by
  rw [disjoint_left]
  rintro _ ⟨z,rfl⟩ ⟨s,hs⟩
  have he : tube negative (s,center negative)=tube negative (z,w) :=
    (tube_center negative s).trans hs
  have h := congrArg (fun p : SolidTorus negative => (p.2:Plane))
    ((isClosedEmbedding_tube negative).injective he)
  exact hw h.symm

end Poincare4D.ExplicitPeriodicTube
