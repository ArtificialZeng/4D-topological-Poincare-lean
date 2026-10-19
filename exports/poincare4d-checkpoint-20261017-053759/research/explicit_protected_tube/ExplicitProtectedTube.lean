import Poincare4D.ExplicitPeriodicTube
import Poincare4D.BoundaryProtectedTube

/-! A literal radial restriction of the explicitly parametrized periodic tube.
Compact core separation proves that the entire smaller closed tube misses the
retained compact outer collar. Only the radius is chosen, never the map. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ExplicitProtectedTube
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicFamily

/-- Actual compact-core separation and continuity control the entire disk,
including its closed boundary, uniformly around the actual core circle. -/
theorem exists_radius_avoiding_collar (negative : Bool) :
    ∃δ : ℝ,0<δ ∧ δ<ExplicitPeriodicTube.radius negative ∧
      ∀z : loopCircle,
      ∀w : closedBall (0:Plane) (ExplicitPeriodicTube.radius negative),
        ‖(w:Plane)‖≤δ →
        (ExplicitPeriodicTube.tube negative (z,w):Space negative)∉
          range (GlobalPlumbingCollar.collar negative) := by
  let F : C(ExplicitPeriodicTube.SolidTorus negative,Space negative) :=
    ⟨fun p => (ExplicitPeriodicTube.tube negative p:Space negative),
      continuous_subtype_val.comp (ExplicitPeriodicTube.tube negative).continuous⟩
  let V : Set (ExplicitPeriodicTube.SolidTorus negative) :=
    F ⁻¹' (range (GlobalPlumbingCollar.collar negative))ᶜ
  have hV : IsOpen V :=
    (GlobalPlumbingCollar.isClosedEmbedding_collar negative).isClosed_range.isOpen_compl.preimage
      F.continuous
  have hcore : (univ ×ˢ {ExplicitPeriodicTube.center negative})⊆V := by
    rintro ⟨z,w⟩ ⟨_,hw⟩
    rcases mem_singleton_iff.mp hw with rfl
    change (ExplicitPeriodicTube.tube negative (z,ExplicitPeriodicTube.center negative):
      Space negative)∉range (GlobalPlumbingCollar.collar negative)
    rw [ExplicitPeriodicTube.tube_center]
    exact BoundaryProtectedTube.coreCircle_not_mem_collar negative z
  obtain ⟨A,B,_,hB,hA,hzero,hAB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hV hcore
  have hb : ExplicitPeriodicTube.center negative∈B := hzero (mem_singleton _)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hB (ExplicitPeriodicTube.center negative) hb
  let δ := min (ExplicitPeriodicTube.radius negative/2) (ε/2)
  refine ⟨δ,lt_min (half_pos (ExplicitPeriodicTube.radius_pos negative)) (half_pos hε),
    (min_le_left _ _).trans_lt (half_lt_self (ExplicitPeriodicTube.radius_pos negative)),?_⟩
  intro z w hw
  have hwB : w∈B := by
    apply hball
    change dist (w:Plane) 0<ε
    rw [dist_zero_right]
    exact hw.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε))
  exact hAB ⟨hA (mem_univ z),hwB⟩

def radius (negative : Bool) : ℝ := (exists_radius_avoiding_collar negative).choose

theorem radius_pos (negative : Bool) : 0<radius negative :=
  (exists_radius_avoiding_collar negative).choose_spec.1

theorem radius_lt (negative : Bool) : radius negative<ExplicitPeriodicTube.radius negative :=
  (exists_radius_avoiding_collar negative).choose_spec.2.1

theorem radius_lt_width (negative : Bool) : radius negative<width :=
  (radius_lt negative).trans (ExplicitPeriodicTube.radius_lt_width negative)

abbrev SolidTorus (negative : Bool) := loopCircle × closedBall (0:Plane) (radius negative)

def center (negative : Bool) : closedBall (0:Plane) (radius negative) :=
  ⟨0,by simp [(radius_pos negative).le]⟩

def diskInclusion (negative : Bool) : closedBall (0:Plane) (radius negative) →
    closedBall (0:Plane) (ExplicitPeriodicTube.radius negative) :=
  Set.inclusion (closedBall_subset_closedBall (radius_lt negative).le)

theorem continuous_diskInclusion (negative : Bool) : Continuous (diskInclusion negative) :=
  continuous_subtype_val.subtype_mk _

/-- This function is always the literal restriction of the existing explicit
map; its definition does not choose a new map from an embedding specification. -/
def tube (negative : Bool) : C(SolidTorus negative,BoundarySpace negative) :=
  (ExplicitPeriodicTube.tube negative).comp
    ⟨Prod.map id (diskInclusion negative),
      continuous_id.prodMap (continuous_diskInclusion negative)⟩

theorem tube_eq_original (negative : Bool) (p : SolidTorus negative) :
    tube negative p=ExplicitPeriodicTube.tube negative (p.1,diskInclusion negative p.2) := rfl

/-- The entire closed normal disk retains the actual Re/Im convention. -/
theorem tube_apply (negative : Bool) (z : loopCircle)
    (w : closedBall (0:Plane) (radius negative)) :
    tube negative (z,w)=periodicFamily negative
      (z,(⟨(w:Plane).re,ExplicitPeriodicTube.re_mem_width (radius_lt_width negative) w⟩,
        (w:Plane).im)) := rfl

theorem isClosedEmbedding_tube (negative : Bool) : IsClosedEmbedding (tube negative) := by
  apply (tube negative).continuous.isClosedEmbedding
  intro p q h
  have he := (ExplicitPeriodicTube.isClosedEmbedding_tube negative).injective h
  exact Prod.ext
    (congrArg (fun x : ExplicitPeriodicTube.SolidTorus negative => x.1) he)
    (Subtype.ext (congrArg (fun x : ExplicitPeriodicTube.SolidTorus negative => (x.2:Plane)) he))

theorem tube_center (negative : Bool) (z : loopCircle) :
    tube negative (z,center negative)=coreCircle negative z :=
  ExplicitPeriodicTube.tube_center negative z

theorem tube_mem_boundary (negative : Bool) (p : SolidTorus negative) :
    (tube negative p:Space negative)∈boundarySet negative := (tube negative p).property

def spaceTube (negative : Bool) : C(SolidTorus negative,Space negative) :=
  ⟨fun p => (tube negative p:Space negative),
    continuous_subtype_val.comp (tube negative).continuous⟩

theorem spaceTube_apply (negative : Bool) (p : SolidTorus negative) :
    spaceTube negative p=(tube negative p:Space negative) := rfl

theorem isClosedEmbedding_spaceTube (negative : Bool) : IsClosedEmbedding (spaceTube negative) :=
  (isClosed_boundarySet negative).isClosedEmbedding_subtypeVal.comp
    (isClosedEmbedding_tube negative)

def interiorDiskInclusion (negative : Bool) : ball (0:Plane) (radius negative) →
    ball (0:Plane) (ExplicitPeriodicTube.radius negative) :=
  Set.inclusion (ball_subset_ball (radius_lt negative).le)

theorem isOpenEmbedding_interiorDiskInclusion (negative : Bool) :
    IsOpenEmbedding (interiorDiskInclusion negative) :=
  .of_comp _ isOpen_ball.isOpenEmbedding_subtypeVal isOpen_ball.isOpenEmbedding_subtypeVal

def interiorTube (negative : Bool) :
    loopCircle × ball (0:Plane) (radius negative) → BoundarySpace negative :=
  fun p => tube negative (p.1,⟨p.2,ball_subset_closedBall p.2.2⟩)

theorem isOpenEmbedding_interiorTube (negative : Bool) : IsOpenEmbedding (interiorTube negative) := by
  have hj : IsOpenEmbedding
      (Prod.map (id : loopCircle → loopCircle) (interiorDiskInclusion negative)) :=
    (Homeomorph.refl loopCircle).isOpenEmbedding.prodMap
      (isOpenEmbedding_interiorDiskInclusion negative)
  have h := (ExplicitPeriodicTube.isOpenEmbedding_interiorTube negative).comp hj
  convert h using 1
  funext p
  rfl

theorem isOpen_range_interiorTube (negative : Bool) : IsOpen (range (interiorTube negative)) :=
  (isOpenEmbedding_interiorTube negative).isOpen_range

theorem tube_avoids_collar (negative : Bool) (p : SolidTorus negative) :
    (tube negative p:Space negative)∉range (GlobalPlumbingCollar.collar negative) :=
  (exists_radius_avoiding_collar negative).choose_spec.2.2 p.1
    (diskInclusion negative p.2) (mem_closedBall_zero_iff.mp p.2.2)

theorem disjoint_tube_collar (negative : Bool) :
    Disjoint (range (fun p => (tube negative p:Space negative)))
      (range (GlobalPlumbingCollar.collar negative)) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ h
  exact tube_avoids_collar negative p h

def pushOff (negative : Bool) (w : closedBall (0:Plane) (radius negative)) :
    C(loopCircle,BoundarySpace negative) :=
  (tube negative).comp ⟨fun z => (z,w),continuous_id.prodMk continuous_const⟩

theorem pushOff_apply (negative : Bool) (w : closedBall (0:Plane) (radius negative))
    (z : loopCircle) :
    pushOff negative w z=periodicFamily negative
      (z,(⟨(w:Plane).re,ExplicitPeriodicTube.re_mem_width (radius_lt_width negative) w⟩,
        (w:Plane).im)) := rfl

theorem pushOff_disjoint_collar (negative : Bool)
    (w : closedBall (0:Plane) (radius negative)) :
    Disjoint (range (fun z => (pushOff negative w z:Space negative)))
      (range (GlobalPlumbingCollar.collar negative)) := by
  rw [disjoint_left]
  rintro _ ⟨z,rfl⟩ h
  exact tube_avoids_collar negative (z,w) h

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

end Poincare4D.ExplicitProtectedTube
