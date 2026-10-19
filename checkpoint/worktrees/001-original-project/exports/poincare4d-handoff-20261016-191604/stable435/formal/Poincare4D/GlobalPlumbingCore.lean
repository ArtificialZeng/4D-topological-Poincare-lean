import Poincare4D.GlobalSelfPlumbing
import Mathlib.Topology.Piecewise

/-!
The actual global disk core of the compact signed self-plumbing quotient.
It is obtained by continuous closed-piece pasting, rather than included
as data in a model. No regular-neighborhood or framing comparison is assumed.
-/

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.GlobalSelfPlumbing

namespace Poincare4D.GlobalPlumbingCore

abbrev SourceDisk := closedBall (0 : Plane) 3
abbrev SmallDisk := closedBall (0 : Plane) portRadius

def normalZero : closedBall (0 : Plane) normalRadius := ⟨0, by norm_num⟩

def outerPiece : Set SourceDisk := {x | (x : Plane) ∈ outsideBase}
def holePiece (b : Bool) : Set SourceDisk :=
  {x | dist (x : Plane) (GlobalSelfPlumbing.center b) ≤ portRadius}

theorem isClosed_outerPiece : IsClosed outerPiece :=
  isCompact_outsideBase.isClosed.preimage continuous_subtype_val

theorem isClosed_holePiece (b : Bool) : IsClosed (holePiece b) :=
  isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const

theorem closedPieces_cover : outerPiece ∪ holePiece false ∪ holePiece true = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases h : x ∈ outerPiece
  · exact Or.inl (Or.inl h)
  · have hx : (x : Plane) ∈ ball 1 portRadius ∪ ball (-1) portRadius := by
      by_contra hn
      exact h ⟨x.2, hn⟩
    rcases hx with hx | hx
    · exact Or.inl (Or.inr (by simpa [holePiece, GlobalSelfPlumbing.center] using (mem_ball.mp hx).le))
    · exact Or.inr (by simpa [holePiece, GlobalSelfPlumbing.center] using (mem_ball.mp hx).le)

theorem disjoint_holePieces : Disjoint (holePiece false) (holePiece true) := by
  rw [disjoint_left]
  intro x hf ht
  have h := dist_triangle (GlobalSelfPlumbing.center false) (x : Plane)
    (GlobalSelfPlumbing.center true)
  rw [dist_center_of_ne (by decide : false ≠ true),
    dist_comm (GlobalSelfPlumbing.center false) (x : Plane)] at h
  change dist (x : Plane) (GlobalSelfPlumbing.center false) ≤ portRadius at hf
  change dist (x : Plane) (GlobalSelfPlumbing.center true) ≤ portRadius at ht
  norm_num [portRadius] at *
  linarith

def localAxis (negative b : Bool) (z : SmallDisk) : LocalPatch negative :=
  let p : Poincare4D.KinkyPlumbing.closedTube normalRadius portRadius :=
    ⟨((z : Plane), 0), mem_closedBall_zero_iff.mp z.2, by norm_num⟩
  if b then
    adjunctionCell (Poincare4D.KinkyPlumbing.closedPortInclusion (by norm_num : normalRadius ≤ portRadius))
      (Poincare4D.KinkyPlumbing.closedPortTransition negative (by norm_num)) p
  else
    adjunctionLower (i := Poincare4D.KinkyPlumbing.closedPortInclusion (by norm_num : normalRadius ≤ portRadius))
      (Poincare4D.KinkyPlumbing.closedPortTransition negative (by norm_num)) p

theorem continuous_localAxis (negative b : Bool) : Continuous (localAxis negative b) := by
  have hc : Continuous (fun z : SmallDisk =>
      (⟨((z : Plane), 0), mem_closedBall_zero_iff.mp z.2, by norm_num⟩ :
        Poincare4D.KinkyPlumbing.closedTube normalRadius portRadius)) :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  cases b
  · exact (continuous_adjunctionLower _ _).comp hc
  · exact (continuous_adjunctionCell _ _).comp hc

@[simp] theorem localAxis_realization (negative b : Bool) (z : SmallDisk) :
    Poincare4D.KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius) (localAxis negative b z) =
    if b then Poincare4D.KinkyPlumbing.signedSwap negative ((z : Plane), 0)
      else ((z : Plane), 0) := by cases b <;> rfl

def outsideCore (negative : Bool) (x : outerPiece) : Space negative :=
  outsideInclusion negative (⟨(x.1 : Plane), x.2⟩, normalZero)

def holeCoordinate (b : Bool) (x : holePiece b) : SmallDisk :=
  ⟨(x.1 : Plane) - GlobalSelfPlumbing.center b, by
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact x.2⟩

def holeCore (negative b : Bool) (x : holePiece b) : Space negative :=
  localInclusion negative (localAxis negative b (holeCoordinate b x))

theorem continuous_outsideCore (negative : Bool) : Continuous (outsideCore negative) :=
  (isClosedEmbedding_outsideInclusion negative).continuous.comp
    (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const)

theorem continuous_holeCoordinate (b : Bool) : Continuous (holeCoordinate b) :=
  ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).subtype_mk _

theorem continuous_holeCore (negative b : Bool) : Continuous (holeCore negative b) :=
  (isClosedEmbedding_localInclusion negative).continuous.comp
    ((continuous_localAxis negative b).comp (continuous_holeCoordinate b))

theorem outer_hole_radius (b : Bool) {x : SourceDisk}
    (ho : x ∈ outerPiece) (hh : x ∈ holePiece b) :
    dist (x : Plane) (GlobalSelfPlumbing.center b) = portRadius := by
  apply le_antisymm hh
  by_contra hn
  have hl : dist (x : Plane) (GlobalSelfPlumbing.center b) < portRadius := lt_of_not_ge hn
  apply ho.2
  cases b
  · exact Or.inl (by simpa [GlobalSelfPlumbing.center] using hl)
  · exact Or.inr (by simpa [GlobalSelfPlumbing.center] using hl)

theorem outsideCore_eq_holeCore (negative b : Bool) (x : SourceDisk)
    (ho : x ∈ outerPiece) (hh : x ∈ holePiece b) :
    outsideCore negative ⟨x, ho⟩ = holeCore negative b ⟨x, hh⟩ := by
  let z : sphere (0 : Plane) portRadius :=
    ⟨(x : Plane) - GlobalSelfPlumbing.center b, by
      rw [mem_sphere_zero_iff_norm, ← dist_eq_norm]
      exact outer_hole_radius b ho hh⟩
  have hlocal : localPorts negative (b, z, normalZero) =
      localAxis negative b (holeCoordinate b ⟨x, hh⟩) := by cases b <;> rfl
  have hout : outsidePorts (b, z, normalZero) =
      (⟨(x : Plane), ho⟩, normalZero) := by
    apply Prod.ext
    · apply Subtype.ext
      change GlobalSelfPlumbing.center b + ((x : Plane) - GlobalSelfPlumbing.center b) = _
      abel
    · rfl
  have h := innerPort_coherence negative (b, z, normalZero)
  rw [hlocal, hout] at h
  exact h.symm

def core (negative : Bool) (x : SourceDisk) : Space negative := by
  classical
  exact if ho : x ∈ outerPiece then outsideCore negative ⟨x, ho⟩
    else if hf : x ∈ holePiece false then holeCore negative false ⟨x, hf⟩
    else holeCore negative true ⟨x, by
      have h := eq_univ_iff_forall.mp closedPieces_cover x
      rcases h with (h | h) | h
      · exact (ho h).elim
      · exact (hf h).elim
      · exact h⟩

theorem core_on_outerPiece (negative : Bool) (x : outerPiece) :
    core negative x.1 = outsideCore negative x := by simp [core, x.2]

theorem core_on_holePiece (negative b : Bool) (x : holePiece b) :
    core negative x.1 = holeCore negative b x := by
  classical
  by_cases ho : x.1 ∈ outerPiece
  · rw [core, dite_eq_left ho]
    exact outsideCore_eq_holeCore negative b x.1 ho x.2
  · cases b
    · simp [core, ho, x.2]
    · have hf : x.1 ∉ holePiece false :=
        fun h => disjoint_left.mp disjoint_holePieces h x.2
      simp [core, ho, hf]

theorem continuous_core (negative : Bool) : Continuous (core negative) := by
  have ho : ContinuousOn (core negative) outerPiece := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_outsideCore negative).congr (fun x => (core_on_outerPiece negative x).symm)
  have hh (b : Bool) : ContinuousOn (core negative) (holePiece b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_holeCore negative b).congr (fun x => (core_on_holePiece negative b x).symm)
  rw [← continuousOn_univ, ← closedPieces_cover]
  exact (ho.union_of_isClosed (hh false) isClosed_outerPiece (isClosed_holePiece false)).union_of_isClosed
    (hh true) (isClosed_outerPiece.union (isClosed_holePiece false)) (isClosed_holePiece true)

theorem isCompact_core_image (negative : Bool) : IsCompact (range (core negative)) :=
  isCompact_range (continuous_core negative)

theorem injective_closedRealization (negative : Bool) : Function.Injective
    (Poincare4D.KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius)) :=
  Subtype.val_injective.comp
    (Poincare4D.KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).injective

theorem injective_localAxis (negative b : Bool) : Function.Injective (localAxis negative b) := by
  intro z w h
  have he := congrArg (Poincare4D.KinkyPlumbing.closedRealization negative
    (by norm_num : normalRadius ≤ portRadius)) h
  rw [localAxis_realization, localAxis_realization] at he
  cases b
  · exact Subtype.ext (congrArg Prod.fst he)
  · exact Subtype.ext (congrArg Prod.fst ((Poincare4D.KinkyPlumbing.signedSwap negative).injective he))

theorem localAxis_cross_iff (negative : Bool) (z w : SmallDisk) :
    localAxis negative false z = localAxis negative true w ↔
      (z : Plane) = 0 ∧ (w : Plane) = 0 := by
  rw [← (injective_closedRealization negative).eq_iff, localAxis_realization,
    localAxis_realization]
  change ((z : Plane), 0) = Poincare4D.KinkyPlumbing.signedSwap negative ((w : Plane), 0) ↔ _
  rw [Poincare4D.KinkyPlumbing.signedSwap_apply, map_zero]
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h, ?_⟩
    apply (Poincare4D.KinkyPlumbing.planeTwist negative).injective
    simpa using (congrArg Prod.snd h).symm
  · rintro ⟨hz, hw⟩
    simp [hz, hw]

@[simp] theorem localPorts_realization (negative : Bool) (a : Ports) :
    Poincare4D.KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius) (localPorts negative a) =
    if a.1 then Poincare4D.KinkyPlumbing.signedSwap negative ((a.2.1 : Plane), (a.2.2 : Plane))
      else ((a.2.1 : Plane), (a.2.2 : Plane)) := by
  rcases a with ⟨b, z, w⟩
  cases b <;> rfl

theorem localAxis_eq_port (negative b : Bool) (z : SmallDisk) (a : Ports)
    (h : localAxis negative b z = localPorts negative a) :
    a.1 = b ∧ (z : Plane) = (a.2.1 : Plane) := by
  have he := congrArg (Poincare4D.KinkyPlumbing.closedRealization negative
    (by norm_num : normalRadius ≤ portRadius)) h
  rw [localAxis_realization, localPorts_realization] at he
  rcases a with ⟨c, w, v⟩
  cases b <;> cases c
  · exact ⟨rfl, congrArg Prod.fst he⟩
  · have hn := congrArg (fun p : Poincare4D.KinkyPlumbing.Ambient => ‖p.2‖) he
    simp [Poincare4D.KinkyPlumbing.signedSwap_apply,
      mem_sphere_zero_iff_norm.mp w.2, portRadius] at hn
  · have hn := congrArg (fun p : Poincare4D.KinkyPlumbing.Ambient => ‖p.1‖) he
    simp [Poincare4D.KinkyPlumbing.signedSwap_apply,
      mem_sphere_zero_iff_norm.mp w.2, portRadius] at hn
  · exact ⟨rfl, congrArg Prod.fst ((Poincare4D.KinkyPlumbing.signedSwap negative).injective he)⟩

theorem outsideCore_eq_holeCore_imp (negative b : Bool) (x : outerPiece) (y : holePiece b)
    (h : outsideCore negative x = holeCore negative b y) : x.1 = y.1 := by
  obtain ⟨a, ha, hx⟩ :=
    (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
      (localAxis negative b (holeCoordinate b y))
      (⟨(x.1 : Plane), x.2⟩, normalZero)).mp h.symm
  obtain ⟨hb, hz⟩ := localAxis_eq_port negative b (holeCoordinate b y) a ha.symm
  have he : GlobalSelfPlumbing.center a.1 + (a.2.1 : Plane) = (x.1 : Plane) :=
    congrArg (fun p : Outside => (p.1 : Plane)) hx
  apply Subtype.ext
  rw [← he, hb, ← hz]
  change GlobalSelfPlumbing.center b + ((y.1 : Plane) - GlobalSelfPlumbing.center b) = _
  abel

def sourceCenter (b : Bool) : SourceDisk := ⟨GlobalSelfPlumbing.center b, by
  rw [mem_closedBall_zero_iff, norm_center]
  norm_num⟩

theorem sourceCenter_mem_hole (b : Bool) : sourceCenter b ∈ holePiece b := by
  change dist (GlobalSelfPlumbing.center b) (GlobalSelfPlumbing.center b) ≤ portRadius
  norm_num [portRadius]

theorem sourceCenter_ne : sourceCenter false ≠ sourceCenter true := by
  intro h
  have he := congrArg (fun x : SourceDisk => (x : Plane)) h
  norm_num [sourceCenter, GlobalSelfPlumbing.center] at he

theorem holeCoordinate_eq_zero_iff (b : Bool) (x : holePiece b) :
    (holeCoordinate b x : Plane) = 0 ↔ x.1 = sourceCenter b := by
  change (x.1 : Plane) - GlobalSelfPlumbing.center b = 0 ↔ _
  rw [sub_eq_zero]
  change (x.1 : Plane) = (sourceCenter b : Plane) ↔ x.1 = sourceCenter b
  exact Subtype.ext_iff.symm

theorem core_centers_eq (negative : Bool) :
    core negative (sourceCenter false) = core negative (sourceCenter true) := by
  rw [core_on_holePiece negative false ⟨_, sourceCenter_mem_hole false⟩,
    core_on_holePiece negative true ⟨_, sourceCenter_mem_hole true⟩]
  apply congrArg (localInclusion negative)
  apply (localAxis_cross_iff negative _ _).mpr
  exact ⟨by simp [holeCoordinate, sourceCenter], by simp [holeCoordinate, sourceCenter]⟩

theorem source_cases (x : SourceDisk) : x ∈ outerPiece ∨ ∃ b, x ∈ holePiece b := by
  have h := eq_univ_iff_forall.mp closedPieces_cover x
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr ⟨false, h⟩
  · exact Or.inr ⟨true, h⟩

theorem injective_outsideCore (negative : Bool) : Function.Injective (outsideCore negative) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun p : Outside => (p.1 : Plane))
    ((isClosedEmbedding_outsideInclusion negative).injective h)

theorem injective_holeCore (negative b : Bool) : Function.Injective (holeCore negative b) := by
  intro x y h
  have hz := injective_localAxis negative b ((isClosedEmbedding_localInclusion negative).injective h)
  have hv := congrArg (fun z : SmallDisk => (z : Plane)) hz
  change (x.1 : Plane) - GlobalSelfPlumbing.center b =
    (y.1 : Plane) - GlobalSelfPlumbing.center b at hv
  apply Subtype.ext
  apply Subtype.ext
  simpa using congrArg (fun z : Plane => z + GlobalSelfPlumbing.center b) hv

theorem holeCore_fiber_imp (negative b c : Bool) (x : holePiece b) (y : holePiece c)
    (h : holeCore negative b x = holeCore negative c y) :
    x.1 = y.1 ∨
      (x.1 = sourceCenter false ∧ y.1 = sourceCenter true) ∨
      (x.1 = sourceCenter true ∧ y.1 = sourceCenter false) := by
  cases b <;> cases c
  · exact Or.inl (congrArg Subtype.val (injective_holeCore negative false h))
  · obtain ⟨hx, hy⟩ := (localAxis_cross_iff negative _ _).mp
      ((isClosedEmbedding_localInclusion negative).injective h)
    exact Or.inr (Or.inl ⟨(holeCoordinate_eq_zero_iff false x).mp hx,
      (holeCoordinate_eq_zero_iff true y).mp hy⟩)
  · obtain ⟨hy, hx⟩ := (localAxis_cross_iff negative _ _).mp
      ((isClosedEmbedding_localInclusion negative).injective h.symm)
    exact Or.inr (Or.inr ⟨(holeCoordinate_eq_zero_iff true x).mp hx,
      (holeCoordinate_eq_zero_iff false y).mp hy⟩)
  · exact Or.inl (congrArg Subtype.val (injective_holeCore negative true h))

/-- The actual global core has exactly the one unordered double fiber,
at the centers of the two source holes. There are no extra seam collisions. -/
theorem core_eq_iff (negative : Bool) (x y : SourceDisk) :
    core negative x = core negative y ↔
      x = y ∨ (x = sourceCenter false ∧ y = sourceCenter true) ∨
        (x = sourceCenter true ∧ y = sourceCenter false) := by
  constructor
  · intro h
    rcases source_cases x with hx | ⟨b, hx⟩ <;>
      rcases source_cases y with hy | ⟨c, hy⟩
    · rw [core_on_outerPiece negative ⟨x, hx⟩, core_on_outerPiece negative ⟨y, hy⟩] at h
      exact Or.inl (congrArg Subtype.val (injective_outsideCore negative h))
    · rw [core_on_outerPiece negative ⟨x, hx⟩, core_on_holePiece negative c ⟨y, hy⟩] at h
      exact Or.inl (outsideCore_eq_holeCore_imp negative c ⟨x, hx⟩ ⟨y, hy⟩ h)
    · rw [core_on_holePiece negative b ⟨x, hx⟩, core_on_outerPiece negative ⟨y, hy⟩] at h
      exact Or.inl (outsideCore_eq_holeCore_imp negative b ⟨y, hy⟩ ⟨x, hx⟩ h.symm).symm
    · rw [core_on_holePiece negative b ⟨x, hx⟩, core_on_holePiece negative c ⟨y, hy⟩] at h
      exact holeCore_fiber_imp negative b c ⟨x, hx⟩ ⟨y, hy⟩ h
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact core_centers_eq negative
    · exact (core_centers_eq negative).symm

/-- The actual outer boundary is exactly the retained outer product mark
with zero normal coordinate. -/
theorem core_outerCircle (negative : Bool) (z : sphere (0 : Plane) 3) :
    core negative ⟨(z : Plane), mem_closedBall_zero_iff.mpr
      (mem_sphere_zero_iff_norm.mp z.2).le⟩ = outerMark negative (z, normalZero) := by
  rw [core_on_outerPiece negative ⟨_, outerCircle_mem_outsideBase z⟩]
  rfl

def sourceHolePoint (b : Bool) (z : SmallDisk) : SourceDisk :=
  ⟨GlobalSelfPlumbing.center b + (z : Plane), by
    apply mem_closedBall_zero_iff.mpr
    have h := norm_add_le (GlobalSelfPlumbing.center b) (z : Plane)
    rw [norm_center] at h
    have hz := mem_closedBall_zero_iff.mp z.2
    norm_num [portRadius] at hz
    linarith⟩

theorem sourceHolePoint_mem_hole (b : Bool) (z : SmallDisk) :
    sourceHolePoint b z ∈ holePiece b := by
  change dist (GlobalSelfPlumbing.center b + (z : Plane)) (GlobalSelfPlumbing.center b) ≤ portRadius
  simpa [dist_eq_norm] using mem_closedBall_zero_iff.mp z.2

@[simp] theorem holeCoordinate_sourceHolePoint (b : Bool) (z : SmallDisk) :
    holeCoordinate b ⟨sourceHolePoint b z, sourceHolePoint_mem_hole b z⟩ = z := by
  apply Subtype.ext
  change GlobalSelfPlumbing.center b + (z : Plane) - GlobalSelfPlumbing.center b = (z : Plane)
  abel

theorem range_holeCore (negative b : Bool) :
    range (holeCore negative b) =
      range (fun z : SmallDisk => localInclusion negative (localAxis negative b z)) := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨holeCoordinate b x, rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨⟨sourceHolePoint b z, sourceHolePoint_mem_hole b z⟩, ?_⟩
    simp [holeCore]

theorem range_core_pieces (negative : Bool) :
    range (core negative) = range (outsideCore negative) ∪
      (range (holeCore negative false) ∪ range (holeCore negative true)) := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    rcases source_cases x with ho | ⟨b, hb⟩
    · exact Or.inl ⟨⟨x, ho⟩, (core_on_outerPiece negative ⟨x, ho⟩).symm⟩
    · cases b
      · exact Or.inr (Or.inl ⟨⟨x, hb⟩, (core_on_holePiece negative false ⟨x, hb⟩).symm⟩)
      · exact Or.inr (Or.inr ⟨⟨x, hb⟩, (core_on_holePiece negative true ⟨x, hb⟩).symm⟩)
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨x.1, core_on_outerPiece negative x⟩
    · exact ⟨x.1, core_on_holePiece negative false x⟩
    · exact ⟨x.1, core_on_holePiece negative true x⟩

def outsideZero : Set Outside := {p | (p.2 : Plane) = 0}

def localAxes (negative : Bool) : Set (LocalPatch negative) :=
  {p | (Poincare4D.KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius) p).1 = 0 ∨
    (Poincare4D.KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius) p).2 = 0}

theorem range_outsideCore (negative : Bool) :
    range (outsideCore negative) = outsideInclusion negative '' outsideZero := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(⟨(x.1 : Plane), x.2⟩, normalZero), rfl, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨⟨(x.1 : Plane), x.1.2.1⟩, x.1.2⟩, ?_⟩
    have hz : x.2 = normalZero := Subtype.ext hx
    change outsideInclusion negative (x.1, normalZero) = outsideInclusion negative x
    rw [← hz]

theorem localAxes_iff (negative : Bool) (p : LocalPatch negative) :
    p ∈ localAxes negative ↔ ∃ (b : Bool) (z : SmallDisk), localAxis negative b z = p := by
  let q := Poincare4D.KinkyPlumbing.closedRealization negative
    (by norm_num : normalRadius ≤ portRadius) p
  have hq := (Poincare4D.KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius) p).2
  have hu : ‖q.1‖ ≤ portRadius := by
    rcases hq with h | h
    · exact h.1
    · exact h.1.trans (by norm_num : normalRadius ≤ portRadius)
  have hv : ‖q.2‖ ≤ portRadius := by
    rcases hq with h | h
    · exact h.2.trans (by norm_num : normalRadius ≤ portRadius)
    · exact h.2
  constructor
  · rintro (hz | hz)
    · let z : SmallDisk := ⟨Poincare4D.KinkyPlumbing.planeTwist negative q.2, by
        simpa using (mem_closedBall_zero_iff.mpr hv : q.2 ∈ closedBall (0 : Plane) portRadius)⟩
      refine ⟨true, z, (injective_closedRealization negative) ?_⟩
      rw [localAxis_realization]
      change Poincare4D.KinkyPlumbing.signedSwap negative
        (Poincare4D.KinkyPlumbing.planeTwist negative q.2, 0) = q
      rw [Poincare4D.KinkyPlumbing.signedSwap_apply, map_zero,
        Poincare4D.KinkyPlumbing.planeTwist_involutive]
      exact Prod.ext hz.symm rfl
    · let z : SmallDisk := ⟨q.1, mem_closedBall_zero_iff.mpr hu⟩
      refine ⟨false, z, (injective_closedRealization negative) ?_⟩
      rw [localAxis_realization]
      exact Prod.ext rfl hz.symm
  · rintro ⟨b, z, rfl⟩
    change _ = 0 ∨ _ = 0
    rw [localAxis_realization]
    cases b
    · exact Or.inr rfl
    · left
      simp [Poincare4D.KinkyPlumbing.signedSwap_apply]

/-- The core image is exactly the outside zero section together with the
actual local axes. This identifies the target of the geometric retraction. -/
theorem range_core (negative : Bool) :
    range (core negative) = outsideInclusion negative '' outsideZero ∪
      localInclusion negative '' localAxes negative := by
  rw [range_core_pieces, range_outsideCore, range_holeCore, range_holeCore]
  congr 1
  ext p
  constructor
  · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact ⟨_, (localAxes_iff negative _).mpr ⟨false, z, rfl⟩, rfl⟩
    · exact ⟨_, (localAxes_iff negative _).mpr ⟨true, z, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨b, z, rfl⟩ := (localAxes_iff negative x).mp hx
    cases b
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr ⟨z, rfl⟩

end Poincare4D.GlobalPlumbingCore
