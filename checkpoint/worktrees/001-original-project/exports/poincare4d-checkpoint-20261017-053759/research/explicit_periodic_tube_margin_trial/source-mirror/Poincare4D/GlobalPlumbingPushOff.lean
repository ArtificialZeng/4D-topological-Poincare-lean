import Poincare4D.GlobalPlumbingCore

/-!
Constant normal displacement of the actual global disk in the signed plumbing
quotient. The map is pasted on the original closed pieces and retains the
literal boundary normal coordinate. No preferred framing or intersection
invariant is assumed or defined by the desired signed-kink formula.
-/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.GlobalSelfPlumbing Poincare4D.GlobalPlumbingCore

namespace Poincare4D.GlobalPlumbingPushOff

abbrev NormalDisk := closedBall (0 : Plane) normalRadius

def localSheet (negative b : Bool) (z : SmallDisk) (w : NormalDisk) : LocalPatch negative :=
  let p : KinkyPlumbing.closedTube normalRadius portRadius :=
    ⟨((z : Plane), (w : Plane)), mem_closedBall_zero_iff.mp z.2,
      mem_closedBall_zero_iff.mp w.2⟩
  if b then
    adjunctionCell (KinkyPlumbing.closedPortInclusion (by norm_num : normalRadius ≤ portRadius))
      (KinkyPlumbing.closedPortTransition negative (by norm_num)) p
  else
    adjunctionLower (i := KinkyPlumbing.closedPortInclusion (by norm_num : normalRadius ≤ portRadius))
      (KinkyPlumbing.closedPortTransition negative (by norm_num)) p

@[simp] theorem localSheet_realization (negative b : Bool) (z : SmallDisk) (w : NormalDisk) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (localSheet negative b z w) =
    if b then KinkyPlumbing.signedSwap negative ((z : Plane), (w : Plane))
      else ((z : Plane), (w : Plane)) := by cases b <;> rfl

@[simp] theorem localSheet_zero (negative b : Bool) (z : SmallDisk) :
    localSheet negative b z normalZero = localAxis negative b z := by cases b <;> rfl

theorem continuous_localSheet (negative b : Bool) :
    Continuous (fun p : SmallDisk × NormalDisk => localSheet negative b p.1 p.2) := by
  have hc : Continuous (fun p : SmallDisk × NormalDisk =>
      (⟨((p.1 : Plane), (p.2 : Plane)), mem_closedBall_zero_iff.mp p.1.2,
        mem_closedBall_zero_iff.mp p.2.2⟩ :
        KinkyPlumbing.closedTube normalRadius portRadius)) :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  cases b
  · exact (continuous_adjunctionLower _ _).comp hc
  · exact (continuous_adjunctionCell _ _).comp hc

def outsidePush (negative : Bool) (w : NormalDisk) (x : outerPiece) : Space negative :=
  outsideInclusion negative (⟨(x.1 : Plane), x.2⟩, w)

def holePush (negative b : Bool) (w : NormalDisk) (x : holePiece b) : Space negative :=
  localInclusion negative (localSheet negative b (holeCoordinate b x) w)

theorem continuous_outsidePush (negative : Bool) (w : NormalDisk) :
    Continuous (outsidePush negative w) :=
  (isClosedEmbedding_outsideInclusion negative).continuous.comp
    (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const)

theorem continuous_holePush (negative b : Bool) (w : NormalDisk) :
    Continuous (holePush negative b w) :=
  (isClosedEmbedding_localInclusion negative).continuous.comp
    ((continuous_localSheet negative b).comp ((continuous_holeCoordinate b).prodMk continuous_const))

theorem outsidePush_eq_holePush (negative b : Bool) (w : NormalDisk) (x : SourceDisk)
    (ho : x ∈ outerPiece) (hh : x ∈ holePiece b) :
    outsidePush negative w ⟨x, ho⟩ = holePush negative b w ⟨x, hh⟩ := by
  let z : sphere (0 : Plane) portRadius :=
    ⟨(x : Plane) - GlobalSelfPlumbing.center b, by
      rw [mem_sphere_zero_iff_norm, ← dist_eq_norm]
      exact outer_hole_radius b ho hh⟩
  have hlocal : localPorts negative (b, z, w) =
      localSheet negative b (holeCoordinate b ⟨x, hh⟩) w := by cases b <;> rfl
  have hout : outsidePorts (b, z, w) = (⟨(x : Plane), ho⟩, w) := by
    apply Prod.ext
    · apply Subtype.ext
      change GlobalSelfPlumbing.center b + ((x : Plane) - GlobalSelfPlumbing.center b) = _
      abel
    · rfl
  have h := innerPort_coherence negative (b, z, w)
  rw [hlocal, hout] at h
  exact h.symm

def pushOff (negative : Bool) (w : NormalDisk) (x : SourceDisk) : Space negative := by
  classical
  exact if ho : x ∈ outerPiece then outsidePush negative w ⟨x, ho⟩
    else if hf : x ∈ holePiece false then holePush negative false w ⟨x, hf⟩
    else holePush negative true w ⟨x, by
      have h := eq_univ_iff_forall.mp closedPieces_cover x
      rcases h with (h | h) | h
      · exact (ho h).elim
      · exact (hf h).elim
      · exact h⟩

theorem pushOff_on_outerPiece (negative : Bool) (w : NormalDisk) (x : outerPiece) :
    pushOff negative w x.1 = outsidePush negative w x := by simp [pushOff, x.2]

theorem pushOff_on_holePiece (negative b : Bool) (w : NormalDisk) (x : holePiece b) :
    pushOff negative w x.1 = holePush negative b w x := by
  classical
  by_cases ho : x.1 ∈ outerPiece
  · rw [pushOff, dite_eq_left ho]
    exact outsidePush_eq_holePush negative b w x.1 ho x.2
  · cases b
    · simp [pushOff, ho, x.2]
    · have hf : x.1 ∉ holePiece false :=
        fun h => disjoint_left.mp disjoint_holePieces h x.2
      simp [pushOff, ho, hf]

theorem continuous_pushOff (negative : Bool) (w : NormalDisk) :
    Continuous (pushOff negative w) := by
  have ho : ContinuousOn (pushOff negative w) outerPiece := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_outsidePush negative w).congr
      (fun x => (pushOff_on_outerPiece negative w x).symm)
  have hh (b : Bool) : ContinuousOn (pushOff negative w) (holePiece b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_holePush negative b w).congr
      (fun x => (pushOff_on_holePiece negative b w x).symm)
  rw [← continuousOn_univ, ← closedPieces_cover]
  exact (ho.union_of_isClosed (hh false) isClosed_outerPiece (isClosed_holePiece false)).union_of_isClosed
    (hh true) (isClosed_outerPiece.union (isClosed_holePiece false)) (isClosed_holePiece true)

@[simp] theorem pushOff_zero (negative : Bool) (x : SourceDisk) :
    pushOff negative normalZero x = core negative x := by
  rcases source_cases x with ho | ⟨b, hb⟩
  · rw [pushOff_on_outerPiece negative normalZero ⟨x, ho⟩,
      core_on_outerPiece negative ⟨x, ho⟩]
    rfl
  · rw [pushOff_on_holePiece negative b normalZero ⟨x, hb⟩,
      core_on_holePiece negative b ⟨x, hb⟩]
    simp [holePush, holeCore]

theorem pushOff_outerCircle (negative : Bool) (w : NormalDisk) (z : sphere (0 : Plane) 3) :
    pushOff negative w ⟨(z : Plane), mem_closedBall_zero_iff.mpr
      (mem_sphere_zero_iff_norm.mp z.2).le⟩ = outerMark negative (z, w) := by
  rw [pushOff_on_outerPiece negative w ⟨_, outerCircle_mem_outsideBase z⟩]
  rfl

theorem localSheet_eq_port (negative b : Bool) (z : SmallDisk) (w : NormalDisk)
    (a : Ports) (h : localSheet negative b z w = localPorts negative a) :
    a.1 = b ∧ (z : Plane) = (a.2.1 : Plane) ∧ w = a.2.2 := by
  have he := congrArg (KinkyPlumbing.closedRealization negative
    (by norm_num : normalRadius ≤ portRadius)) h
  rw [localSheet_realization, localPorts_realization] at he
  have hw := mem_closedBall_zero_iff.mp w.2
  rcases a with ⟨c, u, v⟩
  cases b <;> cases c
  · exact ⟨rfl, congrArg Prod.fst he, Subtype.ext (congrArg Prod.snd he)⟩
  · have hn := congrArg (fun p : KinkyPlumbing.Ambient => ‖p.2‖) he
    simp [KinkyPlumbing.signedSwap_apply, mem_sphere_zero_iff_norm.mp u.2] at hn
    norm_num [normalRadius, portRadius] at hw hn
    linarith
  · have hn := congrArg (fun p : KinkyPlumbing.Ambient => ‖p.1‖) he
    simp [KinkyPlumbing.signedSwap_apply, mem_sphere_zero_iff_norm.mp u.2] at hn
    norm_num [normalRadius, portRadius] at hw hn
    linarith
  · have hp := (KinkyPlumbing.signedSwap negative).injective he
    exact ⟨rfl, congrArg Prod.fst hp, Subtype.ext (congrArg Prod.snd hp)⟩

theorem outsidePush_eq_holePush_normal (negative b : Bool) (w v : NormalDisk)
    (x : outerPiece) (y : holePiece b)
    (h : outsidePush negative w x = holePush negative b v y) : w = v := by
  obtain ⟨a, ha, hx⟩ :=
    (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
      (localSheet negative b (holeCoordinate b y) v)
      (⟨(x.1 : Plane), x.2⟩, w)).mp h.symm
  have hv := (localSheet_eq_port negative b (holeCoordinate b y) v a ha.symm).2.2
  exact (congrArg Prod.snd hx).symm.trans hv.symm

theorem localSheet_eq_axis_same_iff (negative b : Bool) (z v : SmallDisk) (w : NormalDisk) :
    localSheet negative b z w = localAxis negative b v ↔ z = v ∧ w = normalZero := by
  rw [← (injective_closedRealization negative).eq_iff, localSheet_realization,
    localAxis_realization]
  cases b
  · change ((z : Plane), (w : Plane)) = ((v : Plane), 0) ↔ _
    constructor
    · intro h
      exact ⟨Subtype.ext (congrArg Prod.fst h), Subtype.ext (congrArg Prod.snd h)⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  · simp only [↓reduceIte, (KinkyPlumbing.signedSwap negative).injective.eq_iff]
    constructor
    · intro h
      exact ⟨Subtype.ext (congrArg Prod.fst h), Subtype.ext (congrArg Prod.snd h)⟩
    · rintro ⟨rfl, rfl⟩
      rfl

theorem localSheet_eq_axis_cross_iff (negative b : Bool) (z v : SmallDisk) (w : NormalDisk) :
    localSheet negative b z w = localAxis negative (!b) v ↔
      (z : Plane) = 0 ∧ (v : Plane) = KinkyPlumbing.planeTwist negative (w : Plane) := by
  rw [← (injective_closedRealization negative).eq_iff, localSheet_realization,
    localAxis_realization]
  cases b
  · change ((z : Plane), (w : Plane)) = KinkyPlumbing.signedSwap negative ((v : Plane), 0) ↔ _
    simp only [KinkyPlumbing.signedSwap_apply, map_zero, Prod.mk.injEq]
    constructor
    · rintro ⟨hz, hv⟩
      exact ⟨hz, by rw [hv, KinkyPlumbing.planeTwist_involutive]⟩
    · rintro ⟨hz, hv⟩
      exact ⟨hz, by rw [hv, KinkyPlumbing.planeTwist_involutive]⟩
  · change KinkyPlumbing.signedSwap negative ((z : Plane), (w : Plane)) = ((v : Plane), 0) ↔ _
    simp only [KinkyPlumbing.signedSwap_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨hv, hz⟩
      refine ⟨?_, hv.symm⟩
      apply (KinkyPlumbing.planeTwist negative).injective
      simpa using hz
    · rintro ⟨hz, hv⟩
      simp [hz, hv]

def displacedCorePoint (negative b : Bool) (w : NormalDisk) : SourceDisk :=
  sourceHolePoint b ⟨KinkyPlumbing.planeTwist negative (w : Plane), by
    rw [mem_closedBall_zero_iff, KinkyPlumbing.norm_planeTwist]
    exact (mem_closedBall_zero_iff.mp w.2).trans (by norm_num : normalRadius ≤ portRadius)⟩

theorem displacedCorePoint_mem_hole (negative b : Bool) (w : NormalDisk) :
    displacedCorePoint negative b w ∈ holePiece b := sourceHolePoint_mem_hole _ _

theorem holeCoordinate_eq_displaced_iff (negative b : Bool) (w : NormalDisk) (x : holePiece b) :
    (holeCoordinate b x : Plane) = KinkyPlumbing.planeTwist negative (w : Plane) ↔
      x.1 = displacedCorePoint negative b w := by
  change (x.1 : Plane) - GlobalSelfPlumbing.center b = _ ↔ _
  rw [sub_eq_iff_eq_add]
  rw [Subtype.ext_iff]
  change _ ↔ (x.1 : Plane) = GlobalSelfPlumbing.center b + _
  rw [add_comm]

theorem holePush_eq_core_cross_iff (negative b : Bool) (w : NormalDisk)
    (x : holePiece b) (y : holePiece (!b)) :
    holePush negative b w x = holeCore negative (!b) y ↔
      x.1 = sourceCenter b ∧ y.1 = displacedCorePoint negative (!b) w := by
  change localInclusion negative _ = localInclusion negative _ ↔ _
  rw [(isClosedEmbedding_localInclusion negative).injective.eq_iff,
    localSheet_eq_axis_cross_iff, holeCoordinate_eq_zero_iff, holeCoordinate_eq_displaced_iff]

/-- The two intersections are points of the actual quotient and lie on opposite
source sheets; these equalities do not identify a global intersection number. -/
theorem pushOff_center_eq_core (negative b : Bool) (w : NormalDisk) :
    pushOff negative w (sourceCenter b) = core negative (displacedCorePoint negative (!b) w) := by
  rw [pushOff_on_holePiece negative b w ⟨_, sourceCenter_mem_hole b⟩,
    core_on_holePiece negative (!b) ⟨_, displacedCorePoint_mem_hole negative (!b) w⟩]
  exact (holePush_eq_core_cross_iff negative b w _ _).mpr ⟨rfl, rfl⟩

theorem holePush_eq_holeCore_same_imp_zero (negative b : Bool) (w : NormalDisk)
    (x y : holePiece b) (h : holePush negative b w x = holeCore negative b y) :
    w = normalZero :=
  ((localSheet_eq_axis_same_iff negative b _ _ w).mp
    ((isClosedEmbedding_localInclusion negative).injective h)).2

/-- Complete classification of intersections in the actual global quotient.
Nonzero normal displacement meets the original core exactly on the opposite
sheet at the two original source centers. In particular no seam or outside
intersections have been omitted. -/
theorem pushOff_eq_core_iff (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (x y : SourceDisk) :
    pushOff negative w x = core negative y ↔
      ∃ b : Bool, x = sourceCenter b ∧ y = displacedCorePoint negative (!b) w := by
  have hw' : w ≠ normalZero := fun h => hw (congrArg Subtype.val h)
  constructor
  · intro h
    rcases source_cases x with hx | ⟨b, hx⟩ <;>
      rcases source_cases y with hy | ⟨c, hy⟩
    · rw [pushOff_on_outerPiece negative w ⟨x, hx⟩,
        core_on_outerPiece negative ⟨y, hy⟩] at h
      exact (hw' (congrArg Prod.snd
        ((isClosedEmbedding_outsideInclusion negative).injective h))).elim
    · rw [pushOff_on_outerPiece negative w ⟨x, hx⟩,
        core_on_holePiece negative c ⟨y, hy⟩] at h
      change outsidePush negative w ⟨x, hx⟩ = holePush negative c normalZero ⟨y, hy⟩ at h
      exact (hw' (outsidePush_eq_holePush_normal negative c w normalZero _ _ h)).elim
    · rw [pushOff_on_holePiece negative b w ⟨x, hx⟩,
        core_on_outerPiece negative ⟨y, hy⟩] at h
      change holePush negative b w ⟨x, hx⟩ = outsidePush negative normalZero ⟨y, hy⟩ at h
      exact (hw' (outsidePush_eq_holePush_normal negative b normalZero w _ _ h.symm).symm).elim
    · rw [pushOff_on_holePiece negative b w ⟨x, hx⟩,
        core_on_holePiece negative c ⟨y, hy⟩] at h
      cases b <;> cases c
      · exact (hw' (holePush_eq_holeCore_same_imp_zero negative false w _ _ h)).elim
      · exact ⟨false, (holePush_eq_core_cross_iff negative false w _ _).mp h⟩
      · exact ⟨true, (holePush_eq_core_cross_iff negative true w _ _).mp h⟩
      · exact (hw' (holePush_eq_holeCore_same_imp_zero negative true w _ _ h)).elim
  · rintro ⟨b, rfl, rfl⟩
    exact pushOff_center_eq_core negative b w

theorem pushOff_centers_ne (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    pushOff negative w (sourceCenter false) ≠ pushOff negative w (sourceCenter true) := by
  intro h
  rw [pushOff_on_holePiece negative false w ⟨_, sourceCenter_mem_hole false⟩,
    pushOff_on_holePiece negative true w ⟨_, sourceCenter_mem_hole true⟩] at h
  have he := congrArg (KinkyPlumbing.closedRealization negative
    (by norm_num : normalRadius ≤ portRadius))
      ((isClosedEmbedding_localInclusion negative).injective h)
  rw [localSheet_realization, localSheet_realization] at he
  have hn := congrArg Prod.snd he
  apply hw
  simpa [KinkyPlumbing.signedSwap_apply, holeCoordinate, sourceCenter] using hn

theorem intersection_eq_pair (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    range (pushOff negative w) ∩ range (core negative) =
      {pushOff negative w (sourceCenter false), pushOff negative w (sourceCenter true)} := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨b, rfl, _⟩ := (pushOff_eq_core_iff negative w hw x y).mp hy.symm
    cases b <;> simp
  · intro hp
    rcases mem_insert_iff.mp hp with rfl | hp
    · exact ⟨⟨_, rfl⟩, ⟨_, (pushOff_center_eq_core negative false w).symm⟩⟩
    · have he := mem_singleton_iff.mp hp
      subst p
      exact ⟨⟨_, rfl⟩, ⟨_, (pushOff_center_eq_core negative true w).symm⟩⟩

/-- Joint continuity includes the zero section and all normal directions of the
closed normal disk; the choice of source piece is independent of the normal. -/
theorem continuous_pushOff_joint (negative : Bool) :
    Continuous (fun p : SourceDisk × NormalDisk => pushOff negative p.2 p.1) := by
  let A : Set (SourceDisk × NormalDisk) := Prod.fst ⁻¹' outerPiece
  let B (b : Bool) : Set (SourceDisk × NormalDisk) := Prod.fst ⁻¹' holePiece b
  have ha : IsClosed A := isClosed_outerPiece.preimage continuous_fst
  have hb (b : Bool) : IsClosed (B b) := (isClosed_holePiece b).preimage continuous_fst
  have hcover : A ∪ B false ∪ B true = univ := by
    change (Prod.fst ⁻¹' outerPiece) ∪ (Prod.fst ⁻¹' holePiece false) ∪
      (Prod.fst ⁻¹' holePiece true) = univ
    rw [← preimage_union, ← preimage_union, closedPieces_cover, preimage_univ]
  have ho : ContinuousOn (fun p : SourceDisk × NormalDisk => pushOff negative p.2 p.1) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hco : Continuous (fun p : A => outsidePush negative p.1.2 ⟨p.1.1, p.2⟩) :=
      (isClosedEmbedding_outsideInclusion negative).continuous.comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val))
    exact hco.congr (fun p => (pushOff_on_outerPiece negative p.1.2 ⟨p.1.1, p.2⟩).symm)
  have hh (b : Bool) : ContinuousOn
      (fun p : SourceDisk × NormalDisk => pushOff negative p.2 p.1) (B b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcoord : Continuous (fun p : B b => holeCoordinate b ⟨p.1.1, p.2⟩) :=
      (continuous_holeCoordinate b).comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    have hch : Continuous (fun p : B b => holePush negative b p.1.2 ⟨p.1.1, p.2⟩) :=
      (isClosedEmbedding_localInclusion negative).continuous.comp
        ((continuous_localSheet negative b).comp
          (hcoord.prodMk (continuous_snd.comp continuous_subtype_val)))
    exact hch.congr (fun p => (pushOff_on_holePiece negative b p.1.2 ⟨p.1.1, p.2⟩).symm)
  rw [← continuousOn_univ, ← hcover]
  exact (ho.union_of_isClosed (hh false) ha (hb false)).union_of_isClosed
    (hh true) (ha.union (hb false)) (hb true)

end Poincare4D.GlobalPlumbingPushOff
