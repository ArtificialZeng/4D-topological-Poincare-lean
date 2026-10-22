import Poincare4D.FiniteNormalPushOff

/-! Complete source-pair intersections for nonzero constant displacement
of every finite signed plumbing. All global quotient and seam cases are
checked; the only intersections are on the opposite sheet of each kink. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteNormalPushOff
open Set Metric Topology Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane portRadius normalRadius)
open GlobalPlumbingCore (normalZero)
open GlobalPlumbingPushOff (NormalDisk localSheet)
open FiniteKinkCore
open FiniteKinkPorts (Label)
variable {n : ℕ}

def sourceHolePoint (a : Label n) (z : SmallDisk) : SourceDisk n :=
  ⟨FiniteKinkPorts.center a + (z : Plane), by
    rw [mem_closedBall_zero_iff]
    have ht := norm_add_le (FiniteKinkPorts.center a) (z : Plane)
    have hc := FiniteKinkPorts.norm_center_le a
    have hz := mem_closedBall_zero_iff.mp z.property
    norm_num [portRadius] at hz
    dsimp [FiniteKinkPorts.outerRadius]
    linarith⟩

theorem sourceHolePoint_mem_hole (a : Label n) (z : SmallDisk) :
    sourceHolePoint a z ∈ holePiece a := by
  change dist (FiniteKinkPorts.center a + (z : Plane)) (FiniteKinkPorts.center a) ≤ portRadius
  rw [dist_eq_norm, add_sub_cancel_left]
  exact mem_closedBall_zero_iff.mp z.property

def displacedCorePoint (sign : Fin n → Bool) (a : Label n) (w : NormalDisk) : SourceDisk n :=
  sourceHolePoint a ⟨KinkyPlumbing.planeTwist (sign a.1) (w : Plane), by
    rw [mem_closedBall_zero_iff, KinkyPlumbing.norm_planeTwist]
    exact (mem_closedBall_zero_iff.mp w.property).trans (by norm_num : normalRadius ≤ portRadius)⟩

theorem displacedCorePoint_mem_hole (sign : Fin n → Bool) (a : Label n) (w : NormalDisk) :
    displacedCorePoint sign a w ∈ holePiece a := sourceHolePoint_mem_hole _ _

theorem holeCoordinate_eq_displaced_iff (sign : Fin n → Bool) (a : Label n)
    (w : NormalDisk) (x : holePiece a) :
    (holeCoordinate a x : Plane) = KinkyPlumbing.planeTwist (sign a.1) (w : Plane) ↔
      x.1 = displacedCorePoint sign a w := by
  change (x.1 : Plane) - FiniteKinkPorts.center a = _ ↔ _
  rw [sub_eq_iff_eq_add, Subtype.ext_iff]
  change _ ↔ (x.1 : Plane) = FiniteKinkPorts.center a + _
  rw [add_comm]

theorem outsidePush_eq_holePush_normal (sign : Fin n → Bool) (a : Label n)
    (w v : NormalDisk) (x : outerPiece n) (y : holePiece a)
    (h : outsidePush sign w x = holePush sign a v y) : w = v := by
  obtain ⟨p, hp, hx⟩ :=
    (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
      FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n)
      (⟨a.1, localSheet (sign a.1) a.2 (holeCoordinate a y) v⟩ :
        FiniteKinkPlumbing.LocalPatches sign) (⟨(x.1 : Plane), x.2⟩, w)).mp h.symm
  rcases a with ⟨k, b⟩
  rcases p with ⟨⟨j, c⟩, q⟩
  have hj : j = k := congrArg Sigma.fst hp
  subst j
  have hs : localSheet (sign k) b (holeCoordinate (k, b) y) v =
      GlobalSelfPlumbing.localPorts (sign k) (c, q) := (eq_of_heq (Sigma.mk.inj hp).2).symm
  have hv := (GlobalPlumbingPushOff.localSheet_eq_port (sign k) b
    (holeCoordinate (k, b) y) v (c, q) hs).2.2
  exact (congrArg Prod.snd hx).symm.trans hv.symm

theorem holePush_eq_core_cross_iff (sign : Fin n → Bool) (k : Fin n) (b : Bool)
    (w : NormalDisk) (x : holePiece (k, b)) (y : holePiece (k, !b)) :
    holePush sign (k, b) w x = holeCore sign (k, !b) y ↔
      x.1 = sourceCenter (k, b) ∧ y.1 = displacedCorePoint sign (k, !b) w := by
  change FiniteKinkPlumbing.localInclusion sign k _ =
    FiniteKinkPlumbing.localInclusion sign k _ ↔ _
  rw [(FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k).injective.eq_iff,
    GlobalPlumbingPushOff.localSheet_eq_axis_cross_iff,
    holeCoordinate_eq_zero_iff, holeCoordinate_eq_displaced_iff]

theorem pushOff_center_eq_core (sign : Fin n → Bool) (a : Label n) (w : NormalDisk) :
    pushOff sign w (sourceCenter a) = coreDisk sign (displacedCorePoint sign (a.1, !a.2) w) := by
  rcases a with ⟨k, b⟩
  rw [pushOff_on_holePiece sign (k, b) w ⟨_, sourceCenter_mem_hole (k, b)⟩,
    core_on_holePiece sign (k, !b) ⟨_, displacedCorePoint_mem_hole sign (k, !b) w⟩]
  exact (holePush_eq_core_cross_iff sign k b w _ _).mpr ⟨rfl, rfl⟩

/-- All four types of global source-piece pairs are included. -/
theorem pushOff_eq_core_iff (sign : Fin n → Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (x y : SourceDisk n) :
    pushOff sign w x = coreDisk sign y ↔
      ∃ a : Label n, x = sourceCenter a ∧ y = displacedCorePoint sign (a.1, !a.2) w := by
  have hw' : w ≠ normalZero := fun h => hw (congrArg Subtype.val h)
  constructor
  · intro h
    rcases source_cases x with hx | ⟨a, hx⟩ <;> rcases source_cases y with hy | ⟨b, hy⟩
    · rw [pushOff_on_outerPiece sign w ⟨x, hx⟩, core_on_outerPiece sign ⟨y, hy⟩] at h
      exact (hw' (congrArg Prod.snd
        ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h))).elim
    · rw [pushOff_on_outerPiece sign w ⟨x, hx⟩, core_on_holePiece sign b ⟨y, hy⟩] at h
      change outsidePush sign w ⟨x, hx⟩ = holePush sign b normalZero ⟨y, hy⟩ at h
      exact (hw' (outsidePush_eq_holePush_normal sign b w normalZero _ _ h)).elim
    · rw [pushOff_on_holePiece sign a w ⟨x, hx⟩, core_on_outerPiece sign ⟨y, hy⟩] at h
      change holePush sign a w ⟨x, hx⟩ = outsidePush sign normalZero ⟨y, hy⟩ at h
      exact (hw' (outsidePush_eq_holePush_normal sign a normalZero w _ _ h.symm).symm).elim
    · rw [pushOff_on_holePiece sign a w ⟨x, hx⟩, core_on_holePiece sign b ⟨y, hy⟩] at h
      have he : (⟨a.1, localSheet (sign a.1) a.2 (holeCoordinate a ⟨x, hx⟩) w⟩ :
          FiniteKinkPlumbing.LocalPatches sign) =
          ⟨b.1, GlobalPlumbingCore.localAxis (sign b.1) b.2 (holeCoordinate b ⟨y, hy⟩)⟩ :=
        (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective h
      rcases a with ⟨k, s⟩
      rcases b with ⟨j, t⟩
      have hkj : k = j := congrArg Sigma.fst he
      subst j
      have hs := eq_of_heq (Sigma.mk.inj he).2
      cases s <;> cases t
      · exact (hw' ((GlobalPlumbingPushOff.localSheet_eq_axis_same_iff (sign k) false _ _ w).mp hs).2).elim
      · exact ⟨(k, false), (holePush_eq_core_cross_iff sign k false w _ _).mp h⟩
      · exact ⟨(k, true), (holePush_eq_core_cross_iff sign k true w _ _).mp h⟩
      · exact (hw' ((GlobalPlumbingPushOff.localSheet_eq_axis_same_iff (sign k) true _ _ w).mp hs).2).elim
  · rintro ⟨a, rfl, rfl⟩
    exact pushOff_center_eq_core sign a w

def crossing (sign : Fin n → Bool) (w : NormalDisk) (a : Label n) :
    FiniteKinkPlumbing.Space sign := pushOff sign w (sourceCenter a)

theorem crossing_injective (sign : Fin n → Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    Injective (crossing sign w) := by
  rintro ⟨k, b⟩ ⟨j, c⟩ h
  change pushOff sign w (sourceCenter (k, b)) = pushOff sign w (sourceCenter (j, c)) at h
  rw [pushOff_on_holePiece sign (k, b) w ⟨_, sourceCenter_mem_hole (k, b)⟩,
    pushOff_on_holePiece sign (j, c) w ⟨_, sourceCenter_mem_hole (j, c)⟩] at h
  have he : (⟨k, localSheet (sign k) b (holeCoordinate (k, b)
      ⟨_, sourceCenter_mem_hole (k, b)⟩) w⟩ : FiniteKinkPlumbing.LocalPatches sign) =
      ⟨j, localSheet (sign j) c (holeCoordinate (j, c) ⟨_, sourceCenter_mem_hole (j, c)⟩) w⟩ :=
    (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective h
  have hkj : k = j := congrArg Sigma.fst he
  subst j
  have hs := congrArg (KinkyPlumbing.closedRealization (sign k)
    (by norm_num : normalRadius ≤ portRadius)) (eq_of_heq (Sigma.mk.inj he).2)
  rw [GlobalPlumbingPushOff.localSheet_realization, GlobalPlumbingPushOff.localSheet_realization] at hs
  cases b <;> cases c
  · rfl
  · apply (hw ?_).elim
    have hz := congrArg Prod.snd hs
    simpa [KinkyPlumbing.signedSwap_apply, holeCoordinate, sourceCenter] using hz
  · apply (hw ?_).elim
    have hz := congrArg Prod.snd hs.symm
    simpa [KinkyPlumbing.signedSwap_apply, holeCoordinate, sourceCenter] using hz
  · rfl

theorem intersection_eq_crossings (sign : Fin n → Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    range (pushOff sign w) ∩ range (coreDisk sign) = range (crossing sign w) := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨a, rfl, _⟩ := (pushOff_eq_core_iff sign w hw x y).mp hy.symm
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨sourceCenter a, rfl⟩, ⟨_, (pushOff_center_eq_core sign a w).symm⟩⟩

theorem crossings_ncard (sign : Fin n → Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    (range (crossing sign w)).ncard = 2 * n := by
  rw [ncard_range_of_injective (crossing_injective sign w hw)]
  simp [FiniteKinkPorts.Label, Nat.mul_comm]

end Poincare4D.FiniteNormalPushOff
