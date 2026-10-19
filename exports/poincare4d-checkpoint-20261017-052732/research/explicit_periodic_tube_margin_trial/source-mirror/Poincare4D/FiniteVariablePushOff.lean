import Poincare4D.FinitePushOffFibers

/-! Actual intersections of a variable bounded normal section: its diagonal
zeros and exactly two opposite-sheet crossings per kink. Whole-hole constant
values are used only where needed to separate the actual image points. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteNormalPushOff
open Set Metric Topology Function
open GlobalSelfPlumbing (Plane normalRadius)
open GlobalPlumbingCore (normalZero)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkCore
open FiniteKinkPorts (Label)
variable {n : ℕ}

theorem sectionPush_eq_core_iff (sign : Fin n → Bool) (σ : C(SourceDisk n, NormalDisk))
    (w : NormalDisk) (hw : (w : Plane) ≠ 0) (hc : ∀ a, σ (sourceCenter a) = w)
    (x y : SourceDisk n) :
    sectionPush sign σ x = coreDisk sign y ↔
      (x = y ∧ (σ x : Plane) = 0) ∨
        ∃ a : Label n, x = sourceCenter a ∧ y = displacedCorePoint sign (a.1, !a.2) w := by
  constructor
  · intro h
    by_cases hx : (σ x : Plane) = 0
    · rw [sectionPush_eq_core_of_zero sign σ x hx] at h
      rcases (core_eq_iff sign x y).mp h with he | ⟨k, b, he, _⟩
      · exact Or.inl ⟨he, hx⟩
      · subst x
        rw [hc (k, b)] at hx
        exact (hw hx).elim
    · obtain ⟨a, ha, hy⟩ := (pushOff_eq_core_iff sign (σ x) hx x y).mp h
      subst x
      rw [hc a] at hy
      exact Or.inr ⟨a, rfl, hy⟩
  · rintro (⟨rfl, hx⟩ | ⟨a, rfl, rfl⟩)
    · exact sectionPush_eq_core_of_zero sign σ _ hx
    · rw [sectionPush_apply, hc a]
      exact pushOff_center_eq_core sign a w

theorem intersection_eq_zeros_union_crossings (sign : Fin n → Bool)
    (σ : C(SourceDisk n, NormalDisk)) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hc : ∀ a, σ (sourceCenter a) = w) :
    range (sectionPush sign σ) ∩ range (coreDisk sign) =
      coreDisk sign '' {x | (σ x : Plane) = 0} ∪ range (crossing sign w) := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    rcases (sectionPush_eq_core_iff sign σ w hw hc x y).mp hy.symm with
      ⟨he, hz⟩ | ⟨a, rfl, _⟩
    · exact Or.inl ⟨x, hz, (sectionPush_eq_core_of_zero sign σ x hz).symm⟩
    · exact Or.inr ⟨a, by simp [crossing, hc a]⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨⟨x, sectionPush_eq_core_of_zero sign σ x hx⟩, ⟨x, rfl⟩⟩
    · exact ⟨⟨sourceCenter a, by simp [crossing, hc a]⟩,
        ⟨_, (pushOff_center_eq_core sign a w).symm⟩⟩

theorem zero_ne_center (σ : C(SourceDisk n, NormalDisk)) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0) (hc : ∀ a, σ (sourceCenter a) = w)
    (x : SourceDisk n) (hx : (σ x : Plane) = 0) (a : Label n) : x ≠ sourceCenter a := by
  rintro rfl
  rw [hc a] at hx
  exact hw hx

theorem core_injOn_zeros (sign : Fin n → Bool) (σ : C(SourceDisk n, NormalDisk))
    (w : NormalDisk) (hw : (w : Plane) ≠ 0) (hc : ∀ a, σ (sourceCenter a) = w) :
    InjOn (coreDisk sign) {x | (σ x : Plane) = 0} := by
  intro x hx y _ h
  rcases (core_eq_iff sign x y).mp h with he | ⟨k, b, he, _⟩
  · exact he
  · exact (zero_ne_center σ w hw hc x hx (k, b) he).elim

theorem core_zero_ne_crossing (sign : Fin n → Bool) (σ : C(SourceDisk n, NormalDisk))
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a x, x ∈ holePiece a → σ x = w)
    (x : SourceDisk n) (hx : (σ x : Plane) = 0) (a : Label n) :
    coreDisk sign x ≠ crossing sign w a := by
  intro he
  obtain ⟨b, _, hxb⟩ := (pushOff_eq_core_iff sign w hw (sourceCenter a) x).mp he.symm
  subst x
  rw [hh (b.1, !b.2) _ (displacedCorePoint_mem_hole sign (b.1, !b.2) w)] at hx
  exact hw hx

theorem disjoint_zero_image_crossings (sign : Fin n → Bool) (σ : C(SourceDisk n, NormalDisk))
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a x, x ∈ holePiece a → σ x = w) :
    Disjoint (coreDisk sign '' {x | (σ x : Plane) = 0}) (range (crossing sign w)) := by
  rw [disjoint_left]
  rintro p ⟨x, hx, rfl⟩ ⟨a, ha⟩
  exact core_zero_ne_crossing sign σ w hw hh x hx a ha.symm

theorem finite_intersections (sign : Fin n → Bool) (σ : C(SourceDisk n, NormalDisk))
    (w : NormalDisk) (hw : (w : Plane) ≠ 0) (hc : ∀ a, σ (sourceCenter a) = w)
    (hz : ({x | (σ x : Plane) = 0} : Set (SourceDisk n)).Finite) :
    (range (sectionPush sign σ) ∩ range (coreDisk sign)).Finite := by
  rw [intersection_eq_zeros_union_crossings sign σ w hw hc]
  exact (hz.image _).union (finite_range _)

theorem ncard_intersections (sign : Fin n → Bool) (σ : C(SourceDisk n, NormalDisk))
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a x, x ∈ holePiece a → σ x = w)
    (hz : ({x | (σ x : Plane) = 0} : Set (SourceDisk n)).Finite) :
    (range (sectionPush sign σ) ∩ range (coreDisk sign)).ncard =
      ({x | (σ x : Plane) = 0} : Set (SourceDisk n)).ncard + 2 * n := by
  have hc (a : Label n) : σ (sourceCenter a) = w := hh a _ (sourceCenter_mem_hole a)
  rw [intersection_eq_zeros_union_crossings sign σ w hw hc,
    ncard_union_eq (disjoint_zero_image_crossings sign σ w hw hh) (hz.image _) (finite_range _),
    (core_injOn_zeros sign σ w hw hc).ncard_image, crossings_ncard sign w hw]

/-- The zero-kink case needs no chosen nonzero reference normal. -/
theorem sectionPush_eq_core_iff_zero (sign : Fin 0 → Bool)
    (σ : C(SourceDisk 0, NormalDisk)) (x y : SourceDisk 0) :
    sectionPush sign σ x = coreDisk sign y ↔ x = y ∧ (σ x : Plane) = 0 := by
  have hx : x ∈ outerPiece 0 := by
    rcases source_cases x with h | ⟨⟨k, _⟩, _⟩
    · exact h
    · exact Fin.elim0 k
  have hy : y ∈ outerPiece 0 := by
    rcases source_cases y with h | ⟨⟨k, _⟩, _⟩
    · exact h
    · exact Fin.elim0 k
  constructor
  · intro h
    rw [sectionPush_apply, pushOff_on_outerPiece sign (σ x) ⟨x, hx⟩,
      core_on_outerPiece sign ⟨y, hy⟩] at h
    have he := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h
    refine ⟨?_, congrArg (fun p : FiniteKinkPorts.Outside 0 => (p.2 : Plane)) he⟩
    apply Subtype.ext
    exact congrArg (fun p : FiniteKinkPorts.Outside 0 => (p.1 : Plane)) he
  · rintro ⟨rfl, hx⟩
    exact sectionPush_eq_core_of_zero sign σ x hx

end Poincare4D.FiniteNormalPushOff
