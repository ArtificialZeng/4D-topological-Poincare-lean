import TopChunkTarget
import Mathlib.Topology.Homeomorph.Lemmas
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
namespace Poincare4D.Section10H6
open Section10Skeleton ProperCobordism
open DifferentialGeometry.Topology (Disk)
open CompactTriadInterface (Handle Foot FreeFace sphereDisk)
variable {P : Type} [TopologicalSpace P] {U : Opens P}

/-- The actual carrier of one matched pair. -/
def pairCarrier {Z : RelTriad U} (D : CancellingPresentation Z) (k : Fin D.three) : Set (W U) :=
  range (fun q : Handle 2 => D.cell2 (D.matching k,q)) ∪
    range (fun q : Handle 3 => D.cell3 (k,q))

/-- The explicit crossing relation, including its diagonal and reverse. -/
def pairRelation {Z : RelTriad U} (D : CancellingPresentation Z) (k : Fin D.three) :
    Handle 2 ⊕ Handle 3 → Handle 2 ⊕ Handle 3 → Prop
  | .inl p, .inl q => p = q
  | .inr p, .inr q => p = q
  | .inl p, .inr q => ∃ c a : Disk 2,
      p = (c,sphereDisk (D.along k a)) ∧ q = (sphereDisk (D.across k c),a)
  | .inr q, .inl p => ∃ c a : Disk 2,
      p = (c,sphereDisk (D.along k a)) ∧ q = (sphereDisk (D.across k c),a)

/-- Each summand maps by its own frozen characteristic map. -/
def pairMap {Z : RelTriad U} (D : CancellingPresentation Z) (k : Fin D.three) :
    Handle 2 ⊕ Handle 3 → W U :=
  Sum.elim (fun q => D.cell2 (D.matching k,q)) (fun q => D.cell3 (k,q))

theorem pairRelation_iff {Z : RelTriad U} (D : CancellingPresentation Z) (k : Fin D.three)
    (x y : Handle 2 ⊕ Handle 3) : pairRelation D k x y ↔ pairMap D k x = pairMap D k y := by
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      change p = q ↔ D.cell2 (D.matching k,p) = D.cell2 (D.matching k,q)
      exact ⟨fun h => h ▸ rfl, fun h => (Prod.mk.inj (D.cell2_embedding.injective h)).2⟩
    | inr q =>
      constructor
      · rintro ⟨c,a,rfl,rfl⟩
        exact (D.crossing k c a).symm
      · intro h
        obtain ⟨_,c,a,hq,hp⟩ := D.crossing_only k q (D.matching k) p h.symm
        exact ⟨c,a,hp,hq⟩
  | inr q =>
    cases y with
    | inl p =>
      constructor
      · rintro ⟨c,a,rfl,rfl⟩
        exact D.crossing k c a
      · intro h
        obtain ⟨_,c,a,hq,hp⟩ := D.crossing_only k q (D.matching k) p h
        exact ⟨c,a,hp,hq⟩
    | inr p =>
      change q = p ↔ D.cell3 (k,q) = D.cell3 (k,p)
      exact ⟨fun h => h ▸ rfl, fun h => (Prod.mk.inj (D.cell3_embedding.injective h)).2⟩

def pairSetoid {Z : RelTriad U} (D : CancellingPresentation Z) (k : Fin D.three) :
    Setoid (Handle 2 ⊕ Handle 3) where
  r := pairRelation D k
  iseqv := ⟨fun x => (pairRelation_iff D k x x).2 rfl,
    fun {x y} h => (pairRelation_iff D k y x).2 ((pairRelation_iff D k x y).1 h).symm,
    fun {x y z} h h' => (pairRelation_iff D k x z).2
      (((pairRelation_iff D k x y).1 h).trans ((pairRelation_iff D k y z).1 h'))⟩

def pairInto {Z : RelTriad U} (D : CancellingPresentation Z) (k : Fin D.three) :
    Handle 2 ⊕ Handle 3 → pairCarrier D k := fun x => ⟨pairMap D k x, by
  cases x with
  | inl p => exact Or.inl ⟨p,rfl⟩
  | inr q => exact Or.inr ⟨q,rfl⟩⟩

theorem pairInto_continuous {Z : RelTriad U} (D : CancellingPresentation Z) (k : Fin D.three) :
    Continuous (pairInto D k) := by
  apply Continuous.subtype_mk
  apply continuous_sum_dom.2
  exact ⟨D.cell2.continuous.comp (continuous_const.prodMk continuous_id),
    D.cell3.continuous.comp (continuous_const.prodMk continuous_id)⟩

def pairQuotientMap {Z : RelTriad U} (D : CancellingPresentation Z) (k : Fin D.three) :
    Quotient (pairSetoid D k) → pairCarrier D k :=
  Quotient.lift (pairInto D k) (fun x y h => Subtype.ext ((pairRelation_iff D k x y).1 h))

theorem pairQuotientMap_bijective {Z : RelTriad U} (D : CancellingPresentation Z)
    (k : Fin D.three) : Bijective (pairQuotientMap D k) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y =>
        intro h
        apply Quotient.sound
        exact (pairRelation_iff D k x y).2 (congrArg Subtype.val h)
  · rintro ⟨x,hx⟩
    rcases hx with ⟨p,rfl⟩ | ⟨q,rfl⟩
    · exact ⟨Quotient.mk _ (.inl p),rfl⟩
    · exact ⟨Quotient.mk _ (.inr q),rfl⟩

/-- The point-set quotient homeomorphism; no pair-model geometry is assumed. -/
def pairHomeomorph [T2Space P] {Z : RelTriad U} (D : CancellingPresentation Z)
    (k : Fin D.three) : Quotient (pairSetoid D k) ≃ₜ pairCarrier D k :=
  (pairInto_continuous D k).quotient_lift _ |>.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (pairQuotientMap D k) (pairQuotientMap_bijective D k))

@[simp] theorem pairHomeomorph_inl [T2Space P] {Z : RelTriad U} (D : CancellingPresentation Z)
    (k : Fin D.three) (p : Handle 2) :
    (pairHomeomorph D k (Quotient.mk _ (.inl p))).val = D.cell2 (D.matching k,p) := rfl
@[simp] theorem pairHomeomorph_inr [T2Space P] {Z : RelTriad U} (D : CancellingPresentation Z)
    (k : Fin D.three) (q : Handle 3) :
    (pairHomeomorph D k (Quotient.mk _ (.inr q))).val = D.cell3 (k,q) := rfl

theorem pairCarrier_disjoint {Z : RelTriad U} (D : CancellingPresentation Z)
    {k l : Fin D.three} (hkl : k ≠ l) : Disjoint (pairCarrier D k) (pairCarrier D l) := by
  rw [Set.disjoint_left]
  rintro x (⟨p,rfl⟩ | ⟨q,rfl⟩) (⟨p',h⟩ | ⟨q',h⟩)
  · exact hkl (D.matching.injective (Prod.mk.inj (D.cell2_embedding.injective h.symm)).1)
  · exact hkl (D.matching.injective (D.crossing_only l q' (D.matching k) p h).1)
  · exact hkl (D.matching.injective (D.crossing_only k q (D.matching l) p' h.symm).1.symm)
  · exact hkl (Prod.mk.inj (D.cell3_embedding.injective h.symm)).1

/-- The three-foot left on the collar after removing the open crossing box. -/
def threeExposedFoot {Z : RelTriad U} (D : CancellingPresentation Z) (k : Fin D.three) :
    Set (Handle 3) := Foot 3 \ {q | ∃ c a : Disk 2,
      ‖c.val‖ < 1 ∧ q = (sphereDisk (D.across k c),a)}

theorem three_mem_base_iff {Z : RelTriad U} (D : CancellingPresentation Z)
    (k : Fin D.three) (q : Handle 3) :
    D.cell3 (k,q) ∈ range D.baseMap ↔ q ∈ threeExposedFoot D k := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨(D.cell3_base (k,q) b hb.symm).1, ?_⟩
    rintro ⟨c,a,hc,hq⟩
    have heq : D.cell2 (D.matching k,(c,sphereDisk (D.along k a))) = D.baseMap b :=
      (D.crossing k c a).symm.trans (hq ▸ hb.symm)
    have hnorm : ‖c.val‖ = 1 := (D.cell2_base _ b heq).1
    exact (ne_of_lt hc) hnorm
  · rintro ⟨hq,hn⟩
    rcases D.foot3 (k,q) hq with hb | ⟨⟨j,p⟩,hp⟩
    · exact hb
    · obtain ⟨hj,c,a,hq',hp'⟩ := D.crossing_only k q j p hp.symm
      have hle : ‖c.val‖ ≤ 1 := by
        have h := c.property
        change dist c.val 0 ≤ 1 at h
        simpa only [dist_zero_right] using h
      have hnot : ¬ ‖c.val‖ < 1 := fun h => hn ⟨c,a,h,hq'⟩
      have hn1 : ‖c.val‖ = 1 := le_antisymm hle (le_of_not_gt hnot)
      have hfoot : p ∈ Foot 2 := by rw [hp']; exact hn1
      exact hp ▸ D.foot2 (j,p) hfoot

/-- The attaching set of a matched pair, with the open crossing removed. -/
def pairFeet {Z : RelTriad U} (D : CancellingPresentation Z) (k : Fin D.three) : Set (W U) :=
  (fun p : Handle 2 => D.cell2 (D.matching k,p)) '' Foot 2 ∪
    (fun q : Handle 3 => D.cell3 (k,q)) '' threeExposedFoot D k

theorem pairCarrier_inter_base {Z : RelTriad U} (D : CancellingPresentation Z)
    (k : Fin D.three) : pairCarrier D k ∩ range D.baseMap = pairFeet D k := by
  ext x
  constructor
  · rintro ⟨(⟨p,rfl⟩ | ⟨q,rfl⟩),hb⟩
    · obtain ⟨b,hb⟩ := hb
      exact Or.inl ⟨p,(D.cell2_base _ b hb.symm).1,rfl⟩
    · exact Or.inr ⟨q,(three_mem_base_iff D k q).1 hb,rfl⟩
  · rintro (⟨p,hp,rfl⟩ | ⟨q,hq,rfl⟩)
    · exact ⟨Or.inl ⟨p,rfl⟩,D.foot2 (D.matching k,p) hp⟩
    · exact ⟨Or.inr ⟨q,rfl⟩,(three_mem_base_iff D k q).2 hq⟩

theorem pair_base_top_off_side {Z : RelTriad U} (D : CancellingPresentation Z)
    (k : Fin D.three) (b : Z.lower × unitInterval) (hb : D.baseMap b ∈ pairCarrier D k) :
    b.2 = 1 ∧ b.1.val ∉ Z.side := by
  rcases hb with ⟨p,hp⟩ | ⟨q,hq⟩
  · exact (D.cell2_base _ b hp).2
  · exact (D.cell3_base _ b hq).2

theorem pairCarrier_isCompact {Z : RelTriad U} (D : CancellingPresentation Z)
    (k : Fin D.three) : IsCompact (pairCarrier D k) :=
  (isCompact_range (D.cell2.continuous.comp (continuous_const.prodMk continuous_id))).union
    (isCompact_range (D.cell3.continuous.comp (continuous_const.prodMk continuous_id)))
end Poincare4D.Section10H6
