import H2FSanityR2

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open H1.Handle
open H1.Handle.H1F (anchoredOriginalRealization)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {O : AnchoredOutput seed}

/-- The choice is on H1's buffered sequence and keeps the optional H6 adjacency. -/
theorem e1a_selection (O : AnchoredOutput seed) :
    ∃ w : Windows O, E1SelectionR2 w ∧ H6ConsecutiveWindows w :=
  e1R2_arithmetic_exists O

def e1aWindows (O : AnchoredOutput seed) : Windows O :=
  Classical.choose (e1a_selection O)

theorem e1a_selection_holds (O : AnchoredOutput seed) : E1SelectionR2 (e1aWindows O) :=
  (Classical.choose_spec (e1a_selection O)).1

theorem e1a_consecutive (O : AnchoredOutput seed) : H6ConsecutiveWindows (e1aWindows O) :=
  (Classical.choose_spec (e1a_selection O)).2

/-- The anchored H1 producer supplies the exact input of this selection. -/
theorem e1a_selection_at_anchored_seed (seed : OriginalRealization U) :
    let R := anchoredOriginalRealization seed
    i3GeometryW R → i4GeometryWR21 R → i5GeometryW R →
      ∃ O : AnchoredOutput seed, E1SelectionR2 (e1aWindows O) := by
  intro R i3 i4 i5
  obtain ⟨O⟩ := H1FC.h1Target_of_i3_i4_i5 seed i3 i4 i5
  exact ⟨O, e1a_selection_holds O⟩

theorem e1a_raw_sandwich {w : Windows O} {a b l h : ℕ}
    (hl : l ≤ a) (hh : b ≤ h) :
    tail w a \ interior (tail w b) ⊆ tail w l \ interior (tail w h) :=
  fun _ hx => ⟨tail_antitone (O := O) hl hx.1,
    fun hy => hx.2 (interior_mono (tail_antitone (O := O) hh) hy)⟩

theorem e1a_core_in {Z : RelTriad U} (C : CoreData Z) :
    C.canonical.carrier ⊆ Z.carrier := by
  rintro _ ⟨x, rfl⟩
  rw [← C.opening.push_zero]
  exact C.opening.push_in 0 x

theorem e1a_between_of_whole {w : Windows O} {B X Z : RelTriad U} (i : ℕ)
    (b : CoreData B) (x : CoreData X)
    (hb : B.carrier ⊆ Z.carrier) (hx : X.carrier = closure (Z.carrier \ B.carrier))
    (hZ : Z.carrier ⊆ tail w (w.low i) \ interior (tail w (w.high i))) :
    E1Between w i b x := by
  have hXZ : X.carrier ⊆ Z.carrier := by
    rw [hx]
    exact closure_minimal sdiff_subset Z.compact.isClosed
  exact ⟨(e1a_core_in b).trans (hb.trans hZ), (e1a_core_in x).trans (hXZ.trans hZ)⟩

/-- Eventual lower-tail containment of a fixed family in the anchored end. -/
def EscapesRawTails (O : AnchoredOutput seed) (C : ℕ → Set (W U)) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ i, N ≤ i → C i ⊆ O.ends.raw.tail c

theorem e1a_raw_whole_escapes {w : Windows O} (hw : E1SelectionR2 w) :
    EscapesRawTails O w.whole := by
  intro c
  refine ⟨c, fun i hi => ?_⟩
  exact sdiff_subset.trans (tail_antitone (O := O) (hi.trans ((e1_first_strict hw.1).id_le i)))

theorem e1a_high_exists {C : Set (W U)} (hC : IsCompact C) (b : ℕ) :
    ∃ h ≥ b, C ⊆ (O.ends.raw.tail h)ᶜ := by
  obtain ⟨m, hm⟩ := O.ends.raw.cofinal C hC
  exact ⟨max b m, le_max_left _ _, fun _ hx hy =>
    Set.disjoint_left.mp hm hx (tail_antitone (O := O) (le_max_right b m) hy)⟩

/-- Rechoose only the provenance bracket of fixed cuts. The compact carrier
family admits such a bracket exactly when it eventually lies in every raw tail. -/
theorem e1a_rebracket_iff {w : Windows O} (hw : E1SelectionR2 w)
    (C : ℕ → Set (W U)) (hC : ∀ i, IsCompact (C i)) :
    (∃ v : Windows O, v.select = w.select ∧ v.middle = w.middle ∧ v.finish = w.finish ∧
      E1SelectionR2 v ∧
      ∀ i, C i ⊆ tail v (v.low i) \ interior (tail v (v.high i))) ↔ EscapesRawTails O C := by
  constructor
  · rintro ⟨v, _, _, _, hv, hc⟩ c
    obtain ⟨N, hN⟩ := hv.1.2.2.2.2 c
    exact ⟨N, fun i hi x hx => tail_antitone (O := O) (hN i hi) (hc i hx).1⟩
  · intro hescape
    classical
    have h0 (i : ℕ) : C i ⊆ tail w 0 := by
      simp [O.ends.raw.zero]
    choose high hhigh hdisj using fun i => e1a_high_exists (O := O) (hC i) (w.finish i)
    let low (i : ℕ) := Nat.findGreatest (fun c => C i ⊆ tail w c) (w.first i)
    let v : Windows O := { w with low := low, high := high }
    refine ⟨v, rfl, rfl, rfl, ⟨⟨hw.1.1, hw.1.2.1, hw.1.2.2.1, ?_, ?_⟩, hw.2⟩, ?_⟩
    · exact fun i => ⟨Nat.findGreatest_le _, hhigh i⟩
    · intro c
      obtain ⟨N, hN⟩ := hescape c
      refine ⟨max N c, fun i hi => ?_⟩
      apply Nat.le_findGreatest
      · exact (le_max_right N c).trans (hi.trans ((e1_first_strict hw.1).id_le i))
      · exact hN i ((le_max_left N c).trans hi)
    · intro i x hx
      have hl : C i ⊆ tail w (low i) := Nat.findGreatest_spec (P := fun c => C i ⊆ tail w c) (Nat.zero_le _) (h0 i)
      exact ⟨hl hx, fun h => hdisj i hx (interior_subset h)⟩

theorem e1a_between_of_whole_escape {w : Windows O} (hw : E1SelectionR2 w)
    {B X Z : ℕ → RelTriad U} (b : ∀ i, CoreData (B i)) (x : ∀ i, CoreData (X i))
    (hb : ∀ i, (B i).carrier ⊆ (Z i).carrier)
    (hx : ∀ i, (X i).carrier = closure ((Z i).carrier \ (B i).carrier))
    (hescape : EscapesRawTails O (fun i => (Z i).carrier)) :
    ∃ v : Windows O, v.select = w.select ∧ v.middle = w.middle ∧ v.finish = w.finish ∧
      E1SelectionR2 v ∧ ∀ i, E1Between v i (b i) (x i) := by
  obtain ⟨v, hs, hm, hf, hv, hZ⟩ :=
    (e1a_rebracket_iff hw _ fun i => (Z i).compact).2 hescape
  exact ⟨v, hs, hm, hf, hv, fun i => e1a_between_of_whole i (b i) (x i) (hb i) (hx i) (hZ i)⟩

/-- A2 identifies the actual support whose eventual lower-tail containment
suffices for both carriers. -/
theorem e1a_whole_escape_iff {w : Windows O} {L : Layout w} {S : SlabLayout L}
    {E : ∀ i, SlabPushR2 S i} (h : A2TargetR2 L S E) :
    EscapesRawTails O (fun i => (L.Z i).carrier) ↔
      EscapesRawTails O (fun i => range (fun x : w.whole i => (E i).push (1, x))) ∧
      EscapesRawTails O (fun i => (S.Yslabs i).carrier ∪ (S.Qslabs i).carrier) := by
  constructor
  · intro hz
    constructor <;> intro c
    · obtain ⟨N, hN⟩ := hz c
      refine ⟨N, fun i hi x hx => hN i hi ?_⟩
      show x ∈ (L.Z i).carrier
      rw [(h.2 i).2.2.1]
      exact Or.inl hx
    · obtain ⟨N, hN⟩ := hz c
      refine ⟨N, fun i hi x hx => hN i hi ?_⟩
      show x ∈ (L.Z i).carrier
      rw [(h.2 i).2.2.1]
      exact Or.inr hx
  · rintro ⟨hp, hs⟩ c
    obtain ⟨Np, hNp⟩ := hp c
    obtain ⟨Ns, hNs⟩ := hs c
    refine ⟨max Np Ns, fun i hi => ?_⟩
    change (L.Z i).carrier ⊆ _
    rw [(h.2 i).2.2.1]
    exact union_subset (hNp i ((le_max_left Np Ns).trans hi)) (hNs i ((le_max_right Np Ns).trans hi))

theorem e1a_core_compact {Z : RelTriad U} (C : CoreData Z) :
    IsCompact C.canonical.carrier := by
  apply Z.compact.of_isClosed_subset _ (e1a_core_in C)
  rw [CanonicalPresentationR5.carrier]
  have he := (C.opening.push_embedding 0).isClosed_range
  simpa only [C.opening.push_zero] using he

/-- The necessary and sufficient lower bound on the two final carriers. -/
theorem e1a_between_iff_core_escape {w : Windows O} (hw : E1SelectionR2 w)
    {B X : ℕ → RelTriad U} (b : ∀ i, CoreData (B i)) (x : ∀ i, CoreData (X i)) :
    (∃ v : Windows O, v.select = w.select ∧ v.middle = w.middle ∧ v.finish = w.finish ∧
      E1SelectionR2 v ∧ ∀ i, E1Between v i (b i) (x i)) ↔
    EscapesRawTails O (fun i => (b i).canonical.carrier ∪ (x i).canonical.carrier) := by
  simpa only [E1Between, union_subset_iff] using
    (e1a_rebracket_iff hw (fun i => (b i).canonical.carrier ∪ (x i).canonical.carrier)
      (fun i => (e1a_core_compact (b i)).union (e1a_core_compact (x i))))

/-- Applying A2 and D1 to the same named carriers, the two eventual support
bounds deliver the final B/X bracket without changing any geometric cut. -/
theorem e1a_between_of_support {w : Windows O} (hw : E1SelectionR2 w)
    {L : Layout w} {S : SlabLayout L} {E : ∀ i, SlabPushR2 S i}
    (hA2 : A2TargetR2 L S E)
    {C : ℕ → CanonicalPresentationR5 U}
    (b : ∀ i, SlidBody (L.Yplus i) (L.B i) (C i)) {q : ∀ i, CoreData (L.Qplus i)}
    (x : ∀ i, ReorderedBody (X := L.X i) (b i) (q i))
    (hD1 : ∀ i, D1TargetR2 (L.Z i) (x i))
    (hp : EscapesRawTails O (fun i => range (fun z : w.whole i => (E i).push (1, z))))
    (hs : EscapesRawTails O (fun i => (S.Yslabs i).carrier ∪ (S.Qslabs i).carrier)) :
    ∃ v : Windows O, v.select = w.select ∧ v.middle = w.middle ∧ v.finish = w.finish ∧
      E1SelectionR2 v ∧ ∀ i, E1Between v i (b i).core (x i).core :=
  e1a_between_of_whole_escape hw (fun i => (b i).core) (fun i => (x i).core)
    (fun i => (hD1 i).1.1) (fun i => (hD1 i).1.2.1) ((e1a_whole_escape_iff hA2).2 ⟨hp, hs⟩)

end Poincare4D.H2F
