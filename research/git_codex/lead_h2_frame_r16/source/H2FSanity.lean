import H2FFrame

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open B2S
open H1.Handle.H1F (anchoredOriginalRealization)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {O : AnchoredOutput seed}

/-- Both horizontal faces have different residents at different prescribed
heights. This excludes the B2S1 witness before any Morse choice is made. -/
theorem rounded_two_face_witnesses {Z : RelTriad U} (A : RoundedInput Z) :
    ∃ x ∈ Z.lower, ∃ y ∈ Z.upper, x ≠ y ∧
      A.boundaryData.base x = 0 ∧ A.boundaryData.base y = 1 := by
  obtain ⟨x, hx⟩ := A.admissible.lower_nonempty
  obtain ⟨y, hy⟩ := A.admissible.upper_nonempty
  have h0 := A.boundaryData.lower x hx
  have h1 := A.boundaryData.upper y hy
  refine ⟨x, hx, y, hy, ?_, h0, h1⟩
  intro he
  exact zero_ne_one (h0.symm.trans ((congrArg A.boundaryData.base he).trans h1))

theorem rounded_not_subsingleton {Z : RelTriad U} (A : RoundedInput Z) :
    ¬ Subsingleton Z.carrier := by
  intro h
  obtain ⟨x, hx, y, hy, hxy, _, _⟩ := rounded_two_face_witnesses A
  apply hxy
  exact congrArg Subtype.val (h.allEq ⟨x, Z.lower_in hx⟩ ⟨y, Z.upper_in hy⟩)

theorem rounded_base_not_constant {Z : RelTriad U} (A : RoundedInput Z) :
    ¬ ∃ c, ∀ x ∈ Z.carrier, A.boundaryData.base x = c := by
  rintro ⟨c, hc⟩
  obtain ⟨x, hx, y, hy, _, h0, h1⟩ := rounded_two_face_witnesses A
  exact zero_ne_one (h0.symm.trans ((hc x (Z.lower_in hx)).trans
    ((hc y (Z.upper_in hy)).symm.trans h1)))

theorem rounded_collar_nonempty {Z : RelTriad U} (A : RoundedInput Z) :
    A.boundaryData.N.Nonempty := by
  obtain ⟨x, hx⟩ := A.admissible.lower_nonempty
  exact ⟨x, A.boundaryData.faces_in (by
    rw [Z.boundary_eq]
    exact Or.inl (Or.inl hx))⟩

theorem rounded_open_seed_room {Z : RelTriad U} (A : RoundedInput Z) :
    IsOpen (interior Z.carrier \ closure A.boundaryData.N) ∧
      (interior Z.carrier \ closure A.boundaryData.N).Nonempty :=
  ⟨isOpen_interior.sdiff isClosed_closure, A.seedRoom⟩

/-- The precise old frontier obstruction cannot occur on a checked A3 input:
the frontier is in the fixed regular boundary neighbourhood. -/
theorem rounded_frontier_regular {Z : RelTriad U} (A : RoundedInput Z)
    (h : frontier Z.carrier ⊆ Z.boundary) (x : W U) (hx : x ∈ frontier Z.carrier) :
    ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt
      NativeComparisonTransport.nativeModel A.boundaryData.base x := by
  have hclosed : IsClosed Z.carrier := Z.compact.isClosed
  exact A.boundaryData.regular x ⟨A.boundaryData.faces_in (h hx), hclosed.frontier_subset hx⟩

/-- Shell compactness is already inherited from H1. The actual corner
charts and their dimension-two locus remain A1. -/
theorem tail_shell_compact (O : AnchoredOutput seed) (n m : ℕ) :
    IsCompact (O.ends.raw.tail n \ interior (O.ends.raw.tail m)) := by
  apply (O.ends.raw.compact_complement m).of_isClosed_subset
    ((O.ends.raw.closed n).sdiff isOpen_interior)
  rw [closure_compl]
  exact fun _ hx => hx.2

/-- At distinct actual cuts the two frontiers do not intersect. This is
the separation needed before the two physical-end corner loci are modeled. -/
theorem tail_shell_frontiers_disjoint (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m) :
    Disjoint (frontier (O.ends.raw.tail n)) (frontier (O.ends.raw.tail m)) := by
  have hsm : O.ends.raw.tail m ⊆ interior (O.ends.raw.tail n) :=
    (tail_antitone (O := O) hnm).trans (O.ends.raw.nested n)
  refine Set.disjoint_left.mpr ?_
  intro x hn hm
  exact hn.2 (hsm ((O.ends.raw.closed m).frontier_subset hm))

/-- A1 specifically rejects an empty shell even when the input H1 output
exists. No empty atlas can certify this candidate. -/
theorem a1_rejects_empty_shell {w : Windows O} (i : ℕ) (bad : w.Y i = ∅) :
    ¬ A1Target w := by
  intro h
  obtain ⟨A⟩ := (h i).1
  obtain ⟨x, hx⟩ := A.nonempty
  have hx' := interior_subset hx
  rw [bad] at hx'
  exact hx'

theorem e1_rejects_repeated_selection {w : Windows O} {i j : ℕ}
    (hij : i < j) (bad : w.select i = w.select j) : ¬ E1Selection w :=
  fun h => (ne_of_lt (h.1 hij)) bad

theorem b2_rejects_wrong_index {Z : RelTriad U} {A : RoundedInput Z}
    {S : MorseState A.boundaryData} {p : W U} (hp : p ∈ Crit S)
    (bad : Index S p ∉ ({2, 3} : Set ℕ)) : ¬ B2Target A S :=
  fun h => bad (h.1 p hp)

theorem b3b_rejects_changed_height {Z : RelTriad U} {A : RoundedInput Z}
    {S : MorseState A.boundaryData} {M : MorsePresentation S} (p : M.core.canonical.spaces.X)
    (bad : S.f (M.core.opening.push (1,p)) ≠ M.core.canonical.triad.regular.height p) :
    ¬ B3bTarget M :=
  fun h => bad (h.1 p)

/-- The final blueprint's canonical carriers cannot be replaced by empty
sets: every R5.1 core already has a resident on its actual lower collar. -/
theorem canonical_carrier_nonempty (C : CanonicalPresentationR5 U) :
    C.carrier.Nonempty :=
  ⟨C.final (C.triad.lowerCollar.face C.triad.resident), mem_range_self _⟩

theorem frame_seed_and_core_nonvacuity (F : FrameData O) (h : VerifiedFrame F) (i : ℕ) :
    (interior (F.layout.Yplus i).carrier \ closure (F.Yrounded i).boundaryData.N).Nonempty ∧
    (interior (F.layout.Qplus i).carrier \ closure (F.Qrounded i).boundaryData.N).Nonempty ∧
    ((blueprint F h).Bexport i).canonical.carrier.Nonempty ∧
    ((blueprint F h).Xexport i).canonical.carrier.Nonempty :=
  ⟨(F.Yrounded i).seedRoom, (F.Qrounded i).seedRoom,
    canonical_carrier_nonempty _, canonical_carrier_nonempty _⟩

theorem a2_rejects_all_empty_additions {w : Windows O} {L : Layout w}
    {S : SlabLayout L} (bad : ∀ i, (S.Yslabs i).away.carrier ⊆ w.Y i) :
    ¬ A2Target L S := by
  intro h
  obtain ⟨i, x, hx⟩ := h.1
  exact hx.2 (bad i hx.1)

theorem e2_rejects_empty_death_diagram {w : Windows O} {L : Layout w} {S : SlabLayout L}
    {D : LegacySlabs S} (bad : ∀ f i, D.source f i = ∅) :
    ¬ E2Incidence D := by
  intro h
  obtain ⟨i, f, x, hx⟩ := h.2.1
  rw [bad] at hx
  exact hx

theorem d2_rejects_missing_lower_face {Y B Q X : RelTriad U}
    {C : CanonicalPresentationR5 U} {K : SlidBody Y B C} {Qcore : CoreData Q}
    {V : ReorderedBody (X := X) K Qcore} (bad : X.lower = ∅) :
    ¬ D2Target V := by
  intro h
  obtain ⟨x, hx⟩ := canonical_carrier_nonempty V.core.canonical
  obtain ⟨y, _⟩ := h.1.1 ⟨x, V.core.opening.core_subset hx⟩
  exact (show X.lower.Nonempty from ⟨y.val, y.property⟩).ne_empty bad

/-- Use the accepted R2.1 provenance reductions on the SAME assembled cores. -/
theorem frame_cores_eventually_disjoint (F : FrameData O) (h : VerifiedFrame F)
    (K : Set (W U)) (hK : IsCompact K) :
    ∃ N, ∀ i, N ≤ i → Disjoint K
      (((blueprint F h).Bexport i).canonical.carrier ∪ ((blueprint F h).Xexport i).canonical.carrier) :=
  (tailProvenance F h).eventually_disjoint K hK

theorem frame_core_bracket (F : FrameData O) (h : VerifiedFrame F) (i : ℕ) :
    ∃ a b, O.ends.raw.tail ((blueprint F h).raw.tailIndex i) ⊆ O.ends.raw.tail a ∧
      O.ends.raw.tail b ⊆ O.ends.raw.tail ((blueprint F h).raw.tailIndex i) ∧
      ((blueprint F h).Bexport i).canonical.carrier ⊆
        O.ends.raw.tail a \ interior (O.ends.raw.tail b) :=
  inTailTarget5R21.bracket (frame_inTail F h) i

end Poincare4D.H2F
