import H7SStatementsR2

noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S

open Section10Skeleton Section10H6 ProperCobordism

variable {P : Type} [TopologicalSpace P] {U : Opens P}

/-- H3's opposite flow direction on even chunks is the parity used by the projection. -/
theorem flip_follows_h3_dir (i : ℕ) : flipped flipEven i ↔ H3.dir i = -1 := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> norm_num [flipped, flipEven, H3.dir, h]

theorem oriented_faceIncidence_all (even : Bool) (Z : ℕ → RelTriad U)
    (h : ExchangedSeamIncidence Z) :
    ∀ i j, i ≠ j → FaceIncidence (orientedTriad even i (Z i))
      (orientedTriad even j (Z j)) := by
  intro i j hij x ⟨hxi, hxj⟩
  by_cases hs : x ∈ (Z i).side ∩ (Z j).side
  · exact Or.inr ⟨(oriented_side even i (Z i)).symm ▸ hs.1, (oriented_side even j (Z j)).symm ▸ hs.2⟩
  · obtain ⟨hp, hli, hlj⟩ :=
      h i j x hij (oriented_carrier even i (Z i) ▸ hxi) (oriented_carrier even j (Z j) ▸ hxj) hs
    unfold orientedTriad
    cases even <;> rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    all_goals try exact (hp (hi.trans hj.symm)).elim
    all_goals simp [flipped, hi, hj, flipTriad]
    all_goals first | exact Or.inl (Or.inl ⟨hli, hlj⟩) | exact Or.inl (Or.inr ⟨hli, hlj⟩)

/-- Off the shared sides every directed upper/lower read starts in the even
layer. On both sides the normalized side law supplies the read instead. -/
theorem flowCrossing_parity {S : ChunkSystem U} (h : ExchangedSeamIncidence S.Z)
    (i j : ℕ) (x : W U) (hi : x ∈ ((flowSystem S).Z i).upper)
    (hj : x ∈ ((flowSystem S).Z j).lower)
    (hside : x ∉ ((flowSystem S).Z i).side ∩ ((flowSystem S).Z j).side) :
    i % 2 = 0 ∧ j % 2 ≠ 0 := by
  have hij : i ≠ j := by
    intro eq
    subst j
    exact Disjoint.notMem_of_mem_left ((flowSystem S).certificate i).ends_disjoint hj hi
  have hs : x ∉ (S.Z i).side ∩ (S.Z j).side := by
    simpa only [orientSystem, oriented_side] using hside
  have hc₀ : x ∈ (S.Z i).carrier := by
    simpa only [orientSystem, oriented_carrier] using ((flowSystem S).Z i).upper_in hi
  have hc₁ : x ∈ (S.Z j).carrier := by
    simpa only [orientSystem, oriented_carrier] using ((flowSystem S).Z j).lower_in hj
  obtain ⟨hp, hl, _⟩ := h i j x hij hc₀ hc₁ hs
  have hei : i % 2 = 0 := by
    by_contra ne
    have hu : x ∈ (S.Z i).upper := by
      simpa [orientSystem, orientedTriad, flipped, flipEven, ne] using hi
    exact Disjoint.notMem_of_mem_left (S.certificate i).ends_disjoint hl hu
  exact ⟨hei, fun hej => hp (hei.trans hej.symm)⟩

theorem lowerPieces_locallyFinite (S : ChunkSystem U) (j : ℕ) (D : Set (S.Z j).lower) :
    LocallyFinite (lowerPiece S j D) := by
  have h₀ : LocallyFinite (fun i : FirstLayer => (S.Z i.val).carrier) :=
    S.locallyFinite.comp_injective Subtype.val_injective
  have h₁ : LocallyFinite (fun i : FirstLayer => Incoming (S.Z i.val) (S.Z j)) :=
    (h₀.preimage_continuous (g := (Subtype.val : (S.Z j).lower → W U))
      continuous_subtype_val).subset fun i z hz => (S.Z i.val).upper_in hz
  intro x
  obtain ⟨s, hx, hfin⟩ := h₁ x
  refine ⟨s, hx, ((hfin.image some).insert none).subset ?_⟩
  rintro (_ | i) hi
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨i, hi, rfl⟩

theorem pasteOddLower [T2Space P] {S : ChunkSystem U} (D : SeamPastingInput S)
    (j : ℕ) (hj : j % 2 ≠ 0) :
    ∃ m : C((S.Z j).lower, P × unitInterval),
      ∀ k (y : lowerPiece S j (D.otherPiece j) k),
        m y.val = lowerPieceRead D.first D.stop j (D.otherMark j) k y := by
  classical
  let pieces := lowerPiece S j (D.otherPiece j)
  let read := lowerPieceRead D.first D.stop j (D.otherMark j)
  have hit (y : (S.Z j).lower) : ∃ k, y ∈ pieces k :=
    mem_iUnion.mp (D.cover j hj ▸ mem_univ y)
  let paste (y : (S.Z j).lower) : P × unitInterval :=
    read (hit y).choose ⟨y, (hit y).choose_spec⟩
  have restrict (k : Option FirstLayer) (y : pieces k) : paste y.val = read k y :=
    D.agree j hj (hit y.val).choose k y.val (hit y.val).choose_spec y.property
  have closed : ∀ k, IsClosed (pieces k) := by
    rintro (_ | i)
    · exact D.otherClosed j
    · exact incoming_isClosed
  refine ⟨⟨paste, ?_⟩, restrict⟩
  apply (lowerPieces_locallyFinite S j (D.otherPiece j)).continuous (D.cover j hj) closed
  intro k
  exact continuousOn_iff_continuous_domRestrict.mpr
    ((read k).continuous.congr fun y => (restrict k y).symm)

/-- The transported odd read gives both continuation equations at any directed
off-side crossing, independently of the side law. -/
theorem pastedOffSideContinuation {raw : ChunkSystem U} (incidence : ExchangedSeamIncidence raw.Z)
    {D : SeamPastingInput (flowSystem raw)} (marks : LowerMarks (flowSystem raw))
    (first_eq : ∀ i, i % 2 = 0 → marks i = D.first i)
    (piece_eq : ∀ j, j % 2 ≠ 0 → ∀ k
      (y : lowerPiece (flowSystem raw) j (D.otherPiece j) k),
      marks j y.val = lowerPieceRead D.first D.stop j (D.otherMark j) k y)
    (i j : ℕ) (x : W U) (hi : x ∈ ((flowSystem raw).Z i).upper)
    (hj : x ∈ ((flowSystem raw).Z j).lower)
    (hs : x ∉ ((flowSystem raw).Z i).side ∩ ((flowSystem raw).Z j).side) :
    let S := flowSystem raw
    let y := ((S.product i).e ⟨x, (S.Z i).upper_in hi⟩).1
    baseOf marks j ⟨x, hj⟩ = baseOf marks i y ∧
      startOf marks j ⟨x, hj⟩ = D.stop i y := by
  intro S y
  obtain ⟨hei, hoj⟩ := flowCrossing_parity incidence i j x hi hj hs
  let z : Incoming (S.Z i) (S.Z j) := ⟨⟨x, hj⟩, hi⟩
  have h := piece_eq j hoj (some ⟨i, hei⟩) z
  change marks j ⟨x, hj⟩ = ((D.first i y).1, D.stop i y) at h
  rw [← first_eq i hei] at h
  have hb := congrArg Prod.fst h
  have htime := congrArg Prod.snd h
  exact ⟨hb, htime⟩

theorem allSeamsAdapter_holds : AllSeamsAdapterTarget := by
  intro P _ _ U raw incidence D
  let S := flowSystem raw
  classical
  let marks : LowerMarks S := fun j =>
    if hj : j % 2 = 0 then D.first j else (pasteOddLower D j hj).choose
  have first_eq (i : ℕ) (hi : i % 2 = 0) : marks i = D.first i := dite_eq_left hi
  have piece_eq (j : ℕ) (hj : j % 2 ≠ 0) (k : Option FirstLayer)
      (y : lowerPiece S j (D.otherPiece j) k) :
      marks j y.val = lowerPieceRead D.first D.stop j (D.otherMark j) k y := by
    rw [show marks j = (pasteOddLower D j hj).choose from dite_eq_right hj]
    exact (pasteOddLower D j hj).choose_spec k y
  refine ⟨⟨marks, first_eq, piece_eq, oriented_faceIncidence_all flipEven raw.Z incidence, ?_⟩⟩
  intro side i j x hi hj
  by_cases hs : x ∈ (S.Z i).side ∩ (S.Z j).side
  · have hm := side i j x hs.1 hs.2
    change S.mark (baseOf marks) (startOf marks) D.stop i ⟨x, (S.Z i).upper_in hi⟩ =
      S.mark (baseOf marks) (startOf marks) D.stop j ⟨x, (S.Z j).lower_in hj⟩ at hm
    have ht : ((S.product i).e ⟨x, (S.Z i).upper_in hi⟩).2 = 1 :=
      ((S.product i).upper _).mp hi
    simp only [ChunkSystem.mark, ht, (S.product j).lower ⟨x, hj⟩, affineTime_zero,
      affineTime_one] at hm
    have hb := congrArg Prod.fst hm.symm
    have htime := congrArg Prod.snd hm.symm
    exact ⟨hb, htime⟩
  · exact pastedOffSideContinuation incidence marks first_eq piece_eq i j x hi hj hs

/-- Both directional instances of the existing continuation field on each adjacent pair. -/
theorem consecutiveSeamMarks {S : ChunkSystem U} {D : SeamPastingInput S}
    (A : AllSeamReads S D) (side : NormalizedSideAgreement S A.mark D.stop) (i : ℕ) :
    (∀ (x : W U) (hi : x ∈ (S.Z i).upper) (hj : x ∈ (S.Z (i + 1)).lower),
      S.mark (baseOf A.mark) (startOf A.mark) D.stop i ⟨x, (S.Z i).upper_in hi⟩ =
        S.mark (baseOf A.mark) (startOf A.mark) D.stop (i + 1) ⟨x, (S.Z (i + 1)).lower_in hj⟩) ∧
    (∀ (x : W U) (hi : x ∈ (S.Z (i + 1)).upper) (hj : x ∈ (S.Z i).lower),
      S.mark (baseOf A.mark) (startOf A.mark) D.stop (i + 1) ⟨x, (S.Z (i + 1)).upper_in hi⟩ =
        S.mark (baseOf A.mark) (startOf A.mark) D.stop i ⟨x, (S.Z i).lower_in hj⟩) :=
  ⟨continuation_iff_mark_agreement.mp (A.continuation side i (i + 1)),
    continuation_iff_mark_agreement.mp (A.continuation side (i + 1) i)⟩

end Poincare4D.H7S
