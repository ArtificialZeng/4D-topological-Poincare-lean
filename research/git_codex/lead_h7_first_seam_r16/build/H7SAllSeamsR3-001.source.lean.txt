import H7SStatementsR3
import H7SAllSeams

noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S.R3

open Section10Skeleton Section10H6 ProperCobordism

variable {P : Type} [TopologicalSpace P] {U : Opens P}

theorem even_unflipped (i : ℕ) (hi : i % 2 = 0) : ¬ flipped flipEven i := by
  simp [flipped, flipEven, hi]

theorem odd_flipped (i : ℕ) (hi : i % 2 ≠ 0) : flipped flipEven i := by
  simp [flipped, flipEven, hi]

theorem oriented_faceIncidence_all (Z : ℕ → RelTriad U) (h : ExchangedSeamIncidence Z) :
    ∀ i j, i ≠ j → FaceIncidence (orientedTriad flipEven i (Z i))
      (orientedTriad flipEven j (Z j)) := by
  intro i j hij x ⟨hxi, hxj⟩
  by_cases hs : x ∈ (Z i).side ∩ (Z j).side
  · exact Or.inr ⟨(oriented_side flipEven i (Z i)).symm ▸ hs.1,
      (oriented_side flipEven j (Z j)).symm ▸ hs.2⟩
  · obtain ⟨hp, hui, huj⟩ :=
      h i j x hij (oriented_carrier flipEven i (Z i) ▸ hxi)
        (oriented_carrier flipEven j (Z j) ▸ hxj) hs
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    all_goals try exact (hp (hi.trans hj.symm)).elim
    all_goals simp [orientedTriad, flipped, flipEven, hi, hj, flipTriad]
    all_goals first | exact Or.inl (Or.inl ⟨hui, huj⟩) | exact Or.inl (Or.inr ⟨hui, huj⟩)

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
  obtain ⟨hp, hu, _⟩ := h i j x hij hc₀ hc₁ hs
  have hei : i % 2 = 0 := by
    by_contra ne
    have hl : x ∈ (S.Z i).lower := by
      simpa [orientSystem, orientedTriad, odd_flipped i ne, flipTriad] using hi
    exact Disjoint.notMem_of_mem_left (S.certificate i).ends_disjoint hl hu
  exact ⟨hei, fun hej => hp (hei.trans hej.symm)⟩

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
  refine ⟨⟨marks, first_eq, piece_eq, oriented_faceIncidence_all raw.Z incidence, ?_⟩⟩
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

end Poincare4D.H7S.R3
