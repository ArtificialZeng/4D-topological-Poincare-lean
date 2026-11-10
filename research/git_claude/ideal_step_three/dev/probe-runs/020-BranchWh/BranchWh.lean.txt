import BranchWhTarget
import IdealStepOne
import IdealWhDisks

/-!
# Step 3 for a path design, leaf H2: the Whitehead decomposition of a tube along a Cantor branch (proof)

Proof of the frozen `branchWhTarget`.

* `isPieceSystem_branch`: the tubes over the words along a branch are a piece system (finiteness, (anti) and (ext)
  of the path design).
* `sameStage_iff_branch`: if a height lies in the cells of all the words along a branch below `e`, then at that
  height "one piece of every stage" is "one tube of every depth along the branch": the cells of different words of
  one length are disjoint, and the pieces of smaller depth follow from the nesting of the stage pieces.
* The end levels of the gap of `e`: `rightEndpoint e` is the left end of the cells of `e, 1, 0, …, 0`
  (`branchWord_top_succ`, `wordMap_replicate_false`), `leftEndpoint e` the right end of the cells of
  `e, 0, 1, …, 1`.
* Revision 2, the sub-system below one tube `p ∈ P e` (`isPieceSystem_below`, `samePiece_below_iff`,
  `pieceStage_below_zero`): the nesting uses the uniqueness of the ancestor over `e`; a tube along the branch
  which meets the tube of `p` lies below `p`. These three proofs follow the scratch proofs of the independent
  reviewer (`REVIEW-H1H2-20261110.md`, MINOR 2; `dev/review-scratch-h1h2/ReviewBranchExtra.lean.scratch.txt`,
  `ReviewBranchBelow.lean.scratch.txt`).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking.Whitehead (stageT Ambient isConnected_stageT)
open Poincare4D.PieceQuotient (IsPieceSystem SamePiece pieceStage)
open DS045CantorGapIntervals (wordMap wordMap_append wordMap_mono leftEndpoint rightEndpoint closedGap
  leftEndpoint_lt_rightEndpoint)

/-! ### Branch words -/

theorem branchWord_length (a : ℕ → Bool) (j : ℕ) : (branchWord a j).length = j := by
  unfold branchWord
  rw [List.length_map, List.length_range]

theorem branchWord_zero (a : ℕ → Bool) : branchWord a 0 = [] := rfl

theorem branchWord_succ (a : ℕ → Bool) (j : ℕ) : branchWord a (j + 1) = branchWord a j ++ [a j] := by
  unfold branchWord
  rw [List.range_succ, List.map_append, List.map_singleton]

theorem branchWord_top_succ (k : ℕ) : branchWord topBranch (k + 1) = true :: List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [branchWord_succ, ih]
    have h : topBranch (k + 1) = false := by simp [topBranch]
    rw [h, List.replicate_succ', List.cons_append]

theorem branchWord_bot_succ (k : ℕ) : branchWord botBranch (k + 1) = false :: List.replicate k true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [branchWord_succ, ih]
    have h : botBranch (k + 1) = true := by simp [botBranch]
    rw [h, List.replicate_succ', List.cons_append]

theorem wordMap_replicate_false (k : ℕ) : wordMap (List.replicate k false) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, wordMap_cons_eq, ih]
    simp only [Bool.false_eq_true, ↓reduceIte]
    norm_num

theorem wordMap_replicate_true (k : ℕ) : wordMap (List.replicate k true) 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, wordMap_cons_eq, ih]
    simp only [↓reduceIte]
    norm_num

/-- The upper end level of the gap of `e` lies in the cells of the words `e, 1, 0, …, 0`. -/
theorem rightEndpoint_mem_cellN_top (e : List Bool) (j : ℕ) :
    rightEndpoint e ∈ cellN (e ++ branchWord topBranch j) := by
  cases j with
  | zero =>
    rw [branchWord_zero, List.append_nil]
    exact closedGap_subset_cellN e ⟨(leftEndpoint_lt_rightEndpoint e).le, le_rfl⟩
  | succ k =>
    rw [branchWord_top_succ]
    have h1 : wordMap (e ++ true :: List.replicate k false) 0 = rightEndpoint e := by
      rw [wordMap_append, wordMap_cons_eq, wordMap_replicate_false]
      simp only [↓reduceIte]
      show wordMap e ((2 + 0) / 3) = wordMap e (2 / 3)
      norm_num
    have h2 : wordMap (e ++ true :: List.replicate k false) 0 ≤ wordMap (e ++ true :: List.replicate k false) 1 :=
      wordMap_mono _ (by norm_num)
    have h3 := cellPad_pos (e ++ true :: List.replicate k false).length
    constructor
    · show wordMap (e ++ true :: List.replicate k false) 0 - cellPad _ ≤ rightEndpoint e
      linarith
    · show rightEndpoint e ≤ wordMap (e ++ true :: List.replicate k false) 1 + cellPad _
      linarith

/-- The lower end level of the gap of `e` lies in the cells of the words `e, 0, 1, …, 1`. -/
theorem leftEndpoint_mem_cellN_bot (e : List Bool) (j : ℕ) :
    leftEndpoint e ∈ cellN (e ++ branchWord botBranch j) := by
  cases j with
  | zero =>
    rw [branchWord_zero, List.append_nil]
    exact closedGap_subset_cellN e ⟨le_rfl, (leftEndpoint_lt_rightEndpoint e).le⟩
  | succ k =>
    rw [branchWord_bot_succ]
    have h1 : wordMap (e ++ false :: List.replicate k true) 1 = leftEndpoint e := by
      rw [wordMap_append, wordMap_cons_eq, wordMap_replicate_true]
      simp only [Bool.false_eq_true, ↓reduceIte]
      show wordMap e ((0 + 1) / 3) = wordMap e (1 / 3)
      norm_num
    have h2 : wordMap (e ++ false :: List.replicate k true) 0 ≤ wordMap (e ++ false :: List.replicate k true) 1 :=
      wordMap_mono _ (by norm_num)
    have h3 := cellPad_pos (e ++ false :: List.replicate k true).length
    constructor
    · show wordMap (e ++ false :: List.replicate k true) 0 - cellPad _ ≤ leftEndpoint e
      linarith
    · show leftEndpoint e ≤ wordMap (e ++ false :: List.replicate k true) 1 + cellPad _
      linarith

/-! ### The piece system of a branch -/

section Design

variable {P : List Bool → Set (List Step)}

theorem isPieceSystem_branch (hP : IsPathDesign P) (e : List Bool) (a : ℕ → Bool) :
    IsPieceSystem (branchIdx P e a) tube3 where
  finite := fun _ => hP.finite _
  compact := fun _ p _ => isCompact_tube p
  connected := fun _ p _ => isConnected_stageT.image _ (pathMap_continuousOn p)
  disjoint := fun _ _ hp _ hp' hne => hP.disjoint_tubes hp hp' hne
  nest := by
    intro j p' hp'
    have h : p' ∈ P (e ++ branchWord a (j + 1)) := hp'
    rw [branchWord_succ, ← List.append_assoc] at h
    obtain ⟨q, hq, r, -, rfl⟩ := hP.ext (e ++ branchWord a j) (a j) p' h
    exact ⟨q, hq, tube_append_subset q r⟩

/-- At a height in the cells of all the words along a branch, "one piece of every stage" is "one tube of every
depth along the branch". -/
theorem sameStage_iff_branch (hP : IsPathDesign P) (e : List Bool) (a : ℕ → Bool) {h : ℝ}
    (hcell : ∀ j, h ∈ cellN (e ++ branchWord a j)) (X X' : Ambient) (hX : X.2.1 = h) :
    (∀ n : ℕ, SameStagePiece P n X X') ↔
      X'.2.1 = X.2.1 ∧ ∀ j : ℕ, SamePiece (branchIdx P e a) tube3 j (X.1, X.2.2) (X'.1, X'.2.2) := by
  constructor
  · intro hall
    refine ⟨(same_height hP hall).symm, fun j => ?_⟩
    obtain ⟨e', p', hl, hp', hXp, hX'p⟩ := hall (e.length + j)
    have he' : e' = e ++ branchWord a j := by
      by_contra hne
      have hlen : e'.length = (e ++ branchWord a j).length := by
        rw [hl, List.length_append, branchWord_length]
      have h1 : X.2.1 ∈ cellN (e ++ branchWord a j) := by
        rw [hX]
        exact hcell j
      exact Set.disjoint_left.1 (cellN_disjoint_of_ne hlen hne) hXp.2 h1
    rw [he'] at hp' hXp hX'p
    exact ⟨p', hp', hXp.1, hX'p.1⟩
  · rintro ⟨heq, hbr⟩ n
    obtain ⟨p', hp', hx, hx'⟩ := hbr n
    have hc : X.2.1 ∈ cellN (e ++ branchWord a n) := by
      rw [hX]
      exact hcell n
    have hc' : X'.2.1 ∈ cellN (e ++ branchWord a n) := by
      rw [heq]
      exact hc
    have hdeep : SameStagePiece P (e.length + n) X X' :=
      ⟨e ++ branchWord a n, p', by rw [List.length_append, branchWord_length], hp', ⟨hx, hc⟩, ⟨hx', hc'⟩⟩
    exact (samePiece_iff n X X').1
      ((isPieceSystem_stage hP).samePiece_mono (Nat.le_add_left n e.length)
        ((samePiece_iff (e.length + n) X X').2 hdeep))

/-! ### The sub-system below one tube -/

/-- The tubes along a branch below one tube `p ∈ P e` are a piece system. -/
theorem isPieceSystem_below (hP : IsPathDesign P) (e : List Bool) {p : List Step} (hp : p ∈ P e)
    (a : ℕ → Bool) : IsPieceSystem (branchBelow P e p a) tube3 where
  finite := fun _ => (hP.finite _).subset fun _ h => h.1
  compact := fun _ q _ => isCompact_tube q
  connected := fun _ q _ => isConnected_stageT.image _ (pathMap_continuousOn q)
  disjoint := fun _ _ hq _ hq' hne => hP.disjoint_tubes hq.1 hq'.1 hne
  nest := by
    rintro n b ⟨hb1, hb2⟩
    have hb1' : b ∈ P (e ++ branchWord a (n + 1)) := hb1
    have hb' : b ∈ P ((e ++ branchWord a n) ++ [a n]) := by
      rw [branchWord_succ, ← List.append_assoc] at hb1'
      exact hb1'
    obtain ⟨q, hq, r, -, rfl⟩ := hP.ext _ _ b hb'
    obtain ⟨p₁, -, -, -, -, huniq⟩ := hP.ancestor e (branchWord a (n + 1)) (q ++ r) hb1'
    obtain ⟨p₀, hp₀, r₀, hq0, -, -⟩ := hP.ancestor e (branchWord a n) q hq
    have h1 : p = p₁ := huniq p hp hb2
    have h0 : p₀ = p₁ := huniq p₀ hp₀ (by rw [hq0, List.append_assoc]; exact List.prefix_append _ _)
    refine ⟨q, ⟨hq, ?_⟩, tube_append_subset q r⟩
    rw [h1, ← h0, hq0]
    exact List.prefix_append _ _

/-- On the tube of `p` the relation of the whole branch system is the relation of the sub-system below `p`. -/
theorem samePiece_below_iff (hP : IsPathDesign P) (e : List Bool) {p : List Step} (hp : p ∈ P e)
    (a : ℕ → Bool) (j : ℕ) {x y : Real.Angle × ℂ} (hx : x ∈ tube3 p) :
    SamePiece (branchIdx P e a) tube3 j x y ↔ SamePiece (branchBelow P e p a) tube3 j x y := by
  constructor
  · rintro ⟨p', hp', hxp, hyp⟩
    obtain ⟨p₀, hp₀, r, rfl, -, -⟩ := hP.ancestor e (branchWord a j) p' hp'
    have hpp : p₀ = p := by
      by_contra hne
      exact Set.disjoint_left.1 (hP.disjoint_tubes hp₀ hp hne) (tube_append_subset p₀ r hxp) hx
    subst hpp
    exact ⟨p₀ ++ r, ⟨hp', List.prefix_append _ _⟩, hxp, hyp⟩
  · rintro ⟨p', hp', hxp, hyp⟩
    exact ⟨p', hp'.1, hxp, hyp⟩

/-- The stage of depth `0` of the sub-system below `p` is the tube of `p`. -/
theorem pieceStage_below_zero (hP : IsPathDesign P) (e : List Bool) {p : List Step} (hp : p ∈ P e)
    (a : ℕ → Bool) : pieceStage (branchBelow P e p a) tube3 0 = tube3 p := by
  ext x
  unfold pieceStage
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p', ⟨hp', hpp'⟩, hx⟩
    have hp'' : p' ∈ P (e ++ branchWord a 0) := hp'
    rw [branchWord_zero, List.append_nil] at hp''
    have h : p = p' := (idealPathDesign_holds.1 P hP).2.1 e p hp p' hp'' hpp'
    rw [h]
    exact hx
  · intro hx
    refine ⟨p, ⟨?_, List.prefix_refl p⟩, hx⟩
    show p ∈ P (e ++ branchWord a 0)
    rw [branchWord_zero, List.append_nil]
    exact hp

end Design

/-- **The Whitehead decomposition of a tube along a Cantor branch.** -/
theorem branchWh_holds : branchWhTarget := by
  intro P hP
  exact ⟨fun e a => isPieceSystem_branch hP e a,
    fun e X X' hX => sameStage_iff_branch hP e topBranch (rightEndpoint_mem_cellN_top e) X X' hX,
    fun e X X' hX => sameStage_iff_branch hP e botBranch (leftEndpoint_mem_cellN_bot e) X X' hX,
    fun e p hp a => isPieceSystem_below hP e hp a,
    fun e p hp a j x y hx => samePiece_below_iff hP e hp a j hx,
    fun e p hp a => pieceStage_below_zero hP e hp a⟩

end Poincare4D.IdealDesign
