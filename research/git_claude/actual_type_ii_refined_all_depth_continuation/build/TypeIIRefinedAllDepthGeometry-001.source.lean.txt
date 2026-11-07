import TypeIIRefinedAllDepthTarget
import TypeIIRefinedDepthOneRelevelGeometry

/-!
# CL-ACTUAL-TYPE-II-REFINED-ALL-DEPTH-CONTINUATION: exact routing and the refined all-depth geometry

* **Routing.** `children_cast` is the generic equality-elimination leaf, proved by `subst`. Induction on `j` then gives
  `ancestor T (D + 2) j (liftVertex u) = (firstAncestor j u).val` for every original depth, with no caller hypothesis.
* **Geometry at every stage `n`.**
  - **Eligible first port:** the SAME `componentDescendant_holds` at `v₀ = firstAncestor (n + 1) u`, on the proved
    routes, gives the formulas, compactness, disjointness, union and strict nesting. At the successor both sides use
    the same first ancestor (`rfl`) and the same tag.
  - **Unsplit port:** `desc_nested`, `isCompact_descPiece` and `disjoint_descPiece`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedAllDepth

open Set Metric Topology
open Poincare4D.ActualDepthDesign (ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece)
open Poincare4D.ActualTypeIIComponentDescendant (liftVertex)
open Poincare4D.ActualTypeIIRefinedRelevel (eligible firstDisk firstDisk_sub)

/-- **The generic equality-elimination leaf.** -/
theorem children_cast (T : LevelTree) {n n' : ℕ} (h : n = n') (u : Vertex T (n + 1)) :
    (T.children n' (Fin.cast (congrArg T.width (congrArg Nat.succ h)) u)).1 =
      Fin.cast (congrArg T.width h) (T.children n u).1 := by
  subst h
  rfl

/-- **The exact original routing at every depth.** -/
theorem routing (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) :
    ∀ (j : ℕ) (u : Desc T D w j), ancestor T (D + 1 + 1) j (liftVertex u) = (firstAncestor T D w j u).val
  | 0, _ => rfl
  | j + 1, u => by
    have hstep : (T.children (D + 1 + 1 + j) (liftVertex u)).1 = liftVertex (par T D w j u) :=
      children_cast T (Nat.add_right_comm (D + 1) j 1) u.val
    show ancestor T (D + 1 + 1) j (T.children (D + 1 + 1 + j) (liftVertex u)).1 =
      (firstAncestor T D w j (par T D w j u)).val
    rw [hstep]
    exact routing T D w j (par T D w j u)

/-- The descendant trace at an eligible first port, at stage `n`. -/
theorem eligible_trace (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (n : ℕ) (h : Bool)
    (u : Desc T D w (n + 1)) (he : eligible (firstAncestor T D w (n + 1) u)) :
    (∀ b : Bool, IsCompact (descPiece T D w L (n + 1) (h, u) ∩ firstDisk h (firstAncestor T D w (n + 1) u) b)) ∧
    Disjoint (descPiece T D w L (n + 1) (h, u) ∩ firstDisk h (firstAncestor T D w (n + 1) u) false)
      (descPiece T D w L (n + 1) (h, u) ∩ firstDisk h (firstAncestor T D w (n + 1) u) true) ∧
    descPiece T D w L (n + 1) (h, u) =
      (descPiece T D w L (n + 1) (h, u) ∩ firstDisk h (firstAncestor T D w (n + 1) u) false) ∪
        (descPiece T D w L (n + 1) (h, u) ∩ firstDisk h (firstAncestor T D w (n + 1) u) true) := by
  obtain ⟨P, -, -, -, hd, -, -⟩ :=
    Poincare4D.ActualTypeIIComponentDescendant.componentDescendant_holds T D w L h
      (firstAncestor T D w (n + 1) u) he
  obtain ⟨-, -, hcF, hcT, hdj, hun⟩ := hd (n + 1) u (routing T D w (n + 1) u)
  refine ⟨fun b => ?_, hdj, hun⟩
  cases b
  · exact hcF
  · exact hcT

/-- The strict nesting at an eligible first port, from stage `n + 1` to its parent at stage `n`. -/
theorem eligible_nest (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (n : ℕ) (h : Bool)
    (u : Desc T D w (n + 1 + 1)) (he : eligible (firstAncestor T D w (n + 1 + 1) u)) (b : Bool) :
    descPiece T D w L (n + 1 + 1) (h, u) ∩ firstDisk h (firstAncestor T D w (n + 1 + 1) u) b ⊆
      interior (descPiece T D w L (n + 1) (h, par T D w (n + 1) u) ∩
        firstDisk h (firstAncestor T D w (n + 1) (par T D w (n + 1) u)) b) := by
  obtain ⟨P, -, -, -, -, hn, -⟩ :=
    Poincare4D.ActualTypeIIComponentDescendant.componentDescendant_holds T D w L h
      (firstAncestor T D w (n + 1 + 1) u) he
  exact hn (n + 1) u (routing T D w (n + 1 + 1) u) (routing T D w (n + 1) (par T D w (n + 1) u)) b

theorem pieceAt_sub (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (n : ℕ) (q : RefinedAt T D w n) :
    pieceAt T D w L n q ⊆ descPiece T D w L (n + 1) q.1.1 := by
  unfold pieceAt
  split_ifs
  · exact inter_subset_left
  · exact subset_rfl

/-- **The fixed-first refined all-depth geometry.** -/
theorem allDepth_geometry (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) :
    (∀ (n : ℕ) (q : RefinedAt T D w n), IsCompact (pieceAt T D w L n q)) ∧
    (∀ (n : ℕ) (q q' : RefinedAt T D w n), q ≠ q' → Disjoint (pieceAt T D w L n q) (pieceAt T D w L n q')) ∧
    (∀ (n : ℕ) (i : Bool × Desc T D w (n + 1)), descPiece T D w L (n + 1) i =
      ⋃ q : RefinedAt T D w n, ⋃ (_ : q.1.1 = i), pieceAt T D w L n q) ∧
    (∀ (n : ℕ) (q : RefinedAt T D w (n + 1)), pieceAt T D w L (n + 1) q ⊆
      interior (pieceAt T D w L n (parentAt T D w n q))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n q
    unfold pieceAt
    split_ifs with he
    · exact (eligible_trace T D w L n q.1.1.1 q.1.1.2 he).1 q.1.2
    · exact Poincare4D.ActualTypeIIDescendantTrace.isCompact_descPiece T D w L (n + 1) q.1.1
  · intro n q q' hne
    by_cases hc : q.1.1 = q'.1.1
    · have htag : q.1.2 ≠ q'.1.2 := fun ht => hne (Subtype.ext (Prod.ext hc ht))
      have he : eligible (firstAncestor T D w (n + 1) q.1.1.2) := by
        rcases q.2 with h0 | h0
        · rcases q'.2 with h1 | h1
          · exact absurd (h0.trans h1.symm) htag
          · rw [hc]; exact h1
        · exact h0
      have he' : eligible (firstAncestor T D w (n + 1) q'.1.1.2) := hc ▸ he
      unfold pieceAt
      rw [ite_eq_left_of_eq_true _ _ (eq_true he), ite_eq_left_of_eq_true _ _ (eq_true he')]
      obtain ⟨-, hdj, -⟩ := eligible_trace T D w L n q.1.1.1 q.1.1.2 he
      have e1 : q'.1.1 = q.1.1 := hc.symm
      rw [show q'.1.1.1 = q.1.1.1 from congrArg Prod.fst e1, show q'.1.1.2 = q.1.1.2 from congrArg Prod.snd e1,
        show descPiece T D w L (n + 1) q'.1.1 = descPiece T D w L (n + 1) q.1.1 from by rw [e1]]
      cases hq : q.1.2 <;> cases hq' : q'.1.2
      · exact absurd (hq.trans hq'.symm) htag
      · exact hdj
      · exact hdj.symm
      · exact absurd (hq.trans hq'.symm) htag
    · exact ((Poincare4D.ActualTypeIIDescendantTrace.disjoint_descPiece T D w L (n + 1) hc).mono
        (pieceAt_sub T D w L n q) (pieceAt_sub T D w L n q'))
  · intro n i
    apply Subset.antisymm
    · intro x hx
      simp only [mem_iUnion]
      by_cases he : eligible (firstAncestor T D w (n + 1) i.2)
      · have hun := (eligible_trace T D w L n i.1 i.2 he).2.2
        rw [hun] at hx
        rcases hx with hx | hx
        · refine ⟨⟨(i, false), Or.inl rfl⟩, rfl, ?_⟩
          show x ∈ pieceAt T D w L n ⟨(i, false), Or.inl rfl⟩
          unfold pieceAt
          rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
          exact hx
        · refine ⟨⟨(i, true), Or.inr he⟩, rfl, ?_⟩
          show x ∈ pieceAt T D w L n ⟨(i, true), Or.inr he⟩
          unfold pieceAt
          rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
          exact hx
      · refine ⟨⟨(i, false), Or.inl rfl⟩, rfl, ?_⟩
        show x ∈ pieceAt T D w L n ⟨(i, false), Or.inl rfl⟩
        unfold pieceAt
        rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
        exact hx
    · intro x hx
      simp only [mem_iUnion] at hx
      obtain ⟨q, hq, hxq⟩ := hx
      rw [← hq]
      exact pieceAt_sub T D w L n q hxq
  · intro n q
    by_cases he : eligible (firstAncestor T D w (n + 1 + 1) q.1.1.2)
    · have he' : eligible (firstAncestor T D w (n + 1) (par T D w (n + 1) q.1.1.2)) := he
      show pieceAt T D w L (n + 1) q ⊆ interior (pieceAt T D w L n ⟨((q.1.1.1, par T D w (n + 1) q.1.1.2), q.1.2), q.2⟩)
      unfold pieceAt
      rw [ite_eq_left_of_eq_true _ _ (eq_true he), ite_eq_left_of_eq_true _ _ (eq_true he')]
      exact eligible_nest T D w L n q.1.1.1 q.1.1.2 he q.1.2
    · have he' : ¬ eligible (firstAncestor T D w (n + 1) (par T D w (n + 1) q.1.1.2)) := he
      show pieceAt T D w L (n + 1) q ⊆ interior (pieceAt T D w L n ⟨((q.1.1.1, par T D w (n + 1) q.1.1.2), q.1.2), q.2⟩)
      unfold pieceAt
      rw [ite_eq_right_of_eq_false _ _ (eq_false he), ite_eq_right_of_eq_false _ _ (eq_false he')]
      exact Poincare4D.ActualTypeIIDescendantTrace.desc_nested T D w L (n + 1) q.1.1.1 q.1.1.2

end Poincare4D.ActualTypeIIRefinedAllDepth
