import TypeIIRefinedDepthOneRelevelTarget
import TypeIIComponentDescendantCore

/-!
# CL-ACTUAL-TYPE-II-REFINED-DEPTH-ONE-RELEVEL: the refined depth-one geometry

`refined_geometry` proves every refined piece and room fact, for every level `L`.

* **Routing** at depths one and zero is definitional: `Fin.cast` along `Nat.add_right_comm (D + 1) j 1`, then
  `ancestor` and `par`. It is not assumed.
* **Eligible first port.** Use the SAME `componentDescendant_holds` at `v₀ = par u`: its routed depth-one formula,
  compact disjoint covering pieces, and its `j = 0` nesting. The SAME `ramifiedComponent_holds` puts the whole first
  disk in the old depth-zero piece, so the nesting lands in the interior of the disk.
* **Unsplit port.** `desc_nested`, `isCompact_descPiece` and `disjoint_descPiece`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedRelevel

open Set Metric Topology
open Poincare4D.ActualDepthDesign (ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece)
open Poincare4D.ActualTypeIIComponentDescendant (liftVertex)

theorem routing_one {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} (u : Desc T D w 1) :
    ancestor T (D + 1 + 1) 1 (liftVertex u) = (par T D w 0 u).val := rfl

theorem routing_zero {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} (v₀ : Desc T D w 0) :
    ancestor T (D + 1 + 1) 0 (liftVertex v₀) = v₀.val := rfl

/-- The refined piece always lies in its coarse original piece. -/
theorem refinedK_sub {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} (L : ℝ) (q : Refined T D w) :
    refinedK L q ⊆ descPiece T D w L 1 q.1.1 := by
  unfold refinedK
  split_ifs
  · exact inter_subset_left
  · exact subset_rfl

/-- The first disk lies in the old depth-zero piece (`ramifiedComponent_holds`). -/
theorem firstDisk_sub {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} (L : ℝ) (h : Bool) (v₀ : Desc T D w 0)
    (he : eligible v₀) (b : Bool) : firstDisk h v₀ b ⊆ descPiece T D w L 0 (h, v₀) := by
  obtain ⟨hK, -⟩ := Poincare4D.ActualTypeIIRamifiedHatch.ramifiedComponent_holds T D w L h v₀ he
  rw [hK]
  cases b
  · exact subset_union_left
  · exact subset_union_right

/-- **The refined depth-one geometry.** -/
theorem refined_geometry (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) :
    (∀ q : Refined T D w, IsCompact (refinedK L q)) ∧
    (∀ q q' : Refined T D w, q ≠ q' → Disjoint (refinedK L q) (refinedK L q')) ∧
    (∀ q : Refined T D w, IsOpen (refinedU L q)) ∧
    (∀ q : Refined T D w, refinedK L q ⊆ refinedU L q) ∧
    (∀ q : Refined T D w, refinedU L q ⊆ interior (descPiece T D w L 0 (q.1.1.1, par T D w 0 q.1.1.2))) ∧
    (∀ i : Bool × Desc T D w 1, descPiece T D w L 1 i = ⋃ q : Refined T D w, ⋃ (_ : q.1.1 = i), refinedK L q) := by
  -- the descendant trace at an eligible first port
  have hdesc : ∀ (h : Bool) (u : Desc T D w 1), eligible (par T D w 0 u) →
      (∀ b : Bool, IsCompact (descPiece T D w L 1 (h, u) ∩ firstDisk h (par T D w 0 u) b)) ∧
      Disjoint (descPiece T D w L 1 (h, u) ∩ firstDisk h (par T D w 0 u) false)
        (descPiece T D w L 1 (h, u) ∩ firstDisk h (par T D w 0 u) true) ∧
      descPiece T D w L 1 (h, u) = (descPiece T D w L 1 (h, u) ∩ firstDisk h (par T D w 0 u) false) ∪
        (descPiece T D w L 1 (h, u) ∩ firstDisk h (par T D w 0 u) true) ∧
      (∀ b : Bool, descPiece T D w L 1 (h, u) ∩ firstDisk h (par T D w 0 u) b ⊆
        interior (firstDisk h (par T D w 0 u) b)) := by
    intro h u he
    obtain ⟨P, -, -, -, hd, hn, -⟩ :=
      Poincare4D.ActualTypeIIComponentDescendant.componentDescendant_holds T D w L h (par T D w 0 u) he
    obtain ⟨-, -, hcF, hcT, hdj, hun⟩ := hd 1 u (routing_one u)
    refine ⟨fun b => ?_, hdj, hun, fun b => ?_⟩
    · cases b
      · exact hcF
      · exact hcT
    · have hnb : descPiece T D w L 1 (h, u) ∩ firstDisk h (par T D w 0 u) b ⊆
          interior (descPiece T D w L 0 (h, par T D w 0 u) ∩ firstDisk h (par T D w 0 u) b) :=
        hn 0 u (routing_one u) (routing_zero (par T D w 0 u)) b
      rw [inter_eq_right.2 (firstDisk_sub L h (par T D w 0 u) he b)] at hnb
      exact hnb
  have hcompact : ∀ q : Refined T D w, IsCompact (refinedK L q) := by
    intro q
    unfold refinedK
    split_ifs with he
    · exact (hdesc q.1.1.1 q.1.1.2 he).1 q.1.2
    · exact Poincare4D.ActualTypeIIDescendantTrace.isCompact_descPiece T D w L 1 q.1.1
  have hKU : ∀ q : Refined T D w, refinedK L q ⊆ refinedU L q := by
    intro q
    unfold refinedK refinedU
    split_ifs with he
    · exact (hdesc q.1.1.1 q.1.1.2 he).2.2.2 q.1.2
    · exact Poincare4D.ActualTypeIIDescendantTrace.desc_nested T D w L 0 q.1.1.1 q.1.1.2
  have hUsub : ∀ q : Refined T D w,
      refinedU L q ⊆ interior (descPiece T D w L 0 (q.1.1.1, par T D w 0 q.1.1.2)) := by
    intro q
    unfold refinedU
    split_ifs with he
    · exact interior_mono (firstDisk_sub L q.1.1.1 (par T D w 0 q.1.1.2) he q.1.2)
    · exact subset_rfl
  have hopen : ∀ q : Refined T D w, IsOpen (refinedU L q) := by
    intro q
    unfold refinedU
    split_ifs
    · exact isOpen_interior
    · exact isOpen_interior
  have hdisj : ∀ q q' : Refined T D w, q ≠ q' → Disjoint (refinedK L q) (refinedK L q') := by
    intro q q' hne
    by_cases hc : q.1.1 = q'.1.1
    · -- the same coarse label: different tags, so the port is eligible
      have htag : q.1.2 ≠ q'.1.2 := fun ht => hne (Subtype.ext (Prod.ext hc ht))
      have he : eligible (par T D w 0 q.1.1.2) := by
        rcases q.2 with h0 | h0
        · rcases q'.2 with h1 | h1
          · exact absurd (h0.trans h1.symm) htag
          · rw [hc]; exact h1
        · exact h0
      have he' : eligible (par T D w 0 q'.1.1.2) := hc ▸ he
      unfold refinedK
      rw [ite_eq_left_of_eq_true _ _ (eq_true he), ite_eq_left_of_eq_true _ _ (eq_true he')]
      obtain ⟨-, hdj, -, -⟩ := hdesc q.1.1.1 q.1.1.2 he
      have e1 : q'.1.1 = q.1.1 := hc.symm
      rw [show q'.1.1.1 = q.1.1.1 from congrArg Prod.fst e1, show q'.1.1.2 = q.1.1.2 from congrArg Prod.snd e1,
        show descPiece T D w L 1 q'.1.1 = descPiece T D w L 1 q.1.1 from by rw [e1]]
      cases hq : q.1.2 <;> cases hq' : q'.1.2
      · exact absurd (hq.trans hq'.symm) htag
      · exact hdj
      · exact hdj.symm
      · exact absurd (hq.trans hq'.symm) htag
    · exact ((Poincare4D.ActualTypeIIDescendantTrace.disjoint_descPiece T D w L 1 hc).mono
        (refinedK_sub L q) (refinedK_sub L q'))
  have hcover : ∀ i : Bool × Desc T D w 1,
      descPiece T D w L 1 i = ⋃ q : Refined T D w, ⋃ (_ : q.1.1 = i), refinedK L q := by
    intro i
    apply Subset.antisymm
    · intro x hx
      simp only [mem_iUnion]
      by_cases he : eligible (par T D w 0 i.2)
      · have hun := (hdesc i.1 i.2 he).2.2.1
        rw [hun] at hx
        rcases hx with hx | hx
        · refine ⟨⟨(i, false), Or.inl rfl⟩, rfl, ?_⟩
          show x ∈ refinedK L ⟨(i, false), Or.inl rfl⟩
          unfold refinedK
          rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
          exact hx
        · refine ⟨⟨(i, true), Or.inr he⟩, rfl, ?_⟩
          show x ∈ refinedK L ⟨(i, true), Or.inr he⟩
          unfold refinedK
          rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
          exact hx
      · refine ⟨⟨(i, false), Or.inl rfl⟩, rfl, ?_⟩
        show x ∈ refinedK L ⟨(i, false), Or.inl rfl⟩
        unfold refinedK
        rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
        exact hx
    · intro x hx
      simp only [mem_iUnion] at hx
      obtain ⟨q, hq, hxq⟩ := hx
      rw [← hq]
      exact refinedK_sub L q hxq
  exact ⟨hcompact, hdisj, hopen, hKU, hUsub, hcover⟩

end Poincare4D.ActualTypeIIRefinedRelevel
