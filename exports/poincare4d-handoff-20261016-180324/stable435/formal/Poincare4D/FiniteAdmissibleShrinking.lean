import Poincare4D.AdmissibleCellCover
import Poincare4D.AutomaticSingleCell
import Poincare4D.ProtectedFibers
import Poincare4D.AdmissibleDiameter

/-!
# Finite admissible shrinking at one positive scale

Actual automatic replacements are performed in a finite family of disjoint
closed cells. Protected complete preimages control later singular closures and
preserve their fiber rectangles. A derived finite cell cover clears every
large left-only value. The exact common graph then gives the global diameter
estimate, without a global diameter assumption on any individual local step.
-/

noncomputable section

open Set Metric Topology

namespace Poincare4D.AdmissibleDiagram

open ProtectedFibers

/-- Perform the actual finite family of replacements. The compact cores are
fixed throughout the induction; a core need not equal the current left trace.
Every step preserves the remaining cells' regularity and rectangles. -/
theorem exists_clear_finite_disjoint_cells {ι : Type*}
    (s : Finset ι) (φ : ι → EuclideanSpace ℝ (Fin 4) → DiagramSphere)
    (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hdisj : Pairwise (fun i j =>
      Disjoint (φ i '' closedBall 0 1) (φ j '' closedBall 0 1)))
    (C : ι → Set DiagramSphere) (hC : ∀ i, IsCompact (C i))
    (hCO : ∀ i, C i ⊆ φ i '' ball 0 1)
    (d : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere)
    {N : Relation DiagramSphere DiagramSphere} (hRN : d.relation ⊆ N)
    (hBF : ∀ i ∈ s, Disjoint (φ i '' closedBall 0 1) (closure (SingularValues d.s)))
    (hrect : ∀ i ∈ s, (d.r ⁻¹' (φ i '' closedBall 0 1)) ×ˢ
      (d.s ⁻¹' (φ i '' closedBall 0 1)) ⊆ N) :
    ∃ d' : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere,
      d'.r = d.r ∧ d'.relation ⊆ N ∧
      (SingularValues d'.r \ SingularValues d'.s) ⊆
        (SingularValues d.r \ SingularValues d.s) ∧
      ∀ i ∈ s, Disjoint (C i) (SingularValues d'.r \ SingularValues d'.s) := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    exact ⟨d, rfl, hRN, Subset.rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨U, d₁, -, -, -, hr₁, hR₁N, -, hclear₁, hA₁mono, hprotected, -⟩ :=
      d.automaticSingleCell (hφ i) (hC i) (hCO i)
        (hBF i (Finset.mem_insert_self i s)) hRN
        (hrect i (Finset.mem_insert_self i s))
    have hBi : IsClosed (φ i '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image (hφ i).continuous).isClosed
    have hprotectCompl := hprotected (φ i '' closedBall 0 1)ᶜ disjoint_compl_left
    have hBF₁ : ∀ j ∈ s,
        Disjoint (φ j '' closedBall 0 1) (closure (SingularValues d₁.s)) := by
      intro j hj
      have hji : j ≠ i := by intro heq; subst j; exact hi hj
      exact disjoint_closure_singularValues_of_protected_compl hBi
        hprotectCompl.1 hprotectCompl.2.1 (hdisj hji)
        (hBF j (Finset.mem_insert_of_mem hj))
    have hrect₁ : ∀ j ∈ s, (d₁.r ⁻¹' (φ j '' closedBall 0 1)) ×ˢ
        (d₁.s ⁻¹' (φ j '' closedBall 0 1)) ⊆ N := by
      intro j hj
      have hji : j ≠ i := by intro heq; subst j; exact hi hj
      have hpre := (hprotected (φ j '' closedBall 0 1) (hdisj hji)).2.1
      rw [hr₁, hpre]
      exact hrect j (Finset.mem_insert_of_mem hj)
    obtain ⟨d', hr', hR'N, hA'mono, hclear'⟩ := ih d₁ hR₁N hBF₁ hrect₁
    refine ⟨d', hr'.trans hr₁, hR'N, hA'mono.trans hA₁mono, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with hji | hj
    · subst j
      exact hclear₁.mono_right hA'mono
    · exact hclear' j hj

/-- Freedman's finite right-fiber shrinking step: the finite cells, compact
cores, local admissible replacements, and protected invariants are all
constructed and proved. The source base map remains exactly unchanged. -/
theorem exists_finite_right_shrinking
    (d : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere)
    {N : Relation DiagramSphere DiagramSphere} (hN : IsOpen N) (hRN : d.relation ⊆ N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d' : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere,
      d'.r = d.r ∧ d'.relation ⊆ N ∧
      ∀ y, diam (rightFiber d'.relation y) < ε := by
  classical
  obtain ⟨n, φ, hφ, hcover, hdisj, hboundary, -, hBF, hrect⟩ :=
    d.exists_shrinking_cell_cover (half_pos hε) hε hN hRN
  let K : Set DiagramSphere :=
    LargeFiberValues d.r (ε / 2) ∩ (SingularValues d.r \ SingularValues d.s)
  let C : Fin n → Set DiagramSphere := fun i => K ∩ (φ i '' closedBall 0 1)
  have htrace (i : Fin n) : IsCompact (C i) ∧ C i ⊆ φ i '' ball 0 1 :=
    d.large_leftPart_cell_trace (half_pos hε) (hφ i) (hboundary i)
  obtain ⟨d', hr', hR'N, hA'mono, hclear⟩ :=
    exists_clear_finite_disjoint_cells Finset.univ φ hφ hdisj C
      (fun i => (htrace i).1) (fun i => (htrace i).2) d hRN
      (fun i _ => hBF i) (fun i _ => hrect i)
  have hlarge : Disjoint (LargeFiberValues d'.r (ε / 2))
      (SingularValues d'.r \ SingularValues d'.s) := by
    apply disjoint_left.mpr
    intro a haL haA
    have haLold : a ∈ LargeFiberValues d.r (ε / 2) := by
      simpa only [hr'] using haL
    have haK : a ∈ K := ⟨haLold, hA'mono haA⟩
    obtain ⟨i, hai⟩ := mem_iUnion.mp (hcover haK)
    have haC : a ∈ C i := ⟨haK, image_mono ball_subset_closedBall hai⟩
    exact disjoint_left.mp (hclear i (Finset.mem_univ i)) haC haA
  exact ⟨d', hr', hR'N, d'.rightFiber_diam_lt_of_half_large_leftPart_empty hε hlarge⟩

end Poincare4D.AdmissibleDiagram
