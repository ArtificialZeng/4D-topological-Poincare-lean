import Poincare4D.FiniteAdmissibleShrinking

/-!
Relative finite shrinking with a closed regular base set. The actual finite
cells refine open fiber rectangles intersected with the complement of that set.
Actual local replacements then preserve its complete fibers and its relation.
No finite cover, local replacement, or relative shrinking oracle is assumed.
-/

noncomputable section

open Set Metric Topology

namespace Poincare4D.AdmissibleDiagram

open ProtectedFibers QuantitativeCubicalCover

/-- Construct the finite shrinking cells while avoiding a prescribed closed
base set disjoint from both singular-value sets. -/
theorem exists_shrinking_cell_cover_avoiding_closed
    (d : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere)
    {C : Set DiagramSphere} (hC : IsClosed C)
    (hCsing : Disjoint C (SingularValues d.r ∪ SingularValues d.s))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {N : Relation DiagramSphere DiagramSphere} (hN : IsOpen N) (hRN : d.relation ⊆ N) :
    ∃ n : ℕ, ∃ φ : Fin n → EuclideanSpace ℝ (Fin 4) → DiagramSphere,
      (∀ i, IsOpenEmbedding (φ i)) ∧
      (LargeFiberValues d.r δ ∩ (SingularValues d.r \ SingularValues d.s)) ⊆
        ⋃ i, φ i '' ball 0 1 ∧
      Pairwise (fun i j => Disjoint (φ i '' closedBall 0 1) (φ j '' closedBall 0 1)) ∧
      (∀ i, Disjoint (SingularValues d.r ∪ SingularValues d.s) (φ i '' sphere 0 1)) ∧
      (∀ i, diam (φ i '' closedBall 0 1) < η) ∧
      (∀ i, Disjoint (φ i '' closedBall 0 1) (closure (SingularValues d.s))) ∧
      (∀ i, (d.r ⁻¹' (φ i '' closedBall 0 1)) ×ˢ
        (d.s ⁻¹' (φ i '' closedBall 0 1)) ⊆ N) ∧
      (∀ i, Disjoint C (φ i '' closedBall 0 1)) := by
  classical
  let K := LargeFiberValues d.r δ ∩ (SingularValues d.r \ SingularValues d.s)
  have hK : IsCompact K := d.isCompact_large_leftPart hδ
  have hKA : K ⊆ SingularValues d.r ∪ SingularValues d.s := fun _ hx => Or.inl hx.2.1
  choose V hV hpoint hVs hrect using fun a : K =>
    d.exists_open_rectangle_at_leftPart hN hRN a.property.2
  let W : K → Set DiagramSphere := fun a => V a ∩ Cᶜ
  have hW (a : K) : IsOpen (W a) := (hV a).inter hC.isOpen_compl
  have hKW : K ⊆ ⋃ a : K, W a := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, hpoint ⟨x, hx⟩, ?_⟩
    exact fun hxC => disjoint_left.mp hCsing hxC (hKA hx)
  have hregular := d.singular_union_regular
  obtain ⟨n, φ, hφ, hcover, hdisj, hboundary, hdiam, hrefine⟩ :=
    exists_finite_disjoint_small_flat_cell_cover_sphere4_refining
      hregular.1 hregular.2.1 hregular.2.2 hK hKA W hW hKW hη
  refine ⟨n, φ, hφ, hcover, hdisj, hboundary, hdiam, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a, ha⟩ := hrefine i
    exact disjoint_left.mpr fun x hx hsing => hVs a (ha hx).1 hsing
  · intro i
    obtain ⟨a, ha⟩ := hrefine i
    exact fun p hp => hrect a ⟨(ha hp.1).1, (ha hp.2).1⟩
  · intro i
    obtain ⟨a, ha⟩ := hrefine i
    exact disjoint_left.mpr fun x hxC hxB => (ha hxB).2 hxC

/-- Perform the actual finite local replacements and compose all protected
complete-preimage and relation equalities on a set avoided by every cell. -/
theorem exists_clear_finite_disjoint_cells_relative {ι : Type*}
    (P : Set DiagramSphere) (s : Finset ι)
    (φ : ι → EuclideanSpace ℝ (Fin 4) → DiagramSphere)
    (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hdisj : Pairwise (fun i j =>
      Disjoint (φ i '' closedBall 0 1) (φ j '' closedBall 0 1)))
    (hP : ∀ i, Disjoint P (φ i '' closedBall 0 1))
    (K : ι → Set DiagramSphere) (hK : ∀ i, IsCompact (K i))
    (hKO : ∀ i, K i ⊆ φ i '' ball 0 1)
    (d : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere)
    {N : Relation DiagramSphere DiagramSphere} (hRN : d.relation ⊆ N)
    (hBF : ∀ i ∈ s, Disjoint (φ i '' closedBall 0 1) (closure (SingularValues d.s)))
    (hrect : ∀ i ∈ s, (d.r ⁻¹' (φ i '' closedBall 0 1)) ×ˢ
      (d.s ⁻¹' (φ i '' closedBall 0 1)) ⊆ N) :
    ∃ d' : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere,
      d'.r = d.r ∧ d'.relation ⊆ N ∧
      (SingularValues d'.r \ SingularValues d'.s) ⊆
        (SingularValues d.r \ SingularValues d.s) ∧
      (∀ i ∈ s, Disjoint (K i) (SingularValues d'.r \ SingularValues d'.s)) ∧
      EqOn d'.s d.s (d.s ⁻¹' P) ∧ d'.s ⁻¹' P = d.s ⁻¹' P ∧
      ∀ p, d.r p.1 ∈ P → (p ∈ d'.relation ↔ p ∈ d.relation) := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    exact ⟨d, rfl, hRN, Subset.rfl, by simp, fun _ _ => rfl, rfl, fun _ _ => Iff.rfl⟩
  | @insert i s hi ih =>
    obtain ⟨U, d₁, -, -, -, hr₁, hR₁N, -, hclear₁, hA₁mono, hprotected, houtside⟩ :=
      d.automaticSingleCell (hφ i) (hK i) (hKO i)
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
    obtain ⟨d', hr', hR'N, hA'mono, hclear', hfix', hpre', hrel'⟩ :=
      ih d₁ hR₁N hBF₁ hrect₁
    have hprotectP := hprotected P (hP i)
    refine ⟨d', hr'.trans hr₁, hR'N, hA'mono.trans hA₁mono, ?_, ?_,
      hpre'.trans hprotectP.2.1, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        exact hclear₁.mono_right hA'mono
      · exact hclear' j hj
    · intro y hy
      have hy₁ : y ∈ d₁.s ⁻¹' P := by rw [hprotectP.2.1]; exact hy
      exact (hfix' hy₁).trans (hprotectP.1 hy)
    · intro p hp
      have hp₁ : d₁.r p.1 ∈ P := by rw [hr₁]; exact hp
      exact (hrel' p hp₁).trans (houtside p (disjoint_left.mp (hP i) hp))

/-- Relative finite right-fiber shrinking. The protected closed regular base
set retains its complete target preimages and the exact original relation.
All cells and local updates are constructed by the preceding proofs. -/
theorem exists_relative_finite_right_shrinking
    (d : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere)
    {C : Set DiagramSphere} (hC : IsClosed C)
    (hCsing : Disjoint C (SingularValues d.r ∪ SingularValues d.s))
    {N : Relation DiagramSphere DiagramSphere} (hN : IsOpen N) (hRN : d.relation ⊆ N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d' : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere,
      d'.r = d.r ∧ d'.relation ⊆ N ∧
      (∀ y, diam (rightFiber d'.relation y) < ε) ∧
      Disjoint C (SingularValues d'.r ∪ SingularValues d'.s) ∧
      EqOn d'.s d.s (d.s ⁻¹' C) ∧ d'.s ⁻¹' C = d.s ⁻¹' C ∧
      ∀ p, d.r p.1 ∈ C → (p ∈ d'.relation ↔ p ∈ d.relation) := by
  classical
  obtain ⟨n, φ, hφ, hcover, hdisj, hboundary, -, hBF, hrect, hcellC⟩ :=
    d.exists_shrinking_cell_cover_avoiding_closed hC hCsing (half_pos hε) hε hN hRN
  let K : Set DiagramSphere :=
    LargeFiberValues d.r (ε / 2) ∩ (SingularValues d.r \ SingularValues d.s)
  let D : Fin n → Set DiagramSphere := fun i => K ∩ (φ i '' closedBall 0 1)
  have htrace (i : Fin n) : IsCompact (D i) ∧ D i ⊆ φ i '' ball 0 1 :=
    d.large_leftPart_cell_trace (half_pos hε) (hφ i) (hboundary i)
  obtain ⟨d', hr', hR'N, hA'mono, hclear, hfix, hpre, hrel⟩ :=
    exists_clear_finite_disjoint_cells_relative C Finset.univ φ hφ hdisj hcellC D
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
    have haD : a ∈ D i := ⟨haK, image_mono ball_subset_closedBall hai⟩
    exact disjoint_left.mp (hclear i (Finset.mem_univ i)) haD haA
  have hCr : Disjoint C (SingularValues d'.r) := by
    rw [hr']
    exact hCsing.mono_right subset_union_left
  have hCs : Disjoint C (SingularValues d'.s) := by
    apply disjoint_left.mpr
    intro a haC haS
    have haold : a ∈ SingularValues d.s ∩ C := by
      rw [← singularValues_inter_eq_of_protected hfix hpre]
      exact ⟨haS, haC⟩
    exact disjoint_left.mp hCsing haC (Or.inr haold.1)
  exact ⟨d', hr', hR'N, d'.rightFiber_diam_lt_of_half_large_leftPart_empty hε hlarge,
    disjoint_union_right.mpr ⟨hCr, hCs⟩, hfix, hpre, hrel⟩

end Poincare4D.AdmissibleDiagram
