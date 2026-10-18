import DifferentialGeometry.Topology.Cellular.CellNeighborhood

/-! Precompact refinements of actual open Euclidean cells. The engulfing
property in the final recursion is an explicit premise, not a theorem about
an arbitrary manifold. No recognition or Brown theorem is used. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CompactCellRefinement
open Set Metric Topology
open DifferentialGeometry.Topology

def diskParameter (n : ℕ) : EuclideanSpace ℝ (Fin n) → Disk n :=
  Set.codRestrict (fun v => (Homeomorph.unitBall v : EuclideanSpace ℝ (Fin n)))
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (fun v => ball_subset_closedBall (Homeomorph.unitBall v).property)

theorem isEmbedding_diskParameter (n : ℕ) : IsEmbedding (diskParameter n) :=
  (IsEmbedding.subtypeVal.comp
    (Homeomorph.unitBall (E := EuclideanSpace ℝ (Fin n))).isEmbedding).codRestrict _ _

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

def openCellMap (c : EmbeddedClosedCell n X) : EuclideanSpace ℝ (Fin n) → X :=
  fun v => c.map (diskParameter n v)

theorem range_openCellMap (c : EmbeddedClosedCell n X) :
    range (openCellMap c) = c.interiorSet := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨diskParameter n v,?_,rfl⟩
    exact mem_diskInterior.mpr (mem_ball_zero_iff.mp (Homeomorph.unitBall v).property)
  · rintro ⟨d,hd,rfl⟩
    let v : ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨d.val,mem_ball_zero_iff.mpr (mem_diskInterior.mp hd)⟩
    refine ⟨Homeomorph.unitBall.symm v,?_⟩
    apply congrArg c.map
    apply Subtype.ext
    exact congrArg (fun p : ball (0 : EuclideanSpace ℝ (Fin n)) 1 => p.val)
      (Homeomorph.unitBall.apply_symm_apply v)

theorem isOpenEmbedding_openCellMap (c : EmbeddedClosedCell n X) :
    IsOpenEmbedding (openCellMap c) := by
  refine ⟨c.isClosedEmbedding.isEmbedding.comp (isEmbedding_diskParameter n),?_⟩
  rw [range_openCellMap]
  exact c.isOpen_interior

theorem closure_interiorSet_subset_carrier (c : EmbeddedClosedCell n X) :
    closure c.interiorSet ⊆ c.carrier :=
  closure_minimal c.interiorSet_subset_carrier c.isClosed_carrier

theorem isCompact_closure_interiorSet (c : EmbeddedClosedCell n X) :
    IsCompact (closure c.interiorSet) :=
  c.isCompact_carrier.of_isClosed_subset isClosed_closure
    (closure_interiorSet_subset_carrier c)

/-- A genuine smaller open `R^n` cell containing the given compact set, with
compact closure contained in the original whole chart range. Includes n=0. -/
theorem exists_precompact_refinement [T2Space X]
    {φ : EuclideanSpace ℝ (Fin n) → X} (hφ : IsOpenEmbedding φ)
    {K : Set X} (hK : IsCompact K) (hKφ : K ⊆ range φ) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → X,
      IsOpenEmbedding ψ ∧ K ⊆ range ψ ∧ IsCompact (closure (range ψ)) ∧
        closure (range ψ) ⊆ range φ := by
  obtain ⟨c,hKc,hcφ⟩ := exists_embeddedClosedCell_in_openEmbedding hφ hK hKφ
  refine ⟨openCellMap c,isOpenEmbedding_openCellMap c,?_,?_,?_⟩
  · simpa only [range_openCellMap] using hKc
  · simpa only [range_openCellMap] using isCompact_closure_interiorSet c
  · rw [range_openCellMap]
    exact (closure_interiorSet_subset_carrier c).trans hcφ

/-- The recursive step uses the compact *whole* previous closed cell together
with the next compact set. Its conclusion is a genuinely nested sequence of
closed cells, not just containment of the previous open interior. -/
theorem exists_nested_closedCells [T2Space X]
    (engulf : ∀ K : Set X, IsCompact K →
      ∃ φ : EuclideanSpace ℝ (Fin n) → X, IsOpenEmbedding φ ∧ K ⊆ range φ)
    (K : ℕ → Set X) (hK : ∀ i, IsCompact (K i)) :
    ∃ c : ℕ → EmbeddedClosedCell n X,
      (∀ i, K i ⊆ (c i).interiorSet) ∧
      (∀ i, (c i).carrier ⊆ (c (i + 1)).interiorSet) := by
  have hcell (L : Set X) (hL : IsCompact L) :
      ∃ c : EmbeddedClosedCell n X, L ⊆ c.interiorSet := by
    obtain ⟨φ,hφ,hLφ⟩ := engulf L hL
    obtain ⟨c,hLc,_⟩ := exists_embeddedClosedCell_in_openEmbedding hφ hL hLφ
    exact ⟨c,hLc⟩
  let c₀ := (hcell (K 0) (hK 0)).choose
  let step (i : ℕ) (c : EmbeddedClosedCell n X) : EmbeddedClosedCell n X :=
    (hcell (c.carrier ∪ K (i + 1)) (c.isCompact_carrier.union (hK (i + 1)))).choose
  let seq : ℕ → EmbeddedClosedCell n X := Nat.rec c₀ step
  have hstep (i : ℕ) : (seq i).carrier ∪ K (i + 1) ⊆ (seq (i + 1)).interiorSet :=
    (hcell ((seq i).carrier ∪ K (i + 1))
      ((seq i).isCompact_carrier.union (hK (i + 1)))).choose_spec
  refine ⟨seq,?_,?_⟩
  · intro i
    cases i with
    | zero => exact (hcell (K 0) (hK 0)).choose_spec
    | succ i => exact fun x hx => hstep i (Or.inr hx)
  · exact fun i x hx => hstep i (Or.inl hx)

/-- The corresponding actual open-cell maps have compact closures, with
closure containment at every successor. Engulfing remains an explicit input. -/
theorem exists_nested_precompact_openCells [T2Space X]
    (engulf : ∀ K : Set X, IsCompact K →
      ∃ φ : EuclideanSpace ℝ (Fin n) → X, IsOpenEmbedding φ ∧ K ⊆ range φ)
    (K : ℕ → Set X) (hK : ∀ i, IsCompact (K i)) :
    ∃ ψ : ℕ → EuclideanSpace ℝ (Fin n) → X,
      (∀ i, IsOpenEmbedding (ψ i)) ∧ (∀ i, K i ⊆ range (ψ i)) ∧
      (∀ i, IsCompact (closure (range (ψ i)))) ∧
      (∀ i, closure (range (ψ i)) ⊆ range (ψ (i + 1))) := by
  obtain ⟨c,hKC,hcc⟩ := exists_nested_closedCells engulf K hK
  refine ⟨fun i => openCellMap (c i),fun i => isOpenEmbedding_openCellMap (c i),?_,?_,?_⟩
  · simpa only [range_openCellMap] using hKC
  · intro i
    simpa only [range_openCellMap] using isCompact_closure_interiorSet (c i)
  · intro i
    rw [range_openCellMap,range_openCellMap]
    exact (closure_interiorSet_subset_carrier (c i)).trans (hcc i)

end Poincare4D.CompactCellRefinement
