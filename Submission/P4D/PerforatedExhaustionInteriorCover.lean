import Submission.P4D.Port436
import Submission.P4D.WholeOldInteriorGluing
import Mathlib.Topology.Compactness.SigmaCompact

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Finite closed holes give actual interior neighborhoods in a covered
exhaustion stage. No global local finiteness is needed for this implication. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LashofPerforatedExhaustionInteriorCover

variable {M ι : Type*} [TopologicalSpace M]

/-- A point outside all original closed holes has a genuine open neighborhood
inside one actual stage carrier. The stage holes use the original global
indices through the supplied selector, and are finite at that stage. -/
theorem exists_stage_open_neighborhood
    (K : CompactExhaustion M) (D : ℕ → Set M)
    (F : ι → Set M) (hF : ∀ i, IsClosed (F i))
    (J : ℕ → Type*) [∀ n, Finite (J n)] (select : ∀ n, J n → ι)
    (hcover : ∀ n, K (n+1) \ (⋃ j : J n, F (select n j)) ⊆ D n)
    {x : M} (hx : x ∉ ⋃ i, F i) :
    ∃ (n : ℕ) (W : TopologicalSpace.Opens M), x ∈ W ∧ (W : Set M) ⊆ D n := by
  obtain ⟨n,hxn⟩ := K.exists_mem x
  have hfiniteClosed : IsClosed (⋃ j : J n, F (select n j)) :=
    isClosed_iUnion_of_finite (fun j => hF (select n j))
  let W : TopologicalSpace.Opens M :=
    ⟨interior (K (n+1)) \ (⋃ j : J n, F (select n j)),
      isOpen_interior.sdiff hfiniteClosed⟩
  refine ⟨n,W,⟨K.subset_interior_succ n hxn,?_⟩,?_⟩
  · intro hlocal
    obtain ⟨j,hj⟩ := mem_iUnion.mp hlocal
    exact hx (mem_iUnion.mpr ⟨select n j,hj⟩)
  · intro y hy
    exact hcover n ⟨interior_subset hy.1,hy.2⟩

/-- The complement of all original closed holes lies in the union of the
actual carrier interiors. Monotonicity is not needed for this geometric fact. -/
theorem hole_compl_subset_iUnion_interior
    (K : CompactExhaustion M) (D : ℕ → Set M)
    (F : ι → Set M) (hF : ∀ i, IsClosed (F i))
    (J : ℕ → Type*) [∀ n, Finite (J n)] (select : ∀ n, J n → ι)
    (hcover : ∀ n, K (n+1) \ (⋃ j : J n, F (select n j)) ⊆ D n) :
    (⋃ i, F i)ᶜ ⊆ ⋃ n, interior (D n) := by
  intro x hx
  obtain ⟨n,W,hxW,hWD⟩ := exists_stage_open_neighborhood K D F hF J select hcover hx
  exact mem_iUnion.mpr ⟨n,interior_maximal hWD W.isOpen hxW⟩

#print axioms exists_stage_open_neighborhood
#print axioms hole_compl_subset_iUnion_interior
end LashofPerforatedExhaustionInteriorCover
