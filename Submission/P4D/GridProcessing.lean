import Submission.P4D.Port436
import Submission.P4D.GridCellParameterization
import Submission.P4D.CubicalIncomingFaces

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function LashofHandleContract LashofCubicalGrid LashofCubicalIncoming
open scoped ContinuousMap

namespace LashofFiniteGridAssembly

/-- The actual time-first strict total order supplies a concrete finite linear order. -/
@[instance_reducible] def gridOrder (k N : ℕ) : LinearOrder (GridIndex k N) := by
  classical
  letI : IsStrictTotalOrder (GridIndex k N) Earlier := {
    irrefl := earlier_irrefl
    trans := fun _ _ _ => earlier_trans
    trichotomous := by
      intro a b hab hba
      rcases earlier_or_eq_or_reverse a b with h|h|h
      · exact (hab h).elim
      · exact h
      · exact (hba h).elim }
  exact linearOrderOfSTO Earlier

theorem gridOrder_lt (k N : ℕ) (a b : GridIndex k N) :
    @LT.lt (GridIndex k N) (gridOrder k N).toLT a b ↔ Earlier a b := Iff.rfl

/-- The literal already-processed closed union always includes the original front. -/
def processed {k N : ℕ} (s : Finset (GridIndex k N)) : Set (Cube k × unitInterval) :=
  range (front k) ∪ ⋃ a ∈ s, parameterCell a

theorem front_mem_processed {k N : ℕ} (s : Finset (GridIndex k N)) (p : Cube k) :
    (p,0) ∈ processed s := Or.inl ⟨p,rfl⟩

@[simp] theorem processed_empty (k N : ℕ) :
    processed (∅ : Finset (GridIndex k N)) = range (front k) := by
  ext z
  simp [processed]

theorem processed_insert {k N : ℕ} (s : Finset (GridIndex k N)) (a : GridIndex k N) :
    processed (insert a s) = processed s ∪ parameterCell a := by
  classical
  ext z
  simp only [processed,mem_union,mem_iUnion,Finset.mem_insert]
  aesop

theorem isClosed_parameterCell {k N : ℕ} (a : GridIndex k N) :
    IsClosed (parameterCell a) := (isClosed_cell a).preimage (timeFirst k).continuous

theorem isClosed_processed {k N : ℕ} (s : Finset (GridIndex k N)) :
    IsClosed (processed s) := by
  have hf : range (front k) = {z : Cube k × unitInterval | z.2 = 0} := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩; rfl
    · intro h; exact ⟨z.1,Prod.ext rfl h.symm⟩
  have hfront : IsClosed (range (front k)) := by
    rw [hf]
    exact isClosed_singleton.preimage continuous_snd
  exact hfront.union (s.finite_toSet.isClosed_biUnion (fun a _ => isClosed_parameterCell a))

/-- The affine parameterization is an actual whole-cell homeomorphism. -/
def parameterCellHomeomorph {k N : ℕ} (hN : 0 < N) (a : GridIndex k N) :
    (Cube k × unitInterval) ≃ₜ parameterCell a := by
  let q : Cube k × unitInterval → parameterCell a := fun z =>
    ⟨parameterization hN a z,by rw [←range_parameterization hN a]; exact ⟨z,rfl⟩⟩
  have hq : Continuous q := (parameterization hN a).continuous.subtype_mk _
  have hbij : Bijective q := by
    constructor
    · intro x y h
      exact injective_parameterization hN a (congrArg Subtype.val h)
    · intro y
      have hy : y.val ∈ range (parameterization hN a) := by
        rw [range_parameterization]; exact y.property
      obtain ⟨z,hz⟩ := hy
      exact ⟨z,Subtype.ext hz⟩
  exact (show Continuous (Equiv.ofBijective q hbij) from hq).homeoOfEquivCompactToT2

@[simp] theorem parameterCellHomeomorph_val {k N : ℕ} (hN : 0 < N)
    (a : GridIndex k N) (z : Cube k × unitInterval) :
    (parameterCellHomeomorph hN a z).val = parameterization hN a z := rfl

/-- Actual incoming selected indices for the fixed current closed cell. -/
def incomingIndices {k N : ℕ} (a : GridIndex k N) : Finset (Fin k) :=
  Finset.univ.filter (fun i => 0 < (a i.succ : ℕ))

theorem parameterCellHomeomorph_incoming {k N : ℕ} (hN : 0 < N)
    (a : GridIndex k N) (z : Cube k × unitInterval) :
    (parameterCellHomeomorph hN a z).val ∈ range (front k) ∪
      {u | ∃ b : GridIndex k N, Earlier b a ∧ u ∈ parameterCell b} ↔
      z ∈ lowerFaces (incomingIndices a) := by
  rw [parameterCellHomeomorph_val,parameterization_incoming_iff]
  simp [lowerFaces,incomingIndices]

theorem processed_univ {k N : ℕ} (hN : 0 < N) :
    processed (Finset.univ : Finset (GridIndex k N)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  have hz : timeFirst k z ∈ ⋃ a : GridIndex k N, cell a := by
    rw [iUnion_cell_eq_univ hN]; trivial
  obtain ⟨a,ha⟩ := mem_iUnion.mp hz
  exact Or.inr (mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨Finset.mem_univ _,ha⟩⟩)

end LashofFiniteGridAssembly
