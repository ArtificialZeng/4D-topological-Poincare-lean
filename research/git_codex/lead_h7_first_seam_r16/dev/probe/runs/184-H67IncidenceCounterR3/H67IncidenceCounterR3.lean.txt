import H7SModelLeavesR3
import H67RootedPastingR3

/-! The carrier equations and certified products alone do not determine
which raw off-side contacts are legal. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
namespace Poincare4D.H67.R3

open Section10Skeleton Section10H6 ProperCobordism H7S

variable {P : Type} [TopologicalSpace P] {U : Opens P}

theorem bottom_overlap_on_side (raw : ChunkSystem U)
    (incidence : H7S.R3.ExchangedSeamIncidence raw.Z)
    (read : BottomReadLeaf (H7S.R3.flowSystem raw))
    {i j : ℕ} (hij : i ≠ j) {x : W U}
    (bottom : x ∈ range (ProperCobordism.bottom (U : Set P)))
    (hi : x ∈ (raw.Z i).carrier) (hj : x ∈ (raw.Z j).carrier) :
    x ∈ (raw.Z i).side ∩ (raw.Z j).side := by
  let S := H7S.R3.flowSystem raw
  have hci : x ∈ (S.Z i).carrier := (oriented_carrier _ i (raw.Z i)).symm ▸ hi
  have hcj : x ∈ (S.Z j).carrier := (oriented_carrier _ j (raw.Z j)).symm ▸ hj
  rcases H7S.R3.oriented_faceIncidence_all raw.Z incidence i j hij ⟨hci,hcj⟩ with
    (⟨hu,_⟩ | ⟨_,hu⟩) | ⟨si,sj⟩
  · exact ((S.certificate i).ends_disjoint.notMem_of_mem_left (read i x hci bottom) hu).elim
  · exact ((S.certificate j).ends_disjoint.notMem_of_mem_left (read j x hcj bottom) hu).elim
  · exact ⟨oriented_side _ i (raw.Z i) ▸ si, oriented_side _ j (raw.Z j) ▸ sj⟩

namespace Model

open H7S.Model (modelU Ambient modelPre modelRemoved modelExchange)
open H7S.R3.Model (rawTriad rawCert rawProd rawSystem raw_small raw_side_empty both_model_seams)

def duplicateIndex (i : ℕ) : ℕ := if i = 4 then 0 else i

def duplicateSystem : ChunkSystem modelU where
  Z i := rawTriad (duplicateIndex i)
  certificate i := rawCert (duplicateIndex i)
  product i := rawProd (duplicateIndex i)
  cover := by
    intro x
    obtain ⟨i,hi⟩ := rawSystem.cover x
    change x ∈ (rawTriad i).carrier at hi
    have hn : i ≠ 4 := by have := raw_small hi; omega
    refine ⟨i, ?_⟩
    change x ∈ (rawTriad (duplicateIndex i)).carrier
    simpa [duplicateIndex, hn] using hi
  locallyFinite := by
    intro _
    refine ⟨univ, Filter.univ_mem, (finite_lt_nat 5).subset ?_⟩
    rintro i ⟨y,hy,_⟩
    change i < 5
    by_cases h : i = 4
    · omega
    · have hy' : y ∈ (rawTriad i).carrier := by simpa [duplicateIndex, h] using hy
      have := raw_small hy'
      omega

def duplicatePre (i : ℕ) : Set Ambient :=
  if i = 4 then (rawTriad 0).carrier else modelPre i

private theorem duplicateExchange (i : ℕ) :
    (duplicateSystem.Z i).carrier =
      exchangedCarrier (duplicatePre i) (modelRemoved i) (modelRemoved (i + 1)) := by
  by_cases h : i = 4
  · subst i
    simp [duplicateSystem, duplicateIndex, duplicatePre, modelRemoved, exchangedCarrier,
      (rawTriad 0).compact.isClosed.closure_eq]
  · simpa [duplicateSystem, duplicateIndex, duplicatePre, h, H7S.R3.Model.same_carrier] using
      modelExchange i

theorem duplicate_exchange_refutes_incidence :
    (∀ i, (duplicateSystem.Z i).carrier =
      exchangedCarrier (duplicatePre i) (modelRemoved i) (modelRemoved (i + 1))) ∧
    (interior (modelRemoved 1)).Nonempty ∧ ¬ H7S.R3.ExchangedSeamIncidence duplicateSystem.Z := by
  refine ⟨duplicateExchange, H7S.Model.transfer1_has_interior, ?_⟩
  intro h
  obtain ⟨x,hx,_⟩ := both_model_seams.1
  have hmem : x ∈ (rawTriad 0).carrier := (rawTriad 0).upper_in hx
  have hno : x ∉ (duplicateSystem.Z 0).side ∩ (duplicateSystem.Z 4).side := by
    simp [duplicateSystem, duplicateIndex, raw_side_empty]
  have key := h 0 4 x (by decide) (by simpa [duplicateSystem, duplicateIndex] using hmem)
    (by simpa [duplicateSystem, duplicateIndex] using hmem) hno
  exact key.1 (by decide)

end Model
end Poincare4D.H67.R3
