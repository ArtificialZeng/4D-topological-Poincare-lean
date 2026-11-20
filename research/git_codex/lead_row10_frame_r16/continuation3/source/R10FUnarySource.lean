import R10FCorrectedModel

/-! The actual unary finite-prefix slice of the R4 source. Its inverse reads
the complete marking and the four named spines. The omitted limit point rules
out extending this particular entire-prefix inverse as a source placement. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.Unary

open JointAssociation (unary)
open PlacementContractR3 PlacementContractR4
open JointAssociationR4 (finiteInKR4)
open R4NonVacuity (unary_nonterminal actualGeometricTower5)

abbrev data := ActualStableStage.definingData unary unary_nonterminal
abbrev host := actualGeometricTower5 unary unary_nonterminal

def geometry : RetainedGeometryR4 data :=
  (retainedGeometryR4_explicit unary_nonterminal).some

theorem canonical_defining : R10F.DefinesActual data := rfl

def finitePrefix (n : ℕ) : C(Stage unary n, data.K) := finiteInKR4 data n

theorem prefix_embedding (n : ℕ) : IsEmbedding (finitePrefix n) :=
  R4NonVacuity.explicit_finiteInKR4_embedding unary unary_nonterminal n

theorem prefix_coherent {n m : ℕ} (h : n ≤ m) (x : Stage unary n) :
    finitePrefix m (stageMap unary h x) = finitePrefix n x :=
  ActualStableStage.finitePoint_stageMap unary_nonterminal h x

theorem prefix_root (n : ℕ) (a : RootTorus unary) :
    finitePrefix n (rootMark unary n a) = data.closedAttaching a :=
  congrArg data.q (data.finite_root n a)

def prefixHomeomorph (n : ℕ) : Stage unary n ≃ₜ range (finitePrefix n) :=
  (prefix_embedding n).toHomeomorph

theorem prefixInverse_root (a : RootTorus unary) :
    (prefixHomeomorph 5).symm
      ⟨data.closedAttaching a, ⟨rootMark unary 5 a, prefix_root 5 a⟩⟩ =
      rootMark unary 5 a := by
  have he : prefixHomeomorph 5 (rootMark unary 5 a) =
      ⟨data.closedAttaching a, ⟨rootMark unary 5 a, prefix_root 5 a⟩⟩ :=
    Subtype.ext (prefix_root 5 a)
  rw [← he, Homeomorph.symm_apply_apply]

theorem prefixInverse_four_spines (j : Fin 4) :
    (prefixHomeomorph 5).symm '' ((prefixHomeomorph 5) ''
      lowerSpine data.spines ⟨j.val, by omega⟩) =
        lowerSpine host.spines ⟨j.val, by omega⟩ := by
  rw [image_image]
  simp only [Homeomorph.symm_apply_apply, image_id']
  rfl

def endPoint : data.K := data.q geometry.endPoint.val

theorem endPoint_mem_frontier : endPoint ∈ data.positiveFrontier :=
  ⟨geometry.endPoint.val, Or.inr geometry.endPoint.property, rfl⟩

theorem endPoint_not_mem_prefix (n : ℕ) : endPoint ∉ range (finitePrefix n) := by
  rintro ⟨x, hx⟩
  have hxreg := R4NonVacuity.explicit_finiteInKR4_mem_regular unary unary_nonterminal geometry n x
  have hend : endPoint ∈ geometry.regular := hx ▸ hxreg
  rw [geometry.regular_eq] at hend
  exact hend ⟨geometry.endPoint.val, geometry.endPoint.property, rfl⟩

/-- An entire pointwise prefix inverse is too large a prescription for the
open embedding leaf: the frontier law already rules out its extension. -/
theorem no_whole_prefix_inverse_source (f : data.K → Stage unary 5)
    (read : ∀ x, f (finitePrefix 5 x) = x)
    (frontier_eq : frontier (range f) = f '' data.positiveFrontier) : False := by
  have hs : Function.Surjective f := fun x => ⟨finitePrefix 5 x, read x⟩
  rw [hs.range_eq, frontier_univ] at frontier_eq
  have h : f endPoint ∈ f '' data.positiveFrontier := ⟨endPoint, endPoint_mem_frontier, rfl⟩
  rw [← frontier_eq] at h
  exact h.elim

end Poincare4D.R10F.Unary
