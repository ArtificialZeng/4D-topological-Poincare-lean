import Mathlib.Topology.Separation.Hausdorff
noncomputable section
open Set Function Topology
namespace Poincare4D.H1.Handle.H1I2
universe u v
/-- Once finitely many compact paths are disjoint, disjoint open supports inside
any prescribed open band follow by ordinary Hausdorff topology. -/
theorem disjoint_compact_open_supports {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    {ι : Type v} [Finite ι] (K : ι → Set Z) (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (D : Set Z) (hD : IsOpen D) (hKD : ∀ i, K i ⊆ D) :
    ∃ O : ι → Set Z, (∀ i, IsOpen (O i)) ∧ (∀ i, K i ⊆ O i) ∧
      (∀ i, O i ⊆ D) ∧ Pairwise (fun i j => Disjoint (O i) (O j)) := by
  classical
  have hpairs : ∀ i j, ∃ A B : Set Z,
      IsOpen A ∧ IsOpen B ∧ K i ⊆ A ∧ K j ⊆ B ∧ (i ≠ j → Disjoint A B) := by
    intro i j
    by_cases he : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,
        fun hne => False.elim (hne he)⟩
    · obtain ⟨A,B,hA,hB,hi,hj,hAB⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd he)
      exact ⟨A,B,hA,hB,hi,hj,fun _ => hAB⟩
  choose A B hA hB hKA hKB hAB using hpairs
  let O : ι → Set Z := fun i => (D ∩ ⋂ j, A i j) ∩ ⋂ j, B j i
  refine ⟨O, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hD.inter (isOpen_iInter_of_finite (fun j => hA i j))).inter
      (isOpen_iInter_of_finite (fun j => hB j i))
  · intro i z hz
    exact ⟨⟨hKD i hz,mem_iInter.mpr (fun j => hKA i j hz)⟩,
      mem_iInter.mpr (fun j => hKB j i hz)⟩
  · intro i z hz
    exact hz.1.1
  · intro i j hne
    exact (hAB i j hne).mono
      (fun z hz => mem_iInter.mp hz.1.2 j)
      (fun z hz => mem_iInter.mp hz.2 i)
end Poincare4D.H1.Handle.H1I2
