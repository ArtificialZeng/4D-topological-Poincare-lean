import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Classical

namespace Poincare4D.FiniteNormalTubeSeparation

/-- Finite compact zero sections acquire simultaneously disjoint OPEN
neighborhoods using only Hausdorff separation, not normality of all X. -/
theorem exists_pairwise_disjoint_open_neighborhoods
    {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    (K : ι → Set X) (hK : ∀i, IsCompact (K i))
    (hpair : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ O : ι → Set X, (∀i, IsOpen (O i) ∧ K i⊆O i) ∧
      Pairwise (fun i j => Disjoint (O i) (O j)) := by
  let other (i : ι) : Set X := ⋃j : {j : ι // j≠i}, K j.val
  have hc (i : ι) : IsCompact (other i) := isCompact_iUnion (fun j => hK j.val)
  have hd (i : ι) : Disjoint (K i) (other i) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (hpair (Ne.symm j.property)) hx hj
  have hs (i : ι) : SeparatedNhds (K i) (other i) :=
    SeparatedNhds.of_isCompact_isCompact (hK i) (hc i) (hd i)
  choose U V hU hV hKU hotherV hdisj using hs
  let O (i : ι) : Set X := U i ∩ ⋂j : {j : ι // j≠i}, V j.val
  refine ⟨O,?_,?_⟩
  · intro i
    refine ⟨(hU i).inter (isOpen_iInter_of_finite (fun j => hV j.val)),?_⟩
    intro x hx
    refine ⟨hKU i hx,mem_iInter.mpr ?_⟩
    intro j
    apply hotherV j.val
    exact mem_iUnion.mpr ⟨⟨i,Ne.symm j.property⟩,hx⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    apply disjoint_left.mp (hdisj i) hxi.1
    exact mem_iInter.mp hxj.2 ⟨i,hij⟩

end Poincare4D.FiniteNormalTubeSeparation
