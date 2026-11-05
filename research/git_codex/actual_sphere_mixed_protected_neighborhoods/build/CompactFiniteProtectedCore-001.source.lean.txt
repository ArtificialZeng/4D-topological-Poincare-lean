import CompactFiniteProtectedLiteral

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualSphereMixedProtectedNeighborhoods
open Set Function Topology
open Poincare4D.ActualOriginalFiniteMixedPlumbing (finite_injective_open_separation)

theorem actual_compact_finite_protected : compactFiniteProtectedTarget := by
  intro A X ι _ _ _ _ f hf K hK p _hpK hCenters hFiber hLocal O hO hpO
  obtain ⟨V, hV, hpV, hDisjoint⟩ :=
    finite_injective_open_separation (fun i => f (p i)) hCenters
  choose U hU hpU hInjective using hLocal
  let N (i : ι) := (V i ∩ O i) \ f '' (K \ U i)
  have hNV (i : ι) : N i ⊆ V i := fun _ hx => hx.1.1
  have hClosed (i : ι) : IsClosed (f '' (K \ U i)) :=
    ((hK.diff (hU i)).image hf).isClosed
  have hN (i : ι) : IsOpen (N i) :=
    ((hV i).inter (hO i)).sdiff (hClosed i)
  have hpN (i : ι) : f (p i) ∈ N i := by
    refine ⟨⟨hpV i, hpO i⟩, ?_⟩
    rintro ⟨x, hx, hfx⟩
    exact hx.2 ((hFiber i x hx.1 hfx).symm ▸ hpU i)
  have hNDisjoint : Pairwise (fun i j => Disjoint (N i) (N j)) := by
    intro i j hij
    exact (hDisjoint hij).mono (hNV i) (hNV j)
  have hPreimage (i : ι) {x : A} (hxK : x ∈ K) (hxN : f x ∈ N i) : x ∈ U i := by
    by_contra hxU
    exact hxN.2 ⟨x, ⟨hxK, hxU⟩, rfl⟩
  refine ⟨N, hN, hpN, fun _ _ hx => hx.1.2, hNDisjoint, ?_⟩
  intro x hx y hy hxy
  obtain ⟨i, hxN⟩ := mem_iUnion.mp hx.2
  obtain ⟨j, hyN⟩ := mem_iUnion.mp hy.2
  have hij : i = j := by
    by_contra hne
    exact disjoint_left.mp (hNDisjoint hne) hxN (hxy.symm ▸ hyN)
  subst j
  exact hInjective i ⟨hx.1, hPreimage i hx.1 hxN⟩ ⟨hy.1, hPreimage i hy.1 hyN⟩ hxy

theorem actual_compact_finite_protected_literal : compactFiniteProtectedLiteralTarget :=
  compactFiniteProtected_exact.mp actual_compact_finite_protected

end Poincare4D.ActualSphereMixedProtectedNeighborhoods

#print axioms Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_compact_finite_protected
#print axioms Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_compact_finite_protected_literal
