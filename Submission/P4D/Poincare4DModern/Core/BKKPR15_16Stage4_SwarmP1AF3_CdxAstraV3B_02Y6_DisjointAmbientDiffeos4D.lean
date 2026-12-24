import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07A_DisjDiffeoCompose4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Simultaneous ambient moves indexed by any finite family of supports. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Combine finitely many supported ambient diffeomorphisms into a single
one agreeing with each move on its support and fixing its exterior. -/
theorem cdxAstraV3B_combine_disjoint_ambient_diffeos
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {J : Type*} [Finite J] (φ : J → SmoothDiffeo4D M) (U : J → Set M)
    (hDisj : Pairwise fun i j => Disjoint (U i) (U j))
    (hFix : ∀ i x, x ∉ U i → φ i x = x) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ i x, x ∈ U i → Φ x = φ i x) ∧
      (∀ x, x ∉ ⋃ i, U i → Φ x = x) ∧
      (∀ i, Φ '' U i = U i) := by
  classical
  let _ := Fintype.ofFinite J
  let e := Fintype.equivFin J
  obtain ⟨Φ,hOut,hIn,hImg⟩ := sub24_07A_compose_disj_diffeos (Fintype.card J)
    (fun i => φ (e.symm i)) (fun i => U (e.symm i))
    (fun _ _ hij => hDisj (e.symm.injective.ne hij)) (fun i => hFix (e.symm i))
  refine ⟨Φ,?_,fun x hx => hOut x fun i hi => hx (mem_iUnion.mpr ⟨e.symm i,hi⟩),?_⟩
  · intro i
    simpa only [Equiv.symm_apply_apply] using hIn (e i)
  · intro i
    simpa only [Equiv.symm_apply_apply] using hImg (e i)

#print axioms cdxAstraV3B_combine_disjoint_ambient_diffeos
end Poincare4DModern.Core
