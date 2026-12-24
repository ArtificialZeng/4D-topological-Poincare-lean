import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ZeroPairCancellation5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2WallTrappedIteration5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual bounded-width 0/1 cancellation from the cap-free capped
cylinder, followed by a locally finite wall-preserving iteration. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- One actual cancellation, including all compact height and field
preparations. The radius bound is uniform, not a bound on the number of
other handles in a slab. -/
theorem w2_cancel_one_zero_wallTrapped
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (hcap : W2CapFreeSlabs5D S) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hi : (S.critIdx p).1=0) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
      (K : Set (CappedInterior U)),
      IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ 12) ∧
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x → IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      ¬ IsCriticalPt 5 (T.F_self ∘ Subtype.val) p := by
  obtain ⟨S₁,C₁,K₁,hK₁,hKr₁,hW₁,hr₁,hcut₁,hwall₁,hi₁,hd₁,hcrit₁,hout₁,⟨B⟩⟩ :=
    w2_exists_prepared_zero_pair S C hd ⟨hcap.1,hcap.2.1⟩ hδ p hp hi
  obtain ⟨T,C',K₂,hK₂,hKr₂,hW₂,hr₂,hcut₂,hwall₂,hi₂,hd₂,hout₂,hcrit₂,hgone⟩ :=
    w2_cancel_prepared_zero_pair S₁ C₁ hd₁ p B
  refine ⟨T,C',K₁∪K₂,hK₁.union hK₂,?_,hW₂.trans hW₁,hr₂.trans hr₁,hcut₂.trans hcut₁,
    hwall₂.trans hwall₁,hi₂.trans hi₁,hd₂,?_,fun x hx => (hcrit₁ x).mp (hcrit₂ x hx),hgone⟩
  · intro x hx
    rcases hx with h|h
    · exact hKr₁ x h
    · have hh := hKr₂ x h
      rw [hr₁] at hh
      exact hh
  · intro x hx
    obtain ⟨hF₁,hX₁⟩ := hout₁ x (fun h => hx (Or.inl h))
    obtain ⟨hF₂,hX₂⟩ := hout₂ x (fun h => hx (Or.inr h))
    exact ⟨hF₂.trans hF₁,hX₂.trans hX₁⟩

/-- Eliminate all index-zero critical points on an actual cap-free
wall-trapped capped cylinder by countably many uniformly local moves. -/
theorem w2_eliminate_all_zero_wallTrapped
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (hcap : W2CapFreeSlabs5D S) (hδ : ∀ t : HalfLine, δ t ≤ 1/8) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ p : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) p → (T.critIdx p).1 ≠ 0) := by
  obtain ⟨T,C',hw,hr,hcut,hwall,hi,hd',hbad⟩ :=
    w2_eliminate_wallTrapped_from_local_moves S C hd hcap ({0} : Set (Fin 6)) 12
      (fun A CA hDA hCA p hp hidx => w2_cancel_one_zero_wallTrapped A CA hDA hCA hδ p hp
        (congrArg Fin.val (Set.mem_singleton_iff.mp hidx)))
  refine ⟨T,C',hw,hr,hcut,hwall,hi,hd',?_⟩
  intro p hp h0
  exact hbad p hp (Set.mem_singleton_iff.mpr (Fin.ext h0))

#print axioms w2_cancel_one_zero_wallTrapped
#print axioms w2_eliminate_all_zero_wallTrapped
end Poincare4DModern.Outer
