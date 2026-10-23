import MovableFixedSheetRetainingCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMovableFiniteSheets
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion ActualFixedSheetProtectedPreparation
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- Actual endpoint equality outside the original permitted set, supplied by
its genuine compact-support source germ, not a future fixed-map premise. -/
theorem relativeReplacement_eq_outside
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d β : ℂ → X) (U : Set ℂ) (hrel : RelativeReplacement d β U)
    (z : ℂ) (hz : z∉U) : β z=d z := by
  obtain ⟨_hβ,K,_hK,hKU,hgerm,_H⟩ := hrel
  exact (hgerm z (fun hzK => hz (hKU hzK))).self_of_nhds

/-- Every new coincidence outside U would be an ORIGINAL coincidence there,
contradicting original movability. No later-step capture condition is input. -/
theorem coincidences_movable_of_relativeReplacement
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d β : ℂ → X) (g : CellBoundary 3 → X) (C U : Set ℂ)
    (hrel : RelativeReplacement d β U)
    (hmove : ∀ q∈originalMixedCoincidences d g C, q.1∈U) :
    ∀ q∈originalMixedCoincidences β g C, q.1∈U := by
  intro q hq
  by_contra hn
  have heq := relativeReplacement_eq_outside d β U hrel q.1 hn
  apply hn (hmove q ?_)
  exact ⟨hq.1,heq.symm.trans hq.2⟩

/-- The finite induction retains all earlier fixed sheets on every step and
concatenates actual relative replacements on the same original permitted U.
Original coincidence movability survives by the proved outside-U equality. -/
theorem movableFiniteFixedSheetsPreparationTarget_holds : movableFiniteFixedSheetsPreparationTarget := by
  classical
  intro X _ _ _ _ κ _ g d hg hd S C U A hS hC hCS hU hA hAS
    himm hint htrans htriple hclean hmove
  have hfinite (t : Finset κ) :
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      ∀ i∈t, NativeMixedSurjectiveOn β (g i) (C ×ˢ univ) := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨d,hd,himm,hint,htrans,htriple,hclean,
        relativeReplacement_refl d hd.continuous U,by simp⟩
    | @insert k t _hkt ih =>
      obtain ⟨β,hβ,hr,hi,ht,hn,hb,hrel,hreg⟩ := ih
      obtain ⟨γ,hγ,hγr,hγi,hγt,hγn,hγb,hβγ,hnew,hold⟩ :=
        movableFixedSheetRetainingTarget_holds X κ g t β (g k) hg hβ (hg k)
          S C U A hS hC hCS hU hA hAS hr hi ht hn hb
          (coincidences_movable_of_relativeReplacement d β (g k) C U hrel (hmove k)) hreg
      refine ⟨γ,hγ,hγr,hγi,hγt,hγn,hγb,?_,?_⟩
      · simpa only [union_self] using relativeReplacement_trans hd.continuous hrel hβγ
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact hnew
        · exact hold i hit
  obtain ⟨β,hβ,hr,hi,ht,hn,hb,hrel,hreg⟩ := hfinite Finset.univ
  exact ⟨β,hβ,hr,hi,ht,hn,hb,hrel,fun i=>hreg i (Finset.mem_univ i)⟩

end Poincare4D.ActualMovableFiniteSheets
#print axioms Poincare4D.ActualMovableFiniteSheets.movableFiniteFixedSheetsPreparationTarget_holds

#print axioms Poincare4D.ActualMovableFiniteSheets.relativeReplacement_eq_outside
#print axioms Poincare4D.ActualMovableFiniteSheets.coincidences_movable_of_relativeReplacement
