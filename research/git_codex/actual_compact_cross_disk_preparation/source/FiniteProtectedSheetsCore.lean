import FixedSheetRetainingCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCompactCrossDiskPreparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion ActualFixedSheetProtectedPreparation
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- The finite induction retains all earlier fixed sheets on every step and
concatenates actual relative replacements on the same original permitted U. -/
theorem finiteFixedSheetsPreparationTarget_holds : finiteFixedSheetsPreparationTarget := by
  classical
  intro X _ _ _ _ κ _ g d hg hd S C U A hS hC hCS hCU hU hA hAS
    himm hint htrans htriple hclean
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
        fixedSheetRetainingTarget_holds X κ g t β (g k) hg hβ (hg k)
          S C U A hS hC hCS hCU hU hA hAS hr hi ht hn hb hreg
      refine ⟨γ,hγ,hγr,hγi,hγt,hγn,hγb,?_,?_⟩
      · simpa only [union_self] using relativeReplacement_trans hd.continuous hrel hβγ
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact hnew
        · exact hold i hit
  obtain ⟨β,hβ,hr,hi,ht,hn,hb,hrel,hreg⟩ := hfinite Finset.univ
  exact ⟨β,hβ,hr,hi,ht,hn,hb,hrel,fun i=>hreg i (Finset.mem_univ i)⟩

end Poincare4D.ActualCompactCrossDiskPreparation
#print axioms Poincare4D.ActualCompactCrossDiskPreparation.finiteFixedSheetsPreparationTarget_holds
