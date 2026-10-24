import CrossFiniteOpenStep

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCrossFiniteOpenControls
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion ActualFixedSheetProtectedPreparation
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- The finite induction retains all earlier fixed sheets on every step and
concatenates actual relative replacements on the same original permitted U. -/
theorem finiteFixedSheetsFiniteOpenControlsTarget_holds : finiteFixedSheetsFiniteOpenControlsTarget := by
  classical
  intro X _ _ _ _ κ _ ι _ g d hg hd S C U A B O hS hC hCS hCU hU hA hAS
    himm hint htrans htriple hclean hB hO hdBO
  have hfinite (t : Finset κ) :
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      (∀ i∈t, NativeMixedSurjectiveOn β (g i) (C ×ˢ univ)) ∧ (∀ j, MapsTo β (B j) (O j)) := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨d,hd,himm,hint,htrans,htriple,hclean,
        relativeReplacement_refl d hd.continuous U,(by simp),hdBO⟩
    | @insert k t _hkt ih =>
      obtain ⟨β,hβ,hr,hi,ht,hn,hb,hrel,hreg,hBO⟩ := ih
      obtain ⟨γ,hγ,hγr,hγi,hγt,hγn,hγb,hβγ,hnew,hold,hγBO⟩ :=
        fixedSheetRetainingFiniteOpenControlsTarget_holds X κ ι g t β (g k) hg hβ (hg k)
          S C U A B O hS hC hCS hCU hU hA hAS hr hi ht hn hb hreg hB hO hBO
      refine ⟨γ,hγ,hγr,hγi,hγt,hγn,hγb,?_,?_,hγBO⟩
      · simpa only [union_self] using relativeReplacement_trans hd.continuous hrel hβγ
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact hnew
        · exact hold i hit
  obtain ⟨β,hβ,hr,hi,ht,hn,hb,hrel,hreg,hBO⟩ := hfinite Finset.univ
  exact ⟨β,hβ,hr,hi,ht,hn,hb,hrel,(fun i=>hreg i (Finset.mem_univ i)),hBO⟩

end Poincare4D.ActualCrossFiniteOpenControls
#print axioms Poincare4D.ActualCrossFiniteOpenControls.finiteFixedSheetsFiniteOpenControlsTarget_holds
