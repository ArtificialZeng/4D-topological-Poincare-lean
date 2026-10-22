import FixedSheetMasterBall
import FixedSheetFiniteChoiceMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetFinitePreparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open FiniteNativePatchFamily ActualFiniteSelfTransversality
open ActualFixedSheetFiniteChoice

/-- Starting at the original maps, produce the real finite cover, a common
stability ball, and a single actual Sard parameter. No successful parameter,
transverse replacement, or finite coincidence set is assumed. -/
theorem fixedSheetPreparationTarget_holds : fixedSheetPreparationTarget := by
  intro X _ _ _ _ d g hd hg S C U hS hC hCS hU himm hint htrans hmove
  obtain ⟨n,center,data,_hcenters,_hcover,hR,_hno,hinit⟩ :=
    fixedSheetFiniteCoverTarget_holds X d g hd hg C U hC hU
      (fun q hq => ⟨hmove q hq,hint q.1 (hCS hq.1.1)⟩)
  let e := fun i => (data i).chart
  let ρ := fun i => (data i).bump
  let K := fun i => (data i).pairCore
  let f := masterFamily e ρ d
  let R := mixedResidual C K
  obtain ⟨η,hη,ε,hε,hjoint,hcontrols⟩ := exists_fixed_sheet_master_ball
    d g hd S U hS himm hint htrans center data
  have hj : ContMDiffOn (JointModel n) JFour ∞ (uncurry f) (ball 0 η ×ˢ univ) := by
    have h := hjoint ⟨n,Nat.lt_succ_self n⟩
    change ContMDiffOn (JointModel n) JFour ∞ (uncurry (prefixFamily e ρ d n)) _ at h
    rw [prefix_length] at h
    exact h
  have hsmooth (v : Parameters n) (hv : ‖v‖<η) : ContMDiff IPlane JFour ∞ (f v) :=
    master_slice_smooth e ρ d η hj v hv
  have hrank (v : Parameters n) (hv : ‖v‖<η) :
      ∀ z∈S, Injective (mfderiv IPlane JFour (f v) z) := (hcontrols v hv).1
  have hchart (v : Parameters n) (hv : ‖v‖<η) (j : Fin n) :
      MapsTo (f v) (data j).sourceBuffer (e j).source := by
    have h := (hcontrols v hv).2.2.2.2 ⟨n,Nat.lt_succ_self n⟩ j
    change MapsTo (prefixFamily e ρ d n v) (data j).sourceBuffer (e j).source at h
    rw [prefix_length] at h
    exact h
  obtain ⟨v,hv,hselected⟩ := fixedSheetFiniteChoiceTarget_holds X n d g hg
    S U hS center data η hη R hR hinit hsmooth hrank hchart
  let β := f v
  have hβ : ContMDiff IPlane JFour ∞ β := hsmooth v hv
  have hall : NativeMixedSurjectiveOn β g (C ×ˢ univ) := by
    intro q hq heq
    apply hselected q _ heq
    by_cases hp : q∈⋃ i,interior (K i)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      exact Or.inr (mem_iUnion.mpr ⟨i,interior_subset hi⟩)
    · exact Or.inl ⟨hq,hp⟩
  let D := ⋃ i,tsupport (ρ i)
  have hD : IsCompact D := by
    apply isCompact_iUnion
    intro i
    exact (data i).compact_support
  have hDU : D⊆U := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact (data i).support_permitted hi
  have hzero : ∀ z, f 0 z=d z := fun z => congrFun (ordered_zero e ρ d (List.finRange n)) z
  have hfixed : ∀ w z, z∉D → f w z=d z := by
    intro w z hz
    exact ordered_fixed e ρ d (List.finRange n) w z
      (fun i hi => hz (mem_iUnion.mpr ⟨i,hi⟩))
  have hrel : RelativeReplacement d β U :=
    family_relative_replacement f d η hj hzero D U hD hDU hfixed v hv
  exact ⟨β,hβ,hrank v hv,(hcontrols v hv).2.1,(hcontrols v hv).2.2.1,hrel,hall,
    finite_original_mixed_coincidences β g hβ hg C hC hall,
    native_mixed_complementary β g hβ hg (C ×ˢ univ) hall,
    ε,hε,(hcontrols v hv).2.2.2.1⟩

#print axioms fixedSheetPreparationTarget_holds
end Poincare4D.ActualFixedSheetFinitePreparation
