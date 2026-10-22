import GlobalPlumbingBranch

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingCompatibility
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

/-- Internally produce the actual free H/frame and finite SAME-chart rooms,
then compute BOTH triangular native jets from raw original d/S/P geometry. -/
theorem actualPlumbingJetTarget_holds : actualPlumbingJetTarget := by
  intro X _ _ _ _ d hd S hS _ hr hi P hcenters
  obtain ⟨Ω,hΩ,hSΩ,hΩr,hΩi,v,hv,ρ,hρ,H,hH,hzero,hjets,hHrank⟩ :=
    actualImmersedNormalThickeningFinal X d hd S hS hr hi
  let F : FreeImmersion d S :=
    ⟨Ω,hΩ,hSΩ,hΩr,hΩi,v,hv,ρ,hρ,H,hH,hzero,hjets,hHrank⟩
  obtain ⟨R⟩ := finitePlumbingRoomsTarget_holds X d hd S hS P
  have hleft : ∀ i : P.representatives,
      Nonempty (BranchJet F.H d i.val.val.1 (H0 (P.normal_form i))) := by
    intro i
    let C := P.normal_form i
    have hx : i.val.val.1∈F.Omega := F.source_sub (interior_subset (hcenters i).1)
    have hrc : R.radius<C.radius := by
      have hh := (R.plumbing i).radius_lt
      simpa only [R.same_chart i,R.same_radius i] using hh
    have hball : ∀ u∈ball (0:ℂ) R.radius, u∈ball (0:ℂ) C.radius :=
      fun u hu=>lt_trans hu hrc
    exact actual_branch_jet hd F _ hx C.chart R.radius R.radius_pos
      (fun u hu=>C.left_mem u (hball u hu))
      (fun u hu=>C.left_axis u (hball u hu))
      (fun u hu=>C.left_inverse u (hball u hu))
  have hright : ∀ i : P.representatives,
      Nonempty (BranchJet F.H d i.val.val.2 (H1 (P.normal_form i))) := by
    intro i
    let C := P.normal_form i
    have hx : i.val.val.2∈F.Omega := F.source_sub (interior_subset (hcenters i).2)
    have hrc : R.radius<C.radius := by
      have hh := (R.plumbing i).radius_lt
      simpa only [R.same_chart i,R.same_radius i] using hh
    have hball : ∀ u∈ball (0:ℂ) R.radius, u∈ball (0:ℂ) C.radius :=
      fun u hu=>lt_trans hu hrc
    let c := swappedChart C.chart
    have hm : ∀ u∈ball (0:ℂ) R.radius, d (i.val.val.2+u)∈c.source :=
      fun u hu=>mem_swappedChart_source C.chart (C.right_mem u (hball u hu))
    have ha : ∀ u∈ball (0:ℂ) R.radius, c (d (i.val.val.2+u))=(u,0) := by
      intro u hu
      change (C.chart (d (i.val.val.2+u))).swap=(u,0)
      rw [C.right_axis u (hball u hu)]
      rfl
    have hinv : ∀ u∈ball (0:ℂ) R.radius, c.symm (u,0)=d (i.val.val.2+u) :=
      fun u hu=>C.right_inverse u (hball u hu)
    exact actual_branch_jet hd F _ hx c R.radius R.radius_pos hm ha hinv
  exact ⟨⟨F,R,fun i=>Classical.choice (hleft i),fun i=>Classical.choice (hright i)⟩⟩

end Poincare4D.ActualGlobalPlumbingCompatibility
