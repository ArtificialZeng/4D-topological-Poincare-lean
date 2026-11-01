import PrescribedSeedTarget
import GlobalPlumbingBranch
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Factor the existing real branch-jet producer after its free-frame chooser;
retain the already given physical seed and SAME packet charts exactly. -/
theorem given_free_plumbing_jets
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    (P : IsolatedDoublePointPacket d S)
    (hcenters : ∀ i : P.representatives,i.val.val.1∈interior S ∧ i.val.val.2∈interior S)
    (F : FreeImmersion d S) : ∃ J : PlumbingJetData d S P,J.free=F := by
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
  exact ⟨⟨F,R,fun i=>Classical.choice (hleft i),fun i=>Classical.choice (hright i)⟩,rfl⟩

end Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
