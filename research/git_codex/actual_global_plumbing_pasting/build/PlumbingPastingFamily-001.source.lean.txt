import PlumbingPastingNativeRank
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingPasting
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- SAME raw-data J and original P charts, with both actual supported branch
maps, zero sections, whole-annulus native ranks and exact inner plateaus. -/
structure SupportedFamily (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S) where
  J : PlumbingJetData d S P
  left : ∀ i : P.representatives, SupportedBranchPiece J.free i.val.val.1
    (P.normal_form i).chart (J.left i) J.rooms.radius
  right : ∀ i : P.representatives, SupportedBranchPiece J.free i.val.val.2
    (swappedChart (P.normal_form i).chart) (J.right i) J.rooms.radius

/-- Actual raw d/S/P CONSTRUCTION of all supported pieces. This is an internal
checkpoint toward the exact old full target; it is not relabeled as a global paste. -/
theorem actual_supported_family
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (hr : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈S, JFour.IsInteriorPoint (d z)) (P : IsolatedDoublePointPacket d S)
    (hcenters : ∀ i : P.representatives, i.val.val.1∈interior S ∧ i.val.val.2∈interior S) :
    Nonempty (SupportedFamily d S P) := by
  obtain ⟨J⟩ := actualPlumbingJetTarget_holds X d hd S hS hr hi P hcenters
  have hleft : ∀ i : P.representatives, Nonempty (SupportedBranchPiece J.free i.val.val.1
      (P.normal_form i).chart (J.left i) J.rooms.radius) := by
    intro i
    let C := P.normal_form i
    have hrc : J.rooms.radius<C.radius := by
      have hh := (J.rooms.plumbing i).radius_lt
      simpa only [J.rooms.same_chart i,J.rooms.same_radius i] using hh
    have hball : ∀ u∈ball (0:ℂ) J.rooms.radius, u∈ball (0:ℂ) C.radius := fun u hu=>lt_trans hu hrc
    have htarget : closedPolydisk J.rooms.radius⊆C.chart.target := by
      have hh := (J.rooms.plumbing i).closed_target
      simpa only [J.rooms.same_chart i,J.rooms.same_radius i] using hh
    exact actual_supported_branch_piece J.free _ (J.free.source_sub (interior_subset (hcenters i).1))
      C.chart (J.left i) J.rooms.radius J.rooms.radius_pos
      (fun u hu=>C.left_mem u (hball u hu)) (fun u hu=>C.left_axis u (hball u hu))
      (fun u hu=>C.left_inverse u (hball u hu)) J.rooms.radius J.rooms.radius_pos htarget
  have hright : ∀ i : P.representatives, Nonempty (SupportedBranchPiece J.free i.val.val.2
      (swappedChart (P.normal_form i).chart) (J.right i) J.rooms.radius) := by
    intro i
    let C := P.normal_form i
    have hrc : J.rooms.radius<C.radius := by
      have hh := (J.rooms.plumbing i).radius_lt
      simpa only [J.rooms.same_chart i,J.rooms.same_radius i] using hh
    have hball : ∀ u∈ball (0:ℂ) J.rooms.radius, u∈ball (0:ℂ) C.radius := fun u hu=>lt_trans hu hrc
    have htarget : closedPolydisk J.rooms.radius⊆C.chart.target := by
      have hh := (J.rooms.plumbing i).closed_target
      simpa only [J.rooms.same_chart i,J.rooms.same_radius i] using hh
    let c := swappedChart C.chart
    have hm : ∀ u∈ball (0:ℂ) J.rooms.radius, d (i.val.val.2+u)∈c.source :=
      fun u hu=>mem_swappedChart_source C.chart (C.right_mem u (hball u hu))
    have ha : ∀ u∈ball (0:ℂ) J.rooms.radius, c (d (i.val.val.2+u))=(u,0) := by
      intro u hu
      change (C.chart (d (i.val.val.2+u))).swap=(u,0)
      rw [C.right_axis u (hball u hu)]
      rfl
    have hinv : ∀ u∈ball (0:ℂ) J.rooms.radius, c.symm (u,0)=d (i.val.val.2+u) :=
      fun u hu=>C.right_inverse u (hball u hu)
    have ht : closedPolydisk J.rooms.radius⊆c.target :=
      fun z hz=>mem_swappedChart_target C.chart (htarget (swap_mem_closedPolydisk hz))
    exact actual_supported_branch_piece J.free _ (J.free.source_sub (interior_subset (hcenters i).2))
      c (J.right i) J.rooms.radius J.rooms.radius_pos hm ha hinv J.rooms.radius J.rooms.radius_pos ht
  exact ⟨⟨J,fun i=>Classical.choice (hleft i),fun i=>Classical.choice (hright i)⟩⟩

end Poincare4D.ActualGlobalPlumbingPasting
