import WholeTubeLocalizationCore
import InnerCommonCollarCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalTubeWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalOpenWindows

theorem residualTubeWindowTarget_holds : residualTubeWindowTarget := by
  intro X _ _ _ _ cap g S C J D B H W hResidual hSource
  have hCallerOpen := caller_sets_open D B H W
  have hCapZero := cap_zero_in_caller D B H W hSource
  have hOppZero := opposing_zero_in_caller D B H W hSource
  obtain ⟨Tc⟩ := existingTubeRefinementTarget_holds _ cap S (capResidual J) D.capAmbient
    D.capFamily D.capTube hResidual.1 (capCaller D H) hCallerOpen.1 hCapZero
  obtain ⟨Tg⟩ := existingTubeRefinementTarget_holds _ g C (opposingResidual J) D.opposingAmbient
    D.opposingFamily D.opposingTube hResidual.2.1 (opposingCaller D H) hCallerOpen.2 hOppZero
  obtain ⟨inner⟩ := produce_inner_common_collars D B H W Tc Tg hSource
  let : Finite (BranchIndex cap g S C) := H.index_finite
  have hInnerIn : ∀ i,range (bundleMap (innerBundle D H i) (inner i).collar.room.eps
      (inner i).collar.room.eta)⊆oldWindow H i := by
    intro i z hz
    obtain ⟨p,rfl⟩ := hz
    exact ((inner i).image_in (mem_univ p)).1
  exact ⟨{
    cap_zero_caller := hCapZero
    opposing_zero_caller := hOppZero
    capRef := Tc
    opposingRef := Tg
    cap_image_open := actual_tube_image_open Tc.tube
    opposing_image_open := actual_tube_image_open Tg.tube
    images_disjoint := refined_tube_images_disjoint D B H Tc Tg
    cap_localized := cap_whole_tube_localized D B H W Tc
    opposing_localized := opposing_whole_tube_localized D B H W Tg
    inner := inner
    inner_disjoint := fun i j hij => (W.windows_disjoint hij).mono (hInnerIn i) (hInnerIn j)
    inner_compact_support := isCompact_iUnion (fun i => (inner i).collar.compact) }⟩

end Poincare4D.ActualOriginalTubeWindows
#print axioms Poincare4D.ActualOriginalTubeWindows.residualTubeWindowTarget_holds
