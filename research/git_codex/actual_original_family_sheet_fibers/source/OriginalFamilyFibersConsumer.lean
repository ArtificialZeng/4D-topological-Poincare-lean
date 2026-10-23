import OriginalFamilyFibersCore
import OriginalFamilyFibersConsumerTarget
import NativeRoundPositionMain
import RoundTransportCore
import OriginalMixedPositionMain
import ManifoldFiniteFamilyDiskClearing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical BigOperators
namespace Poincare4D.ActualOriginalFamilySheetFibers
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open CleanSphereArcs WhiskeredWhitney SignedWhitneyFillings SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries DifferentialGeometry.Topology
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualNativeDualClearingNext ActualRoundMixedTransport ActualRoundLensSource
open ActualNativeRoundPositionProducer ActualNativeStartData
open ManifoldArcRealization.FiniteFamilyDiskClearing

open ActualOriginalFamilyMixedPosition ActualOriginalRoundStartAssembly
open ActualNativeExitData ActualRoundExitRegularity ActualRoundExitGerm

/-- The actual original StartData and ExitData producers now consume the SAME
family and ANY already specified admissible round maps. No disk or source map
is chosen again, and the full original family conclusions remain available. -/
theorem originalFamilySheetFibersConsumerTarget_holds : originalFamilySheetFibersConsumerTarget := by
  intro X _ _ _ _ ι _ r s O T Q S₂ a b A gammaL gammaR E W F N B hW f g hf hg harcs hdisj
  obtain ⟨V,Bfinal,hcore,havoid,hpairs,hhits,hfront,hexit,hpos,hno,hunique⟩ :=
    originalFamilySheetFibersTarget_holds X ι r s O T Q S₂ a b A gammaL gammaR E W F N B
      hW f g hf hg harcs hdisj
  have hfull (i : ι) : originalInteriorSheetPosition (Bfinal i).beta (normalSlice O T a) :=
    ⟨(hpos i).1,(hpos i).2,hunique i⟩
  refine ⟨V,Bfinal,hcore,havoid,hpairs,hhits,hfront,hexit,hpos,hno,hunique,hfull,?_⟩
  intro α hc hs he hr
  have htransport (i : ι) := roundMixedTransportTarget_holds X (Bfinal i).beta (normalSlice O T a)
    (Bfinal i).smooth (Bfinal i).rank (Bfinal i).pairs_finite (hfull i)
    roundLensHomeomorphTarget_holds (α i) (hc i) (hs i) (he i) (hr i)
  have hposition (i : ι) :
      Position (I:=sphereComplexModel) (J:=JFour) (originalSphereMap O T a)
        (roundDiskMap (Bfinal i).beta (α i))
        (roundExceptionSet (roundDiskMap (Bfinal i).beta (α i))) (-Complex.I) := by
    obtain ⟨dexit,_,_,_⟩ := actual_original_round_exit_data (Bfinal i) (hW i) (α i)
      (hs i) (he i) (hr i (-Complex.I) (sphere_subset_closedBall lower_exit_sphere)
        lower_exit_not_corner) univ isOpen_univ (mem_univ _)
    refine { smooth := originalSphereMap_smooth O T a
             immersion := originalSphereMap_immersion O T a
             proper := originalSphereMap_proper O T a
             normal := originalSphereMap_normal O T a
             finite_hits := (htransport i).2.2.2.2.1
             interior := ?_
             exit := ⟨dexit⟩ }
    intro z hz
    refine ⟨(htransport i).2.2.2.2.2 z hz.1 hz.2,?_⟩
    obtain ⟨x,hx⟩ := hz.2
    obtain ⟨d,_⟩ := actual_round_start_data r O T a (Bfinal i).beta (Bfinal i).smooth
      (hfull i) (α i) (hs i) (he i) (hr i) z hz.1 x hx
    exact ⟨d⟩
  refine ⟨?_,⟨hposition,?_⟩⟩
  · intro i
    obtain ⟨hδ,hE,hδs,hreg,hhit,hav⟩ := htransport i
    obtain ⟨hq,hqe,_,_⟩ := actual_fixed_round_exit_regularity X r s O T Q S₂ a b (A i)
      (W i).collar (F i) (N i) (Bfinal i) (α i) (hs i) (he i) (hr i)
    exact ⟨hδ,hE,hδs,hreg,hhit,hav,hq,hqe⟩
  · obtain ⟨_,h,hh,_hi⟩ := roundLensHomeomorphTarget_holds
    exact round_no_triples_of_whole_lens (originalSphereMap O T a) (normalSlice O T a)
      (fun i=>(Bfinal i).beta) subset_rfl hno (fun i=>roundToOriginal (α i))
      (fun i z hz=>source_mem h hh (α i) (he i) z hz)

end Poincare4D.ActualOriginalFamilySheetFibers
