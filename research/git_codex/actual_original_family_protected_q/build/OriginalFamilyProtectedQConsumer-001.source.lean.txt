import OriginalFamilyProtectedQCore
import MovingCollarIsolation
import OriginalSingleClearingMain
import OriginalFamilyProtectedQConsumerTarget
import NativeRoundPositionMain
import RoundTransportCore
import OriginalMixedPositionMain
import ManifoldFiniteFamilyDiskClearing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical BigOperators
namespace Poincare4D.ActualOriginalFamilyProtectedQ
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
theorem originalFamilyProtectedQConsumerTarget_holds : originalFamilyProtectedQConsumerTarget := by
  intro X _ _ _ _ ι _ r s O T Q S₂ a b A gammaL gammaR E W F N B hW f g hf hg hfg harcs hdisj
  obtain ⟨V,Bfinal,hcore,havoid,hpairs,hhits,hfront,hexit,hpos,hno,hunique,hmoving,hcommon⟩ :=
    originalFamilyProtectedQLeavesTarget_holds X ι r s O T Q S₂ a b A gammaL gammaR E W F N B
      hW f g hf hg hfg harcs hdisj
  have hfull (i : ι) : originalInteriorSheetPosition (Bfinal i).beta (normalSlice O T a) :=
    ⟨(hpos i).1,(hpos i).2,hunique i⟩
  have hQclosed := (normalSlice_closedEmbedding Q S₂ b).isClosed_range
  refine ⟨V,Bfinal,hcore,havoid,hpairs,hhits,hfront,hexit,hpos,hno,hunique,hmoving,hcommon,hQclosed,hfull,?_⟩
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
  have hround (i : ι) :
      let δ := roundDiskMap (Bfinal i).beta (α i)
      let Eδ := roundExceptionSet δ
      Continuous δ ∧ Eδ.Finite ∧ ContMDiffOn IPlane JFour ∞ δ Eδᶜ ∧
      (∀ z∈closedBall (0:ℂ) 1, z∉Eδ → Injective (mfderiv IPlane JFour δ z) ∧
        ∀ w∈closedBall (0:ℂ) 1, δ w=δ z → w=z) ∧
      {z : ℂ | ‖z‖<1 ∧ δ z∈range (normalSlice O T a)}.Finite ∧
      (∀ z : ℂ, ‖z‖<1 → δ z∈range (normalSlice O T a) → z∉Eδ) ∧
      (-Complex.I)∈sphere (0:ℂ) 1 ∧ (-Complex.I)∉Eδ := by
    obtain ⟨hδ,hE,hδs,hreg,hhit,hav⟩ := htransport i
    obtain ⟨hq,hqe,_,_⟩ := actual_fixed_round_exit_regularity X r s O T Q S₂ a b (A i)
      (W i).collar (F i) (N i) (Bfinal i) (α i) (hs i) (he i) (hr i)
    exact ⟨hδ,hE,hδs,hreg,hhit,hav,hq,hqe⟩
  obtain ⟨_,h,hh,hi⟩ := roundLensHomeomorphTarget_holds
  have hfam : FamilyPosition (I:=sphereComplexModel) (J:=JFour) (originalSphereMap O T a)
      (fun i=>roundDiskMap (Bfinal i).beta (α i))
      (fun i=>roundExceptionSet (roundDiskMap (Bfinal i).beta (α i))) (fun _=>(-Complex.I)) := by
    refine ⟨hposition,?_⟩
    exact round_no_triples_of_whole_lens (originalSphereMap O T a) (normalSlice O T a)
      (fun i=>(Bfinal i).beta) subset_rfl hno (fun i=>roundToOriginal (α i))
      (fun i z hz=>source_mem h hh (α i) (he i) z hz)
  have hfiniteQ (i : ι) :
      {z : ℂ | ‖z‖<1 ∧ roundDiskMap (Bfinal i).beta (α i) z∈range (normalSlice Q S₂ b)}.Finite := by
    apply Set.Finite.of_injOn (f:=roundToOriginal (α i))
      (t:={z : ℂ | planeCoordinates z∈interior lens ∧ (Bfinal i).beta z∈range (normalSlice Q S₂ b)})
      ?_ ?_ (hmoving i)
    · rintro z ⟨hz,hzQ⟩
      exact ⟨source_interior h hh hi (α i) (he i) z (mem_ball_zero_iff.mpr hz),hzQ⟩
    · intro z hz w hw heq
      exact source_injective h hh (α i) (he i) (mem_closedBall_zero_iff.mpr hz.1.le)
        (mem_closedBall_zero_iff.mpr hw.1.le) heq
  have hqQ (i : ι) : roundDiskMap (Bfinal i).beta (α i) (-Complex.I)∉range (normalSlice Q S₂ b) := by
    change (Bfinal i).beta (roundToOriginal (α i) (-Complex.I))∉_
    rw [original_exit_source_value (α i) (he i)]
    exact original_lower_value_avoids_moving (W i) (Bfinal i) f g hg (harcs i)
      ⟨1/2,by norm_num⟩ (by intro hh; have := congrArg Subtype.val hh; norm_num at this)
      (by intro hh; have := congrArg Subtype.val hh; norm_num at this)
  have hinterQ (i : ι) (z : ℂ)
      (hz : z∈interiorHits (originalSphereMap O T a) (roundDiskMap (Bfinal i).beta (α i))) :
      roundDiskMap (Bfinal i).beta (α i) z∉range (normalSlice Q S₂ b) :=
    hcommon i (roundToOriginal (α i) z)
      (source_interior h hh hi (α i) (he i) z (mem_ball_zero_iff.mpr hz.1)) hz.2
  refine ⟨hround,hfam,hfiniteQ,hqQ,hinterQ,?_⟩
  intro P hP
  have hcross (i j : ι) (hij : i≠j) :
      {z : ℂ | ‖z‖<1 ∧ roundDiskMap (Bfinal i).beta (α i) z∈
        roundDiskMap (Bfinal j).beta (α j) '' closedBall (0:ℂ) 1}.Finite := by
    apply Set.Finite.of_injOn (f:=roundToOriginal (α i))
      (t:={z : ℂ | z∈planeCoordinates⁻¹'lens ∧ (Bfinal i).beta z∈
        (Bfinal j).beta '' (planeCoordinates⁻¹'lens)}) ?_ ?_ (hhits i j hij)
    · rintro z ⟨hz,w,hw,heq⟩
      exact ⟨source_mem h hh (α i) (he i) z (mem_closedBall_zero_iff.mpr hz.le),
        roundToOriginal (α j) w,source_mem h hh (α j) (he j) w hw,heq⟩
    · intro z hz w hw heq
      exact source_injective h hh (α i) (he i) (mem_closedBall_zero_iff.mpr hz.1.le)
        (mem_closedBall_zero_iff.mpr hw.1.le) heq
  have hqother (i : ι) : roundDiskMap (Bfinal i).beta (α i) (-Complex.I)∉
      otherDisks (fun j=>roundDiskMap (Bfinal j).beta (α j)) i := by
    intro hhit
    obtain ⟨j,hj⟩ := mem_iUnion.mp hhit
    obtain ⟨hji,w,hw,heq⟩ := mem_iUnion.mp hj
    have hfrontq : roundToOriginal (α i) (-Complex.I)∈planeCoordinates⁻¹'frontier lens := by
      rw [original_exit_source_value (α i) (he i)]
      change planeCoordinates (planeCoordinates.symm (WholeWhitneyCollar.diam (1/2)))∈frontier lens
      rw [planeCoordinates.apply_symm_apply]
      exact (lens_frontier_iff (lensDiam ⟨1/2,by norm_num⟩)).mpr (Or.inl rfl)
    exact hexit i _ hfrontq j hji
      ⟨roundToOriginal (α j) w,source_mem h hh (α j) (he j) w hw,heq⟩
  exact ActualNativeProtectedFamilyClearing.nativeProtectedFamilyClearingTarget_holds
    X _ (CellBoundary 3) sphereComplexModel (originalSphereMap O T a)
    (normalSlice_closedEmbedding O T a).injective
    (NativeInteriorWorkingRegion.native_normalSlice_interior O T a)
    (originalSphereMap_smooth O T a) (originalSphereMap_immersion O T a)
    ι (fun i=>roundDiskMap (Bfinal i).beta (α i)) (fun i=>(hround i).1)
    (fun i=>roundExceptionSet (roundDiskMap (Bfinal i).beta (α i))) (fun i=>(hround i).2.1)
    (fun i=>ActualOriginalSingleDiskClearing.round_exceptions_subset_closedDisk _)
    (fun i=>(hround i).2.2.1)
    (fun i=>NativeInteriorWorkingRegion.protected_round_disk_interior (W i).collar (F i) (N i)
      (Bfinal i) h hh (α i) (he i))
    (fun i=>(hround i).2.2.2.1) hcross (fun _=>(-Complex.I))
    (fun i=>(hround i).2.2.2.2.2.2.1) (fun i=>(hround i).2.2.2.2.2.2.2)
    hqother hfam (range (normalSlice Q S₂ b)) hQclosed hfiniteQ hqQ hinterQ P hP

#print axioms originalFamilyProtectedQConsumerTarget_holds
end Poincare4D.ActualOriginalFamilyProtectedQ
