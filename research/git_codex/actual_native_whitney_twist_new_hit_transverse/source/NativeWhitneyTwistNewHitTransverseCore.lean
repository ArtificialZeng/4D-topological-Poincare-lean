import NativeWhitneyTwistNewHitSphereChart
import NativeWhitneyTwistNewHitDiskChart
import FrequencyIncidence
import InteriorSelfPairs

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyTwistNewHitTransverse
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs sphereDoubleImages)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource lowerTwistFitInverse lowerTwistFitDomain)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDomain)
open ActualNativeWhitneyTwistPatchTransition
  (fittedPatchPosition fittedPatch_chart_mem fittedPatch_point_eq nativeTwistRectangle_subset_domain)
open ActualIntegerFrequencyTwistPatch
  (addedSource added_source_eq angle_m multiSheetReading multi_crossing_bijective)
open ClosedBoundaryTwistPatch (rectangle)
open ActualWholeWhitneyBoundarySection (complexLens)
open OriginalBoundaryCleanWhitneyFilling (coordinate_preimage_interior)

theorem nativeWhitneyTwistNewHitTransverseTarget_holds : nativeWhitneyTwistNewHitTransverseTarget := by
  intro X ι _ _ _ _ S g R E i j D Z hS hRank hRead d
  constructor
  · intro p hp q hq he
    have hPD := nativeTwistRectangle_subset_domain hp.1
    have hQD := nativeTwistRectangle_subset_domain hq.1
    exact Z.twist.fit.physical_injective ⟨hPD,hp.2.1.le⟩ ⟨hQD,hq.2.1.le⟩
      ((Z.twist.model_read p hPD).symm.trans (he.trans (Z.twist.model_read q hQD)))
  · intro q hq x A
    let p : rectangle := ⟨q,hq.1⟩
    have hQD := nativeTwistRectangle_subset_domain hq.1
    have hxD : x ∈ lowerTwistActualDomain Z.δ := by
      change lowerTwistFitInverse Z.δ (lowerTwistFitSource Z.δ q) ∈ lowerTwistFitDomain
      rw [Z.twist.fit.source_left_inv q]
      exact hQD
    have hxI : x ∈ interior complexLens := by
      have hI := (Z.twist.fit.source_side q hQD).2.2.mpr hq.2.1
      rw [coordinate_preimage_interior] at hI
      exact hI
    have hxS : d x ∈ range S :=
      (Z.twist.on_disk_sphere_hits x (interior_subset hxI) hxD).mpr (Or.inr ⟨q,hq,rfl⟩)
    have hPos := fittedPatch_chart_mem Z.twist Z.box_source p
    have hx : d x = Z.Ψ (fittedPatchPosition Z.δ Z.m q) := fittedPatch_point_eq Z.twist p
    have hxT : d x ∈ Z.Ψ.target := hx.symm ▸ Z.Ψ.map_source hPos
    have hxInv := (congrArg (fun y : X => Z.Ψ.symm y) hx).trans (Z.Ψ.left_inv hPos)
    obtain ⟨s,hs⟩ := hxS
    have hUnique (t) (ht : S t = d x) : t = s := by
      by_contra hne
      have hPair : (t,s) ∈ spherePairs S := ⟨hne,ht.trans hs.symm⟩
      have hBad : d x ∈ sphereDoubleImages S := ⟨t,⟨(t,s),hPair,rfl⟩,ht⟩
      exact (Z.twist.homotopy_room 1 x hxD).2 (Or.inr hBad)
    have hSphere := correctedSphereChart_range_eq_kernel Z.Ψ S hS s (hRank s)
      (hs.symm ▸ hxT) hRead
    have hShape : q ∈ rectangle ∧ q.2 = 1/2 ∧ Real.sin (angle_m Z.m q.1) = 1 := by
      rw [added_source_eq] at hq
      exact hq
    have hQ : q = (q.1,(1/2 : ℝ)) := Prod.ext rfl hShape.2.1
    have hModel : Bijective (fderiv ℝ (multiSheetReading Z.m) q) :=
      (congrArg (fun w => Bijective (fderiv ℝ (multiSheetReading Z.m) w)) hQ).mpr
        (multi_crossing_bijective Z.m hShape.2.2)
    have hDisk : Bijective (correctedChartSheetNormal.comp A) :=
      fittedDiskChartNormal_bijective Z.twist Z.box_source p hModel
    exact ⟨hxI,hxD,hxT,hxInv,s,hs,hUnique,hSphere,hDisk,
      correctedChartRanges_complementary A _ hSphere hDisk⟩

end Poincare4D.ActualNativeWhitneyTwistNewHitTransverse
#print axioms Poincare4D.ActualNativeWhitneyTwistNewHitTransverse.nativeWhitneyTwistNewHitTransverseTarget_holds
