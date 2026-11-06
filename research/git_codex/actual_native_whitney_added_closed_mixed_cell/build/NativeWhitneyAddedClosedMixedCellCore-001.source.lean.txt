import NativeWhitneyAddedClosedMixedCellLiteral
import NativeWhitneyAddedSphereSourceRoomCore
import IsolatedMixedPlumbingCore
import MixedPlumbingShrink
import ClosedMixedPairCore
import MixedCellGeometry
import NativeWhitneyTwistPatchDerivative
import InteriorSelfPairs
import ExteriorIsolation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyAddedClosedMixedCell
open ManifoldRelativeImmersion (IPlane JFour)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualImmersionSelfPairs (tangentTransport)
open ActualNativeWhitneyAddedSphereSourceRoom
open ActualNativeWhitneyTwistPatchTransition (nativeTwistRectangle_subset_domain)
open OriginalBoundaryCleanWhitneyFilling (coordinate_preimage_interior)
open ActualOriginalDiskIsolation (compact_complexLens)
open ActualOriginalIsolatedMixedPlumbing
open ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs

/-- The closed cell of the two parametrized branches lies in the physical
sphere remainder separator, so its source and image laws cover the entire
original sphere and the entire corrected lens. -/
theorem nativeWhitneyAddedClosedMixedCellTarget_holds : nativeWhitneyAddedClosedMixedCellTarget := by
  intro X ι _ _ _ _ S g R E i j D C a s V d x hs ha hS hRank hSUnique hDUnique hCompl hV hxV
  let f := addedSphereBranch S s
  let K := closedBall (0 : ℂ) 1
  have haD := nativeTwistRectangle_subset_domain ha.1
  have hxI : x ∈ interior complexLens := by
    have h := (C.twist.fit.source_side a haD).2.2.mpr ha.2.1
    rwa [coordinate_preimage_interior] at h
  have h0I : (0 : ℂ) ∈ interior K := mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (ball_mem_nhds 0 zero_lt_one) ball_subset_closedBall)
  have hd := C.twist.smooth
  obtain ⟨Q⟩ := nativeWhitneyAddedSphereSourceRoomTarget_holds X S s (d x) hs 1 V
    hS hRank hSUnique zero_lt_one hV hxV
  have hfUnique (z : ℂ) (_hz : z ∈ K) (he : f z = d x) : z = 0 :=
    Q.source_injective ((hSUnique _ he).trans Q.source_center.symm)
  have hCompl' : IsCompl (mfderiv IPlane JFour d x).range
      (((tangentTransport Q.branch_center).toContinuousLinearMap.comp
        (mfderiv IPlane JFour f 0)).range) := by
    rw [Q.branch_range]
    exact hCompl
  have hDiff := nativeComplementaryDifferenceTarget_holds X d f x 0 Q.branch_center hCompl'
  obtain ⟨P₀⟩ := isolatedMixedPlumbingTarget_holds X d f hd Q.branch_smooth complexLens K
    compact_complexLens (isCompact_closedBall _ _) x 0 (d x) rfl Q.branch_center hxI h0I
    (C.twist.homotopy_interior 1 x (interior_subset hxI)) hDiff hDUnique hfUnique
  obtain ⟨P,_hChart,_hRadius,hPN,_hCell⟩ := mixedPlumbingShrinkTarget_holds X d f hd Q.branch_smooth
    complexLens K x 0 (d x) P₀ Q.room Q.room_open Q.room_center
  obtain ⟨J⟩ := closedMixedPairRecognitionTarget_holds X d f complexLens K x 0 (d x) P
  have hPRoom : P.neighborhood ⊆ Q.room := hPN.trans inter_subset_right
  have hCellRoom : mixedCell P ⊆ Q.room := (mixedCell_subset_neighborhood P).trans hPRoom
  have hSpherePreimage : S ⁻¹' mixedCell P =
      addedSphereSourceParam s '' closedBall (0 : ℂ) P.plumbing.radius := by
    ext t
    constructor
    · intro ht
      obtain ⟨z,hz,hzt⟩ := Q.room_source_exhaustive t (hCellRoom ht)
      have hz' : z ∈ K ∩ f ⁻¹' mixedCell P := by
        refine ⟨ball_subset_closedBall hz,?_⟩
        change S (addedSphereSourceParam s z) ∈ mixedCell P
        rwa [hzt]
      rw [J.right_source_preimage] at hz'
      exact ⟨z,hz',hzt⟩
    · rintro ⟨z,hz,rfl⟩
      have hz' : z ∈ K ∩ f ⁻¹' mixedCell P := by
        rw [J.right_source_preimage]
        exact hz
      exact hz'.2
  have hSphereImage : range S ∩ mixedCell P = f '' K ∩ mixedCell P := by
    ext b
    constructor
    · rintro ⟨⟨t,ht⟩,hb⟩
      obtain ⟨z,hz,hzt⟩ := Q.room_source_exhaustive t (ht.symm ▸ hCellRoom hb)
      exact ⟨⟨z,ball_subset_closedBall hz,(congrArg S hzt).trans ht⟩,hb⟩
    · rintro ⟨⟨z,_hz,hzb⟩,hb⟩
      exact ⟨⟨addedSphereSourceParam s z,hzb⟩,hb⟩
  refine ⟨{
    sphere_room := Q
    plumbing := P
    recognition := J
    neighborhood_in_sphere_room := hPRoom
    cell_inside := hCellRoom.trans Q.room_subset
    sphere_remainder_disjoint := Q.room_remainder.mono_left hCellRoom
    sphere_original_preimage := hSpherePreimage
    disk_original_preimage := J.left_source_preimage
    sphere_model_image := ?_
    disk_model_image := J.left_model_image
    common_image := ?_ }⟩
  · change P.plumbing.normalForm.chart '' (range S ∩ mixedCell P) = _
    rw [hSphereImage]
    exact J.right_model_image
  · change (d '' complexLens ∩ range S) ∩ mixedCell P = _
    rw [inter_assoc,hSphereImage,← inter_assoc]
    exact J.common_image

end Poincare4D.ActualNativeWhitneyAddedClosedMixedCell
