import NativeTubeRoleThomTarget
import OriginalBandFiniteChartMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart ActualMorseSphereNormalFraming
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalHomologicalIncidence
open ActualNativeTubeRoleSymmetry ActualSphereFiniteLocalDegree TransverseSphereIntersections
open ActualOriginalParallelCollapseHomotopy
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem nativeTubeSphere_eq_sliceMap (a : NormalBall r) :
    nativeTubeSphere O T a = sliceMap O T a := by
  apply ContinuousMap.ext
  intro z
  change normalSlice O T a (cellBoundary3Sphere.symm z) =
    normalSlice O T a (cellSphereDiffeomorph.symm z)
  congr 1
  apply cellBoundary3Sphere.injective
  rw [cellBoundary3Sphere.apply_symm_apply,
    ←ActualOriginalSphereIdentification.original_source_sphere_eq]
  exact (cellSphereDiffeomorph.apply_symm_apply z).symm

/-- Sard selects an actual finite transverse pair inside the same two tubes.
The complete metric-source hit sets are finite images of the actual native
parameter meeting set. No finite/count/transversality success is an input. -/
theorem exists_actual_finite_transverse_pair (hr : 0 < r) (hs : 0 < s) :
    ∃ (a : NormalBall r) (b : NormalBall s),
      (nativeHits O T Q S a b).Finite ∧
      (nativeHits Q S O T b a).Finite ∧
      ∀ z w (h : normalSlice O T a z = normalSlice Q S b w),
        MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) z w h := by
  let b : NormalBall s := ⟨0,by simpa using hs⟩
  obtain ⟨a,_ha,htr,hfin,_himage⟩ := exists_small_finite_transverse_parallel_slice
    O T (normalSlice Q S b) (normalSlice_smooth Q S b) hr
    (parallelSliceFrame Q S b) (show (0:ℝ)<1 by norm_num)
  refine ⟨a,b,?_,?_,htr⟩
  · apply (hfin.image (fun q : CellBoundary 3 × CellBoundary 3 => sourceSphere q.1)).subset
    intro z hz
    obtain ⟨w,hw⟩ := hz
    refine ⟨(cellSphereDiffeomorph.symm z,cellSphereDiffeomorph.symm w),?_,?_⟩
    · exact hw.symm
    · exact cellSphereDiffeomorph.apply_symm_apply z
  · apply (hfin.image (fun q : CellBoundary 3 × CellBoundary 3 => sourceSphere q.2)).subset
    intro z hz
    obtain ⟨w,hw⟩ := hz
    refine ⟨(cellSphereDiffeomorph.symm w,cellSphereDiffeomorph.symm z),?_,?_⟩
    · exact hw
    · exact cellSphereDiffeomorph.apply_symm_apply z

/-- Exact finite-sum/global consumer of the still-unproved geometric Thom leaf.
This theorem is a reduction, not a supplier of either frozen raw target. -/
theorem nativeTubeRoleCoefficient_of_Thom (hThom : nativeTubeRoleThomTarget) :
    nativeTubeRoleCoefficientTarget := by
  intro X _ _ _ _ oX r s hr hs O T Q S eT eS
  obtain ⟨u,hu,hlocal⟩ := hThom X oX r s hr hs O T Q S eT eS
  obtain ⟨a₀,b₀,hf,hg,htr⟩ := exists_actual_finite_transverse_pair O T Q S hr hs
  obtain ⟨E,hpoint,_hback,_hfinite,hsum⟩ :=
    actual_native_hit_exchange X r s O T Q S a₀ b₀
  have hcount : tubeIncidenceDegree Q S eS (sliceMap O T a₀) =
      u * tubeIncidenceDegree O T eT (sliceMap Q S b₀) := by
    let _ := hf.fintype
    let _ := hg.fintype
    calc
      _ = ∑ᶠ p : nativeHits O T Q S a₀ b₀,
          actualTubeSourceIndex Q S eS (sliceMap O T a₀) b₀ hf p :=
        (originalTubeFiniteLocalDegreeTarget_holds X s Q S eS (sliceMap O T a₀) b₀ hf).2
      _ = ∑ᶠ q : nativeHits Q S O T b₀ a₀,
          actualTubeSourceIndex Q S eS (sliceMap O T a₀) b₀ hf (E.symm q) := hsum _
      _ = ∑ᶠ q : nativeHits Q S O T b₀ a₀,
          u * actualTubeSourceIndex O T eT (sliceMap Q S b₀) a₀ hg q := by
        apply finsum_congr
        intro q
        exact hlocal a₀ b₀ hf hg htr (E.symm q) q
          ((hpoint (E.symm q)).symm.trans (by rw [E.apply_symm_apply]))
      _ = u * ∑ᶠ q : nativeHits Q S O T b₀ a₀,
          actualTubeSourceIndex O T eT (sliceMap Q S b₀) a₀ hg q := by
        simp only [finsum_eq_sum_of_fintype,Finset.mul_sum]
      _ = _ := congrArg (fun k : ℤ => u*k)
        (originalTubeFiniteLocalDegreeTarget_holds X r O T eT (sliceMap Q S b₀) a₀ hg).2.symm
  refine ⟨u,hu,?_⟩
  intro a b
  have ha := tube_incidence_parallel Q S eS O T a a₀
  have hb := tube_incidence_parallel O T eT Q S b b₀
  rw [nativeTubeSphere_eq_sliceMap O T a,nativeTubeSphere_eq_sliceMap O T a₀] at ha
  rw [nativeTubeSphere_eq_sliceMap Q S b,nativeTubeSphere_eq_sliceMap Q S b₀] at hb
  exact ha.trans (hcount.trans (congrArg (fun k : ℤ => u*k) hb.symm))

#print axioms exists_actual_finite_transverse_pair
#print axioms nativeTubeRoleCoefficient_of_Thom
end Poincare4D.ActualNativeTubeRoleCoefficient
