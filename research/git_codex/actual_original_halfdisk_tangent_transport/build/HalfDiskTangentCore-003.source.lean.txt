import HalfDiskTangentTarget
import SameRichGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalHalfDiskTangentTransport
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualWhitneyCircle
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {r s : ℝ} {O Q : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
    {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
    {a : NormalBall r} {b : NormalBall s} {A : TubeArcData O T Q S a b}
    {C : WholeCollar O T Q S a b A} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open CollarFillingInsertion

lemma radial_mfderiv_injective (t : ℝ) :
    Injective (mfderiv IPlane IPlane WhitneyBoundaryRealization.UpperArc.radial (t:ℂ)) := by
  rw [mfderiv_eq_fderiv, (WhitneyBoundaryRealization.UpperArc.hasFDerivAt_radial t).fderiv]
  exact (NormedSpace.fromTangentSpace _).symm.injective.comp
    ((WhitneyBoundaryRealization.UpperArc.derivative_injective t).comp
      (NormedSpace.fromTangentSpace _).injective)

lemma radial_mfderiv_surjective (t : ℝ) :
    Surjective (mfderiv IPlane IPlane WhitneyBoundaryRealization.UpperArc.radial (t:ℂ)) :=
  LinearMap.surjective_of_injective (radial_mfderiv_injective t)

lemma original_disk_range (B : ProtectedGenericDisk C F N)
    (p : WholeWhitneyCollar.Plane) (hp : p ∈ interior B.K) :
    (mfderiv IPlane JFour B.beta (planeCoordinates.symm p)).range =
      (mfderiv planeModel JFour C.map p).range := by
  exact (beta_coordinate_range B.beta B.smooth p).symm.trans
    ((B.native_plane p hp).2.2.trans (map_tangent_cast (B.native_plane p hp).1.symm _))

lemma original_halfDisk_range (B : ProtectedGenericDisk C F N)
    (z : ℂ) (hz : z ∈ upperHalfDisk) :
    (mfderiv IPlane JFour (globalHalfDiskMap B.beta) z).range =
      (mfderiv IPlane JFour B.beta (originalCoordinateChart z)).range := by
  rw [globalHalfDiskMap_mfderiv B.beta (upperHalfDisk_subset_strip hz)]
  change (mfderiv IPlane JFour (B.beta ∘ originalCoordinateChart) z).range = _
  have hl := originalCoordinateChart_local (halfDisk_in_source hz)
  rw [mfderiv_comp z (B.smooth.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))]
  apply SetLike.coe_injective
  exact (hl.mfderivToContinuousLinearEquiv (by simp)).surjective.range_comp _

theorem actualHalfDiskTangentTarget_holds (B : ProtectedGenericDisk C F N) :
    actualHalfDiskTangentTarget B := by
  intro t ht
  have hz : WhitneyBoundaryRealization.UpperArc.circle t ∈ upperHalfDisk :=
    ⟨by simp, WhitneyBoundaryRealization.UpperArc.circle_im_nonneg ht⟩
  have hu : (t+1)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
  have hf : WholeWhitneyCollar.diam ((t+1)/2) ∈ frontier lens :=
    (lens_frontier_iff (lensDiam ⟨(t+1)/2,hu⟩)).mpr (Or.inl rfl)
  have hpoint : originalCoordinateChart (WhitneyBoundaryRealization.UpperArc.circle t) =
      planeCoordinates.symm (WholeWhitneyCollar.diam ((t+1)/2)) := by
    rw [originalCoordinateChart_apply, originalCoordinates_circle]
  have hcomp := mfderiv_comp (t:ℂ)
    ((globalHalfDiskMap_smooth B.smooth).mdifferentiableAt (by simp))
    (WhitneyBoundaryRealization.UpperArc.contDiff_radial.contMDiff.mdifferentiableAt (by simp))
  rw [WhitneyBoundaryRealization.UpperArc.radial_real] at hcomp
  constructor
  · have hr : (mfderiv IPlane JFour
        (globalHalfDiskMap B.beta ∘ WhitneyBoundaryRealization.UpperArc.radial) (t:ℂ)).range =
        (mfderiv IPlane JFour (globalHalfDiskMap B.beta)
          (WhitneyBoundaryRealization.UpperArc.circle t)).range := by
      rw [hcomp]
      apply SetLike.coe_injective
      exact (radial_mfderiv_surjective t).range_comp _
    rw [hr, original_halfDisk_range B _ hz, hpoint]
    exact original_disk_range B _ (B.frontier_K hf)
  · rw [hcomp, globalHalfDiskMap_mfderiv B.beta (upperHalfDisk_subset_strip hz)]
    exact (actual_original_halfDisk_rank B _ hz).comp (radial_mfderiv_injective t)

end Poincare4D.ActualOriginalHalfDiskTangentTransport
