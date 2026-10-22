import RoundTransportGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualRoundMixedTransport
open ManifoldRelativeImmersion WholeWhitneyCollar ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualNativeDualClearingNext ActualRoundLensSource

lemma corners_closed : IsClosed roundCorners := by
  exact ((Set.finite_singleton (1:ℂ)).insert (-1)).isClosed

lemma round_source_smooth (α : ℂ → WholeWhitneyCollar.Plane)
    (hs : ContDiffOn ℝ ∞ α roundCornersᶜ) :
    ContMDiffOn IPlane IPlane ∞ (roundToOriginal α) roundCornersᶜ := by
  apply contMDiffOn_iff_contDiffOn.mpr
  exact planeCoordinates.symm.contDiff.comp_contDiffOn hs

lemma round_source_derivative (α : ℂ → WholeWhitneyCollar.Plane)
    (hs : ContDiffOn ℝ ∞ α roundCornersᶜ) (z : ℂ) (hz : z ∉ roundCorners) :
    mfderiv IPlane IPlane (roundToOriginal α) z =
      planeCoordinates.symm.toContinuousLinearMap.comp (fderiv ℝ α z) := by
  rw [mfderiv_eq_fderiv]
  have ha : ContDiffAt ℝ ∞ α z := hs.contDiffAt (corners_closed.isOpen_compl.mem_nhds hz)
  exact (planeCoordinates.symm.hasFDerivAt.comp z (ha.differentiableAt (by simp)).hasFDerivAt).fderiv

lemma round_source_rank (α : ℂ → WholeWhitneyCollar.Plane)
    (hs : ContDiffOn ℝ ∞ α roundCornersᶜ) (z : ℂ) (hz : z ∉ roundCorners)
    (hr : Injective (fderiv ℝ α z)) :
    Injective (mfderiv IPlane IPlane (roundToOriginal α) z) := by
  rw [round_source_derivative α hs z hz]
  exact planeCoordinates.symm.injective.comp hr

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma round_disk_smooth (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β)
    (α : ℂ → WholeWhitneyCollar.Plane) (hs : ContDiffOn ℝ ∞ α roundCornersᶜ) :
    ContMDiffOn IPlane JFour ∞ (roundDiskMap β α) roundCornersᶜ := by
  exact hβ.comp_contMDiffOn (round_source_smooth α hs)

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma round_disk_derivative (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β)
    (α : ℂ → WholeWhitneyCollar.Plane) (hs : ContDiffOn ℝ ∞ α roundCornersᶜ)
    (z : ℂ) (hz : z ∉ roundCorners) :
    mfderiv IPlane JFour (roundDiskMap β α) z =
      (mfderiv IPlane JFour β (roundToOriginal α z)).comp
        (mfderiv IPlane IPlane (roundToOriginal α) z) := by
  have ha := (round_source_smooth α hs).contMDiffAt (corners_closed.isOpen_compl.mem_nhds hz)
  exact mfderiv_comp z (hβ.contMDiffAt.mdifferentiableAt (by simp))
    (ha.mdifferentiableAt (by simp))

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma round_disk_range (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β)
    (α : ℂ → WholeWhitneyCollar.Plane) (hs : ContDiffOn ℝ ∞ α roundCornersᶜ)
    (z : ℂ) (hz : z ∉ roundCorners) (hr : Injective (fderiv ℝ α z)) :
    (mfderiv IPlane JFour (roundDiskMap β α) z).range =
      (mfderiv IPlane JFour β (roundToOriginal α z)).range := by
  have hsurj : Surjective (mfderiv IPlane IPlane (roundToOriginal α) z) :=
    LinearMap.surjective_of_injective (f := (mfderiv IPlane IPlane (roundToOriginal α) z).toLinearMap)
      (round_source_rank α hs z hz hr)
  rw [round_disk_derivative β hβ α hs z hz]
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨mfderiv IPlane IPlane (roundToOriginal α) z w,rfl⟩
  · rintro ⟨w,hw⟩
    obtain ⟨u,rfl⟩ := hsurj w
    exact ⟨u,hw⟩

end Poincare4D.ActualRoundMixedTransport
