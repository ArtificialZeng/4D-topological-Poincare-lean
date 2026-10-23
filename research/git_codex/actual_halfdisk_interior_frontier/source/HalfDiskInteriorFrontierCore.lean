import HalfDiskInteriorFrontierTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualHalfDiskInteriorFrontier
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open ActualLensEdgeExchange WholeWhitneyCollar ActualRoundLensSource ActualRoundMixedTransport
open ManifoldRelativeImmersion ActualCollarImmersionBridge ActualRoundLensImageTransport

/-- Closedness concerns the literal supplied upper halfdisk. -/
theorem upperHalfDisk_isClosed : IsClosed upperHalfDisk :=
  (isClosed_le Complex.continuous_normSq continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_im)

theorem upperHalfDisk_isCompact : IsCompact upperHalfDisk := by
  apply (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset upperHalfDisk_isClosed
  intro z hz
  rw [mem_closedBall_zero_iff]
  have hn : ‖z‖^2 ≤ 1 := by simpa only [Complex.normSq_eq_norm_sq] using hz.1
  nlinarith [norm_nonneg z]

theorem frontier_halfDisk_subset : frontier upperHalfDisk ⊆ upperHalfDisk := by
  simpa only [upperHalfDisk_isClosed.closure_eq] using
    (frontier_subset_closure : frontier upperHalfDisk ⊆ closure upperHalfDisk)

theorem frontier_halfDisk_in_source : frontier upperHalfDisk ⊆ sourceHalfPlane :=
  frontier_halfDisk_subset.trans halfDisk_in_source

/-- A genuine partial-homeomorphism IsImage relation, with both whole sets
inside its true domains; this controls interior and frontier separately. -/
theorem lensChart_isImage : lensChart.toOpenPartialHomeomorph.IsImage upperHalfDisk lens := by
  apply OpenPartialHomeomorph.IsImage.of_image_eq
  change toLens '' (sourceHalfPlane ∩ upperHalfDisk) = targetHalfPlane ∩ lens
  rw [inter_eq_right.mpr halfDisk_in_source,inter_eq_right.mpr lens_in_target,
    toLens_image_halfDisk]

theorem toLens_image_interior : toLens '' interior upperHalfDisk = interior lens := by
  have h := lensChart_isImage.interior.image_eq
  change toLens '' (sourceHalfPlane ∩ interior upperHalfDisk) =
    targetHalfPlane ∩ interior lens at h
  rwa [inter_eq_right.mpr (interior_subset.trans halfDisk_in_source),
    inter_eq_right.mpr (interior_subset.trans lens_in_target)] at h

theorem toLens_image_frontier : toLens '' frontier upperHalfDisk = frontier lens := by
  have h := lensChart_isImage.frontier.image_eq
  have hl : frontier lens ⊆ lens := by
    simpa only [isCompact_lens.isClosed.closure_eq] using
      (frontier_subset_closure : frontier lens ⊆ closure lens)
  change toLens '' (sourceHalfPlane ∩ frontier upperHalfDisk) =
    targetHalfPlane ∩ frontier lens at h
  rwa [inter_eq_right.mpr frontier_halfDisk_in_source,
    inter_eq_right.mpr (hl.trans lens_in_target)] at h

theorem originalCoordinates_image_interior :
    originalCoordinates '' interior upperHalfDisk = interior lens := by
  change (sigma ∘ toLens) '' interior upperHalfDisk = interior lens
  rw [Set.image_comp,toLens_image_interior,sigma_image_interior]

theorem originalCoordinates_image_frontier :
    originalCoordinates '' frontier upperHalfDisk = frontier lens := by
  change (sigma ∘ toLens) '' frontier upperHalfDisk = frontier lens
  rw [Set.image_comp,toLens_image_frontier,sigma_image_frontier]

/-- Exact image transfer for any set on which the source coordinates have
the stated image; no injectivity of beta is needed. -/
theorem originalHalfDiskMap_image_of_coordinates_image {X : Type} (β : ℂ → X)
    {U : Set ℂ} {V : Set (ℝ×ℝ)} (hUV : originalCoordinates '' U = V) :
    originalHalfDiskMap β '' U = β '' (planeCoordinates ⁻¹' V) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨planeCoordinates.symm (originalCoordinates z),?_,rfl⟩
    change planeCoordinates (planeCoordinates.symm (originalCoordinates z)) ∈ V
    rw [planeCoordinates.apply_symm_apply,← hUV]
    exact mem_image_of_mem originalCoordinates hz
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨z,hz,he⟩ := (show planeCoordinates w ∈ originalCoordinates '' U by
      rw [hUV]; exact hw)
    refine ⟨z,hz,?_⟩
    change β (planeCoordinates.symm (originalCoordinates z)) = β w
    rw [he,planeCoordinates.symm_apply_apply]

theorem globalHalfDiskMap_image_of_coordinates_image {X : Type} (β : ℂ → X)
    {U : Set ℂ} {V : Set (ℝ×ℝ)} (hU : U ⊆ upperHalfDisk)
    (hUV : originalCoordinates '' U = V) :
    globalHalfDiskMap β '' U = β '' (planeCoordinates ⁻¹' V) := by
  rw [← originalHalfDiskMap_image_of_coordinates_image β hUV]
  apply Set.image_congr
  intro z hz
  exact globalHalfDiskMap_eqOn β (upperHalfDisk_subset_strip (hU hz))

theorem globalHalfDiskMap_image_interior {X : Type} (β : ℂ → X) :
    globalHalfDiskMap β '' interior upperHalfDisk = β '' (planeCoordinates ⁻¹' interior lens) :=
  globalHalfDiskMap_image_of_coordinates_image β interior_subset originalCoordinates_image_interior

theorem globalHalfDiskMap_image_frontier {X : Type} (β : ℂ → X) :
    globalHalfDiskMap β '' frontier upperHalfDisk = β '' (planeCoordinates ⁻¹' frontier lens) :=
  globalHalfDiskMap_image_of_coordinates_image β frontier_halfDisk_subset originalCoordinates_image_frontier

theorem halfDiskInteriorFrontierTarget_holds : halfDiskInteriorFrontierTarget :=
  ⟨upperHalfDisk_isCompact,upperHalfDisk_isClosed,frontier_halfDisk_in_source,
    originalCoordinates_image_interior,originalCoordinates_image_frontier,
    fun _ β => ⟨globalHalfDiskMap_image_interior β,globalHalfDiskMap_image_frontier β⟩⟩

end Poincare4D.ActualHalfDiskInteriorFrontier
