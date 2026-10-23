import HalfDiskLensGeometry
import LensExchangeCore

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualHalfDiskLensCoordinates
open ActualLensEdgeExchange WholeWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualSmoothMorseNormalProducts SameRichCollarGenericDisk DifferentialGeometry.Topology

/-- The original first sheet is stationary: its lower lens arc corresponds
to the old upper semicircle. The original moving upper arc corresponds to
the old diameter, with the exact same affine clock on both entire arcs. -/
def originalCoordinates (z : ℂ) : ℝ × ℝ := sigma (toLens z)

theorem originalCoordinates_circle (t : ℝ) :
    originalCoordinates (WhitneyBoundaryRealization.UpperArc.circle t) = diam ((t+1)/2) := by
  simp only [originalCoordinates, toLens_circle, sigma_upper]

theorem originalCoordinates_real (t : ℝ) : originalCoordinates (t : ℂ) = upper ((t+1)/2) := by
  simp only [originalCoordinates, toLens_real, sigma_diam]

theorem originalCoordinates_image : originalCoordinates '' upperHalfDisk = lens := by
  change (sigma ∘ toLens) '' upperHalfDisk = lens
  rw [Set.image_comp, toLens_image_halfDisk, sigma_image_lens]

theorem originalCoordinates_smooth : ContDiffOn ℝ ∞ originalCoordinates sourceHalfPlane :=
  contDiff_sigma.comp_contDiffOn smooth_toLens

theorem originalCoordinates_injective : InjOn originalCoordinates sourceHalfPlane :=
  edgeExchangeDiffeomorph.injective.injOn.comp lensChart.injOn (fun _ _ => mem_univ _)

def originalHalfDiskMap {X : Type} (β : ℂ → X) : ℂ → X :=
  β ∘ planeCoordinates.symm ∘ originalCoordinates

theorem originalHalfDiskMap_image {X : Type} (β : ℂ → X) :
    originalHalfDiskMap β '' upperHalfDisk = β '' (planeCoordinates ⁻¹' lens) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨planeCoordinates.symm (originalCoordinates z),?_,rfl⟩
    change planeCoordinates (planeCoordinates.symm (originalCoordinates z)) ∈ lens
    rw [planeCoordinates.apply_symm_apply, ← originalCoordinates_image]
    exact mem_image_of_mem originalCoordinates hz
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨z,hz,he⟩ := (show planeCoordinates w ∈ originalCoordinates '' upperHalfDisk by
      rw [originalCoordinates_image]; exact hw)
    refine ⟨z,hz,?_⟩
    change β (planeCoordinates.symm (originalCoordinates z)) = β w
    rw [he,planeCoordinates.symm_apply_apply]

theorem actual_original_boundary_parameters
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {r s : ℝ} {O Q : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
    {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
    {a : NormalBall r} {b : NormalBall s} {A : TubeArcData O T Q S a b}
    {C : WholeCollar O T Q S a b A} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}
    (B : ProtectedGenericDisk C F N) (t : unitInterval) :
    originalHalfDiskMap B.beta (WhitneyBoundaryRealization.UpperArc.circle (2*(t:ℝ)-1)) =
        A.arcs.leftExtension t ∧
    originalHalfDiskMap B.beta ((2*(t:ℝ)-1 : ℝ) : ℂ) = A.arcs.rightExtension t := by
  constructor
  · change B.beta (planeCoordinates.symm (originalCoordinates
      (WhitneyBoundaryRealization.UpperArc.circle (2*(t:ℝ)-1)))) = _
    rw [originalCoordinates_circle, show (2*(t:ℝ)-1+1)/2=(t:ℝ) by ring]
    exact B.left t
  · change B.beta (planeCoordinates.symm (originalCoordinates ((2*(t:ℝ)-1 : ℝ) : ℂ))) = _
    rw [originalCoordinates_real, show (2*(t:ℝ)-1+1)/2=(t:ℝ) by ring]
    exact B.right t

end Poincare4D.ActualHalfDiskLensCoordinates
