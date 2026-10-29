import CanonicalPatchRebuildTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalPatchRebuild
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalOpenWindows ActualOriginalTubeWindows ActualOriginalOpenNeighborhood
open ActualOriginalPatchGluing ActualOriginalSourceGraph ActualCanonicalResidualTubes
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Compose actual refinements, preserving LITERALLY the second chosen tube. -/
def refinement_comp {d : ℂ → X} {S A : Set ℂ} {U V V' : Set X}
    {F : FullDiskNormalFamily d S} {T : SubcoreTube F A U}
    (E : ExistingTubeRefinement T V) (E' : ExistingTubeRefinement E.tube V') :
    ExistingTubeRefinement T V' where
  tube := E'.tube
  base_old := E'.base_old.trans E.base_old
  radius_old := E'.radius_old.trans E.radius_old
  product_old := E'.product_old.trans E.product_old
  image_old := E'.image_old.trans E.image_old

/-- EXACT already-canonical tubes, with real NEW inner collars and old whole-cell
matching-window localization. No new arbitrary tube base is chosen. -/
theorem canonical_localized_exists {cap g : ℂ → X} {r : ℝ}
    {J : JointFinitePlumbing cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r)}
    (D : ResidualTubePair cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r) J)
    (B : ∀ i,BranchPacket D i) (H : SeparatedOriginalCollars D B)
    (W : FiniteAttachingWindows D B H)
    (L : WindowLocalizedResidualTubes D B H) (N : PhysicalOpenNeighborhood D B H L)
    (G : MarkedPatchGluing D B H L N) (R : SourceImageRealization D B H L N G)
    (K : OriginalCanonicalTubePair D B H L N G R) (hSource : ResidualSourceBoundary J) :
    ∃ Lnew : WindowLocalizedResidualTubes D B H,
      Lnew.capRef.tube=K.capNormalized.refinement.tube ∧
      Lnew.opposingRef.tube=K.opposingNormalized.refinement.tube := by
  let Tc := refinement_comp L.capRef K.capNormalized.refinement
  let Tg := refinement_comp L.opposingRef K.opposingNormalized.refinement
  obtain ⟨inner⟩ := produce_inner_common_collars D B H W Tc Tg hSource
  let : Finite (BranchIndex cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r)) := H.index_finite
  have hInnerIn : ∀ i,range (bundleMap (innerBundle D H i) (inner i).collar.room.eps
      (inner i).collar.room.eta)⊆oldWindow H i := by
    intro i z hz
    obtain ⟨p,rfl⟩ := hz
    exact ((inner i).image_in (mem_univ p)).1
  let Lnew : WindowLocalizedResidualTubes D B H := {
    cap_zero_caller := L.cap_zero_caller
    opposing_zero_caller := L.opposing_zero_caller
    capRef := Tc
    opposingRef := Tg
    cap_image_open := actual_tube_image_open Tc.tube
    opposing_image_open := actual_tube_image_open Tg.tube
    images_disjoint := L.images_disjoint.mono
      K.capNormalized.refinement.image_old K.opposingNormalized.refinement.image_old
    cap_localized := fun j _ hx => L.cap_localized j ⟨K.capNormalized.refinement.image_old hx.1,hx.2⟩
    opposing_localized := fun j _ hx => L.opposing_localized j ⟨K.opposingNormalized.refinement.image_old hx.1,hx.2⟩
    inner := inner
    inner_disjoint := fun i j hij => (W.windows_disjoint hij).mono (hInnerIn i) (hInnerIn j)
    inner_compact_support := isCompact_iUnion (fun i => (inner i).collar.compact) }
  exact ⟨Lnew,rfl,rfl⟩

end Poincare4D.ActualCanonicalPatchRebuild
#print axioms Poincare4D.ActualCanonicalPatchRebuild.canonical_localized_exists
