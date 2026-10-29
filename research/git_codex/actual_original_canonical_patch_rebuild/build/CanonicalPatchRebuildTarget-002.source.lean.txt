import OriginalCanonicalResidualForget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalPatchRebuild
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual ActualOriginalJointWholeSource
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalOpenWindows ActualOriginalTubeWindows ActualOriginalOpenNeighborhood
open ActualOriginalPatchGluing ActualOriginalSourceGraph ActualCanonicalResidualTubes
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Rebuild a genuine neighborhood using EXACT already-normalized subtubes,
not newly reselected arbitrary tube bases. ALL original old objects remain data.
The resulting whole-neighborhood retraction/cell compatibility is NOT asserted. -/
structure CanonicalPatchRebuild {cap g : ℂ → X} {r : ℝ}
    {J : JointFinitePlumbing cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r)}
    (D : ResidualTubePair cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r) J)
    (B : ∀ i,BranchPacket D i) (H : SeparatedOriginalCollars D B)
    (L : WindowLocalizedResidualTubes D B H) (N : PhysicalOpenNeighborhood D B H L)
    (G : MarkedPatchGluing D B H L N) (R : SourceImageRealization D B H L N G)
    (K : OriginalCanonicalTubePair D B H L N G R) where
  localized : WindowLocalizedResidualTubes D B H
  cap_tube_eq : localized.capRef.tube=K.capNormalized.refinement.tube
  opposing_tube_eq : localized.opposingRef.tube=K.opposingNormalized.refinement.tube
  neighborhood : PhysicalOpenNeighborhood D B H localized
  gluing : MarkedPatchGluing D B H localized neighborhood
  realization : SourceImageRealization D B H localized neighborhood gluing
  union_old : openPlumbingUnion localized⊆openPlumbingUnion L
  toOld : PatchQuotient localized → PatchQuotient L
  open_embedding : IsOpenEmbedding toOld
  physical : ∀ p,(G.toPhysical (toOld p)).val=(gluing.toPhysical p).val
  source_mark : ∀ p,toOld (realization.toPatch (Quotient.mk (sourceSetoid J) p))=
    R.toPatch (Quotient.mk (sourceSetoid J) p)

def canonicalPatchRebuildTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (r : ℝ)
    (J : JointFinitePlumbing cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r))
    (D : ResidualTubePair cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r) J)
    (B : ∀ i,BranchPacket D i) (H : SeparatedOriginalCollars D B)
    (_W : FiniteAttachingWindows D B H)
    (L : WindowLocalizedResidualTubes D B H) (N : PhysicalOpenNeighborhood D B H L)
    (G : MarkedPatchGluing D B H L N) (R : SourceImageRealization D B H L N G)
    (K : OriginalCanonicalTubePair D B H L N G R),
    WholeSourceRecognition J → ResidualSourceBoundary J → Nonempty (CanonicalPatchRebuild D B H L N G R K)

end Poincare4D.ActualCanonicalPatchRebuild
#print axioms Poincare4D.ActualCanonicalPatchRebuild.canonicalPatchRebuildTarget
