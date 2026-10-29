import OriginalSourceGraphTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSourceGraph
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalOpenWindows ActualOriginalTubeWindows ActualOriginalOpenNeighborhood ActualOriginalPatchGluing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

/-- Original parameter and correct source family, with membership supplied. -/
def sourceAt (S C : Set ℂ) : (t : Bool) → (z : ℂ) → z∈(if t then S else C) → SourceSum S C
  | true,z,hz => Sum.inl ⟨z,hz⟩
  | false,z,hz => Sum.inr ⟨z,hz⟩

def capResidualSource (J : JointFinitePlumbing cap g S C) (z : capResidual J) : SourceSum S C :=
  Sum.inl ⟨z.val,z.property.1⟩

def opposingResidualSource (J : JointFinitePlumbing cap g S C) (z : opposingResidual J) : SourceSum S C :=
  Sum.inr ⟨z.val,z.property.1⟩

/-- Actual compact original source image, faithfully realized as a CLOSED
marked subspace of SAME4D graph quotient. No retraction or CW assertion. -/
structure SourceImageRealization (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (L : WindowLocalizedResidualTubes D B H)
    (N : PhysicalOpenNeighborhood D B H L) (G : MarkedPatchGluing D B H L N) where
  graph : FiniteOriginalSourceGraph J
  sources_compact : IsCompact (univ : Set (SourceSum S C))
  quotient_compact : IsCompact (univ : Set (SourceQuotient J))
  image_compact : IsCompact (sourceImage cap g S C)
  toImage : SourceQuotient J ≃ₜ sourceImage cap g S C
  toImage_mk : ∀ p,(toImage (Quotient.mk (sourceSetoid J) p)).val=sourceEval cap g p
  toPatch : SourceQuotient J → PatchQuotient L
  closed_embedding : IsClosedEmbedding toPatch
  patch_range : range toPatch={q : PatchQuotient L | (G.toPhysical q).val∈sourceImage cap g S C}
  physical_mk : ∀ p,(G.toPhysical (toPatch (Quotient.mk (sourceSetoid J) p))).val=sourceEval cap g p
  cap_zero_agreement : ∀ z : capResidual J,
    toPatch (Quotient.mk (sourceSetoid J) (capResidualSource J z))=
      Quotient.mk (glueSetoid L) (capZeroPoint L z)
  opposing_zero_agreement : ∀ z : opposingResidual J,
    toPatch (Quotient.mk (sourceSetoid J) (opposingResidualSource J z))=
      Quotient.mk (glueSetoid L) (opposingZeroPoint L z)
  foot_agreement : ∀ i (z : ℂ),z∈ball (branchBundle D i (B i)).center
      (branchBundle D i (B i)).P.plumbing.radius →
    ∃ hs : z∈(if branchIsCap i then S else C),
      ∃ v : openPolydisk (cellRadius J i.1),
        v.val=(if i.2 then (0,z-(branchBundle D i (B i)).center) else (z-(branchBundle D i (B i)).center,0)) ∧
        toPatch (Quotient.mk (sourceSetoid J) (sourceAt S C (branchIsCap i) z hs))=
          Quotient.mk (glueSetoid L) (⟨Sum.inr i.1,v⟩ : PatchPoint L)

def sourceImageRealizationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (L : WindowLocalizedResidualTubes D B H)
    (N : PhysicalOpenNeighborhood D B H L) (G : MarkedPatchGluing D B H L N),
    IsCompact S → IsCompact C → ContinuousOn cap S → ContinuousOn g C →
      Nonempty (SourceImageRealization D B H L N G)

end Poincare4D.ActualOriginalSourceGraph
#print axioms Poincare4D.ActualOriginalSourceGraph.sourceImageRealizationTarget
