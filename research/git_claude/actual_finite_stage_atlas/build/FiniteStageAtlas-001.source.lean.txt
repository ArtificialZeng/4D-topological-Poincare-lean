import StageAtlasAssembly
import StageStarMain

/-!
# CL-ACTUAL-FINITE-STAGE-ATLAS: the FINAL theorem and its consequences

`finiteStageAtlasTarget_holds` is the frozen final target with NO input. It is the interim assembly applied to root's
PROVED `ActualStageStarNeighborhood.starNeighborhoodTarget_holds` (Codex proof `ce4bad56b`, handoff `62df57f25`),
imported as a compiled object from root's scope and not reproved here.

The rest is derived from it: the chosen `ChartedSpace`, `IsManifold (𝓡∂ 4) 0`, manifold boundary = the SAME
`retainedStageBoundary`, the interior, and second countability.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open scoped Manifold
namespace Poincare4D.ActualFiniteStageAtlasProof
open Set Function FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary HalfSpaceBoundaryRestriction
open Poincare4D.ActualFiniteStageAtlasNext

/-- **The FINAL frozen target**, with NO input: the interim assembly applied to root's PROVED star target
(`ActualStageStarNeighborhood.starNeighborhoodTarget_holds`, Codex proof `ce4bad56b`). -/
theorem finiteStageAtlasTarget_holds : finiteStageAtlasTarget :=
  ActualFiniteStageAtlasAssembly.finiteStageAssemblyTarget_holds
    ActualStageStarNeighborhood.starNeighborhoodTarget_holds

variable (T : LevelTree) (N : ℕ)

def chosenChart (x : Stage T N) : OpenPartialHomeomorph (Stage T N) (EuclideanHalfSpace 4) :=
  Classical.choose (finiteStageAtlasTarget_holds T N x)

theorem chosenChart_mem_source (x : Stage T N) : x ∈ (chosenChart T N x).source :=
  (Classical.choose_spec (finiteStageAtlasTarget_holds T N x)).1

theorem chosenChart_compatible (x : Stage T N) :
    Compatible (chosenChart T N x) (retainedStageBoundary T N) :=
  (Classical.choose_spec (finiteStageAtlasTarget_holds T N x)).2

/-- The standard chosen charted space on the original finite Stage. -/
@[instance_reducible]
def chartedSpace : ChartedSpace (EuclideanHalfSpace 4) (Stage T N) where
  atlas := range (chosenChart T N)
  chartAt := chosenChart T N
  mem_chart_source := chosenChart_mem_source T N
  chart_mem_atlas := fun x => mem_range_self x

theorem isBoundaryPoint_iff (x : Stage T N) :
    letI := chartedSpace T N
    (𝓡∂ 4).IsBoundaryPoint x ↔ x ∈ retainedStageBoundary T N := by
  let : ChartedSpace (EuclideanHalfSpace 4) (Stage T N) := chartedSpace T N
  change (chosenChart T N x x).val ∈ frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (chosenChart T N x x).val 0 ↔ _
  simpa only [eq_comm] using chosenChart_compatible T N x x (chosenChart_mem_source T N x)

/-- **Manifold boundary = the SAME root `retainedStageBoundary`.** -/
theorem manifoldBoundary_eq :
    letI := chartedSpace T N
    (𝓡∂ 4).boundary (Stage T N) = retainedStageBoundary T N := by
  let : ChartedSpace (EuclideanHalfSpace 4) (Stage T N) := chartedSpace T N
  ext x
  exact isBoundaryPoint_iff T N x

theorem manifoldInterior_eq :
    letI := chartedSpace T N
    (𝓡∂ 4).interior (Stage T N) = (retainedStageBoundary T N)ᶜ := by
  let : ChartedSpace (EuclideanHalfSpace 4) (Stage T N) := chartedSpace T N
  ext x
  change (𝓡∂ 4).IsInteriorPoint x ↔ _
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,isBoundaryPoint_iff]
  rfl

theorem isManifold_zero :
    letI := chartedSpace T N
    IsManifold (𝓡∂ 4) 0 (Stage T N) := by infer_instance

/-- Second countability, from the chosen charts and compactness of the finite Stage. -/
theorem secondCountableSpace : SecondCountableTopology (Stage T N) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (Stage T N) := chartedSpace T N
  let : SecondCountableTopology (EuclideanHalfSpace 4) := by
    change SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0}
    infer_instance
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) _

theorem consequences :
    letI := chartedSpace T N
    (𝓡∂ 4).boundary (Stage T N) = retainedStageBoundary T N ∧
      (𝓡∂ 4).interior (Stage T N) = (retainedStageBoundary T N)ᶜ ∧
      IsManifold (𝓡∂ 4) 0 (Stage T N) ∧ SecondCountableTopology (Stage T N) :=
  ⟨manifoldBoundary_eq T N,manifoldInterior_eq T N,isManifold_zero T N,secondCountableSpace T N⟩

end Poincare4D.ActualFiniteStageAtlasProof

#print axioms Poincare4D.ActualFiniteStageAtlasProof.finiteStageAtlasTarget_holds
#print axioms Poincare4D.ActualFiniteStageAtlasProof.consequences
