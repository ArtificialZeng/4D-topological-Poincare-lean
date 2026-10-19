import Poincare4D.FiniteTowerOpenChild
import Poincare4D.OpenAdjunctionAtlasTransfer

/-! Complete topological four-dimensional boundary atlases on every stage
of the canonical actual finite linear signed plumbing tower. The proof is
an induction over the existing ordinary-adjunction recursion, not a tower
structure carrying a manifold or coverage assertion as a field. -/

noncomputable section
open scoped Manifold
set_option autoImplicit false

namespace Poincare4D.FiniteActualTower.Atlas

open Set Topology GlobalSelfPlumbing
open DifferentialGeometry.Topology

abbrev Model := EuclideanHalfSpace 4

/-- At each actual successor, the free open part of the last block gives a
common open adjunction with the proved two-block model. Parent-away points
use the induction hypothesis. Thus every actual quotient point is covered. -/
theorem exists_chart (sign : ℕ → Bool) (n : ℕ) :
    ∀ x : Linear.Stage sign n,
      ∃ e : OpenPartialHomeomorph (Linear.Stage sign n) Model, x ∈ e.source := by
  induction n with
  | zero => exact CompactPlumbingManifold.exists_chart (sign 0)
  | succ n ih =>
    intro x
    change ∃ e : OpenPartialHomeomorph
      (AdjunctionSpace (outerMark (sign (n+1))) (Linear.attachingMap sign n)) Model, x ∈ e.source
    have hp : IsOpenEmbedding (Subtype.val : OpenChild.Away sign n → Space (sign n)) :=
      (isClosedEmbedding_outerMark (sign n)).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
    exact OpenAdjunctionAtlasTransfer.exists_chart
      (outerMark (sign (n+1))) (ActualPlumbingAttachment.attachingMap (sign n))
      (Linear.attachingMap sign n) (OpenChild.mark sign n)
      (Subtype.val : OpenChild.Away sign n → Space (sign n)) (OpenChild.inclusion sign n)
      (fun _ => rfl) (OpenChild.inclusion_mark sign n)
      hp (OpenChild.isOpenEmbedding_inclusion sign n)
      (isClosedEmbedding_outerMark (sign (n+1))).injective
      (ActualPlumbingAttachment.isClosedEmbedding_attachingMap (sign n)).injective
      (Linear.isClosedEmbedding_attachingMap sign n).injective
      (Linear.isClosedEmbedding_attachingMap sign n).isClosed_range
      ih (ActualAttachmentAtlas.exists_chart (sign n) (sign (n+1))) x

def chosenChart (sign : ℕ → Bool) (n : ℕ) (x : Linear.Stage sign n) :
    OpenPartialHomeomorph (Linear.Stage sign n) Model :=
  Classical.choose (exists_chart sign n x)

theorem chosenChart_mem_source (sign : ℕ → Bool) (n : ℕ) (x : Linear.Stage sign n) :
    x ∈ (chosenChart sign n x).source := Classical.choose_spec (exists_chart sign n x)

/-- The actual quotient topology is retained at every stage; coverage was
proved by the preceding induction before this atlas was defined. -/
@[instance_reducible]
def chartedSpace (sign : ℕ → Bool) (n : ℕ) : ChartedSpace Model (Linear.Stage sign n) where
  atlas := range (chosenChart sign n)
  chartAt x := chosenChart sign n x
  mem_chart_source x := chosenChart_mem_source sign n x
  chart_mem_atlas x := mem_range_self x

theorem secondCountableSpace (sign : ℕ → Bool) (n : ℕ) :
    SecondCountableTopology (Linear.Stage sign n) := by
  let : ChartedSpace Model (Linear.Stage sign n) := chartedSpace sign n
  let : SecondCountableTopology Model := by
    change SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0}
    infer_instance
  exact ChartedSpace.secondCountable_of_sigmaCompact Model (Linear.Stage sign n)

/-- Every actual finite linear stage is a C⁰ four-manifold with boundary.
No smoothness, required framing, or infinite-stage conclusion is asserted. -/
theorem isManifold_zero (sign : ℕ → Bool) (n : ℕ) :
    letI := chartedSpace sign n
    IsManifold (𝓡∂ 4) 0 (Linear.Stage sign n) := by
  infer_instance

end Poincare4D.FiniteActualTower.Atlas
