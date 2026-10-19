import Poincare4D.InfiniteLinearTower
import Poincare4D.FiniteTowerAtlas

/-! Actual H4 charts for the genuine infinite linear signed plumbing
quotient. Every point lies in a proved open finite-stage branch. The
chosen charted structure preserves the original quotient topology.
No general branching or Casson-handle standardness is concluded. -/

noncomputable section
set_option autoImplicit false
open scoped Manifold

namespace Poincare4D.InfiniteActualTower

open Set Topology

abbrev Model := EuclideanHalfSpace 4

theorem sigmaCompactSpace_limit (sign : ℕ → Bool) : SigmaCompactSpace (Limit sign) := by
  refine ⟨⟨fun n => range (wholeInclusion sign n), ?_, iUnion_range_wholeInclusion sign⟩⟩
  intro n
  exact isCompact_range (wholeInclusion sign n).continuous

/-- The actual finite chart is transported through its actual open
subspace and the actual open inclusion in the sequential quotient. -/
theorem exists_chart_limit (sign : ℕ → Bool) (z : Limit sign) :
    ∃ e : OpenPartialHomeomorph (Limit sign) Model, z ∈ e.source := by
  obtain ⟨n, x, rfl⟩ := (system sign).exists_incl_eq z
  let : Nonempty (OpenStage sign n) := ⟨x⟩
  obtain ⟨e, he⟩ := FiniteActualTower.Atlas.exists_chart sign n x.val
  have hs := (isOpen_openStage sign n).isOpenEmbedding_subtypeVal
  have ht := (system sign).incl_isOpenEmb n
  exact ⟨ActualAttachmentAtlas.transportChart _ hs _ ht e,
    ActualAttachmentAtlas.transportChart_mem _ hs _ ht e x he⟩

def chosenChart_limit (sign : ℕ → Bool) (z : Limit sign) :
    OpenPartialHomeomorph (Limit sign) Model :=
  (exists_chart_limit sign z).choose

theorem chosenChart_limit_mem_source (sign : ℕ → Bool) (z : Limit sign) :
    z ∈ (chosenChart_limit sign z).source :=
  (exists_chart_limit sign z).choose_spec

@[instance_reducible]
def chartedSpace_limit (sign : ℕ → Bool) : ChartedSpace Model (Limit sign) where
  atlas := range (chosenChart_limit sign)
  chartAt z := chosenChart_limit sign z
  mem_chart_source z := chosenChart_limit_mem_source sign z
  chart_mem_atlas z := mem_range_self z

theorem secondCountableSpace_limit (sign : ℕ → Bool) :
    SecondCountableTopology (Limit sign) := by
  let : SigmaCompactSpace (Limit sign) := sigmaCompactSpace_limit sign
  let : ChartedSpace Model (Limit sign) := chartedSpace_limit sign
  let : SecondCountableTopology Model := by
    change SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0}
    infer_instance
  exact ChartedSpace.secondCountable_of_sigmaCompact Model (Limit sign)

/-- The infinite quotient is a second-countable Hausdorff topological
four-manifold with boundary; a standardness theorem is not assumed. -/
theorem isManifold_zero_limit (sign : ℕ → Bool) :
    letI := chartedSpace_limit sign
    IsManifold (𝓡∂ 4) 0 (Limit sign) := by
  infer_instance

end Poincare4D.InfiniteActualTower
