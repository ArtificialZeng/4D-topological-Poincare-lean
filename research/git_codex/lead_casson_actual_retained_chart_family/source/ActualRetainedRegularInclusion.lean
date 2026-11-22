import ActualStableStageCompat
import ActualRetainedRootMark

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CorrectedPresentation
open Set Topology DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (SBDefiningData)

variable {T : LevelTree} (D : SBDefiningData T)

/-- The topological regular locus at the exact type used by RetainedGeometry. -/
def actualRegularLocus : Set D.K :=
  {x | ∃ c : OpenPartialHomeomorph (EuclideanHalfSpace 4) D.K, x ∈ c.target}

theorem isOpen_actualRegularLocus : IsOpen (actualRegularLocus D) := by
  have h : actualRegularLocus D =
      ⋃ c : OpenPartialHomeomorph (EuclideanHalfSpace 4) D.K, c.target := by
    ext x
    exact mem_iUnion.symm
  rw [h]
  exact isOpen_iUnion fun c => c.open_target

section ActualStage
open ActualStableStage (definingData region_eq finiteChart retainedChart_cover)
open CoreCassonTarget (NoTerminalVertices)

variable (hT : NoTerminalVertices T)

private theorem retained_nonempty : Nonempty (definingData T hT).Retained :=
  ⟨⟨_, root_openAttaching_mem _ (region_eq hT) (originalOpenParameter T)⟩⟩

def retainedIntoQuotient :
    OpenPartialHomeomorph (definingData T hT).Retained (definingData T hT).K :=
  let : Nonempty (definingData T hT).Retained := retained_nonempty hT
  (isOpen_retained _ (region_eq hT)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val

theorem retainedIntoQuotient_source :
    (retainedIntoQuotient hT).source = univ := by
  let : Nonempty (definingData T hT).Retained := retained_nonempty hT
  rw [retainedIntoQuotient, IsOpenEmbedding.toOpenPartialHomeomorph_source]

/-- The exact transported finite chart, viewed in the actual full quotient. -/
def finiteChartIntoQuotient (n : ℕ) (c : (definingData T hT).FiniteChart n) :
    OpenPartialHomeomorph (EuclideanHalfSpace 4) (definingData T hT).K :=
  (finiteChart hT n c).trans (retainedIntoQuotient hT)

theorem finiteChartIntoQuotient_source (n : ℕ) (c : (definingData T hT).FiniteChart n) :
    (finiteChartIntoQuotient hT n c).source =
      (finiteChart hT n c).source := by
  rw [finiteChartIntoQuotient, OpenPartialHomeomorph.trans_source,
    retainedIntoQuotient_source, preimage_univ, inter_univ]

theorem finiteChartIntoQuotient_value (n : ℕ) (c : (definingData T hT).FiniteChart n)
    (p : EuclideanHalfSpace 4) :
    finiteChartIntoQuotient hT n c p = (finiteChart hT n c p).val := rfl

theorem actual_retained_regular (x : (definingData T hT).Retained) :
    x.val ∈ actualRegularLocus (definingData T hT) := by
  obtain ⟨⟨n,c⟩,hx⟩ := retainedChart_cover hT x
  have hx' : x ∈ (finiteChart hT n c).target := hx
  let u := (finiteChart hT n c).symm x
  have hu : u ∈ (finiteChart hT n c).source :=
    (finiteChart hT n c).map_target hx'
  have he : finiteChart hT n c u = x := (finiteChart hT n c).right_inv hx'
  have hut : u ∈ (finiteChartIntoQuotient hT n c).source :=
    finiteChartIntoQuotient_source hT n c ▸ hu
  refine ⟨finiteChartIntoQuotient hT n c,?_⟩
  have hh := (finiteChartIntoQuotient hT n c).map_source hut
  rw [finiteChartIntoQuotient_value,he] at hh
  exact hh

end ActualStage

end Poincare4D.CorrectedPresentation
