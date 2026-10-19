import Poincare4D.BoundaryLocalFlowbox
import Poincare4D.BoundaryPortFlowbox
import Poincare4D.BoundaryOutsideFlowbox
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
An actual open three-dimensional neighborhood of the constructed boundary
generator, obtained from the actual local, two port and outside flowboxes.
This finite atlas is not a periodic transverse product or a solid torus.
-/

noncomputable section

namespace Poincare4D.BoundaryGeneratorNeighborhood

open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs

abbrev Coordinates := (ℝ × ℝ) × ℝ
abbrev E3 := EuclideanSpace ℝ (Fin 3)

def reassociate : Coordinates ≃ₜ BoundaryLocalFlowbox.Coordinates :=
  Homeomorph.prodAssoc ℝ ℝ ℝ

def localSet (negative : Bool) : Set BoundaryLocalFlowbox.Coordinates :=
  if negative then BoundaryLocalFlowbox.flowDomain Real.pi Real.pi else BoundaryLocalFlowbox.box

theorem isOpen_localSet (negative : Bool) : IsOpen (localSet negative) := by
  cases negative
  · exact BoundaryLocalFlowbox.isOpen_box
  · exact BoundaryLocalFlowbox.isOpen_flowDomain _ _

def localMap (negative : Bool) : localSet negative → BoundarySpace negative := by
  cases negative
  · exact BoundaryLocalFlowbox.positiveFlowbox
  · exact BoundaryLocalFlowbox.flowbox true Real.pi Real.pi

theorem isOpenEmbedding_localMap (negative : Bool) : IsOpenEmbedding (localMap negative) := by
  cases negative
  · exact BoundaryLocalFlowbox.isOpenEmbedding_positiveFlowbox
  · exact BoundaryLocalFlowbox.isOpenEmbedding_flowbox _ _ _

inductive ChartIndex where
  | localPiece
  | outside
  | port (side : Bool)

def sourceSet (negative : Bool) : ChartIndex → Set Coordinates
  | .localPiece => reassociate ⁻¹' localSet negative
  | .outside => BoundaryOutsideFlowbox.cartesianSource
  | .port b => BoundaryPortFlowbox.flowboxSource b

theorem isOpen_sourceSet (negative : Bool) (i : ChartIndex) : IsOpen (sourceSet negative i) := by
  cases i with
  | localPiece => exact (isOpen_localSet negative).preimage reassociate.continuous
  | outside => exact BoundaryOutsideFlowbox.isOpen_cartesianSource
  | port b => exact BoundaryPortFlowbox.isOpen_flowboxSource b

def localSourceHomeomorph (negative : Bool) : sourceSet negative .localPiece ≃ₜ localSet negative :=
  reassociate.sets rfl

def chartMap (negative : Bool) : (i : ChartIndex) → sourceSet negative i → BoundarySpace negative
  | .localPiece => localMap negative ∘ localSourceHomeomorph negative
  | .outside => BoundaryOutsideFlowbox.flowbox negative
  | .port b => BoundaryPortFlowbox.flowbox negative b

theorem isOpenEmbedding_chartMap (negative : Bool) (i : ChartIndex) :
    IsOpenEmbedding (chartMap negative i) := by
  cases i with
  | localPiece =>
    exact (isOpenEmbedding_localMap negative).comp
      (localSourceHomeomorph negative).isOpenEmbedding
  | outside => exact BoundaryOutsideFlowbox.isOpenEmbedding_flowbox negative
  | port b => exact BoundaryPortFlowbox.isOpenEmbedding_flowbox negative b

theorem range_chartMap_local (negative : Bool) :
    range (chartMap negative .localPiece) = range (localMap negative) := by
  change range (localMap negative ∘ localSourceHomeomorph negative) = _
  rw [range_comp, Homeomorph.range_coe, image_univ]

theorem sourceSet_nonempty (negative : Bool) (i : ChartIndex) : Nonempty (sourceSet negative i) := by
  cases i with
  | localPiece =>
    have hl : Nonempty (localSet negative) := by
      cases negative
      · refine ⟨⟨(0, 0, 0), ?_⟩⟩
        change (0 : ℝ) ∈ Ioo (-(portRadius - normalRadius)) (portRadius - normalRadius) ∧
          (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi ∧ (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi
        exact ⟨by norm_num, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
      · exact ⟨⟨(BoundaryLocalFlowbox.phaseTime 0, 0, 0),
          BoundaryLocalFlowbox.phase_zero_mem 0⟩⟩
    exact hl.map (localSourceHomeomorph negative).symm
  | outside =>
    exact ⟨BoundaryOutsideFlowbox.coreSource ⟨1/2, by norm_num, by norm_num⟩
      (by norm_num) (by norm_num)⟩
  | port b => exact ⟨⟨((0, 0), 0), BoundaryPortFlowbox.zero_mem_flowboxSource b⟩⟩

def neighborhoodSet (negative : Bool) : Set (BoundarySpace negative) :=
  ⋃ i : ChartIndex, range (chartMap negative i)

abbrev Neighborhood (negative : Bool) := neighborhoodSet negative

theorem isOpen_neighborhoodSet (negative : Bool) : IsOpen (neighborhoodSet negative) :=
  isOpen_iUnion (fun i => (isOpenEmbedding_chartMap negative i).isOpen_range)

theorem chartMap_mem (negative : Bool) (i : ChartIndex) (p : sourceSet negative i) :
    chartMap negative i p ∈ neighborhoodSet negative := mem_iUnion.mpr ⟨i, mem_range_self _⟩

def neighborhoodChartMap (negative : Bool) (i : ChartIndex) : sourceSet negative i → Neighborhood negative :=
  fun p => ⟨chartMap negative i p, chartMap_mem negative i p⟩

theorem exists_chartMap (negative : Bool) (x : Neighborhood negative) :
    ∃ i : ChartIndex, x ∈ range (neighborhoodChartMap negative i) := by
  obtain ⟨i, p, hp⟩ := mem_iUnion.mp x.2
  exact ⟨i, p, Subtype.ext hp⟩

theorem isOpenEmbedding_neighborhoodInclusion (negative : Bool) :
    IsOpenEmbedding (Subtype.val : Neighborhood negative → BoundarySpace negative) :=
  (isOpen_neighborhoodSet negative).isOpenEmbedding_subtypeVal

theorem isOpenEmbedding_neighborhoodChartMap (negative : Bool) (i : ChartIndex) :
    IsOpenEmbedding (neighborhoodChartMap negative i) :=
  .of_comp _ (isOpenEmbedding_neighborhoodInclusion negative) (isOpenEmbedding_chartMap negative i)

def ambientEquiv : Coordinates ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])

def coordinateMap (negative : Bool) (i : ChartIndex) : sourceSet negative i → E3 :=
  ambientEquiv ∘ Subtype.val

theorem isOpenEmbedding_coordinateMap (negative : Bool) (i : ChartIndex) :
    IsOpenEmbedding (coordinateMap negative i) :=
  ambientEquiv.toHomeomorph.isOpenEmbedding.comp
    (isOpen_sourceSet negative i).isOpenEmbedding_subtypeVal

def sourceCoordinateChart (negative : Bool) (i : ChartIndex) :
    OpenPartialHomeomorph (sourceSet negative i) E3 := by
  letI := sourceSet_nonempty negative i
  exact (isOpenEmbedding_coordinateMap negative i).toOpenPartialHomeomorph (coordinateMap negative i)

theorem sourceCoordinateChart_source (negative : Bool) (i : ChartIndex) :
    (sourceCoordinateChart negative i).source = univ := by
  let := sourceSet_nonempty negative i
  exact (isOpenEmbedding_coordinateMap negative i).toOpenPartialHomeomorph_source
    (coordinateMap negative i)

def atlasChart (negative : Bool) (i : ChartIndex) : OpenPartialHomeomorph (Neighborhood negative) E3 :=
  (sourceCoordinateChart negative i).lift_openEmbedding (isOpenEmbedding_neighborhoodChartMap negative i)

theorem atlasChart_source (negative : Bool) (i : ChartIndex) :
    (atlasChart negative i).source = range (neighborhoodChartMap negative i) := by
  rw [atlasChart, OpenPartialHomeomorph.lift_openEmbedding_source,
    sourceCoordinateChart_source, image_univ]

theorem exists_atlasChart (negative : Bool) (x : Neighborhood negative) :
    ∃ i : ChartIndex, x ∈ (atlasChart negative i).source := by
  simpa only [atlasChart_source] using exists_chartMap negative x

@[instance_reducible]
def chartedSpaceNeighborhood (negative : Bool) : ChartedSpace E3 (Neighborhood negative) where
  atlas := range (atlasChart negative)
  chartAt x := atlasChart negative (Classical.choose (exists_atlasChart negative x))
  mem_chart_source x := Classical.choose_spec (exists_atlasChart negative x)
  chart_mem_atlas _x := mem_range_self _

theorem boundaryPort_mem (negative b : Bool) :
    GlobalPlumbingBoundaryLoop.boundaryPort negative b ∈ neighborhoodSet negative := by
  apply mem_iUnion.mpr
  refine ⟨ChartIndex.port b, ?_⟩
  exact ⟨⟨((0, 0), 0), BoundaryPortFlowbox.zero_mem_flowboxSource b⟩,
    BoundaryPortFlowbox.flowbox_zero negative b⟩

theorem localPath_mem (negative : Bool) (t : unitInterval) :
    GlobalPlumbingBoundaryLoop.localBoundaryPath negative t ∈ neighborhoodSet negative := by
  by_cases ht0 : t = 0
  · rw [ht0, (GlobalPlumbingBoundaryLoop.localBoundaryPath negative).source]
    exact boundaryPort_mem negative false
  by_cases ht1 : t = 1
  · rw [ht1, (GlobalPlumbingBoundaryLoop.localBoundaryPath negative).target]
    exact boundaryPort_mem negative true
  have h0 : 0 < (t : ℝ) :=
    lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
  have h1 : (t : ℝ) < 1 :=
    lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h))
  apply mem_iUnion.mpr
  refine ⟨ChartIndex.localPiece, ?_⟩
  rw [range_chartMap_local]
  cases negative
  · exact BoundaryLocalFlowbox.localBoundaryPath_false_mem_range t h0 h1
  · exact BoundaryLocalFlowbox.localBoundaryPath_true_mem_range t h0 h1

theorem outsidePath_mem (negative : Bool) (t : unitInterval) :
    GlobalPlumbingBoundaryLoop.outsideBoundaryPath negative t ∈ neighborhoodSet negative := by
  by_cases ht0 : t = 0
  · rw [ht0, (GlobalPlumbingBoundaryLoop.outsideBoundaryPath negative).source]
    exact boundaryPort_mem negative false
  by_cases ht1 : t = 1
  · rw [ht1, (GlobalPlumbingBoundaryLoop.outsideBoundaryPath negative).target]
    exact boundaryPort_mem negative true
  have h0 : 0 < (t : ℝ) :=
    lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
  have h1 : (t : ℝ) < 1 :=
    lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h))
  apply mem_iUnion.mpr
  refine ⟨ChartIndex.outside, ?_⟩
  exact ⟨BoundaryOutsideFlowbox.coreSource t h0 h1,
    BoundaryOutsideFlowbox.flowbox_core negative t h0 h1⟩

theorem boundaryLoop_mem (negative : Bool) (t : unitInterval) :
    GlobalPlumbingBoundaryLoop.boundaryLoop negative t ∈ neighborhoodSet negative := by
  rw [GlobalPlumbingBoundaryLoop.boundaryLoop, Path.trans_apply]
  split_ifs
  · exact localPath_mem negative _
  · exact outsidePath_mem negative _

theorem circleLoop_mem (negative : Bool) (z : loopCircle) :
    GlobalPlumbingBoundaryLoop.circleLoop negative z ∈ neighborhoodSet negative := by
  obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective z
  rw [GlobalPlumbingBoundaryLoop.circleLoop_interval]
  exact boundaryLoop_mem negative t

def circleInNeighborhood (negative : Bool) : C(loopCircle, Neighborhood negative) :=
  ⟨fun z => ⟨GlobalPlumbingBoundaryLoop.circleLoop negative z, circleLoop_mem negative z⟩,
    (GlobalPlumbingBoundaryLoop.circleLoop negative).continuous.subtype_mk _⟩

theorem circleInNeighborhood_val (negative : Bool) (z : loopCircle) :
    (circleInNeighborhood negative z : BoundarySpace negative) =
      GlobalPlumbingBoundaryLoop.circleLoop negative z := rfl

theorem isClosedEmbedding_circleInNeighborhood (negative : Bool) :
    IsClosedEmbedding (circleInNeighborhood negative) :=
  (circleInNeighborhood negative).continuous.isClosedEmbedding (by
    intro x y h
    exact (GlobalPlumbingBoundaryLoop.isClosedEmbedding_circleLoop negative).injective
      (congrArg Subtype.val h))

end Poincare4D.BoundaryGeneratorNeighborhood
