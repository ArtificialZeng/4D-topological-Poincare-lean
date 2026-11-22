import H345FramingR4

/-! Simultaneous calibrated atlases and their exact local motion extensions.
The open geometry selects a compatible family on one corrected H4 return. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H345.R4

open Section10Skeleton OriginalCountableMorseDecomposition H2R5 H2R5PortBridge H3 H45
open Poincare4D.R11F ReferenceWhitneyIsotopy
open Poincare4D.H345.R2 (H4Read)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
  {O : H1.H1Output R} {B : BlueprintR21 O} {F : FlowExportR3 B}
  {Pk : PackageR3 B F} {H : H4Read Pk} {M : H4BoundaryPhaseReads H}

def PhaseExtensions (M : H4BoundaryPhaseReads H) : Prop :=
  (∀ i j, Nonempty (AnnularCalibration (FiniteKinkPorts.outerRadius_pos _)
    (M.b i j).phase.seamGauge (M.b i j).phase.outerGauge)) ∧
  (∀ i j, Nonempty (AnnularCalibration (FiniteKinkPorts.outerRadius_pos _)
    (M.x i j).phase.seamGauge (M.x i j).phase.outerGauge))

theorem phaseExtensions_of_framing (h : H4WhitneyFramingLeaf M) : PhaseExtensions M :=
  ⟨fun i j => AnnularCalibration.nonempty_of_extension _
      (((M.b i j).phase.defect_zero_iff_extensions _).mp (h.1 i j)),
    fun i j => AnnularCalibration.nonempty_of_extension _
      (((M.x i j).phase.defect_zero_iff_extensions _).mp (h.2 i j))⟩

structure AtlasCompatibility (A : FittedProducts M) : Prop where
  bCalibration : ∀ i j, ∃ E, ChartReadsCalibration (M.b i j).phase
    (FiniteKinkPorts.outerRadius_pos _) E (A.b i j)
  xCalibration : ∀ i j, ∃ E, ChartReadsCalibration (M.x i j).phase
    (FiniteKinkPorts.outerRadius_pos _) E (A.x i j)
  bRooms : ∀ i j k, j ≠ k →
    Disjoint ((A.b i j).adapted.chart '' whitneyDom 4 (A.b i j).adapted.η)
      ((A.b i k).adapted.chart '' whitneyDom 4 (A.b i k).adapted.η)
  xRooms : ∀ i j k, j ≠ k →
    Disjoint ((A.x i j).adapted.chart '' whitneyDom 4 (A.x i j).adapted.η)
      ((A.x i k).adapted.chart '' whitneyDom 4 (A.x i k).adapted.η)

def BLocalMove (A : FittedProducts M) (i) (j) : PairMove (A.b i j).adapted :=
  (pairMove_nonempty (A.b i j).adapted).some

def XLocalMove (A : FittedProducts M) (i) (j) : PairMove (A.x i j).adapted :=
  (pairMove_nonempty (A.x i j).adapted).some

/-- The actual moves used to supply all belt windows extend the local moves
on these very calibrated charts, with the same B action used by X. -/
structure CompatibleH5 (M : H4BoundaryPhaseReads H) where
  charts : FittedProducts M
  fits : AtlasCompatibility charts
  h5 : H5Leaves Pk H
  initial : ∀ t (x : Pk.T.N 0 7), (h5.b.whitney 0).map t x.val = x.val
  bAgree : ∀ i j t (x : Pk.T.N (i+1) 7), x ∈ (BLocalMove charts i j).support →
    (h5.b.whitney (i+1)).map t x.val = ((BLocalMove charts i j).motion t x).val
  bOff : ∀ i t (x : Pk.T.N (i+1) 7), x ∉ ⋃ j, (BLocalMove charts i j).support →
    (h5.b.whitney (i+1)).map t x.val = x.val
  xSheet : ∀ i j (x : Pk.T.M2 i), x ∈ (charts.x i j).adapted.chart.target →
    x.val ∈ movedA Pk h5.b.Bmove i (Pk.X.pair i j).a ↔
      x ∈ range (ascending Pk.T i (Pk.X.pair i j).a)
  xAgree : ∀ i j t (x : Pk.T.M2 i), x ∈ (XLocalMove charts i j).support →
    (h5.x.Xmove i).map t x.val = ((XLocalMove charts i j).motion t x).val
  xOff : ∀ i t (x : Pk.T.M2 i), x ∉ ⋃ j, (XLocalMove charts i j).support →
    (h5.x.Xmove i).map t x.val = x.val

def H5GeometryLeaf (M : H4BoundaryPhaseReads H) : Prop :=
  PhaseExtensions M → Nonempty (CompatibleH5 M)

end Poincare4D.H345.R4
