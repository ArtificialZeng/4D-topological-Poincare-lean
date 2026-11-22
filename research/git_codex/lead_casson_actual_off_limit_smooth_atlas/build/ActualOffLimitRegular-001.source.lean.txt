import ActualOffLimitStageCompat

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualOffLimitStage
open Set Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (Stage stageMap blockIn)
open CorrectedPresentation SmoothStageLead
open ActualStableStage (definingData finitePoint_stageMap)

variable {T : LevelTree} (hT : NoTerminalVertices T)

private theorem nonempty_offLimit : Nonempty (offLimit hT) := by
  obtain ⟨x⟩ := nonempty_offStageDomain hT 0
  exact ⟨offLimitPoint hT 0 x⟩

def offLimitIntoQuotient : OpenPartialHomeomorph (offLimit hT) (definingData T hT).K :=
  let : Nonempty (offLimit hT) := nonempty_offLimit hT
  (isOpen_offLimit hT).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val

theorem offLimitIntoQuotient_source : (offLimitIntoQuotient hT).source = univ := by
  let : Nonempty (offLimit hT) := nonempty_offLimit hT
  rw [offLimitIntoQuotient, IsOpenEmbedding.toOpenPartialHomeomorph_source]

/-- The same off-limit chart with its target in the full defining quotient. -/
def offLimitChartIntoQuotient (n : ℕ) (c : (definingData T hT).FiniteChart n) :
    OpenPartialHomeomorph H4 (definingData T hT).K :=
  (offLimitFiniteChart hT n c).trans (offLimitIntoQuotient hT)

theorem offLimitChartIntoQuotient_source (n : ℕ) (c : (definingData T hT).FiniteChart n) :
    (offLimitChartIntoQuotient hT n c).source = (offLimitFiniteChart hT n c).source := by
  rw [offLimitChartIntoQuotient, OpenPartialHomeomorph.trans_source,
    offLimitIntoQuotient_source, preimage_univ, inter_univ]

theorem offLimitChartIntoQuotient_value (n : ℕ) (c : (definingData T hT).FiniteChart n)
    (p : H4) :
    offLimitChartIntoQuotient hT n c p = (offLimitFiniteChart hT n c p).val := rfl

open scoped Manifold in
/-- Restricting the extension to the old coordinate source recovers the
old chart in the full quotient, with identical source and values. -/
theorem oldChartIntoQuotient_eqOnSource (n : ℕ) (c : (definingData T hT).FiniteChart n) :
    (finiteChartIntoQuotient hT n c) ≈
      ((offLimitChartIntoQuotient hT n c).restr (ActualStableStage.finiteChart hT n c).source) := by
  obtain ⟨hsub,hval⟩ := retainedFiniteChart_extends hT n c
  constructor
  · rw [finiteChartIntoQuotient_source,
      OpenPartialHomeomorph.restr_source' _ _ (ActualStableStage.finiteChart hT n c).open_source,
      offLimitChartIntoQuotient_source, inter_eq_right.mpr hsub]
  · intro p hp
    rw [finiteChartIntoQuotient_source] at hp
    exact (hval p hp).symm

theorem offLimit_subset_actualRegular :
    offLimit hT ⊆ actualRegularLocus (definingData T hT) := by
  intro y hy
  let z : offLimit hT := ⟨y,hy⟩
  obtain ⟨⟨n,c⟩,hz⟩ := offLimitChart_cover hT z
  let p := offLimitChart hT n c z
  have hp : p ∈ (offLimitChartIntoQuotient hT n c).source := by
    rw [offLimitChartIntoQuotient_source]
    exact (offLimitChart hT n c).map_source hz
  have hq := (offLimitChartIntoQuotient hT n c).map_source hp
  rw [offLimitChartIntoQuotient_value,offLimitFiniteChart,
    (offLimitChart hT n c).left_inv hz] at hq
  exact ⟨_,hq⟩

theorem finitePoint_mem_actualRegular (n : ℕ) (x : Stage T n) :
    (definingData T hT).finitePoint n x ∈ actualRegularLocus (definingData T hT) :=
  offLimit_subset_actualRegular hT (finitePoint_mem_offLimit hT n x)

/-- The entire closed mark of the seam first attached between stages n and
n+1 is in the off-limit chart domain of stage n+1, without a normal bound. -/
theorem newClosedSeam_in_offStageDomain (n : ℕ) (w : Vertex T (n+1)) :
    closedSeam T (n+1) ⟨n,Nat.lt_succ_self _,w⟩ ⊆ offStageDomain hT (n+1) (n+1) := by
  rintro _ ⟨a,rfl⟩
  rw [SSLeafCarrier.childMark_eq_parentMark]
  let s : SeamIndex T (n+1) := ⟨n,Nat.lt_succ_self _,w⟩
  let p := CoreFramedTubeBridge.explicitAttachMap (T.sign n s.parent)
    (fun _ => s.count) s.port a
  exact stageMap_succ_mem_offStageDomain hT n (blockIn T n n le_rfl s.parent p)

theorem finitePoint_has_stageChart {n : ℕ} (x : Stage T n)
    (hx : x ∈ offStageDomain hT n n) :
    ∃ c : (definingData T hT).FiniteChart n,
      (definingData T hT).finitePoint n x ∈ (offLimitChartIntoQuotient hT n c).target := by
  let : ChartedSpace H4 (Stage T n) := ((definingData T hT).smoothStage n).charts
  let c : (definingData T hT).FiniteChart n := ⟨chartAt H4 x,chart_mem_atlas H4 x⟩
  let p := c.val x
  have hcx : x ∈ c.val.source := mem_chart_source H4 x
  have hp : p ∈ (offLimitChartIntoQuotient hT n c).source := by
    rw [offLimitChartIntoQuotient_source, offLimitFiniteChart_source]
    refine ⟨c.val.map_source hcx,?_⟩
    change c.val.symm (c.val x) ∈ _
    rwa [c.val.left_inv hcx]
  refine ⟨c,?_⟩
  have ht := (offLimitChartIntoQuotient hT n c).map_source hp
  rw [offLimitChartIntoQuotient_value, offLimitFiniteChart_value hT n c p
    (offLimitChartIntoQuotient_source hT n c ▸ hp)] at ht
  change (definingData T hT).finitePoint n (c.val.symm (c.val x)) ∈ _ at ht
  rwa [c.val.left_inv hcx] at ht

/-- Full closed seam coverage by the actual successor atlas includes the
entire attaching rim, using the same pointwise finite quotient read. -/
theorem newClosedSeam_covered_by_successor (n : ℕ) (w : Vertex T (n+1)) :
    (definingData T hT).finitePoint (n+1) '' closedSeam T (n+1) ⟨n,Nat.lt_succ_self _,w⟩ ⊆
      ⋃ c : (definingData T hT).FiniteChart (n+1), (offLimitChartIntoQuotient hT (n+1) c).target := by
  rintro _ ⟨x,hx,rfl⟩
  exact mem_iUnion.mpr (finitePoint_has_stageChart hT x (newClosedSeam_in_offStageDomain hT n w hx))

end Poincare4D.ActualOffLimitStage
