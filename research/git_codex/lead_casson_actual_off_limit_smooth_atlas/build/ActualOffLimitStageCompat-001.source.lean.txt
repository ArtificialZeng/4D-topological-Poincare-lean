import ActualOffLimitChartTransport

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualOffLimitStage
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (Stage stageMap)
open CorrectedPresentation SmoothStageLead SBA5
open ActualStableStage (definingData)

private theorem compat_restr_left {X : Type} [TopologicalSpace X]
    {e f : OpenPartialHomeomorph X H4} (h : Compat e f) {U : Set X} (hU : IsOpen U) :
    Compat (e.restr U) f := by
  have hs : IsOpen (f.target ∩ f.symm ⁻¹' U) :=
    f.symm.continuousOn_toFun.isOpen_inter_preimage f.open_target hU
  exact Compat.symm ((contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource
    (closedUnderRestriction' h.symm hs) (f.symm_trans_restr (e := e) hU))

variable {T : LevelTree} (hT : NoTerminalVertices T)

theorem offLimitChart_compat_same (n : ℕ) (e f : (definingData T hT).FiniteChart n) :
    Compat (offLimitChart hT n e) (offLimitChart hT n f) := by
  have he := e.property
  have hf := f.property
  change e.val ∈ (ActualExplicitSeam.smoothStage T n).charts.atlas at he
  change f.val ∈ (ActualExplicitSeam.smoothStage T n).charts.atlas at hf
  rw [ActualExplicitSeam.atlas_eq] at he hf
  obtain ⟨i,hi⟩ := he
  obtain ⟨j,hj⟩ := hf
  apply transport_compat
  rw [← hi, ← hj]
  exact atlas_compat _ _ i j

namespace MatchedCharts
variable {hT} {n m : ℕ} {h : n ≤ m} (c : MatchedCharts hT h)

private abbrev offLimitOld := offLimitChart hT n ⟨c.old,c.old_mem⟩
private abbrev offLimitNew := offLimitChart hT m ⟨c.new,c.new_mem⟩

/-- The literal matched charts agree on the smaller off-limit open image in the quotient. -/
theorem offLimit_eqOnSource :
    c.offLimitOld ≈ c.offLimitNew.restr (range (offLimitPoint hT n)) := by
  have hr := (offLimitPoint_openEmbedding hT n).isOpen_range
  constructor
  · rw [show c.offLimitOld.source = offLimitPoint hT n '' {x | x.val ∈ c.old.source} from
      offLimitChart_source hT n _, OpenPartialHomeomorph.restr_source' _ _ hr]
    rw [show c.offLimitNew.source = offLimitPoint hT m '' {x | x.val ∈ c.new.source} from
      offLimitChart_source hT m _]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      let z : offStageDomain hT m m :=
        ⟨stageMap T h x.val, offStageDomain_mono hT m h
          ((mem_offStageDomain_stageMap hT h).mpr x.property)⟩
      exact ⟨⟨z,(c.source_iff x.val x.property).mpr hx,offLimitPoint_stageMap hT h x⟩,x,rfl⟩
    · rintro ⟨⟨z,hz,hzy⟩,x,hxy⟩
      let z' : offStageDomain hT m m :=
        ⟨stageMap T h x.val, offStageDomain_mono hT m h
          ((mem_offStageDomain_stageMap hT h).mpr x.property)⟩
      have he : z' = z := (offLimitPoint_openEmbedding hT m).injective
        ((offLimitPoint_stageMap hT h x).trans (hxy.trans hzy.symm))
      have hx : z'.val ∈ c.new.source := he.symm ▸ hz
      exact ⟨x,(c.source_iff x.val x.property).mp hx,hxy⟩
  · intro y hy
    rw [show c.offLimitOld.source = offLimitPoint hT n '' {x | x.val ∈ c.old.source} from
      offLimitChart_source hT n _] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    change c.offLimitOld (offLimitPoint hT n x) = c.offLimitNew (offLimitPoint hT n x)
    rw [offLimitChart_apply, ← offLimitPoint_stageMap hT h x,
      offLimitChart_apply]
    exact (c.apply_eq x.val x.property hx).symm

theorem offLimit_compat (f : (definingData T hT).FiniteChart m) :
    Compat c.offLimitOld (offLimitChart hT m f) := by
  apply (contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource
    (compat_restr_left (offLimitChart_compat_same hT m ⟨c.new,c.new_mem⟩ f)
      (offLimitPoint_openEmbedding hT n).isOpen_range)
  exact OpenPartialHomeomorph.EqOnSource.trans' c.offLimit_eqOnSource.symm' (refl _)

end MatchedCharts

/-- All actual off-limit finite-chart transitions are smooth on their exact overlap. -/
theorem offLimitChart_compat (n m : ℕ) (e : (definingData T hT).FiniteChart n)
    (f : (definingData T hT).FiniteChart m) :
    Compat (offLimitChart hT n e) (offLimitChart hT m f) := by
  suffices ordered : ∀ {n m : ℕ}, n ≤ m → ∀ (e : (definingData T hT).FiniteChart n)
      (f : (definingData T hT).FiniteChart m),
      Compat (offLimitChart hT n e) (offLimitChart hT m f) by
    rcases le_total n m with h | h
    · exact ordered h e f
    · exact (ordered h f e).symm
  intro a b h ea eb
  apply compat_of_local
  intro y hy
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
  have hx := (offLimitChart hT a ea).map_target hy.1
  rw [offLimitChart_source] at hx
  obtain ⟨x,_,he⟩ := hx
  obtain ⟨c,hc⟩ := matchedCharts_cover hT h x.val x.property
  refine ⟨c.offLimitOld, ?_, offLimitChart_compat_same hT a ea ⟨c.old,c.old_mem⟩,
    c.offLimit_compat eb⟩
  rw [← he, offLimitChart_source]
  exact ⟨x,hc,rfl⟩

abbrev OffLimitChartIndex :=
  Σ n : ℕ, (definingData T hT).FiniteChart n

theorem offLimitChart_cover (y : offLimit hT) :
    ∃ i : OffLimitChartIndex hT, y ∈ (offLimitChart hT i.1 i.2).source := by
  have hy : y.val ∈ ⋃ n, (definingData T hT).q '' outsideLevel (definingData T hT) n :=
    (iUnion_q_outsideLevel hT).symm ▸ y.property
  obtain ⟨n,hn⟩ := mem_iUnion.mp hy
  have hx : y ∈ range (offLimitPoint hT n) := by
    rw [offLimitPoint_range]
    exact hn
  obtain ⟨x,rfl⟩ := hx
  let : ChartedSpace H4 (Stage T n) := ((definingData T hT).smoothStage n).charts
  refine ⟨⟨n,chartAt H4 x.val,chart_mem_atlas H4 x.val⟩, ?_⟩
  rw [offLimitChart_source]
  exact ⟨x,mem_chart_source H4 x.val,rfl⟩

/-- The atlas is the literal union of the transported finite charts up to
the entire original normal boundary away from the end set. -/
@[instance_reducible] def offLimitCharts : ChartedSpace H4 (offLimit hT) :=
  chartedOf (fun i : OffLimitChartIndex hT => offLimitChart hT i.1 i.2) (offLimitChart_cover hT)

theorem offLimitCharts_atlas :
    (offLimitCharts hT).atlas = ⋃ n, range (fun e => (offLimitFiniteChart hT n e).symm) := by
  ext e
  change e ∈ range (fun i : OffLimitChartIndex hT => offLimitChart hT i.1 i.2) ↔ _
  constructor
  · rintro ⟨⟨n,f⟩,rfl⟩
    exact mem_iUnion.mpr ⟨n,f,OpenPartialHomeomorph.symm_symm _⟩
  · intro he
    obtain ⟨n,f,hf⟩ := mem_iUnion.mp he
    exact ⟨⟨n,f⟩,(OpenPartialHomeomorph.symm_symm _).symm.trans hf⟩

theorem offLimitManifold :
    letI := offLimitCharts hT
    IsManifold (𝓡∂ 4) ∞ (offLimit hT) :=
  isManifoldOf _ (offLimitChart_cover hT) (fun i j => offLimitChart_compat hT i.1 j.1 i.2 j.2)

end Poincare4D.ActualOffLimitStage
