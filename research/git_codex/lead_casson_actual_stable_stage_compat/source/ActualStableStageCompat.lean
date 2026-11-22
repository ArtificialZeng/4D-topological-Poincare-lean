import ActualStableChartTransport

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualStableStage
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (Stage stageMap)
open CorrectedPresentation SmoothStageLead SBA5

private theorem compat_restr_left {X : Type} [TopologicalSpace X]
    {e f : OpenPartialHomeomorph X H4} (h : Compat e f) {U : Set X} (hU : IsOpen U) :
    Compat (e.restr U) f := by
  have hs : IsOpen (f.target ∩ f.symm ⁻¹' U) :=
    f.symm.continuousOn_toFun.isOpen_inter_preimage f.open_target hU
  exact Compat.symm ((contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource
    (closedUnderRestriction' h.symm hs) (f.symm_trans_restr (e := e) hU))

variable {T : LevelTree} (hT : NoTerminalVertices T)

theorem retainedChart_compat_same (n : ℕ) (e f : (definingData T hT).FiniteChart n) :
    Compat (retainedChart hT n e) (retainedChart hT n f) := by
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

private abbrev retainedOld := retainedChart hT n ⟨c.old,c.old_mem⟩
private abbrev retainedNew := retainedChart hT m ⟨c.new,c.new_mem⟩

/-- The literal matched charts agree on the smaller stable open image in the quotient. -/
theorem retained_eqOnSource :
    c.retainedOld ≈ c.retainedNew.restr (range (stablePoint hT n)) := by
  have hr := (stablePoint_openEmbedding hT n).isOpen_range
  constructor
  · rw [show c.retainedOld.source = stablePoint hT n '' {x | x.val ∈ c.old.source} from
      retainedChart_source hT n _, OpenPartialHomeomorph.restr_source' _ _ hr]
    rw [show c.retainedNew.source = stablePoint hT m '' {x | x.val ∈ c.new.source} from
      retainedChart_source hT m _]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      let z : stableDomain hT m m :=
        ⟨stageMap T h x.val, stableDomain_mono hT m h
          ((mem_stableDomain_stageMap hT h).mpr x.property)⟩
      exact ⟨⟨z,(c.source_iff x.val x.property).mpr hx,stablePoint_stageMap hT h x⟩,x,rfl⟩
    · rintro ⟨⟨z,hz,hzy⟩,x,hxy⟩
      let z' : stableDomain hT m m :=
        ⟨stageMap T h x.val, stableDomain_mono hT m h
          ((mem_stableDomain_stageMap hT h).mpr x.property)⟩
      have he : z' = z := (stablePoint_openEmbedding hT m).injective
        ((stablePoint_stageMap hT h x).trans (hxy.trans hzy.symm))
      have hx : z'.val ∈ c.new.source := he.symm ▸ hz
      exact ⟨x,(c.source_iff x.val x.property).mp hx,hxy⟩
  · intro y hy
    rw [show c.retainedOld.source = stablePoint hT n '' {x | x.val ∈ c.old.source} from
      retainedChart_source hT n _] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    change c.retainedOld (stablePoint hT n x) = c.retainedNew (stablePoint hT n x)
    rw [retainedChart_apply, ← stablePoint_stageMap hT h x,
      retainedChart_apply]
    exact (c.apply_eq x.val x.property hx).symm

theorem retained_compat (f : (definingData T hT).FiniteChart m) :
    Compat c.retainedOld (retainedChart hT m f) := by
  apply (contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource
    (compat_restr_left (retainedChart_compat_same hT m ⟨c.new,c.new_mem⟩ f)
      (stablePoint_openEmbedding hT n).isOpen_range)
  exact OpenPartialHomeomorph.EqOnSource.trans' c.retained_eqOnSource.symm' (refl _)

end MatchedCharts

/-- All actual stable finite-chart transitions are smooth on their exact overlap. -/
theorem retainedChart_compat (n m : ℕ) (e : (definingData T hT).FiniteChart n)
    (f : (definingData T hT).FiniteChart m) :
    Compat (retainedChart hT n e) (retainedChart hT m f) := by
  suffices ordered : ∀ {n m : ℕ}, n ≤ m → ∀ (e : (definingData T hT).FiniteChart n)
      (f : (definingData T hT).FiniteChart m),
      Compat (retainedChart hT n e) (retainedChart hT m f) by
    rcases le_total n m with h | h
    · exact ordered h e f
    · exact (ordered h f e).symm
  intro a b h ea eb
  apply compat_of_local
  intro y hy
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
  have hx := (retainedChart hT a ea).map_target hy.1
  rw [retainedChart_source] at hx
  obtain ⟨x,_,he⟩ := hx
  obtain ⟨c,hc⟩ := matchedCharts_cover hT h x.val x.property
  refine ⟨c.retainedOld, ?_, retainedChart_compat_same hT a ea ⟨c.old,c.old_mem⟩,
    c.retained_compat eb⟩
  rw [← he, retainedChart_source]
  exact ⟨x,hc,rfl⟩

abbrev RetainedChartIndex :=
  Σ n : ℕ, (definingData T hT).FiniteChart n

theorem retainedChart_cover (y : (definingData T hT).Retained) :
    ∃ i : RetainedChartIndex hT, y ∈ (retainedChart hT i.1 i.2).source := by
  obtain ⟨n,x,he,hy⟩ := actual_stableFinitePoint_cover _ (region_eq hT) y
  let sx : stableDomain hT n n := ⟨x,(stable_iff hT n x).mp ⟨y,he,hy⟩⟩
  let : ChartedSpace H4 (Stage T n) := ((definingData T hT).smoothStage n).charts
  refine ⟨⟨n,chartAt H4 x,chart_mem_atlas H4 x⟩, ?_⟩
  rw [retainedChart_source]
  exact ⟨sx,mem_chart_source H4 x,Subtype.ext he.symm⟩

/-- The retained atlas with exactly the chart family prescribed by R3. -/
@[instance_reducible] def retainedCharts : ChartedSpace H4 (definingData T hT).Retained :=
  chartedOf (fun i : RetainedChartIndex hT => retainedChart hT i.1 i.2) (retainedChart_cover hT)

theorem retainedCharts_atlas :
    (retainedCharts hT).atlas = ⋃ n, range (fun e => (finiteChart hT n e).symm) := by
  ext e
  change e ∈ range (fun i : RetainedChartIndex hT => retainedChart hT i.1 i.2) ↔ _
  constructor
  · rintro ⟨⟨n,f⟩,rfl⟩
    exact mem_iUnion.mpr ⟨n,f,OpenPartialHomeomorph.symm_symm _⟩
  · intro he
    obtain ⟨n,f,hf⟩ := mem_iUnion.mp he
    exact ⟨⟨n,f⟩,(OpenPartialHomeomorph.symm_symm _).symm.trans hf⟩

theorem retainedManifold :
    letI := retainedCharts hT
    IsManifold (𝓡∂ 4) ∞ (definingData T hT).Retained :=
  isManifoldOf _ (retainedChart_cover hT) (fun i j => retainedChart_compat hT i.1 j.1 i.2 j.2)

end Poincare4D.ActualStableStage
