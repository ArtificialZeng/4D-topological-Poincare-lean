import ActualStableStageCharts

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualStableStage
open Set Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (Stage stageMap)
open SmoothStageLead IsManifold

private theorem restr_target_eq {X : Type} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X H4) {U : Set X} (hU : IsOpen U) :
    (e.restr U).target = e '' (e.source ∩ U) := by
  rw [← (e.restr U).image_source_eq_target, OpenPartialHomeomorph.restr_source' _ _ hU]
  rfl

variable {T : LevelTree} {n m : ℕ} {hT : NoTerminalVertices T} {h : n ≤ m}

private def restrictedChart {k : ℕ}
    (e : OpenPartialHomeomorph (Stage T k) H4)
    (he : e ∈ (ActualExplicitSeam.smoothStage T k).charts.atlas)
    (U : Set (Stage T k)) (hU : IsOpen U) :
    letI := (ActualExplicitSeam.smoothStage T k).charts
    PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (Stage T k) H4 ∞ := by
  let : ChartedSpace H4 (Stage T k) := (ActualExplicitSeam.smoothStage T k).charts
  let : IsManifold (𝓡∂ 4) ∞ (Stage T k) := (ActualExplicitSeam.smoothStage T k).manifold
  have he' : e ∈ maximalAtlas (𝓡∂ 4) ∞ (Stage T k) := subset_maximalAtlas he
  refine { __ := e.restr U
           contMDiffOn_toFun := (contMDiffOn_of_mem_maximalAtlas he').mono ?_
           contMDiffOn_invFun := (contMDiffOn_symm_of_mem_maximalAtlas he').mono ?_ }
  · rw [OpenPartialHomeomorph.restr_source' _ _ hU]
    exact inter_subset_left
  · rw [restr_target_eq e hU]
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source hx.1

namespace MatchedCharts
variable (c : MatchedCharts hT h)

/-- The literal stage inclusion as a partial diffeomorphism in the two explicit atlases. -/
def localDiffeo :
    letI := (ActualExplicitSeam.smoothStage T n).charts
    letI := (ActualExplicitSeam.smoothStage T m).charts
    PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (Stage T n) (Stage T m) ∞ := by
  let : ChartedSpace H4 (Stage T n) := (ActualExplicitSeam.smoothStage T n).charts
  let : ChartedSpace H4 (Stage T m) := (ActualExplicitSeam.smoothStage T m).charts
  exact (restrictedChart c.old c.old_mem _ (stableDomain hT n n).isOpen).trans
    (restrictedChart c.new c.new_mem _ (stableDomain hT n m).isOpen).symm

private theorem chart_target_eq :
    (c.old.restr (stableDomain hT n n)).target = (c.new.restr (stableDomain hT n m)).target := by
  rw [restr_target_eq _ (stableDomain hT n n).isOpen, restr_target_eq _ (stableDomain hT n m).isOpen]
  exact c.restricted_target_eq

theorem localDiffeo_source :
    c.localDiffeo.source = c.old.source ∩ stableDomain hT n n := by
  let e := c.old.restr (stableDomain hT n n)
  let f := c.new.restr (stableDomain hT n m)
  change (e.trans f.symm).source = _
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, ← c.chart_target_eq]
  change e.source ∩ e ⁻¹' e.target = _
  rw [inter_eq_left.mpr (show e.source ⊆ e ⁻¹' e.target from fun _ hx => e.map_source hx)]
  exact OpenPartialHomeomorph.restr_source' c.old _ (stableDomain hT n n).isOpen

theorem localDiffeo_target :
    c.localDiffeo.target = c.new.source ∩ stableDomain hT n m := by
  let e := c.old.restr (stableDomain hT n n)
  let f := c.new.restr (stableDomain hT n m)
  change (e.trans f.symm).target = _
  rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
    OpenPartialHomeomorph.symm_symm, c.chart_target_eq]
  change f.source ∩ f ⁻¹' f.target = _
  rw [inter_eq_left.mpr (show f.source ⊆ f ⁻¹' f.target from fun _ hx => f.map_source hx)]
  exact OpenPartialHomeomorph.restr_source' c.new _ (stableDomain hT n m).isOpen

theorem localDiffeo_apply {x : Stage T n} (hx : x ∈ c.localDiffeo.source) :
    c.localDiffeo x = stageMap T h x := by
  rw [c.localDiffeo_source] at hx
  change c.new.symm (c.old x) = stageMap T h x
  have hn := (c.source_iff x hx.2).mpr hx.1
  rw [← c.apply_eq x hx.2 hx.1, c.new.left_inv hn]

end MatchedCharts

theorem stable_localDiffeo (hT : NoTerminalVertices T) (h : n ≤ m) (x : Stage T n)
    (hx : (definingData T hT).stableFinitePoint n x) :
    ∃ c : MatchedCharts hT h, x ∈ c.localDiffeo.source := by
  have hs := (stable_iff hT n x).mp hx
  obtain ⟨c,hc⟩ := matchedCharts_cover hT h x hs
  exact ⟨c,c.localDiffeo_source ▸ ⟨hc,hs⟩⟩

end Poincare4D.ActualStableStage
