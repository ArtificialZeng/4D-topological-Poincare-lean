import RGACertifiedCompat

noncomputable section
open Set Topology TopologicalSpace IsManifold
open scoped Manifold ContDiff
namespace Poincare4D.R16CXReview
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (Stage stageMap)
open PlacementContractR4
open ActualSBDefining (certifiedSmoothStage)
open ActualOffLimitStage
open SmoothStageLead (H4 Compat)
open SBA5 (transport_source transport_apply)
variable {T : LevelTree} (hT : NoTerminalVertices T)

-- The RGX residual, stated through the identical transported charts of RGA.
def TransportedCompat : Prop :=
  ∀ (n m : ℕ) (e : (certD hT).FiniteChart n) (f : (certD hT).FiniteChart m),
    Compat (certOffChart hT n e) (certOffChart hT m f)

private theorem chartRead {n : ℕ} (e : (certD hT).FiniteChart n)
    (z : offStageDomain hT n n) (hz : z.val ∈ e.val.source) :
    offLimitPoint hT n z ∈ (certOffChart hT n e).source ∧
      certOffChart hT n e (offLimitPoint hT n z) = e.val z.val := by
  constructor
  · rw [certOffChart, transport_source]
    exact ⟨z, hz, rfl⟩
  · exact transport_apply _ _ _ _ _ z

theorem certifiedStageCompat_iff_transported :
    ActualCertifiedStageCompat T hT ↔ TransportedCompat hT := by
  refine ⟨fun h n m e f => certOffChart_compat hT h n m e f, ?_⟩
  intro hc n m h x hx
  let : ChartedSpace H4 (Stage T n) := (certifiedSmoothStage T n).charts
  let : IsManifold (𝓡∂ 4) ∞ (Stage T n) := (certifiedSmoothStage T n).manifold
  let : ChartedSpace H4 (Stage T m) := (certifiedSmoothStage T m).charts
  let : IsManifold (𝓡∂ 4) ∞ (Stage T m) := (certifiedSmoothStage T m).manifold
  let e : (certD hT).FiniteChart n := ⟨chartAt H4 x, chart_mem_atlas H4 x⟩
  let f : (certD hT).FiniteChart m :=
    ⟨chartAt H4 (stageMap T h x), chart_mem_atlas H4 (stageMap T h x)⟩
  let a := certOffChart hT n e
  let b := certOffChart hT m f
  let θ := a.symm.trans b
  let eD : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (Stage T n) H4 ∞ :=
    { __ := e.val
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (subset_maximalAtlas e.property)
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (subset_maximalAtlas e.property) }
  let fD : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (Stage T m) H4 ∞ :=
    { __ := f.val
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (subset_maximalAtlas f.property)
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (subset_maximalAtlas f.property) }
  let θD : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) H4 H4 ∞ :=
    { __ := θ
      contMDiffOn_toFun := contMDiffOn_of_mem_contDiffGroupoid (hc n m e f)
      contMDiffOn_invFun := by
        change ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ θ.symm θ.symm.source
        apply contMDiffOn_of_mem_contDiffGroupoid
        change (a.symm.trans b).symm ∈ contDiffGroupoid ∞ (𝓡∂ 4)
        rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
        exact hc m n f e }
  let φ := (eD.trans θD).trans fD.symm
  have ex : x ∈ e.val.source := mem_chart_source H4 x
  have fx : stageMap T h x ∈ f.val.source := mem_chart_source H4 (stageMap T h x)
  let xn : offStageDomain hT n n := ⟨x, hx⟩
  let xm : offStageDomain hT m m :=
    ⟨stageMap T h x, offStageDomain_mono hT m h ((mem_offStageDomain_stageMap hT h).mpr xn.property)⟩
  obtain ⟨ha, hra⟩ := chartRead hT e xn ex
  obtain ⟨hb, hrb⟩ := chartRead hT f xm fx
  have heq := offLimitPoint_stageMap hT h xn
  have hinv : a.symm (e.val x) = offLimitPoint hT n xn := by
    rw [← hra]
    exact a.left_inv ha
  have ht : e.val x ∈ θ.source := by
    refine ⟨hra ▸ a.map_source ha, ?_⟩
    change a.symm (e.val x) ∈ b.source
    rw [hinv, ← heq]
    exact hb
  have htval : θ (e.val x) = f.val (stageMap T h x) := by
    change b (a.symm (e.val x)) = _
    rw [hinv, ← heq]
    exact hrb
  have hxφ : x ∈ φ.source := by
    refine ⟨⟨ex, ht⟩, ?_⟩
    change θ (e.val x) ∈ f.val.target
    rw [htval]
    exact f.val.map_source fx
  refine ⟨φ, hxφ, ?_⟩
  intro z hz
  have hz' : (z ∈ e.val.source ∧ e.val z ∈ θ.source) ∧ θ (e.val z) ∈ f.val.target := hz
  have hp : a.symm (e.val z) ∈ a.source := a.map_target hz'.1.2.1
  rw [show a = certOffChart hT n e from rfl, certOffChart, transport_source] at hp
  obtain ⟨zn, hzn, hread⟩ := hp
  have hcoord : e.val zn.val = e.val z := by
    rw [← (chartRead hT e zn hzn).2, hread]
    exact a.right_inv hz'.1.2.1
  have hzcoord := e.val.injOn hzn hz'.1.1 hcoord
  let zm : offStageDomain hT m m :=
    ⟨stageMap T h zn.val, offStageDomain_mono hT m h ((mem_offStageDomain_stageMap hT h).mpr zn.property)⟩
  have hpoint : offLimitPoint hT m zm = a.symm (e.val z) :=
    (offLimitPoint_stageMap hT h zn).trans hread
  have hbz : offLimitPoint hT m zm ∈ b.source := hpoint ▸ hz'.1.2.2
  rw [show b = certOffChart hT m f from rfl, certOffChart, transport_source] at hbz
  obtain ⟨zm', hzm', hread'⟩ := hbz
  have hzmeq := (offLimitPoint_openEmbedding hT m).injective hread'
  have hfz : stageMap T h zn.val ∈ f.val.source := by
    change zm.val ∈ f.val.source
    rw [← hzmeq]
    exact hzm'
  change stageMap T h z = f.val.symm (b (a.symm (e.val z)))
  rw [← hpoint, ← hzcoord]
  rw [show certOffChart hT m f (offLimitPoint hT m zm) = f.val (stageMap T h zn.val)
    from (chartRead hT f zm hfz).2]
  exact (f.val.left_inv hfz).symm

#print axioms certifiedStageCompat_iff_transported
end Poincare4D.R16CXReview
