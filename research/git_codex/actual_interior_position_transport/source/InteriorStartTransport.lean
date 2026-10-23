import InteriorPositionCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualInteriorPositionTransport
open ManifoldArcRealization.FiniteFamilyDiskClearing
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' M M' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace H M] [ChartedSpace H' M']
  {J : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ E' H'}
  {HN N : Type*} [TopologicalSpace HN] [TopologicalSpace N] [ChartedSpace HN N]
  {I : ModelWithCorners ℝ ℂ HN}

/-- StartData lifted along the actual target inclusion with its original chart. -/
theorem startDataTransportTarget_holds (e : M' → M) (f : N → M) (f' : N → M')
    (δ : ℂ → M) (δ' : ℂ → M') (p : ℂ) :
    startDataTransportTarget (I:=I) (J:=J) (K:=K) e f f' δ δ' p := by
  intro hinj he hf hef hδ hδs d
  let β : ℂ → M' := f' ∘ d.chart.symm
  have hs : ContMDiffOn 𝓘(ℝ,ℂ) K ∞ β d.chart.target :=
    hf.comp_contMDiffOn d.chart.symm.contMDiffOn_toFun
  have hβ : MDifferentiableAt 𝓘(ℝ,ℂ) K β 0 :=
    (hs.contMDiffAt (d.chart.open_target.mem_nhds d.zero_mem)).mdifferentiableAt (by simp)
  have hg : (e ∘ β) =ᶠ[𝓝 (0:ℂ)] d.param :=
    chart_param_germ d.chart d.zero_mem e f f' d.param hef d.formula
  have hc : β 0 = δ' p := by
    apply hinj
    exact hg.self_of_nhds.trans (d.center.trans hδ.self_of_nhds.symm)
  let L := mfderiv K J e (δ' p)
  have hL : Injective L := ((he (δ' p)).isInvertible_mfderiv (by simp)).injective
  have hd (v : ℂ) : mfderiv 𝓘(ℝ,ℂ) J δ p v =
      L (mfderiv 𝓘(ℝ,ℂ) K δ' p v) :=
    derivative_of_comp_germ e he δ' δ p hδs hδ v
  have hb (v : ℂ) : mfderiv 𝓘(ℝ,ℂ) J d.param 0 v =
      L (mfderiv 𝓘(ℝ,ℂ) K β 0 v) := by
    have hh := derivative_of_comp_germ e he β d.param 0 hβ hg v
    rw [hc] at hh
    exact hh
  refine ⟨{ chart := d.chart
            zero_mem := d.zero_mem
            param := β
            smoothSet := d.chart.target
            isOpen_smoothSet := d.chart.open_target
            zero_mem_smoothSet := d.zero_mem
            smooth := hs
            center := hc
            formula := ?_
            regular := ?_
            transverse := ?_
            unique := ?_ }, rfl⟩
  · intro x hx
    exact congrArg f' (d.chart.left_inv hx).symm
  · intro u v huv
    apply d.regular
    rw [hb, hb, huv]
  · apply Submodule.disjoint_def.mpr
    intro v hv hv'
    obtain ⟨u, hu⟩ := hv
    obtain ⟨w, hw⟩ := hv'
    have hz : L v = 0 := (Submodule.disjoint_def.mp d.transverse) (L v)
      ⟨u, (hd u).trans (congrArg L hu)⟩ ⟨w, (hb w).trans (congrArg L hw)⟩
    exact hL (hz.trans (map_zero L).symm)
  · intro x hx
    apply d.unique
    exact (hef x).symm.trans ((congrArg e hx).trans hδ.self_of_nhds)

end Poincare4D.ActualInteriorPositionTransport
