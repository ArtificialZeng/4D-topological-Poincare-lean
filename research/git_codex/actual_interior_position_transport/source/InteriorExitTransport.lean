import InteriorStartTransport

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

open CoreReembedding.CleanDiskExitArc
/-- ExitData keeps the original chart and literal boundary clock after lifting. -/
theorem exitDataTransportTarget_holds (e : M' → M) (f : N → M) (f' : N → M')
    (δ : ℂ → M) (δ' : ℂ → M') (q : ℂ) :
    exitDataTransportTarget (I:=I) (J:=J) (K:=K) e f f' δ δ' q := by
  intro hinj he hf hef hδ hδs d
  let β : ℂ → M' := f' ∘ d.chart.symm
  have hs : ContMDiffOn 𝓘(ℝ,ℂ) K ∞ β d.chart.target :=
    hf.comp_contMDiffOn d.chart.symm.contMDiffOn_toFun
  have hβ : MDifferentiableAt 𝓘(ℝ,ℂ) K β 0 :=
    (hs.contMDiffAt (d.chart.open_target.mem_nhds d.zero_mem)).mdifferentiableAt (by simp)
  have hg : (e ∘ β) =ᶠ[𝓝 (0:ℂ)] d.param :=
    chart_param_germ d.chart d.zero_mem e f f' d.param hef d.formula
  have hc : β 0 = δ' q := by
    apply hinj
    exact hg.self_of_nhds.trans (d.center.trans hδ.self_of_nhds.symm)
  let L := mfderiv K J e (δ' q)
  have hd (v : ℂ) : mfderiv 𝓘(ℝ,ℂ) J δ q v =
      L (mfderiv 𝓘(ℝ,ℂ) K δ' q v) :=
    derivative_of_comp_germ e he δ' δ q hδs hδ v
  have hb (v : ℂ) : mfderiv 𝓘(ℝ,ℂ) J d.param 0 v =
      L (mfderiv 𝓘(ℝ,ℂ) K β 0 v) := by
    have hh := derivative_of_comp_germ e he β d.param 0 hβ hg v
    rw [hc] at hh
    exact hh
  have ht : Tendsto (boundaryCurve q) (𝓝 (0:ℝ)) (𝓝 q) := by
    simpa only [boundaryCurve_zero] using (contDiff_boundaryCurve q).continuous.tendsto 0
  have hr : Tendsto (fun u:ℝ => (u:ℂ)) (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  refine ⟨{ chart := d.chart
            zero_mem := d.zero_mem
            param := β
            smoothSet := d.chart.target
            isOpen_smoothSet := d.chart.open_target
            zero_mem_smoothSet := d.zero_mem
            smooth := hs
            center := hc
            formula := ?_
            transverse := ?_
            boundary := ?_
            unique := ?_ }, rfl⟩
  · intro x hx
    exact congrArg f' (d.chart.left_inv hx).symm
  · rintro ⟨v, hv⟩
    apply d.transverse
    exact ⟨v, (hd v).trans ((congrArg L hv).trans (hb Complex.I).symm)⟩
  · filter_upwards [hg.comp_tendsto hr, d.boundary, hδ.comp_tendsto ht] with u hu hbnd hδu
    apply hinj
    exact hu.trans (hbnd.trans hδu.symm)
  · intro x hx
    apply d.unique
    exact (hef x).symm.trans ((congrArg e hx).trans hδ.self_of_nhds)

end Poincare4D.ActualInteriorPositionTransport
