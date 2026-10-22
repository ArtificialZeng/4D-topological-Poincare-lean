import SmoothLevelTarget
import DifferentialGeometry.Topology.Manifold.Path.Regularity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.SmoothLevelLocal
open SmoothLevelTargets
variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- The reachability witnesses are actual smooth paths, with the existing
literal sitting-instant calculus reused rather than postulated. -/
def SmoothReach (V : Set N) (x y : N) : Prop :=
  ∃ p : Path x y,p.IsContMDiffWithSittingInstants (I:=I) ∞ ∧ range p⊆V

/-- Actual interior chart + a small convex chart ball + a smooth scalar
step produce all nearby stationary smooth paths inside the specified room. -/
theorem local_reach (V : Opens N) (hV : ∀z∈V,I.IsInteriorPoint z)
    {x : N} (hx : x∈V) : ∀ᶠ y in 𝓝 x,SmoothReach I V x y := by
  let e := extChartAt I x
  have hxs : x∈e.source := by
    change x∈(extChartAt I x).source
    rw [extChartAt_source]
    exact mem_chart_source H x
  have hi : e x∈interior e.target := I.isInteriorPoint_iff.mp (hV x hx)
  have hinv : ContinuousAt e.symm (e x) :=
    ((contMDiffOn_extChartAt_symm (I:=I) (n:=∞) x).continuousOn _ (interior_subset hi)).continuousAt
      (mem_interior_iff_mem_nhds.mp hi)
  have hxinv : e.symm (e x)∈V := by rw [e.left_inv hxs];exact hx
  have hQ : e.target∩e.symm ⁻¹' (V:Set N)∈𝓝 (e x) :=
    inter_mem (mem_interior_iff_mem_nhds.mp hi) (hinv.eventually (V.isOpen.mem_nhds hxinv))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hQ
  have hc : ContinuousAt e x := (contMDiffAt_extChartAt (I:=I) (n:=∞) (x:=x)).continuousAt
  have hn : ∀ᶠ y in 𝓝 x,y∈e.source ∧ e y∈Metric.ball (e x) r := by
    have hsource : e.source∈𝓝 x := by
      change (extChartAt I x).source∈𝓝 x
      rw [extChartAt_source]
      exact (chartAt H x).open_source.mem_nhds (mem_chart_source H x)
    filter_upwards [hsource,hc.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))]
      with y hyS hyB
    exact ⟨hyS,hyB⟩
  filter_upwards [hn] with y hy
  let theta : ℝ→ℝ := fun t=>Real.smoothTransition (3*t-1)
  have hs : ContDiff ℝ ∞ theta :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hb : ∀t,theta t∈Icc (0:ℝ) 1 :=
    fun t=>⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  let z : ℝ→E := fun t=>(1-theta t) • e x+theta t • e y
  have hz : ContDiff ℝ ∞ z :=
    ((contDiff_const.sub hs).smul contDiff_const).add (hs.smul contDiff_const)
  have hzball : ∀t,z t∈Metric.ball (e x) r := by
    intro t
    exact (convex_ball (e x) r) (Metric.mem_ball_self hr) hy.2
      (sub_nonneg.mpr (hb t).2) (hb t).1 (by ring)
  let alpha : ℝ→N := fun t=>e.symm (z t)
  have halpha : ContMDiff 𝓘(ℝ,ℝ) I ∞ alpha := by
    rw [← contMDiffOn_univ]
    exact (contMDiffOn_extChartAt_symm (I:=I) (n:=∞) x).comp hz.contMDiff.contMDiffOn
      (fun t _=>(hball (hzball t)).1)
  have h0 : ∀t<(1/3:ℝ),alpha t=x := by
    intro t ht
    have htheta : theta t=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [alpha,z,htheta,sub_zero,one_smul,zero_smul,add_zero,e.left_inv hxs]
  have h1 : ∀t,(2/3:ℝ)<t→alpha t=y := by
    intro t ht
    have htheta : theta t=1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [alpha,z,htheta,sub_self,zero_smul,one_smul,zero_add,e.left_inv hy.1]
  let q : Path x y := {
    toFun := fun t=>alpha t.val
    continuous_toFun := halpha.continuous.comp continuous_subtype_val
    source' := h0 0 (by norm_num)
    target' := h1 1 (by norm_num) }
  have hext : (q.extend : ℝ→N)=alpha := by
    funext t
    by_cases ht : t≤0
    · rw [q.extend_of_le_zero ht]
      exact (h0 t (by linarith)).symm
    by_cases ht' : 1≤t
    · rw [q.extend_of_one_le ht']
      exact (h1 t (by linarith)).symm
    exact q.extend_apply ⟨(not_le.mp ht).le,(not_le.mp ht').le⟩
  refine ⟨q,{
    contMDiff := by rw [hext];exact halpha
    eventuallyEq_zero := ?_
    eventuallyEq_one := ?_ },?_⟩
  · filter_upwards [eventually_lt_nhds (by norm_num : (0:ℝ)<1/3)] with t ht
    rw [hext]
    exact h0 t ht
  · filter_upwards [eventually_gt_nhds (by norm_num : (2/3:ℝ)<1)] with t ht
    rw [hext]
    exact h1 t ht
  · rintro v ⟨t,rfl⟩
    exact (hball (hzball t.val)).2

#print axioms local_reach
end Poincare4D.SmoothLevelLocal
