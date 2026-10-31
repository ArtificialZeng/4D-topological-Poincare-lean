import UnitSourcePolarFit
import UnitSourcePolarUniformTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitSourcePolarCoordinates
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
lemma source_uniform_fit : unitSourceUniformFitTarget := by
  intro theta0 a D
  let K : Set Plane := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := (hK.image (continuous_id.sub continuous_const)).isBounded.subset_ball (0 : Plane)
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (D.chart.open_source.mem_nhds D.center_source)
  let bound := min (1/4) (d/(2*(|M|+1)))
  have hb : 0<bound := by dsimp [bound]; positivity
  refine ⟨bound,hb,min_le_left _ _,?_⟩
  intro eps he heb q hq
  have hed : eps*(2*(|M|+1))<d := by
    apply (lt_div_iff₀ (by positivity : 0<2*(|M|+1))).mp
    exact heb.trans_le (min_le_right _ _)
  have hm := hM (mem_image_of_mem (fun x : Plane => x-sourceCenter) hq)
  have hn : ‖q-sourceCenter‖ < |M|+1 := by
    have : ‖q-sourceCenter‖<M := by simpa [Metric.mem_ball,dist_eq_norm] using hm
    linarith [le_abs_self M]
  apply hball
  rw [Metric.mem_ball,source_scale_identity,dist_eq_norm,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_pos he]
  have hh := mul_lt_mul_of_pos_left hn he
  nlinarith
end Poincare4D.ActualUnitSourcePolarCoordinates
#print axioms Poincare4D.ActualUnitSourcePolarCoordinates.source_uniform_fit
