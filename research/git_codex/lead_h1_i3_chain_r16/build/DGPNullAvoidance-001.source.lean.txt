import DGPAtlasSmoothing
import Mathlib.Topology.MetricSpace.HausdorffDimension

noncomputable section
set_option autoImplicit false
open Set Function Metric MeasureTheory Topology
open scoped ContDiff

namespace Poincare4D.H1.Handle.DGP

/-- The five-dimensional bad translations are null even for chart reads on
closed one-sided source sets. Smooth extension across the boundary is unnecessary. -/
theorem native_chart_bad_translations_null {S T : Set ℂ}
    {f g : ℂ → nativeCoords} (hf : DifferentiableOn ℝ f S) (hg : DifferentiableOn ℝ g T) :
    (MeasureTheory.Measure.hausdorffMeasure 5 : Measure nativeCoords)
      ((fun z : ℂ × ℂ => g z.2 - f z.1) '' (S ×ˢ T)) = 0 := by
  have hDiff : DifferentiableOn ℝ (fun z : ℂ × ℂ => g z.2 - f z.1) (S ×ˢ T) :=
    (hg.comp differentiableOn_snd (fun _ hz => hz.2)).sub
      (hf.comp differentiableOn_fst (fun _ hz => hz.1))
  apply hDiff.hausdorffMeasure_image_eq_zero (by norm_num : (0 : ℝ) ≤ 5)
  have hz : (MeasureTheory.Measure.hausdorffMeasure 5 : Measure (ℂ × ℂ)) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt (by norm_num [Module.finrank_prod])
  simp [hz]

theorem small_native_chart_translation_avoids {S T : Set ℂ} {f g : ℂ → nativeCoords}
    (hf : DifferentiableOn ℝ f S) (hg : DifferentiableOn ℝ g T) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : nativeCoords, ‖a‖ < ε ∧ ∀ x ∈ S, ∀ y ∈ T, f x + a ≠ g y := by
  let A := (fun z : ℂ × ℂ => g z.2 - f z.1) '' (S ×ˢ T)
  have hD : Dense Aᶜ := by
    apply DifferentiableOn.dense_compl_image_of_dimH_lt_finrank
    · exact (hg.comp differentiableOn_snd (fun _ hz => hz.2)).sub
        (hf.comp differentiableOn_fst (fun _ hz => hz.1))
    · have hh := dimH_mono (subset_univ (S ×ˢ T))
      rw [Real.dimH_univ_eq_finrank] at hh
      have hlt : Module.finrank ℝ (ℂ × ℂ) < Module.finrank ℝ nativeCoords := by
        simp [nativeCoords,Module.finrank_prod]
      exact hh.trans_lt (by exact_mod_cast hlt)
  obtain ⟨a,ha,hB⟩ := hD.inter_open_nonempty (ball 0 ε) isOpen_ball ⟨0,mem_ball_self hε⟩
  refine ⟨a,mem_ball_zero_iff.mp ha,fun x hx y hy he => hB ?_⟩
  exact ⟨(x,y),⟨hx,hy⟩,by change g y - f x = a; rw [← he]; abel⟩

end Poincare4D.H1.Handle.DGP
