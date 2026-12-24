import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeDiscCrossingArc5D
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelOneConnectedAndCollar5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The positive direction of an index-one crossing arc can be chosen so
the entire arc misses a specified countable smooth two-dimensional trace.
The excluded positive-plane rays are covered by three-dimensional
differentiable images in four-space. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ,Euc5)) ∞ M]

/-- There is a unit direction in the positive four-space such that no
nonzero multiple of it is the positive coordinate of a point of the trace
in this chart. Thus the full chosen hyperbolic crossing arc (and not
merely one point of it) avoids the trace. -/
theorem w2_trade_exists_direction_avoiding_2d_trace_5d
    {Z : Set M} (hZ : IsSmooth2DTrace5D Z)
    (φ : OpenPartialHomeomorph M Euc5)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ M) :
    ∃ v : Euc4, ‖v‖ = 1 ∧ ∀ x ∈ Z, x ∈ φ.source →
      ∀ a : ℝ, a ≠ 0 → dropCoord (0:Fin 5) (φ x) ≠ a • v := by
  obtain ⟨ι,hcnt,s,f,hf,hcover⟩ := hZ
  letI : Countable ι := hcnt
  let A (i : ι) : Set (Euc2) := s i ∩ (f i) ⁻¹' φ.source
  let g (i : ι) : Euc2 → Euc4 := dropCoord (0:Fin 5) ∘ φ ∘ f i
  have hg (i : ι) : DifferentiableOn ℝ (g i) (A i) := by
    exact (dropCoord (0:Fin 5)).differentiable.comp_differentiableOn
      (differentiableOn_chart_comp_of_mdifferentiableOn hφ (hf i))
  let B (i : ι) : Set (Euc 3) := {q | ((splitLastEuc 2) q).1 ∈ A i}
  let G (i : ι) (q : Euc 3) : Euc4 := ((splitLastEuc 2) q).2 • g i ((splitLastEuc 2) q).1
  have hG (i : ι) : DifferentiableOn ℝ (G i) (B i) := by
    have hd1 : Differentiable ℝ (fun q : Euc 3 => ((splitLastEuc 2) q).1) :=
      differentiable_fst.comp (splitLastEuc 2).differentiable
    have hd2 : Differentiable ℝ (fun q : Euc 3 => ((splitLastEuc 2) q).2) :=
      differentiable_snd.comp (splitLastEuc 2).differentiable
    exact hd2.differentiableOn.smul ((hg i).comp hd1.differentiableOn (fun q hq => hq))
  let Bad : Set Euc4 := (⋃ i, G i '' B i) ∪ {0}
  have hnull : volume Bad = 0 := measure_union_null
    (measure_iUnion_null (fun i => volume_image_eq_zero_of_lt (by norm_num : 3 < 4) (hG i)))
    (by simp)
  have hBall : volume (Metric.ball (0:Euc4) 1) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 zero_lt_one)
  obtain ⟨y,hy,hyBad⟩ := Set.not_subset.mp (fun h : Metric.ball (0:Euc4) 1 ⊆ Bad => hBall (measure_mono_null h hnull))
  have hy0 : y ≠ 0 := fun h => hyBad (Or.inr h)
  have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let v := ‖y‖⁻¹ • y
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hynorm),inv_mul_cancel₀ hynorm.ne']
  refine ⟨v,hv,?_⟩
  intro x hx hsx a ha heq
  obtain ⟨i,u,hu,hux⟩ := Set.mem_iUnion.mp (hcover hx)
  let q : Euc 3 := joinLastEuc 2 (u,‖y‖/a)
  have hq : (splitLastEuc 2) q = (u,‖y‖/a) := by
    change (splitLastEuc 2) ((splitLastEuc 2).symm (u,‖y‖/a)) = _
    exact (splitLastEuc 2).apply_symm_apply _
  have hqB : q ∈ B i := by
    change ((splitLastEuc 2) q).1 ∈ A i
    rw [hq]
    exact ⟨hu,by change f i u ∈ φ.source; rwa [hux]⟩
  have he : G i q = y := by
    change ((splitLastEuc 2) q).2 • g i ((splitLastEuc 2) q).1 = y
    rw [hq]
    have hg : g i u = a • v := by dsimp [g]; rw [hux,heq]
    rw [hg]
    change (‖y‖/a) • (a • (‖y‖⁻¹ • y)) = y
    rw [smul_smul,smul_smul,show ‖y‖/a*a*‖y‖⁻¹ = 1 by field_simp,one_smul]
  exact hyBad (Or.inl (Set.mem_iUnion.mpr ⟨i,q,hqB,he⟩))

#print axioms w2_trade_exists_direction_avoiding_2d_trace_5d
end Poincare4DModern.Outer
