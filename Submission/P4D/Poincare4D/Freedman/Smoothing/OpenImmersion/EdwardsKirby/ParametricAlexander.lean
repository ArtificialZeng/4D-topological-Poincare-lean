import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.Homeomorph.Alexander
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

noncomputable section

/-!
# Joint parameter-and-time continuity of the actual Alexander rescaling

This file uses `Homeomorph.rescale` from the reference Alexander construction.
A single global displacement bound controls the time-zero seam uniformly in
an arbitrary topological parameter. Support in a fixed ball supplies that
bound, without a separate estimate input from the consumer.
-/

noncomputable section
set_option autoImplicit false

open Set Filter Topology

namespace Homeomorph

variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- An inverse homeomorphism has the same displacement bound as the forward
homeomorphism. -/
theorem norm_symm_sub_le_of_bound (f : E ≃ₜ E) {C : ℝ}
    (hf : ∀ x, ‖f x - x‖ ≤ C) (x : E) : ‖f.symm x - x‖ ≤ C := by
  simpa only [f.apply_symm_apply, norm_sub_rev] using hf (f.symm x)

/-- Joint parameter, real time, and point continuity of the existing actual
`Homeomorph.rescale`, including the time-zero seam. No separation property of
`P`, compact parameter, or input isotopy is required. -/
theorem continuous_parametric_rescale [TopologicalSpace P]
    (f : P → (E ≃ₜ E))
    (hcont : Continuous (fun q : P × E => f q.1 q.2)) {C : ℝ}
    (hbound : ∀ p x, ‖f p x - x‖ ≤ C) :
    Continuous (fun q : P × ℝ × E => (f q.1).rescale q.2.1 q.2.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : q.2.1 = 0
  · have hb : Tendsto (fun z : P × ℝ × E => |z.2.1| * C) (𝓝 q) (𝓝 0) := by
      simpa only [Function.comp_def, ContinuousAt, hq, abs_zero, zero_mul] using
        ((continuous_fst.comp continuous_snd).abs.mul_const C).continuousAt (x := q)
    have hz : Tendsto
        (fun z : P × ℝ × E => (f z.1).rescale z.2.1 z.2.2 - z.2.2)
        (𝓝 q) (𝓝 0) :=
      squeeze_zero_norm
        (fun z => (f z.1).norm_rescale_sub_le (hbound z.1) z.2.1 z.2.2) hb
    have hh := hz.add ((continuous_snd.comp continuous_snd).continuousAt (x := q))
    simpa only [Function.comp_def, ContinuousAt, sub_add_cancel, zero_add, hq, rescale_zero,
      refl_apply, id_eq] using hh
  · have ht : ContinuousAt (fun z : P × ℝ × E => z.2.1) q :=
      (continuous_fst.comp continuous_snd).continuousAt
    have hx : ContinuousAt (fun z : P × ℝ × E => z.2.2) q :=
      (continuous_snd.comp continuous_snd).continuousAt
    have hc : ContinuousAt
        (fun z : P × ℝ × E => z.2.1 • f z.1 (z.2.1⁻¹ • z.2.2)) q :=
      ht.smul (hcont.continuousAt.comp
        (continuousAt_fst.prodMk ((ht.inv₀ hq).smul hx)))
    apply hc.congr_of_eventuallyEq
    filter_upwards [ht.eventually_ne hq] with z hz
    exact (f z.1).rescale_apply_of_ne_zero hz z.2.2

/-- Joint inverse continuity is obtained from the same global forward bound
and the supplied joint continuity of the original inverses. -/
theorem continuous_parametric_rescale_symm [TopologicalSpace P]
    (f : P → (E ≃ₜ E))
    (hcont : Continuous (fun q : P × E => (f q.1).symm q.2)) {C : ℝ}
    (hbound : ∀ p x, ‖f p x - x‖ ≤ C) :
    Continuous (fun q : P × ℝ × E => ((f q.1).rescale q.2.1).symm q.2.2) := by
  simpa only [rescale_symm] using
    continuous_parametric_rescale (fun p => (f p).symm) hcont
      (fun p => (f p).norm_symm_sub_le_of_bound (hbound p))

/-- The actual rescaling of the identity is the identity at every real time. -/
@[simp] theorem rescale_refl (t : ℝ) : (Homeomorph.refl E).rescale t = Homeomorph.refl E := by
  by_cases ht : t = 0
  · simp [ht]
  · apply Homeomorph.ext
    intro x
    simp only [rescale_apply_of_ne_zero _ ht, refl_apply, id_eq, smul_inv_smul₀ ht]

/-- An identity parameter is retained at all real times. -/
theorem parametric_rescale_identity_parameter (f : P → (E ≃ₜ E)) (p₀ : P)
    (h₀ : f p₀ = Homeomorph.refl E) (t : ℝ) :
    (f p₀).rescale t = Homeomorph.refl E := by
  rw [h₀, rescale_refl]

/-- All principal conclusions for bounded families refer to the actual
existing operation, rather than an independently selected isotopy. -/
theorem parametric_rescale_spec [TopologicalSpace P]
    (f : P → (E ≃ₜ E))
    (hcont : Continuous (fun q : P × E => f q.1 q.2))
    (hinv : Continuous (fun q : P × E => (f q.1).symm q.2)) {C : ℝ}
    (hbound : ∀ p x, ‖f p x - x‖ ≤ C) :
    Continuous (fun q : P × ℝ × E => (f q.1).rescale q.2.1 q.2.2) ∧
    Continuous (fun q : P × ℝ × E => ((f q.1).rescale q.2.1).symm q.2.2) ∧
    (∀ p, (f p).rescale 0 = Homeomorph.refl E) ∧
    (∀ p, (f p).rescale 1 = f p) ∧
    (∀ p t x, ‖(f p).rescale t x - x‖ ≤ |t| * C) ∧
    (∀ p t x, ‖((f p).rescale t).symm x - x‖ ≤ |t| * C) ∧
    (∀ p₀, f p₀ = Homeomorph.refl E → ∀ t, (f p₀).rescale t = Homeomorph.refl E) := by
  refine ⟨continuous_parametric_rescale f hcont hbound,
    continuous_parametric_rescale_symm f hinv hbound,
    fun p => (f p).rescale_zero, fun p => (f p).rescale_one,
    fun p => (f p).norm_rescale_sub_le (hbound p), ?_,
    parametric_rescale_identity_parameter f⟩
  intro p t x
  rw [rescale_symm]
  exact (f p).symm.norm_rescale_sub_le
    ((f p).norm_symm_sub_le_of_bound (hbound p)) t x

omit [NormedSpace ℝ E] in
/-- Support in a ball forces a global displacement bound: injectivity stops
an interior point from mapping to a fixed exterior point. -/
theorem norm_sub_le_of_fixed_outside_ball (f : E ≃ₜ E) {R : ℝ} (hR : 0 ≤ R)
    (hfix : EqOn f id (Metric.ball 0 R)ᶜ) (x : E) : ‖f x - x‖ ≤ 2 * R := by
  have hf (y : E) (hy : R ≤ ‖y‖) : f y = y :=
    hfix (by simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hy)
  by_cases hx : R ≤ ‖x‖
  · rw [hf x hx, sub_self, norm_zero]
    positivity
  · have hfx : ‖f x‖ < R := by
      by_contra hn
      have heq : f x = x := f.injective (hf _ (le_of_not_gt hn))
      exact hx (heq ▸ le_of_not_gt hn)
    exact (norm_sub_le _ _).trans (by linarith [lt_of_not_ge hx])

omit [NormedSpace ℝ E] in
/-- Fixed exterior points are fixed by the inverse as well; inverse support
is a consequence of the actual homeomorphism. -/
theorem symm_eqOn_of_fixed_outside_ball (f : E ≃ₜ E) {R : ℝ}
    (hfix : EqOn f id (Metric.ball 0 R)ᶜ) : EqOn f.symm id (Metric.ball 0 R)ᶜ := by
  intro x hx
  exact f.injective ((f.apply_symm_apply x).trans (hfix hx).symm)

/-- On the unit time interval the actual rescaling preserves the fixed
exterior. Both directions are supplied from forward support alone. -/
theorem rescale_fixed_outside_ball_of_mem_Icc (f : E ≃ₜ E) {R : ℝ} (hR : 0 ≤ R)
    (hfix : EqOn f id (Metric.ball 0 R)ᶜ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    EqOn (f.rescale t) id (Metric.ball 0 R)ᶜ ∧
    EqOn (f.rescale t).symm id (Metric.ball 0 R)ᶜ := by
  have hforward : EqOn (f.rescale t) id (Metric.ball 0 R)ᶜ := by
    intro x hx
    have hxnorm : R ≤ ‖x‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hx
    apply f.rescale_eq_self_of_le_norm
      (fun y hy => hfix (by simpa only [mem_compl_iff, Metric.mem_ball,
        dist_zero_right, not_lt] using hy)) t
    rw [abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left hR ht.2).trans hxnorm
  exact ⟨hforward, (f.rescale t).symm_eqOn_of_fixed_outside_ball hforward⟩

/-- Consumer-ready supported parametric Alexander isotopy: the family is
produced as the actual `rescale`, and the estimate is derived from support. -/
theorem exists_parametric_alexander_of_fixed_outside_ball [TopologicalSpace P]
    (f : P → (E ≃ₜ E))
    (hcont : Continuous (fun q : P × E => f q.1 q.2))
    (hinv : Continuous (fun q : P × E => (f q.1).symm q.2))
    {R : ℝ} (hR : 0 ≤ R)
    (hfix : ∀ p, EqOn (f p) id (Metric.ball 0 R)ᶜ) :
    ∃ A : P → ℝ → (E ≃ₜ E),
      (∀ p t, A p t = (f p).rescale t) ∧
      Continuous (fun q : P × ℝ × E => A q.1 q.2.1 q.2.2) ∧
      Continuous (fun q : P × ℝ × E => (A q.1 q.2.1).symm q.2.2) ∧
      (∀ p, A p 0 = Homeomorph.refl E) ∧
      (∀ p, A p 1 = f p) ∧
      (∀ p t x, ‖A p t x - x‖ ≤ |t| * (2 * R)) ∧
      (∀ p t x, ‖(A p t).symm x - x‖ ≤ |t| * (2 * R)) ∧
      (∀ p t, t ∈ Icc (0 : ℝ) 1 →
        EqOn (A p t) id (Metric.ball 0 R)ᶜ ∧
        EqOn (A p t).symm id (Metric.ball 0 R)ᶜ) ∧
      (∀ p₀, f p₀ = Homeomorph.refl E → ∀ t, A p₀ t = Homeomorph.refl E) := by
  have hb : ∀ p x, ‖f p x - x‖ ≤ 2 * R :=
    fun p => (f p).norm_sub_le_of_fixed_outside_ball hR (hfix p)
  obtain ⟨hc, hi, hzero, hone, hbforward, hbinverse, hid⟩ :=
    parametric_rescale_spec f hcont hinv hb
  exact ⟨fun p t => (f p).rescale t, fun _ _ => rfl,
    hc, hi, hzero, hone, hbforward, hbinverse,
    fun p _ ht => (f p).rescale_fixed_outside_ball_of_mem_Icc hR (hfix p) ht, hid⟩

/-- The native sup-norm ball is exactly the open coordinate cube used by
`originalLocalExtension_outside`. -/
theorem ball_three_eq_open_cube_four :
    Metric.ball (0 : Fin 4 → ℝ) 3 = {x | ∀ i, |x i| < 3} := by
  ext x
  simp only [Metric.mem_ball, dist_zero_right, mem_ofPred_eq,
    pi_norm_lt_iff (by norm_num : (0 : ℝ) < 3), Real.norm_eq_abs]

/-- The concrete global bound required by the actual supported local
extension consumer is 6. It is derived entirely from cube support. -/
theorem norm_sub_le_six_of_fixed_outside_cube_three
    (f : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ))
    (hfix : EqOn f id {x | ∀ i, |x i| < 3}ᶜ) (x : Fin 4 → ℝ) :
    ‖f x - x‖ ≤ 6 := by
  have hf : EqOn f id (Metric.ball (0 : Fin 4 → ℝ) 3)ᶜ := by
    rwa [ball_three_eq_open_cube_four]
  simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using
    f.norm_sub_le_of_fixed_outside_ball (by norm_num : (0 : ℝ) ≤ 3) hf x

/-- A four-dimensional cube-support consumer deriving its own uniform bound
and supplying both joint continuities of the actual rescaling. -/
theorem parametric_rescale_cube_three [TopologicalSpace P]
    (f : P → ((Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ)))
    (hcont : Continuous (fun q : P × (Fin 4 → ℝ) => f q.1 q.2))
    (hinv : Continuous (fun q : P × (Fin 4 → ℝ) => (f q.1).symm q.2))
    (hfix : ∀ p, EqOn (f p) id {x | ∀ i, |x i| < 3}ᶜ) :
    Continuous (fun q : P × ℝ × (Fin 4 → ℝ) => (f q.1).rescale q.2.1 q.2.2) ∧
    Continuous (fun q : P × ℝ × (Fin 4 → ℝ) => ((f q.1).rescale q.2.1).symm q.2.2) ∧
    (∀ p t x, ‖(f p).rescale t x - x‖ ≤ |t| * 6) ∧
    (∀ p t x, ‖((f p).rescale t).symm x - x‖ ≤ |t| * 6) ∧
    (∀ p t, t ∈ Icc (0 : ℝ) 1 →
      EqOn ((f p).rescale t) id {x | ∀ i, |x i| < 3}ᶜ ∧
      EqOn ((f p).rescale t).symm id {x | ∀ i, |x i| < 3}ᶜ) := by
  have hb : ∀ p x, ‖f p x - x‖ ≤ 6 :=
    fun p => (f p).norm_sub_le_six_of_fixed_outside_cube_three (hfix p)
  have hs := parametric_rescale_spec f hcont hinv hb
  refine ⟨hs.1, hs.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, ?_⟩
  intro p t ht
  have hf : EqOn (f p) id (Metric.ball (0 : Fin 4 → ℝ) 3)ᶜ := by
    rw [ball_three_eq_open_cube_four]
    exact hfix p
  have he := (f p).rescale_fixed_outside_ball_of_mem_Icc (by norm_num : (0 : ℝ) ≤ 3) hf ht
  rwa [ball_three_eq_open_cube_four] at he

end Homeomorph
