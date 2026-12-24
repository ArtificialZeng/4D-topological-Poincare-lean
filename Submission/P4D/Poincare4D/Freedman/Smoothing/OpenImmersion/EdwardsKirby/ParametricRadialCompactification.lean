/-
Joint continuity of the existing radial compactification for uniformly bounded families.
The consumer is ACTUAL_ALPHA_SPEC.md, section 4, step 5.
No new extension or choice of parameterwise isotopies is an input.
-/
import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.Homeomorph.RadialCompactification

noncomputable section

open Set Metric Filter Topology

namespace OpenPartialHomeomorph

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The existing radial conjugate map is jointly continuous, including its norm-two seam,
provided a single displacement bound works for the whole parameter family. -/
theorem continuous_parametric_radialCompression_conjugateMap
    {f : P → E → E} (hf : Continuous (fun q : P × E => f q.1 q.2))
    {C : ℝ} (hbound : ∀ p x, ‖f p x - x‖ ≤ C) :
    Continuous (fun q : P × E =>
      (radialCompression (E := E)).symm.conjugateMap (f q.1) q.2) := by
  let e := radialCompression (E := E)
  rw [continuous_iff_continuousAt]
  intro q
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbound q.1 0)
  by_cases hx : q.2 ∈ ball (0 : E) 2
  · have hh : ContinuousAt (fun z : P × E => e (f z.1 (e.symm z.2))) q :=
      (e.continuousAt (mem_univ _)).comp
        (hf.continuousAt.comp
          (continuousAt_fst.prodMk ((e.continuousAt_symm hx).comp continuousAt_snd)))
    apply hh.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds hx)] with z hz
    exact e.symm.conjugateMap_of_mem (f z.1) hz
  · have hx2 : 2 ≤ ‖q.2‖ := by
      simpa only [mem_ball, dist_zero_right, not_lt] using hx
    have heq : e.symm.conjugateMap (f q.1) q.2 = q.2 :=
      e.symm.conjugateMap_of_notMem (f q.1) hx
    have hopen : IsOpen {z : P × E | 1 < ‖z.2‖} :=
      isOpen_lt continuous_const continuous_snd.norm
    have hnear : ∀ᶠ z : P × E in 𝓝 q, 1 < ‖z.2‖ := hopen.mem_nhds (by
      change 1 < ‖q.2‖
      linarith)
    have hb : Tendsto (fun z : P × E => 2 * C * max 0 (2 - ‖z.2‖))
        (𝓝 q) (𝓝 0) := by
      have hc : Continuous (fun z : P × E => 2 * C * max 0 (2 - ‖z.2‖)) :=
        continuous_const.mul (continuous_const.max
          (continuous_const.sub continuous_snd.norm))
      simpa only [ContinuousAt, max_eq_left (by linarith : 2 - ‖q.2‖ ≤ 0),
        mul_zero] using hc.continuousAt (x := q)
    have hz : Tendsto (fun z : P × E => e.symm.conjugateMap (f z.1) z.2 - z.2)
        (𝓝 q) (𝓝 0) := by
      apply squeeze_zero_norm' _ hb
      filter_upwards [hnear] with z hz
      by_cases hz2 : z.2 ∈ ball (0 : E) 2
      · rw [e.symm.conjugateMap_of_mem (f z.1) hz2]
        exact (norm_radialCompression_conjugate_sub_le (hbound z.1) hz2 hz).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      · rw [e.symm.conjugateMap_of_notMem (f z.1) hz2, sub_self, norm_zero]
        positivity
    have hh := hz.add (continuous_snd.continuousAt (x := q))
    change Tendsto (fun z : P × E => e.symm.conjugateMap (f z.1) z.2) (𝓝 q)
      (𝓝 (e.symm.conjugateMap (f q.1) q.2))
    rw [heq]
    simpa only [sub_add_cancel, zero_add] using hh

end OpenPartialHomeomorph

namespace Homeomorph

open OpenPartialHomeomorph (radialCompression)

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward joint continuity for the actual existing compactification. -/
theorem continuous_parametric_radialCompactification
    (f : P → E ≃ₜ E) (hf : Continuous (fun q : P × E => f q.1 q.2))
    {C : ℝ} (hbound : ∀ p x, ‖f p x - x‖ ≤ C) :
    Continuous (fun q : P × E => (f q.1).radialCompactification (hbound q.1) q.2) := by
  exact OpenPartialHomeomorph.continuous_parametric_radialCompression_conjugateMap
    hf hbound

/-- The same global displacement bound also controls the inverses, so their actual
compactifications are jointly continuous with no additional inverse bound. -/
theorem continuous_parametric_radialCompactification_symm
    (f : P → E ≃ₜ E) (hfi : Continuous (fun q : P × E => (f q.1).symm q.2))
    {C : ℝ} (hbound : ∀ p x, ‖f p x - x‖ ≤ C) :
    Continuous (fun q : P × E =>
      ((f q.1).radialCompactification (hbound q.1)).symm q.2) := by
  have hi : ∀ p x, ‖(f p).symm x - x‖ ≤ C := by
    intro p x
    simpa only [(f p).apply_symm_apply, norm_sub_rev] using hbound p ((f p).symm x)
  simpa only [radialCompactification_symm_apply] using
    OpenPartialHomeomorph.continuous_parametric_radialCompression_conjugateMap hfi hi

/-- Compactification preserves the identity homeomorphism for every valid bound. -/
theorem radialCompactification_eq_refl_of_eq_refl
    (f : E ≃ₜ E) {C : ℝ} (hbound : ∀ x, ‖f x - x‖ ≤ C)
    (hf : f = Homeomorph.refl E) : f.radialCompactification hbound = Homeomorph.refl E := by
  ext x
  rw [radialCompactification_apply]
  by_cases hx : x ∈ ball (0 : E) 2
  · rw [radialCompression.symm.conjugateMap_of_mem f hx,
      OpenPartialHomeomorph.symm_symm, hf, refl_apply, id_eq,
      (radialCompression (E := E)).right_inv hx]
    rfl
  · exact radialCompression.symm.conjugateMap_of_notMem f hx

/-- All properties refer to the same existing `radialCompactification`. In particular,
there is no separately selected extension and both norm hypotheses are retained. -/
theorem parametric_radialCompactification_spec
    (f : P → E ≃ₜ E) (hf : Continuous (fun q : P × E => f q.1 q.2))
    (hfi : Continuous (fun q : P × E => (f q.1).symm q.2))
    {C : ℝ} (hbound : ∀ p x, ‖f p x - x‖ ≤ C) :
    Continuous (fun q : P × E => (f q.1).radialCompactification (hbound q.1) q.2) ∧
    Continuous (fun q : P × E =>
      ((f q.1).radialCompactification (hbound q.1)).symm q.2) ∧
    (∀ p, f p = Homeomorph.refl E →
      (f p).radialCompactification (hbound p) = Homeomorph.refl E) ∧
    (∀ p, EqOn ((f p).radialCompactification (hbound p)) id (ball 0 2)ᶜ ∧
      EqOn ((f p).radialCompactification (hbound p)).symm id (ball 0 2)ᶜ) ∧
    (∀ p x, ‖x‖ ≤ 1 → ‖f p x‖ ≤ 1 →
      (f p).radialCompactification (hbound p) x = f p x) := by
  exact ⟨continuous_parametric_radialCompactification f hf hbound,
    continuous_parametric_radialCompactification_symm f hfi hbound,
    fun p hp => radialCompactification_eq_refl_of_eq_refl (f p) (hbound p) hp,
    fun p => (f p).radialCompactification_eqOn_compl (hbound p),
    fun p _ hx hfx => (f p).radialCompactification_apply_of_norm_le (hbound p) hx hfx⟩

/-- Fixed conjugation by an actual scalar rescaling preserves joint continuity. -/
theorem continuous_parametric_rescale_const
    (f : P → E ≃ₜ E) (hf : Continuous (fun q : P × E => f q.1 q.2)) (t : ℝ) :
    Continuous (fun q : P × E => (f q.1).rescale t q.2) := by
  by_cases ht : t = 0
  · simpa only [ht, rescale_zero, refl_apply, id_eq] using
      (continuous_snd : Continuous (fun q : P × E => q.2))
  · simp only [rescale_apply_of_ne_zero _ ht]
    exact continuous_const.smul (hf.comp
      (continuous_fst.prodMk (continuous_const.smul continuous_snd)))

set_option maxHeartbeats 800000 in
/-- The scale-`3/2` consumer uses the actual existing `rescale` twice, with the actual
`radialCompactification` between them. The inner `2/3` rescaling is necessary for
agreement with the original `f`, rather than a rescaled copy of it. -/
theorem parametric_radialCompactification_scale_three_halves_spec
    (f : P → E ≃ₜ E) (hf : Continuous (fun q : P × E => f q.1 q.2))
    (hfi : Continuous (fun q : P × E => (f q.1).symm q.2))
    {C : ℝ} (hbound : ∀ p x, ‖f p x - x‖ ≤ C) :
    let g := fun p => (f p).rescale (2 / 3 : ℝ)
    let hb : ∀ p x, ‖g p x - x‖ ≤ |(2 / 3 : ℝ)| * C :=
      fun p x => (f p).norm_rescale_sub_le (hbound p) (2 / 3) x
    let G := fun p => ((g p).radialCompactification (hb p)).rescale (3 / 2 : ℝ)
    Continuous (fun q : P × E => G q.1 q.2) ∧
    Continuous (fun q : P × E => (G q.1).symm q.2) ∧
    (∀ p, f p = Homeomorph.refl E → G p = Homeomorph.refl E) ∧
    (∀ p, EqOn (G p) id (ball 0 3)ᶜ ∧ EqOn (G p).symm id (ball 0 3)ᶜ) ∧
    (∀ p x, ‖x‖ ≤ 3 / 2 → ‖f p x‖ ≤ 3 / 2 → G p x = f p x) := by
  intro g hb G
  have hg : Continuous (fun q : P × E => g q.1 q.2) :=
    continuous_parametric_rescale_const f hf _
  have hgi : Continuous (fun q : P × E => (g q.1).symm q.2) := by
    simpa only [g, rescale_symm] using
      continuous_parametric_rescale_const (fun p => (f p).symm) hfi (2 / 3)
  have hK := continuous_parametric_radialCompactification g hg hb
  have hKi := continuous_parametric_radialCompactification_symm g hgi hb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_parametric_rescale_const
      (fun p => (g p).radialCompactification (hb p)) hK (3 / 2)
  · simpa only [G, rescale_symm] using
      continuous_parametric_rescale_const
        (fun p => ((g p).radialCompactification (hb p)).symm) hKi (3 / 2)
  · intro p hp
    have hgp : g p = Homeomorph.refl E := by
      ext x
      simp only [g, hp, rescale_apply_of_ne_zero _ (by norm_num : (2 / 3 : ℝ) ≠ 0),
        refl_apply, id_eq, smul_inv_smul₀ (by norm_num : (2 / 3 : ℝ) ≠ 0)]
    have hkp := radialCompactification_eq_refl_of_eq_refl (g p) (hb p) hgp
    ext x
    simp only [G, hkp, rescale_apply_of_ne_zero _ (by norm_num : (3 / 2 : ℝ) ≠ 0),
      refl_apply, id_eq, smul_inv_smul₀ (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · intro p
    have hfix : ∀ x, 2 ≤ ‖x‖ → (g p).radialCompactification (hb p) x = x := by
      intro x hx
      exact ((g p).radialCompactification_eqOn_compl (hb p)).1 (by
        simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hx)
    have hG : ∀ x, x ∈ (ball (0 : E) 3)ᶜ → G p x = x := by
      intro x hx
      apply rescale_eq_self_of_le_norm _ hfix
      have hx3 : 3 ≤ ‖x‖ := by
        simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hx
      norm_num
      exact hx3
    refine ⟨hG, ?_⟩
    intro x hx
    exact (G p).injective (((G p).apply_symm_apply x).trans (hG x hx).symm)
  · intro p x hx hfx
    have hn (y : E) (hy : ‖y‖ ≤ 3 / 2) : ‖(2 / 3 : ℝ) • y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
      linarith
    have hgx : g p ((2 / 3 : ℝ) • x) = (2 / 3 : ℝ) • f p x := by
      simp only [g, rescale_apply_of_ne_zero _ (by norm_num : (2 / 3 : ℝ) ≠ 0),
        inv_smul_smul₀ (by norm_num : (2 / 3 : ℝ) ≠ 0)]
    have hkx := (g p).radialCompactification_apply_of_norm_le (hb p) (hn x hx)
      (by rw [hgx]; exact hn (f p x) hfx)
    change ((g p).radialCompactification (hb p)).rescale (3 / 2 : ℝ) x = f p x
    rw [rescale_apply_of_ne_zero _ (by norm_num : (3 / 2 : ℝ) ≠ 0),
      show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num, hkx, hgx, smul_smul]
    norm_num

/-- In the native sup-norm four-dimensional model, the open norm-three ball is
exactly the coordinatewise open cube required by the Edwards–Kirby consumer. -/
theorem ball_three_eq_openCube_four :
    ball (0 : Fin 4 → ℝ) 3 = {x | ∀ i, |x i| < 3} := by
  ext x
  simp only [mem_ball, dist_zero_right, mem_setOf_eq]
  simpa only [Real.norm_eq_abs] using
    (pi_norm_lt_iff (x := x) (by norm_num : (0 : ℝ) < 3))

/-- The concrete four-dimensional consumer, with the actual open cube and both
source/image norm hypotheses. No new family of extensions is an input. -/
theorem parametric_radialCompactification_scale_three_halves_E4
    (f : P → (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ))
    (hf : Continuous (fun q : P × (Fin 4 → ℝ) => f q.1 q.2))
    (hfi : Continuous (fun q : P × (Fin 4 → ℝ) => (f q.1).symm q.2))
    {C : ℝ} (hbound : ∀ p x, ‖f p x - x‖ ≤ C) :
    let g := fun p => (f p).rescale (2 / 3 : ℝ)
    let hb : ∀ p x, ‖g p x - x‖ ≤ |(2 / 3 : ℝ)| * C :=
      fun p x => (f p).norm_rescale_sub_le (hbound p) (2 / 3) x
    let G := fun p => ((g p).radialCompactification (hb p)).rescale (3 / 2 : ℝ)
    Continuous (fun q : P × (Fin 4 → ℝ) => G q.1 q.2) ∧
    Continuous (fun q : P × (Fin 4 → ℝ) => (G q.1).symm q.2) ∧
    (∀ p, f p = Homeomorph.refl (Fin 4 → ℝ) → G p = Homeomorph.refl (Fin 4 → ℝ)) ∧
    (∀ p, EqOn (G p) id {x | ∀ i, |x i| < 3}ᶜ ∧
      EqOn (G p).symm id {x | ∀ i, |x i| < 3}ᶜ) ∧
    (∀ p x, ‖x‖ ≤ 3 / 2 → ‖f p x‖ ≤ 3 / 2 → G p x = f p x) := by
  simpa only [ball_three_eq_openCube_four] using
    parametric_radialCompactification_scale_three_halves_spec f hf hfi hbound

end Homeomorph
