import ARCJoinedTips
import ARCEnd
import ARCEndParam
noncomputable section
set_option autoImplicit false
open Set Function Topology Metric Filter
open scoped ContDiff RealInnerProductSpace
namespace ARC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [Nontrivial E] [FiniteDimensional ℝ E]

/-- Compare two regular Euclidean germs at their common endpoint by a
single ambient diffeomorphism supported in the given ball. The parameter
is the original real parameter on both sides. -/
theorem supported_match_endpoint_germs (hdim : 2 ≤ Module.finrank ℝ E)
    {f g : ℝ → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfD : deriv f 1 ≠ 0) (hgD : deriv g 1 ≠ 0)
    (q p : E) (hfq : f 1 = q) (hgq : g 1 = q) (hqp : q ≠ p)
    {r : ℝ} (hr : 0 < r) :
    ∃ φ : E ≃ₜ E, ContDiff ℝ ∞ (φ : E → E) ∧ ContDiff ℝ ∞ (φ.symm : E → E) ∧
      φ q = q ∧ (∀ z, z ∉ ball q r → φ z = z) ∧
      (∀ᶠ t in 𝓝 (1:ℝ), φ (f t) = g t) := by
  let w := deriv g 1
  obtain ⟨v,hvq,hvD⟩ := terminal_tangent_move hdim (O := ball q r) isOpen_ball p q
    (deriv f 1) w (mem_ball_self hr) hqp hfD hgD
  let f' : ℝ → E := v.homeo ∘ f
  have hf' : ContDiff ℝ ∞ f' := v.smooth.comp hf
  have hf'q : f' 1 = q := by
    change v.homeo (f 1) = q
    rw [hfq,hvq]
  have hf'D : deriv f' 1 = w := by
    have hh := ((v.smooth.differentiable (by simp)) (f 1)).hasFDerivAt.comp_hasDerivAt 1
      ((hf.differentiable (by simp)) 1).hasDerivAt
    exact hh.deriv.trans (hfq.symm ▸ hvD)
  let ℓ : E →L[ℝ] ℝ := (‖w‖ ^ 2)⁻¹ • innerSL ℝ w
  have hw : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hgD)
  have hℓ : ℓ w = 1 := by
    change (‖w‖ ^ 2)⁻¹ * inner ℝ w w = 1
    rw [real_inner_self_eq_norm_sq,inv_mul_cancel₀ hw]
  obtain ⟨a,ra,hra,ha,hai,haq,haoff,haNear⟩ :=
    endpoint_parameter_straightening hf' hf'q hf'D ℓ hℓ hr
  obtain ⟨b,rb,hrb,hb,hbi,hbq,hboff,hbNear⟩ :=
    endpoint_parameter_straightening hg hgq (show deriv g 1 = w from rfl) ℓ hℓ hr
  let φ := (v.homeo.trans a).trans b.symm
  refine ⟨φ,hbi.comp (ha.comp v.smooth),v.smooth_symm.comp (hai.comp hb),?_,?_,?_⟩
  · change b.symm (a (v.homeo q)) = q
    rw [hvq,haq]
    exact b.injective ((b.apply_symm_apply q).trans hbq.symm)
  · intro z hz
    change b.symm (a (v.homeo z)) = z
    rw [v.outside z hz,haoff z hz]
    exact ARC.symm_fixed_outside b hboff z hz
  · filter_upwards [ball_mem_nhds (1:ℝ) hra,ball_mem_nhds (1:ℝ) hrb] with t ht ht'
    have he : a (f' t) = b (g t) := (haNear t ht).trans (hbNear t ht').symm
    change b.symm (a (f' t)) = g t
    rw [he,b.symm_apply_apply]
end ARC
