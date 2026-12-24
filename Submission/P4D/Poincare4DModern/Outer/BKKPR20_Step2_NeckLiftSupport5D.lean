import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckLiftEndpoint5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact support exclusion for the lifted belt isotopy. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

lemma step2_beltPoint_mem_range
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (g : AnnularCInfFramedSphere M ∅) {c : ℝ} (hc : 0 < c) (hc4 : 4*c ≤ 1)
    (x : Euc4) (hx : x ∈ beltAnnDom) :
    step2_beltPoint g c x ∈ Set.range g.framing := by
  let Y : Euc 3 := WithLp.toLp 2 ![x 0,x 1,x 2]
  have hYsq : ‖Y‖^2 = x 0^2+x 1^2+x 2^2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Y, Real.norm_eq_abs, sq_abs]
  have hp : 0 < ‖Y‖ := by nlinarith [hx.1, norm_nonneg Y]
  have hlt : ‖Y‖ < 2 := by nlinarith [hx.2.1, norm_nonneg Y]
  let u : Euc 2 := WithLp.toLp 2 ![Real.cos (x 3),Real.sin (x 3)]
  have hu : ‖u‖ = 1 := by
    have hs : ‖u‖^2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [u,Real.norm_eq_abs,sq_abs,Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg u]
  let θ : SphereS2 := ⟨‖Y‖⁻¹ • Y, by
    change _ ∈ Metric.sphere _ _
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,
      inv_mul_cancel₀ hp.ne']⟩
  let v : ClosedD2 := ⟨(2*c*‖Y‖) • u, by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hu,mul_one]
    have ht := mul_le_mul_of_nonneg_left hlt.le (show 0 ≤ 2*c by positivity)
    linarith⟩
  exact ⟨(θ,v),(g.extMap_eq θ v).symm⟩

/-- The lifted belt chart does not meet a point outside the active middle
region and the fixed source handle, hence the entire lifted isotopy fixes
that point at every time. -/
lemma step2_neckLift_fix_outside
    {W_hi M M₁ κ : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M M₁ κ) (a b : κ)
    (φ : beltEucDom → UpperHalfPeeledSlice H {a})
    (hφ : Topology.IsOpenEmbedding φ)
    (f : Euc4 → M) {U : Set M}
    (hann : ∀ (z : beltEucDom) (hz : z.1 ∈ beltAnnDom), (φ z).1 = H.hi.botEmb (f z.1))
    (hF : ∀ x ∈ beltAnnDom, f x ∈ U)
    (hlow : ∀ z : beltEucDom, z.1 0^2+z.1 1^2+z.1 2^2 ≤ (1/4 : ℝ) →
      (φ z).1 ∈ H.hi.H3 b)
    (A : SmoothAmbientIsotopy4D beltEucDom)
    (z : UpperHalfPeeledSlice H {a})
    (hNoBot : ∀ m ∈ U, H.hi.botEmb m ≠ z.1) (hNoH3 : z.1 ∉ H.hi.H3 b) :
    ∀ t : unitInterval,
      (extendIsotopyOfOpenEmbEuc4 isOpen_beltEucDom Subset.rfl φ hφ A.toAmbient).homeo t z = z := by
  intro t
  apply extendIsotopyOfOpenEmbEuc4_apply_outside
  rintro ⟨x, _, heq⟩
  have he : (φ x).1 = z.1 := congrArg Subtype.val heq
  by_cases hgt : (1/4 : ℝ) < x.1 0^2+x.1 1^2+x.1 2^2
  · have hAnn := step2_beltAnn_of_radial x hgt
    exact hNoBot (f x.1) (hF x.1 hAnn) ((hann x hAnn).symm.trans he)
  · exact hNoH3 (he ▸ hlow x (le_of_not_gt hgt))

#print axioms step2_beltPoint_mem_range
#print axioms step2_neckLift_fix_outside
end Poincare4DModern.Outer
