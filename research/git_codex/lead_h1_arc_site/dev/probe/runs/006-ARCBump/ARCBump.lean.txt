import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Set Function Metric
open scoped ContDiff
set_option linter.unusedSectionVars false
namespace ARC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Nontrivial E]

/-- A perturbation of the identity by a strict contraction is globally bijective. -/
theorem perturbation_bijective {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) (hK : K < 1) :
    Bijective (fun x => x + f x) := by
  have ha : ApproximatesLinearOn (fun x => x + f x)
      (ContinuousLinearMap.id ℝ E) univ K := by
    intro x hx y hy
    change ‖x + f x - (y + f y) - (x - y)‖ ≤ (K : ℝ) * ‖x - y‖
    have heq : x + f x - (y + f y) - (x - y) = f x - f y := by abel
    rw [heq]
    exact hf.norm_sub_le x y
  have hb : Subsingleton E ∨ K <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    right
    simpa using hK
  refine ⟨?_, ha.surjective hb⟩
  exact (isometry_id.antilipschitzWith.add_lipschitzWith hf (by simpa using hK)).injective

/-- The global inverse is continuous, with an explicit anti-Lipschitz bound. -/
def perturbationHomeomorph {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) (hK : K < 1) : E ≃ₜ E :=
  let e := Equiv.ofBijective (fun x => x + f x) (perturbation_bijective hf hK)
  { e with
    continuous_toFun := continuous_id.add hf.continuous
    continuous_invFun :=
      ((isometry_id.antilipschitzWith.add_lipschitzWith hf (by simpa using hK)).to_rightInverse
        e.apply_symm_apply).continuous }

/-- The derivative of a smooth strict contraction perturbation is a linear equivalence. -/
theorem perturbation_derivative_unit {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) (hK : K < 1) (x : E) :
    IsUnit (ContinuousLinearMap.id ℝ E + fderiv ℝ f x) := by
  have hn : ‖-(fderiv ℝ f x)‖ < 1 := by
    rw [norm_neg]
    exact (norm_fderiv_le_of_lipschitz ℝ hf).trans_lt (by exact_mod_cast hK)
  simpa only [sub_neg_eq_add, ContinuousLinearMap.one_def] using isUnit_one_sub_of_norm_lt_one hn

/-- Both directions of the small smooth perturbation are smooth. -/
theorem perturbation_smooth {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) (hK : K < 1) (hs : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (perturbationHomeomorph hf hK : E → E) ∧
    ContDiff ℝ ∞ ((perturbationHomeomorph hf hK).symm : E → E) := by
  have hforward : ContDiff ℝ ∞ (fun x => x + f x) := contDiff_id.add hs
  refine ⟨hforward, ?_⟩
  let L : E → E ≃L[ℝ] E := fun x =>
    ContinuousLinearEquiv.ofUnit (perturbation_derivative_unit hf hK x).unit
  apply (perturbationHomeomorph hf hK).contDiff_symm (f₀' := L) _ hforward
  intro x
  have h := (hasFDerivAt_id x).add (hs.differentiable (by simp)).differentiableAt.hasFDerivAt
  have heq : (L x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + fderiv ℝ f x :=
    (perturbation_derivative_unit hf hK x).unit_spec
  rw [heq]
  exact h

/-- The scalar bump times a fixed displacement has the expected Lipschitz bound. -/
theorem lipschitz_bump_displacement {ψ : E → ℝ} {L : NNReal}
    (hψ : LipschitzWith L ψ) (d : E) :
    LipschitzWith (L * ‖d‖₊) (fun z => ψ z • d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, NNReal.coe_mul,
    coe_nnnorm]
  calc
    |ψ x - ψ y| * ‖d‖ ≤ ((L : ℝ) * ‖x - y‖) * ‖d‖ :=
      mul_le_mul_of_nonneg_right (hψ.norm_sub_le x y) (norm_nonneg _)
    _ = ((L : ℝ) * ‖d‖) * ‖x - y‖ := by ring

/-- Verified bump step: small displacements give global smooth ambient diffeomorphisms.
The function equals the identity wherever the bump vanishes, and sends the centre to its
prescribed target. The ball support and a neighbourhood where ψ = 1 are supplied below. -/
theorem bump_diffeomorphism {ψ : E → ℝ} {L : NNReal} (hψ : LipschitzWith L ψ)
    (hs : ContDiff ℝ ∞ ψ) (x y : E) (hc : ψ x = 1)
    (hsmall : L * ‖y - x‖₊ < 1) :
    ∃ φ : E ≃ₜ E, ContDiff ℝ ∞ (φ : E → E) ∧
      ContDiff ℝ ∞ (φ.symm : E → E) ∧ φ x = y ∧
      (∀ z, φ z = z + ψ z • (y - x)) ∧
      (∀ z, ψ z = 0 → φ z = z) := by
  let hf := lipschitz_bump_displacement hψ (y - x)
  refine ⟨perturbationHomeomorph hf hsmall,
    (perturbation_smooth hf hsmall (hs.smul contDiff_const)).1,
    (perturbation_smooth hf hsmall (hs.smul contDiff_const)).2, ?_,
    fun z => rfl, ?_⟩
  · change x + ψ x • (y - x) = y
    rw [hc, one_smul]
    abel
  · intro z hz
    change z + ψ z • (y - x) = z
    simp [hz]

/-- A quantitative neighbourhood of the centre can be moved by smooth ambient
maps supported in an arbitrarily prescribed ball. No dimension bound is needed. -/
theorem local_move [FiniteDimensional ℝ E] (x : E) (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ball x δ, ∃ φ : E ≃ₜ E,
      ContDiff ℝ ∞ (φ : E → E) ∧ ContDiff ℝ ∞ (φ.symm : E → E) ∧
      φ x = y ∧ (∀ z, z ∉ ball x r → φ z = z) ∧
      (∀ z ∈ ball x (r / 2), φ z = z + (y - x)) := by
  let ψ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ψ.hasCompactSupport
    (ψ.contDiff : ContDiff ℝ ∞ (ψ : E → ℝ)) (by simp)
  have hLp : 0 < (L : ℝ) + 1 := by positivity
  refine ⟨1 / ((L : ℝ) + 1), by positivity, ?_⟩
  intro y hy
  have hy' : ‖y - x‖ < 1 / ((L : ℝ) + 1) := by
    simpa only [mem_ball, dist_eq_norm] using hy
  have hsmall : L * ‖y - x‖₊ < 1 := by
    change (L : ℝ) * ‖y - x‖ < 1
    calc
      (L : ℝ) * ‖y - x‖ ≤ ((L : ℝ) + 1) * ‖y - x‖ := by
        gcongr; linarith
      _ < ((L : ℝ) + 1) * (1 / ((L : ℝ) + 1)) := mul_lt_mul_of_pos_left hy' hLp
      _ = 1 := by field_simp
  obtain ⟨φ, hf, hi, hxy, hform, hzero⟩ := bump_diffeomorphism hL ψ.contDiff x y
    (ψ.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le)) hsmall
  refine ⟨φ, hf, hi, hxy, ?_, ?_⟩
  · intro z hz
    exact hzero z (ψ.zero_of_le_dist (not_lt.mp hz))
  · intro z hz
    rw [hform, ψ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
end ARC

