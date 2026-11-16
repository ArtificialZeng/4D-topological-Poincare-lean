import ARCFinal
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
noncomputable section
open Set Function Metric
open scoped ContDiff ENNReal
namespace ARC
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The forbidden tangential offsets have dimension at most one. Thus arbitrarily
small offsets avoid every intersection where the connector cutoff is nonzero. -/
theorem connector_middle_avoidance (hdim : 2 ≤ Module.finrank ℝ V)
    {Γ : ℝ → V × ℝ} {χ : ℝ → ℝ} (hΓ : ContDiff ℝ ∞ Γ)
    (hχ : ContDiff ℝ ∞ χ) {r : ℝ} (hr : 0 < r) :
    ∃ v ∈ ball (0:V) r, ∀ t s : ℝ, χ s ≠ 0 → Γ t ≠ (χ s • v,s) := by
  let θ : ℝ → ℝ := fun t => χ (Γ t).2
  let S : Set ℝ := {t | θ t ≠ 0}
  let f : ℝ → V := fun t => (θ t)⁻¹ • (Γ t).1
  have hθ : Differentiable ℝ θ :=
    (hχ.differentiable (by simp)).comp (hΓ.differentiable (by simp)).snd
  have hf : DifferentiableOn ℝ f S :=
    (hθ.differentiableOn.inv (fun _ hx => hx)).smul
      (hΓ.differentiable (by simp)).fst.differentiableOn
  have hd : dimH S < (Module.finrank ℝ V : ℝ≥0∞) := by
    apply (dimH_mono (subset_univ S)).trans_lt
    rw [Real.dimH_univ_eq_finrank ℝ]
    exact_mod_cast (show Module.finrank ℝ ℝ < Module.finrank ℝ V by simpa using (show 1 < Module.finrank ℝ V by omega))
  have hdense := hf.dense_compl_image_of_dimH_lt_finrank hd
  obtain ⟨v,hv,hvn⟩ := hdense.inter_open_nonempty (ball (0:V) r) isOpen_ball
    ⟨0,mem_ball_self hr⟩
  refine ⟨v,hv,?_⟩
  intro t s hs heq
  apply hvn
  refine ⟨t,?_,?_⟩
  · change χ (Γ t).2 ≠ 0
    simpa only [heq] using hs
  · change (χ (Γ t).2)⁻¹ • (Γ t).1 = v
    rw [heq]
    simp only [smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- Every offset connector is smooth, embedded and immersed, independently of χ. -/
theorem connector_regular {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (v : V) :
    ContDiff ℝ ∞ (fun s => (χ s • v,s)) ∧
    Injective (fun s => (χ s • v,s)) ∧
    (∀ s, deriv (fun s => (χ s • v,s)) s ≠ 0) := by
  refine ⟨(hχ.smul contDiff_const).prodMk contDiff_id, ?_, ?_⟩
  · intro s t h
    exact congrArg Prod.snd h
  · intro s hz
    have hd : HasDerivAt (fun s => (χ s • v,s)) (deriv χ s • v,1) s :=
      (((hχ.differentiable (by simp)) s).hasDerivAt.smul_const v).prodMk (hasDerivAt_id s)

    rw [hd.deriv] at hz
    have hh := congrArg Prod.snd hz
    exact one_ne_zero hh
end ARC
