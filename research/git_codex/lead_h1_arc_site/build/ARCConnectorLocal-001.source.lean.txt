import ARCConnectorAvoidance
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
noncomputable section
open Set Function Metric
open scoped ContDiff ENNReal
namespace ARC
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The forbidden tangential offsets have dimension at most one. Thus arbitrarily
small offsets avoid every intersection where the connector cutoff is nonzero. -/
theorem connector_middle_avoidance_on (hdim : 2 ≤ Module.finrank ℝ V)
    {Γ : ℝ → V × ℝ} {χ : ℝ → ℝ} {T : Set ℝ} (hΓ : ContDiffOn ℝ ∞ Γ T)
    (hχ : ContDiff ℝ ∞ χ) {r : ℝ} (hr : 0 < r) :
    ∃ v ∈ ball (0:V) r, ∀ t ∈ T, ∀ s : ℝ, χ s ≠ 0 → Γ t ≠ (χ s • v,s) := by
  let θ : ℝ → ℝ := fun t => χ (Γ t).2
  let S : Set ℝ := {t | t ∈ T ∧ θ t ≠ 0}
  let f : ℝ → V := fun t => (θ t)⁻¹ • (Γ t).1
  have hθ : DifferentiableOn ℝ θ T :=
    (hχ.differentiable (by simp)).comp_differentiableOn (hΓ.differentiableOn (by simp)).snd
  have hf : DifferentiableOn ℝ f S :=
    ((hθ.mono (fun _ hx => hx.1)).inv (fun _ hx => hx.2)).smul
      ((hΓ.differentiableOn (by simp)).fst.mono (fun _ hx => hx.1))
  have hd : dimH S < (Module.finrank ℝ V : ℝ≥0∞) := by
    apply (dimH_mono (subset_univ S)).trans_lt
    rw [Real.dimH_univ_eq_finrank ℝ]
    exact_mod_cast (show Module.finrank ℝ ℝ < Module.finrank ℝ V by simpa using (show 1 < Module.finrank ℝ V by omega))
  have hdense := hf.dense_compl_image_of_dimH_lt_finrank hd
  obtain ⟨v,hv,hvn⟩ := hdense.inter_open_nonempty (ball (0:V) r) isOpen_ball
    ⟨0,mem_ball_self hr⟩
  refine ⟨v,hv,?_⟩
  intro t ht s hs heq
  apply hvn
  refine ⟨t,?_,?_⟩
  · refine ⟨ht,?_⟩
    change χ (Γ t).2 ≠ 0
    simpa only [heq] using hs
  · change (χ (Γ t).2)⁻¹ • (Γ t).1 = v
    rw [heq]
    simp only [smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- Compactness separates an endpoint from any earlier closed curve piece,
without requiring a global metric on the manifold. -/
theorem compact_avoids_axis {M : Type*} [TopologicalSpace M] [T2Space M]
    {K : Set M} (hK : IsCompact K) {a : ℝ → M} (ha : ContinuousAt a 0)
    (ha0 : a 0 ∉ K) : ∃ κ : ℝ, 0 < κ ∧ ∀ s ∈ Icc (0:ℝ) κ, a s ∉ K := by
  have hnear := ha.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds ha0)
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r/2,half_pos hr,?_⟩
  intro s hs
  apply hrsub
  change dist s 0 < r
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
  exact hs.2.trans_lt (half_lt_self hr)

/-- A nonnegative smooth cutoff with exactly the desired open middle support. -/
theorem connector_cutoff (a b : ℝ) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) ∧ (∀ s ∈ Ioo a b, 0 < χ s) ∧
    ∀ s, s ∉ Ioo a b → χ s = 0 := by
  obtain ⟨χ,hsupp,hs,hrange⟩ := IsOpen.exists_contDiff_support_eq (n := ⊤) (isOpen_Ioo : IsOpen (Ioo a b))
  refine ⟨χ,hs,?_,?_,?_⟩
  · intro s
    exact hrange ⟨s,rfl⟩
  · intro s hss
    have hn : χ s ≠ 0 := by rw [← Function.mem_support,hsupp]; exact hss
    exact lt_of_le_of_ne (hrange ⟨s,rfl⟩).1 hn.symm
  · intro s hss
    by_contra hn
    exact hss (hsupp ▸ hn)
end ARC
