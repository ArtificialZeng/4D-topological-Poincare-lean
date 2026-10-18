import SimultaneousWhitneyPosition

/-! Uniform C0/C1 control for two actual compactly supported cutoffs.
Only the two translation parameters are constrained by the resulting single
norm bound. The original immersion is retained on its entire working set,
including both cutoff transition regions. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CoreReembedding.DoubleCutoffPerturbation
open Set Filter Metric Topology
open WhitneyGeneralPosition
open scoped ContDiff

/-- The literal two-cutoff perturbation, with independent actual vectors. -/
def doublePerturb (δ : ℂ → Ambient) (ρ₀ ρ₁ : ℂ → ℝ)
    (v₀ v₁ : Ambient) (z : ℂ) : Ambient :=
  δ z - ρ₀ z • v₀ - ρ₁ z • v₁

theorem contDiff_doublePerturb {δ : ℂ → Ambient} {ρ₀ ρ₁ : ℂ → ℝ}
    (hδ : ContDiff ℝ ∞ δ) (hρ₀ : ContDiff ℝ ∞ ρ₀)
    (hρ₁ : ContDiff ℝ ∞ ρ₁) (v₀ v₁ : Ambient) :
    ContDiff ℝ ∞ (doublePerturb δ ρ₀ ρ₁ v₀ v₁) :=
  (hδ.sub (hρ₀.smul contDiff_const)).sub (hρ₁.smul contDiff_const)

/-- Joint parameter/source smoothness for later actual parameter selection. -/
theorem contDiff_doublePerturb_family {δ : ℂ → Ambient} {ρ₀ ρ₁ : ℂ → ℝ}
    (hδ : ContDiff ℝ ∞ δ) (hρ₀ : ContDiff ℝ ∞ ρ₀)
    (hρ₁ : ContDiff ℝ ∞ ρ₁) :
    ContDiff ℝ ∞ (fun p : (Ambient × Ambient) × ℂ =>
      doublePerturb δ ρ₀ ρ₁ p.1.1 p.1.2 p.2) :=
  ((hδ.comp contDiff_snd).sub
    ((hρ₀.comp contDiff_snd).smul contDiff_fst.fst)).sub
      ((hρ₁.comp contDiff_snd).smul contDiff_fst.snd)

theorem fderiv_doublePerturb {δ : ℂ → Ambient} {ρ₀ ρ₁ : ℂ → ℝ}
    (hδ : ContDiff ℝ ∞ δ) (hρ₀ : ContDiff ℝ ∞ ρ₀)
    (hρ₁ : ContDiff ℝ ∞ ρ₁) (v₀ v₁ : Ambient) (z : ℂ) :
    fderiv ℝ (doublePerturb δ ρ₀ ρ₁ v₀ v₁) z =
      fderiv ℝ δ z - (fderiv ℝ ρ₀ z).smulRight v₀ -
        (fderiv ℝ ρ₁ z).smulRight v₁ :=
  (((hδ.differentiable (by simp) z).hasFDerivAt.sub
    ((hρ₀.differentiable (by simp) z).hasFDerivAt.smul_const v₀)).sub
      ((hρ₁.differentiable (by simp) z).hasFDerivAt.smul_const v₁)).fderiv

/-- The entire old map germ is fixed away from both topological supports. -/
theorem doublePerturb_eventuallyEq (δ : ℂ → Ambient) (ρ₀ ρ₁ : ℂ → ℝ)
    (v₀ v₁ : Ambient) {z : ℂ} (hz : z ∉ tsupport ρ₀ ∪ tsupport ρ₁) :
    doublePerturb δ ρ₀ ρ₁ v₀ v₁ =ᶠ[𝓝 z] δ := by
  have hclosed : IsClosed (tsupport ρ₀ ∪ tsupport ρ₁) :=
    (isClosed_tsupport ρ₀).union (isClosed_tsupport ρ₁)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hz] with w hw
  have hw₀ : w ∉ tsupport ρ₀ := fun h => hw (Or.inl h)
  have hw₁ : w ∉ tsupport ρ₁ := fun h => hw (Or.inr h)
  simp only [doublePerturb, image_eq_zero_of_notMem_tsupport hw₀,
    image_eq_zero_of_notMem_tsupport hw₁, zero_smul, sub_zero]

theorem norm_doublePerturb_sub_le (δ : ℂ → Ambient) (ρ₀ ρ₁ : ℂ → ℝ)
    (hbound₀ : ∀ z, 0 ≤ ρ₀ z ∧ ρ₀ z ≤ 1)
    (hbound₁ : ∀ z, 0 ≤ ρ₁ z ∧ ρ₁ z ≤ 1)
    (v : Ambient × Ambient) (z : ℂ) :
    ‖doublePerturb δ ρ₀ ρ₁ v.1 v.2 z - δ z‖ ≤ 2 * ‖v‖ := by
  have he : doublePerturb δ ρ₀ ρ₁ v.1 v.2 z - δ z =
      -(ρ₀ z • v.1 + ρ₁ z • v.2) := by
    dsimp only [doublePerturb]
    abel
  rw [he, norm_neg]
  calc
    ‖ρ₀ z • v.1 + ρ₁ z • v.2‖ ≤ ‖ρ₀ z • v.1‖ + ‖ρ₁ z • v.2‖ := norm_add_le _ _
    _ = ρ₀ z * ‖v.1‖ + ρ₁ z * ‖v.2‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hbound₀ z).1, abs_of_nonneg (hbound₁ z).1]
    _ ≤ ‖v.1‖ + ‖v.2‖ := add_le_add
      (mul_le_of_le_one_left (norm_nonneg _) (hbound₀ z).2)
      (mul_le_of_le_one_left (norm_nonneg _) (hbound₁ z).2)
    _ ≤ ‖v‖ + ‖v‖ := add_le_add (norm_fst_le v) (norm_snd_le v)
    _ = 2 * ‖v‖ := by ring

/-- One positive parameter bound gives simultaneous global C0 and C1 bounds.
No support or genericity property is imposed on the translation parameters. -/
theorem exists_small_doublePerturbation
    (δ : ℂ → Ambient) (ρ₀ ρ₁ : ℂ → ℝ)
    (hδ : ContDiff ℝ ∞ δ) (hρ₀ : ContDiff ℝ ∞ ρ₀)
    (hρ₁ : ContDiff ℝ ∞ ρ₁)
    (hc₀ : HasCompactSupport ρ₀) (hc₁ : HasCompactSupport ρ₁)
    (hbound₀ : ∀ z, 0 ≤ ρ₀ z ∧ ρ₀ z ≤ 1)
    (hbound₁ : ∀ z, 0 ≤ ρ₁ z ∧ ρ₁ z ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ v : Ambient × Ambient, ‖v‖ < η →
      ContDiff ℝ ∞ (doublePerturb δ ρ₀ ρ₁ v.1 v.2) ∧
      (∀ z, ‖doublePerturb δ ρ₀ ρ₁ v.1 v.2 z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ (doublePerturb δ ρ₀ ρ₁ v.1 v.2) z - fderiv ℝ δ z‖ < ε) ∧
      ∀ z ∉ tsupport ρ₀ ∪ tsupport ρ₁,
        doublePerturb δ ρ₀ ρ₁ v.1 v.2 =ᶠ[𝓝 z] δ := by
  have hD₀ : ContDiff ℝ ∞ (fderiv ℝ ρ₀) := hρ₀.fderiv_right (by simp)
  have hD₁ : ContDiff ℝ ∞ (fderiv ℝ ρ₁) := hρ₁.fderiv_right (by simp)
  obtain ⟨R₀, hR₀, hb₀⟩ :=
    ((hc₀.fderiv ℝ).isCompact_range hD₀.continuous).isBounded.exists_pos_norm_le
  obtain ⟨R₁, hR₁, hb₁⟩ :=
    ((hc₁.fderiv ℝ).isCompact_range hD₁.continuous).isBounded.exists_pos_norm_le
  let η := min (ε / 4) (ε / (R₀ + R₁ + 1))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨η, hη, ?_⟩
  intro v hv
  have hv₀ : ‖v‖ < ε / 4 := hv.trans_le (min_le_left _ _)
  have hv₁ : ‖v‖ * (R₀ + R₁ + 1) < ε :=
    (lt_div_iff₀ (by positivity : 0 < R₀ + R₁ + 1)).mp (hv.trans_le (min_le_right _ _))
  refine ⟨contDiff_doublePerturb hδ hρ₀ hρ₁ v.1 v.2, ?_, ?_,
    fun z hz => doublePerturb_eventuallyEq δ ρ₀ ρ₁ v.1 v.2 hz⟩
  · intro z
    have hb := norm_doublePerturb_sub_le δ ρ₀ ρ₁ hbound₀ hbound₁ v z
    linarith
  · intro z
    rw [fderiv_doublePerturb hδ hρ₀ hρ₁]
    have he : ((fderiv ℝ δ z - (fderiv ℝ ρ₀ z).smulRight v.1) -
        (fderiv ℝ ρ₁ z).smulRight v.2) - fderiv ℝ δ z =
        -((fderiv ℝ ρ₀ z).smulRight v.1 + (fderiv ℝ ρ₁ z).smulRight v.2) := by abel
    rw [he, norm_neg]
    have hb : ‖(fderiv ℝ ρ₀ z).smulRight v.1 + (fderiv ℝ ρ₁ z).smulRight v.2‖ ≤
        (R₀ + R₁) * ‖v‖ := by
      calc
        _ ≤ ‖(fderiv ℝ ρ₀ z).smulRight v.1‖ + ‖(fderiv ℝ ρ₁ z).smulRight v.2‖ :=
          norm_add_le _ _
        _ = ‖fderiv ℝ ρ₀ z‖ * ‖v.1‖ + ‖fderiv ℝ ρ₁ z‖ * ‖v.2‖ := by
          rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]
        _ ≤ R₀ * ‖v‖ + R₁ * ‖v‖ := add_le_add
          (mul_le_mul (hb₀ _ (mem_range_self z)) (norm_fst_le v) (norm_nonneg _) hR₀.le)
          (mul_le_mul (hb₁ _ (mem_range_self z)) (norm_snd_le v) (norm_nonneg _) hR₁.le)
        _ = (R₀ + R₁) * ‖v‖ := by ring
    nlinarith [norm_nonneg v]

/-- The same single smallness threshold preserves the actual immersion on S,
including both transition regions, and retains all global C0/C1 and fixed-germ
conclusions. Nothing beyond small norm is assumed of the chosen parameters. -/
theorem exists_small_immersed_doublePerturbation
    (δ : ℂ → Ambient) (ρ₀ ρ₁ : ℂ → ℝ)
    (hδ : ContDiff ℝ ∞ δ) (hρ₀ : ContDiff ℝ ∞ ρ₀)
    (hρ₁ : ContDiff ℝ ∞ ρ₁)
    (hc₀ : HasCompactSupport ρ₀) (hc₁ : HasCompactSupport ρ₁)
    (hbound₀ : ∀ z, 0 ≤ ρ₀ z ∧ ρ₀ z ≤ 1)
    (hbound₁ : ∀ z, 0 ≤ ρ₁ z ∧ ρ₁ z ≤ 1)
    {S : Set ℂ} (hs₀ : tsupport ρ₀ ⊆ S) (hs₁ : tsupport ρ₁ ⊆ S)
    (himm : ∀ z ∈ S, Function.Injective (fderiv ℝ δ z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ v : Ambient × Ambient, ‖v‖ < η →
      ContDiff ℝ ∞ (doublePerturb δ ρ₀ ρ₁ v.1 v.2) ∧
      (∀ z ∈ S, Function.Injective (fderiv ℝ (doublePerturb δ ρ₀ ρ₁ v.1 v.2) z)) ∧
      (∀ z, ‖doublePerturb δ ρ₀ ρ₁ v.1 v.2 z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ (doublePerturb δ ρ₀ ρ₁ v.1 v.2) z - fderiv ℝ δ z‖ < ε) ∧
      ∀ z ∉ tsupport ρ₀ ∪ tsupport ρ₁,
        doublePerturb δ ρ₀ ρ₁ v.1 v.2 =ᶠ[𝓝 z] δ := by
  let T := tsupport ρ₀ ∪ tsupport ρ₁
  have hT : IsCompact T := hc₀.union hc₁
  have hTS : T ⊆ S := union_subset hs₀ hs₁
  have hD : ContDiff ℝ ∞ (fderiv ℝ δ) := hδ.fderiv_right (by simp)
  obtain ⟨κ, hκ, hstable⟩ := hT.exists_pos_forall_injective_of_norm_sub_lt
    hD.continuous.continuousOn (fun z hz => himm z (hTS hz))
  obtain ⟨η, hη, hsmall⟩ := exists_small_doublePerturbation δ ρ₀ ρ₁ hδ hρ₀ hρ₁
    hc₀ hc₁ hbound₀ hbound₁ (lt_min hε hκ)
  refine ⟨η, hη, ?_⟩
  intro v hv
  obtain ⟨hg, hC₀, hC₁, hfixed⟩ := hsmall v hv
  refine ⟨hg, ?_, fun z => (hC₀ z).trans_le (min_le_left _ _),
    fun z => (hC₁ z).trans_le (min_le_left _ _), hfixed⟩
  intro z hz
  by_cases hzT : z ∈ T
  · exact hstable (fderiv ℝ (doublePerturb δ ρ₀ ρ₁ v.1 v.2))
      (fun w _ => (hC₁ w).trans_le (min_le_right _ _)) z hzT
  · rw [(hfixed z hzT).fderiv_eq]
    exact himm z hz

end Poincare4D.CoreReembedding.DoubleCutoffPerturbation
