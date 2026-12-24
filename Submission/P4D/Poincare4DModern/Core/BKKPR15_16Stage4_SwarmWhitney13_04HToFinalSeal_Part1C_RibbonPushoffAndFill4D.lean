import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1B_SymLift4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B2_ContractionAndHomotopy4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 13 (Part 1C) — 4D Box-Slide Engine, Symmetric Contraction Ribbon Push-Off & Local Ribbon Filling Homotopies

Provides the two core geometric engines operating atop `SwarmW13SymContractionSphere` (Part 1B):

1. **Section 1 — Global `C^∞` Coordinate Box-Slide Diffeomorphism (`exists_euc4_boxSlide`)**:
   - Moves coordinate `i : Fin 4` from `p` to `q` on any inner hyper-rectangle `∏ j, [ilo j, ihi j]`
     while fixing `(∏ j, [lo j, hi j])ᶜ` pointwise, preserving all coordinates `j ≠ i`, and acting
     strictly monotonically on coordinate `i`!
2. **Section 2 — 4D Ribbon Push-Off in `Euc4` & Manifold Lift (`swarmW13_exists_ribPushoffB_euc4`,
   `swarmW13_exists_ribPushoffA_euc4`)**:
   - Explicitly pushes a transverse 2-disc patch `{x = -3/32, y = y₀}` (carrying the canceling pair
     `(-1, ±ε, -3/32, y₀)` on `±M_B`) smoothly off `symCore ε` via `symShearB`, two `u₁`-expansions
     stretching `[-2ε, 2ε]` past `[-1.08, 1.08]`, and an `x`-slide pushing `x = -3/32` to
     `x = -35/32 < -1` — all supported inside `Metric.ball (0 : Euc4) 2 ∩ {z₀ ≤ -1/4, z₂ ≤ -1/16}`
     (100% disjoint from `PlaneA ∪ PlaneB ∪ ModelWhitneyQuarter ∪ M_A`!).
   - Symmetric `A`-ribbon push-off via the isometric involution `symSwap4D (z₀, z₁, z₂, z₃) = (z₂, z₃, z₀, z₁)`.
3. **Section 3 — Local Contractible Ribbon Homotopy for `±M_{A,B}` Pairs
   (`symCore_ribbonB_segHomotopy`, `symCore_ribbonA_segHomotopy`)**:
   - Explicit `SwarmW09BSegHomotopy` in `Metric.ball (0 : Euc4) 2 ∩ {z₀ ≤ -1/4, z₂ ≤ -1/16}`
     homotoping the `2ε` normal segment `t ↦ (-1, (1 - 2t) ε, -3/32, 0)` across the smooth ribbon
     `(symZ0Curve x, s * z₁(x), x, 0)` onto the `symCore ε` boundary arc `L_B ∩ {z₂ ≤ -3/32}`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 1: Global `C^∞` Coordinate Box-Slide Diffeomorphism (`exists_euc4_boxSlide`) -/

section BoxSlide4D

/-- Smooth 1D plateau bump: `0` outside `(a, b)`, `1` on `[a', b']`, values in `[0, 1]`. -/
def symBump1D (a a' b' b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (a' - a)) * Real.smoothTransition ((b - t) / (b - b'))

lemma contDiff_symBump1D (a a' b' b : ℝ) : ContDiff ℝ ∞ (symBump1D a a' b' b) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

lemma symBump1D_mem_Icc (a a' b' b t : ℝ) : 0 ≤ symBump1D a a' b' b t ∧ symBump1D a a' b' b t ≤ 1 := by
  unfold symBump1D
  have h10 := Real.smoothTransition.nonneg ((t - a) / (a' - a))
  have h11 := Real.smoothTransition.le_one ((t - a) / (a' - a))
  have h20 := Real.smoothTransition.nonneg ((b - t) / (b - b'))
  have h21 := Real.smoothTransition.le_one ((b - t) / (b - b'))
  exact ⟨mul_nonneg h10 h20, by nlinarith⟩

lemma symBump1D_eq_zero_of_le {a a' b' b t : ℝ} (ha : a < a') (ht : t ≤ a) :
    symBump1D a a' b' b t = 0 := by
  unfold symBump1D
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]

lemma symBump1D_eq_zero_of_ge {a a' b' b t : ℝ} (hb : b' < b) (ht : b ≤ t) :
    symBump1D a a' b' b t = 0 := by
  unfold symBump1D
  have h2 : Real.smoothTransition ((b - t) / (b - b')) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rw [h2, mul_zero]

lemma symBump1D_eq_one {a a' b' b t : ℝ} (ha : a < a') (hb : b' < b) (hlo : a' ≤ t) (hhi : t ≤ b') :
    symBump1D a a' b' b t = 1 := by
  unfold symBump1D
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith)), mul_one]

lemma symBump1D_deriv_bounded {a a' b' b : ℝ} (ha : a < a') (hab : a' ≤ b') (hb : b' < b) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, |deriv (symBump1D a a' b' b) t| ≤ B := by
  have hcont : Continuous (fun t => |deriv (symBump1D a a' b' b) t|) :=
    ((contDiff_symBump1D a a' b' b).continuous_deriv (by simp)).abs
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : a - 1 ≤ b + 1))
    hcont.continuousOn
  refine ⟨max (|deriv (symBump1D a a' b' b) t₀|) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t => ?_⟩
  by_cases hmem : t ∈ Set.Icc (a - 1) (b + 1)
  · exact (ht₀ hmem).trans (le_max_left _ _)
  · have hzero : deriv (symBump1D a a' b' b) t = 0 := by
      rcases lt_or_gt_of_ne (show t ≠ a - 1 from fun h => hmem ⟨h.ge, by linarith⟩) with hlt | hgt
      · have hev : symBump1D a a' b' b =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds (by linarith : t < a)] with s hs
          exact symBump1D_eq_zero_of_le ha (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const]
      · have hbt : b < t := by
          by_contra hle; push Not at hle; exact hmem ⟨by linarith, by linarith⟩
        have hev : symBump1D a a' b' b =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hbt] with s hs
          exact symBump1D_eq_zero_of_ge hb (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)

/-- Product box plateau `ψ(z) = ∏ j, symBump1D (lo j) (ilo j) (ihi j) (hi j) (z j)`. -/
def symBoxBump4D (lo ilo ihi hi : Fin 4 → ℝ) (z : Euc4) : ℝ :=
  ∏ j : Fin 4, symBump1D (lo j) (ilo j) (ihi j) (hi j) (z j)

lemma contDiff_symBoxBump4D (lo ilo ihi hi : Fin 4 → ℝ) :
    ContDiff ℝ ∞ (symBoxBump4D lo ilo ihi hi) := by
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => symBump1D (lo j) (ilo j) (ihi j) (hi j) (z j)) := fun j =>
    (contDiff_symBump1D (lo j) (ilo j) (ihi j) (hi j)).comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have heq : symBoxBump4D lo ilo ihi hi = fun z : Euc4 =>
      ((symBump1D (lo 0) (ilo 0) (ihi 0) (hi 0) (z 0) *
        symBump1D (lo 1) (ilo 1) (ihi 1) (hi 1) (z 1)) *
        symBump1D (lo 2) (ilo 2) (ihi 2) (hi 2) (z 2)) *
        symBump1D (lo 3) (ilo 3) (ihi 3) (hi 3) (z 3) := by
    funext z; simp [symBoxBump4D, Fin.prod_univ_four, mul_assoc]
  rw [heq]
  exact (((hc 0).mul (hc 1)).mul (hc 2)).mul (hc 3)

lemma symBoxBump4D_eq_one {lo ilo ihi hi : Fin 4 → ℝ}
    (hlo : ∀ j, lo j < ilo j) (hhi : ∀ j, ihi j < hi j)
    {z : Euc4} (hz : ∀ j, ilo j ≤ z j ∧ z j ≤ ihi j) :
    symBoxBump4D lo ilo ihi hi z = 1 :=
  Finset.prod_eq_one fun j _ => symBump1D_eq_one (hlo j) (hhi j) (hz j).1 (hz j).2

lemma symBoxBump4D_eq_zero_of_out {lo ilo ihi hi : Fin 4 → ℝ}
    (hlo : ∀ j, lo j < ilo j) (hhi : ∀ j, ihi j < hi j)
    {z : Euc4} (hout : ∃ j, z j ≤ lo j ∨ hi j ≤ z j) :
    symBoxBump4D lo ilo ihi hi z = 0 := by
  obtain ⟨j, hj⟩ := hout
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rcases hj with h1 | h2
  · exact symBump1D_eq_zero_of_le (hlo j) h1
  · exact symBump1D_eq_zero_of_ge (hhi j) h2

/-- Single small coordinate slide `z ↦ z + (δ * symBoxBump4D z) • e_i` as a global `C^∞` diffeo
`Euc4 ≃ₜ Euc4` whenever `|δ| * B ≤ 1/2`. -/
private lemma exists_euc4_boxSlide_step (i : Fin 4) (lo ilo ihi hi : Fin 4 → ℝ)
    (hlo : ∀ j, lo j < ilo j) (hmid : ∀ j, ilo j ≤ ihi j) (hhi : ∀ j, ihi j < hi j) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, |δ| ≤ η →
      ∃ Φ : Euc4 ≃ₜ Euc4,
        (∀ z, Φ z = z + (δ * symBoxBump4D lo ilo ihi hi z) • EuclideanSpace.single i (1 : ℝ)) ∧
        ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
        (∀ z j, j ≠ i → Φ z j = z j ∧ Φ.symm z j = z j) ∧
        (∀ z₁ z₂ : Euc4, (∀ j ≠ i, z₁ j = z₂ j) → z₁ i < z₂ i → Φ z₁ i < Φ z₂ i) ∧
        (∀ z : Euc4, (∃ j, z j ≤ lo j ∨ hi j ≤ z j) → Φ z = z ∧ Φ.symm z = z) := by
  obtain ⟨B, hB_pos, hB⟩ := symBump1D_deriv_bounded (hlo i) (hmid i) (hhi i)
  refine ⟨1 / (2 * B), by positivity, fun δ hδ => ?_⟩
  let F : Euc4 → Euc4 := fun z =>
    z + (δ * symBoxBump4D lo ilo ihi hi z) • EuclideanSpace.single i (1 : ℝ)
  have hF_cd : ContDiff ℝ ∞ F :=
    contDiff_id.add ((contDiff_const.mul (contDiff_symBoxBump4D lo ilo ihi hi)).smul contDiff_const)
  have hF_other : ∀ z j, j ≠ i → F z j = z j := fun z j hji => by
    simp [F, EuclideanSpace.single, hji]
  have hF_i : ∀ z, F z i = z i + δ * symBoxBump4D lo ilo ihi hi z := fun z => by
    simp [F, EuclideanSpace.single]
  have hF_out : ∀ z, (∃ j, z j ≤ lo j ∨ hi j ≤ z j) → F z = z := fun z hout => by
    simp [F, symBoxBump4D_eq_zero_of_out hlo hhi hout]
  -- Product of all coordinates `j ≠ i`:
  let restProd (z : Euc4) : ℝ :=
    ∏ j ∈ Finset.univ.erase i, symBump1D (lo j) (ilo j) (ihi j) (hi j) (z j)
  have hrest_Icc : ∀ z, 0 ≤ restProd z ∧ restProd z ≤ 1 := fun z => by
    suffices ∀ s : Finset (Fin 4),
        0 ≤ ∏ j ∈ s, symBump1D (lo j) (ilo j) (ihi j) (hi j) (z j) ∧
        ∏ j ∈ s, symBump1D (lo j) (ilo j) (ihi j) (hi j) (z j) ≤ 1 from this _
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have haI := symBump1D_mem_Icc (lo a) (ilo a) (ihi a) (hi a) (z a)
      exact ⟨mul_nonneg haI.1 ih.1, by nlinarith [haI.1, haI.2, ih.1, ih.2]⟩
  have hbox_fac : ∀ z, symBoxBump4D lo ilo ihi hi z =
      symBump1D (lo i) (ilo i) (ihi i) (hi i) (z i) * restProd z := fun z => by
    unfold symBoxBump4D restProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hLip : ∀ s₁ s₂ : ℝ,
      |symBump1D (lo i) (ilo i) (ihi i) (hi i) s₁ - symBump1D (lo i) (ilo i) (ihi i) (hi i) s₂| ≤
        B * |s₁ - s₂| := by
    have hL : LipschitzWith (⟨B, hB_pos.le⟩ : NNReal) (symBump1D (lo i) (ilo i) (ihi i) (hi i)) :=
      lipschitzWith_of_nnnorm_deriv_le ((contDiff_symBump1D _ _ _ _).differentiable (by simp))
        fun t => by change ‖deriv (symBump1D _ _ _ _) t‖ ≤ B; rw [Real.norm_eq_abs]; exact hB t
    intro s₁ s₂
    have h := hL.dist_le_mul s₁ s₂
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h
  have hδB : |δ| * B ≤ 1 / 2 := by
    calc |δ| * B ≤ (1 / (2 * B)) * B := mul_le_mul_of_nonneg_right hδ hB_pos.le
      _ = 1 / 2 := by field_simp [hB_pos.ne']
  -- Strict monotonicity along coordinate `i` on every fiber:
  have hmono : ∀ z₁ z₂ : Euc4, (∀ j ≠ i, z₁ j = z₂ j) → z₁ i < z₂ i →
      (1 / 2 : ℝ) * (z₂ i - z₁ i) ≤ F z₂ i - F z₁ i := by
    intro z₁ z₂ hsame hlt
    have hrest_eq : restProd z₁ = restProd z₂ :=
      Finset.prod_congr rfl fun j hj => by rw [hsame j (Finset.ne_of_mem_erase hj)]
    rw [hF_i, hF_i, hbox_fac, hbox_fac, hrest_eq]
    have hdiff : |δ * (symBump1D (lo i) (ilo i) (ihi i) (hi i) (z₂ i) * restProd z₂) -
        δ * (symBump1D (lo i) (ilo i) (ihi i) (hi i) (z₁ i) * restProd z₂)| ≤
        (1 / 2 : ℝ) * (z₂ i - z₁ i) := by
      have hf : δ * (symBump1D (lo i) (ilo i) (ihi i) (hi i) (z₂ i) * restProd z₂) -
          δ * (symBump1D (lo i) (ilo i) (ihi i) (hi i) (z₁ i) * restProd z₂) =
          δ * restProd z₂ * (symBump1D (lo i) (ilo i) (ihi i) (hi i) (z₂ i) -
            symBump1D (lo i) (ilo i) (ihi i) (hi i) (z₁ i)) := by ring
      rw [hf, abs_mul, abs_mul, abs_of_nonneg (hrest_Icc z₂).1]
      have h1 := hLip (z₂ i) (z₁ i)
      rw [abs_of_pos (sub_pos.mpr hlt)] at h1
      calc |δ| * restProd z₂ * |symBump1D (lo i) (ilo i) (ihi i) (hi i) (z₂ i) -
              symBump1D (lo i) (ilo i) (ihi i) (hi i) (z₁ i)|
          ≤ (|δ| * 1) * (B * (z₂ i - z₁ i)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hrest_Icc z₂).2 (abs_nonneg _)) h1 (abs_nonneg _) (by positivity)
        _ = (|δ| * B) * (z₂ i - z₁ i) := by ring
        _ ≤ (1 / 2 : ℝ) * (z₂ i - z₁ i) := by nlinarith
    linarith [(abs_le.mp hdiff).1]
  have hinj : Function.Injective F := by
    intro z₁ z₂ hEq
    have hother : ∀ j ≠ i, z₁ j = z₂ j := fun j hj => by
      have := congrArg (fun w : Euc4 => w j) hEq
      rwa [hF_other z₁ j hj, hF_other z₂ j hj] at this
    have hi_eq : z₁ i = z₂ i := by
      rcases lt_trichotomy (z₁ i) (z₂ i) with hlt | heq | hgt
      · have := hmono z₁ z₂ hother hlt
        have hfe := congrArg (fun w : Euc4 => w i) hEq
        linarith
      · exact heq
      · have := hmono z₂ z₁ (fun j hj => (hother j hj).symm) hgt
        have hfe := congrArg (fun w : Euc4 => w i) hEq
        linarith
    ext j
    by_cases hj : j = i
    · subst hj; exact hi_eq
    · exact hother j hj
  have hsurj : Function.Surjective F := by
    intro y
    let fiber : ℝ → Euc4 := fun s => y + (s - y i) • EuclideanSpace.single i (1 : ℝ)
    let g : ℝ → ℝ := fun s => F (fiber s) i
    have hg_cont : Continuous g :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (hF_cd.continuous.comp (continuous_const.add
          ((continuous_id.sub continuous_const).smul continuous_const)))
    let A : ℝ := min (lo i) (y i) - 1
    let C : ℝ := max (hi i) (y i) + 1
    have hfib_i : ∀ s, fiber s i = s := fun s => by simp [fiber, EuclideanSpace.single]
    have hfib_other : ∀ s j, j ≠ i → fiber s j = y j := fun s j hj => by
      simp [fiber, EuclideanSpace.single, hj]
    have hgA : g A ≤ y i := by
      have hA_le : fiber A i ≤ lo i := by rw [hfib_i]; linarith [min_le_left (lo i) (y i)]
      have : F (fiber A) = fiber A := hF_out _ ⟨i, Or.inl hA_le⟩
      dsimp only [g]; rw [this, hfib_i]; linarith [min_le_right (lo i) (y i)]
    have hgC : y i ≤ g C := by
      have hC_ge : hi i ≤ fiber C i := by rw [hfib_i]; linarith [le_max_left (hi i) (y i)]
      have : F (fiber C) = fiber C := hF_out _ ⟨i, Or.inr hC_ge⟩
      dsimp only [g]; rw [this, hfib_i]; linarith [le_max_right (hi i) (y i)]
    have hAC : A ≤ C := by linarith [min_le_right (lo i) (y i), le_max_right (hi i) (y i)]
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc hAC hg_cont.continuousOn ⟨hgA, hgC⟩
    refine ⟨fiber s, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj; exact hs
    · rw [hF_other _ j hj, hfib_other s j hj]
  -- Bijective differential everywhere (`det = 1 + δ * ∂_i ψ ≥ 1/2 > 0`):
  have hF_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ F z) := fun z => by
    suffices hinj_df : Function.Injective (fderiv ℝ F z).toLinearMap by
      exact ⟨hinj_df, LinearMap.injective_iff_surjective.mp hinj_df⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hFv_j : ∀ j ≠ i, (fderiv ℝ F z v) j = v j := fun j hj => by
      have h1 : (EuclideanSpace.proj (𝕜 := ℝ) j : Euc4 → ℝ) ∘ F =
          (EuclideanSpace.proj (𝕜 := ℝ) j : Euc4 → ℝ) := funext fun w => hF_other w j hj
      have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z
        (hF_cd.differentiable (by simp) z).hasFDerivAt).fderiv
      rw [h1, ContinuousLinearMap.fderiv] at h2
      simpa using congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) h2.symm
    have hv_other : ∀ j ≠ i, v j = 0 := fun j hj => by
      have h0 : (fderiv ℝ F z v) j = 0 := by simpa using congrArg (fun w : Euc4 => w j) hv
      linarith [hFv_j j hj]
    have hv_eq : v = v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; by_cases hj : j = i
      · subst hj; simp [EuclideanSpace.single]
      · simp [hv_other j hj, EuclideanSpace.single, hj]
    -- Directional derivative along `e_i` has `i`-component `1 + δ * ∂_i bump * restProd ≥ 1/2`:
    let γ : ℝ → Euc4 := fun t => z + t • EuclideanSpace.single i (1 : ℝ)
    have hγ_fd : HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa only [one_smul, id_eq] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add z
    have hcomp_fd : HasDerivAt (fun t => F (γ t) i) ((fderiv ℝ F z (EuclideanSpace.single i (1 : ℝ))) i) 0 := by
      have hγ0 : γ 0 = z := by simp [γ]
      have hfdF : HasFDerivAt ((EuclideanSpace.proj (𝕜 := ℝ) i : Euc4 → ℝ) ∘ F)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ F z)) (γ 0) := by
        rw [hγ0]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z (hF_cd.differentiable (by simp) z).hasFDerivAt
      convert hfdF.comp_hasDerivAt (0 : ℝ) hγ_fd using 1
      · rfl
      · rfl
    have hfunc_eq : (fun t => F (γ t) i) =
        fun t => z i + t + δ * (symBump1D (lo i) (ilo i) (ihi i) (hi i) (z i + t) * restProd z) := by
      funext t
      have hrest_t : restProd (γ t) = restProd z :=
        Finset.prod_congr rfl fun j hj => by
          simp [γ, EuclideanSpace.single, Finset.ne_of_mem_erase hj]
      rw [hF_i, hbox_fac, hrest_t]
      simp [γ, EuclideanSpace.single]
    have hval_fd : HasDerivAt
        (fun t => z i + t + δ * (symBump1D (lo i) (ilo i) (ihi i) (hi i) (z i + t) * restProd z))
        (1 + δ * (deriv (symBump1D (lo i) (ilo i) (ihi i) (hi i)) (z i) * restProd z)) 0 := by
      have hb_d : HasDerivAt (fun t => symBump1D (lo i) (ilo i) (ihi i) (hi i) (z i + t))
          (deriv (symBump1D (lo i) (ilo i) (ihi i) (hi i)) (z i)) 0 := by
        have h1 : HasDerivAt (symBump1D (lo i) (ilo i) (ihi i) (hi i))
            (deriv (symBump1D (lo i) (ilo i) (ihi i) (hi i)) (z i)) (z i + 0) := by
          rw [add_zero]
          exact ((contDiff_symBump1D (lo i) (ilo i) (ihi i) (hi i)).differentiable (by simp) (z i)).hasDerivAt
        have h2 : HasDerivAt (fun t : ℝ => z i + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (z i)
        convert h1.comp (0 : ℝ) h2 using 1
        · rfl
        · ring
      have h3 := (hb_d.mul_const (restProd z)).const_mul δ
      have h0 : HasDerivAt (fun t : ℝ => z i + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (z i)
      exact h0.add h3
    rw [hfunc_eq] at hcomp_fd
    have hdi : (fderiv ℝ F z (EuclideanSpace.single i (1 : ℝ))) i =
        1 + δ * (deriv (symBump1D (lo i) (ilo i) (ihi i) (hi i)) (z i) * restProd z) :=
      hcomp_fd.unique hval_fd
    have hdi_pos : 0 < (fderiv ℝ F z (EuclideanSpace.single i (1 : ℝ))) i := by
      rw [hdi]
      have habs : |δ * (deriv (symBump1D (lo i) (ilo i) (ihi i) (hi i)) (z i) * restProd z)| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hrest_Icc z).1]
        have h1 := hB (z i)
        have h2 := (hrest_Icc z).2
        calc |δ| * (|deriv (symBump1D (lo i) (ilo i) (ihi i) (hi i)) (z i)| * restProd z)
            ≤ |δ| * (B * 1) := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (hrest_Icc z).1 hB_pos.le) (abs_nonneg _)
          _ = |δ| * B := by ring
          _ ≤ 1 / 2 := hδB
      linarith [(abs_le.mp habs).1]
    have h0 : (fderiv ℝ F z v) i = 0 := by simpa using congrArg (fun w : Euc4 => w i) hv
    rw [hv_eq, map_smul, PiLp.smul_apply, smul_eq_mul] at h0
    have hvi : v i = 0 := (mul_eq_zero.mp h0).resolve_right hdi_pos.ne'
    rw [hv_eq, hvi, zero_smul]
  -- Upgrade bijective regular `F` to global `C^∞` `Homeomorph` via IFT:
  let eF : Euc4 ≃ Euc4 := Equiv.ofBijective F ⟨hinj, hsurj⟩
  have hinv_cd : ContDiff ℝ ∞ eF.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    set x := eF.symm y
    have hFx : F x = y := eF.apply_symm_apply y
    let L : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap (hF_bij x)).toContinuousLinearEquiv
    have hcd_x : ContDiffAt ℝ ∞ F x := hF_cd.contDiffAt
    have hfd : HasFDerivAt F (L : Euc4 →L[ℝ] Euc4) x := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ F x := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hcd_x.differentiableAt (by simp)).hasFDerivAt
    let ph := hcd_x.toOpenPartialHomeomorph F hfd (by simp)
    have hy_tgt : y ∈ ph.target := by
      rw [← hFx]; exact ph.map_source (hcd_x.mem_toOpenPartialHomeomorph_source hfd (by simp))
    have hph_cd : ContDiffAt ℝ ∞ ph.symm y := by
      have hx_eq : ph.symm y = x := by
        have hmem := hcd_x.mem_toOpenPartialHomeomorph_source hfd (by simp)
        have h1 : ph x = y := hFx
        rw [← h1, ph.left_inv hmem]
      exact ph.contDiffAt_symm hy_tgt (by rw [hx_eq]; exact hfd) (by rw [hx_eq]; exact hcd_x)
    have hev : eF.symm =ᶠ[𝓝 y] ph.symm := by
      filter_upwards [ph.open_target.mem_nhds hy_tgt] with y' hy'
      have h1 : F (ph.symm y') = y' := ph.right_inv hy'
      exact hinj ((eF.apply_symm_apply y').trans h1.symm)
    exact hph_cd.congr_of_eventuallyEq hev
  let Φ : Euc4 ≃ₜ Euc4 := {
    toEquiv := eF
    continuous_toFun := hF_cd.continuous
    continuous_invFun := hinv_cd.continuous }
  refine ⟨Φ, fun _ => rfl, hF_cd, hinv_cd, fun z j hj => ⟨hF_other z j hj, ?_⟩,
    fun z₁ z₂ hs hlt => by change F z₁ i < F z₂ i; linarith [hmono z₁ z₂ hs hlt],
    fun z hout => ⟨hF_out z hout, ?_⟩⟩
  · have h1 := hF_other (Φ.symm z) j hj
    have h2 : F (Φ.symm z) j = z j := congrArg (fun w : Euc4 => w j) (Φ.apply_symm_apply z)
    linarith
  · exact hinj ((Φ.apply_symm_apply z).trans (hF_out z hout).symm)

/-- **Global `C^∞` Coordinate Box-Slide Diffeomorphism (`exists_euc4_boxSlide`)**:
Moves coordinate `i : Fin 4` from `p` to `q` on the inner hyper-rectangle `∏ j, [ilo j, ihi j]`,
fixing `(∏ j, [lo j, hi j])ᶜ` pointwise, preserving all coordinates `j ≠ i`, and acting strictly
monotonically on coordinate `i`! -/
theorem exists_euc4_boxSlide (i : Fin 4) (lo ilo ihi hi : Fin 4 → ℝ)
    (hlo : ∀ j, lo j < ilo j) (hmid : ∀ j, ilo j ≤ ihi j) (hhi : ∀ j, ihi j < hi j)
    {p q : ℝ} (hp : ilo i ≤ p ∧ p ≤ ihi i) (hq : ilo i ≤ q ∧ q ≤ ihi i) :
    ∃ Φ : Euc4 ≃ₜ Euc4,
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ z j, j ≠ i → Φ z j = z j ∧ Φ.symm z j = z j) ∧
      (∀ z : Euc4, (∀ j ≠ i, ilo j ≤ z j ∧ z j ≤ ihi j) → z i = p → Φ z i = q) ∧
      (∀ z₁ z₂ : Euc4, (∀ j ≠ i, z₁ j = z₂ j) → z₁ i < z₂ i → Φ z₁ i < Φ z₂ i) ∧
      (∀ z : Euc4, (∃ j, z j ≤ lo j ∨ hi j ≤ z j) → Φ z = z ∧ Φ.symm z = z) := by
  obtain ⟨η, hη_pos, hstep⟩ := exists_euc4_boxSlide_step i lo ilo ihi hi hlo hmid hhi
  obtain ⟨N0, hN0⟩ := exists_nat_gt (|q - p| / η)
  let N : ℕ := max N0 1
  have hN_pos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_max_right _ _; exact_mod_cast (by omega : 0 < N)
  let δ : ℝ := (q - p) / N
  have hδ_le : |δ| ≤ η := by
    dsimp only [δ]
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    have hle : (N0 : ℝ) ≤ N := by exact_mod_cast le_max_left N0 1
    have h1 := (div_lt_iff₀ hη_pos).mp (lt_of_lt_of_le hN0 hle)
    linarith
  obtain ⟨S, hS_eq, hS_cd, hS_scd, hS_other, hS_mono, hS_out⟩ := hstep δ hδ_le
  -- Compose `S` `k` times by induction:
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ Φ : Euc4 ≃ₜ Euc4,
        ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
        (∀ z j, j ≠ i → Φ z j = z j ∧ Φ.symm z j = z j) ∧
        (∀ z : Euc4, (∀ j ≠ i, ilo j ≤ z j ∧ z j ≤ ihi j) → z i = p → Φ z i = p + k * δ) ∧
        (∀ z₁ z₂ : Euc4, (∀ j ≠ i, z₁ j = z₂ j) → z₁ i < z₂ i → Φ z₁ i < Φ z₂ i) ∧
        (∀ z : Euc4, (∃ j, z j ≤ lo j ∨ hi j ≤ z j) → Φ z = z ∧ Φ.symm z = z) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Homeomorph.refl _, contDiff_id, contDiff_id, fun _ _ _ => ⟨rfl, rfl⟩,
        fun z _ hz => by simp [hz], fun _ _ _ h => h, fun _ _ => ⟨rfl, rfl⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨Φ, hcd, hscd, hoth, hmv, hmn, hout⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨Φ.trans S, hS_cd.comp hcd, hscd.comp hS_scd,
        fun z j hj => ⟨by change S (Φ z) j = z j; rw [(hS_other _ j hj).1, (hoth z j hj).1],
          by change Φ.symm (S.symm z) j = z j; rw [(hoth _ j hj).2, (hS_other z j hj).2]⟩,
        fun z hbox hzi => ?_,
        fun z₁ z₂ hs hlt => hS_mono (Φ z₁) (Φ z₂) (fun j hj => by
          rw [(hoth z₁ j hj).1, (hoth z₂ j hj).1, hs j hj]) (hmn z₁ z₂ hs hlt),
        fun z ho => ⟨by change S (Φ z) = z; rw [(hout z ho).1, (hS_out z ho).1],
          by change Φ.symm (S.symm z) = z; rw [(hS_out z ho).2, (hout z ho).2]⟩⟩
      change S (Φ z) i = p + (k + 1 : ℕ) * δ
      have hΦi : Φ z i = p + k * δ := hmv z hbox hzi
      have hmem_i : ilo i ≤ Φ z i ∧ Φ z i ≤ ihi i := by
        rw [hΦi]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) hN_pos.le
        have hk1 : (k : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hk)
        have hconv : p + k * δ = (1 - (k : ℝ) / N) * p + ((k : ℝ) / N) * q := by
          dsimp only [δ]; field_simp [hN_pos.ne']; ring
        rw [hconv]
        constructor <;> nlinarith [hp.1, hp.2, hq.1, hq.2]
      have hbox_Φ : ∀ j, ilo j ≤ Φ z j ∧ Φ z j ≤ ihi j := fun j => by
        by_cases hj : j = i
        · subst hj; exact hmem_i
        · rw [(hoth z j hj).1]; exact hbox j hj
      rw [hS_eq, PiLp.add_apply, PiLp.smul_apply]
      simp [EuclideanSpace.single, symBoxBump4D_eq_one hlo hhi hbox_Φ, hΦi]
      ring
  obtain ⟨Φ, hcd, hscd, hoth, hmv, hmn, hout⟩ := hind N le_rfl
  refine ⟨Φ, hcd, hscd, hoth, fun z hbox hzi => ?_, hmn, hout⟩
  rw [hmv z hbox hzi]; dsimp only [δ]; field_simp [hN_pos.ne']; ring

end BoxSlide4D

/-! ## Section 2: 4D Symmetric Contraction Ribbon Push-Off in `Euc4` (`B` and `A` sides) -/

section RibbonPushoffEuc4

/-- Smooth squared-variable version of `symB1`: `symB1_sq (t²) = symB1 t`. -/
def symB1Sq (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - 576 / 1024) / (100 / 1024))

lemma contDiff_symB1Sq : ContDiff ℝ ∞ symB1Sq :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma symB1Sq_bounds (s : ℝ) : 0 ≤ symB1Sq s ∧ symB1Sq s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma symB1Sq_eq_symB1 (t : ℝ) : symB1Sq (t ^ 2) = symB1 t := rfl

lemma symB1Sq_eq_one {s : ℝ} (hs : 676 / 1024 ≤ s) : symB1Sq s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Globally `C^∞` curve `z₀(x)` tracing `symCore ε q 0` along the `y = 0` meridian `x² + z² = 1`!
Equals `-1` identically on `x ∈ [-1/2, 1/2]`, and stays inside `[-5/4, -1/2]` on `x ∈ [-5/4, -1/16]`. -/
def symZ0Curve (x : ℝ) : ℝ :=
  (1 - symB1Sq (1 - x ^ 2)) * x - symB1Sq (1 - x ^ 2)

lemma contDiff_symZ0Curve : ContDiff ℝ ∞ symZ0Curve :=
  ((contDiff_const.sub (contDiff_symB1Sq.comp (contDiff_const.sub (contDiff_id.pow 2)))).mul
    contDiff_id).sub (contDiff_symB1Sq.comp (contDiff_const.sub (contDiff_id.pow 2)))

lemma symZ0Curve_eq_neg_one {x : ℝ} (hx : |x| ≤ 1 / 2) : symZ0Curve x = -1 := by
  have hxsq : x ^ 2 ≤ 1 / 4 := by have := sq_le_sq_of_abs_le hx; linarith
  have hb : symB1Sq (1 - x ^ 2) = 1 := symB1Sq_eq_one (by linarith)
  simp [symZ0Curve, hb]

lemma symZ0Curve_bounds_neg {x : ℝ} (hlo : -17 / 16 ≤ x) (hhi : x ≤ -1 / 16) :
    -17 / 16 ≤ symZ0Curve x ∧ symZ0Curve x ≤ -1 / 2 := by
  by_cases h5 : -1 / 2 ≤ x
  · rw [symZ0Curve_eq_neg_one (abs_le.mpr ⟨by linarith, by linarith⟩)]; constructor <;> norm_num
  · push Not at h5
    unfold symZ0Curve
    have hb := symB1Sq_bounds (1 - x ^ 2)
    constructor <;> nlinarith

private lemma symCore_0_of_z_le' {ε : ℝ} {q : Euc 3} (hz : |q 2| ≤ 3 / 4) :
    symCore ε q 0 = q 0 := by
  simp [symCore, symB1_eq_zero hz]

private lemma symCore_2_of_y_le' {ε : ℝ} {q : Euc 3} (hy : |q 1| ≤ 3 / 4) :
    symCore ε q 2 = q 0 := by
  simp [symCore, symB1_eq_zero hy]

private lemma symCore_3_of_y_le' {ε : ℝ} {q : Euc 3} (hy : |q 1| ≤ 13 / 16) :
    symCore ε q 3 = q 1 := by
  simp [symCore, symB2_eq_zero hy]

lemma symCore_0_eq_symZ0Curve_of_y_zero (ε : ℝ) {q : SphereS2} (hy : q.1 1 = 0) :
    symCore ε q.1 0 = symZ0Curve (q.1 0) := by
  have hsq := sphereS2_coord_sq_sum q
  rw [hy] at hsq
  have hz2 : q.1 2 ^ 2 = 1 - q.1 0 ^ 2 := by linarith
  change (1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2) = symZ0Curve (q.1 0)
  rw [← symB1Sq_eq_symB1, hz2]; rfl

/-- Globally `C^∞` shear diffeomorphism `(u₀, u₁, x, y) ↦ (u₀ + symZ0Curve x, u₁, x, y)`
straightening the B-ribbon `{z₀ = symZ0Curve x}` to `{u₀ = 0}`! -/
def symShearB : Euc4 ≃ₜ Euc4 where
  toFun u := WithLp.toLp 2 ![u 0 + symZ0Curve (u 2), u 1, u 2, u 3]
  invFun z := WithLp.toLp 2 ![z 0 - symZ0Curve (z 2), z 1, z 2, z 3]
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    have heq : (fun u : Euc4 => (WithLp.toLp 2 ![u 0 + symZ0Curve (u 2), u 1, u 2, u 3] : Euc4)) =
        fun u => WithLp.toLp 2 (fun i : Fin 4 =>
          ![fun u : Euc4 => u 0 + symZ0Curve (u 2), fun u : Euc4 => u 1,
            fun u : Euc4 => u 2, fun u : Euc4 => u 3] i u) := by funext u; ext i; fin_cases i <;> rfl
    rw [heq]
    exact (contDiff_toLp4 fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.add
          (contDiff_symZ0Curve.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).continuous
  continuous_invFun := by
    have heq : (fun z : Euc4 => (WithLp.toLp 2 ![z 0 - symZ0Curve (z 2), z 1, z 2, z 3] : Euc4)) =
        fun z => WithLp.toLp 2 (fun i : Fin 4 =>
          ![fun z : Euc4 => z 0 - symZ0Curve (z 2), fun z : Euc4 => z 1,
            fun z : Euc4 => z 2, fun z : Euc4 => z 3] i z) := by funext z; ext i; fin_cases i <;> rfl
    rw [heq]
    exact (contDiff_toLp4 fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.sub
          (contDiff_symZ0Curve.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).continuous

lemma contDiff_symShearB : ContDiff ℝ ∞ symShearB := by
  have heq : (symShearB : Euc4 → Euc4) =
      fun u => WithLp.toLp 2 (fun i : Fin 4 =>
        ![fun u : Euc4 => u 0 + symZ0Curve (u 2), fun u : Euc4 => u 1,
          fun u : Euc4 => u 2, fun u : Euc4 => u 3] i u) := by funext u; ext i; fin_cases i <;> rfl
  rw [heq]
  refine contDiff_toLp4 fun i => ?_
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.add
      (contDiff_symZ0Curve.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff

lemma contDiff_symShearB_symm : ContDiff ℝ ∞ symShearB.symm := by
  have heq : (symShearB.symm : Euc4 → Euc4) =
      fun z => WithLp.toLp 2 (fun i : Fin 4 =>
        ![fun z : Euc4 => z 0 - symZ0Curve (z 2), fun z : Euc4 => z 1,
          fun z : Euc4 => z 2, fun z : Euc4 => z 3] i z) := by funext z; ext i; fin_cases i <;> rfl
  rw [heq]
  refine contDiff_toLp4 fun i => ?_
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.sub
      (contDiff_symZ0Curve.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff

/-- Isometric coordinate swap `(z₀, z₁, z₂, z₃) ↦ (z₂, z₃, z₀, z₁)` exchanging the `B`- and
`A`-cap coordinates of `symCore ε`! -/
def symSwap4D : Euc4 ≃ₜ Euc4 where
  toFun z := WithLp.toLp 2 ![z 2, z 3, z 0, z 1]
  invFun z := WithLp.toLp 2 ![z 2, z 3, z 0, z 1]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    have heq : (fun z : Euc4 => (WithLp.toLp 2 ![z 2, z 3, z 0, z 1] : Euc4)) =
        fun z => WithLp.toLp 2 (fun i : Fin 4 =>
          ![fun z : Euc4 => z 2, fun z : Euc4 => z 3, fun z : Euc4 => z 0, fun z : Euc4 => z 1] i z) := by
      funext z; ext i; fin_cases i <;> rfl
    rw [heq]
    exact (contDiff_toLp4 fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).continuous
  continuous_invFun := by
    have heq : (fun z : Euc4 => (WithLp.toLp 2 ![z 2, z 3, z 0, z 1] : Euc4)) =
        fun z => WithLp.toLp 2 (fun i : Fin 4 =>
          ![fun z : Euc4 => z 2, fun z : Euc4 => z 3, fun z : Euc4 => z 0, fun z : Euc4 => z 1] i z) := by
      funext z; ext i; fin_cases i <;> rfl
    rw [heq]
    exact (contDiff_toLp4 fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).continuous

lemma contDiff_symSwap4D : ContDiff ℝ ∞ symSwap4D := by
  have heq : (symSwap4D : Euc4 → Euc4) =
      fun z => WithLp.toLp 2 (fun i : Fin 4 =>
        ![fun z : Euc4 => z 2, fun z : Euc4 => z 3, fun z : Euc4 => z 0, fun z : Euc4 => z 1] i z) := by
    funext z; ext i; fin_cases i <;> rfl
  rw [heq]
  exact contDiff_toLp4 fun i => by
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff

lemma symSwap4D_invol (z : Euc4) : symSwap4D (symSwap4D z) = z := by
  ext i; fin_cases i <;> simp [symSwap4D]

lemma symSwap4D_norm (z : Euc4) : ‖symSwap4D z‖ = ‖z‖ := by
  have hsq : ‖symSwap4D z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [symSwap4D, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg (symSwap4D z), norm_nonneg z]

lemma symSwap4D_symCore (ε : ℝ) (q : Euc 3) :
    symSwap4D (symCore ε q) = symCore ε (WithLp.toLp 2 ![q 0, q 2, q 1]) := by
  ext i; fin_cases i <;> simp [symSwap4D, symCore]

/-- Uniform small `y`-margin `δ_y > 0` ensuring `|symCore ε q 0 - symZ0Curve (q 0)| < δ₀ / 2`
whenever `|q 1| ≤ δ_y`! -/
lemma exists_symZ0Curve_y_margin {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ_y : ℝ, 0 < δ_y ∧ δ_y ≤ 1 / 64 ∧
      ∀ (ε : ℝ) (q : SphereS2), |q.1 1| ≤ δ_y →
        |symCore ε q.1 0 - symZ0Curve (q.1 0)| < δ₀ / 2 := by
  have huc : UniformContinuousOn symB1Sq (Metric.closedBall (0 : ℝ) 2) :=
    (isCompact_closedBall (0 : ℝ) 2).uniformContinuousOn_of_continuous contDiff_symB1Sq.continuous.continuousOn
  obtain ⟨r, hr_pos, hr_spec⟩ := Metric.uniformContinuousOn_iff.mp huc (δ₀ / 4) (by positivity)
  let δ_y : ℝ := min (1 / 64) (min (1 / 2) (Real.sqrt (r / 2)))
  have hδy_pos : 0 < δ_y := lt_min (by norm_num) (lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨δ_y, hδy_pos, min_le_left _ _, fun ε q hqy => ?_⟩
  have hsq := sphereS2_coord_sq_sum q
  have hq0_sq : q.1 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
  have hq2_sq : q.1 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
  have hq1_sq : q.1 1 ^ 2 ≤ r / 2 := by
    have h1 : |q.1 1| ≤ Real.sqrt (r / 2) := hqy.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := sq_le_sq_of_abs_le h1
    rwa [Real.sq_sqrt (by linarith)] at h2
  have hdist : dist (q.1 2 ^ 2) (1 - q.1 0 ^ 2) < r := by
    rw [Real.dist_eq]
    have hsub : q.1 2 ^ 2 - (1 - q.1 0 ^ 2) = -(q.1 1 ^ 2) := by linarith
    rw [hsub, abs_neg, abs_of_nonneg (sq_nonneg _)]; linarith
  have hb_diff : |symB1Sq (q.1 2 ^ 2) - symB1Sq (1 - q.1 0 ^ 2)| < δ₀ / 4 := by
    have h1 : q.1 2 ^ 2 ∈ Metric.closedBall (0 : ℝ) 2 := by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith
    have h2 : 1 - q.1 0 ^ 2 ∈ Metric.closedBall (0 : ℝ) 2 := by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg (q.1 0)]
    simpa [Real.dist_eq] using hr_spec _ h1 _ h2 hdist
  have h0_diff : symCore ε q.1 0 - symZ0Curve (q.1 0) =
      -(symB1Sq (q.1 2 ^ 2) - symB1Sq (1 - q.1 0 ^ 2)) * (q.1 0 + 1) := by
    change ((1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2)) -
      ((1 - symB1Sq (1 - q.1 0 ^ 2)) * q.1 0 - symB1Sq (1 - q.1 0 ^ 2)) = _
    rw [← symB1Sq_eq_symB1]; ring
  have hq0_le : |q.1 0 + 1| ≤ 2 := by
    have h1 : |q.1 0| ≤ 1 := abs_le_of_sq_le zero_le_one (by linarith : q.1 0 ^ 2 ≤ 1 ^ 2)
    rw [abs_le] at h1 ⊢; constructor <;> linarith
  rw [h0_diff, abs_mul, abs_neg]
  calc |symB1Sq (q.1 2 ^ 2) - symB1Sq (1 - q.1 0 ^ 2)| * |q.1 0 + 1|
      ≤ |symB1Sq (q.1 2 ^ 2) - symB1Sq (1 - q.1 0 ^ 2)| * 2 :=
        mul_le_mul_of_nonneg_left hq0_le (abs_nonneg _)
    _ < (δ₀ / 4) * 2 := by linarith
    _ = δ₀ / 2 := by ring

set_option maxHeartbeats 600000 in
/-- **4D B-Side Ribbon Push-Off Diffeomorphism (`swarmW13_exists_ribPushoffB_euc4`)**:
For any `0 < ε ≤ 1/4`, wall radius `r₁` with `4 * ε ≤ r₁ ≤ 1/4`, `0 < δ₀ ≤ min (1/32) (r₁ / 8)`,
`|y₀| ≤ 1/128`, and `0 < δ_y ≤ 1/128` (satisfying `hmargin`), builds a global `C^∞` diffeomorphism
`Φ : Euc4 ≃ₜ Euc4` supported inside a compact subset
`K_rib ⊆ Metric.ball (0 : Euc4) 2 ∩ {z | z 0 ≤ -1/4 ∧ z 2 ≤ -3/64 ∧ |z 3 - y₀| ≤ δ_y}`
(100% disjoint from `PlaneA ∪ PlaneB ∪ ModelWhitneyQuarter` AND from Cap A `{|z 0| ≤ 1/8}`) such that
BOTH:
1. EVERY point of the cap `{|z₀ + 1| ≤ 3 δ₀, z₂ = -3/32, |z₃ - y₀| ≤ δ_y / 2}` AND
2. EVERY point of the hollow cylinder wall `{z₂ ∈ [-3/32, -3/64], |z₃ - y₀| ≤ δ_y / 2, (z₀ + 1)² + z₁² ≥ r₁²}`
are mapped completely OFF `symCore ε '' SphereS2`! -/
theorem swarmW13_exists_ribPushoffB_euc4 {ε r₁ δ₀ y₀ δ_y : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hr₁_lo : 4 * ε ≤ r₁) (hr₁_hi : r₁ ≤ 1 / 4)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 32) (hδ₀_r₁ : δ₀ ≤ r₁ / 8)
    (hy₀ : |y₀| ≤ 1 / 128) (hδy_pos : 0 < δ_y) (hδy_le : δ_y ≤ 1 / 128)
    (hmargin : ∀ q : SphereS2, |q.1 1 - y₀| ≤ δ_y → |symCore ε q.1 0 - symZ0Curve (q.1 0)| < δ₀ / 2) :
    ∃ (K_rib : Set Euc4) (Φ : Euc4 ≃ₜ Euc4),
      IsCompact K_rib ∧
      K_rib ⊆ Metric.ball (0 : Euc4) 2 ∧
      (∀ z ∈ K_rib, z 0 ≤ -1 / 4 ∧ z 2 ≤ -5 / 64 ∧ |z 3 - y₀| ≤ δ_y ∧
        |z 0 - symZ0Curve (z 2)| ≤ 3 * δ₀) ∧
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ z : Euc4, z ∉ K_rib → Φ z = z ∧ Φ.symm z = z) ∧
      (∀ z : Euc4, |z 0 + 1| ≤ 3 * δ₀ → z 2 = -3 / 32 → |z 3 - y₀| ≤ δ_y / 2 →
        ∀ q : SphereS2, Φ z ≠ symCore ε q.1) ∧
      (∀ z : Euc4, -3 / 32 ≤ z 2 → z 2 ≤ -5 / 64 → |z 3 - y₀| ≤ δ_y / 2 →
        r₁ ^ 2 ≤ (z 0 + 1) ^ 2 + z 1 ^ 2 →
        ∀ q : SphereS2, Φ z ≠ symCore ε q.1) := by
  have hr₁_pos : 0 < r₁ := by linarith
  -- Step 1: Build the `u₁`-expansion on `u₁ > 0` (`3/4 r₁ ↦ 1.04`, supported in `[r₁/4, 1.08]`)
  -- and on `u₁ < 0` (`-3/4 r₁ ↦ -1.04`, supported in `[-1.08, -r₁/4]`), in sheared coords `(u₀, u₁, x, y)`:
  let loP : Fin 4 → ℝ := ![-3 * δ₀, r₁ / 4, -17 / 16, y₀ - δ_y]
  let iloP : Fin 4 → ℝ := ![-2 * δ₀, 3 / 4 * r₁, -33 / 32, y₀ - δ_y / 2]
  let ihiP : Fin 4 → ℝ := ![2 * δ₀, 104 / 100, -11 / 128, y₀ + δ_y / 2]
  let hiP : Fin 4 → ℝ := ![3 * δ₀, 108 / 100, -5 / 64, y₀ + δ_y]
  obtain ⟨Ep, hEp_cd, hEp_scd, hEp_oth, hEp_mv, hEp_mono, hEp_out⟩ :=
    exists_euc4_boxSlide (1 : Fin 4) loP iloP ihiP hiP
      (fun j => by fin_cases j <;> dsimp [loP, iloP] <;> linarith)
      (fun j => by fin_cases j <;> dsimp [iloP, ihiP] <;> linarith)
      (fun j => by fin_cases j <;> dsimp [ihiP, hiP] <;> linarith)
      (p := 3 / 4 * r₁) (q := 104 / 100)
      ⟨by dsimp [iloP]; linarith, by dsimp [ihiP]; linarith⟩
      ⟨by dsimp [iloP]; linarith, by dsimp [ihiP]; linarith⟩
  let loN : Fin 4 → ℝ := ![-3 * δ₀, -(108 / 100), -17 / 16, y₀ - δ_y]
  let iloN : Fin 4 → ℝ := ![-2 * δ₀, -(104 / 100), -33 / 32, y₀ - δ_y / 2]
  let ihiN : Fin 4 → ℝ := ![2 * δ₀, -(3 / 4 * r₁), -11 / 128, y₀ + δ_y / 2]
  let hiN : Fin 4 → ℝ := ![3 * δ₀, -(r₁ / 4), -5 / 64, y₀ + δ_y]
  obtain ⟨En, hEn_cd, hEn_scd, hEn_oth, hEn_mv, hEn_mono, hEn_out⟩ :=
    exists_euc4_boxSlide (1 : Fin 4) loN iloN ihiN hiN
      (fun j => by fin_cases j <;> dsimp [loN, iloN] <;> linarith)
      (fun j => by fin_cases j <;> dsimp [iloN, ihiN] <;> linarith)
      (fun j => by fin_cases j <;> dsimp [ihiN, hiN] <;> linarith)
      (p := -(3 / 4 * r₁)) (q := -(104 / 100))
      ⟨by dsimp [iloN]; linarith, by dsimp [ihiN]; linarith⟩
      ⟨by dsimp [iloN]; linarith, by dsimp [ihiN]; linarith⟩
  -- Step 2: Build the `x`-push (`-3/32 ↦ -33/32`, supported in `x ∈ [-17/16, -11/128]`):
  let loX : Fin 4 → ℝ := ![-2 * δ₀, -(106 / 100), -17 / 16, y₀ - δ_y]
  let iloX : Fin 4 → ℝ := ![-δ₀, -(101 / 100), -33 / 32, y₀ - δ_y / 2]
  let ihiX : Fin 4 → ℝ := ![δ₀, 101 / 100, -3 / 32, y₀ + δ_y / 2]
  let hiX : Fin 4 → ℝ := ![2 * δ₀, 106 / 100, -11 / 128, y₀ + δ_y]
  obtain ⟨Px, hPx_cd, hPx_scd, hPx_oth, hPx_mv, _, hPx_out⟩ :=
    exists_euc4_boxSlide (2 : Fin 4) loX iloX ihiX hiX
      (fun j => by fin_cases j <;> dsimp [loX, iloX] <;> linarith)
      (fun j => by fin_cases j <;> dsimp [iloX, ihiX] <;> linarith)
      (fun j => by fin_cases j <;> dsimp [ihiX, hiX] <;> linarith)
      (p := -3 / 32) (q := -33 / 32)
      ⟨by dsimp [iloX]; norm_num, by dsimp [ihiX]; norm_num⟩
      ⟨by dsimp [iloX]; norm_num, by dsimp [ihiX]; norm_num⟩
  -- Compose in sheared coordinates and conjugate by `symShearB`:
  let G_sh : Euc4 ≃ₜ Euc4 := (Ep.trans En).trans Px
  let Φ : Euc4 ≃ₜ Euc4 := (symShearB.symm.trans G_sh).trans symShearB
  -- Enclosing compact box in sheared coordinates:
  let B_sh : Set Euc4 := {u : Euc4 |
    -3 * δ₀ ≤ u 0 ∧ u 0 ≤ 3 * δ₀ ∧
    -(108 / 100) ≤ u 1 ∧ u 1 ≤ 108 / 100 ∧
    -17 / 16 ≤ u 2 ∧ u 2 ≤ -5 / 64 ∧
    y₀ - δ_y ≤ u 3 ∧ u 3 ≤ y₀ + δ_y}
  have hBsh_cpt : IsCompact B_sh := by
    have hEq : B_sh = (EuclideanSpace.equiv (Fin 4) ℝ).symm ''
        Set.pi Set.univ (![Set.Icc (-3 * δ₀) (3 * δ₀), Set.Icc (-(108 / 100)) (108 / 100),
          Set.Icc (-17 / 16) (-5 / 64), Set.Icc (y₀ - δ_y) (y₀ + δ_y)]) := by
      ext u; constructor
      · rintro ⟨h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h⟩
        refine ⟨u.ofLp, fun j _ => by fin_cases j <;> exact ⟨‹_›, ‹_›⟩, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        have h0 := hf 0 (Set.mem_univ _); have h1 := hf 1 (Set.mem_univ _)
        have h2 := hf 2 (Set.mem_univ _); have h3 := hf 3 (Set.mem_univ _)
        exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
    rw [hEq]
    exact (isCompact_univ_pi fun j : Fin 4 => by fin_cases j <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous
  let K_rib : Set Euc4 := symShearB '' B_sh
  have hK_cpt : IsCompact K_rib := hBsh_cpt.image symShearB.continuous
  have hsymZ_bounds_ext : ∀ x : ℝ, -17 / 16 ≤ x → x ≤ -5 / 64 →
      -17 / 16 ≤ symZ0Curve x ∧ symZ0Curve x ≤ -1 / 2 := fun x hlo hhi =>
    symZ0Curve_bounds_neg hlo (by linarith)
  have hK_ball2 : K_rib ⊆ Metric.ball (0 : Euc4) 2 := by
    rintro _ ⟨u, ⟨h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hz0_c := hsymZ_bounds_ext (u 2) h2l h2h
    have hz0_abs : |u 0 + symZ0Curve (u 2)| ≤ 37 / 32 := by
      rw [abs_le]; constructor <;> linarith
    have hu1_abs : |u 1| ≤ 108 / 100 := abs_le.mpr ⟨h1l, h1h⟩
    have hu2_abs : |u 2| ≤ 17 / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hu3_abs : |u 3| ≤ 1 / 64 := abs_le.mpr ⟨by linarith [(abs_le.mp hy₀).1], by linarith [(abs_le.mp hy₀).2]⟩
    have hnsq : ‖symShearB u‖ ^ 2 < 4 := by
      change ‖(WithLp.toLp 2 ![u 0 + symZ0Curve (u 2), u 1, u 2, u 3] : Euc4)‖ ^ 2 < 4
      rw [norm_sq_toLp4]
      have s0 := sq_le_sq_of_abs_le hz0_abs
      have s1 := sq_le_sq_of_abs_le hu1_abs
      have s2 := sq_le_sq_of_abs_le hu2_abs
      have s3 := sq_le_sq_of_abs_le hu3_abs
      linarith
    nlinarith [norm_nonneg (symShearB u)]
  have hK_props : ∀ z ∈ K_rib, z 0 ≤ -1 / 4 ∧ z 2 ≤ -5 / 64 ∧ |z 3 - y₀| ≤ δ_y ∧
      |z 0 - symZ0Curve (z 2)| ≤ 3 * δ₀ := by
    rintro _ ⟨u, ⟨h0l, h0h, _, _, h2l, h2h, h3l, h3h⟩, rfl⟩
    have hz0_c := hsymZ_bounds_ext (u 2) h2l h2h
    refine ⟨by change u 0 + symZ0Curve (u 2) ≤ -1 / 4; linarith,
      by change u 2 ≤ -5 / 64; linarith,
      by change |u 3 - y₀| ≤ δ_y; rw [abs_le]; constructor <;> linarith,
      by change |(u 0 + symZ0Curve (u 2)) - symZ0Curve (u 2)| ≤ 3 * δ₀
         rw [add_sub_cancel_right, abs_le]; exact ⟨by linarith, h0h⟩⟩
  have hG_out : ∀ u : Euc4, u ∉ B_sh → G_sh u = u ∧ G_sh.symm u = u := fun u hu => by
    have hout_coord :
        (u 0 ≤ -3 * δ₀ ∨ 3 * δ₀ ≤ u 0) ∨
        (u 1 ≤ -(108 / 100) ∨ 108 / 100 ≤ u 1) ∨
        (u 2 ≤ -17 / 16 ∨ -5 / 64 ≤ u 2) ∨
        (u 3 ≤ y₀ - δ_y ∨ y₀ + δ_y ≤ u 3) := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨⟨h0l, h0h⟩, ⟨h1l, h1h⟩, ⟨h2l, h2h⟩, ⟨h3l, h3h⟩⟩
      exact hu ⟨h0l.le, h0h.le, h1l.le, h1h.le, h2l.le, h2h.le, h3l.le, h3h.le⟩
    have hcases : (∃ j, u j ≤ loP j ∨ hiP j ≤ u j) ∧ (∃ j, u j ≤ loN j ∨ hiN j ≤ u j) ∧
        (∃ j, u j ≤ loX j ∨ hiX j ≤ u j) := by
      rcases hout_coord with h0 | h1 | h2 | h3
      · exact ⟨⟨(0 : Fin 4), h0⟩, ⟨(0 : Fin 4), h0⟩,
          ⟨(0 : Fin 4), by rcases h0 with h | h <;> [left; right] <;> dsimp [loX, hiX] <;> linarith⟩⟩
      · exact ⟨⟨(1 : Fin 4), by rcases h1 with h | h <;> [left; right] <;> dsimp [loP, hiP] <;> linarith⟩,
          ⟨(1 : Fin 4), by rcases h1 with h | h <;> [left; right] <;> dsimp [loN, hiN] <;> linarith⟩,
          ⟨(1 : Fin 4), by rcases h1 with h | h <;> [left; right] <;> dsimp [loX, hiX] <;> linarith⟩⟩
      · exact ⟨⟨(2 : Fin 4), by rcases h2 with h | h <;> [left; right] <;> dsimp [loP, hiP] <;> linarith⟩,
          ⟨(2 : Fin 4), by rcases h2 with h | h <;> [left; right] <;> dsimp [loN, hiN] <;> linarith⟩,
          ⟨(2 : Fin 4), by rcases h2 with h | h <;> [left; right] <;> dsimp [loX, hiX] <;> linarith⟩⟩
      · exact ⟨⟨(3 : Fin 4), h3⟩, ⟨(3 : Fin 4), h3⟩, ⟨(3 : Fin 4), h3⟩⟩
    exact ⟨by change Px (En (Ep u)) = u; rw [(hEp_out u hcases.1).1, (hEn_out u hcases.2.1).1, (hPx_out u hcases.2.2).1],
      by change Ep.symm (En.symm (Px.symm u)) = u; rw [(hPx_out u hcases.2.2).2, (hEn_out u hcases.2.1).2, (hEp_out u hcases.1).2]⟩
  have hΦ_out : ∀ z : Euc4, z ∉ K_rib → Φ z = z ∧ Φ.symm z = z := fun z hz => by
    have hu : symShearB.symm z ∉ B_sh := fun h => hz ⟨symShearB.symm z, h, symShearB.apply_symm_apply z⟩
    exact ⟨by change symShearB (G_sh (symShearB.symm z)) = z; rw [(hG_out _ hu).1, symShearB.apply_symm_apply],
      by change symShearB (G_sh.symm (symShearB.symm z)) = z; rw [(hG_out _ hu).2, symShearB.apply_symm_apply]⟩
  have hsc1_le_one : ∀ q : SphereS2, |symCore ε q.1 1| ≤ 1 := fun q => by
    have hsq := sphereS2_coord_sq_sum q
    have hz_le : |q.1 2| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)])
    have hb := symB2_bounds (q.1 2)
    change |(1 - symB2 (q.1 2)) * q.1 2 + ε * (symB2 (q.1 2) * symSign (q.1 2))| ≤ 1
    calc _ ≤ |(1 - symB2 (q.1 2)) * q.1 2| + |ε * (symB2 (q.1 2) * symSign (q.1 2))| := abs_add_le _ _
      _ = (1 - symB2 (q.1 2)) * |q.1 2| + ε * symB2 (q.1 2) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hε0,
            abs_of_nonneg hb.1, abs_symSign, mul_one]
      _ ≤ (1 - symB2 (q.1 2)) * 1 + 1 * symB2 (q.1 2) := by nlinarith
      _ = 1 := by ring
  refine ⟨K_rib, Φ, hK_cpt, hK_ball2, hK_props,
    contDiff_symShearB.comp ((hPx_cd.comp (hEn_cd.comp hEp_cd)).comp contDiff_symShearB_symm),
    contDiff_symShearB.comp ((hEp_scd.comp (hEn_scd.comp hPx_scd)).comp contDiff_symShearB_symm),
    hΦ_out, ?_, ?_⟩
  · -- Claim 1: Cap `{|z₀ + 1| ≤ 3 δ₀, z₂ = -3/32, |z₃ - y₀| ≤ δ_y / 2}` avoids `symCore ε`:
    intro z hz0 hz2 hz3 q hEq
    set u : Euc4 := symShearB.symm z
    have hu2 : u 2 = -3 / 32 := by simpa [u, symShearB] using hz2
    have hu0 : u 0 = z 0 + 1 := by
      change z 0 - symZ0Curve (z 2) = z 0 + 1
      rw [hz2, symZ0Curve_eq_neg_one (by norm_num)]; ring
    have hu3 : u 3 = z 3 := rfl
    set u1 : Euc4 := Ep u
    set u2 : Euc4 := En u1
    set u3 : Euc4 := Px u2
    have hΦz : Φ z = symShearB u3 := rfl
    have hu1_0 : u1 0 = u 0 := (hEp_oth u 0 (by decide)).1
    have hu1_2 : u1 2 = -3 / 32 := by rw [(hEp_oth u 2 (by decide)).1, hu2]
    have hu1_3 : u1 3 = u 3 := (hEp_oth u 3 (by decide)).1
    have hu2_0 : u2 0 = u 0 := by rw [(hEn_oth u1 0 (by decide)).1, hu1_0]
    have hu2_2 : u2 2 = -3 / 32 := by rw [(hEn_oth u1 2 (by decide)).1, hu1_2]
    have hu2_3 : u2 3 = u 3 := by rw [(hEn_oth u1 3 (by decide)).1, hu1_3]
    have hu3_0 : u3 0 = u 0 := by rw [(hPx_oth u2 0 (by decide)).1, hu2_0]
    have hu3_1 : u3 1 = u2 1 := (hPx_oth u2 1 (by decide)).1
    have hu3_3 : u3 3 = u 3 := by rw [(hPx_oth u2 3 (by decide)).1, hu2_3]
    have hc0 : u3 0 + symZ0Curve (u3 2) = symCore ε q.1 0 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 0) hEq
    have hc1 : u3 1 = symCore ε q.1 1 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 1) hEq
    have hc2 : u3 2 = symCore ε q.1 2 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 2) hEq
    have hc3 : u3 3 = symCore ε q.1 3 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 3) hEq
    have hq3_small : |symCore ε q.1 3| < 1 / 64 := by
      rw [← hc3, hu3_3, hu3]
      have h1 := abs_le.mp hz3
      have h2 := abs_le.mp hy₀
      rw [abs_lt]; constructor <;> linarith
    have hqy_le : |q.1 1| ≤ 3 / 4 := by
      by_contra hgt; push Not at hgt
      by_cases h13 : |q.1 1| ≤ 13 / 16
      · have := symCore_3_of_y_le' (ε := ε) h13; rw [this] at hq3_small; linarith
      · push Not at h13
        have hb1y : symB1 (q.1 1) = 1 := symB1_eq_one h13.le
        have hsc2 : symCore ε q.1 2 = -1 := by simp [symCore, hb1y]
        have hqz : |q.1 2| < 23 / 32 := sphereS2_z_small_of_y_ge (by linarith)
        have hsc0 : symCore ε q.1 0 = q.1 0 := symCore_0_of_z_le' (by linarith)
        have hq0_sq : q.1 0 ^ 2 < (5 / 8 : ℝ) ^ 2 := by
          have hsq := sphereS2_coord_sq_sum q
          have hy2 := sq_lt_sq_of_lt_abs (by norm_num : (0 : ℝ) ≤ 13 / 16) h13
          linarith [sq_nonneg (q.1 2)]
        have hq0_gt : -(5 / 8 : ℝ) < q.1 0 := (abs_lt.mp (abs_lt_of_sq_lt (by norm_num) hq0_sq)).1
        have hzu3 : symZ0Curve (u3 2) = -1 := by
          rw [hc2, hsc2]; unfold symZ0Curve; simp [symB1Sq]
        rw [hu3_0, hzu3, hsc0, hu0] at hc0
        have := (abs_le.mp hz0).2
        linarith
    have hsc2 : symCore ε q.1 2 = q.1 0 := symCore_2_of_y_le' hqy_le
    have hsc3 : symCore ε q.1 3 = q.1 1 := symCore_3_of_y_le' (by linarith)
    have hq1_near : |q.1 1 - y₀| ≤ δ_y := by
      rw [← hsc3, ← hc3, hu3_3, hu3]; linarith
    have hq0_eq : q.1 0 = u3 2 := by rw [← hsc2, hc2]
    have hu0_small : |u 0| < δ₀ / 2 := by
      have hm := hmargin q hq1_near
      rw [hq0_eq, ← hc0, hu3_0] at hm
      simpa using hm
    have hu2_1_le : |u2 1| ≤ 1 := by rw [← hu3_1, hc1]; exact hsc1_le_one q
    have hu3_2 : u3 2 = -33 / 32 := by
      refine hPx_mv u2 (fun j hj => ?_) hu2_2
      fin_cases j
      · dsimp [iloX, ihiX]; rw [hu2_0]; have := abs_lt.mp hu0_small; constructor <;> linarith
      · dsimp [iloX, ihiX]; have := abs_le.mp hu2_1_le; constructor <;> linarith
      · exact absurd rfl hj
      · dsimp [iloX, ihiX]; rw [hu2_3, hu3]; have := abs_le.mp hz3; constructor <;> linarith
    have hq0_ge : -1 ≤ q.1 0 := by
      have hsq := sphereS2_coord_sq_sum q
      nlinarith only [hsq, sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
    linarith
  · -- Claim 2: Hollow cylinder wall `{z₂ ∈ [-3/32, -3/64], |z₃ - y₀| ≤ δ_y / 2, (z₀ + 1)² + z₁² ≥ r₁²}` avoids `symCore ε`:
    intro z hz2_lo hz2_hi hz3 hwall q hEq
    set u : Euc4 := symShearB.symm z
    have hu2 : u 2 = z 2 := rfl
    have hu0 : u 0 = z 0 + 1 := by
      change z 0 - symZ0Curve (z 2) = z 0 + 1
      rw [symZ0Curve_eq_neg_one (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
    have hu1 : u 1 = z 1 := rfl
    have hu3 : u 3 = z 3 := rfl
    set u1 : Euc4 := Ep u
    set u2 : Euc4 := En u1
    set u3 : Euc4 := Px u2
    have hΦz : Φ z = symShearB u3 := rfl
    have hu1_0 : u1 0 = u 0 := (hEp_oth u 0 (by decide)).1
    have hu1_2 : u1 2 = u 2 := (hEp_oth u 2 (by decide)).1
    have hu1_3 : u1 3 = u 3 := (hEp_oth u 3 (by decide)).1
    have hu2_0 : u2 0 = u 0 := by rw [(hEn_oth u1 0 (by decide)).1, hu1_0]
    have hu2_2 : u2 2 = u 2 := by rw [(hEn_oth u1 2 (by decide)).1, hu1_2]
    have hu2_3 : u2 3 = u 3 := by rw [(hEn_oth u1 3 (by decide)).1, hu1_3]
    have hu3_0 : u3 0 = u 0 := by rw [(hPx_oth u2 0 (by decide)).1, hu2_0]
    have hu3_1 : u3 1 = u2 1 := (hPx_oth u2 1 (by decide)).1
    have hu3_3 : u3 3 = u 3 := by rw [(hPx_oth u2 3 (by decide)).1, hu2_3]
    have hc0 : u3 0 + symZ0Curve (u3 2) = symCore ε q.1 0 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 0) hEq
    have hc1 : u3 1 = symCore ε q.1 1 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 1) hEq
    have hc2 : u3 2 = symCore ε q.1 2 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 2) hEq
    have hc3 : u3 3 = symCore ε q.1 3 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 3) hEq
    have hq3_small : |symCore ε q.1 3| < 1 / 64 := by
      rw [← hc3, hu3_3, hu3]
      have h1 := abs_le.mp hz3; have h2 := abs_le.mp hy₀
      rw [abs_lt]; constructor <;> linarith
    by_cases hu0_big : 2 * δ₀ ≤ |u 0|
    · -- Outside `Px`'s `u₀`-support `[-2 δ₀, 2 δ₀]`, so `Px u2 = u2` and `u3 2 = z 2 ∈ [-3/32, -3/64]`:
      have hPx_fix : u3 = u2 := (hPx_out u2 ⟨(0 : Fin 4), by
        dsimp [loX, hiX]; rw [hu2_0]
        rcases le_abs.mp hu0_big with h | h
        · right; linarith
        · left; linarith⟩).1
      have hu3_2 : u3 2 = z 2 := by rw [hPx_fix, hu2_2, hu2]
      have hqy_le : |q.1 1| ≤ 3 / 4 := by
        by_contra hgt; push Not at hgt
        by_cases h13 : |q.1 1| ≤ 13 / 16
        · have := symCore_3_of_y_le' (ε := ε) h13; rw [this] at hq3_small; linarith
        · push Not at h13
          have hb1y : symB1 (q.1 1) = 1 := symB1_eq_one h13.le
          have hsc2 : symCore ε q.1 2 = -1 := by simp [symCore, hb1y]
          linarith [hc2, hu3_2, hsc2]
      have hsc2 : symCore ε q.1 2 = q.1 0 := symCore_2_of_y_le' hqy_le
      have hsc3 : symCore ε q.1 3 = q.1 1 := symCore_3_of_y_le' (by linarith)
      have hq1_near : |q.1 1 - y₀| ≤ δ_y := by rw [← hsc3, ← hc3, hu3_3, hu3]; linarith
      have hm := hmargin q hq1_near
      have hq0_eq : q.1 0 = u3 2 := by rw [← hsc2, hc2]
      rw [hq0_eq, ← hc0, hu3_0] at hm
      have hu0_sm : |u 0| < δ₀ / 2 := by simpa using hm
      linarith
    · -- `|u 0| < 2 * δ₀ ≤ r₁ / 4`, so `|u 1| > (3/4) * r₁`:
      push Not at hu0_big
      have hu1_big : 3 / 4 * r₁ < |u 1| := by
        have h0sq : u 0 ^ 2 < (r₁ / 4) ^ 2 := by
          have hab := abs_lt.mp hu0_big
          nlinarith only [hab.1, hab.2, hδ₀_r₁, hr₁_pos]
        have h1sq : (3 / 4 * r₁) ^ 2 < u 1 ^ 2 := by
          have hr1_sq : (3 / 4 * r₁) ^ 2 + (r₁ / 4) ^ 2 ≤ r₁ ^ 2 := by nlinarith only [hr₁_pos]
          rw [← hu0, ← hu1] at hwall
          linarith only [hwall, h0sq, hr1_sq]
        by_contra hle; push Not at hle
        have hsqle := sq_le_sq_of_abs_le hle
        linarith only [h1sq, hsqle]
      by_cases hx_in : z 2 ≤ -11 / 128
      · -- `z 2 ∈ [-3/32, -11/128]` is inside the core of `Ep`/`En`, so `|u3 1| > 104/100 > 1`, contradicting `|symCore ε q 1| ≤ 1`:
        have hle1 := hsc1_le_one q
        rw [← hc1, hu3_1] at hle1
        rcases lt_or_gt_of_ne (show u 1 ≠ 0 by intro h; rw [h, abs_zero] at hu1_big; linarith only [hu1_big, hr₁_pos]) with hneg | hpos
        · have hu1_lt : u 1 < -(3 / 4 * r₁) := by rw [abs_of_neg hneg] at hu1_big; linarith only [hu1_big]
          have hEp_fix : u1 = u := (hEp_out u ⟨(1 : Fin 4), Or.inl (by dsimp [loP]; linarith only [hu1_lt, hr₁_pos])⟩).1
          let u' : Euc4 := WithLp.toLp 2 ![u 0, -(3 / 4 * r₁), u 2, u 3]
          have hEn_u' : En u' 1 = -(104 / 100) := hEn_mv u' (fun j hj => by
            fin_cases j
            · dsimp [iloN, ihiN, u']; have h := abs_lt.mp hu0_big; exact ⟨by linarith only [h.1], h.2.le⟩
            · exact absurd rfl hj
            · dsimp [iloN, ihiN, u']; rw [hu2]; exact ⟨by linarith only [hz2_lo], hx_in⟩
            · dsimp [iloN, ihiN, u']; rw [hu3]; have h := abs_le.mp hz3
              exact ⟨by linarith only [h.1], by linarith only [h.2]⟩) rfl
          have hlt : u2 1 < -(104 / 100) := by
            rw [← hEn_u']
            exact hEn_mono u1 u' (fun j hj => by fin_cases j <;> simp [hEp_fix, u'] at hj ⊢) (by simpa [hEp_fix, u'] using hu1_lt)
          have h := (abs_le.mp hle1).1; linarith only [h, hlt]
        · have hu1_gt : 3 / 4 * r₁ < u 1 := by rw [abs_of_pos hpos] at hu1_big; linarith only [hu1_big]
          let u' : Euc4 := WithLp.toLp 2 ![u 0, 3 / 4 * r₁, u 2, u 3]
          have hEp_u' : Ep u' 1 = 104 / 100 := hEp_mv u' (fun j hj => by
            fin_cases j
            · dsimp [iloP, ihiP, u']; have h := abs_lt.mp hu0_big; exact ⟨by linarith only [h.1], h.2.le⟩
            · exact absurd rfl hj
            · dsimp [iloP, ihiP, u']; rw [hu2]; exact ⟨by linarith only [hz2_lo], hx_in⟩
            · dsimp [iloP, ihiP, u']; rw [hu3]; have h := abs_le.mp hz3
              exact ⟨by linarith only [h.1], by linarith only [h.2]⟩) rfl
          have hgt : 104 / 100 < u1 1 := by
            rw [← hEp_u']
            exact hEp_mono u' u (fun j hj => by fin_cases j <;> simp [u'] at hj ⊢) (by simpa [u'] using hu1_gt)
          have hEn_fix : u2 = u1 := (hEn_out u1 ⟨(1 : Fin 4), Or.inr (by dsimp [hiN]; linarith only [hgt, hr₁_pos])⟩).1
          rw [hEn_fix] at hle1
          have h := (abs_le.mp hle1).2; linarith only [h, hgt]
      · -- `z 2 ∈ (-1/16, -3/64]`: `Px` fixes `u2`, so `u3 2 = z 2 ∈ (-1/16, -3/64]`, forcing `|symCore ε q 1| = ε`,
        -- while `Ep`/`En` preserve `|u2 1| > r₁ / 4 ≥ ε` by monotonicity!
        push Not at hx_in
        have hPx_fix : u3 = u2 := (hPx_out u2 ⟨(2 : Fin 4), Or.inr (by dsimp [hiX]; rw [hu2_2, hu2]; exact hx_in.le)⟩).1
        have hu3_2 : u3 2 = z 2 := by rw [hPx_fix, hu2_2, hu2]
        have hqy_le : |q.1 1| ≤ 3 / 4 := by
          by_contra hgt; push Not at hgt
          by_cases h13 : |q.1 1| ≤ 13 / 16
          · have h := symCore_3_of_y_le' (ε := ε) h13; rw [h] at hq3_small; linarith only [hq3_small, hgt]
          · push Not at h13
            have hb1y : symB1 (q.1 1) = 1 := symB1_eq_one h13.le
            have hsc2 : symCore ε q.1 2 = -1 := by simp [symCore, hb1y]
            linarith only [hc2, hu3_2, hsc2, hz2_lo]
        have hsc2 : symCore ε q.1 2 = q.1 0 := symCore_2_of_y_le' hqy_le
        have hsc3 : symCore ε q.1 3 = q.1 1 := symCore_3_of_y_le' (by linarith only [hqy_le])
        have hq0_sm : |q.1 0| ≤ 11 / 128 := by
          rw [← hsc2, ← hc2, hu3_2, abs_le]; exact ⟨by linarith only [hx_in], by linarith only [hz2_hi]⟩
        have hq1_sm : |q.1 1| < 1 / 64 := by rwa [← hsc3]
        have hq2_ge : 7 / 8 ≤ |q.1 2| := by
          have hsq := sphereS2_coord_sq_sum q
          have s0 := sq_le_sq_of_abs_le hq0_sm
          have s1 := sq_le_sq_of_abs_le hq1_sm.le
          have h2sq : (7 / 8 : ℝ) ^ 2 ≤ q.1 2 ^ 2 := by linarith only [hsq, s0, s1]
          by_contra hlt; push Not at hlt
          have hab := abs_lt.mp hlt
          nlinarith only [h2sq, hab.1, hab.2]
        have hsc1_eq : |symCore ε q.1 1| = ε := by
          have hb2 := symB2_eq_one hq2_ge
          change |(1 - symB2 (q.1 2)) * q.1 2 + ε * (symB2 (q.1 2) * symSign (q.1 2))| = ε
          rw [hb2, sub_self, zero_mul, zero_add, one_mul, abs_mul, abs_of_pos hε0, abs_symSign, mul_one]
        rw [← hc1, hu3_1] at hsc1_eq
        rcases lt_or_gt_of_ne (show u 1 ≠ 0 by intro h; rw [h, abs_zero] at hu1_big; linarith only [hu1_big, hr₁_pos]) with hneg | hpos
        · have hu1_lt : u 1 < -(r₁ / 4) := by rw [abs_of_neg hneg] at hu1_big; linarith only [hu1_big, hr₁_pos]
          have hEp_fix : u1 = u := (hEp_out u ⟨(1 : Fin 4), Or.inl (by dsimp [loP]; linarith only [hu1_lt, hr₁_pos])⟩).1
          let u' : Euc4 := WithLp.toLp 2 ![u 0, -(r₁ / 4), u 2, u 3]
          have hEn_u' : En u' = u' := (hEn_out u' ⟨(1 : Fin 4), Or.inr (by dsimp [hiN, u']; exact le_rfl)⟩).1
          have hlt : u2 1 < -(r₁ / 4) := by
            have h1 := hEn_mono u1 u' (fun j hj => by fin_cases j <;> simp [hEp_fix, u'] at hj ⊢) (by simpa [hEp_fix, u'] using hu1_lt)
            simpa [hEn_u', u'] using h1
          have h := (abs_le.mp hsc1_eq.le).1; linarith only [h, hlt, hr₁_lo]
        · have hu1_gt : r₁ / 4 < u 1 := by rw [abs_of_pos hpos] at hu1_big; linarith only [hu1_big, hr₁_pos]
          let u' : Euc4 := WithLp.toLp 2 ![u 0, r₁ / 4, u 2, u 3]
          have hEp_u' : Ep u' = u' := (hEp_out u' ⟨(1 : Fin 4), Or.inl (by dsimp [loP, u']; exact le_rfl)⟩).1
          have hgt : r₁ / 4 < u1 1 := by
            have h1 := hEp_mono u' u (fun j hj => by fin_cases j <;> simp [u'] at hj ⊢) (by simpa [u'] using hu1_gt)
            simpa [hEp_u', u'] using h1
          have hEn_fix : u2 = u1 := (hEn_out u1 ⟨(1 : Fin 4), Or.inr (by dsimp [hiN]; linarith only [hgt, hr₁_pos])⟩).1
          rw [hEn_fix] at hsc1_eq
          have h := (abs_le.mp hsc1_eq.le).2; linarith only [h, hgt, hr₁_lo]

/-- **4D A-Side Ribbon Push-Off Diffeomorphism (`swarmW13_exists_ribPushoffA_euc4`)**:
Immediate isometric `symSwap4D`-conjugate of `swarmW13_exists_ribPushoffB_euc4`! -/
theorem swarmW13_exists_ribPushoffA_euc4 {ε r₁ δ₀ z₀ δ_z : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hr₁_lo : 4 * ε ≤ r₁) (hr₁_hi : r₁ ≤ 1 / 4)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 32) (hδ₀_r₁ : δ₀ ≤ r₁ / 8)
    (hz₀ : |z₀| ≤ 1 / 128) (hδz_pos : 0 < δ_z) (hδz_le : δ_z ≤ 1 / 128)
    (hmargin : ∀ q : SphereS2, |q.1 2 - z₀| ≤ δ_z → |symCore ε q.1 2 - symZ0Curve (q.1 0)| < δ₀ / 2) :
    ∃ (K_rib : Set Euc4) (Φ : Euc4 ≃ₜ Euc4),
      IsCompact K_rib ∧
      K_rib ⊆ Metric.ball (0 : Euc4) 2 ∧
      (∀ z ∈ K_rib, z 2 ≤ -1 / 4 ∧ z 0 ≤ -5 / 64 ∧ |z 1 - z₀| ≤ δ_z ∧
        |z 2 - symZ0Curve (z 0)| ≤ 3 * δ₀) ∧
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ z : Euc4, z ∉ K_rib → Φ z = z ∧ Φ.symm z = z) ∧
      (∀ z : Euc4, |z 2 + 1| ≤ 3 * δ₀ → z 0 = -3 / 32 → |z 1 - z₀| ≤ δ_z / 2 →
        ∀ q : SphereS2, Φ z ≠ symCore ε q.1) ∧
      (∀ z : Euc4, -3 / 32 ≤ z 0 → z 0 ≤ -5 / 64 → |z 1 - z₀| ≤ δ_z / 2 →
        r₁ ^ 2 ≤ (z 2 + 1) ^ 2 + z 3 ^ 2 →
        ∀ q : SphereS2, Φ z ≠ symCore ε q.1) := by
  have hmargin' : ∀ q : SphereS2, |q.1 1 - z₀| ≤ δ_z →
      |symCore ε q.1 0 - symZ0Curve (q.1 0)| < δ₀ / 2 := fun q hq => by
    let q' : SphereS2 := ⟨WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
        have := sphereS2_coord_sq_sum q; linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)]⟩
    have hm := hmargin q' (by simpa [q'] using hq)
    have hEq0 : symCore ε q'.1 2 = symCore ε q.1 0 := by simp [symCore, q']
    simpa [q', hEq0] using hm
  obtain ⟨KB, ΦB, hKB_cpt, hKB_b2, hKB_p, hΦB_cd, hΦB_scd, hΦB_out, hΦB_cap, hΦB_wall⟩ :=
    swarmW13_exists_ribPushoffB_euc4 hε0 hε1 hr₁_lo hr₁_hi hδ₀_pos hδ₀_le hδ₀_r₁ hz₀ hδz_pos hδz_le hmargin'
  have hq_swap : ∀ (q : SphereS2), ∃ q' : SphereS2, symSwap4D (symCore ε q.1) = symCore ε q'.1 := fun q => by
    refine ⟨⟨WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1], ?_⟩, symSwap4D_symCore ε q.1⟩
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
      have := sphereS2_coord_sq_sum q; linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)]
  refine ⟨symSwap4D '' KB, (symSwap4D.trans ΦB).trans symSwap4D,
    hKB_cpt.image symSwap4D.continuous,
    by rintro _ ⟨w, hw, rfl⟩; rw [Metric.mem_ball, dist_zero_right, symSwap4D_norm]
       have hwb := Metric.mem_ball.mp (hKB_b2 hw); rwa [dist_zero_right] at hwb,
    by rintro _ ⟨w, hw, rfl⟩; exact hKB_p w hw,
    contDiff_symSwap4D.comp (hΦB_cd.comp contDiff_symSwap4D),
    contDiff_symSwap4D.comp (hΦB_scd.comp contDiff_symSwap4D),
    fun z hz => by
      have hw : symSwap4D z ∉ KB := fun h => hz ⟨symSwap4D z, h, symSwap4D_invol z⟩
      exact ⟨by change symSwap4D (ΦB (symSwap4D z)) = z; rw [(hΦB_out _ hw).1, symSwap4D_invol],
        by change symSwap4D (ΦB.symm (symSwap4D z)) = z; rw [(hΦB_out _ hw).2, symSwap4D_invol]⟩,
    fun z hz2 hz0 hz1 q hEq => ?_,
    fun z hz0_lo hz0_hi hz1 hwall q hEq => ?_⟩
  · obtain ⟨q', hq'⟩ := hq_swap q
    have h1 := congrArg symSwap4D hEq
    change symSwap4D (symSwap4D (ΦB (symSwap4D z))) = symSwap4D (symCore ε q.1) at h1
    rw [symSwap4D_invol, hq'] at h1
    exact hΦB_cap (symSwap4D z) hz2 hz0 hz1 q' h1
  · obtain ⟨q', hq'⟩ := hq_swap q
    have h1 := congrArg symSwap4D hEq
    change symSwap4D (symSwap4D (ΦB (symSwap4D z))) = symSwap4D (symCore ε q.1) at h1
    rw [symSwap4D_invol, hq'] at h1
    exact hΦB_wall (symSwap4D z) hz0_lo hz0_hi hz1 hwall q' h1

end RibbonPushoffEuc4

/-! ## Section 3: Local Contractible Ribbon Homotopies (`symCore_ribbon{B,A}_segHomotopy`) -/

section LocalRibbonHomotopy

/-- Half-circle arc `t ↦ (cos(π t), 0, sin(π t))` (or `y = 0` arc from `(-3/32, 0, +√(1 - (3/32)²))`
through `(-1, 0, 0)` to `(-3/32, 0, -√(1 - (3/32)²))`) on `SphereS2`! -/
def symArcAngle0 : ℝ := Real.arccos (-3 / 32)

lemma symArcAngle0_mem : symArcAngle0 ∈ Set.Ioo (Real.pi / 2) Real.pi := by
  unfold symArcAngle0
  constructor
  · rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  · rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

/-- Continuous arc on `SphereS2` in the `{y = 0}` meridian connecting the `+z` cap entry point
`(-3/32, 0, +√(1 - 9/1024))` (`t = 0`) through `(-1, 0, 0)` (`t = 1/2`) to the `-z` cap entry
point `(-3/32, 0, -√(1 - 9/1024))` (`t = 1`)! -/
def symRibArcB : C(Set.Icc (0 : ℝ) 1, SphereS2) where
  toFun t :=
    let θ := symArcAngle0 + 2 * (Real.pi - symArcAngle0) * t.1
    ⟨WithLp.toLp 2 ![Real.cos θ, 0, Real.sin θ], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![Real.cos θ, 0, Real.sin θ] : Euc 3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, 0, Real.sin θ] : Euc 3)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    let θf : Set.Icc (0 : ℝ) 1 → ℝ := fun t => symArcAngle0 + 2 * (Real.pi - symArcAngle0) * t.1
    have hθ : Continuous θf := continuous_const.add (continuous_const.mul continuous_subtype_val)
    have heq : (fun t : Set.Icc (0 : ℝ) 1 => (WithLp.toLp 2 ![Real.cos (θf t), 0, Real.sin (θf t)] : Euc 3)) =
        fun t => WithLp.toLp 2 (fun i : Fin 3 =>
          ![fun t => Real.cos (θf t), fun _ => (0 : ℝ), fun t => Real.sin (θf t)] i t) := by
      funext t; ext i; fin_cases i <;> rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact Real.continuous_cos.comp hθ
      · exact continuous_const
      · exact Real.continuous_sin.comp hθ)

lemma symRibArcB_zero_core (ε : ℝ) :
    symCore ε (symRibArcB swarmUnitI0).1 = WithLp.toLp 2 ![-1, ε, -3 / 32, 0] := by
  have hcos : Real.cos symArcAngle0 = -3 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin_pos : 0 < Real.sin symArcAngle0 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [symArcAngle0_mem.1, Real.pi_pos]) symArcAngle0_mem.2
  have hsin_ge : 7 / 8 ≤ |Real.sin symArcAngle0| := by
    rw [abs_of_pos hsin_pos]
    have h1 := Real.cos_sq_add_sin_sq symArcAngle0
    rw [hcos] at h1; nlinarith
  have hb1 := symB1_eq_one (by linarith : 13 / 16 ≤ |Real.sin symArcAngle0|)
  have hb2 := symB2_eq_one hsin_ge
  have hs := symSign_pos hsin_pos
  have hb1_0 := symB1_eq_zero (by norm_num : |(0 : ℝ)| ≤ 3 / 4)
  have hb2_0 := symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)
  ext i; fin_cases i <;>
    simp [symCore, symRibArcB, swarmUnitI0, hcos, hb1, hb2, hs, hb1_0, hb2_0]

lemma symRibArcB_one_core (ε : ℝ) :
    symCore ε (symRibArcB swarmUnitI1).1 = WithLp.toLp 2 ![-1, -ε, -3 / 32, 0] := by
  have hθ : symArcAngle0 + 2 * (Real.pi - symArcAngle0) = 2 * Real.pi - symArcAngle0 := by ring
  have hcos : Real.cos (2 * Real.pi - symArcAngle0) = -3 / 32 := by
    rw [Real.cos_two_pi_sub]; exact Real.cos_arccos (by norm_num) (by norm_num)
  have hsin_pos : 0 < Real.sin symArcAngle0 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [symArcAngle0_mem.1, Real.pi_pos]) symArcAngle0_mem.2
  have hsin_neg : -Real.sin symArcAngle0 < 0 := by linarith
  have hsin_ge : 7 / 8 ≤ |-Real.sin symArcAngle0| := by
    rw [abs_neg, abs_of_pos hsin_pos]
    have h1 := Real.cos_sq_add_sin_sq symArcAngle0
    have hcos0 : Real.cos symArcAngle0 = -3 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
    rw [hcos0] at h1; nlinarith
  have hb1 := symB1_eq_one (by linarith : 13 / 16 ≤ |-Real.sin symArcAngle0|)
  have hb2 := symB2_eq_one hsin_ge
  have hs := symSign_neg hsin_neg
  have hb1_0 := symB1_eq_zero (by norm_num : |(0 : ℝ)| ≤ 3 / 4)
  have hb2_0 := symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)
  ext i; fin_cases i <;>
    simp [symCore, symRibArcB, swarmUnitI1, hθ, hcos, hb1, hb2, hs, hb1_0, hb2_0]

/-- **Explicit Local Ribbon Homotopy in `ball (0 : Euc4) 2 ∩ {z₀ ≤ -1/2, z₂ ≤ -3/32}`**:
Homotopes the `2ε` vertical segment `t ↦ (-1, (1 - 2t) ε, -3/32, 0)` linearly onto the `symCore ε`
meridian arc `t ↦ symCore ε (symRibArcB t)` inside `ball (0 : Euc4) 2 ∩ {z₀ ≤ -1/2, z₂ ≤ -3/32}`
(100% disjoint from `PlaneA ∪ PlaneB ∪ ModelWhitneyQuarter` AND `M_A`)! -/
theorem symCore_ribbonB_segHomotopy {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    let γ_seg : C(Set.Icc (0 : ℝ) 1, Euc4) :=
      ⟨fun t => WithLp.toLp 2 ![-1, (1 - 2 * t.1) * ε, -3 / 32, 0], by
        have heq : (fun t : Set.Icc (0 : ℝ) 1 => (WithLp.toLp 2 ![-1, (1 - 2 * t.1) * ε, -3 / 32, 0] : Euc4)) =
            fun t => WithLp.toLp 2 (fun i : Fin 4 =>
              ![fun _ => (-1 : ℝ), fun t : Set.Icc (0 : ℝ) 1 => (1 - 2 * t.1) * ε,
                fun _ => (-3 / 32 : ℝ), fun _ => (0 : ℝ)] i t) := by funext t; ext i; fin_cases i <;> rfl
        rw [heq]
        exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact (continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul continuous_const
          · exact continuous_const
          · exact continuous_const)⟩
    let γ_arc : C(Set.Icc (0 : ℝ) 1, Euc4) :=
      ⟨fun t => symCore ε (symRibArcB t).1,
        (contDiff_symCore ε).continuous.comp (continuous_subtype_val.comp symRibArcB.continuous)⟩
    ∃ H : SwarmW09BSegHomotopy Euc4 γ_seg γ_arc,
      ∀ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        H.toContinuousMap p ∈ Metric.ball (0 : Euc4) 2 ∧
        H.toContinuousMap p 0 ≤ -1 / 2 ∧
        H.toContinuousMap p 2 ≤ -3 / 32 := by
  intro γ_seg γ_arc
  -- Convex combination `(1 - s) • γ_seg t + s • γ_arc t`:
  let Hmap : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, Euc4) :=
    ⟨fun p => (1 - p.1.1) • γ_seg p.2 + p.1.1 • γ_arc p.2,
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (γ_seg.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (γ_arc.continuous.comp continuous_snd))⟩
  have h0_eq : γ_arc swarmUnitI0 = γ_seg swarmUnitI0 := by
    change symCore ε (symRibArcB swarmUnitI0).1 = _
    rw [symRibArcB_zero_core]; ext i; fin_cases i <;> simp [γ_seg, swarmUnitI0]
  have h1_eq : γ_arc swarmUnitI1 = γ_seg swarmUnitI1 := by
    change symCore ε (symRibArcB swarmUnitI1).1 = _
    rw [symRibArcB_one_core]; ext i; fin_cases i
    · simp [γ_seg, swarmUnitI1]
    · simp [γ_seg, swarmUnitI1]; ring
    · simp [γ_seg, swarmUnitI1]
    · simp [γ_seg, swarmUnitI1]
  refine ⟨{
    toContinuousMap := Hmap
    top_eq := fun t => by simp [Hmap, swarmUnitI0]
    bot_eq := fun t => by simp [Hmap, swarmUnitI1]
    left_eq := fun s => by
      dsimp only [Hmap, ContinuousMap.coe_mk]
      rw [h0_eq, ← add_smul, sub_add_cancel, one_smul]
    right_eq := fun s => by
      dsimp only [Hmap, ContinuousMap.coe_mk]
      rw [h1_eq, ← add_smul, sub_add_cancel, one_smul] }, fun ⟨s, t⟩ => ?_⟩
  have hseg_b2 : γ_seg t ∈ Metric.ball (0 : Euc4) 2 := by
    rw [Metric.mem_ball, dist_zero_right]
    have ht0 := t.2.1; have ht1 := t.2.2
    have hnsq : ‖γ_seg t‖ ^ 2 < 4 := by
      dsimp only [γ_seg, ContinuousMap.coe_mk]; rw [norm_sq_toLp4]
      have h1 : |(1 - 2 * t.1) * ε| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos hε0]
        have : |1 - 2 * t.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith
      have := sq_le_sq_of_abs_le h1; linarith
    nlinarith [norm_nonneg (γ_seg t)]
  have harc_b2 : γ_arc t ∈ Metric.ball (0 : Euc4) 2 := symCore_mem_ball2 hε0 hε1 (symRibArcB t)
  have hθ_mem : symArcAngle0 + 2 * (Real.pi - symArcAngle0) * t.1 ∈
      Set.Icc symArcAngle0 (2 * Real.pi - symArcAngle0) := by
    have hπ := symArcAngle0_mem.2
    exact ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  have hcos0 : Real.cos symArcAngle0 = -3 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hcos_le : Real.cos (symArcAngle0 + 2 * (Real.pi - symArcAngle0) * t.1) ≤ -3 / 32 := by
    set θ := symArcAngle0 + 2 * (Real.pi - symArcAngle0) * t.1
    by_cases hle : θ ≤ Real.pi
    · have h1 := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [symArcAngle0_mem.1, Real.pi_pos], symArcAngle0_mem.2.le⟩
        ⟨by linarith [hθ_mem.1, symArcAngle0_mem.1, Real.pi_pos], hle⟩ hθ_mem.1
      rwa [hcos0] at h1
    · push Not at hle
      have h1 : Real.cos θ = Real.cos (2 * Real.pi - θ) := (Real.cos_two_pi_sub θ).symm
      rw [h1]
      have h2 := Real.strictAntiOn_cos.antitoneOn
        (show symArcAngle0 ∈ Set.Icc 0 Real.pi from ⟨by linarith [symArcAngle0_mem.1, Real.pi_pos], symArcAngle0_mem.2.le⟩)
        (show 2 * Real.pi - θ ∈ Set.Icc 0 Real.pi from ⟨by linarith [hθ_mem.2, symArcAngle0_mem.1, Real.pi_pos], by linarith⟩)
        (by linarith [hθ_mem.2])
      rwa [hcos0] at h2
  have harc_2 : γ_arc t 2 ≤ -3 / 32 := by
    have hy0 : (symRibArcB t).1 1 = 0 := rfl
    have h2 := symCore_2_of_y_le' (ε := ε) (q := (symRibArcB t).1) (by rw [hy0]; norm_num)
    change symCore ε (symRibArcB t).1 2 ≤ -3 / 32
    rw [h2]; exact hcos_le
  have harc_0 : γ_arc t 0 ≤ -1 / 2 := by
    have hy0 : (symRibArcB t).1 1 = 0 := rfl
    change symCore ε (symRibArcB t).1 0 ≤ -1 / 2
    rw [symCore_0_eq_symZ0Curve_of_y_zero ε hy0]
    have hge : -1 ≤ (symRibArcB t).1 0 := Real.neg_one_le_cos _
    have hle : (symRibArcB t).1 0 ≤ -3 / 32 := hcos_le
    exact (symZ0Curve_bounds_neg (by linarith) (by linarith)).2
  have hs0 := s.2.1; have hs1 := s.2.2
  refine ⟨(convex_ball (0 : Euc4) 2) hseg_b2 harc_b2 (by linarith) hs0 (by ring), ?_, ?_⟩
  · change (1 - s.1) * (γ_seg t 0) + s.1 * (γ_arc t 0) ≤ -1 / 2
    have hseg0 : γ_seg t 0 = -1 := rfl
    rw [hseg0]; nlinarith
  · change (1 - s.1) * (γ_seg t 2) + s.1 * (γ_arc t 2) ≤ -3 / 32
    have hseg2 : γ_seg t 2 = -3 / 32 := rfl
    rw [hseg2]; nlinarith

/-- Symmetric `A`-side meridian arc on `SphereS2`: swaps coordinates `1` and `2` of `symRibArcB`. -/
def symRibArcA : C(Set.Icc (0 : ℝ) 1, SphereS2) where
  toFun t :=
    ⟨WithLp.toLp 2 ![(symRibArcB t).1 0, (symRibArcB t).1 2, (symRibArcB t).1 1], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![(symRibArcB t).1 0, (symRibArcB t).1 2, (symRibArcB t).1 1] : Euc 3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
        have := sphereS2_coord_sq_sum (symRibArcB t); linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(symRibArcB t).1 0, (symRibArcB t).1 2, (symRibArcB t).1 1] : Euc 3)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have heq : (fun t : Set.Icc (0 : ℝ) 1 =>
          (WithLp.toLp 2 ![(symRibArcB t).1 0, (symRibArcB t).1 2, (symRibArcB t).1 1] : Euc 3)) =
        fun t => WithLp.toLp 2 (fun i : Fin 3 =>
          ![fun t : Set.Icc (0 : ℝ) 1 => (symRibArcB t).1 0,
            fun t : Set.Icc (0 : ℝ) 1 => (symRibArcB t).1 2,
            fun t : Set.Icc (0 : ℝ) 1 => (symRibArcB t).1 1] i t) := by funext t; ext i; fin_cases i <;> rfl
    rw [heq]
    have hc : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (symRibArcB t).1) :=
      continuous_subtype_val.comp symRibArcB.continuous
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hc
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hc
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hc)

/-- **Explicit Local `A`-Side Ribbon Homotopy in `ball (0 : Euc4) 2 ∩ {z₂ ≤ -1/2, z₀ ≤ -3/32}`**:
Immediate `symSwap4D`-image of `symCore_ribbonB_segHomotopy`! -/
theorem symCore_ribbonA_segHomotopy {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    let γ_seg : C(Set.Icc (0 : ℝ) 1, Euc4) :=
      ⟨fun t => WithLp.toLp 2 ![-3 / 32, 0, -1, (1 - 2 * t.1) * ε], by
        have heq : (fun t : Set.Icc (0 : ℝ) 1 => (WithLp.toLp 2 ![-3 / 32, 0, -1, (1 - 2 * t.1) * ε] : Euc4)) =
            fun t => WithLp.toLp 2 (fun i : Fin 4 =>
              ![fun _ => (-3 / 32 : ℝ), fun _ => (0 : ℝ), fun _ => (-1 : ℝ),
                fun t : Set.Icc (0 : ℝ) 1 => (1 - 2 * t.1) * ε] i t) := by funext t; ext i; fin_cases i <;> rfl
        rw [heq]
        exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact continuous_const
          · exact continuous_const
          · exact (continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul continuous_const)⟩
    let γ_arc : C(Set.Icc (0 : ℝ) 1, Euc4) :=
      ⟨fun t => symCore ε (symRibArcA t).1,
        (contDiff_symCore ε).continuous.comp (continuous_subtype_val.comp symRibArcA.continuous)⟩
    ∃ H : SwarmW09BSegHomotopy Euc4 γ_seg γ_arc,
      ∀ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        H.toContinuousMap p ∈ Metric.ball (0 : Euc4) 2 ∧
        H.toContinuousMap p 2 ≤ -1 / 2 ∧
        H.toContinuousMap p 0 ≤ -3 / 32 := by
  intro γ_seg γ_arc
  obtain ⟨HB, hHB⟩ := symCore_ribbonB_segHomotopy hε0 hε1
  refine ⟨{
    toContinuousMap := (⟨symSwap4D, symSwap4D.continuous⟩ : C(Euc4, Euc4)).comp HB.toContinuousMap
    top_eq := fun t => by
      change symSwap4D (HB.toContinuousMap (swarmUnitI0, t)) = γ_seg t
      rw [HB.top_eq]; ext i; fin_cases i <;> simp [symSwap4D, γ_seg]
    bot_eq := fun t => by
      change symSwap4D (HB.toContinuousMap (swarmUnitI1, t)) = γ_arc t
      rw [HB.bot_eq]; exact symSwap4D_symCore ε (symRibArcB t).1
    left_eq := fun s => by
      change symSwap4D (HB.toContinuousMap (s, swarmUnitI0)) = γ_seg swarmUnitI0
      rw [HB.left_eq]; ext i; fin_cases i <;> simp [symSwap4D, γ_seg]
    right_eq := fun s => by
      change symSwap4D (HB.toContinuousMap (s, swarmUnitI1)) = γ_seg swarmUnitI1
      rw [HB.right_eq]; ext i; fin_cases i <;> simp [symSwap4D, γ_seg] }, fun p => ?_⟩
  have hp := hHB p
  refine ⟨?_, hp.2.1, hp.2.2⟩
  change symSwap4D (HB.toContinuousMap p) ∈ Metric.ball (0 : Euc4) 2
  rw [Metric.mem_ball, dist_zero_right, symSwap4D_norm]
  have h1 := Metric.mem_ball.mp hp.1; rwa [dist_zero_right] at h1

end LocalRibbonHomotopy

end Poincare4DModern.Core
