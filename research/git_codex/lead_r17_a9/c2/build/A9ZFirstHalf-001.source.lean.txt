import A9ZCollarCyl
import A9XRightArmContact5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Metric Topology Filter
open scoped ContDiff

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open BoundaryPeriodicLocal (longitudinal leftParameter rightParameter gap)
open DifferentialGeometry.Topology (loopCircle)
open ThreeStageSmoothAtlas (expI collarRadius1 collarRadius2)
open A9X

namespace CollarPortParams
variable {Q : LevelTree} {S : SmoothStage Q 2} {a : PortIndex Q 1} (P : CollarPortParams S a)

/-! ### Exact comparison of `generatorLocalFlowCoords` and `localArcScaled` at `d = 0` -/

theorem localS_eq_longitudinal (b : Bool) (τ : unitInterval) (hτ : τ.val ≤ 1 / 2) :
    localS b τ.val = longitudinal b ⟨2 * τ.val, by constructor <;> linarith [τ.2.1, hτ]⟩ := by
  unfold localS longitudinal; rw [ThreeStageSmoothAtlas.lineMap_real]

theorem localS_mem_Icc (b : Bool) (τ : unitInterval) (hτ : τ.val ≤ 1 / 2) :
    localS b τ.val ∈ Icc (leftParameter b) (rightParameter b) := by
  rw [localS_eq_longitudinal b τ hτ]
  exact BoundaryPeriodicLocal.longitudinal_mem b _

theorem generatorTimeAt_localS (b : Bool) (τ : unitInterval) (hτ : τ.val ≤ 1 / 2) :
    generatorTimeAt b (localS b τ.val) (localS_mem_Icc b τ hτ) =
      ⟨2 * τ.val, by constructor <;> linarith [τ.2.1, hτ]⟩ := by
  apply BoundaryPeriodicCore.injective_longitudinal b
  rw [generatorTimeAt_read, localS_eq_longitudinal b τ hτ]

theorem localArc_zero_polar (u τ : unitInterval) (hτ : τ.val ≤ 1 / 2) :
    ∃ r₁₀ r₂₀ r₁₁ r₂₁ θ : ℝ,
      generatorLocalFlowCoords P.b ⟨2 * τ.val, by constructor <;> linarith [τ.2.1, hτ]⟩ u =
        (r₁₀ • expI θ, r₂₀ • expI θ) ∧
      localArcScaled P.b (P.s1Param 0 u.val τ.val) (P.s2Param 0 u.val τ.val) 0 τ.val =
        (r₁₁ • expI θ, r₂₁ • expI θ) ∧
      0 ≤ r₁₀ ∧ 0 ≤ r₂₀ ∧ 0 ≤ r₁₁ ∧ 0 ≤ r₂₁ ∧
      (0 < u.val → 0 < r₁₀ ∧ 0 < r₂₀ ∧ 0 < r₁₁ ∧ 0 < r₂₁) ∧
      (u.val = 0 → (r₁₀ = 0 ∧ r₁₁ = 0) ∨ (r₂₀ = 0 ∧ r₂₁ = 0)) ∧
      ((r₁₀ ≤ portRadius ∧ r₂₀ ≤ normalRadius ∧ r₁₁ ≤ portRadius ∧ r₂₁ ≤ normalRadius) ∨
       (r₁₀ ≤ normalRadius ∧ r₂₀ ≤ portRadius ∧ r₁₁ ≤ normalRadius ∧ r₂₁ ≤ portRadius)) ∧
      (u.val = 1 → r₁₀ = r₁₁ ∧ r₂₀ = r₂₁) ∧
      (τ.val = 0 → r₁₀ = r₁₁ ∧ r₂₀ = r₂₁) ∧
      (τ.val = 1 / 2 → r₁₀ = r₁₁ ∧ r₂₀ = r₂₁) := by
  set t : unitInterval := ⟨2 * τ.val, by constructor <;> linarith [τ.2.1, hτ]⟩
  set l := localS P.b τ.val
  have hl_mem := localS_mem_Icc P.b τ hτ
  have ht_eq : generatorTimeAt P.b l hl_mem = t := generatorTimeAt_localS P.b τ hτ
  have hN : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  have hNP : normalRadius = 1 / 8 ∧ portRadius = 1 / 4 := ⟨rfl, rfl⟩
  have hs0 : P.sParam 0 u.val = u.val := by unfold sParam; ring
  have hs1b : u.val ≤ P.s1Param 0 u.val τ.val ∧ P.s1Param 0 u.val τ.val ≤ 1 := by
    unfold s1Param; rw [hs0]; obtain ⟨c0, c1⟩ := chi1_bounds τ.val; exact ⟨by nlinarith [u.2.2], by nlinarith [u.2.2]⟩
  have hs2b : u.val ≤ P.s2Param 0 u.val τ.val ∧ P.s2Param 0 u.val τ.val ≤ 1 := by
    unfold s2Param; rw [hs0]; obtain ⟨c0, c1⟩ := chi2_bounds τ.val; exact ⟨by nlinarith [u.2.2], by nlinarith [u.2.2]⟩
  have hχ1_0 : τ.val = 0 → P.s1Param 0 u.val τ.val = 1 := fun h => by
    unfold s1Param; rw [chi1_eq_one (by linarith)]; ring
  have hχ2_0 : τ.val = 0 → P.s2Param 0 u.val τ.val = u.val := fun h => by
    unfold s2Param; rw [hs0, chi2_eq_zero (by linarith)]; ring
  have hχ1_h : τ.val = 1 / 2 → P.s1Param 0 u.val τ.val = u.val := fun h => by
    unfold s1Param; rw [hs0, chi1_eq_zero (by linarith)]; ring
  have hχ2_h : τ.val = 1 / 2 → P.s2Param 0 u.val τ.val = 1 := fun h => by
    unfold s2Param; rw [chi2_eq_one (by linarith)]; ring
  have hσ_r1 : ∀ σ : ℝ, collarRadius1 0 σ = normalRadius + max σ 0 := fun σ => by
    unfold collarRadius1; rw [sq_eq_zero_iff.mpr rfl, add_zero, Real.sqrt_sq_eq_abs, sub_zero]
    rcases le_total σ 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, max_eq_right, max_eq_left, h] <;> ring
  have hσ_r2 : ∀ σ : ℝ, collarRadius2 0 σ = normalRadius + max (-σ) 0 := fun σ => by
    unfold collarRadius2; rw [sq_eq_zero_iff.mpr rfl, add_zero, Real.sqrt_sq_eq_abs, sub_zero]
    rcases le_total σ 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, max_eq_right, max_eq_left, h] <;> ring
  cases hb : P.b
  · have hl_eq : l = -(1 / 8) + τ.val / 2 := by dsimp [l]; rw [hb]; exact localS_false τ.val
    have hσ_eq : localSigma false 0 τ.val = -l := by rw [localSigma_false, hl_eq]; ring
    have hθ_eq : localTheta false 0 τ.val = Real.pi / 2 := localTheta_false 0 τ.val
    rcases le_total l 0 with hl | hl
    · have hτq : τ.val ≤ 1 / 4 := by linarith
      have hs2u : P.s2Param 0 u.val τ.val = u.val := by unfold s2Param; rw [hs0, chi2_eq_zero hτq]; ring
      have hfl := positiveFirstArm_flow l hl (hb ▸ hl_mem) u
      rw [show generatorTimeAt false l (hb ▸ hl_mem) = t from by simpa [hb] using ht_eq] at hfl
      refine ⟨u.val * normalRadius + (2 - u.val) * (-l), u.val * normalRadius,
        P.s1Param 0 u.val τ.val * (normalRadius + (-l)), u.val * normalRadius, Real.pi / 2,
        hfl, ?_, by nlinarith [u.2.1, u.2.2], by nlinarith [u.2.1], by nlinarith [u.2.1], by nlinarith [u.2.1],
        fun hu => ⟨by nlinarith [u.2.2], by nlinarith, by nlinarith, by nlinarith⟩,
        fun hu0 => Or.inr ⟨by rw [hu0, zero_mul], by rw [hu0, zero_mul]⟩,
        Or.inl ⟨by rw [hNP.1, hNP.2]; nlinarith [u.2.1, u.2.2, τ.2.1], by nlinarith [u.2.2],
          by rw [hNP.1, hNP.2]; nlinarith [τ.2.1], by nlinarith [u.2.2]⟩,
        fun hu1 => ⟨by rw [hu1]; have : P.s1Param 0 1 τ.val = 1 := by unfold s1Param; rw [P.sParam_one]; ring
                       rw [this]; ring, rfl⟩,
        fun h0 => ⟨by rw [hχ1_0 h0, hl_eq, h0, hNP.1]; ring, rfl⟩,
        fun hh => by linarith⟩
      unfold localArcScaled; rw [hσ_eq, hθ_eq, hσ_r1, hσ_r2, max_eq_left (by linarith), max_eq_right (by linarith),
        add_zero, hs2u]
    · have hτq : 1 / 4 ≤ τ.val := by linarith
      have hs1u : P.s1Param 0 u.val τ.val = u.val := by unfold s1Param; rw [hs0, chi1_eq_zero hτq]; ring
      have hfl := positiveSecondArm_flow l hl (hb ▸ hl_mem) u
      rw [show generatorTimeAt false l (hb ▸ hl_mem) = t from by simpa [hb] using ht_eq] at hfl
      refine ⟨u.val * normalRadius, u.val * normalRadius + (2 - u.val) * l,
        u.val * normalRadius, P.s2Param 0 u.val τ.val * (normalRadius + l), Real.pi / 2,
        hfl, ?_, by nlinarith [u.2.1], by nlinarith [u.2.1, u.2.2], by nlinarith [u.2.1], by nlinarith [u.2.1],
        fun hu => ⟨by nlinarith, by nlinarith [u.2.2], by nlinarith, by nlinarith⟩,
        fun hu0 => Or.inl ⟨by rw [hu0, zero_mul], by rw [hu0, zero_mul]⟩,
        Or.inr ⟨by nlinarith [u.2.2], by rw [hNP.1, hNP.2]; nlinarith [u.2.1, u.2.2, hτ],
          by nlinarith [u.2.2], by rw [hNP.1, hNP.2]; nlinarith [hτ]⟩,
        fun hu1 => ⟨rfl, by rw [hu1]; have : P.s2Param 0 1 τ.val = 1 := by unfold s2Param; rw [P.sParam_one]; ring
                            rw [this]; ring⟩,
        fun h0 => by linarith,
        fun hh => ⟨rfl, by rw [hχ2_h hh, hl_eq, hh, hNP.1]; ring⟩⟩
      unfold localArcScaled; rw [hσ_eq, hθ_eq, hσ_r1, hσ_r2, neg_neg, max_eq_right (by linarith), max_eq_left (by linarith),
        add_zero, hs1u]
  · have hl_eq : l = (Real.pi / 2 - 1 / 8) + (2 * Real.pi + 1 / 2) * τ.val := by dsimp [l]; rw [hb]; exact localS_true τ.val
    have hσ0 : localSigma true 0 τ.val =
        (2 * Real.pi - 2 * l + |l - Real.pi / 2| - |l - 3 * Real.pi / 2|) / 2 := by
      rw [localSigma_true]; simp [Real.sqrt_sq_eq_abs, l, hb]
    have hθ0 : localTheta true 0 τ.val = Real.pi + (|l - Real.pi / 2| - |l - 3 * Real.pi / 2|) / 2 := by
      rw [localTheta_true]; simp [Real.sqrt_sq_eq_abs, l, hb]
    have hπ := Real.pi_pos
    rcases le_or_gt l (Real.pi / 2) with hl1 | hl1
    · have hτq : τ.val ≤ 1 / 4 := by nlinarith [Real.two_le_pi]
      have hs2u : P.s2Param 0 u.val τ.val = u.val := by unfold s2Param; rw [hs0, chi2_eq_zero hτq]; ring
      have hσv : localSigma true 0 τ.val = Real.pi / 2 - l := by
        rw [hσ0, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
      have hθv : localTheta true 0 τ.val = Real.pi / 2 := by
        rw [hθ0, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
      have hfl := negativeLeft_flow l hl1 (hb ▸ hl_mem) u
      rw [show generatorTimeAt true l (hb ▸ hl_mem) = t from by simpa [hb] using ht_eq] at hfl
      refine ⟨u.val * normalRadius + (2 - u.val) * (Real.pi / 2 - l), u.val * normalRadius,
        P.s1Param 0 u.val τ.val * (normalRadius + (Real.pi / 2 - l)), u.val * normalRadius, Real.pi / 2,
        hfl, ?_, by nlinarith [u.2.1, u.2.2], by nlinarith [u.2.1], by nlinarith [u.2.1], by nlinarith [u.2.1],
        fun hu => ⟨by nlinarith [u.2.2], by nlinarith, by nlinarith, by nlinarith⟩,
        fun hu0 => Or.inr ⟨by rw [hu0, zero_mul], by rw [hu0, zero_mul]⟩,
        Or.inl ⟨by rw [hNP.1, hNP.2]; have hle : Real.pi / 2 - l ≤ 1 / 8 := by nlinarith [hl_eq, τ.2.1, hπ]
                   nlinarith [u.2.1, u.2.2, hle], by nlinarith [u.2.2],
          by rw [hNP.1, hNP.2]; have hle : Real.pi / 2 - l ≤ 1 / 8 := by nlinarith [hl_eq, τ.2.1, hπ]
             nlinarith [hle], by nlinarith [u.2.2]⟩,
        fun hu1 => ⟨by rw [hu1]; have : P.s1Param 0 1 τ.val = 1 := by unfold s1Param; rw [P.sParam_one]; ring
                       rw [this]; ring, rfl⟩,
        fun h0 => ⟨by rw [hχ1_0 h0, hl_eq, h0, hNP.1]; ring, rfl⟩,
        fun hh => by nlinarith [Real.two_le_pi]⟩
      unfold localArcScaled; rw [hσv, hθv, hσ_r1, hσ_r2, max_eq_left (by linarith), max_eq_right (by linarith),
        add_zero, hs2u]
    · rcases le_or_gt l (3 * Real.pi / 2) with hl2 | hl2
      · have hσv : localSigma true 0 τ.val = 0 := by
          rw [hσ0, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
        have hθv : localTheta true 0 τ.val = l := by
          rw [hθ0, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
        have hfl := negativeMiddle_flow l hl1.le hl2 (hb ▸ hl_mem) u
        rw [show generatorTimeAt true l (hb ▸ hl_mem) = t from by simpa [hb] using ht_eq] at hfl
        have h0_imp : τ.val ≠ 0 := fun h => by rw [h] at hl_eq; linarith
        have hh_imp : τ.val ≠ 1 / 2 := fun h => by rw [h] at hl_eq; linarith
        refine ⟨u.val * normalRadius, u.val * normalRadius,
          P.s1Param 0 u.val τ.val * normalRadius, P.s2Param 0 u.val τ.val * normalRadius, l,
          hfl, ?_, by nlinarith [u.2.1], by nlinarith [u.2.1], by nlinarith [u.2.1], by nlinarith [u.2.1],
          fun hu => ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
          fun hu0 => by
            rcases chi1_or_chi2_zero τ.val with hc | hc
            · left; refine ⟨by rw [hu0, zero_mul], ?_⟩; unfold s1Param; rw [hc, hs0, hu0]; ring
            · right; refine ⟨by rw [hu0, zero_mul], ?_⟩; unfold s2Param; rw [hc, hs0, hu0]; ring,
          Or.inl ⟨by rw [hNP.1, hNP.2]; nlinarith [u.2.2], by nlinarith [u.2.2],
            by rw [hNP.1, hNP.2]; nlinarith, by nlinarith⟩,
          fun hu1 => ⟨by rw [hu1]; have : P.s1Param 0 1 τ.val = 1 := by unfold s1Param; rw [P.sParam_one]; ring
                         rw [this],
            by rw [hu1]; have : P.s2Param 0 1 τ.val = 1 := by unfold s2Param; rw [P.sParam_one]; ring
               rw [this]⟩,
          fun h0 => absurd h0 h0_imp, fun hh => absurd hh hh_imp⟩
        unfold localArcScaled; rw [hσv, hθv, hσ_r1, hσ_r2]; simp
      · have hτq : 1 / 4 ≤ τ.val := by nlinarith [Real.two_le_pi]
        have hs1u : P.s1Param 0 u.val τ.val = u.val := by unfold s1Param; rw [hs0, chi1_eq_zero hτq]; ring
        have hσv : localSigma true 0 τ.val = 3 * Real.pi / 2 - l := by
          rw [hσ0, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
        have hθv : localTheta true 0 τ.val = 3 * Real.pi / 2 := by
          rw [hθ0, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
        have hfl := negativeRight_flow l hl2.le (hb ▸ hl_mem) u
        rw [show generatorTimeAt true l (hb ▸ hl_mem) = t from by simpa [hb] using ht_eq] at hfl
        refine ⟨u.val * normalRadius, u.val * normalRadius + (2 - u.val) * (l - 3 * Real.pi / 2),
          u.val * normalRadius, P.s2Param 0 u.val τ.val * (normalRadius + (l - 3 * Real.pi / 2)), 3 * Real.pi / 2,
          hfl, ?_, by nlinarith [u.2.1], by nlinarith [u.2.1, u.2.2], by nlinarith [u.2.1], by nlinarith [u.2.1],
          fun hu => ⟨by nlinarith, by nlinarith [u.2.2], by nlinarith, by nlinarith⟩,
          fun hu0 => Or.inl ⟨by rw [hu0, zero_mul], by rw [hu0, zero_mul]⟩,
          Or.inr ⟨by nlinarith [u.2.2], by rw [hNP.1, hNP.2]; have hle : l - 3 * Real.pi / 2 ≤ 1 / 8 := by nlinarith [hl_eq, hτ, hπ]
                                           nlinarith [u.2.1, u.2.2, hle],
            by nlinarith [u.2.2], by rw [hNP.1, hNP.2]; have hle : l - 3 * Real.pi / 2 ≤ 1 / 8 := by nlinarith [hl_eq, hτ, hπ]
                                     nlinarith [hle]⟩,
          fun hu1 => ⟨rfl, by rw [hu1]; have : P.s2Param 0 1 τ.val = 1 := by unfold s2Param; rw [P.sParam_one]; ring
                              rw [this]; ring⟩,
          fun h0 => by nlinarith [Real.two_le_pi],
          fun hh => ⟨rfl, by rw [hχ2_h hh, hl_eq, hh, hNP.1]; ring⟩⟩
        unfold localArcScaled; rw [hσv, hθv, hσ_r1, hσ_r2, max_eq_right (by linarith), max_eq_left (by linarith),
          add_zero, hs1u]; congr 2; ring

/-- Straight-line first-half local interpolation in `Ambient`, automatically inside `closedCrossSet`. -/
def firstHalfLocal (lam u τ : unitInterval) (hτ : τ.val ≤ 1 / 2) : Ambient :=
  (1 - lam.val) • generatorLocalFlowCoords P.b ⟨2 * τ.val, by constructor <;> linarith [τ.2.1, hτ]⟩ u +
    lam.val • localArcScaled P.b (P.s1Param 0 u.val τ.val) (P.s2Param 0 u.val τ.val) 0 τ.val

theorem firstHalfLocal_props (lam u τ : unitInterval) (hτ : τ.val ≤ 1 / 2) :
    P.firstHalfLocal lam u τ hτ ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius ∧
    (0 < u.val → (P.firstHalfLocal lam u τ hτ).1 ≠ 0 ∧ (P.firstHalfLocal lam u τ hτ).2 ≠ 0) ∧
    (u.val = 0 → (P.firstHalfLocal lam u τ hτ).1 = 0 ∨ (P.firstHalfLocal lam u τ hτ).2 = 0) ∧
    (u.val = 1 → P.firstHalfLocal lam u τ hτ =
      generatorLocalFlowCoords P.b ⟨2 * τ.val, by constructor <;> linarith [τ.2.1, hτ]⟩ u) ∧
    (τ.val = 0 → P.firstHalfLocal lam u τ hτ =
      generatorLocalFlowCoords P.b ⟨2 * τ.val, by constructor <;> linarith [τ.2.1, hτ]⟩ u) ∧
    (τ.val = 1 / 2 → P.firstHalfLocal lam u τ hτ =
      generatorLocalFlowCoords P.b ⟨2 * τ.val, by constructor <;> linarith [τ.2.1, hτ]⟩ u) := by
  obtain ⟨r₁₀, r₂₀, r₁₁, r₂₁, θ, hx0, hx1, h01, h02, h11, h12, hpos, hzero, hcross, hu1, hτ0, hτh⟩ :=
    P.localArc_zero_polar u τ hτ
  have heq : P.firstHalfLocal lam u τ hτ =
      (((1 - lam.val) * r₁₀ + lam.val * r₁₁) • expI θ, ((1 - lam.val) * r₂₀ + lam.val * r₂₁) • expI θ) := by
    unfold firstHalfLocal; rw [hx0, hx1]
    exact Prod.ext (by dsimp; push_cast; ring) (by dsimp; push_cast; ring)
  have hn1 : ‖(P.firstHalfLocal lam u τ hτ).1‖ = (1 - lam.val) * r₁₀ + lam.val * r₁₁ := by
    rw [heq]; change ‖_ • (Circle.exp θ : ℂ)‖ = _
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by nlinarith [lam.2.1, lam.2.2])]
  have hn2 : ‖(P.firstHalfLocal lam u τ hτ).2‖ = (1 - lam.val) * r₂₀ + lam.val * r₂₁ := by
    rw [heq]; change ‖_ • (Circle.exp θ : ℂ)‖ = _
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by nlinarith [lam.2.1, lam.2.2])]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hcross with h | h
    · left; change ‖_‖ ≤ portRadius ∧ ‖_‖ ≤ normalRadius; rw [hn1, hn2]
      exact ⟨by nlinarith [lam.2.1, lam.2.2], by nlinarith [lam.2.1, lam.2.2]⟩
    · right; change ‖_‖ ≤ normalRadius ∧ ‖_‖ ≤ portRadius; rw [hn1, hn2]
      exact ⟨by nlinarith [lam.2.1, lam.2.2], by nlinarith [lam.2.1, lam.2.2]⟩
  · intro hu; obtain ⟨p1, p2, p3, p4⟩ := hpos hu
    exact ⟨norm_pos_iff.mp (hn1.symm ▸ by rcases eq_or_lt_of_le lam.2.1 with h | h <;> nlinarith [lam.2.2]),
      norm_pos_iff.mp (hn2.symm ▸ by rcases eq_or_lt_of_le lam.2.1 with h | h <;> nlinarith [lam.2.2])⟩
  · intro hu0; rcases hzero hu0 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left; rw [heq, e1, e2]; simp
    · right; rw [heq, e1, e2]; simp
  · intro h; obtain ⟨e1, e2⟩ := hu1 h; rw [heq, hx0, e1, e2]; exact Prod.ext (by ring_nf) (by ring_nf)
  · intro h; obtain ⟨e1, e2⟩ := hτ0 h; rw [heq, hx0, e1, e2]; exact Prod.ext (by ring_nf) (by ring_nf)
  · intro h; obtain ⟨e1, e2⟩ := hτh h; rw [heq, hx0, e1, e2]; exact Prod.ext (by ring_nf) (by ring_nf)

end CollarPortParams
end Poincare4D.A9Y
