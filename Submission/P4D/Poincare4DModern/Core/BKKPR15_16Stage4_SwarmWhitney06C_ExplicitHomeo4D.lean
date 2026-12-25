import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney06_SmoothingHomeo4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04B_CleanArcCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 06C — Explicit 4D Smoothing Homeomorphism (`SwarmW06SmoothingHomeo`)

Constructs the explicit 4D Euclidean homeomorphism resolving **both** creases described in
`SwarmWhitney06_SmoothingHomeo4D`:
1. the PL sheet crease `max 0 (± λ s)` in Boost's annulus obstacle `boostAnnulusObstacle λ`;
2. the `x₁² + |x₂|` box crease on `boostParabBox r₀` (and the square/disc corner in `(x₀, x₃)`).

## Main constructions and theorems

1. **Elementary homeomorphisms (Section 1)**:
   - `swarmW06CTentShift a b : ℝ → ℝ`: piecewise-linear global homeomorphism of `ℝ` fixing
     `(-∞, -1] ∪ [1, ∞)` pointwise and carrying `a ↦ b` for `|a| < 1, |b| < 1`, with explicit
     inverse `swarmW06CTentShift b a`.
   - `swarmW06CS1Homeo h`: lifts any endpoint-fixing self-homeomorphism `h : Icc (-1) 1 ≃ₜ Icc (-1) 1`
     to `BoundaryS1 ≃ₜ BoundaryS1` preserving the sign of `θ.1 0`.
2. **General profile smoothing homeomorphism (Section 2)**:
   - `SwarmW06CProfile δ s₁ s₂ φ`: abstract smooth/continuous sheet profile on `[-1, s₂]` with
     `0 < s₁ < s₂ < 1`, monotone on `[-1, 0]`, strictly increasing on `[0, s₂]`,
     `-1 < φ (-1)`, `φ 0 < 1`, `φ s₁ = 1`, `φ s₂ = 1 + δ`.
   - `swarmW06C_smoothingHomeo_of_profile`: explicit self-homeomorphism
     `g : boostAnnulusOpen δ ≃ₜ boostAnnulusOpen δ` preserving `boostAnnulusBox` and carrying
     `boostAnnulusObstacle lam` (`4 ≤ lam`) exactly onto any obstacle `Z` matching the profile `φ`
     in cube coordinates (`SwarmW06SmoothingHomeo δ lam Z`).
3. **Explicit `C^∞` smooth collar embedding into parabola coordinates (Section 3)**:
   - `swarmW06CSmoothCollarEmb r₀ η : Euc4 → Euc4` and its exact closed-form `C^∞` inverse
     `swarmW06CSmoothCollarInv r₀ η`, built from the smooth level function
     `ρ_η(x₁, x₂) = x₁² + √(x₂² + η²)`.
   - Proved `ContDiffOn ℝ ∞`, globally injective, open embedding, and everywhere bijective `fderiv`
     on `{x | 1/8 < ‖(euc4ToEuc2Prod x).1‖}` (containing both `outerCollarAnnulus` and
     `boostAnnulusOpen δ`).
   - Maps `boostAnnulusOpen δ` into `Metric.thickening (4 * r₀) parabLensBdry4D`, places both
     Whitney corners `(0, ±1, 0, 0)` strictly inside `boostAnnulusBox`, and pulls back
     `swarmW04BModelObstacle c` (`4 * r₀ ≤ c`) exactly to the smooth profile
     `swarmW06CSmoothProfile r₀ η`.
4. **Unconditional `SwarmW06SmoothingHomeo` and Module 06 excision plug-ins (Sections 4–5)**:
   - `swarmW06C_smoothingHomeo_smoothCollar`: discharges
     `SwarmW06SmoothingHomeo δ lam (swarmW06CSmoothCollarEmb r₀ η ⁻¹' swarmW04BModelObstacle c)`.
   - `swarmW06C_parabBox_to_smoothBox_homeo`: direct parabola-space homeomorphism
     `boostParabOpen r₀ δ ≃ₜ (swarmW06CSmoothCollarEmb r₀ η '' boostAnnulusOpen δ)` sending
     `boostParabBox r₀` onto the smooth box while preserving `swarmW04BModelObstacle c`.
   - `swarmW06C_excision_of_cleanParabCharts`, `swarmW06C_pieceExcision_of_cleanParabCharts`, and
     `swarmW06C_excision_of_profile`: direct plug-ins into `swarmW06Excision_of_smoothCollar` and
     `swarmW06PieceExcision_of_smoothCollar`, unconditionally discharging
     `P1APreparedStage3Output_piece.excision` once a clean smooth outer collar is supplied.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Elementary 1D tent shift and `S¹` latitude homeomorphism -/

section ElementaryHomeos

/-- Piecewise-linear global self-homeomorphism of `ℝ` that is the identity outside `(-1, 1)`
and maps `a ↦ b` (for `|a| < 1`, `|b| < 1`). -/
def swarmW06CTentShift (a b t : ℝ) : ℝ :=
  if t ≤ -1 then t
  else if t ≤ a then -1 + ((b + 1) / (a + 1)) * (t + 1)
  else if t ≤ 1 then 1 - ((1 - b) / (1 - a)) * (1 - t)
  else t

lemma swarmW06CTentShift_eq_of_le_neg_one {a b t : ℝ} (ht : t ≤ -1) :
    swarmW06CTentShift a b t = t := by
  unfold swarmW06CTentShift
  rw [ite_eq_left ht]

lemma swarmW06CTentShift_eq_of_ge_one {a b t : ℝ} (ha : a < 1) (ht : 1 ≤ t) :
    swarmW06CTentShift a b t = t := by
  unfold swarmW06CTentShift
  rw [ite_eq_right (by linarith : ¬ t ≤ -1), ite_eq_right (by linarith : ¬ t ≤ a)]
  split_ifs with h1
  · have ht1 : t = 1 := le_antisymm h1 ht
    subst ht1; ring
  · rfl

lemma swarmW06CTentShift_at_anchor {a b : ℝ} (ha1 : -1 < a) :
    swarmW06CTentShift a b a = b := by
  unfold swarmW06CTentShift
  rw [ite_eq_right (by linarith : ¬ a ≤ -1), ite_eq_left le_rfl]
  have hne : a + 1 ≠ 0 := by linarith
  rw [div_mul_cancel₀ _ hne]; ring

lemma swarmW06CTentShift_mem_Icc_left {a b t : ℝ} (ha1 : -1 < a) (hb1 : -1 < b)
    (ht1 : -1 ≤ t) (ht2 : t ≤ a) :
    -1 ≤ swarmW06CTentShift a b t ∧ swarmW06CTentShift a b t ≤ b := by
  unfold swarmW06CTentShift
  split_ifs with hle
  · have ht_eq : t = -1 := le_antisymm hle ht1
    subst ht_eq; exact ⟨le_rfl, hb1.le⟩
  · have hpos : 0 < a + 1 := by linarith
    have hfrac : 0 < (b + 1) / (a + 1) := div_pos (by linarith) hpos
    constructor
    · have : 0 ≤ (b + 1) / (a + 1) * (t + 1) := mul_nonneg hfrac.le (by linarith)
      linarith
    · have hle' : (b + 1) / (a + 1) * (t + 1) ≤ (b + 1) / (a + 1) * (a + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hfrac.le
      rw [div_mul_cancel₀ _ hpos.ne'] at hle'
      linarith

lemma swarmW06CTentShift_mem_Icc_right {a b t : ℝ} (ha1 : -1 < a) (ha2 : a < 1) (hb2 : b < 1)
    (ht1 : a ≤ t) (ht2 : t ≤ 1) :
    b ≤ swarmW06CTentShift a b t ∧ swarmW06CTentShift a b t ≤ 1 := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · rw [swarmW06CTentShift_at_anchor ha1]
    exact ⟨le_rfl, hb2.le⟩
  · unfold swarmW06CTentShift
    rw [ite_eq_right (by linarith : ¬ t ≤ -1), ite_eq_right (not_le.mpr hlt), ite_eq_left ht2]
    have hpos : 0 < 1 - a := by linarith
    have hfrac : 0 < (1 - b) / (1 - a) := div_pos (by linarith) hpos
    constructor
    · have hle' : (1 - b) / (1 - a) * (1 - t) ≤ (1 - b) / (1 - a) * (1 - a) :=
        mul_le_mul_of_nonneg_left (by linarith) hfrac.le
      rw [div_mul_cancel₀ _ hpos.ne'] at hle'
      linarith
    · have : 0 ≤ (1 - b) / (1 - a) * (1 - t) := mul_nonneg hfrac.le (by linarith)
      linarith

lemma swarmW06CTentShift_inv {a b t : ℝ} (ha1 : -1 < a) (ha2 : a < 1)
    (hb1 : -1 < b) (hb2 : b < 1) :
    swarmW06CTentShift b a (swarmW06CTentShift a b t) = t := by
  have ha_pos : 0 < a + 1 := by linarith
  have ha_pos' : 0 < 1 - a := by linarith
  have hb_pos : 0 < b + 1 := by linarith
  have hb_pos' : 0 < 1 - b := by linarith
  by_cases h1 : t ≤ -1
  · rw [swarmW06CTentShift_eq_of_le_neg_one h1, swarmW06CTentShift_eq_of_le_neg_one h1]
  · push Not at h1
    by_cases h2 : t ≤ a
    · have hval : swarmW06CTentShift a b t = -1 + ((b + 1) / (a + 1)) * (t + 1) := by
        unfold swarmW06CTentShift; rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2]
      have hmem := swarmW06CTentShift_mem_Icc_left ha1 hb1 h1.le h2
      have hgt : -1 < -1 + ((b + 1) / (a + 1)) * (t + 1) := by
        have : 0 < ((b + 1) / (a + 1)) * (t + 1) :=
          mul_pos (div_pos hb_pos ha_pos) (by linarith)
        linarith
      have hle_b : -1 + ((b + 1) / (a + 1)) * (t + 1) ≤ b := hval ▸ hmem.2
      rw [hval]
      unfold swarmW06CTentShift
      rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hle_b]
      field_simp [ha_pos.ne', hb_pos.ne']; ring
    · push Not at h2
      by_cases h3 : t ≤ 1
      · have hval : swarmW06CTentShift a b t = 1 - ((1 - b) / (1 - a)) * (1 - t) := by
          unfold swarmW06CTentShift
          rw [ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h2), ite_eq_left h3]
        have hmem := swarmW06CTentShift_mem_Icc_right ha1 ha2 hb2 h2.le h3
        have hgtb : b < 1 - ((1 - b) / (1 - a)) * (1 - t) := by
          have hlt : ((1 - b) / (1 - a)) * (1 - t) < ((1 - b) / (1 - a)) * (1 - a) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hb_pos' ha_pos')
          rw [div_mul_cancel₀ _ ha_pos'.ne'] at hlt
          linarith
        have hle1 : 1 - ((1 - b) / (1 - a)) * (1 - t) ≤ 1 := hval ▸ hmem.2
        rw [hval]
        unfold swarmW06CTentShift
        rw [ite_eq_right (by linarith : ¬ (1 - ((1 - b) / (1 - a)) * (1 - t) ≤ -1)),
            ite_eq_right (not_le.mpr hgtb), ite_eq_left hle1]
        field_simp [ha_pos'.ne', hb_pos'.ne']; ring
      · push Not at h3
        rw [swarmW06CTentShift_eq_of_ge_one ha2 h3.le, swarmW06CTentShift_eq_of_ge_one hb2 h3.le]

lemma swarmW06CTentShift_abs_le_one_iff {a b t : ℝ} (ha1 : -1 < a) (ha2 : a < 1)
    (hb1 : -1 < b) (hb2 : b < 1) :
    |swarmW06CTentShift a b t| ≤ 1 ↔ |t| ≤ 1 := by
  have hfwd : ∀ a' b' t' : ℝ, -1 < a' → a' < 1 → -1 < b' → b' < 1 →
      |t'| ≤ 1 → |swarmW06CTentShift a' b' t'| ≤ 1 := by
    intro a' b' t' ha1' ha2' hb1' hb2' ht'
    rw [abs_le] at ht' ⊢
    by_cases hle : t' ≤ a'
    · have hm := swarmW06CTentShift_mem_Icc_left ha1' hb1' ht'.1 hle
      exact ⟨hm.1, hm.2.trans hb2'.le⟩
    · push Not at hle
      have hm := swarmW06CTentShift_mem_Icc_right ha1' ha2' hb2' hle.le ht'.2
      exact ⟨hb1'.le.trans hm.1, hm.2⟩
  constructor
  · intro h
    have := hfwd b a (swarmW06CTentShift a b t) hb1 hb2 ha1 ha2 h
    rwa [swarmW06CTentShift_inv ha1 ha2 hb1 hb2] at this
  · exact hfwd a b t ha1 ha2 hb1 hb2

lemma swarmW06CTentShift_abs_lt_iff {a b t R : ℝ} (ha1 : -1 < a) (ha2 : a < 1)
    (hb1 : -1 < b) (hb2 : b < 1) (hR : 1 < R) :
    |swarmW06CTentShift a b t| < R ↔ |t| < R := by
  by_cases h1 : |t| ≤ 1
  · have h2 : |swarmW06CTentShift a b t| ≤ 1 :=
      (swarmW06CTentShift_abs_le_one_iff ha1 ha2 hb1 hb2).mpr h1
    exact ⟨fun _ => lt_of_le_of_lt h1 hR, fun _ => lt_of_le_of_lt h2 hR⟩
  · push Not at h1
    rcases lt_or_gt_of_ne (show t ≠ 0 by intro hz; subst hz; simp at h1; linarith) with hn | hp
    · rw [abs_of_neg hn] at h1
      rw [swarmW06CTentShift_eq_of_le_neg_one (by linarith)]
    · rw [abs_of_pos hp] at h1
      rw [swarmW06CTentShift_eq_of_ge_one ha2 (by linarith)]

lemma swarmW06CTentShift_continuous {X : Type*} [TopologicalSpace X]
    {a b t : X → ℝ} (ha : Continuous a) (hb : Continuous b) (ht : Continuous t)
    (ha1 : ∀ x, -1 < a x) (ha2 : ∀ x, a x < 1) :
    Continuous (fun x => swarmW06CTentShift (a x) (b x) (t x)) := by
  have h1 : Continuous (fun x => -1 + ((b x + 1) / (a x + 1)) * (t x + 1)) :=
    continuous_const.add (((hb.add continuous_const).div (ha.add continuous_const)
      fun x => by change a x + 1 ≠ 0; linarith [ha1 x]).mul (ht.add continuous_const))
  have h2 : Continuous (fun x => 1 - ((1 - b x) / (1 - a x)) * (1 - t x)) :=
    continuous_const.sub (((continuous_const.sub hb).div (continuous_const.sub ha)
      fun x => by change 1 - a x ≠ 0; linarith [ha2 x]).mul (continuous_const.sub ht))
  have h23 : Continuous (fun x => if t x ≤ 1 then 1 - ((1 - b x) / (1 - a x)) * (1 - t x) else t x) :=
    Continuous.if_le h2 ht ht continuous_const fun x hx => by rw [hx]; ring
  have h123 : Continuous (fun x =>
      if t x ≤ a x then -1 + ((b x + 1) / (a x + 1)) * (t x + 1)
      else if t x ≤ 1 then 1 - ((1 - b x) / (1 - a x)) * (1 - t x) else t x) := by
    refine Continuous.if_le h1 h23 ht ha fun x hx => ?_
    rw [hx, ite_eq_left (ha2 x).le]
    have hne1 : a x + 1 ≠ 0 := by linarith [ha1 x]
    have hne2 : 1 - a x ≠ 0 := by linarith [ha2 x]
    rw [div_mul_cancel₀ _ hne1, div_mul_cancel₀ _ hne2]; ring
  refine Continuous.if_le ht h123 ht continuous_const fun x hx => ?_
  rw [hx, ite_eq_left (ha1 x).le]; ring

private lemma swarmW06C_s1_sq_sum (θ : BoundaryS1) : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
  have h1 : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hsq : ‖θ.1‖ ^ 2 = 1 := by rw [h1, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

private lemma swarmW06C_s1_mem_Icc (θ : BoundaryS1) : θ.1 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsum := swarmW06C_s1_sq_sum θ
  have hsq : (θ.1 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (θ.1 0)]
  rw [← sq_abs] at hsq
  exact abs_le.mp (by nlinarith [abs_nonneg (θ.1 1)])

/-- Action of a latitude map `h : Icc (-1) 1 → Icc (-1) 1` on `BoundaryS1`, preserving the sign
of the first coordinate `θ.1 0`. -/
def swarmW06CS1Fun (h : Set.Icc (-1 : ℝ) 1 → Set.Icc (-1 : ℝ) 1) (θ : BoundaryS1) : BoundaryS1 :=
  let s' := (h ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).1
  let r := Real.sqrt (1 - s' ^ 2)
  let c' := if 0 ≤ θ.1 0 then r else -r
  ⟨WithLp.toLp 2 ![c', s'], by
    rw [mem_sphere_zero_iff_norm]
    have hs' := (h ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).2
    have h1s : 0 ≤ 1 - s' ^ 2 := by
      have : |s'| ≤ 1 := abs_le.mpr hs'
      rw [← sq_abs] at *; nlinarith [abs_nonneg s']
    have hsq : ‖(WithLp.toLp 2 ![c', s'] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hc_sq : c' ^ 2 = r ^ 2 := by dsimp only [c']; split_ifs <;> ring
      rw [hc_sq]
      dsimp only [r]
      rw [Real.sq_sqrt h1s]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c', s'] : Euc 2)]⟩

lemma swarmW06CS1Fun_snd (h : Set.Icc (-1 : ℝ) 1 → Set.Icc (-1 : ℝ) 1) (θ : BoundaryS1) :
    (swarmW06CS1Fun h θ).1 1 = (h ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).1 := rfl

lemma swarmW06CS1Fun_continuous {h : Set.Icc (-1 : ℝ) 1 → Set.Icc (-1 : ℝ) 1}
    (hc : Continuous h)
    (h1 : (h ⟨1, by norm_num⟩).1 = 1) (hm1 : (h ⟨-1, by norm_num⟩).1 = -1) :
    Continuous (swarmW06CS1Fun h) := by
  have hθ0 : Continuous (fun θ : BoundaryS1 => θ.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
  have hθ1 : Continuous (fun θ : BoundaryS1 => θ.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val
  have hs' : Continuous (fun θ : BoundaryS1 => (h ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).1) :=
    continuous_subtype_val.comp (hc.comp (hθ1.subtype_mk _))
  have hr : Continuous (fun θ : BoundaryS1 =>
      Real.sqrt (1 - (h ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).1 ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hs'.pow 2))
  have hc' : Continuous (fun θ : BoundaryS1 =>
      if (0 : ℝ) ≤ θ.1 0 then Real.sqrt (1 - (h ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).1 ^ 2)
      else -Real.sqrt (1 - (h ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).1 ^ 2)) := by
    refine Continuous.if_le hr hr.neg continuous_const hθ0 fun θ hzero => ?_
    have h0 : θ.1 0 = 0 := hzero.symm
    have hsq : (θ.1 1) ^ 2 = 1 := by
      have hsum := swarmW06C_s1_sq_sum θ
      rw [h0] at hsum; linarith
    have habs : |θ.1 1| = 1 := by rw [← sq_abs] at hsq; nlinarith [abs_nonneg (θ.1 1)]
    have hs1 : (h ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).1 ^ 2 = 1 := by
      rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
      · have hsub : (⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩ : Set.Icc (-1 : ℝ) 1) = ⟨1, by norm_num⟩ :=
          Subtype.ext hp
        rw [hsub, h1]; norm_num
      · have hsub : (⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩ : Set.Icc (-1 : ℝ) 1) = ⟨-1, by norm_num⟩ :=
          Subtype.ext hn
        rw [hsub, hm1]; norm_num
    rw [hs1, sub_self, Real.sqrt_zero, neg_zero]
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · simpa using hc'
  · simpa using hs'

/-- Lift an endpoint-fixing self-homeomorphism of `[-1, 1]` to a self-homeomorphism of `BoundaryS1`. -/
def swarmW06CS1Homeo (h : Set.Icc (-1 : ℝ) 1 ≃ₜ Set.Icc (-1 : ℝ) 1)
    (h1 : (h ⟨1, by norm_num⟩).1 = 1) (hm1 : (h ⟨-1, by norm_num⟩).1 = -1) :
    BoundaryS1 ≃ₜ BoundaryS1 := by
  have hs1 : (h.symm ⟨1, by norm_num⟩).1 = 1 := by
    have : h ⟨1, by norm_num⟩ = ⟨1, by norm_num⟩ := Subtype.ext h1
    simpa [this] using congrArg Subtype.val (h.symm_apply_apply ⟨1, by norm_num⟩)
  have hsm1 : (h.symm ⟨-1, by norm_num⟩).1 = -1 := by
    have : h ⟨-1, by norm_num⟩ = ⟨-1, by norm_num⟩ := Subtype.ext hm1
    simpa [this] using congrArg Subtype.val (h.symm_apply_apply ⟨-1, by norm_num⟩)
  have hcomp : ∀ (e : Set.Icc (-1 : ℝ) 1 ≃ₜ Set.Icc (-1 : ℝ) 1),
      (e ⟨1, by norm_num⟩).1 = 1 → (e ⟨-1, by norm_num⟩).1 = -1 →
      ∀ θ : BoundaryS1, swarmW06CS1Fun e.symm (swarmW06CS1Fun e θ) = θ := by
    intro e he1 hem1 θ
    have hsub_eq : (⟨(swarmW06CS1Fun e θ).1 1, swarmW06C_s1_mem_Icc _⟩ : Set.Icc (-1 : ℝ) 1) =
        e ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩ := Subtype.ext rfl
    have hs_back : (e.symm ⟨(swarmW06CS1Fun e θ).1 1, swarmW06C_s1_mem_Icc _⟩).1 = θ.1 1 := by
      rw [hsub_eq, e.symm_apply_apply]
    have hcsq : 1 - (θ.1 1) ^ 2 = (θ.1 0) ^ 2 := by linarith [swarmW06C_s1_sq_sum θ]
    have hsqrt_back : Real.sqrt (1 - (e.symm ⟨(swarmW06CS1Fun e θ).1 1, swarmW06C_s1_mem_Icc _⟩).1 ^ 2) =
        |θ.1 0| := by
      rw [hs_back, hcsq, Real.sqrt_sq_eq_abs]
    apply Subtype.ext; ext i; fin_cases i
    · change (if 0 ≤ (swarmW06CS1Fun e θ).1 0 then
          Real.sqrt (1 - (e.symm ⟨(swarmW06CS1Fun e θ).1 1, swarmW06C_s1_mem_Icc _⟩).1 ^ 2)
        else -Real.sqrt (1 - (e.symm ⟨(swarmW06CS1Fun e θ).1 1, swarmW06C_s1_mem_Icc _⟩).1 ^ 2)) = θ.1 0
      rw [hsqrt_back]
      rcases lt_trichotomy (θ.1 0) 0 with hneg | hzero | hpos
      · have hs_lt : |θ.1 1| < 1 := by
          have : (θ.1 1) ^ 2 < 1 := by nlinarith [swarmW06C_s1_sq_sum θ]
          rw [← sq_abs] at this; nlinarith [abs_nonneg (θ.1 1)]
        have hs'_ne1 : (e ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).1 ≠ 1 := by
          intro hq
          have : e ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩ = e ⟨1, by norm_num⟩ := Subtype.ext (by rw [hq, he1])
          have h1eq := congrArg Subtype.val (e.injective this)
          dsimp only at h1eq; rw [h1eq] at hs_lt; norm_num at hs_lt
        have hs'_nem1 : (e ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).1 ≠ -1 := by
          intro hq
          have : e ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩ = e ⟨-1, by norm_num⟩ := Subtype.ext (by rw [hq, hem1])
          have h1eq := congrArg Subtype.val (e.injective this)
          dsimp only at h1eq; rw [h1eq] at hs_lt; norm_num at hs_lt
        have hs'_b := (e ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).2
        have hrad : 0 < 1 - (e ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).1 ^ 2 := by
          have hlt1 : (e ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).1 < 1 := lt_of_le_of_ne hs'_b.2 hs'_ne1
          have hgt1 : -1 < (e ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).1 := lt_of_le_of_ne hs'_b.1 hs'_nem1.symm
          nlinarith
        have hc'_neg : (swarmW06CS1Fun e θ).1 0 < 0 := by
          change (if 0 ≤ θ.1 0 then _ else -Real.sqrt (1 - (e ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).1 ^ 2)) < 0
          rw [ite_eq_right (not_le.mpr hneg)]
          exact neg_neg_of_pos (Real.sqrt_pos.mpr hrad)
        rw [ite_eq_right (not_le.mpr hc'_neg), abs_of_neg hneg, neg_neg]
      · rw [hzero, abs_zero, neg_zero]; split_ifs <;> rfl
      · have hc'_nn : 0 ≤ (swarmW06CS1Fun e θ).1 0 := by
          change 0 ≤ (if 0 ≤ θ.1 0 then Real.sqrt (1 - (e ⟨θ.1 1, swarmW06C_s1_mem_Icc θ⟩).1 ^ 2) else _)
          rw [ite_eq_left hpos.le]; exact Real.sqrt_nonneg _
        rw [ite_eq_left hc'_nn, abs_of_pos hpos]
    · exact hs_back
  exact
    { toFun := swarmW06CS1Fun h
      invFun := swarmW06CS1Fun h.symm
      left_inv := hcomp h h1 hm1
      right_inv := hcomp h.symm hs1 hsm1
      continuous_toFun := swarmW06CS1Fun_continuous h.continuous h1 hm1
      continuous_invFun := swarmW06CS1Fun_continuous h.symm.continuous hs1 hsm1 }

end ElementaryHomeos

/-! ## Section 2: General profile smoothing homeomorphism on `boostAnnulusOpen δ` -/

section ProfileSmoothing

/-- Hypotheses for a symmetric sheet profile `φ : ℝ → ℝ` on `[-1, s₂]` matching the smooth collar's
two obstacle sheets in cube coordinates `a4CubeOpen (1 + δ)`. -/
structure SwarmW06CProfile (δ s₁ s₂ : ℝ) (φ : ℝ → ℝ) : Prop where
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  s₁_pos : 0 < s₁
  s₁_lt_s₂ : s₁ < s₂
  s₂_lt_one : s₂ < 1
  cont : ContinuousOn φ (Set.Icc (-1) s₂)
  mono_neg : MonotoneOn φ (Set.Icc (-1) 0)
  strict_pos : StrictMonoOn φ (Set.Icc 0 s₂)
  gt_neg_one : -1 < φ (-1)
  zero_lt_one : φ 0 < 1
  at_s₁ : φ s₁ = 1
  at_s₂ : φ s₂ = 1 + δ

/-- Inverse latitude profile `τ⁻¹` on `[0, 1]` matching the PL obstacle of slope `lam ≥ 4`
to the smooth profile `φ` on `[0, s₂]`. -/
def swarmW06CTauInvPos (lam δ s₁ s₂ : ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ s₁ then (1 / lam) * ((φ u - φ (-u)) / (1 - φ (-u)))
  else if u ≤ s₂ then (1 / lam) * φ u
  else (1 + δ) / lam + (1 - (1 + δ) / lam) * ((u - s₂) / (1 - s₂))

/-- Odd extension `τ⁻¹` on `[-1, 1]`. -/
def swarmW06CTauInv (lam δ s₁ s₂ : ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  if 0 ≤ u then swarmW06CTauInvPos lam δ s₁ s₂ φ u
  else -swarmW06CTauInvPos lam δ s₁ s₂ φ (-u)

lemma SwarmW06CProfile.neg_mem_Ioo {δ s₁ s₂ : ℝ} {φ : ℝ → ℝ}
    (hP : SwarmW06CProfile δ s₁ s₂ φ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    -1 < φ (-u) ∧ φ (-u) < 1 := by
  have hm1 : φ (-1) ≤ φ (-u) :=
    hP.mono_neg ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hm2 : φ (-u) ≤ φ 0 :=
    hP.mono_neg ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
  exact ⟨lt_of_lt_of_le hP.gt_neg_one hm1, lt_of_le_of_lt hm2 hP.zero_lt_one⟩

lemma SwarmW06CProfile.at_zero_tauInvPos {δ s₁ s₂ lam : ℝ} {φ : ℝ → ℝ}
    (hP : SwarmW06CProfile δ s₁ s₂ φ) :
    swarmW06CTauInvPos lam δ s₁ s₂ φ 0 = 0 := by
  unfold swarmW06CTauInvPos
  rw [ite_eq_left hP.s₁_pos.le]; simp

lemma SwarmW06CProfile.at_one_tauInvPos {δ s₁ s₂ lam : ℝ} {φ : ℝ → ℝ}
    (hP : SwarmW06CProfile δ s₁ s₂ φ) :
    swarmW06CTauInvPos lam δ s₁ s₂ φ 1 = 1 := by
  unfold swarmW06CTauInvPos
  have hs1 : ¬ ((1 : ℝ) ≤ s₁) := not_le.mpr (hP.s₁_lt_s₂.trans hP.s₂_lt_one)
  have hs2 : ¬ ((1 : ℝ) ≤ s₂) := not_le.mpr hP.s₂_lt_one
  rw [ite_eq_right hs1, ite_eq_right hs2, div_self (by linarith [hP.s₂_lt_one] : 1 - s₂ ≠ 0)]
  ring

lemma SwarmW06CProfile.tauInvPos_continuousOn {δ s₁ s₂ lam : ℝ} {φ : ℝ → ℝ}
    (hP : SwarmW06CProfile δ s₁ s₂ φ) :
    ContinuousOn (swarmW06CTauInvPos lam δ s₁ s₂ φ) (Set.Icc 0 1) := by
  have hφ_pos : ContinuousOn φ (Set.Icc 0 s₂) :=
    hP.cont.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hφ_neg : ContinuousOn (fun u => φ (-u)) (Set.Icc 0 s₁) :=
    hP.cont.comp continuous_neg.continuousOn fun u hu =>
      ⟨by linarith [hu.2, hP.s₁_lt_s₂, hP.s₂_lt_one], by linarith [hu.1, hP.s₁_pos, hP.s₁_lt_s₂]⟩
  have h1_cont : ContinuousOn (fun u => (1 / lam) * ((φ u - φ (-u)) / (1 - φ (-u)))) (Set.Icc 0 s₁) := by
    refine continuousOn_const.mul (((hφ_pos.mono fun x hx => ⟨(by exact hx.1), (by exact hx.2.trans hP.s₁_lt_s₂.le)⟩).sub hφ_neg).div
      (continuousOn_const.sub hφ_neg) fun u hu => ?_)
    have hlt := (hP.neg_mem_Ioo hu.1 (hu.2.trans (hP.s₁_lt_s₂.trans hP.s₂_lt_one).le)).2
    linarith
  have h2_cont : ContinuousOn (fun u => (1 / lam) * φ u) (Set.Icc s₁ s₂) :=
    continuousOn_const.mul (hφ_pos.mono fun x hx => ⟨hP.s₁_pos.le.trans hx.1, hx.2⟩)
  have h3_cont : ContinuousOn (fun u => (1 + δ) / lam + (1 - (1 + δ) / lam) * ((u - s₂) / (1 - s₂)))
      (Set.Icc s₂ 1) :=
    continuousOn_const.add (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).div_const _))
  have hEq1 : Set.EqOn (swarmW06CTauInvPos lam δ s₁ s₂ φ)
      (fun u => (1 / lam) * ((φ u - φ (-u)) / (1 - φ (-u)))) (Set.Icc 0 s₁) := fun u hu => by
    unfold swarmW06CTauInvPos; rw [ite_eq_left hu.2]
  have hEq2 : Set.EqOn (swarmW06CTauInvPos lam δ s₁ s₂ φ)
      (fun u => (1 / lam) * φ u) (Set.Icc s₁ s₂) := fun u hu => by
    unfold swarmW06CTauInvPos
    by_cases h : u ≤ s₁
    · have hu1 : u = s₁ := le_antisymm h hu.1
      rw [hu1, ite_eq_left le_rfl, hP.at_s₁]
      have hne : 1 - φ (-s₁) ≠ 0 := by
        linarith [(hP.neg_mem_Ioo hP.s₁_pos.le (hP.s₁_lt_s₂.trans hP.s₂_lt_one).le).2]
      rw [div_self hne]; dsimp only; rw [hP.at_s₁]
    · rw [ite_eq_right h, ite_eq_left hu.2]
  have hEq3 : Set.EqOn (swarmW06CTauInvPos lam δ s₁ s₂ φ)
      (fun u => (1 + δ) / lam + (1 - (1 + δ) / lam) * ((u - s₂) / (1 - s₂))) (Set.Icc s₂ 1) := fun u hu => by
    unfold swarmW06CTauInvPos
    have hns1 : ¬ u ≤ s₁ := not_le.mpr (lt_of_lt_of_le hP.s₁_lt_s₂ hu.1)
    rw [ite_eq_right hns1]
    by_cases h : u ≤ s₂
    · have hu2 : u = s₂ := le_antisymm h hu.1
      rw [hu2, ite_eq_left le_rfl, hP.at_s₂]; ring
    · rw [ite_eq_right h]
  have h12 : ContinuousOn (swarmW06CTauInvPos lam δ s₁ s₂ φ) (Set.Icc 0 s₂) := by
    have hun : Set.Icc (0 : ℝ) s₂ = Set.Icc 0 s₁ ∪ Set.Icc s₁ s₂ :=
      (Set.Icc_union_Icc_eq_Icc hP.s₁_pos.le hP.s₁_lt_s₂.le).symm
    rw [hun]
    exact ContinuousOn.union_of_isClosed (h1_cont.congr hEq1) (h2_cont.congr hEq2) isClosed_Icc isClosed_Icc
  have hun' : Set.Icc (0 : ℝ) 1 = Set.Icc 0 s₂ ∪ Set.Icc s₂ 1 :=
    (Set.Icc_union_Icc_eq_Icc (hP.s₁_pos.trans hP.s₁_lt_s₂).le hP.s₂_lt_one.le).symm
  rw [hun']
  exact ContinuousOn.union_of_isClosed h12 (h3_cont.congr hEq3) isClosed_Icc isClosed_Icc

lemma SwarmW06CProfile.tauInvPos_strictMonoOn {δ s₁ s₂ lam : ℝ} {φ : ℝ → ℝ}
    (hP : SwarmW06CProfile δ s₁ s₂ φ) (hlam : 4 ≤ lam) :
    StrictMonoOn (swarmW06CTauInvPos lam δ s₁ s₂ φ) (Set.Icc 0 1) := by
  have hlam_pos : 0 < lam := by linarith
  have h1lam_pos : 0 < 1 / lam := div_pos one_pos hlam_pos
  have hrem_pos : 0 < 1 - (1 + δ) / lam := by
    have : (1 + δ) / lam ≤ 2 / 4 := div_le_div₀ (by linarith [hP.δ_pos]) (by linarith [hP.δ_le]) (by norm_num) hlam
    linarith
  have hg_strict : ∀ u v, 0 ≤ u → u < v → v ≤ s₁ →
      (φ u - φ (-u)) / (1 - φ (-u)) < (φ v - φ (-v)) / (1 - φ (-v)) := by
    intro u v hu0 huv hv1
    have hv0 : 0 ≤ v := hu0.trans huv.le
    have hu1 : u ≤ 1 := (huv.le.trans hv1).trans (hP.s₁_lt_s₂.trans hP.s₂_lt_one).le
    have hv1' : v ≤ 1 := hv1.trans (hP.s₁_lt_s₂.trans hP.s₂_lt_one).le
    have hdu : 0 < 1 - φ (-u) := by linarith [(hP.neg_mem_Ioo hu0 hu1).2]
    have hdv : 0 < 1 - φ (-v) := by linarith [(hP.neg_mem_Ioo hv0 hv1').2]
    have hφ_lt : φ u < φ v :=
      hP.strict_pos ⟨hu0, (huv.le.trans hv1).trans hP.s₁_lt_s₂.le⟩
        ⟨hv0, hv1.trans hP.s₁_lt_s₂.le⟩ huv
    have hφ_le1 : φ v ≤ 1 := by
      rw [← hP.at_s₁]
      exact hP.strict_pos.monotoneOn ⟨hv0, hv1.trans hP.s₁_lt_s₂.le⟩
        ⟨hP.s₁_pos.le, hP.s₁_lt_s₂.le⟩ hv1
    have hneg_le : φ (-v) ≤ φ (-u) :=
      hP.mono_neg ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have h1 : 1 - (φ v - φ (-v)) / (1 - φ (-v)) = (1 - φ v) / (1 - φ (-v)) := by
      field_simp [hdv.ne']; ring
    have h2 : 1 - (φ u - φ (-u)) / (1 - φ (-u)) = (1 - φ u) / (1 - φ (-u)) := by
      field_simp [hdu.ne']; ring
    have hcomp : (1 - φ v) / (1 - φ (-v)) < (1 - φ u) / (1 - φ (-u)) := by
      rw [div_lt_div_iff₀ hdv hdu]
      nlinarith
    linarith
  have hAt1 : swarmW06CTauInvPos lam δ s₁ s₂ φ s₁ = 1 / lam := by
    unfold swarmW06CTauInvPos
    rw [ite_eq_left le_rfl, hP.at_s₁]
    have hne : 1 - φ (-s₁) ≠ 0 := by
      linarith [(hP.neg_mem_Ioo hP.s₁_pos.le (hP.s₁_lt_s₂.trans hP.s₂_lt_one).le).2]
    rw [div_self hne, mul_one]
  have hAt2 : swarmW06CTauInvPos lam δ s₁ s₂ φ s₂ = (1 + δ) / lam := by
    unfold swarmW06CTauInvPos
    rw [ite_eq_right (not_le.mpr hP.s₁_lt_s₂), ite_eq_left le_rfl, hP.at_s₂]; ring
  have hseg1 : StrictMonoOn (swarmW06CTauInvPos lam δ s₁ s₂ φ) (Set.Icc 0 s₁) := by
    intro u hu v hv huv
    unfold swarmW06CTauInvPos
    rw [ite_eq_left hu.2, ite_eq_left hv.2]
    exact mul_lt_mul_of_pos_left (hg_strict u v hu.1 huv hv.2) h1lam_pos
  have hseg2 : StrictMonoOn (swarmW06CTauInvPos lam δ s₁ s₂ φ) (Set.Icc s₁ s₂) := by
    intro u hu v hv huv
    have hv_gt : s₁ < v := lt_of_le_of_lt hu.1 huv
    have hv_eq : swarmW06CTauInvPos lam δ s₁ s₂ φ v = (1 / lam) * φ v := by
      unfold swarmW06CTauInvPos; rw [ite_eq_right (not_le.mpr hv_gt), ite_eq_left hv.2]
    have hu_eq : swarmW06CTauInvPos lam δ s₁ s₂ φ u = (1 / lam) * φ u := by
      by_cases h : u = s₁
      · rw [h, hAt1, hP.at_s₁, mul_one]
      · unfold swarmW06CTauInvPos
        rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm h))), ite_eq_left hu.2]
    rw [hu_eq, hv_eq]
    exact mul_lt_mul_of_pos_left
      (hP.strict_pos ⟨hP.s₁_pos.le.trans hu.1, hu.2⟩ ⟨hP.s₁_pos.le.trans hv.1, hv.2⟩ huv) h1lam_pos
  have hseg3 : StrictMonoOn (swarmW06CTauInvPos lam δ s₁ s₂ φ) (Set.Icc s₂ 1) := by
    intro u hu v hv huv
    have hv_gt2 : s₂ < v := lt_of_le_of_lt hu.1 huv
    have hv_eq : swarmW06CTauInvPos lam δ s₁ s₂ φ v =
        (1 + δ) / lam + (1 - (1 + δ) / lam) * ((v - s₂) / (1 - s₂)) := by
      unfold swarmW06CTauInvPos
      rw [ite_eq_right (not_le.mpr (hP.s₁_lt_s₂.trans hv_gt2)), ite_eq_right (not_le.mpr hv_gt2)]
    have hu_eq : swarmW06CTauInvPos lam δ s₁ s₂ φ u =
        (1 + δ) / lam + (1 - (1 + δ) / lam) * ((u - s₂) / (1 - s₂)) := by
      by_cases h : u = s₂
      · rw [h, hAt2]; ring
      · have hu_gt2 : s₂ < u := lt_of_le_of_ne hu.1 (Ne.symm h)
        unfold swarmW06CTauInvPos
        rw [ite_eq_right (not_le.mpr (hP.s₁_lt_s₂.trans hu_gt2)), ite_eq_right (not_le.mpr hu_gt2)]
    rw [hu_eq, hv_eq]
    have hd : (u - s₂) / (1 - s₂) < (v - s₂) / (1 - s₂) :=
      div_lt_div_of_pos_right (by linarith) (by linarith [hP.s₂_lt_one])
    nlinarith
  intro u hu v hv huv
  by_cases hu1 : u ≤ s₁
  · by_cases hv1 : v ≤ s₁
    · exact hseg1 ⟨hu.1, hu1⟩ ⟨hv.1, hv1⟩ huv
    · push Not at hv1
      have h_le : swarmW06CTauInvPos lam δ s₁ s₂ φ u ≤ swarmW06CTauInvPos lam δ s₁ s₂ φ s₁ :=
        hseg1.monotoneOn ⟨hu.1, hu1⟩ ⟨hP.s₁_pos.le, le_rfl⟩ hu1
      by_cases hv2 : v ≤ s₂
      · exact lt_of_le_of_lt h_le (hseg2 ⟨le_rfl, hP.s₁_lt_s₂.le⟩ ⟨hv1.le, hv2⟩ hv1)
      · push Not at hv2
        have h_lt2 : swarmW06CTauInvPos lam δ s₁ s₂ φ s₁ < swarmW06CTauInvPos lam δ s₁ s₂ φ s₂ :=
          hseg2 ⟨le_rfl, hP.s₁_lt_s₂.le⟩ ⟨hP.s₁_lt_s₂.le, le_rfl⟩ hP.s₁_lt_s₂
        exact lt_trans (lt_of_le_of_lt h_le h_lt2) (hseg3 ⟨le_rfl, hP.s₂_lt_one.le⟩ ⟨hv2.le, hv.2⟩ hv2)
  · push Not at hu1
    by_cases hu2 : u ≤ s₂
    · by_cases hv2 : v ≤ s₂
      · exact hseg2 ⟨hu1.le, hu2⟩ ⟨(hu1.trans huv).le, hv2⟩ huv
      · push Not at hv2
        have h_le : swarmW06CTauInvPos lam δ s₁ s₂ φ u ≤ swarmW06CTauInvPos lam δ s₁ s₂ φ s₂ :=
          hseg2.monotoneOn ⟨hu1.le, hu2⟩ ⟨hP.s₁_lt_s₂.le, le_rfl⟩ hu2
        exact lt_of_le_of_lt h_le (hseg3 ⟨le_rfl, hP.s₂_lt_one.le⟩ ⟨hv2.le, hv.2⟩ hv2)
    · push Not at hu2
      exact hseg3 ⟨hu2.le, hu.2⟩ ⟨(hu2.trans huv).le, hv.2⟩ huv

lemma SwarmW06CProfile.tauInv_odd (lam δ s₁ s₂ : ℝ) (φ : ℝ → ℝ) (hP : SwarmW06CProfile δ s₁ s₂ φ)
    (u : ℝ) :
    swarmW06CTauInv lam δ s₁ s₂ φ (-u) = -swarmW06CTauInv lam δ s₁ s₂ φ u := by
  unfold swarmW06CTauInv
  rcases lt_trichotomy u 0 with hn | rfl | hp
  · rw [ite_eq_left (by linarith : (0 : ℝ) ≤ -u), ite_eq_right (not_le.mpr hn), neg_neg]
  · simp [hP.at_zero_tauInvPos]
  · rw [ite_eq_right (by linarith : ¬ (0 : ℝ) ≤ -u), ite_eq_left hp.le, neg_neg]

/-- The explicit latitude homeomorphism `τ : Icc (-1) 1 ≃ₜ Icc (-1) 1` (constructed as the inverse
of `swarmW06CTauInv` via compactness of `[-1, 1]`). -/
def swarmW06CTauHomeo {lam δ s₁ s₂ : ℝ} {φ : ℝ → ℝ}
    (hP : SwarmW06CProfile δ s₁ s₂ φ) (hlam : 4 ≤ lam) :
    Set.Icc (-1 : ℝ) 1 ≃ₜ Set.Icc (-1 : ℝ) 1 := by
  have hcont : ContinuousOn (swarmW06CTauInv lam δ s₁ s₂ φ) (Set.Icc (-1) 1) := by
    have hun : Set.Icc (-1 : ℝ) 1 = Set.Icc (-1) 0 ∪ Set.Icc 0 1 :=
      (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hun]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · have hneg : ContinuousOn (fun u => -swarmW06CTauInvPos lam δ s₁ s₂ φ (-u)) (Set.Icc (-1) 0) :=
        (hP.tauInvPos_continuousOn.comp continuous_neg.continuousOn fun u hu =>
          ⟨by linarith [hu.2], by linarith [hu.1]⟩).neg
      refine hneg.congr fun u hu => ?_
      unfold swarmW06CTauInv
      by_cases h0 : 0 ≤ u
      · have hu0 : u = 0 := le_antisymm hu.2 h0
        rw [hu0]; simp [hP.at_zero_tauInvPos]
      · rw [ite_eq_right h0]
    · exact hP.tauInvPos_continuousOn.congr fun u hu => by
        unfold swarmW06CTauInv; rw [ite_eq_left hu.1]
  have hstrict : StrictMonoOn (swarmW06CTauInv lam δ s₁ s₂ φ) (Set.Icc (-1) 1) := by
    have hpos_sm := hP.tauInvPos_strictMonoOn hlam
    have h0 : swarmW06CTauInvPos lam δ s₁ s₂ φ 0 = 0 := hP.at_zero_tauInvPos
    intro u hu v hv huv
    rcases le_or_gt 0 u with hu0 | hu0
    · unfold swarmW06CTauInv
      rw [ite_eq_left hu0, ite_eq_left (hu0.trans huv.le)]
      exact hpos_sm ⟨hu0, hu.2⟩ ⟨hu0.trans huv.le, hv.2⟩ huv
    · rcases le_or_gt 0 v with hv0 | hv0
      · unfold swarmW06CTauInv
        rw [ite_eq_right (not_le.mpr hu0), ite_eq_left hv0]
        have h1 : 0 < swarmW06CTauInvPos lam δ s₁ s₂ φ (-u) := by
          rw [← h0]; exact hpos_sm ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith [hu.1]⟩ (by linarith)
        have h2 : 0 ≤ swarmW06CTauInvPos lam δ s₁ s₂ φ v := by
          rw [← h0]; exact hpos_sm.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hv0, hv.2⟩ hv0
        linarith
      · unfold swarmW06CTauInv
        rw [ite_eq_right (not_le.mpr hu0), ite_eq_right (not_le.mpr hv0)]
        have hlt : swarmW06CTauInvPos lam δ s₁ s₂ φ (-v) < swarmW06CTauInvPos lam δ s₁ s₂ φ (-u) :=
          hpos_sm ⟨by linarith, by linarith [hv.1]⟩ ⟨by linarith, by linarith [hu.1]⟩ (by linarith)
        linarith
  have hm1 : swarmW06CTauInv lam δ s₁ s₂ φ (-1) = -1 := by
    unfold swarmW06CTauInv; rw [ite_eq_right (by norm_num : ¬ (0 : ℝ) ≤ -1)]; simp [hP.at_one_tauInvPos]
  have hp1 : swarmW06CTauInv lam δ s₁ s₂ φ 1 = 1 := by
    unfold swarmW06CTauInv; rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1)]; exact hP.at_one_tauInvPos
  let f : Set.Icc (-1 : ℝ) 1 → Set.Icc (-1 : ℝ) 1 := fun x =>
    ⟨swarmW06CTauInv lam δ s₁ s₂ φ x.1, by
      have hlo := hstrict.monotoneOn ⟨le_rfl, by norm_num⟩ x.2 x.2.1
      have hhi := hstrict.monotoneOn x.2 ⟨by norm_num, le_rfl⟩ x.2.2
      rw [hm1] at hlo; rw [hp1] at hhi
      exact ⟨hlo, hhi⟩⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact continuousOn_iff_continuous_domRestrict.mp hcont
  have hf_inj : Function.Injective f := fun x y hxy =>
    Subtype.ext (hstrict.injOn x.2 y.2 (congrArg Subtype.val hxy))
  have hf_surj : Function.Surjective f := fun y => by
    have hmem : y.1 ∈ Set.Icc (swarmW06CTauInv lam δ s₁ s₂ φ (-1)) (swarmW06CTauInv lam δ s₁ s₂ φ 1) := by
      rw [hm1, hp1]; exact y.2
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont hmem
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  haveI : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Set.Icc (-1 : ℝ) 1 ≃ Set.Icc (-1 : ℝ) 1 := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he_cont : Continuous e := hf_cont
  exact (he_cont.homeoOfEquivCompactToT2).symm

lemma swarmW06CTauHomeo_symm_val {lam δ s₁ s₂ : ℝ} {φ : ℝ → ℝ}
    (hP : SwarmW06CProfile δ s₁ s₂ φ) (hlam : 4 ≤ lam) (x : Set.Icc (-1 : ℝ) 1) :
    ((swarmW06CTauHomeo hP hlam).symm x).1 = swarmW06CTauInv lam δ s₁ s₂ φ x.1 := rfl

lemma swarmW06CTauHomeo_one {lam δ s₁ s₂ : ℝ} {φ : ℝ → ℝ}
    (hP : SwarmW06CProfile δ s₁ s₂ φ) (hlam : 4 ≤ lam) :
    (swarmW06CTauHomeo hP hlam ⟨1, by norm_num⟩).1 = 1 := by
  have h1 : (swarmW06CTauHomeo hP hlam).symm ⟨1, by norm_num⟩ = ⟨1, by norm_num⟩ := by
    apply Subtype.ext
    rw [swarmW06CTauHomeo_symm_val]
    unfold swarmW06CTauInv; rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1)]; exact hP.at_one_tauInvPos
  have := congrArg (swarmW06CTauHomeo hP hlam) h1
  rw [Homeomorph.apply_symm_apply] at this
  exact congrArg Subtype.val this.symm

lemma swarmW06CTauHomeo_neg_one {lam δ s₁ s₂ : ℝ} {φ : ℝ → ℝ}
    (hP : SwarmW06CProfile δ s₁ s₂ φ) (hlam : 4 ≤ lam) :
    (swarmW06CTauHomeo hP hlam ⟨-1, by norm_num⟩).1 = -1 := by
  have h1 : (swarmW06CTauHomeo hP hlam).symm ⟨-1, by norm_num⟩ = ⟨-1, by norm_num⟩ := by
    apply Subtype.ext
    rw [swarmW06CTauHomeo_symm_val]
    unfold swarmW06CTauInv; rw [ite_eq_right (by norm_num : ¬ (0 : ℝ) ≤ -1)]; simp [hP.at_one_tauInvPos]
  have := congrArg (swarmW06CTauHomeo hP hlam) h1
  rw [Homeomorph.apply_symm_apply] at this
  exact congrArg Subtype.val this.symm

/-- **Cube-coordinate profile smoothing homeomorphism** `a4CubeOpen (1 + δ) ≃ₜ a4CubeOpen (1 + δ)`.
Preserves `a4CubeBox 1` and carries `boostFlatObstacle lam` exactly onto the smooth profile obstacle
with sheets `v₁ = φ(s)` (for `v₀ = 0, s < s₂`) and `v₁ = φ(-s)` (for `v₂ = 0, -s < s₂`). -/
def swarmW06CCubeSmoothingHomeo {lam δ s₁ s₂ : ℝ} {φ : ℝ → ℝ}
    (hP : SwarmW06CProfile δ s₁ s₂ φ) (hlam : 4 ≤ lam) :
    a4CubeOpen (1 + δ) ≃ₜ a4CubeOpen (1 + δ) := by
  let τ := swarmW06CTauHomeo hP hlam
  let Θ : BoundaryS1 ≃ₜ BoundaryS1 :=
    swarmW06CS1Homeo τ (swarmW06CTauHomeo_one hP hlam) (swarmW06CTauHomeo_neg_one hP hlam)
  let A : BoundaryS1 → ℝ := fun θ => φ (-|θ.1 1|)
  have hA_bounds : ∀ θ : BoundaryS1, -1 < A θ ∧ A θ < 1 := fun θ => by
    have hm := swarmW06C_s1_mem_Icc θ
    exact hP.neg_mem_Ioo (abs_nonneg _) (abs_le.mpr hm)
  have hA_cont : Continuous A := by
    have habs : Continuous (fun θ : BoundaryS1 => -|θ.1 1|) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).abs).neg
    have hmem : ∀ θ : BoundaryS1, -|θ.1 1| ∈ Set.Icc (-1 : ℝ) s₂ := fun θ => by
      have hm := abs_le.mpr (swarmW06C_s1_mem_Icc θ)
      exact ⟨by linarith, by linarith [abs_nonneg (θ.1 1), hP.s₁_pos, hP.s₁_lt_s₂]⟩
    exact hP.cont.comp_continuous habs hmem
  let toF : a4CubeOpen (1 + δ) → a4CubeOpen (1 + δ) := fun p =>
    let θ' := Θ p.1.1
    let v' : Euc 3 := WithLp.toLp 2 ![p.1.2 0, swarmW06CTentShift 0 (A θ') (p.1.2 1), p.1.2 2]
    ⟨(θ', v'), by
      change a4CubeNorm v' < 1 + δ
      unfold a4CubeNorm
      have hv0 : |p.1.2 0| < 1 + δ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) p.2
      have hv1 : |p.1.2 1| < 1 + δ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) p.2
      have hv2 : |p.1.2 2| < 1 + δ := lt_of_le_of_lt (le_max_right _ _) p.2
      have h1' : |swarmW06CTentShift 0 (A θ') (p.1.2 1)| < 1 + δ :=
        (swarmW06CTentShift_abs_lt_iff (by norm_num) (by norm_num)
          (hA_bounds θ').1 (hA_bounds θ').2 (by linarith [hP.δ_pos])).mpr hv1
      exact max_lt (max_lt hv0 h1') hv2⟩
  let invF : a4CubeOpen (1 + δ) → a4CubeOpen (1 + δ) := fun q =>
    let θ := Θ.symm q.1.1
    let v : Euc 3 := WithLp.toLp 2 ![q.1.2 0, swarmW06CTentShift (A q.1.1) 0 (q.1.2 1), q.1.2 2]
    ⟨(θ, v), by
      change a4CubeNorm v < 1 + δ
      unfold a4CubeNorm
      have hv0 : |q.1.2 0| < 1 + δ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) q.2
      have hv1 : |q.1.2 1| < 1 + δ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) q.2
      have hv2 : |q.1.2 2| < 1 + δ := lt_of_le_of_lt (le_max_right _ _) q.2
      have h1' : |swarmW06CTentShift (A q.1.1) 0 (q.1.2 1)| < 1 + δ :=
        (swarmW06CTentShift_abs_lt_iff (hA_bounds q.1.1).1 (hA_bounds q.1.1).2
          (by norm_num) (by norm_num) (by linarith [hP.δ_pos])).mpr hv1
      exact max_lt (max_lt hv0 h1') hv2⟩
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun p => by
        apply Subtype.ext; ext1
        · exact Θ.symm_apply_apply p.1.1
        · ext i; fin_cases i
          · rfl
          · exact swarmW06CTentShift_inv (by norm_num) (by norm_num)
              (hA_bounds (Θ p.1.1)).1 (hA_bounds (Θ p.1.1)).2
          · rfl
      right_inv := fun q => by
        apply Subtype.ext; ext1
        · exact Θ.apply_symm_apply q.1.1
        · ext i; fin_cases i
          · rfl
          · change swarmW06CTentShift 0 (A (Θ (Θ.symm q.1.1)))
              (swarmW06CTentShift (A q.1.1) 0 (q.1.2 1)) = q.1.2 1
            rw [Θ.apply_symm_apply]
            exact swarmW06CTentShift_inv (hA_bounds q.1.1).1 (hA_bounds q.1.1).2
              (by norm_num) (by norm_num)
          · rfl
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hθ' : Continuous (fun p : a4CubeOpen (1 + δ) => Θ p.1.1) :=
          Θ.continuous.comp (continuous_fst.comp continuous_subtype_val)
        have hv (i : Fin 3) : Continuous (fun p : a4CubeOpen (1 + δ) => p.1.2 i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp continuous_subtype_val)
        have hv' : Continuous (fun p : a4CubeOpen (1 + δ) => (toF p).1.2) := by
          refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact hv 0
          · exact swarmW06CTentShift_continuous continuous_const (hA_cont.comp hθ') (hv 1)
              (fun _ => by norm_num) (fun _ => by norm_num)
          · exact hv 2
        exact hθ'.prodMk hv'
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hθ : Continuous (fun q : a4CubeOpen (1 + δ) => Θ.symm q.1.1) :=
          Θ.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)
        have hθq : Continuous (fun q : a4CubeOpen (1 + δ) => q.1.1) :=
          continuous_fst.comp continuous_subtype_val
        have hv (i : Fin 3) : Continuous (fun q : a4CubeOpen (1 + δ) => q.1.2 i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp continuous_subtype_val)
        have hv' : Continuous (fun q : a4CubeOpen (1 + δ) => (invF q).1.2) := by
          refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact hv 0
          · exact swarmW06CTentShift_continuous (hA_cont.comp hθq) continuous_const (hv 1)
              (fun q => (hA_bounds q.1.1).1) (fun q => (hA_bounds q.1.1).2)
          · exact hv 2
        exact hθ.prodMk hv' }

/-- Core sheet-matching equivalence for `swarmW06CCubeSmoothingHomeo`: for either sign `σ = ±1`,
`v₁' = φ (σ * s')` with `σ * s' < s₂` holds iff `v₁ = max 0 (lam * (σ * s))`. -/
private lemma swarmW06CCubeSmoothingHomeo_sheet_iff {lam δ s₁ s₂ : ℝ} {φ : ℝ → ℝ}
    (hP : SwarmW06CProfile δ s₁ s₂ φ) (hlam : 4 ≤ lam)
    (p : a4CubeOpen (1 + δ)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    let q := swarmW06CCubeSmoothingHomeo hP hlam p
    (σ * q.1.1.1 1 < s₂ ∧ q.1.2 1 = φ (σ * q.1.1.1 1)) ↔
      p.1.2 1 = max 0 (lam * (σ * p.1.1.1 1)) := by
  intro q
  set s := p.1.1.1 1
  set s' := q.1.1.1 1
  set v₁ := p.1.2 1
  set v₁' := q.1.2 1
  set a := φ (-|s'|)
  have hlam_pos : 0 < lam := by linarith
  have hs'_mem : s' ∈ Set.Icc (-1 : ℝ) 1 := swarmW06C_s1_mem_Icc q.1.1
  have ha_b : -1 < a ∧ a < 1 := hP.neg_mem_Ioo (abs_nonneg s') (abs_le.mpr hs'_mem)
  have hv₁_lt : |v₁| < 1 + δ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) p.2
  have hv₁'_eq : v₁' = swarmW06CTentShift 0 a v₁ := rfl
  have hs_eq : s = swarmW06CTauInv lam δ s₁ s₂ φ s' := by
    have hτ : (swarmW06CTauHomeo hP hlam) ⟨s, swarmW06C_s1_mem_Icc p.1.1⟩ =
        ⟨s', hs'_mem⟩ := Subtype.ext rfl
    have h1 := congrArg (fun x => ((swarmW06CTauHomeo hP hlam).symm x).1) hτ
    rw [Homeomorph.symm_apply_apply, swarmW06CTauHomeo_symm_val] at h1
    exact h1
  have hσs : σ * s = swarmW06CTauInv lam δ s₁ s₂ φ (σ * s') := by
    rcases hσ with rfl | rfl
    · simpa using hs_eq
    · rw [neg_one_mul, neg_one_mul, hs_eq, hP.tauInv_odd]
  have hσs'_mem : σ * s' ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases hσ with rfl | rfl
    · simpa using hs'_mem
    · exact ⟨by linarith [hs'_mem.2], by linarith [hs'_mem.1]⟩
  have habs_eq : |σ * s'| = |s'| := by
    rcases hσ with rfl | rfl <;> simp
  set u := σ * s'
  have hτ_u : σ * s = swarmW06CTauInv lam δ s₁ s₂ φ u := hσs
  have ha_u : a = φ (-|u|) := by dsimp only [a]; rw [habs_eq]
  have hinj : ∀ x y : ℝ, swarmW06CTentShift 0 a x = swarmW06CTentShift 0 a y ↔ x = y := fun x y => by
    constructor
    · intro h
      have := congrArg (swarmW06CTentShift a 0) h
      rwa [swarmW06CTentShift_inv (by norm_num) (by norm_num) ha_b.1 ha_b.2,
           swarmW06CTentShift_inv (by norm_num) (by norm_num) ha_b.1 ha_b.2] at this
    · intro h; rw [h]
  -- Case split on the 4 regions of `u = σ * s' ∈ [-1, 1]`.
  by_cases hu0 : u ≤ 0
  · have hu_lt : u < s₂ := lt_of_le_of_lt hu0 (hP.s₁_pos.trans hP.s₁_lt_s₂)
    have hτ_le0 : swarmW06CTauInv lam δ s₁ s₂ φ u ≤ 0 := by
      rcases eq_or_lt_of_le hu0 with hu_eq | hneg
      · unfold swarmW06CTauInv; rw [hu_eq, ite_eq_left le_rfl, hP.at_zero_tauInvPos]
      · unfold swarmW06CTauInv; rw [ite_eq_right (not_le.mpr hneg)]
        have hpos_m := (hP.tauInvPos_strictMonoOn hlam).monotoneOn
          ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith [hσs'_mem.1]⟩ (by linarith : (0 : ℝ) ≤ -u)
        rw [hP.at_zero_tauInvPos] at hpos_m; linarith
    have hmax : max 0 (lam * (σ * s)) = 0 :=
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (hτ_u ▸ hτ_le0))
    have ha_eq : a = φ u := by
      rw [ha_u, abs_of_nonpos hu0, neg_neg]
    have ht0 : swarmW06CTentShift 0 a 0 = φ u := by
      rw [swarmW06CTentShift_at_anchor (by norm_num), ha_eq]
    have hiff : v₁' = φ u ↔ v₁ = 0 := by
      rw [hv₁'_eq, ← ht0, hinj]
    rw [hmax]
    exact ⟨fun h => hiff.mp h.2, fun h => ⟨hu_lt, hiff.mpr h⟩⟩
  · push Not at hu0
    have hpos_u : 0 ≤ u := hu0.le
    have hτ_pos : σ * s = swarmW06CTauInvPos lam δ s₁ s₂ φ u := by
      rw [hτ_u]; unfold swarmW06CTauInv; rw [ite_eq_left hpos_u]
    by_cases hu1 : u ≤ s₁
    · have hu_lt : u < s₂ := lt_of_le_of_lt hu1 hP.s₁_lt_s₂
      have hlam_s : lam * (σ * s) = (φ u - a) / (1 - a) := by
        rw [hτ_pos]; unfold swarmW06CTauInvPos; rw [ite_eq_left hu1]
        have ha_neg : φ (-u) = a := by rw [ha_u, abs_of_pos hu0]
        rw [ha_neg]; field_simp [hlam_pos.ne']
      have hfrac_nn : 0 ≤ (φ u - a) / (1 - a) := by
        have hφ_ge : a ≤ φ u := by
          rw [ha_u, abs_of_pos hu0]
          have h1 : φ (-u) ≤ φ 0 :=
            hP.mono_neg ⟨by linarith [hσs'_mem.2], by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
          have h2 : φ 0 ≤ φ u := hP.strict_pos.monotoneOn ⟨le_rfl, (hP.s₁_pos.trans hP.s₁_lt_s₂).le⟩
            ⟨hpos_u, hu_lt.le⟩ hpos_u
          exact h1.trans h2
        exact div_nonneg (by linarith) (by linarith [ha_b.2])
      have hfrac_le1 : (φ u - a) / (1 - a) ≤ 1 := by
        rw [div_le_one (by linarith [ha_b.2])]
        have : φ u ≤ 1 := by
          rw [← hP.at_s₁]
          exact hP.strict_pos.monotoneOn ⟨hpos_u, hu_lt.le⟩ ⟨hP.s₁_pos.le, hP.s₁_lt_s₂.le⟩ hu1
        linarith
      have hmax : max 0 (lam * (σ * s)) = (φ u - a) / (1 - a) := by
        rw [hlam_s, max_eq_right hfrac_nn]
      have ht_val : swarmW06CTentShift 0 a ((φ u - a) / (1 - a)) = φ u := by
        unfold swarmW06CTentShift
        have hgt0 : ¬ ((φ u - a) / (1 - a) ≤ 0) := by
          intro hle
          have h0 : (φ u - a) / (1 - a) = 0 := le_antisymm hle hfrac_nn
          have hnum : φ u - a = 0 := (div_eq_zero_iff.mp h0).resolve_right (by linarith [ha_b.2])
          have hgt : φ 0 < φ u := hP.strict_pos ⟨le_rfl, (hP.s₁_pos.trans hP.s₁_lt_s₂).le⟩
            ⟨hpos_u, hu_lt.le⟩ hu0
          have hle0 : a ≤ φ 0 := by
            rw [ha_u, abs_of_pos hu0]
            exact hP.mono_neg ⟨by linarith [hσs'_mem.2], by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
          linarith
        rw [ite_eq_right (by linarith : ¬ ((φ u - a) / (1 - a) ≤ -1)),
            ite_eq_right hgt0, ite_eq_left hfrac_le1]
        have hne : 1 - a ≠ 0 := by linarith [ha_b.2]
        field_simp [hne]; ring
      have hiff : v₁' = φ u ↔ v₁ = (φ u - a) / (1 - a) :=
        ⟨fun h => (hinj v₁ _).mp (hv₁'_eq ▸ h.trans ht_val.symm),
         fun h => by rw [hv₁'_eq, h, ht_val]⟩
      rw [hmax]
      exact ⟨fun h => hiff.mp h.2, fun h => ⟨hu_lt, hiff.mpr h⟩⟩
    · push Not at hu1
      by_cases hu2 : u < s₂
      · have hlam_s : lam * (σ * s) = φ u := by
          rw [hτ_pos]; unfold swarmW06CTauInvPos
          rw [ite_eq_right (not_le.mpr hu1), ite_eq_left hu2.le]
          field_simp [hlam_pos.ne']
        have hφ_gt1 : 1 < φ u := by
          rw [← hP.at_s₁]
          exact hP.strict_pos ⟨hP.s₁_pos.le, hP.s₁_lt_s₂.le⟩ ⟨hpos_u, hu2.le⟩ hu1
        have hmax : max 0 (lam * (σ * s)) = φ u := by
          rw [hlam_s, max_eq_right (by linarith)]
        have ht_val : swarmW06CTentShift 0 a (φ u) = φ u :=
          swarmW06CTentShift_eq_of_ge_one (by norm_num) hφ_gt1.le
        have hiff : v₁' = φ u ↔ v₁ = φ u :=
          ⟨fun h => (hinj v₁ _).mp (hv₁'_eq ▸ h.trans ht_val.symm),
           fun h => by rw [hv₁'_eq, h, ht_val]⟩
        rw [hmax]
        exact ⟨fun h => hiff.mp h.2, fun h => ⟨hu2, hiff.mpr h⟩⟩
      · push Not at hu2
        have hτ_ge : (1 + δ) / lam ≤ σ * s := by
          rw [hτ_pos]
          have hmono := (hP.tauInvPos_strictMonoOn hlam).monotoneOn
            ⟨(hP.s₁_pos.trans hP.s₁_lt_s₂).le, hP.s₂_lt_one.le⟩ ⟨hpos_u, hσs'_mem.2⟩ hu2
          have hAt2 : swarmW06CTauInvPos lam δ s₁ s₂ φ s₂ = (1 + δ) / lam := by
            unfold swarmW06CTauInvPos
            rw [ite_eq_right (not_le.mpr hP.s₁_lt_s₂), ite_eq_left le_rfl, hP.at_s₂]; ring
          linarith
        have hlam_ge : 1 + δ ≤ lam * (σ * s) := by
          have := mul_le_mul_of_nonneg_left hτ_ge hlam_pos.le
          rwa [mul_div_cancel₀ _ hlam_pos.ne'] at this
        have hv1_ub : v₁ < 1 + δ := (abs_lt.mp hv₁_lt).2
        have hmax_ge : 1 + δ ≤ max 0 (lam * (σ * s)) := hlam_ge.trans (le_max_right _ _)
        exact ⟨fun h => absurd h.1 (not_lt.mpr hu2), fun h => by linarith⟩

/-- **General profile smoothing homeomorphism on `boostAnnulusOpen δ`.**
For ANY profile `φ` satisfying `SwarmW06CProfile δ s₁ s₂ φ`, any `lam ≥ 4`, and any set `Z : Set Euc4`
whose pullback through `boostAnnulusToCube` matches the two profile sheets
`(v₀ = 0 ∧ s < s₂ ∧ v₁ = φ s) ∨ (v₂ = 0 ∧ -s < s₂ ∧ v₁ = φ (-s))` on `boostAnnulusOpen δ`,
this proves `SwarmW06SmoothingHomeo δ lam Z` via an explicit closed-form homeomorphism. -/
theorem swarmW06C_smoothingHomeo_of_profile {δ lam s₁ s₂ : ℝ} {φ : ℝ → ℝ}
    (hP : SwarmW06CProfile δ s₁ s₂ φ) (hlam : 4 ≤ lam) (Z : Set Euc4)
    (hZ : ∀ x : boostAnnulusOpen δ,
      let q := boostAnnulusToCube hP.δ_le x
      x.1 ∈ Z ↔
        (q.1.2 0 = 0 ∧ q.1.1.1 1 < s₂ ∧ q.1.2 1 = φ (q.1.1.1 1)) ∨
        (q.1.2 2 = 0 ∧ -q.1.1.1 1 < s₂ ∧ q.1.2 1 = φ (-q.1.1.1 1))) :
    SwarmW06SmoothingHomeo δ lam Z := by
  let eA := boostAnnulusToCube hP.δ_le
  let G := swarmW06CCubeSmoothingHomeo hP hlam
  let g : boostAnnulusOpen δ ≃ₜ boostAnnulusOpen δ := (eA.trans G).trans eA.symm
  have heAg : ∀ x : boostAnnulusOpen δ, eA (g x) = G (eA x) := fun x => by
    change eA (eA.symm (G (eA x))) = G (eA x)
    exact eA.apply_symm_apply _
  refine ⟨g, fun x => ?_, fun x => ?_⟩
  · rw [boostAnnulusToCube_mem_box_iff hP.δ_le (g x), boostAnnulusToCube_mem_box_iff hP.δ_le x]
    change (eA (g x)).1 ∈ a4CubeBox 1 ↔ (eA x).1 ∈ a4CubeBox 1
    rw [heAg x]
    change a4CubeNorm (G (eA x)).1.2 ≤ 1 ↔ a4CubeNorm (eA x).1.2 ≤ 1
    rw [a4CubeNorm_le_iff, a4CubeNorm_le_iff]
    set θ' := (G (eA x)).1.1
    have hA_b : -1 < φ (-|θ'.1 1|) ∧ φ (-|θ'.1 1|) < 1 :=
      hP.neg_mem_Ioo (abs_nonneg _) (abs_le.mpr (swarmW06C_s1_mem_Icc θ'))
    have h1_iff : |(G (eA x)).1.2 1| ≤ 1 ↔ |(eA x).1.2 1| ≤ 1 :=
      swarmW06CTentShift_abs_le_one_iff (by norm_num) (by norm_num) hA_b.1 hA_b.2
    exact ⟨fun h => ⟨h.1, h1_iff.mp h.2.1, h.2.2⟩, fun h => ⟨h.1, h1_iff.mpr h.2.1, h.2.2⟩⟩
  · have hZg := hZ (g x)
    dsimp only at hZg
    rw [hZg, boostAnnulusToCube_mem_obstacle_iff hP.δ_le x]
    change ((eA (g x)).1.2 0 = 0 ∧ (eA (g x)).1.1.1 1 < s₂ ∧
            (eA (g x)).1.2 1 = φ ((eA (g x)).1.1.1 1)) ∨
          ((eA (g x)).1.2 2 = 0 ∧ -(eA (g x)).1.1.1 1 < s₂ ∧
            (eA (g x)).1.2 1 = φ (-(eA (g x)).1.1.1 1)) ↔
      (eA x).1 ∈ boostFlatObstacle lam
    rw [heAg x]
    have hpos := swarmW06CCubeSmoothingHomeo_sheet_iff hP hlam (eA x) 1 (Or.inl rfl)
    have hneg := swarmW06CCubeSmoothingHomeo_sheet_iff hP hlam (eA x) (-1) (Or.inr rfl)
    simp only [one_mul, neg_one_mul] at hpos hneg
    have hneg_lam : lam * -(eA x).1.1.1 1 = -lam * (eA x).1.1.1 1 := by ring
    rw [hneg_lam] at hneg
    have hv0 : (G (eA x)).1.2 0 = (eA x).1.2 0 := rfl
    have hv2 : (G (eA x)).1.2 2 = (eA x).1.2 2 := rfl
    change ((G (eA x)).1.2 0 = 0 ∧ ((G (eA x)).1.1.1 1 < s₂ ∧ (G (eA x)).1.2 1 = φ ((G (eA x)).1.1.1 1))) ∨
          ((G (eA x)).1.2 2 = 0 ∧ (-(G (eA x)).1.1.1 1 < s₂ ∧ (G (eA x)).1.2 1 = φ (-(G (eA x)).1.1.1 1))) ↔
      ((eA x).1.2 0 = 0 ∧ (eA x).1.2 1 = max 0 (lam * (eA x).1.1.1 1)) ∨
      ((eA x).1.2 2 = 0 ∧ (eA x).1.2 1 = max 0 (-lam * (eA x).1.1.1 1))
    rw [hv0, hv2, hpos, hneg]

end ProfileSmoothing

/-! ## Section 3: Explicit `C^∞` smooth collar embedding into parabola coordinates -/

section SmoothCollarModel

/-- Smooth parabolic level function `ρ_η(z) = z₁² + √(z₂² + η²)`, resolving the `|z₂|` crease of
`boostParabRadius z = z₁² + |z₂|` into a globally `C^∞` function on `Euc4`. -/
def swarmW06CSmoothRadius (η : ℝ) (z : Euc4) : ℝ :=
  z 1 ^ 2 + Real.sqrt (z 2 ^ 2 + η ^ 2)

/-- Open annulus domain `{x : Euc4 | 1/8 < ‖(euc4ToEuc2Prod x).1‖}` containing both
`outerCollarAnnulus` and `boostAnnulusOpen δ` (for all `δ ≤ 1`). -/
def swarmW06CAnnulusDomain : Set Euc4 :=
  {x : Euc4 | (1 / 8 : ℝ) < ‖(euc4ToEuc2Prod x).1‖}

lemma swarmW06C_isOpen_annulusDomain : IsOpen swarmW06CAnnulusDomain :=
  isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod))

lemma swarmW06C_boostAnnulusOpen_subset_domain {δ : ℝ} (hδ : δ ≤ 1) :
    boostAnnulusOpen δ ⊆ swarmW06CAnnulusDomain := fun _ hx => by
  change (1 / 8 : ℝ) < ‖(euc4ToEuc2Prod _).1‖; linarith [hx.1]

/-- **Explicit `C^∞` smooth collar embedding** `F_sm r₀ η : Euc4 → Euc4` from annulus handle
coordinates into parabola-lens coordinates around `parabLensBdry4D`.
Its level sets `‖u‖ = r` map onto the smooth ovals `z₁² + √(z₂² + η²) = 1 + 2 r₀ (r - 3/4)`,
and `(v₀, v₁)` maps linearly onto `(r₀ v₀, r₀ v₁)` (resolving BOTH the `x₁² + |x₂|` box crease and
the square/disc normal crease). -/
def swarmW06CSmoothCollarEmb (r₀ η : ℝ) (x : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod x).1
  let v := (euc4ToEuc2Prod x).2
  let r := ‖u‖
  let ρ := 1 + 2 * r₀ * (r - 3 / 4)
  let A := Real.sqrt (ρ - η)
  let x₁ := (A / r) * u 0
  let x₂ := (A / r) * Real.sqrt (ρ + η - x₁ ^ 2) * u 1
  WithLp.toLp 2 ![r₀ * v 0, x₁, x₂, r₀ * v 1]

/-- Exact closed-form `C^∞` inverse of `swarmW06CSmoothCollarEmb r₀ η`. -/
def swarmW06CSmoothCollarInv (r₀ η : ℝ) (z : Euc4) : Euc4 :=
  let ρ := swarmW06CSmoothRadius η z
  let r := 3 / 4 + (ρ - 1) / (2 * r₀)
  let A := Real.sqrt (ρ - η)
  let B := Real.sqrt (ρ + η - z 1 ^ 2)
  euc2ProdToEuc4
    (WithLp.toLp 2 ![(r / A) * z 1, (r / (A * B)) * z 2],
     WithLp.toLp 2 ![z 0 / r₀, z 3 / r₀])

/-- Smooth open target neighborhood of `parabLensBdry4D` corresponding to `swarmW06CAnnulusDomain`. -/
def swarmW06CSmoothTarget (r₀ η : ℝ) : Set Euc4 :=
  {z : Euc4 | 1 - (5 / 4 : ℝ) * r₀ < swarmW06CSmoothRadius η z}

lemma swarmW06C_smoothRadius_pos_aux {r₀ η : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hη : 0 < η) (hη' : η ≤ r₀ / 4) {r : ℝ} (hr : 1 / 8 < r) :
    (1 / 2 : ℝ) < (1 + 2 * r₀ * (r - 3 / 4)) - η := by nlinarith

lemma swarmW06C_smoothCollarEmb_radicand_pos {r₀ η : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hη : 0 < η) (hη' : η ≤ r₀ / 4) {x : Euc4} (hx : x ∈ swarmW06CAnnulusDomain) :
    let u := (euc4ToEuc2Prod x).1
    let r := ‖u‖
    let ρ := 1 + 2 * r₀ * (r - 3 / 4)
    let A := Real.sqrt (ρ - η)
    2 * η ≤ ρ + η - ((A / r) * u 0) ^ 2 := by
  intro u r ρ A
  have hr : 0 < r := lt_trans (by norm_num) hx
  have hρ_sub : 0 < ρ - η := lt_trans (by norm_num) (swarmW06C_smoothRadius_pos_aux hr₀ hr₀' hη hη' hx)
  have hu0_sq : u 0 ^ 2 ≤ r ^ 2 := by
    have hsq := EuclideanSpace.norm_sq_eq u
    rw [Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [sq_nonneg (u 1)]
  have hx1_sq : ((A / r) * u 0) ^ 2 ≤ ρ - η := by
    rw [mul_pow, div_pow, Real.sq_sqrt hρ_sub.le, mul_comm, ← mul_div_assoc]
    rw [div_le_iff₀ (sq_pos_of_pos hr)]
    nlinarith
  linarith

/-- Exact level-set identity: `swarmW06CSmoothRadius η (swarmW06CSmoothCollarEmb r₀ η x) = 1 + 2 r₀ (‖u‖ - 3/4)`. -/
theorem swarmW06C_smoothRadius_emb {r₀ η : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hη : 0 < η) (hη' : η ≤ r₀ / 4) {x : Euc4} (hx : x ∈ swarmW06CAnnulusDomain) :
    swarmW06CSmoothRadius η (swarmW06CSmoothCollarEmb r₀ η x) =
      1 + 2 * r₀ * (‖(euc4ToEuc2Prod x).1‖ - 3 / 4) := by
  set u := (euc4ToEuc2Prod x).1
  set r := ‖u‖
  set ρ := 1 + 2 * r₀ * (r - 3 / 4)
  set A := Real.sqrt (ρ - η)
  set x₁ := (A / r) * u 0
  have hr : 0 < r := lt_trans (by norm_num) hx
  have hρ_sub : 0 < ρ - η := lt_trans (by norm_num) (swarmW06C_smoothRadius_pos_aux hr₀ hr₀' hη hη' hx)
  have hrad : 0 < ρ + η - x₁ ^ 2 :=
    lt_of_lt_of_le (by linarith) (swarmW06C_smoothCollarEmb_radicand_pos hr₀ hr₀' hη hη' hx)
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = r ^ 2 := by
    have hsq := EuclideanSpace.norm_sq_eq u
    rw [Fin.sum_univ_two] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using hsq.symm
  have hx1_sq : x₁ ^ 2 = (ρ - η) * (u 0 ^ 2 / r ^ 2) := by
    dsimp only [x₁, A]; rw [mul_pow, div_pow, Real.sq_sqrt hρ_sub.le]; ring
  have hfactor : (A / r) ^ 2 * u 1 ^ 2 = ρ - η - x₁ ^ 2 := by
    rw [div_pow, Real.sq_sqrt hρ_sub.le, hx1_sq]
    have hne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
    have hu1 : u 1 ^ 2 = r ^ 2 - u 0 ^ 2 := by linarith
    rw [hu1]; field_simp [hne]
  have hx2_sq : ((A / r) * Real.sqrt (ρ + η - x₁ ^ 2) * u 1) ^ 2 + η ^ 2 = (ρ - x₁ ^ 2) ^ 2 := by
    have h1 : ((A / r) * Real.sqrt (ρ + η - x₁ ^ 2) * u 1) ^ 2 =
        ((A / r) ^ 2 * u 1 ^ 2) * (Real.sqrt (ρ + η - x₁ ^ 2)) ^ 2 := by ring
    rw [h1, hfactor, Real.sq_sqrt hrad.le]; ring
  have hρ_ge : 0 ≤ ρ - x₁ ^ 2 := by
    have hu0 : u 0 ^ 2 / r ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hr)).mpr (by nlinarith [sq_nonneg (u 1)])
    rw [hx1_sq]; nlinarith
  change x₁ ^ 2 + Real.sqrt (((A / r) * Real.sqrt (ρ + η - x₁ ^ 2) * u 1) ^ 2 + η ^ 2) = ρ
  rw [hx2_sq, Real.sqrt_sq hρ_ge]; ring

theorem swarmW06C_smoothCollarInv_left_inv {r₀ η : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hη : 0 < η) (hη' : η ≤ r₀ / 4) {x : Euc4} (hx : x ∈ swarmW06CAnnulusDomain) :
    swarmW06CSmoothCollarInv r₀ η (swarmW06CSmoothCollarEmb r₀ η x) = x := by
  have hρ_eq := swarmW06C_smoothRadius_emb hr₀ hr₀' hη hη' hx
  set u := (euc4ToEuc2Prod x).1
  set v := (euc4ToEuc2Prod x).2
  set r := ‖u‖
  set ρ := 1 + 2 * r₀ * (r - 3 / 4)
  set A := Real.sqrt (ρ - η)
  set x₁ := (A / r) * u 0
  set B := Real.sqrt (ρ + η - x₁ ^ 2)
  have hr : 0 < r := lt_trans (by norm_num) hx
  have hA : 0 < A := Real.sqrt_pos.mpr
    (lt_trans (by norm_num) (swarmW06C_smoothRadius_pos_aux hr₀ hr₀' hη hη' hx))
  have hB : 0 < B := Real.sqrt_pos.mpr
    (lt_of_lt_of_le (by linarith) (swarmW06C_smoothCollarEmb_radicand_pos hr₀ hr₀' hη hη' hx))
  have hr_back : 3 / 4 + (ρ - 1) / (2 * r₀) = r := by
    dsimp only [ρ]; field_simp [hr₀.ne']; ring
  unfold swarmW06CSmoothCollarInv
  dsimp only
  rw [hρ_eq, hr_back]
  have hu_eq : (WithLp.toLp 2 ![(r / A) * (swarmW06CSmoothCollarEmb r₀ η x 1),
      (r / (A * B)) * (swarmW06CSmoothCollarEmb r₀ η x 2)] : Euc 2) = u := by
    ext i; fin_cases i
    · change (r / A) * ((A / r) * u 0) = u 0; field_simp [hr.ne', hA.ne']
    · change (r / (A * B)) * ((A / r) * B * u 1) = u 1; field_simp [hr.ne', hA.ne', hB.ne']
  have hv_eq : (WithLp.toLp 2 ![swarmW06CSmoothCollarEmb r₀ η x 0 / r₀,
      swarmW06CSmoothCollarEmb r₀ η x 3 / r₀] : Euc 2) = v := by
    ext i; fin_cases i
    · change r₀ * v 0 / r₀ = v 0; exact mul_div_cancel_left₀ _ hr₀.ne'
    · change r₀ * v 1 / r₀ = v 1; exact mul_div_cancel_left₀ _ hr₀.ne'
  change euc2ProdToEuc4 (WithLp.toLp 2 ![(r / A) * (swarmW06CSmoothCollarEmb r₀ η x 1),
      (r / (A * B)) * (swarmW06CSmoothCollarEmb r₀ η x 2)],
    WithLp.toLp 2 ![swarmW06CSmoothCollarEmb r₀ η x 0 / r₀,
      swarmW06CSmoothCollarEmb r₀ η x 3 / r₀]) = x
  rw [hu_eq, hv_eq]
  exact euc2ProdToEuc4_euc4ToEuc2Prod x

private lemma swarmW06C_le_sqrt_sq_add {η y : ℝ} (hη : 0 < η) :
    η ≤ Real.sqrt (y ^ 2 + η ^ 2) :=
  calc η = Real.sqrt (η ^ 2) := (Real.sqrt_sq hη.le).symm
    _ ≤ Real.sqrt (y ^ 2 + η ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])

theorem swarmW06C_smoothCollarInv_right_inv {r₀ η : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hη : 0 < η) (hη' : η ≤ r₀ / 4) {z : Euc4} (hz : z ∈ swarmW06CSmoothTarget r₀ η) :
    swarmW06CSmoothCollarEmb r₀ η (swarmW06CSmoothCollarInv r₀ η z) = z ∧
      swarmW06CSmoothCollarInv r₀ η z ∈ swarmW06CAnnulusDomain := by
  set ρ := swarmW06CSmoothRadius η z
  set r := 3 / 4 + (ρ - 1) / (2 * r₀)
  set A := Real.sqrt (ρ - η)
  set B := Real.sqrt (ρ + η - z 1 ^ 2)
  have hρ_gt : 1 - (5 / 4 : ℝ) * r₀ < ρ := hz
  have hr_gt : 1 / 8 < r := by
    dsimp only [r]
    have : -(5 / 8 : ℝ) < (ρ - 1) / (2 * r₀) := by
      rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * r₀)]; linarith
    linarith
  have hr_pos : 0 < r := lt_trans (by norm_num) hr_gt
  have hρ_sub : 0 < ρ - η := by nlinarith
  have hA : 0 < A := Real.sqrt_pos.mpr hρ_sub
  have hsq_ge : η ≤ Real.sqrt (z 2 ^ 2 + η ^ 2) := swarmW06C_le_sqrt_sq_add hη
  have hρ_sub_z1 : ρ - z 1 ^ 2 = Real.sqrt (z 2 ^ 2 + η ^ 2) := by
    dsimp only [ρ, swarmW06CSmoothRadius]; ring
  have hB_rad : 2 * η ≤ ρ + η - z 1 ^ 2 := by linarith
  have hB : 0 < B := Real.sqrt_pos.mpr (by linarith)
  have hnorm_u : ‖(euc4ToEuc2Prod (swarmW06CSmoothCollarInv r₀ η z)).1‖ = r := by
    unfold swarmW06CSmoothCollarInv
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsq : ‖(WithLp.toLp 2 ![(r / A) * z 1, (r / (A * B)) * z 2] : Euc 2)‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hz2_sq : z 2 ^ 2 = (ρ - η - z 1 ^ 2) * (ρ + η - z 1 ^ 2) := by
        have h1 : (ρ - z 1 ^ 2) ^ 2 = z 2 ^ 2 + η ^ 2 := by
          rw [hρ_sub_z1, Real.sq_sqrt (by positivity)]
        linarith
      have hA_sq : A ^ 2 = ρ - η := Real.sq_sqrt hρ_sub.le
      have hB_sq : B ^ 2 = ρ + η - z 1 ^ 2 := Real.sq_sqrt (by linarith)
      have hB2_ne : ρ + η - z 1 ^ 2 ≠ 0 := by linarith
      have hA2_ne : ρ - η ≠ 0 := hρ_sub.ne'
      rw [mul_pow, mul_pow, div_pow, div_pow, mul_pow, hA_sq, hB_sq, hz2_sq]
      field_simp [hA2_ne, hB2_ne]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(r / A) * z 1, (r / (A * B)) * z 2] : Euc 2)]
  have hmem : swarmW06CSmoothCollarInv r₀ η z ∈ swarmW06CAnnulusDomain := by
    change (1 / 8 : ℝ) < ‖(euc4ToEuc2Prod (swarmW06CSmoothCollarInv r₀ η z)).1‖
    rwa [hnorm_u]
  refine ⟨?_, hmem⟩
  have hρ_back : 1 + 2 * r₀ * (r - 3 / 4) = ρ := by
    dsimp only [r]; field_simp [hr₀.ne']; ring
  unfold swarmW06CSmoothCollarEmb
  dsimp only
  rw [hnorm_u, hρ_back]
  have hu0 : (euc4ToEuc2Prod (swarmW06CSmoothCollarInv r₀ η z)).1 0 = (r / A) * z 1 := by
    unfold swarmW06CSmoothCollarInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  have hu1 : (euc4ToEuc2Prod (swarmW06CSmoothCollarInv r₀ η z)).1 1 = (r / (A * B)) * z 2 := by
    unfold swarmW06CSmoothCollarInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  have hv0 : (euc4ToEuc2Prod (swarmW06CSmoothCollarInv r₀ η z)).2 0 = z 0 / r₀ := by
    unfold swarmW06CSmoothCollarInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  have hv1 : (euc4ToEuc2Prod (swarmW06CSmoothCollarInv r₀ η z)).2 1 = z 3 / r₀ := by
    unfold swarmW06CSmoothCollarInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  rw [hu0, hu1, hv0, hv1]
  have hx1_eq : A / r * ((r / A) * z 1) = z 1 := by field_simp [hr_pos.ne', hA.ne']
  ext i; fin_cases i
  · change r₀ * (z 0 / r₀) = z 0; exact mul_div_cancel₀ _ hr₀.ne'
  · exact hx1_eq
  · change A / r * Real.sqrt (ρ + η - (A / r * ((r / A) * z 1)) ^ 2) * (r / (A * B) * z 2) = z 2
    rw [hx1_eq]
    change A / r * B * (r / (A * B) * z 2) = z 2
    field_simp [hr_pos.ne', hA.ne', hB.ne']
  · change r₀ * (z 3 / r₀) = z 3; exact mul_div_cancel₀ _ hr₀.ne'

/-- `swarmW06CSmoothCollarEmb r₀ η` is `C^∞` on `swarmW06CAnnulusDomain`. -/
theorem swarmW06C_contDiffOn_smoothCollarEmb {r₀ η : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hη : 0 < η) (hη' : η ≤ r₀ / 4) :
    ContDiffOn ℝ ∞ (swarmW06CSmoothCollarEmb r₀ η) swarmW06CAnnulusDomain := by
  let S := swarmW06CAnnulusDomain
  have hu : ContDiffOn ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).1) S :=
    (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn
  have hv : ContDiffOn ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).2) S :=
    (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffOn
  have hu0 : ContDiffOn ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).1 0) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hu
  have hu1 : ContDiffOn ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).1 1) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hu
  have hv0 : ContDiffOn ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).2 0) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv
  have hv1 : ContDiffOn ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).2 1) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv
  have hr_eq : ∀ x : Euc4, ‖(euc4ToEuc2Prod x).1‖ =
      Real.sqrt ((euc4ToEuc2Prod x).1 0 ^ 2 + (euc4ToEuc2Prod x).1 1 ^ 2) := fun x => by
    have hsq := EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod x).1
    rw [Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hr : ContDiffOn ℝ ∞ (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) S := by
    have hcd : ContDiffOn ℝ ∞ (fun x : Euc4 =>
        Real.sqrt ((euc4ToEuc2Prod x).1 0 ^ 2 + (euc4ToEuc2Prod x).1 1 ^ 2)) S :=
      ((hu0.pow 2).add (hu1.pow 2)).sqrt fun x hx => by
        have hpos : 0 < ‖(euc4ToEuc2Prod x).1‖ := lt_trans (by norm_num) hx
        have hsq := EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod x).1
        rw [Fin.sum_univ_two] at hsq
        simp only [Real.norm_eq_abs, sq_abs] at hsq
        linarith [sq_pos_of_pos hpos]
    exact hcd.congr fun x _ => hr_eq x
  have hρ : ContDiffOn ℝ ∞ (fun x : Euc4 => 1 + 2 * r₀ * (‖(euc4ToEuc2Prod x).1‖ - 3 / 4)) S :=
    contDiffOn_const.add (contDiffOn_const.mul (hr.sub contDiffOn_const))
  have hA : ContDiffOn ℝ ∞ (fun x : Euc4 =>
      Real.sqrt (1 + 2 * r₀ * (‖(euc4ToEuc2Prod x).1‖ - 3 / 4) - η)) S :=
    (hρ.sub contDiffOn_const).sqrt fun x hx =>
      (lt_trans (by norm_num) (swarmW06C_smoothRadius_pos_aux hr₀ hr₀' hη hη' hx)).ne'
  have hAr : ContDiffOn ℝ ∞ (fun x : Euc4 =>
      Real.sqrt (1 + 2 * r₀ * (‖(euc4ToEuc2Prod x).1‖ - 3 / 4) - η) / ‖(euc4ToEuc2Prod x).1‖) S :=
    hA.div hr fun x hx => (lt_trans (by norm_num) hx).ne'
  have hx1 : ContDiffOn ℝ ∞ (fun x : Euc4 =>
      Real.sqrt (1 + 2 * r₀ * (‖(euc4ToEuc2Prod x).1‖ - 3 / 4) - η) / ‖(euc4ToEuc2Prod x).1‖ *
        (euc4ToEuc2Prod x).1 0) S := hAr.mul hu0
  have hB : ContDiffOn ℝ ∞ (fun x : Euc4 =>
      Real.sqrt (1 + 2 * r₀ * (‖(euc4ToEuc2Prod x).1‖ - 3 / 4) + η -
        (Real.sqrt (1 + 2 * r₀ * (‖(euc4ToEuc2Prod x).1‖ - 3 / 4) - η) / ‖(euc4ToEuc2Prod x).1‖ *
          (euc4ToEuc2Prod x).1 0) ^ 2)) S :=
    ((hρ.add contDiffOn_const).sub (hx1.pow 2)).sqrt fun x hx =>
      (lt_of_lt_of_le (by linarith) (swarmW06C_smoothCollarEmb_radicand_pos hr₀ hr₀' hη hη' hx)).ne'
  have hpi : ContDiffOn ℝ ∞ (fun x : Euc4 => fun i : Fin 4 =>
      swarmW06CSmoothCollarEmb r₀ η x i) S := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact contDiffOn_const.mul hv0
    · exact hx1
    · exact (hAr.mul hB).mul hu1
    · exact contDiffOn_const.mul hv1
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn hpi

/-- `swarmW06CSmoothCollarInv r₀ η` is `C^∞` on `swarmW06CSmoothTarget r₀ η`. -/
theorem swarmW06C_contDiffOn_smoothCollarInv {r₀ η : ℝ} (_hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hη : 0 < η) (hη' : η ≤ r₀ / 4) :
    ContDiffOn ℝ ∞ (swarmW06CSmoothCollarInv r₀ η) (swarmW06CSmoothTarget r₀ η) := by
  let T := swarmW06CSmoothTarget r₀ η
  have hz (i : Fin 4) : ContDiffOn ℝ ∞ (fun z : Euc4 => z i) T :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
  have hρ : ContDiffOn ℝ ∞ (swarmW06CSmoothRadius η) T :=
    ((hz 1).pow 2).add ((((hz 2).pow 2).add contDiffOn_const).sqrt fun _ _ => by positivity)
  have hr : ContDiffOn ℝ ∞ (fun z : Euc4 => 3 / 4 + (swarmW06CSmoothRadius η z - 1) / (2 * r₀)) T :=
    contDiffOn_const.add ((hρ.sub contDiffOn_const).div_const _)
  have hA : ContDiffOn ℝ ∞ (fun z : Euc4 => Real.sqrt (swarmW06CSmoothRadius η z - η)) T :=
    (hρ.sub contDiffOn_const).sqrt fun z hz => by
      change 1 - (5 / 4 : ℝ) * r₀ < swarmW06CSmoothRadius η z at hz; nlinarith
  have hB : ContDiffOn ℝ ∞ (fun z : Euc4 => Real.sqrt (swarmW06CSmoothRadius η z + η - z 1 ^ 2)) T :=
    ((hρ.add contDiffOn_const).sub ((hz 1).pow 2)).sqrt fun z _ => by
      have hsq_ge : η ≤ Real.sqrt (z 2 ^ 2 + η ^ 2) := swarmW06C_le_sqrt_sq_add hη
      have : swarmW06CSmoothRadius η z + η - z 1 ^ 2 = Real.sqrt (z 2 ^ 2 + η ^ 2) + η := by
        unfold swarmW06CSmoothRadius; ring
      linarith
  have hA_ne : ∀ z ∈ T, Real.sqrt (swarmW06CSmoothRadius η z - η) ≠ 0 := fun z hz => by
    change 1 - (5 / 4 : ℝ) * r₀ < swarmW06CSmoothRadius η z at hz
    exact (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hB_ne : ∀ z ∈ T, Real.sqrt (swarmW06CSmoothRadius η z + η - z 1 ^ 2) ≠ 0 := fun z _ => by
    have hsq_ge : η ≤ Real.sqrt (z 2 ^ 2 + η ^ 2) := swarmW06C_le_sqrt_sq_add hη
    have : swarmW06CSmoothRadius η z + η - z 1 ^ 2 = Real.sqrt (z 2 ^ 2 + η ^ 2) + η := by
      unfold swarmW06CSmoothRadius; ring
    exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have hu : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      (WithLp.toLp 2 ![(3 / 4 + (swarmW06CSmoothRadius η z - 1) / (2 * r₀)) /
          Real.sqrt (swarmW06CSmoothRadius η z - η) * z 1,
        (3 / 4 + (swarmW06CSmoothRadius η z - 1) / (2 * r₀)) /
          (Real.sqrt (swarmW06CSmoothRadius η z - η) *
            Real.sqrt (swarmW06CSmoothRadius η z + η - z 1 ^ 2)) * z 2] : Euc 2)) T := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact (hr.div hA hA_ne).mul (hz 1)
    · exact (hr.div (hA.mul hB) fun z hz => mul_ne_zero (hA_ne z hz) (hB_ne z hz)).mul (hz 2)
  have hv : ContDiffOn ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![z 0 / r₀, z 3 / r₀] : Euc 2)) T := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact (hz 0).div_const r₀
    · exact (hz 3).div_const r₀
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn (hu.prodMk hv)

/-- `swarmW06CSmoothCollarEmb r₀ η` has everywhere bijective `fderiv` on `swarmW06CAnnulusDomain`. -/
theorem swarmW06C_bijective_fderiv_smoothCollarEmb {r₀ η : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hη : 0 < η) (hη' : η ≤ r₀ / 4) {x : Euc4} (hx : x ∈ swarmW06CAnnulusDomain) :
    Function.Bijective (fderiv ℝ (swarmW06CSmoothCollarEmb r₀ η) x) := by
  have hopenS : IsOpen swarmW06CAnnulusDomain := swarmW06C_isOpen_annulusDomain
  have hopenT : IsOpen (swarmW06CSmoothTarget r₀ η) := by
    have hρ : Continuous (swarmW06CSmoothRadius η) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).pow 2).add
        (Real.continuous_sqrt.comp
          ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).pow 2).add continuous_const))
    exact isOpen_lt continuous_const hρ
  have hmemT : swarmW06CSmoothCollarEmb r₀ η x ∈ swarmW06CSmoothTarget r₀ η := by
    change 1 - (5 / 4 : ℝ) * r₀ < swarmW06CSmoothRadius η (swarmW06CSmoothCollarEmb r₀ η x)
    rw [swarmW06C_smoothRadius_emb hr₀ hr₀' hη hη' hx]
    have : (1 / 8 : ℝ) < ‖(euc4ToEuc2Prod x).1‖ := hx
    nlinarith
  have hd1 : DifferentiableAt ℝ (swarmW06CSmoothCollarEmb r₀ η) x :=
    ((swarmW06C_contDiffOn_smoothCollarEmb hr₀ hr₀' hη hη').contDiffAt
      (hopenS.mem_nhds hx)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (swarmW06CSmoothCollarInv r₀ η) (swarmW06CSmoothCollarEmb r₀ η x) :=
    ((swarmW06C_contDiffOn_smoothCollarInv hr₀ hr₀' hη hη').contDiffAt
      (hopenT.mem_nhds hmemT)).differentiableAt (by simp)
  have hcomp_ev : (swarmW06CSmoothCollarInv r₀ η ∘ swarmW06CSmoothCollarEmb r₀ η) =ᶠ[𝓝 x] id := by
    filter_upwards [hopenS.mem_nhds hx] with y hy
    exact swarmW06C_smoothCollarInv_left_inv hr₀ hr₀' hη hη' hy
  have hc : (fderiv ℝ (swarmW06CSmoothCollarInv r₀ η) (swarmW06CSmoothCollarEmb r₀ η x)).comp
      (fderiv ℝ (swarmW06CSmoothCollarEmb r₀ η) x) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp x hd2 hd1, hcomp_ev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swarmW06CSmoothCollarEmb r₀ η) x).toLinearMap :=
    fun a b hab => by
      have hab' : fderiv ℝ (swarmW06CSmoothCollarEmb r₀ η) x a =
          fderiv ℝ (swarmW06CSmoothCollarEmb r₀ η) x b := hab
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hc
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hc
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, hab', h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Helper: lifting an open embedding `f : X → Y` whose values land in an open subset `U ⊆ Y`
gives an open embedding `X → U`. -/
private lemma swarmW06C_isOpenEmbedding_codRestrict {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {U : Set Y} (hf : IsOpenEmbedding f) (hU : IsOpen U)
    (hsub : ∀ x, f x ∈ U) :
    IsOpenEmbedding (fun x : X => (⟨f x, hsub x⟩ : U)) := by
  let g : X → U := fun x => ⟨f x, hsub x⟩
  have hUval : IsOpenEmbedding (Subtype.val : U → Y) := hU.isOpenEmbedding_subtypeVal
  refine ⟨⟨?_, fun a b hab => hf.injective (congrArg Subtype.val hab)⟩, ?_⟩
  · exact ⟨hf.isInducing.eq_induced.trans (induced_compose (f := g) (g := Subtype.val)).symm⟩
  · have hrg : Set.range g = (Subtype.val : U → Y) ⁻¹' Set.range f := by
      ext ⟨y, hy⟩; simp [g]
    rw [hrg]
    exact hf.isOpen_range.preimage continuous_subtype_val

/-- `swarmW06CSmoothCollarEmb r₀ η` is a topological open embedding on `boostAnnulusOpen δ`. -/
theorem swarmW06C_isOpenEmbedding_smoothCollarEmb {r₀ η δ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hη : 0 < η) (hη' : η ≤ r₀ / 4) (hδ' : δ ≤ 1) :
    IsOpenEmbedding (fun x : boostAnnulusOpen δ => swarmW06CSmoothCollarEmb r₀ η x.1) := by
  let S := swarmW06CAnnulusDomain
  let T := swarmW06CSmoothTarget r₀ η
  have hopenS : IsOpen S := swarmW06C_isOpen_annulusDomain
  have hopenT : IsOpen T := by
    have hρ : Continuous (swarmW06CSmoothRadius η) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).pow 2).add
        (Real.continuous_sqrt.comp
          ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).pow 2).add continuous_const))
    exact isOpen_lt continuous_const hρ
  have hsub : boostAnnulusOpen δ ⊆ S := swarmW06C_boostAnnulusOpen_subset_domain hδ'
  have hmemT : ∀ x : S, swarmW06CSmoothCollarEmb r₀ η x.1 ∈ T := fun x => by
    change 1 - (5 / 4 : ℝ) * r₀ < swarmW06CSmoothRadius η (swarmW06CSmoothCollarEmb r₀ η x.1)
    rw [swarmW06C_smoothRadius_emb hr₀ hr₀' hη hη' x.2]
    have : (1 / 8 : ℝ) < ‖(euc4ToEuc2Prod x.1).1‖ := x.2
    nlinarith
  let e : S ≃ₜ T :=
    { toFun := fun x => ⟨swarmW06CSmoothCollarEmb r₀ η x.1, hmemT x⟩
      invFun := fun z => ⟨swarmW06CSmoothCollarInv r₀ η z.1,
        (swarmW06C_smoothCollarInv_right_inv hr₀ hr₀' hη hη' z.2).2⟩
      left_inv := fun x => Subtype.ext (swarmW06C_smoothCollarInv_left_inv hr₀ hr₀' hη hη' x.2)
      right_inv := fun z => Subtype.ext (swarmW06C_smoothCollarInv_right_inv hr₀ hr₀' hη hη' z.2).1
      continuous_toFun := Continuous.subtype_mk
        (continuousOn_iff_continuous_domRestrict.mp
          (swarmW06C_contDiffOn_smoothCollarEmb hr₀ hr₀' hη hη').continuousOn) _
      continuous_invFun := Continuous.subtype_mk
        (continuousOn_iff_continuous_domRestrict.mp
          (swarmW06C_contDiffOn_smoothCollarInv hr₀ hr₀' hη hη').continuousOn) _ }
  have hincl : IsOpenEmbedding (fun x : boostAnnulusOpen δ => (⟨x.1, hsub x.2⟩ : S)) :=
    swarmW06C_isOpenEmbedding_codRestrict (isOpen_boostAnnulusOpen δ).isOpenEmbedding_subtypeVal
      hopenS (fun x => hsub x.2)
  exact (hopenT.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding).comp hincl

/-- `swarmW06CSmoothCollarEmb r₀ η` maps `boostAnnulusOpen δ` strictly inside
`Metric.thickening (4 * r₀) parabLensBdry4D`. -/
theorem swarmW06C_smoothCollarEmb_subset_thickening {r₀ η δ : ℝ}
    (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4) (hη : 0 < η) (hη' : η ≤ r₀ / 4)
    (_hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    swarmW06CSmoothCollarEmb r₀ η '' boostAnnulusOpen δ ⊆
      Metric.thickening (4 * r₀) parabLensBdry4D := by
  rintro _ ⟨x, hx, rfl⟩
  have hxD : x ∈ swarmW06CAnnulusDomain :=
    swarmW06C_boostAnnulusOpen_subset_domain (hδ'.trans (by norm_num)) hx
  set z := swarmW06CSmoothCollarEmb r₀ η x
  set ρ := swarmW06CSmoothRadius η z
  have hρ_eq : ρ = 1 + 2 * r₀ * (‖(euc4ToEuc2Prod x).1‖ - 3 / 4) :=
    swarmW06C_smoothRadius_emb hr₀ hr₀' hη hη' hxD
  have hρ_abs : |ρ - 1| < (5 / 8) * r₀ := by
    rw [hρ_eq, abs_lt]
    have h1 := hx.1; have h2 := hx.2.1
    constructor <;> nlinarith
  have hρ_b := abs_lt.mp hρ_abs
  set R := boostParabRadius z
  have hR_le_ρ : R ≤ ρ := by
    have : |z 2| ≤ Real.sqrt (z 2 ^ 2 + η ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg η])
    change z 1 ^ 2 + |z 2| ≤ z 1 ^ 2 + Real.sqrt (z 2 ^ 2 + η ^ 2); linarith
  have hρ_le_R : ρ ≤ R + η := by
    have : Real.sqrt (z 2 ^ 2 + η ^ 2) ≤ |z 2| + η := by
      have hsq : z 2 ^ 2 + η ^ 2 ≤ (|z 2| + η) ^ 2 := by
        rw [add_sq, sq_abs]; nlinarith [abs_nonneg (z 2)]
      calc Real.sqrt (z 2 ^ 2 + η ^ 2) ≤ Real.sqrt ((|z 2| + η) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = |z 2| + η := Real.sqrt_sq (by linarith [abs_nonneg (z 2)])
    change z 1 ^ 2 + Real.sqrt (z 2 ^ 2 + η ^ 2) ≤ z 1 ^ 2 + |z 2| + η; linarith
  have hR_lo : 1 - (7 / 8) * r₀ < R := by linarith
  have hR_hi : R < 1 + (5 / 8) * r₀ := by linarith
  have hR_gt : (25 / 32 : ℝ) < R := by linarith
  have hR_lt : R < 37 / 32 := by linarith
  have hR_pos : 0 < R := by linarith
  have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  rw [Metric.mem_thickening_iff]
  let y : Euc4 := WithLp.toLp 2 ![(0 : ℝ), z 1 / Real.sqrt R, z 2 / R, 0]
  have hy_mem : y ∈ parabLensBdry4D := by
    have hsq1 : (z 1 / Real.sqrt R) ^ 2 = z 1 ^ 2 / R := by rw [div_pow, Real.sq_sqrt hR_pos.le]
    have hsum : (z 1 / Real.sqrt R) ^ 2 + |z 2 / R| = 1 := by
      rw [hsq1, abs_div, abs_of_pos hR_pos, ← add_div]; exact div_self hR_pos.ne'
    have hz1_le : |z 1 / Real.sqrt R| ≤ 1 := by
      have : (z 1 / Real.sqrt R) ^ 2 ≤ 1 := by linarith [abs_nonneg (z 2 / R)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (z 1 / Real.sqrt R)]
    refine ⟨rfl, rfl, hz1_le, ?_⟩
    rcases le_or_gt 0 (z 2 / R) with hpos | hneg
    · right; rw [abs_of_nonneg hpos] at hsum; change z 2 / R = 1 - (z 1 / Real.sqrt R) ^ 2; linarith
    · left; rw [abs_of_neg hneg] at hsum; change z 2 / R = (z 1 / Real.sqrt R) ^ 2 - 1; linarith
  refine ⟨y, hy_mem, ?_⟩
  rw [dist_eq_norm]
  have hdiff_R : |1 - R⁻¹| < (7 / 6) * r₀ := by
    have h1 : 1 - R⁻¹ = (R - 1) / R := by field_simp [hR_pos.ne']
    rw [h1, abs_div, abs_of_pos hR_pos, div_lt_iff₀ hR_pos]
    have hR_abs : |R - 1| < (7 / 8) * r₀ := abs_lt.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hdiff_sqrt : |1 - (Real.sqrt R)⁻¹| ≤ |1 - R⁻¹| := by
    have hfact : 1 - R⁻¹ = (1 - (Real.sqrt R)⁻¹) * (1 + (Real.sqrt R)⁻¹) := by
      have hsq : ((Real.sqrt R)⁻¹) ^ 2 = R⁻¹ := by rw [inv_pow, Real.sq_sqrt hR_pos.le]
      nlinarith
    rw [hfact, abs_mul, abs_of_pos (by positivity : 0 < 1 + (Real.sqrt R)⁻¹)]
    have hge1 : 1 ≤ 1 + (Real.sqrt R)⁻¹ := by linarith [inv_pos.mpr hsqrtR_pos]
    nlinarith [abs_nonneg (1 - (Real.sqrt R)⁻¹)]
  have hz03 : (z 0 - y 0) ^ 2 + (z 3 - y 3) ^ 2 < 2 * r₀ ^ 2 := by
    have h0 : z 0 - y 0 = r₀ * (euc4ToEuc2Prod x).2 0 := by simp [z, y, swarmW06CSmoothCollarEmb]
    have h3 : z 3 - y 3 = r₀ * (euc4ToEuc2Prod x).2 1 := by simp [z, y, swarmW06CSmoothCollarEmb]
    rw [h0, h3]
    have hnv : (euc4ToEuc2Prod x).2 0 ^ 2 + (euc4ToEuc2Prod x).2 1 ^ 2 = ‖(euc4ToEuc2Prod x).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hlt : ‖(euc4ToEuc2Prod x).2‖ < 5 / 4 := lt_of_lt_of_le hx.2.2 (by linarith)
    have hsq : ‖(euc4ToEuc2Prod x).2‖ ^ 2 < 2 := by nlinarith [norm_nonneg (euc4ToEuc2Prod x).2]
    nlinarith [sq_pos_of_pos hr₀]
  have hz1_sq_le : z 1 ^ 2 ≤ R := by change z 1 ^ 2 ≤ z 1 ^ 2 + |z 2|; linarith [abs_nonneg (z 2)]
  have hz2_sq_le : z 2 ^ 2 ≤ R ^ 2 := by
    have : |z 2| ≤ R := by change |z 2| ≤ z 1 ^ 2 + |z 2|; linarith [sq_nonneg (z 1)]
    rw [← sq_abs]; nlinarith [abs_nonneg (z 2)]
  have ht1 : (z 1 - y 1) ^ 2 < 3 * r₀ ^ 2 := by
    have h1eq : z 1 - y 1 = z 1 * (1 - (Real.sqrt R)⁻¹) := by simp [y]; ring
    rw [h1eq, mul_pow, ← sq_abs (1 - (Real.sqrt R)⁻¹)]
    have hsqd : |1 - (Real.sqrt R)⁻¹| ^ 2 < ((7 / 6) * r₀) ^ 2 := by
      have hlt : |1 - (Real.sqrt R)⁻¹| < (7 / 6) * r₀ := lt_of_le_of_lt hdiff_sqrt hdiff_R
      nlinarith only [hlt, abs_nonneg (1 - (Real.sqrt R)⁻¹), hr₀]
    have hmul : z 1 ^ 2 * |1 - (Real.sqrt R)⁻¹| ^ 2 ≤ (37 / 32) * ((7 / 6) * r₀) ^ 2 :=
      mul_le_mul (hz1_sq_le.trans hR_lt.le) hsqd.le (sq_nonneg _) (by norm_num)
    have hnum : (37 / 32 : ℝ) * ((7 / 6) * r₀) ^ 2 < 3 * r₀ ^ 2 := by
      nlinarith only [sq_pos_of_pos hr₀]
    linarith only [hmul, hnum]
  have ht2 : (z 2 - y 2) ^ 2 < 3 * r₀ ^ 2 := by
    have h2eq : z 2 - y 2 = z 2 * (1 - R⁻¹) := by simp [y]; ring
    rw [h2eq, mul_pow, ← sq_abs (1 - R⁻¹)]
    have hsqd : |1 - R⁻¹| ^ 2 < ((7 / 6) * r₀) ^ 2 := by
      nlinarith only [hdiff_R, abs_nonneg (1 - R⁻¹), hr₀]
    have hR2 : R ^ 2 < 2 := by nlinarith only [hR_pos, hR_lt]
    have hmul : z 2 ^ 2 * |1 - R⁻¹| ^ 2 ≤ 2 * ((7 / 6) * r₀) ^ 2 :=
      mul_le_mul (hz2_sq_le.trans hR2.le) hsqd.le (sq_nonneg _) (by norm_num)
    have hnum : (2 : ℝ) * ((7 / 6) * r₀) ^ 2 < 3 * r₀ ^ 2 := by
      nlinarith only [sq_pos_of_pos hr₀]
    linarith only [hmul, hnum]
  have hsum : ‖z - y‖ ^ 2 =
      (z 0 - y 0) ^ 2 + (z 1 - y 1) ^ 2 + (z 2 - y 2) ^ 2 + (z 3 - y 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hnsq : ‖z - y‖ ^ 2 < (4 * r₀) ^ 2 := by
    have hr0sq : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀
    have h16 : (4 * r₀) ^ 2 = 16 * r₀ ^ 2 := by ring
    linarith only [hsum, hz03, ht1, ht2, hr0sq, h16]
  have h4 : (0 : ℝ) ≤ 4 * r₀ := by linarith
  rw [← Real.sqrt_sq (norm_nonneg (z - y)), ← Real.sqrt_sq h4]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hnsq

/-- Both Whitney corners `(0, ±1, 0, 0)` lie inside `swarmW06CSmoothCollarEmb r₀ η '' boostAnnulusBox`. -/
theorem swarmW06C_parabCorner_mem_smoothBox {r₀ η : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hη : 0 < η) (hη' : η ≤ r₀ / 4) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (WithLp.toLp 2 ![(0 : ℝ), σ, 0, 0] : Euc4) ∈
      swarmW06CSmoothCollarEmb r₀ η '' boostAnnulusBox := by
  set z : Euc4 := WithLp.toLp 2 ![(0 : ℝ), σ, 0, 0]
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hρ : swarmW06CSmoothRadius η z = 1 + η := by
    unfold swarmW06CSmoothRadius
    change σ ^ 2 + Real.sqrt ((0 : ℝ) ^ 2 + η ^ 2) = 1 + η
    rw [hσ2, zero_pow (by norm_num), zero_add, Real.sqrt_sq hη.le]
  have hzT : z ∈ swarmW06CSmoothTarget r₀ η := by
    change 1 - (5 / 4 : ℝ) * r₀ < swarmW06CSmoothRadius η z; rw [hρ]; linarith
  refine ⟨swarmW06CSmoothCollarInv r₀ η z, ?_,
    (swarmW06C_smoothCollarInv_right_inv hr₀ hr₀' hη hη' hzT).1⟩
  have hu_norm : ‖(euc4ToEuc2Prod (swarmW06CSmoothCollarInv r₀ η z)).1‖ =
      3 / 4 + η / (2 * r₀) := by
    unfold swarmW06CSmoothCollarInv
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hρ]
    have hsimp : 3 / 4 + (1 + η - 1) / (2 * r₀) = 3 / 4 + η / (2 * r₀) := by ring
    have hA : Real.sqrt (1 + η - η) = 1 := by ring_nf; exact Real.sqrt_one
    rw [hsimp, hA]
    have hsq : ‖(WithLp.toLp 2 ![((3 / 4 + η / (2 * r₀)) / 1) * σ, (0 : ℝ)] : Euc 2)‖ ^ 2 =
        (3 / 4 + η / (2 * r₀)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one, abs_mul]
      rw [mul_pow, sq_abs, sq_abs, hσ2, mul_one]
    have hvec : (WithLp.toLp 2 ![(3 / 4 + η / (2 * r₀)) / 1 * z 1,
        (3 / 4 + η / (2 * r₀)) / (1 * Real.sqrt (1 + η + η - z 1 ^ 2)) * z 2] : Euc 2) =
        WithLp.toLp 2 ![((3 / 4 + η / (2 * r₀)) / 1) * σ, 0] := by
      ext i; fin_cases i <;> simp [z]
    rw [hvec]
    have hpos : 0 ≤ 3 / 4 + η / (2 * r₀) := by positivity
    nlinarith [norm_nonneg (WithLp.toLp 2 ![((3 / 4 + η / (2 * r₀)) / 1) * σ, (0 : ℝ)] : Euc 2)]
  have hv_zero : (euc4ToEuc2Prod (swarmW06CSmoothCollarInv r₀ η z)).2 = 0 := by
    unfold swarmW06CSmoothCollarInv
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    ext i; fin_cases i <;> simp [z]
  have hfrac : η / (2 * r₀) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hu_norm]; have : 0 < η / (2 * r₀) := by positivity
    linarith
  · rw [hu_norm]; linarith
  · rw [hv_zero, norm_zero]; norm_num

/-- On `Metric.thickening c parabLensBdry4D`, Module 04B's `swarmW04BModelObstacle c` coincides
EXACTLY with `Set.range parabSheetF ∪ Set.range parabSheetG`. -/
theorem swarmW06C_mem_modelObstacle_iff_sheets {c : ℝ} (hc : 0 < c) {z : Euc4}
    (hz : z ∈ Metric.thickening c parabLensBdry4D) :
    z ∈ swarmW04BModelObstacle c ↔ z ∈ Set.range parabSheetF ∪ Set.range parabSheetG := by
  constructor
  · exact fun h => swarmW04B_modelObstacle_subset_sheets c h
  · intro h
    obtain ⟨y, hy, hdist⟩ := Metric.mem_thickening_iff.mp hz
    have hco : ∀ i : Fin 4, |z i - y i| < c := fun i =>
      lt_of_le_of_lt (swarmW04B_abs_coord_le_dist z y i) hdist
    have hz0 : |z 0| < c := by simpa [hy.1] using hco 0
    have hz3 : |z 3| < c := by simpa [hy.2.1] using hco 3
    have hz1 : |z 1| < 1 + 4 * c := by
      have h1 := hco 1
      have htri : |z 1| ≤ |z 1 - y 1| + |y 1| := by
        simpa using abs_add_le (z 1 - y 1) (y 1)
      linarith [hy.2.2.1]
    rcases h with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · refine ⟨p 0, p 1, ?_, ?_, Or.inl ?_⟩
      · simpa [parabSheetF] using hz1
      · simpa [parabSheetF] using hz3
      · congr 1; ext i; fin_cases i <;> rfl
    · refine ⟨q 1, q 0, ?_, ?_, Or.inr ?_⟩
      · simpa [parabSheetG] using hz1
      · simpa [parabSheetG] using hz0
      · congr 1; ext i; fin_cases i <;> rfl

/-! ### Exact smooth sheet profile of `swarmW06CSmoothCollarEmb r₀ η` -/

/-- Denominator `D_η(s) = 1 - (1 - η) s² - s √(2 η + (1 - η)² s²)` of the exact closed-form
sheet profile of `swarmW06CSmoothCollarEmb r₀ η`. -/
def swarmW06CDenom (η s : ℝ) : ℝ :=
  1 - (1 - η) * s ^ 2 - s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)

/-- Exact closed-form sheet profile `φ_sm(s)` in cube coordinates `a4CubeOpen (1 + δ)` for
`swarmW06CSmoothCollarEmb r₀ η`. -/
def swarmW06CSmoothProfile (r₀ η s : ℝ) : ℝ :=
  (2 / r₀) * (η + (swarmW06CDenom η s)⁻¹ - 1)

/-- Closed-form exit latitude `s(ρ)` where `swarmW06CSmoothProfile r₀ η` reaches level
`2 / r₀ * (ρ - 1)`. -/
def swarmW06CSmoothExitS (η ρ : ℝ) : ℝ :=
  (ρ - 1 - η) / Real.sqrt (2 * (ρ - 1) * (ρ - η))

lemma swarmW06CDenom_conj (η s : ℝ) (hη : 0 < η) :
    swarmW06CDenom η s * (1 - (1 - η) * s ^ 2 + s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)) =
      1 - 2 * s ^ 2 := by
  unfold swarmW06CDenom
  have hsq : (Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)) ^ 2 = 2 * η + (1 - η) ^ 2 * s ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith

lemma swarmW06CDenom_pos_of_le_half {η s : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hs1 : -1 ≤ s) (hs2 : s ≤ 1 / 2) :
    0 < swarmW06CDenom η s := by
  rcases le_or_gt s 0 with hneg | hpos
  · unfold swarmW06CDenom
    have hs_sq : s ^ 2 ≤ 1 := by nlinarith
    have h1 : η ≤ 1 - (1 - η) * s ^ 2 := by nlinarith
    have h2 : 0 ≤ -(s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)) :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hneg (Real.sqrt_nonneg _))
    linarith
  · have hprod := swarmW06CDenom_conj η s hη
    have h12 : (1 / 2 : ℝ) ≤ 1 - 2 * s ^ 2 := by nlinarith
    have hconj_pos : 0 < 1 - (1 - η) * s ^ 2 + s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) := by
      have : s ^ 2 ≤ 1 / 4 := by nlinarith
      have hterm : 0 ≤ s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) :=
        mul_nonneg hpos.le (Real.sqrt_nonneg _)
      nlinarith
    nlinarith

lemma swarmW06CDenom_strictAnti {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    StrictAntiOn (swarmW06CDenom η) (Set.Icc (-1) 1) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (swarmW06CDenom η)
      (-2 * (1 - η) * s - (2 * η + 2 * (1 - η) ^ 2 * s ^ 2) /
        Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)) s := by
    intro s
    have hrad_pos : 0 < 2 * η + (1 - η) ^ 2 * s ^ 2 := by positivity
    have hrad_d : HasDerivAt (fun t => 2 * η + (1 - η) ^ 2 * t ^ 2) (2 * (1 - η) ^ 2 * s) s := by
      have h1 := ((hasDerivAt_pow 2 s).const_mul ((1 - η) ^ 2)).const_add (2 * η)
      convert h1 using 1; ring
    have hsq_d : HasDerivAt (fun t => Real.sqrt (2 * η + (1 - η) ^ 2 * t ^ 2))
        ((2 * (1 - η) ^ 2 * s) / (2 * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2))) s :=
      hrad_d.sqrt hrad_pos.ne'
    have hmul_d := (hasDerivAt_id' s).mul hsq_d
    have hlin_d : HasDerivAt (fun t => 1 - (1 - η) * t ^ 2) (-2 * (1 - η) * s) s := by
      have h1 := (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).const_mul (1 - η))
      convert h1 using 1; ring
    have hall := hlin_d.sub hmul_d
    have hfun : ((fun t => 1 - (1 - η) * t ^ 2) -
        (fun x => x) * fun t => Real.sqrt (2 * η + (1 - η) ^ 2 * t ^ 2)) = swarmW06CDenom η := rfl
    have hder_eq : -2 * (1 - η) * s -
        (1 * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) +
          s * (2 * (1 - η) ^ 2 * s / (2 * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)))) =
        -2 * (1 - η) * s - (2 * η + 2 * (1 - η) ^ 2 * s ^ 2) /
          Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) := by
      have hsq_ne : Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
      have hsq2 : Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) ^ 2 = 2 * η + (1 - η) ^ 2 * s ^ 2 :=
        Real.sq_sqrt hrad_pos.le
      rw [one_mul, mul_div_assoc', mul_comm s (2 * (1 - η) ^ 2 * s)]
      have hfrac : Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) +
          2 * (1 - η) ^ 2 * s * s / (2 * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)) =
          (2 * η + 2 * (1 - η) ^ 2 * s ^ 2) / Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) := by
        rw [eq_div_iff hsq_ne, add_mul, div_mul_eq_mul_div,
          mul_div_mul_right _ _ hsq_ne, ← sq, hsq2]
        ring
      rw [hfrac]
    rw [hfun, hder_eq] at hall
    exact hall
  refine strictAntiOn_of_deriv_neg (convex_Icc (-1) 1) ?_ fun s _ => ?_
  · exact (continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt).continuousOn
  · rw [(hderiv s).deriv]
    have hrad_pos : 0 < 2 * η + (1 - η) ^ 2 * s ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hsq2 : (Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)) ^ 2 = 2 * η + (1 - η) ^ 2 * s ^ 2 :=
      Real.sq_sqrt hrad_pos.le
    rw [sub_neg, lt_div_iff₀ hsq_pos]
    have hsq_cmp : (-2 * (1 - η) * s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)) ^ 2 <
        (2 * η + 2 * (1 - η) ^ 2 * s ^ 2) ^ 2 := by
      have hL : (-2 * (1 - η) * s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)) ^ 2 =
          4 * (1 - η) ^ 2 * s ^ 2 * (2 * η + (1 - η) ^ 2 * s ^ 2) := by
        rw [mul_pow, hsq2]; ring
      rw [hL]; nlinarith [sq_pos_of_pos hη]
    have hR_pos : 0 < 2 * η + 2 * (1 - η) ^ 2 * s ^ 2 := by positivity
    nlinarith

/-- Exact algebraic equivalence between Sheet F (`x₂ = x₁² - 1`) and `D_η(s) > 0 ∧ ρ = η + D_η(s)⁻¹`
for `swarmW06CSmoothCollarEmb r₀ η`. -/
lemma swarmW06C_sheetF_eq_iff {r₀ η : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hη : 0 < η) (hη' : η ≤ r₀ / 4) {x : Euc4} (hx : x ∈ swarmW06CAnnulusDomain) :
    let u := (euc4ToEuc2Prod x).1
    let r := ‖u‖
    let s := u 1 / r
    let ρ := 1 + 2 * r₀ * (r - 3 / 4)
    (swarmW06CSmoothCollarEmb r₀ η x 2 = swarmW06CSmoothCollarEmb r₀ η x 1 ^ 2 - 1) ↔
      (0 < swarmW06CDenom η s ∧ ρ - η = (swarmW06CDenom η s)⁻¹) := by
  intro u r s ρ
  set A := ρ - η
  have hr : 0 < r := lt_trans (by norm_num) hx
  have hA : 0 < A := lt_trans (by norm_num) (swarmW06C_smoothRadius_pos_aux hr₀ hr₀' hη hη' hx)
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = r ^ 2 := by
    have hsq := EuclideanSpace.norm_sq_eq u
    rw [Fin.sum_univ_two] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using hsq.symm
  have hs_sq_le : s ^ 2 ≤ 1 := by
    dsimp only [s]; rw [div_pow, div_le_one (sq_pos_of_pos hr)]; nlinarith [sq_nonneg (u 0)]
  have hx1_sq : swarmW06CSmoothCollarEmb r₀ η x 1 ^ 2 = A * (1 - s ^ 2) := by
    change (Real.sqrt A / r * u 0) ^ 2 = A * (1 - (u 1 / r) ^ 2)
    rw [mul_pow, div_pow, Real.sq_sqrt hA.le, div_pow]
    have hne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
    have hu0 : u 0 ^ 2 = r ^ 2 - u 1 ^ 2 := by linarith
    rw [hu0]; field_simp [hne]
  have hx2_eq : swarmW06CSmoothCollarEmb r₀ η x 2 = s * Real.sqrt (A * (2 * η + A * s ^ 2)) := by
    change (Real.sqrt A / r) * Real.sqrt (ρ + η - swarmW06CSmoothCollarEmb r₀ η x 1 ^ 2) * u 1 = _
    rw [hx1_sq]
    have hrad : ρ + η - A * (1 - s ^ 2) = 2 * η + A * s ^ 2 := by dsimp only [A]; ring
    rw [hrad]
    have hrearr : Real.sqrt A / r * Real.sqrt (2 * η + A * s ^ 2) * u 1 =
        (u 1 / r) * (Real.sqrt A * Real.sqrt (2 * η + A * s ^ 2)) := by ring
    rw [hrearr, ← Real.sqrt_mul hA.le]
  rw [hx1_sq, hx2_eq]
  have hrad2_pos : 0 < 2 * η + (1 - η) ^ 2 * s ^ 2 := by positivity
  have hsq_rad2 : (Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)) ^ 2 = 2 * η + (1 - η) ^ 2 * s ^ 2 :=
    Real.sq_sqrt hrad2_pos.le
  have hradA_pos : 0 < A * (2 * η + A * s ^ 2) := by positivity
  have hsq_radA : (Real.sqrt (A * (2 * η + A * s ^ 2))) ^ 2 = A * (2 * η + A * s ^ 2) :=
    Real.sq_sqrt hradA_pos.le
  have hsign_lt : η * |s| < Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) := by
    have hsq : (η * |s|) ^ 2 < 2 * η + (1 - η) ^ 2 * s ^ 2 := by
      rw [mul_pow, sq_abs]
      have : 2 * η + (1 - η) ^ 2 * s ^ 2 - η ^ 2 * s ^ 2 = 2 * η * (1 - s ^ 2) + s ^ 2 := by ring
      nlinarith [sq_nonneg s]
    nlinarith [Real.sqrt_nonneg (2 * η + (1 - η) ^ 2 * s ^ 2), mul_nonneg hη.le (abs_nonneg s)]
  have halg : (1 - A * (1 - (1 - η) * s ^ 2)) ^ 2 - A ^ 2 * (s ^ 2 * (2 * η + (1 - η) ^ 2 * s ^ 2)) =
      (A * (1 - s ^ 2) - 1) ^ 2 - s ^ 2 * (A * (2 * η + A * s ^ 2)) := by ring
  constructor
  · intro heq
    have hsq_eq : (A * (1 - s ^ 2) - 1) ^ 2 = s ^ 2 * (A * (2 * η + A * s ^ 2)) := by
      have h := congrArg (fun t => t ^ 2) heq
      rw [mul_pow, hsq_radA] at h; exact h.symm
    have hquad : (A⁻¹ - (1 - (1 - η) * s ^ 2)) ^ 2 =
        (s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)) ^ 2 := by
      rw [mul_pow, hsq_rad2]
      have h1 : A ^ 2 * (A⁻¹ - (1 - (1 - η) * s ^ 2)) ^ 2 =
          (1 - A * (1 - (1 - η) * s ^ 2)) ^ 2 := by field_simp [hA.ne']
      have h2 : (1 - A * (1 - (1 - η) * s ^ 2)) ^ 2 =
          A ^ 2 * (s ^ 2 * (2 * η + (1 - η) ^ 2 * s ^ 2)) := by linarith [halg, hsq_eq]
      exact mul_left_cancel₀ (sq_pos_of_pos hA).ne' (h1.trans h2)
    have hpm : A⁻¹ - (1 - (1 - η) * s ^ 2) = -(s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)) ∨
        A⁻¹ - (1 - (1 - η) * s ^ 2) = s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hquad with h | h
      · exact Or.inr h
      · exact Or.inl h
    rcases hpm with hgood | hbad
    · have hD_eq : swarmW06CDenom η s = A⁻¹ := by unfold swarmW06CDenom; linarith
      exact ⟨by rw [hD_eq]; exact inv_pos.mpr hA, by rw [hD_eq, inv_inv]⟩
    · by_cases hs0 : s = 0
      · have hD_eq : swarmW06CDenom η s = A⁻¹ := by
          rw [hs0] at hbad ⊢
          have h1 : A⁻¹ = 1 := by simp at hbad; linarith
          unfold swarmW06CDenom; simp [h1]
        exact ⟨by rw [hD_eq]; exact inv_pos.mpr hA, by rw [hD_eq, inv_inv]⟩
      · exfalso
        have hAinv : A⁻¹ = 1 - (1 - η) * s ^ 2 + s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) := by
          linarith only [hbad]
        have hLHS : 1 - s ^ 2 - A⁻¹ = -(η * s ^ 2 + s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)) := by
          linarith only [hAinv]
        have heq_div : 1 - s ^ 2 - A⁻¹ = s * Real.sqrt (A * (2 * η + A * s ^ 2)) / A := by
          rw [eq_div_iff hA.ne']
          have hmul : (1 - s ^ 2 - A⁻¹) * A = A * (1 - s ^ 2) - 1 := by field_simp [hA.ne']
          rw [hmul]; exact heq.symm
        rcases lt_or_gt_of_ne hs0 with hneg | hpos
        · have hR : s * Real.sqrt (A * (2 * η + A * s ^ 2)) / A < 0 :=
            div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (Real.sqrt_pos.mpr hradA_pos)) hA
          rw [abs_of_neg hneg] at hsign_lt
          have hL : 0 < -(η * s ^ 2 + s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)) := by
            nlinarith only [hneg, hsign_lt]
          linarith only [hLHS, heq_div, hL, hR]
        · have hR : 0 < s * Real.sqrt (A * (2 * η + A * s ^ 2)) / A :=
            div_pos (mul_pos hpos (Real.sqrt_pos.mpr hradA_pos)) hA
          have hL : -(η * s ^ 2 + s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)) < 0 := by
            have hterm : 0 < s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) :=
              mul_pos hpos (Real.sqrt_pos.mpr hrad2_pos)
            nlinarith only [hη, sq_nonneg s, hterm]
          linarith only [hLHS, heq_div, hL, hR]
  · rintro ⟨hD_pos, hA_eq⟩
    have hAinv : A⁻¹ = swarmW06CDenom η s := by rw [hA_eq, inv_inv]
    have hsq_eq : (A * (1 - s ^ 2) - 1) ^ 2 = (s * Real.sqrt (A * (2 * η + A * s ^ 2))) ^ 2 := by
      rw [mul_pow, hsq_radA]
      have h1 : (A⁻¹ - (1 - (1 - η) * s ^ 2)) ^ 2 = s ^ 2 * (2 * η + (1 - η) ^ 2 * s ^ 2) := by
        rw [hAinv]; unfold swarmW06CDenom
        have : (1 - (1 - η) * s ^ 2 - s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) -
            (1 - (1 - η) * s ^ 2)) ^ 2 = s ^ 2 * (Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2)) ^ 2 := by ring
        rw [this, hsq_rad2]
      have h2 := congrArg (fun t => A ^ 2 * t) h1
      have h3 : A ^ 2 * (A⁻¹ - (1 - (1 - η) * s ^ 2)) ^ 2 = (1 - A * (1 - (1 - η) * s ^ 2)) ^ 2 := by
        field_simp [hA.ne']
      rw [h3] at h2
      linarith only [halg, h2]
    have hsign_eq : 1 - s ^ 2 - A⁻¹ = -(η * s ^ 2) + s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) := by
      rw [hAinv]; unfold swarmW06CDenom; ring
    have hLHS_mul : A * (1 - s ^ 2) - 1 = A * (1 - s ^ 2 - A⁻¹) := by field_simp [hA.ne']
    rcases lt_trichotomy s 0 with hneg | hs0 | hpos
    · have hR : s * Real.sqrt (A * (2 * η + A * s ^ 2)) < 0 :=
        mul_neg_of_neg_of_pos hneg (Real.sqrt_pos.mpr hradA_pos)
      have hL : A * (1 - s ^ 2) - 1 < 0 := by
        rw [hLHS_mul, hsign_eq]
        have hterm : s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) < 0 :=
          mul_neg_of_neg_of_pos hneg (Real.sqrt_pos.mpr hrad2_pos)
        have hneg_sum : -(η * s ^ 2) + s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) < 0 := by
          nlinarith only [hη, sq_nonneg s, hterm]
        exact mul_neg_of_pos_of_neg hA hneg_sum
      nlinarith only [hsq_eq, hL, hR]
    · rw [hLHS_mul, hsign_eq, hs0]; simp
    · have hR : 0 < s * Real.sqrt (A * (2 * η + A * s ^ 2)) :=
        mul_pos hpos (Real.sqrt_pos.mpr hradA_pos)
      rw [abs_of_pos hpos] at hsign_lt
      have hL : 0 < A * (1 - s ^ 2) - 1 := by
        rw [hLHS_mul, hsign_eq]
        have hpos_sum : 0 < -(η * s ^ 2) + s * Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) := by
          nlinarith only [hpos, hsign_lt]
        exact mul_pos hA hpos_sum
      nlinarith only [hsq_eq, hL, hR]

/-- Symmetric equivalence for Sheet G (`x₂ = 1 - x₁²`). -/
lemma swarmW06C_sheetG_eq_iff {r₀ η : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hη : 0 < η) (hη' : η ≤ r₀ / 4) {x : Euc4} (hx : x ∈ swarmW06CAnnulusDomain) :
    let u := (euc4ToEuc2Prod x).1
    let r := ‖u‖
    let s := u 1 / r
    let ρ := 1 + 2 * r₀ * (r - 3 / 4)
    (swarmW06CSmoothCollarEmb r₀ η x 2 = 1 - swarmW06CSmoothCollarEmb r₀ η x 1 ^ 2) ↔
      (0 < swarmW06CDenom η (-s) ∧ ρ - η = (swarmW06CDenom η (-s))⁻¹) := by
  intro u r s ρ
  let u' : Euc 2 := WithLp.toLp 2 ![u 0, -u 1]
  let x' : Euc4 := euc2ProdToEuc4 (u', (euc4ToEuc2Prod x).2)
  have hu'_norm : ‖(euc4ToEuc2Prod x').1‖ = r := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u', (euc4ToEuc2Prod x).2))).1‖ = r
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsq : ‖u'‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [u', Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg u', norm_nonneg u]
  have hx' : x' ∈ swarmW06CAnnulusDomain := by
    change (1 / 8 : ℝ) < ‖(euc4ToEuc2Prod x').1‖; rw [hu'_norm]; exact hx
  have hkey := swarmW06C_sheetF_eq_iff hr₀ hr₀' hη hη' hx'
  dsimp only at hkey
  have hs' : (euc4ToEuc2Prod x').1 1 / ‖(euc4ToEuc2Prod x').1‖ = -s := by
    rw [hu'_norm]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (u', (euc4ToEuc2Prod x).2))).1 1 / r = -(u 1 / r)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp [u', neg_div]
  have h0 : (euc4ToEuc2Prod x').1 0 = u 0 := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (u', (euc4ToEuc2Prod x).2))).1 0 = u 0
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  have h1 : (euc4ToEuc2Prod x').1 1 = -u 1 := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (u', (euc4ToEuc2Prod x).2))).1 1 = -u 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  have hx1' : swarmW06CSmoothCollarEmb r₀ η x' 1 = swarmW06CSmoothCollarEmb r₀ η x 1 := by
    change Real.sqrt (1 + 2 * r₀ * (‖(euc4ToEuc2Prod x').1‖ - 3 / 4) - η) /
        ‖(euc4ToEuc2Prod x').1‖ * (euc4ToEuc2Prod x').1 0 =
      Real.sqrt (1 + 2 * r₀ * (r - 3 / 4) - η) / r * u 0
    rw [hu'_norm, h0]
  have hx2' : swarmW06CSmoothCollarEmb r₀ η x' 2 = -swarmW06CSmoothCollarEmb r₀ η x 2 := by
    change Real.sqrt (1 + 2 * r₀ * (‖(euc4ToEuc2Prod x').1‖ - 3 / 4) - η) /
        ‖(euc4ToEuc2Prod x').1‖ *
        Real.sqrt (1 + 2 * r₀ * (‖(euc4ToEuc2Prod x').1‖ - 3 / 4) + η -
          (Real.sqrt (1 + 2 * r₀ * (‖(euc4ToEuc2Prod x').1‖ - 3 / 4) - η) /
            ‖(euc4ToEuc2Prod x').1‖ * (euc4ToEuc2Prod x').1 0) ^ 2) *
        (euc4ToEuc2Prod x').1 1 =
      -(Real.sqrt (1 + 2 * r₀ * (r - 3 / 4) - η) / r *
        Real.sqrt (1 + 2 * r₀ * (r - 3 / 4) + η -
          (Real.sqrt (1 + 2 * r₀ * (r - 3 / 4) - η) / r * u 0) ^ 2) * u 1)
    rw [hu'_norm, h0, h1]; ring
  rw [hs', hu'_norm, hx1', hx2'] at hkey
  have heq : (swarmW06CSmoothCollarEmb r₀ η x 2 = 1 - swarmW06CSmoothCollarEmb r₀ η x 1 ^ 2) ↔
      (-swarmW06CSmoothCollarEmb r₀ η x 2 = swarmW06CSmoothCollarEmb r₀ η x 1 ^ 2 - 1) := by
    constructor <;> (intro h; linarith)
  exact heq.trans hkey

lemma swarmW06CSmoothExitS_props {r₀ η ρ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hη : 0 < η) (hη' : η ≤ r₀ / 4)
    (hρ_lo : 1 + η < ρ) (hρ_hi : ρ ≤ 1 + (5 / 8) * r₀) :
    let s := swarmW06CSmoothExitS η ρ
    0 < s ∧ s < 1 / 2 ∧ swarmW06CDenom η s = (ρ - η)⁻¹ := by
  intro s
  have hp : 0 < ρ - 1 := by linarith
  have hA : 0 < ρ - η := by linarith
  have hrad_pos : 0 < 2 * (ρ - 1) * (ρ - η) := by positivity
  have hsq_pos : 0 < Real.sqrt (2 * (ρ - 1) * (ρ - η)) := Real.sqrt_pos.mpr hrad_pos
  have hs_pos : 0 < s := div_pos (by linarith) hsq_pos
  have hs_sq : s ^ 2 = (ρ - 1 - η) ^ 2 / (2 * (ρ - 1) * (ρ - η)) := by
    dsimp only [s, swarmW06CSmoothExitS]; rw [div_pow, Real.sq_sqrt hrad_pos.le]
  have hs_lt_half : s < 1 / 2 := by
    have hsq_lt : s ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [hs_sq, div_lt_iff₀ hrad_pos]
      nlinarith
    nlinarith
  have hD_eq : swarmW06CDenom η s = (ρ - η)⁻¹ := by
    have hnum_sq : 2 * η * (2 * (ρ - 1) * (ρ - η)) + (1 - η) ^ 2 * (ρ - 1 - η) ^ 2 =
        ((ρ - 1) * (1 + η) + η * (1 - η)) ^ 2 := by ring
    have hrad_eq : 2 * η + (1 - η) ^ 2 * s ^ 2 =
        ((ρ - 1) * (1 + η) + η * (1 - η)) ^ 2 / (2 * (ρ - 1) * (ρ - η)) := by
      rw [hs_sq]; field_simp [hrad_pos.ne']; linarith
    have hlin_pos : 0 ≤ (ρ - 1) * (1 + η) + η * (1 - η) := by nlinarith
    have hsqrt_eq : Real.sqrt (2 * η + (1 - η) ^ 2 * s ^ 2) =
        ((ρ - 1) * (1 + η) + η * (1 - η)) / Real.sqrt (2 * (ρ - 1) * (ρ - η)) := by
      rw [hrad_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hlin_pos]
    unfold swarmW06CDenom
    rw [hsqrt_eq, hs_sq]
    change 1 - (1 - η) * ((ρ - 1 - η) ^ 2 / (2 * (ρ - 1) * (ρ - η))) -
        (ρ - 1 - η) / Real.sqrt (2 * (ρ - 1) * (ρ - η)) *
          (((ρ - 1) * (1 + η) + η * (1 - η)) / Real.sqrt (2 * (ρ - 1) * (ρ - η))) = (ρ - η)⁻¹
    have hmul_sq : (ρ - 1 - η) / Real.sqrt (2 * (ρ - 1) * (ρ - η)) *
        (((ρ - 1) * (1 + η) + η * (1 - η)) / Real.sqrt (2 * (ρ - 1) * (ρ - η))) =
        ((ρ - 1 - η) * ((ρ - 1) * (1 + η) + η * (1 - η))) / (2 * (ρ - 1) * (ρ - η)) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hrad_pos.le]
    rw [hmul_sq]
    field_simp [hp.ne', hA.ne']
    ring
  exact ⟨hs_pos, hs_lt_half, hD_eq⟩

/-- Verification that `swarmW06CSmoothProfile r₀ η` satisfies `SwarmW06CProfile δ s₁ s₂` for
`s₁ = swarmW06CSmoothExitS η (1 + r₀ / 2)` and `s₂ = swarmW06CSmoothExitS η (1 + (1 + δ) * r₀ / 2)`. -/
theorem swarmW06C_smoothProfile_valid {r₀ η δ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hη : 0 < η) (hη' : η ≤ r₀ / 4) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    SwarmW06CProfile δ
      (swarmW06CSmoothExitS η (1 + r₀ / 2))
      (swarmW06CSmoothExitS η (1 + (1 + δ) * (r₀ / 2)))
      (swarmW06CSmoothProfile r₀ η) := by
  set s₁ := swarmW06CSmoothExitS η (1 + r₀ / 2)
  set s₂ := swarmW06CSmoothExitS η (1 + (1 + δ) * (r₀ / 2))
  have h1 := swarmW06CSmoothExitS_props hr₀ hr₀' hη hη'
    (by linarith : 1 + η < 1 + r₀ / 2) (by linarith)
  have h2 := swarmW06CSmoothExitS_props hr₀ hr₀' hη hη'
    (by nlinarith : 1 + η < 1 + (1 + δ) * (r₀ / 2)) (by nlinarith)
  have hη1 : η < 1 := by linarith
  have hD_pos : ∀ s ∈ Set.Icc (-1 : ℝ) s₂, 0 < swarmW06CDenom η s := fun s hs =>
    swarmW06CDenom_pos_of_le_half hη hη1 hs.1 (hs.2.trans h2.2.1.le)
  have hD_anti := swarmW06CDenom_strictAnti hη hη1
  have hφ_strict : StrictMonoOn (swarmW06CSmoothProfile r₀ η) (Set.Icc (-1) s₂) := by
    intro a ha b hb hab
    unfold swarmW06CSmoothProfile
    have hDb : 0 < swarmW06CDenom η b := hD_pos b hb
    have hDlt : swarmW06CDenom η b < swarmW06CDenom η a :=
      hD_anti ⟨ha.1, ha.2.trans (h2.2.1.le.trans (by norm_num))⟩
        ⟨hb.1, hb.2.trans (h2.2.1.le.trans (by norm_num))⟩ hab
    have hinv : (swarmW06CDenom η a)⁻¹ < (swarmW06CDenom η b)⁻¹ :=
      inv_strictAnti₀ hDb hDlt
    exact mul_lt_mul_of_pos_left (by linarith) (div_pos (by norm_num) hr₀)
  have hAt1 : swarmW06CSmoothProfile r₀ η s₁ = 1 := by
    unfold swarmW06CSmoothProfile; rw [h1.2.2, inv_inv]; field_simp [hr₀.ne']; ring
  have hAt2 : swarmW06CSmoothProfile r₀ η s₂ = 1 + δ := by
    unfold swarmW06CSmoothProfile; rw [h2.2.2, inv_inv]; field_simp [hr₀.ne']; ring
  have hs₁_lt_s₂ : s₁ < s₂ := by
    have hD_lt : swarmW06CDenom η s₂ < swarmW06CDenom η s₁ := by
      rw [h1.2.2, h2.2.2]
      exact inv_strictAnti₀ (by linarith : 0 < 1 + r₀ / 2 - η) (by nlinarith)
    by_contra hle
    push Not at hle
    have := hD_anti.antitoneOn
      ⟨by linarith [h2.1], h2.2.1.le.trans (by norm_num)⟩
      ⟨by linarith [h1.1], h1.2.1.le.trans (by norm_num)⟩ hle
    linarith
  have hD_cont : Continuous (swarmW06CDenom η) := by
    unfold swarmW06CDenom
    exact (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).sub
      (continuous_id.mul (Real.continuous_sqrt.comp
        (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))))
  have hφ_cont : ContinuousOn (swarmW06CSmoothProfile r₀ η) (Set.Icc (-1) s₂) :=
    continuousOn_const.mul ((continuousOn_const.add
      (hD_cont.continuousOn.inv₀ fun s hs => (hD_pos s hs).ne')).sub continuousOn_const)
  have hφ_m1 : -1 < swarmW06CSmoothProfile r₀ η (-1) := by
    unfold swarmW06CSmoothProfile swarmW06CDenom
    have hsq : Real.sqrt (2 * η + (1 - η) ^ 2 * (-1) ^ 2) = Real.sqrt (1 + η ^ 2) := by
      congr 1; ring
    rw [hsq]
    have hD_val : 1 - (1 - η) * (-1 : ℝ) ^ 2 - -1 * Real.sqrt (1 + η ^ 2) =
        η + Real.sqrt (1 + η ^ 2) := by ring
    rw [hD_val]
    have hinv_eq : (η + Real.sqrt (1 + η ^ 2))⁻¹ = Real.sqrt (1 + η ^ 2) - η := by
      symm
      have hmul : (η + Real.sqrt (1 + η ^ 2)) * (Real.sqrt (1 + η ^ 2) - η) = 1 := by
        have hsq1 : (Real.sqrt (1 + η ^ 2)) ^ 2 = 1 + η ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith
      exact eq_inv_of_mul_eq_one_right hmul
    rw [hinv_eq]
    have hge1 : 1 ≤ Real.sqrt (1 + η ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + η ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg η])
    have : 0 ≤ (2 / r₀) * (η + (Real.sqrt (1 + η ^ 2) - η) - 1) :=
      mul_nonneg (div_nonneg (by norm_num) hr₀.le) (by linarith)
    linarith
  have hφ_0 : swarmW06CSmoothProfile r₀ η 0 < 1 := by
    unfold swarmW06CSmoothProfile swarmW06CDenom
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      zero_mul, inv_one, add_sub_cancel_right]
    rw [div_mul_eq_mul_div, div_lt_one hr₀]; linarith
  exact
    { δ_pos := hδ
      δ_le := hδ'.trans (by norm_num)
      s₁_pos := h1.1
      s₁_lt_s₂ := hs₁_lt_s₂
      s₂_lt_one := h2.2.1.trans (by norm_num)
      cont := hφ_cont
      mono_neg := (hφ_strict.mono fun x hx => ⟨(by exact hx.1), (by exact hx.2.trans h2.1.le)⟩).monotoneOn
      strict_pos := hφ_strict.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩
      gt_neg_one := hφ_m1
      zero_lt_one := hφ_0
      at_s₁ := hAt1
      at_s₂ := hAt2 }

/-- Exact cube-coordinate characterization of the preimage of `swarmW04BModelObstacle c`
under `swarmW06CSmoothCollarEmb r₀ η` on `boostAnnulusOpen δ`. -/
theorem swarmW06C_smoothCollarEmb_preimage_modelObstacle_iff {r₀ η δ c : ℝ}
    (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4) (hη : 0 < η) (hη' : η ≤ r₀ / 4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hc : 4 * r₀ ≤ c) (x : boostAnnulusOpen δ) :
    let q := boostAnnulusToCube (hδ'.trans (by norm_num)) x
    let s₂ := swarmW06CSmoothExitS η (1 + (1 + δ) * (r₀ / 2))
    swarmW06CSmoothCollarEmb r₀ η x.1 ∈ swarmW04BModelObstacle c ↔
      (q.1.2 0 = 0 ∧ q.1.1.1 1 < s₂ ∧ q.1.2 1 = swarmW06CSmoothProfile r₀ η (q.1.1.1 1)) ∨
      (q.1.2 2 = 0 ∧ -q.1.1.1 1 < s₂ ∧ q.1.2 1 = swarmW06CSmoothProfile r₀ η (-q.1.1.1 1)) := by
  intro q s₂
  have hc_pos : 0 < c := by linarith
  have hth : swarmW06CSmoothCollarEmb r₀ η x.1 ∈ Metric.thickening c parabLensBdry4D :=
    Metric.thickening_mono hc _
      (swarmW06C_smoothCollarEmb_subset_thickening hr₀ hr₀' hη hη' hδ hδ' ⟨x.1, x.2, rfl⟩)
  rw [swarmW06C_mem_modelObstacle_iff_sheets hc_pos hth]
  have hxD : x.1 ∈ swarmW06CAnnulusDomain :=
    swarmW06C_boostAnnulusOpen_subset_domain (hδ'.trans (by norm_num)) x.2
  have hF_iff : swarmW06CSmoothCollarEmb r₀ η x.1 ∈ Set.range parabSheetF ↔
      swarmW06CSmoothCollarEmb r₀ η x.1 0 = 0 ∧
      swarmW06CSmoothCollarEmb r₀ η x.1 2 = swarmW06CSmoothCollarEmb r₀ η x.1 1 ^ 2 - 1 := by
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨by rw [← hp]; rfl, by
        have h1 : swarmW06CSmoothCollarEmb r₀ η x.1 1 = p 0 := by rw [← hp]; rfl
        have h2 : swarmW06CSmoothCollarEmb r₀ η x.1 2 = p 0 ^ 2 - 1 := by rw [← hp]; rfl
        rw [h1, h2]⟩
    · rintro ⟨h0, h2⟩
      refine ⟨WithLp.toLp 2 ![swarmW06CSmoothCollarEmb r₀ η x.1 1, swarmW06CSmoothCollarEmb r₀ η x.1 3], ?_⟩
      ext i; fin_cases i <;> simp [parabSheetF, h0, h2]
  have hG_iff : swarmW06CSmoothCollarEmb r₀ η x.1 ∈ Set.range parabSheetG ↔
      swarmW06CSmoothCollarEmb r₀ η x.1 3 = 0 ∧
      swarmW06CSmoothCollarEmb r₀ η x.1 2 = 1 - swarmW06CSmoothCollarEmb r₀ η x.1 1 ^ 2 := by
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨by rw [← hp]; rfl, by
        have h1 : swarmW06CSmoothCollarEmb r₀ η x.1 1 = p 1 := by rw [← hp]; rfl
        have h2 : swarmW06CSmoothCollarEmb r₀ η x.1 2 = 1 - p 1 ^ 2 := by rw [← hp]; rfl
        rw [h1, h2]⟩
    · rintro ⟨h3, h2⟩
      refine ⟨WithLp.toLp 2 ![swarmW06CSmoothCollarEmb r₀ η x.1 0, swarmW06CSmoothCollarEmb r₀ η x.1 1], ?_⟩
      ext i; fin_cases i <;> simp [parabSheetG, h3, h2]
  have hv0_iff : swarmW06CSmoothCollarEmb r₀ η x.1 0 = 0 ↔ q.1.2 0 = 0 := by
    have h0 : swarmW06CSmoothCollarEmb r₀ η x.1 0 = r₀ * (euc4ToEuc2Prod x.1).2 0 := rfl
    rw [h0, mul_eq_zero, or_iff_right hr₀.ne']
    exact (boostD2Square_coord_eq_zero_iff (euc4ToEuc2Prod x.1).2 0).symm
  have hv2_iff : swarmW06CSmoothCollarEmb r₀ η x.1 3 = 0 ↔ q.1.2 2 = 0 := by
    have h3 : swarmW06CSmoothCollarEmb r₀ η x.1 3 = r₀ * (euc4ToEuc2Prod x.1).2 1 := rfl
    rw [h3, mul_eq_zero, or_iff_right hr₀.ne']
    exact (boostD2Square_coord_eq_zero_iff (euc4ToEuc2Prod x.1).2 1).symm
  have hs_eq : q.1.1.1 1 = (euc4ToEuc2Prod x.1).1 1 / ‖(euc4ToEuc2Prod x.1).1‖ := by
    change (‖(euc4ToEuc2Prod x.1).1‖⁻¹ • (euc4ToEuc2Prod x.1).1) 1 = _
    change ‖(euc4ToEuc2Prod x.1).1‖⁻¹ * (euc4ToEuc2Prod x.1).1 1 = _
    rw [div_eq_inv_mul]
  have hv1_eq : q.1.2 1 = 4 * (‖(euc4ToEuc2Prod x.1).1‖ - 3 / 4) := rfl
  have hv1_lt : q.1.2 1 < 1 + δ :=
    (abs_lt.mp (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) q.2)).2
  have hρ_eq : 1 + 2 * r₀ * (‖(euc4ToEuc2Prod x.1).1‖ - 3 / 4) = 1 + (r₀ / 2) * q.1.2 1 := by
    rw [hv1_eq]; ring
  have h2_props := swarmW06CSmoothExitS_props hr₀ hr₀' hη hη'
    (by nlinarith : 1 + η < 1 + (1 + δ) * (r₀ / 2)) (by nlinarith)
  have hη1 : η < 1 := by linarith
  have hD_anti := swarmW06CDenom_strictAnti hη hη1
  have hstep : ∀ t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 →
      ((0 < swarmW06CDenom η t ∧ 1 + (r₀ / 2) * q.1.2 1 - η = (swarmW06CDenom η t)⁻¹) ↔
        (t < s₂ ∧ q.1.2 1 = swarmW06CSmoothProfile r₀ η t)) := by
    intro t ht
    constructor
    · rintro ⟨hDt, hEq⟩
      have hD_gt : swarmW06CDenom η s₂ < swarmW06CDenom η t := by
        rw [h2_props.2.2]
        have hlt : 1 + (r₀ / 2) * q.1.2 1 - η < 1 + (1 + δ) * (r₀ / 2) - η := by nlinarith
        have hpos : 0 < 1 + (r₀ / 2) * q.1.2 1 - η := by rw [hEq]; exact inv_pos.mpr hDt
        have := inv_strictAnti₀ hpos hlt
        rwa [hEq, inv_inv] at this
      have ht_lt : t < s₂ := by
        by_contra hge; push Not at hge
        have := hD_anti.antitoneOn ⟨by linarith [h2_props.1], h2_props.2.1.le.trans (by norm_num)⟩ ht hge
        linarith
      refine ⟨ht_lt, ?_⟩
      unfold swarmW06CSmoothProfile
      rw [← hEq]; field_simp [hr₀.ne']; ring
    · rintro ⟨ht_lt, hEq⟩
      have hDt : 0 < swarmW06CDenom η t :=
        swarmW06CDenom_pos_of_le_half hη hη1 ht.1 (ht_lt.le.trans h2_props.2.1.le)
      refine ⟨hDt, ?_⟩
      rw [hEq]; unfold swarmW06CSmoothProfile; field_simp [hr₀.ne']; ring
  have hs_mem : q.1.1.1 1 ∈ Set.Icc (-1 : ℝ) 1 := swarmW06C_s1_mem_Icc q.1.1
  have hms_mem : -q.1.1.1 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs_mem.2], by linarith [hs_mem.1]⟩
  have hF_eq := swarmW06C_sheetF_eq_iff hr₀ hr₀' hη hη' hxD
  have hG_eq := swarmW06C_sheetG_eq_iff hr₀ hr₀' hη hη' hxD
  dsimp only at hF_eq hG_eq
  rw [← hs_eq, hρ_eq] at hF_eq hG_eq
  change swarmW06CSmoothCollarEmb r₀ η x.1 ∈ Set.range parabSheetF ∨
      swarmW06CSmoothCollarEmb r₀ η x.1 ∈ Set.range parabSheetG ↔ _
  rw [hF_iff, hG_iff, hv0_iff, hv2_iff, hF_eq, hG_eq, hstep _ hs_mem, hstep _ hms_mem]

end SmoothCollarModel

/-! ## Section 4: Explicit `SwarmW06SmoothingHomeo` for the smooth collar obstacle -/

section MainSmoothingTheorem

/-- **Main Euclidean Smoothing Homeomorphism Theorem (`SwarmW06SmoothingHomeo`).**
For any `0 < r₀ ≤ 1/4`, `0 < η ≤ r₀/4`, `0 < δ ≤ 1/4`, `4 ≤ lam`, and `4 * r₀ ≤ c`, there is an
explicit self-homeomorphism `g : boostAnnulusOpen δ ≃ₜ boostAnnulusOpen δ` preserving
`boostAnnulusBox` and carrying Boost's PL obstacle `boostAnnulusObstacle lam` **exactly** onto
`(swarmW06CSmoothCollarEmb r₀ η) ⁻¹' swarmW04BModelObstacle c`. -/
theorem swarmW06C_smoothingHomeo_smoothCollar {r₀ η δ lam c : ℝ}
    (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4) (hη : 0 < η) (hη' : η ≤ r₀ / 4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hlam : 4 ≤ lam) (hc : 4 * r₀ ≤ c) :
    SwarmW06SmoothingHomeo δ lam
      (swarmW06CSmoothCollarEmb r₀ η ⁻¹' swarmW04BModelObstacle c) := by
  have hP := swarmW06C_smoothProfile_valid hr₀ hr₀' hη hη' hδ hδ'
  exact swarmW06C_smoothingHomeo_of_profile hP hlam
    (swarmW06CSmoothCollarEmb r₀ η ⁻¹' swarmW04BModelObstacle c)
    (fun x => swarmW06C_smoothCollarEmb_preimage_modelObstacle_iff hr₀ hr₀' hη hη' hδ hδ' hc x)

/-- Direct parabola-coordinate form: explicit homeomorphism from Boost's creased parabola collar
`boostParabOpen r₀ δ` onto the smooth collar `swarmW06CSmoothCollarEmb r₀ η '' boostAnnulusOpen δ`,
carrying `boostParabBox r₀` onto `swarmW06CSmoothCollarEmb r₀ η '' boostAnnulusBox` and preserving
`swarmW04BModelObstacle c` (`= range parabSheetF ∪ range parabSheetG` there). -/
theorem swarmW06C_parabBox_to_smoothBox_homeo {r₀ η δ c : ℝ}
    (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4) (hη : 0 < η) (hη' : η ≤ r₀ / 4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hc : 4 * r₀ ≤ c) :
    ∃ h : boostParabOpen r₀ δ ≃ₜ (swarmW06CSmoothCollarEmb r₀ η '' boostAnnulusOpen δ),
      (∀ x, (h x).1 ∈ swarmW06CSmoothCollarEmb r₀ η '' boostAnnulusBox ↔
        x.1 ∈ boostParabBox r₀) ∧
      (∀ x, (h x).1 ∈ swarmW04BModelObstacle c ↔ x.1 ∈ swarmW04BModelObstacle c) := by
  have hlam : (4 : ℝ) ≤ 4 / r₀ := by rw [le_div_iff₀ hr₀]; linarith
  obtain ⟨g, hgB, hgZ⟩ :=
    swarmW06C_smoothingHomeo_smoothCollar hr₀ hr₀' hη hη' hδ hδ' hlam hc
  have hOpen := swarmW06C_isOpenEmbedding_smoothCollarEmb hr₀ hr₀' hη hη' (hδ'.trans (by norm_num))
  have hRange : Set.range (fun x : boostAnnulusOpen δ => swarmW06CSmoothCollarEmb r₀ η x.1) =
      swarmW06CSmoothCollarEmb r₀ η '' boostAnnulusOpen δ := by
    ext z; constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  let eF : boostAnnulusOpen δ ≃ₜ (swarmW06CSmoothCollarEmb r₀ η '' boostAnnulusOpen δ) :=
    hOpen.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange)
  let eP : boostAnnulusOpen δ ≃ₜ boostParabOpen r₀ δ := swarmW01AnnulusToParab hr₀ hr₀' hδ'
  let h := (eP.symm.trans g).trans eF
  refine ⟨h, fun x => ?_, fun x => ?_⟩
  · have hhval : (h x).1 = swarmW06CSmoothCollarEmb r₀ η (g (eP.symm x)).1 := rfl
    rw [hhval]
    have hbox_iff : swarmW06CSmoothCollarEmb r₀ η (g (eP.symm x)).1 ∈
        swarmW06CSmoothCollarEmb r₀ η '' boostAnnulusBox ↔
        (g (eP.symm x)).1 ∈ boostAnnulusBox := by
      constructor
      · rintro ⟨y, hyB, hyEq⟩
        have hyO : y ∈ boostAnnulusOpen δ := boostAnnulusBox_subset_open hδ hyB
        have hsub : (⟨y, hyO⟩ : boostAnnulusOpen δ) = g (eP.symm x) := hOpen.injective hyEq
        exact (congrArg Subtype.val hsub) ▸ hyB
      · intro hB; exact ⟨_, hB, rfl⟩
    rw [hbox_iff, hgB, swarmW01AnnulusToParab_mem_box_iff hr₀ hr₀' hδ']
    change (eP (eP.symm x)).1 ∈ boostParabBox r₀ ↔ _
    rw [eP.apply_symm_apply]
  · have hhval : (h x).1 = swarmW06CSmoothCollarEmb r₀ η (g (eP.symm x)).1 := rfl
    rw [hhval]
    have hx_th : x.1 ∈ Metric.thickening c parabLensBdry4D :=
      Metric.thickening_mono hc _ (boostParabOpen_subset_thickening hr₀ hr₀' hδ hδ' x.2)
    change (g (eP.symm x)).1 ∈ swarmW06CSmoothCollarEmb r₀ η ⁻¹' swarmW04BModelObstacle c ↔ _
    rw [hgZ, swarmW06C_mem_modelObstacle_iff_sheets (by linarith) hx_th,
      swarmW01AnnulusToParab_mem_sheets_iff hr₀ hr₀' hδ']
    change (eP (eP.symm x)).1 ∈ Set.range parabSheetF ∪ Set.range parabSheetG ↔ _
    rw [eP.apply_symm_apply]

end MainSmoothingTheorem

/-! ## Section 5: Direct plug-ins into Module 06 (`swarmW06Excision_of_smoothCollar` / Piece) -/

section ExcisionPlugIns

variable {M : Type} [MetricSpace M] {κ : Type} {r : M → HalfLine} {η_fill : ControlRadius}
  {A : Set M}

/-- **Direct excision constructor from clean smooth parabola collar charts `Φ k`** (matching
Module 04B's `SwarmW04BCleanFamily.clean`) and collars `c k` agreeing with
`Φ k ∘ swarmW06CSmoothCollarEmb (r₀ k) (η k)` on `outerCollarClosedHalf`.
Plugs `swarmW06C_smoothingHomeo_smoothCollar` directly into `swarmW06Excision_of_smoothCollar`. -/
def swarmW06C_excision_of_cleanParabCharts
    (c_col : κ → outerCollarAnnulus → M) (Φ : κ → Euc4 → M)
    (r₀ η δ c_mod ρ_cl : κ → ℝ)
    (hr₀ : ∀ k, 0 < r₀ k) (hr₀' : ∀ k, r₀ k ≤ 1 / 4)
    (hη : ∀ k, 0 < η k) (hη' : ∀ k, η k ≤ r₀ k / 4)
    (hδ : ∀ k, 0 < δ k) (hδ' : ∀ k, δ k ≤ 1 / 4)
    (hc : ∀ k, 4 * r₀ k ≤ c_mod k) (hρ : ∀ k, 4 * r₀ k ≤ ρ_cl k)
    (hOpenΦ : ∀ k, IsOpenEmbedding (fun z : Metric.thickening (ρ_cl k) parabLensBdry4D => Φ k z.1))
    (hc_eq : ∀ k (p : outerCollarAnnulus), p ∈ outerCollarClosedHalf →
      c_col k p = Φ k (swarmW06CSmoothCollarEmb (r₀ k) (η k) (handleToEuc4 p.1)))
    (hClean : ∀ k z, z ∈ Metric.thickening (ρ_cl k) parabLensBdry4D →
      (Φ k z ∈ A ↔ z ∈ swarmW04BModelObstacle (c_mod k)))
    (U_lf : LocallyFinite (fun k =>
      Φ k '' (swarmW06CSmoothCollarEmb (r₀ k) (η k) '' boostAnnulusOpen (δ k))))
    (U_pw : Pairwise (Disjoint on fun k =>
      Φ k '' (swarmW06CSmoothCollarEmb (r₀ k) (η k) '' boostAnnulusOpen (δ k))))
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Φ k '' (swarmW06CSmoothCollarEmb (r₀ k) (η k) '' boostAnnulusOpen (δ k)))) :
    P1ARelativeCollarExcision (fun k => c_col k '' outerCollarClosedHalf) r η_fill A := by
  let E : κ → Euc4 → M := fun k x => Φ k (swarmW06CSmoothCollarEmb (r₀ k) (η k) x)
  have hImg : ∀ k, E k '' boostAnnulusOpen (δ k) =
      Φ k '' (swarmW06CSmoothCollarEmb (r₀ k) (η k) '' boostAnnulusOpen (δ k)) := fun k => by
    rw [Set.image_image]
  have hSubTh : ∀ k (x : boostAnnulusOpen (δ k)),
      swarmW06CSmoothCollarEmb (r₀ k) (η k) x.1 ∈ Metric.thickening (ρ_cl k) parabLensBdry4D :=
    fun k x => Metric.thickening_mono (hρ k) _
      (swarmW06C_smoothCollarEmb_subset_thickening (hr₀ k) (hr₀' k) (hη k) (hη' k) (hδ k) (hδ' k)
        ⟨x.1, x.2, rfl⟩)
  refine swarmW06Excision_of_smoothCollar c_col E δ (fun _ => 4)
    (fun k => swarmW06CSmoothCollarEmb (r₀ k) (η k) ⁻¹' swarmW04BModelObstacle (c_mod k))
    hδ (fun k => (hδ' k).trans (by norm_num)) (fun _ => le_rfl)
    (fun k => (hOpenΦ k).comp (swarmW06C_isOpenEmbedding_codRestrict
      (swarmW06C_isOpenEmbedding_smoothCollarEmb (hr₀ k) (hr₀' k) (hη k) (hη' k)
        ((hδ' k).trans (by norm_num)))
      Metric.isOpen_thickening (hSubTh k)))
    hc_eq
    (fun k y hy => hClean k _ (hSubTh k ⟨y, hy⟩))
    (fun k => swarmW06C_smoothingHomeo_smoothCollar
      (hr₀ k) (hr₀' k) (hη k) (hη' k) (hδ k) (hδ' k) le_rfl (hc k))
    (by simpa only [hImg] using U_lf)
    (by simpa only [hImg] using U_pw)
    (fun k => by rw [hImg k]; exact small k)

/-- **Direct excision constructor for ANY smooth collar `E k` with a general monotone profile `φ k`.** -/
def swarmW06C_excision_of_profile
    (c_col : κ → outerCollarAnnulus → M) (E : κ → Euc4 → M)
    (δ s₁ s₂ : κ → ℝ) (φ : κ → ℝ → ℝ) (Z : κ → Set Euc4)
    (hP : ∀ k, SwarmW06CProfile (δ k) (s₁ k) (s₂ k) (φ k))
    (hOpenE : ∀ k, IsOpenEmbedding (fun x : boostAnnulusOpen (δ k) => E k x.1))
    (hcE : ∀ k (p : outerCollarAnnulus), p ∈ outerCollarClosedHalf →
      c_col k p = E k (handleToEuc4 p.1))
    (hZ_eq : ∀ k (y : Euc4), y ∈ boostAnnulusOpen (δ k) → (E k y ∈ A ↔ y ∈ Z k))
    (hZ_prof : ∀ k (x : boostAnnulusOpen (δ k)),
      let q := boostAnnulusToCube (hP k).δ_le x
      x.1 ∈ Z k ↔
        (q.1.2 0 = 0 ∧ q.1.1.1 1 < s₂ k ∧ q.1.2 1 = φ k (q.1.1.1 1)) ∨
        (q.1.2 2 = 0 ∧ -q.1.1.1 1 < s₂ k ∧ q.1.2 1 = φ k (-q.1.1.1 1)))
    (U_lf : LocallyFinite (fun k => E k '' boostAnnulusOpen (δ k)))
    (U_pw : Pairwise (Disjoint on fun k => E k '' boostAnnulusOpen (δ k)))
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (E k '' boostAnnulusOpen (δ k))) :
    P1ARelativeCollarExcision (fun k => c_col k '' outerCollarClosedHalf) r η_fill A :=
  swarmW06Excision_of_smoothCollar c_col E δ (fun _ => 4) Z
    (fun k => (hP k).δ_pos) (fun k => (hP k).δ_le) (fun _ => le_rfl)
    hOpenE hcE hZ_eq
    (fun k => swarmW06C_smoothingHomeo_of_profile (hP k) le_rfl (Z k) (hZ_prof k))
    U_lf U_pw small

end ExcisionPlugIns

section PiecePlugIn

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_3 η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- **Literal `P1APreparedStage3Output_piece.excision` field** discharged directly via
`swarmW06PieceExcision_of_smoothCollar` and `swarmW06C_smoothingHomeo_smoothCollar`, given clean
parabola collar charts `Φ k` (Module 04B) whose smooth outer collar matches
`Φ k ∘ swarmW06CSmoothCollarEmb (r₀ k) (η k)`. -/
def swarmW06C_pieceExcision_of_cleanParabCharts (S : Stage3CleanDualOutput P δ_3)
    (Φ : S.κ → Euc4 → M) (r₀ η δ c_mod ρ_cl : S.κ → ℝ)
    (hr₀ : ∀ k, 0 < r₀ k) (hr₀' : ∀ k, r₀ k ≤ 1 / 4)
    (hη : ∀ k, 0 < η k) (hη' : ∀ k, η k ≤ r₀ k / 4)
    (hδ : ∀ k, 0 < δ k) (hδ' : ∀ k, δ k ≤ 1 / 4)
    (hc : ∀ k, 4 * r₀ k ≤ c_mod k) (hρ : ∀ k, 4 * r₀ k ≤ ρ_cl k)
    (hOpenΦ : ∀ k, IsOpenEmbedding (fun z : Metric.thickening (ρ_cl k) parabLensBdry4D => Φ k z.1))
    (hc_eq : ∀ k (p : outerCollarAnnulus),
      Φ k (swarmW06CSmoothCollarEmb (r₀ k) (η k) (handleToEuc4 p.1)) =
        (S.outerCollar k).collarMap p)
    (hClean : ∀ k z, z ∈ Metric.thickening (ρ_cl k) parabLensBdry4D →
      (Φ k z ∈ stage3WhitneyObstacle P S.F' ↔ z ∈ swarmW04BModelObstacle (c_mod k)))
    (U_lf : LocallyFinite (fun k =>
      Φ k '' (swarmW06CSmoothCollarEmb (r₀ k) (η k) '' boostAnnulusOpen (δ k))))
    (U_pw : Pairwise (Disjoint on fun k =>
      Φ k '' (swarmW06CSmoothCollarEmb (r₀ k) (η k) '' boostAnnulusOpen (δ k))))
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Φ k '' (swarmW06CSmoothCollarEmb (r₀ k) (η k) '' boostAnnulusOpen (δ k)))) :
    P1ARelativeCollarExcision (fun k => (S.outerCollar k).collarMap '' outerCollarClosedHalf) r
      η_fill (stage3WhitneyObstacle P S.F') := by
  let E : S.κ → Euc4 → M := fun k x => Φ k (swarmW06CSmoothCollarEmb (r₀ k) (η k) x)
  have hImg : ∀ k, E k '' boostAnnulusOpen (δ k) =
      Φ k '' (swarmW06CSmoothCollarEmb (r₀ k) (η k) '' boostAnnulusOpen (δ k)) := fun k => by
    rw [Set.image_image]
  have hSubTh : ∀ k (x : boostAnnulusOpen (δ k)),
      swarmW06CSmoothCollarEmb (r₀ k) (η k) x.1 ∈ Metric.thickening (ρ_cl k) parabLensBdry4D :=
    fun k x => Metric.thickening_mono (hρ k) _
      (swarmW06C_smoothCollarEmb_subset_thickening (hr₀ k) (hr₀' k) (hη k) (hη' k) (hδ k) (hδ' k)
        ⟨x.1, x.2, rfl⟩)
  refine swarmW06PieceExcision_of_smoothCollar S E δ (fun _ => 4)
    (fun k => swarmW06CSmoothCollarEmb (r₀ k) (η k) ⁻¹' swarmW04BModelObstacle (c_mod k))
    hδ (fun k => (hδ' k).trans (by norm_num)) (fun _ => le_rfl)
    (fun k => (hOpenΦ k).comp (swarmW06C_isOpenEmbedding_codRestrict
      (swarmW06C_isOpenEmbedding_smoothCollarEmb (hr₀ k) (hr₀' k) (hη k) (hη' k)
        ((hδ' k).trans (by norm_num)))
      Metric.isOpen_thickening (hSubTh k)))
    hc_eq
    (fun k y hy => hClean k _ (hSubTh k ⟨y, hy⟩))
    (fun k => swarmW06C_smoothingHomeo_smoothCollar
      (hr₀ k) (hr₀' k) (hη k) (hη' k) (hδ k) (hδ' k) le_rfl (hc k))
    (by simpa only [hImg] using U_lf)
    (by simpa only [hImg] using U_pw)
    (fun k => by rw [hImg k]; exact small k)

end PiecePlugIn

#print axioms swarmW06CTentShift_inv
#print axioms swarmW06CS1Homeo
#print axioms swarmW06CCubeSmoothingHomeo
#print axioms swarmW06C_smoothingHomeo_of_profile
#print axioms swarmW06C_contDiffOn_smoothCollarEmb
#print axioms swarmW06C_bijective_fderiv_smoothCollarEmb
#print axioms swarmW06C_isOpenEmbedding_smoothCollarEmb
#print axioms swarmW06C_smoothCollarEmb_subset_thickening
#print axioms swarmW06C_parabCorner_mem_smoothBox
#print axioms swarmW06C_mem_modelObstacle_iff_sheets
#print axioms swarmW06C_smoothProfile_valid
#print axioms swarmW06C_smoothingHomeo_smoothCollar
#print axioms swarmW06C_parabBox_to_smoothBox_homeo
#print axioms swarmW06C_excision_of_cleanParabCharts
#print axioms swarmW06C_excision_of_profile
#print axioms swarmW06C_pieceExcision_of_cleanParabCharts

end Poincare4DModern.Core
