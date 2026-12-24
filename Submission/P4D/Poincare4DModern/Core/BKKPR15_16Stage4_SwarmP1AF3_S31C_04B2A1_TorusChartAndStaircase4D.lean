import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B1_MerTubeV2InterfaceAndSeam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` — Module S31C_04B2A1: Torus Meridian Chart, Circle Isotopy & Smooth Staircase
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2A1_TorusChartAndStaircase4D`)

Self-contained geometric primitives for the Stage-1 torus half of `P₂` (`S31CSub25MeridianTubePieceV2`):

1. **Meridian-Tube Torus Chart (`s31cMerTubeChart4D`)**:
   Maps `(α, ψ, v) ∈ (-1/2, π) × (-1/2, 1/2) × B(0, 2) ⊂ Euc4` to
   `torusThickMap (s31cMerTubeTorusPt isB α ψ).1 (s31cMerTubeTorusPt isB α ψ).2 v`:
   globally `C^∞`, injective on `(-1/2, π) × (-1/2, 1/2) × B(0, 2)`, and bijective `fderiv` on `‖v‖ < 2`.
2. **Smooth Circle Isotopy (`s31cCircleIso`)**:
   Explicit 1-parameter family of `S¹` diffeomorphisms interpolating smoothly from `id` (`λ = 0`)
   to `θ ↦ rotAngle2D s_star (if isB then -s2bPinch2D θ else s2bPinch2D θ)` (`λ = 1`).
3. **Universal 3D-to-4D Meridian-Tube Lift (`s31c_merTube4D_of_3D`)**:
   Lifts ANY smooth embedded 3D tube `G : (t, w₀, w₁) ↦ (α, ψ, r)` (with bijective 3D `fderiv` and
   global injectivity) + smooth `λ : ℝ → [0, 1]` into a smooth embedded 4D meridian annulus
   `Φ(u, w) = s31cMerTubeChart4D isB (α, ψ, r • s31cCircleIso isB s_star (λ ‖u‖) (‖u‖⁻¹ • u))`!
4. **Smooth `C^∞` Integral Primitives, Monotone Staircase & Quarter-Circle Turn**:
   - `s31c_contDiff_integral`, `s31c_integral_smoothTransition_unit : ∫ u in (0:ℝ)..1, Real.smoothTransition u = 1/2`,
   - `s31c_smooth_staircase_2d`: alternating `-r` / `+α` smooth `C^∞` staircase with `α'(t) ≥ 0`,
     `r'(t) ≤ 0`, `α'(t) - r'(t) = 1` identically, hitting every vertex exactly!
   - `s31c_quarter_turn_3d`: smooth `C^∞` 90° turn from `+α` to `+r` with exact polar-injective
     tubular neighborhood!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Meridian-Tube Stage-1 Torus Chart `s31cMerTubeChart4D` -/

section MerTubeTorusChart

/-- Meridian-tube torus chart `(α, ψ, v₀, v₁) ↦ torusThickMap (Θ(α, ψ), Φ(α, ψ), v)`. -/
def s31cMerTubeChart4D (isB : Bool) (z : Euc4) : Euc4 :=
  torusThickMap
    (s31cMerTubeTorusPt isB (z 0) (z 1)).1
    (s31cMerTubeTorusPt isB (z 0) (z 1)).2
    (euc4SndCLM z)

lemma s31cMerTubeChart4D_apply (isB : Bool) (α ψ : ℝ) (v : Euc 2) :
    s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) =
      torusThickMap (s31cMerTubeTorusPt isB α ψ).1 (s31cMerTubeTorusPt isB α ψ).2 v := by
  unfold s31cMerTubeChart4D
  have h0 : (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) 0 = α := by simp [euc2ProdToEuc4]
  have h1 : (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) 1 = ψ := by simp [euc2ProdToEuc4]
  have h2 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) = v := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))).2 = v
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [h0, h1, h2]

lemma s31c_contDiff_rotAngle2D_base :
    ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
  have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => Real.cos t | ⟨1, _⟩ => Real.sin t) := by
    funext t; rw [rotAngle2D_torusBaseE0]; ext i; fin_cases i <;> simp
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

lemma s31cMerTubeChart4D_contDiff (isB : Bool) : ContDiff ℝ ∞ (s31cMerTubeChart4D isB) := by
  have hz0 : ContDiff ℝ ∞ (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have hz1 : ContDiff ℝ ∞ (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have hz2 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4SndCLM z) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff
  have hz3 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4SndCLM z) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff
  have hA : ContDiff ℝ ∞ (fun z : Euc4 => rotAngle2D (z 0) torusAntiE0) :=
    s2b_contDiff_rotAngle2D_anti.comp hz0
  have hB : ContDiff ℝ ∞ (fun z : Euc4 => rotAngle2D (z 1) torusBaseE0) :=
    s31c_contDiff_rotAngle2D_base.comp hz1
  have hr0 : ContDiff ℝ ∞ (fun z : Euc4 => 1 + (1 / 4 : ℝ) * (euc4SndCLM z) 0) :=
    contDiff_const.add (contDiff_const.mul hz2)
  have hr1 : ContDiff ℝ ∞ (fun z : Euc4 => 1 + (1 / 4 : ℝ) * (euc4SndCLM z) 1) :=
    contDiff_const.add (contDiff_const.mul hz3)
  cases isB
  · change ContDiff ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4
      ((1 + (1 / 4 : ℝ) * (euc4SndCLM z) 0) • rotAngle2D (z 0) torusAntiE0,
       (1 + (1 / 4 : ℝ) * (euc4SndCLM z) 1) • rotAngle2D (z 1) torusBaseE0))
    exact euc2ProdToEuc4CLM.contDiff.comp ((hr0.smul hA).prodMk (hr1.smul hB))
  · change ContDiff ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4
      ((1 + (1 / 4 : ℝ) * (euc4SndCLM z) 0) • rotAngle2D (z 1) torusBaseE0,
       (1 + (1 / 4 : ℝ) * (euc4SndCLM z) 1) • rotAngle2D (z 0) torusAntiE0))
    exact euc2ProdToEuc4CLM.contDiff.comp ((hr0.smul hB).prodMk (hr1.smul hA))

lemma s31c_angle_eq_of_cos_sin_lt_two_pi {a b : ℝ}
    (hc : Real.cos a = Real.cos b) (hs : Real.sin a = Real.sin b)
    (hdiff : |a - b| < 2 * Real.pi) : a = b := by
  have hcos1 : Real.cos (a - b) = Real.cos 0 := by
    rw [Real.cos_zero, Real.cos_sub, ← hc, ← hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.mp hcos1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hab : ∃ m : ℤ, a - b = m * (2 * Real.pi) := by
    rcases hk with h | h
    · exact ⟨-k, by push_cast; linarith⟩
    · exact ⟨k, by linarith⟩
  obtain ⟨m, hm⟩ := hab
  have hm0 : |(m : ℝ)| < 1 := by
    rw [hm, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hdiff
    have h2pi : 0 < 2 * Real.pi := by positivity
    nlinarith
  have hm_int : m = 0 := by
    have hlt : |m| < (1 : ℤ) := by exact_mod_cast hm0
    exact Int.abs_lt_one_iff.mp hlt
  rw [hm_int] at hm; simp at hm; linarith

lemma s31cMerTubeChart4D_injOn (isB : Bool) :
    Set.InjOn (s31cMerTubeChart4D isB)
      {z : Euc4 | -(1 / 2 : ℝ) < z 0 ∧ z 0 < Real.pi ∧ |z 1| < 1 / 2 ∧ ‖euc4SndCLM z‖ < 2} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hv_lt : ∀ z : Euc4, ‖euc4SndCLM z‖ < 2 → |(euc4SndCLM z) 0| < 2 ∧ |(euc4SndCLM z) 1| < 2 := fun z hz =>
    ⟨lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4SndCLM z) (0 : Fin 2)) hz,
     lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4SndCLM z) (1 : Fin 2)) hz⟩
  have h1n : ‖(s31cMerTubeTorusPt isB (z₁ 0) (z₁ 1)).1‖ = 1 ∧
      ‖(s31cMerTubeTorusPt isB (z₁ 0) (z₁ 1)).2‖ = 1 := by
    cases isB <;> simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
  have h2n : ‖(s31cMerTubeTorusPt isB (z₂ 0) (z₂ 1)).1‖ = 1 ∧
      ‖(s31cMerTubeTorusPt isB (z₂ 0) (z₂ 1)).2‖ = 1 := by
    cases isB <;> simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
  obtain ⟨h1a, h1b, h1v, _⟩ := torusThickInv_leftInverse_open h1n.1 h1n.2 (hv_lt z₁ hz₁.2.2.2).1 (hv_lt z₁ hz₁.2.2.2).2
  obtain ⟨h2a, h2b, h2v, _⟩ := torusThickInv_leftInverse_open h2n.1 h2n.2 (hv_lt z₂ hz₂.2.2.2).1 (hv_lt z₂ hz₂.2.2.2).2
  have hθ : (s31cMerTubeTorusPt isB (z₁ 0) (z₁ 1)).1 = (s31cMerTubeTorusPt isB (z₂ 0) (z₂ 1)).1 := by
    rw [← h1a, ← h2a]; exact congrArg torusThickInvTheta hEq
  have hφ : (s31cMerTubeTorusPt isB (z₁ 0) (z₁ 1)).2 = (s31cMerTubeTorusPt isB (z₂ 0) (z₂ 1)).2 := by
    rw [← h1b, ← h2b]; exact congrArg torusThickInvPhi hEq
  have hv : euc4SndCLM z₁ = euc4SndCLM z₂ := by
    rw [← h1v, ← h2v]; exact congrArg torusThickInvV hEq
  have hRotA : rotAngle2D (z₁ 0) torusAntiE0 = rotAngle2D (z₂ 0) torusAntiE0 := by
    cases isB <;> simp only [s31cMerTubeTorusPt, ↓reduceIte, Bool.false_eq_true] at hθ hφ
    · exact hθ
    · exact hφ
  have hRotB : rotAngle2D (z₁ 1) torusBaseE0 = rotAngle2D (z₂ 1) torusBaseE0 := by
    cases isB <;> simp only [s31cMerTubeTorusPt, ↓reduceIte, Bool.false_eq_true] at hθ hφ
    · exact hφ
    · exact hθ
  have hz0_eq : z₁ 0 = z₂ 0 := by
    have hc : Real.cos (z₁ 0) = Real.cos (z₂ 0) := by
      have := congrArg (fun v : Euc 2 => v 0) hRotA
      simp [rotAngle2D_torusAntiE0] at this; exact this
    have hs : Real.sin (z₁ 0) = Real.sin (z₂ 0) := by
      have := congrArg (fun v : Euc 2 => v 1) hRotA
      simp [rotAngle2D_torusAntiE0] at this; exact this
    refine s31c_angle_eq_of_cos_sin_lt_two_pi hc hs ?_
    rw [abs_lt]; constructor <;> linarith [hz₁.1, hz₁.2.1, hz₂.1, hz₂.2.1, Real.pi_gt_three]
  have hz1_eq : z₁ 1 = z₂ 1 := by
    have hc : Real.cos (z₁ 1) = Real.cos (z₂ 1) := by
      have := congrArg (fun v : Euc 2 => v 0) hRotB
      simp [rotAngle2D_torusBaseE0] at this; exact this
    have hs : Real.sin (z₁ 1) = Real.sin (z₂ 1) := by
      have := congrArg (fun v : Euc 2 => v 1) hRotB
      simp [rotAngle2D_torusBaseE0] at this; exact this
    refine s31c_angle_eq_of_cos_sin_lt_two_pi hc hs ?_
    have h1 := abs_lt.mp hz₁.2.2.1; have h2 := abs_lt.mp hz₂.2.2.1
    rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three]
  ext i; fin_cases i
  · exact hz0_eq
  · exact hz1_eq
  · simpa [euc4SndCLM, euc4ToEuc2Prod, mkEuc2] using congrArg (fun v : Euc 2 => v 0) hv
  · simpa [euc4SndCLM, euc4ToEuc2Prod, mkEuc2] using congrArg (fun v : Euc 2 => v 1) hv

/-- Helper: polar derivative of `(r, α) ↦ (1 + (1/4) r) • (c • cos α, c • sin α)` is injective for `|r| < 2`, `c ≠ 0`. -/
private lemma s31c_polar2_deriv_inj {r α c dr dα : ℝ} (hr : 0 < 1 + (1 / 4 : ℝ) * r) (hc : c ≠ 0)
    (h0 : ((1 / 4 : ℝ) * dr) * (c * Real.cos α) + (1 + (1 / 4 : ℝ) * r) * (-(c * Real.sin α) * dα) = 0)
    (h1 : ((1 / 4 : ℝ) * dr) * (c * Real.sin α) + (1 + (1 / 4 : ℝ) * r) * ((c * Real.cos α) * dα) = 0) :
    dr = 0 ∧ dα = 0 := by
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hrad : c * ((1 / 4 : ℝ) * dr) = 0 := by
    have hcomb : Real.cos α * (((1 / 4 : ℝ) * dr) * (c * Real.cos α) + (1 + (1 / 4 : ℝ) * r) * (-(c * Real.sin α) * dα)) +
        Real.sin α * (((1 / 4 : ℝ) * dr) * (c * Real.sin α) + (1 + (1 / 4 : ℝ) * r) * ((c * Real.cos α) * dα)) = 0 := by
      rw [h0, h1]; ring
    linear_combination hcomb - c * ((1 / 4 : ℝ) * dr) * hcs
  have htan : c * ((1 + (1 / 4 : ℝ) * r) * dα) = 0 := by
    have hcomb : (-Real.sin α) * (((1 / 4 : ℝ) * dr) * (c * Real.cos α) + (1 + (1 / 4 : ℝ) * r) * (-(c * Real.sin α) * dα)) +
        Real.cos α * (((1 / 4 : ℝ) * dr) * (c * Real.sin α) + (1 + (1 / 4 : ℝ) * r) * ((c * Real.cos α) * dα)) = 0 := by
      rw [h0, h1]; ring
    linear_combination hcomb - c * ((1 + (1 / 4 : ℝ) * r) * dα) * hcs
  have hdr : dr = 0 := by
    rcases mul_eq_zero.mp hrad with h | h
    · exact absurd h hc
    · linarith
  have hdα : dα = 0 := by
    rcases mul_eq_zero.mp htan with h | h
    · exact absurd h hc
    · rcases mul_eq_zero.mp h with h' | h'
      · linarith
      · exact h'
  exact ⟨hdr, hdα⟩

private lemma s31c_hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 :=
  (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).congr_deriv (one_smul ℝ v)

private lemma s31c_hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v : E} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have h1 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact h1.comp_hasDerivAt 0 (s31c_hasDerivAt_line x v)

private lemma s31c_hasDerivAt_proj {n : ℕ} {γ : ℝ → Euc n} {v : Euc n} {t : ℝ}
    (hγ : HasDerivAt γ v t) (i : Fin n) :
    HasDerivAt (fun s : ℝ => (γ s) i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ

private lemma s31c_hasDerivAt_affine (a b : ℝ) :
    HasDerivAt (fun t : ℝ => a + t * b) b 0 :=
  (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).congr_deriv (one_mul b)

lemma s31cMerTubeChart4D_bij_fderiv (isB : Bool) {z : Euc4} (hz : ‖euc4SndCLM z‖ < 2) :
    Function.Bijective (fderiv ℝ (s31cMerTubeChart4D isB) z) := by
  suffices hinj : Function.Injective (fderiv ℝ (s31cMerTubeChart4D isB) z) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hv0 : |(euc4SndCLM z) 0| < 2 :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4SndCLM z) (0 : Fin 2)) hz
  have hv1 : |(euc4SndCLM z) 1| < 2 :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4SndCLM z) (1 : Fin 2)) hz
  have hr0 : 0 < 1 + (1 / 4 : ℝ) * (euc4SndCLM z) 0 := by linarith [(abs_lt.mp hv0).1]
  have hr1 : 0 < 1 + (1 / 4 : ℝ) * (euc4SndCLM z) 1 := by linarith [(abs_lt.mp hv1).1]
  have hdiff : DifferentiableAt ℝ (s31cMerTubeChart4D isB) z :=
    (s31cMerTubeChart4D_contDiff isB).differentiable (by simp) z
  rw [injective_iff_map_eq_zero]
  intro w hw
  -- Compute directional derivative `d/dt|_{t=0} s31cMerTubeChart4D isB (z + t • w) = 0`:
  have hγ : HasDerivAt (fun t : ℝ => s31cMerTubeChart4D isB (z + t • w)) 0 0 :=
    hw ▸ s31c_hasDerivAt_comp_line hdiff
  have hcoord : ∀ i : Fin 4, HasDerivAt (fun t : ℝ => (s31cMerTubeChart4D isB (z + t • w)) i) 0 0 := fun i =>
    s31c_hasDerivAt_proj hγ i
  have hadd : ∀ (t : ℝ) (i : Fin 4), (z + t • w) i = z i + t * w i := fun t i => by simp
  have hsnd0 : ∀ t : ℝ, (euc4SndCLM (z + t • w)) 0 = z 2 + t * w 2 := fun t => by
    simp [euc4SndCLM, euc4ToEuc2Prod, mkEuc2]
  have hsnd1 : ∀ t : ℝ, (euc4SndCLM (z + t • w)) 1 = z 3 + t * w 3 := fun t => by
    simp [euc4SndCLM, euc4ToEuc2Prod, mkEuc2]
  have hz2_eq : (euc4SndCLM z) 0 = z 2 := by simp [euc4SndCLM, euc4ToEuc2Prod, mkEuc2]
  have hz3_eq : (euc4SndCLM z) 1 = z 3 := by simp [euc4SndCLM, euc4ToEuc2Prod, mkEuc2]
  have hrad_d : ∀ (a b : ℝ), HasDerivAt (fun t : ℝ => 1 + (1 / 4 : ℝ) * (a + t * b)) ((1 / 4 : ℝ) * b) 0 :=
    fun a b => ((s31c_hasDerivAt_affine a b).const_mul (1 / 4 : ℝ)).const_add 1
  have hcos_d : ∀ (a b : ℝ), HasDerivAt (fun t : ℝ => Real.cos (a + t * b)) (-Real.sin a * b) 0 :=
    fun a b => ((s31c_hasDerivAt_affine a b).cos).congr_deriv (by simp)
  have hsin_d : ∀ (a b : ℝ), HasDerivAt (fun t : ℝ => Real.sin (a + t * b)) (Real.cos a * b) 0 :=
    fun a b => ((s31c_hasDerivAt_affine a b).sin).congr_deriv (by simp)
  cases isB
  · -- Case `isB = false`: coord 0,1 = `(1 + z2/4) * (-cos z0, -sin z0)`, coord 2,3 = `(1 + z3/4) * (cos z1, sin z1)`
    have hc0 : HasDerivAt (fun t : ℝ => (1 + (1 / 4 : ℝ) * (z 2 + t * w 2)) * (-Real.cos (z 0 + t * w 0))) 0 0 := by
      refine (hcoord 0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only [s31cMerTubeChart4D, s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte, torusThickMap,
        euc2ProdToEuc4, mkEuc4, rotAngle2D_torusAntiE0, PiLp.smul_apply, smul_eq_mul, hsnd0, hadd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hc1 : HasDerivAt (fun t : ℝ => (1 + (1 / 4 : ℝ) * (z 2 + t * w 2)) * (-Real.sin (z 0 + t * w 0))) 0 0 := by
      refine (hcoord 1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only [s31cMerTubeChart4D, s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte, torusThickMap,
        euc2ProdToEuc4, mkEuc4, rotAngle2D_torusAntiE0, PiLp.smul_apply, smul_eq_mul, hsnd0, hadd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hc2 : HasDerivAt (fun t : ℝ => (1 + (1 / 4 : ℝ) * (z 3 + t * w 3)) * Real.cos (z 1 + t * w 1)) 0 0 := by
      refine (hcoord 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only [s31cMerTubeChart4D, s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte, torusThickMap,
        euc2ProdToEuc4, mkEuc4, rotAngle2D_torusBaseE0, PiLp.smul_apply, smul_eq_mul, hsnd1, hadd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
        Matrix.head_cons, Matrix.tail_cons]
    have hc3 : HasDerivAt (fun t : ℝ => (1 + (1 / 4 : ℝ) * (z 3 + t * w 3)) * Real.sin (z 1 + t * w 1)) 0 0 := by
      refine (hcoord 3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only [s31cMerTubeChart4D, s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte, torusThickMap,
        euc2ProdToEuc4, mkEuc4, rotAngle2D_torusBaseE0, PiLp.smul_apply, smul_eq_mul, hsnd1, hadd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.cons_val_fin_one,
        Matrix.head_cons, Matrix.tail_cons]
    have hd0 := ((hrad_d (z 2) (w 2)).mul (hcos_d (z 0) (w 0)).neg).unique hc0
    have hd1 := ((hrad_d (z 2) (w 2)).mul (hsin_d (z 0) (w 0)).neg).unique hc1
    have hd2 := ((hrad_d (z 3) (w 3)).mul (hcos_d (z 1) (w 1))).unique hc2
    have hd3 := ((hrad_d (z 3) (w 3)).mul (hsin_d (z 1) (w 1))).unique hc3
    simp only [Pi.neg_apply, zero_mul, add_zero] at hd0 hd1 hd2 hd3
    have ⟨hw2, hw0⟩ := s31c_polar2_deriv_inj (r := z 2) (α := z 0) (c := -1) (dr := w 2) (dα := w 0)
      (hz2_eq ▸ hr0) (by norm_num) (by linarith) (by linarith)
    have ⟨hw3, hw1⟩ := s31c_polar2_deriv_inj (r := z 3) (α := z 1) (c := 1) (dr := w 3) (dα := w 1)
      (hz3_eq ▸ hr1) (by norm_num) (by linarith) (by linarith)
    ext i; fin_cases i <;> simp [hw0, hw1, hw2, hw3]
  · -- Case `isB = true`: coord 0,1 = `(1 + z2/4) * (cos z1, sin z1)`, coord 2,3 = `(1 + z3/4) * (-cos z0, -sin z0)`
    have hc0 : HasDerivAt (fun t : ℝ => (1 + (1 / 4 : ℝ) * (z 2 + t * w 2)) * Real.cos (z 1 + t * w 1)) 0 0 := by
      refine (hcoord 0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only [s31cMerTubeChart4D, s31cMerTubeTorusPt, ↓reduceIte, torusThickMap,
        euc2ProdToEuc4, mkEuc4, rotAngle2D_torusBaseE0, PiLp.smul_apply, smul_eq_mul, hsnd0, hadd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hc1 : HasDerivAt (fun t : ℝ => (1 + (1 / 4 : ℝ) * (z 2 + t * w 2)) * Real.sin (z 1 + t * w 1)) 0 0 := by
      refine (hcoord 1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only [s31cMerTubeChart4D, s31cMerTubeTorusPt, ↓reduceIte, torusThickMap,
        euc2ProdToEuc4, mkEuc4, rotAngle2D_torusBaseE0, PiLp.smul_apply, smul_eq_mul, hsnd0, hadd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hc2 : HasDerivAt (fun t : ℝ => (1 + (1 / 4 : ℝ) * (z 3 + t * w 3)) * (-Real.cos (z 0 + t * w 0))) 0 0 := by
      refine (hcoord 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only [s31cMerTubeChart4D, s31cMerTubeTorusPt, ↓reduceIte, torusThickMap,
        euc2ProdToEuc4, mkEuc4, rotAngle2D_torusAntiE0, PiLp.smul_apply, smul_eq_mul, hsnd1, hadd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
        Matrix.head_cons, Matrix.tail_cons]
    have hc3 : HasDerivAt (fun t : ℝ => (1 + (1 / 4 : ℝ) * (z 3 + t * w 3)) * (-Real.sin (z 0 + t * w 0))) 0 0 := by
      refine (hcoord 3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only [s31cMerTubeChart4D, s31cMerTubeTorusPt, ↓reduceIte, torusThickMap,
        euc2ProdToEuc4, mkEuc4, rotAngle2D_torusAntiE0, PiLp.smul_apply, smul_eq_mul, hsnd1, hadd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.cons_val_fin_one,
        Matrix.head_cons, Matrix.tail_cons]
    have hd0 := ((hrad_d (z 2) (w 2)).mul (hcos_d (z 1) (w 1))).unique hc0
    have hd1 := ((hrad_d (z 2) (w 2)).mul (hsin_d (z 1) (w 1))).unique hc1
    have hd2 := ((hrad_d (z 3) (w 3)).mul (hcos_d (z 0) (w 0)).neg).unique hc2
    have hd3 := ((hrad_d (z 3) (w 3)).mul (hsin_d (z 0) (w 0)).neg).unique hc3
    simp only [Pi.neg_apply, zero_mul, add_zero] at hd0 hd1 hd2 hd3
    have ⟨hw2, hw1⟩ := s31c_polar2_deriv_inj (r := z 2) (α := z 1) (c := 1) (dr := w 2) (dα := w 1)
      (hz2_eq ▸ hr0) (by norm_num) (by linarith) (by linarith)
    have ⟨hw3, hw0⟩ := s31c_polar2_deriv_inj (r := z 3) (α := z 0) (c := -1) (dr := w 3) (dα := w 0)
      (hz3_eq ▸ hr1) (by norm_num) (by linarith) (by linarith)
    ext i; fin_cases i <;> simp [hw0, hw1, hw2, hw3]

end MerTubeTorusChart

/-! ## Section 2: Smooth `S¹` Isotopy `s31cCircleIso` & Universal 3D-to-4D Meridian-Tube Lift -/

section CircleIsoAndLift

/-- Smooth 1-parameter `S¹` diffeomorphism isotopy (`λ ∈ [0, 1]`) from `id` (`λ = 0`) to
`θ ↦ rotAngle2D s_star (if isB then -s2bPinch2D θ else s2bPinch2D θ)` (`λ = 1`). -/
def s31cCircleIso (isB : Bool) (s_star lam : ℝ) (θ : Euc 2) : Euc 2 :=
  rotAngle2D (lam * (s_star + if isB then Real.pi else 0) + lam * ((1 / 2 : ℝ) * (θ 1 / ‖θ‖))) θ

lemma s31cCircleIso_zero (isB : Bool) (s_star : ℝ) (θ : Euc 2) :
    s31cCircleIso isB s_star 0 θ = θ := by
  unfold s31cCircleIso
  simp [rotAngle2D_zero]

lemma s31cCircleIso_one (isB : Bool) (s_star : ℝ) (θ : Euc 2) :
    s31cCircleIso isB s_star 1 θ =
      rotAngle2D s_star (if isB then -s2bPinch2D θ else s2bPinch2D θ) := by
  unfold s31cCircleIso s2bPinch2D
  cases isB
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, one_mul]
    ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring
  · simp only [↓reduceIte, one_mul]
    ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi] <;> ring

lemma s31cCircleIso_norm (isB : Bool) (s_star lam : ℝ) (θ : Euc 2) :
    ‖s31cCircleIso isB s_star lam θ‖ = ‖θ‖ :=
  norm_rotAngle2D _ θ

lemma s31cCircleIso_rotAngle2D_base (isB : Bool) (s_star lam α : ℝ) :
    s31cCircleIso isB s_star lam (rotAngle2D α torusBaseE0) =
      rotAngle2D (α + lam * (s_star + if isB then Real.pi else 0) + (lam / 2) * Real.sin α) torusBaseE0 := by
  unfold s31cCircleIso
  have hn : ‖rotAngle2D α torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have h1 : (rotAngle2D α torusBaseE0) 1 = Real.sin α := by simp [rotAngle2D, torusBaseE0]
  rw [hn, div_one, h1, show lam * ((1 / 2 : ℝ) * Real.sin α) = (lam / 2) * Real.sin α by ring]
  ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, Real.cos_add, Real.sin_add] <;> ring

lemma s31cCircleIso_contDiffOn (isB : Bool) (s_star : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc 2 => s31cCircleIso isB s_star p.1 p.2) {p : ℝ × Euc 2 | p.2 ≠ 0} := by
  have hnorm : ContDiffOn ℝ ∞ (fun p : ℝ × Euc 2 => ‖p.2‖) {p : ℝ × Euc 2 | p.2 ≠ 0} := fun p hp =>
    ((contDiffAt_norm ℝ hp).comp p contDiff_snd.contDiffAt).contDiffWithinAt
  have hθ : ContDiffOn ℝ ∞ (fun p : ℝ × Euc 2 =>
      p.1 * (s_star + if isB then Real.pi else 0) + p.1 * ((1 / 2 : ℝ) * (p.2 1 / ‖p.2‖)))
      {p : ℝ × Euc 2 | p.2 ≠ 0} :=
    (contDiff_fst.contDiffOn.mul contDiffOn_const).add
      (contDiff_fst.contDiffOn.mul (contDiffOn_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd).contDiffOn.div hnorm
          fun p hp => norm_ne_zero_iff.mpr hp)))
  have hc := Real.contDiff_cos.comp_contDiffOn hθ
  have hs := Real.contDiff_sin.comp_contDiffOn hθ
  have hp0 : ContDiffOn ℝ ∞ (fun p : ℝ × Euc 2 => p.2 0) {p : ℝ × Euc 2 | p.2 ≠ 0} :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).contDiffOn
  have hp1 : ContDiffOn ℝ ∞ (fun p : ℝ × Euc 2 => p.2 1) {p : ℝ × Euc 2 | p.2 ≠ 0} :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd).contDiffOn
  have hEq : (fun p : ℝ × Euc 2 => s31cCircleIso isB s_star p.1 p.2) = fun p =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => Real.cos (p.1 * (s_star + if isB then Real.pi else 0) + p.1 * ((1 / 2 : ℝ) * (p.2 1 / ‖p.2‖))) * p.2 0 -
            Real.sin (p.1 * (s_star + if isB then Real.pi else 0) + p.1 * ((1 / 2 : ℝ) * (p.2 1 / ‖p.2‖))) * p.2 1
        | ⟨1, _⟩ => Real.sin (p.1 * (s_star + if isB then Real.pi else 0) + p.1 * ((1 / 2 : ℝ) * (p.2 1 / ‖p.2‖))) * p.2 0 +
            Real.cos (p.1 * (s_star + if isB then Real.pi else 0) + p.1 * ((1 / 2 : ℝ) * (p.2 1 / ‖p.2‖))) * p.2 1) := by
    funext p; ext i; fin_cases i <;> simp [s31cCircleIso, rotAngle2D]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
  fin_cases i
  · exact (hc.mul hp0).sub (hs.mul hp1)
  · exact (hs.mul hp0).add (hc.mul hp1)

lemma s31c_exists_angle_of_unit {u : Euc 2} (hu : ‖u‖ = 1) :
    ∃ α : ℝ, u = rotAngle2D α torusBaseE0 := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at this
    simpa [Real.norm_eq_abs] using this.symm
  have hu0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u (0 : Fin 2)).trans_eq hu
  let c := Real.arccos (u 0)
  have hcos : Real.cos c = u 0 := Real.cos_arccos (abs_le.mp hu0).1 (abs_le.mp hu0).2
  have hsin_sq : Real.sin c ^ 2 = u 1 ^ 2 := by
    have := Real.cos_sq_add_sin_sq c; rw [hcos] at this; linarith
  have hsin_nn : 0 ≤ Real.sin c :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  rcases le_total 0 (u 1) with h1 | h1
  · refine ⟨c, ?_⟩
    have hsin : Real.sin c = u 1 := by nlinarith
    ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, hcos, hsin]
  · refine ⟨-c, ?_⟩
    have hsin : Real.sin c = -u 1 := by nlinarith
    ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, Real.cos_neg, Real.sin_neg, hcos, hsin]

lemma s31cCircleIso_angle_strictMono {c lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    StrictMono (fun α : ℝ => α + c + (lam / 2) * Real.sin α) := by
  refine strictMono_of_deriv_pos fun α => ?_
  have hd : HasDerivAt (fun x : ℝ => x + c + (lam / 2) * Real.sin x) (1 + (lam / 2) * Real.cos α) α :=
    ((hasDerivAt_id α).add_const c).add ((Real.hasDerivAt_sin α).const_mul (lam / 2))
  rw [hd.deriv]
  nlinarith [Real.neg_one_le_cos α, Real.cos_le_one α]

lemma s31cCircleIso_injOn_sphere (isB : Bool) (s_star : ℝ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Set.InjOn (s31cCircleIso isB s_star lam) {θ : Euc 2 | ‖θ‖ = 1} := by
  intro u₁ hu₁ u₂ hu₂ hEq
  obtain ⟨α₁, rfl⟩ := s31c_exists_angle_of_unit hu₁
  obtain ⟨α₂, rfl⟩ := s31c_exists_angle_of_unit hu₂
  rw [s31cCircleIso_rotAngle2D_base, s31cCircleIso_rotAngle2D_base] at hEq
  let f : ℝ → ℝ := fun α => α + lam * (s_star + if isB then Real.pi else 0) + (lam / 2) * Real.sin α
  have hc : Real.cos (f α₁) = Real.cos (f α₂) := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 0) hEq
  have hs : Real.sin (f α₁) = Real.sin (f α₂) := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 1) hEq
  have hcos1 : Real.cos (f α₁ - f α₂) = Real.cos 0 := by
    rw [Real.cos_zero, Real.cos_sub, ← hc, ← hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.mp hcos1
  obtain ⟨m, hm⟩ : ∃ m : ℤ, f α₁ - f α₂ = m * (2 * Real.pi) := by
    rcases hk with h | h
    · exact ⟨-k, by push_cast; linarith⟩
    · exact ⟨k, by linarith⟩
  have hfeq : f α₁ = f (α₂ + m * (2 * Real.pi)) := by
    dsimp only [f] at hm ⊢; rw [Real.sin_add_int_mul_two_pi]; linarith
  have hαeq : α₁ = α₂ + m * (2 * Real.pi) := (s31cCircleIso_angle_strictMono h0 h1).injective hfeq
  rw [hαeq]
  ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

set_option maxHeartbeats 800000 in
/-- **Universal 3D-Tube-to-4D-Meridian-Tube Lift (`s31c_merTube4D_of_3D`)**:
Given a smooth 3D tube `G : Euc 3 → Euc 3` (`(t, w₀, w₁) ↦ (α, ψ, r)`) on an open neighborhood `U_3`
of `[a, b] × ClosedD2` (`0 < a ≤ b`) with bijective 3D `fderiv`, global injectivity on `[a, b] × ClosedD2`,
and values in `(-1/2, π) × (-1/2, 1/2) × (1/2, 2)`, together with a smooth circle-isotopy parameter
`lam : ℝ → ℝ` with `lam(t) ∈ [0, 1]`, produces a `C^∞` embedded 4D meridian annulus map
`Φ : Euc4 → Euc4` with bijective 4D `fderiv` on an open neighborhood `U_4` of `{a ≤ ‖u‖ ≤ b, ‖w‖ ≤ 1}`
and global injectivity on `{a ≤ ‖u‖ ≤ b, ‖w‖ ≤ 1}`! -/
theorem s31c_merTube4D_of_3D
    (isB : Bool) (s_star : ℝ) {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    {U_3 : Set (Euc 3)} {G : Euc 3 → Euc 3}
    (hU3_open : IsOpen U_3)
    (hU3_sub : {p : Euc 3 | a ≤ p 0 ∧ p 0 ≤ b ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3)
    (hG_cd : ContDiffOn ℝ ∞ G U_3)
    (hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p))
    (hG_inj : Set.InjOn G {p : Euc 3 | a ≤ p 0 ∧ p 0 ≤ b ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1})
    (hG_box : ∀ p ∈ U_3, -(1 / 2 : ℝ) < (G p) 0 ∧ (G p) 0 < Real.pi ∧
      |(G p) 1| < 1 / 2 ∧ 1 / 2 < (G p) 2 ∧ (G p) 2 < 2)
    {lam : ℝ → ℝ} (hlam_cd : ContDiff ℝ ∞ lam)
    (hlam_bd : ∀ t : ℝ, 0 ≤ lam t ∧ lam t ≤ 1) :
    let toP3 : Euc4 → Euc 3 := fun z =>
      WithLp.toLp 2 ![‖(euc4ToEuc2Prod z).1‖, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1]
    let Φ : Euc4 → Euc4 := fun z =>
      let u := (euc4ToEuc2Prod z).1
      let g := G (toP3 z)
      let θ := ‖u‖⁻¹ • u
      s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![g 0, g 1],
        (g 2) • s31cCircleIso isB s_star (lam ‖u‖) θ))
    let U_4 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ toP3 ⁻¹' U_3
    IsOpen U_4 ∧
    {z : Euc4 | a ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ b ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_4 ∧
    ContDiffOn ℝ ∞ Φ U_4 ∧
    (∀ z ∈ U_4, Function.Bijective (fderiv ℝ Φ z)) ∧
    Set.InjOn Φ {z : Euc4 | a ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ b ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
  intro toP3 Φ U_4
  have htoP3_cd : ContDiffOn ℝ ∞ toP3 {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := by
    have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
      fun z hz => ((contDiffAt_norm ℝ hz).comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
    have hw0 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 0) {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
    have hw1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact hnorm
    · exact hw0
    · exact hw1
  have hOpen_ne : IsOpen {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := isOpen_ne.preimage euc4FstCLM.continuous
  have hU4_open : IsOpen U_4 := htoP3_cd.continuousOn.isOpen_inter_preimage hOpen_ne hU3_open
  have htoP3_mem : ∀ z : Euc4, a ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ b →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → toP3 z ∈ {p : Euc 3 | a ≤ p 0 ∧ p 0 ≤ b ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := fun z h1 h2 h3 => by
    refine ⟨h1, h2, ?_⟩
    have hsq := EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod z).2
    rw [Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    have hle1 : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (euc4ToEuc2Prod z).2]
    change ((euc4ToEuc2Prod z).2 0) ^ 2 + ((euc4ToEuc2Prod z).2 1) ^ 2 ≤ 1
    linarith
  have hU4_sub : {z : Euc4 | a ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ b ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_4 := fun z hz =>
    ⟨norm_ne_zero_iff.mp (by linarith [ha, hz.1]), hU3_sub (htoP3_mem z hz.1 hz.2.1 hz.2.2)⟩
  -- Define inner coordinate map `Ψ : Euc4 → Euc4` so `Φ = s31cMerTubeChart4D isB ∘ Ψ`:
  let Ψ : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let g := G (toP3 z)
    euc2ProdToEuc4 (WithLp.toLp 2 ![g 0, g 1],
      (g 2) • s31cCircleIso isB s_star (lam ‖u‖) (‖u‖⁻¹ • u))
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ U_4 := by
    have hG_U4 : ContDiffOn ℝ ∞ (G ∘ toP3) U_4 :=
      hG_cd.comp (htoP3_cd.mono Set.inter_subset_left) (fun _ hz => hz.2)
    have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) U_4 := fun z hz =>
      ((contDiffAt_norm ℝ hz.1).comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
    have hθ : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) U_4 :=
      (hnorm.inv fun z hz => norm_ne_zero_iff.mpr hz.1).smul euc4FstCLM.contDiff.contDiffOn
    have hθ_ne : ∀ z ∈ U_4, (lam ‖(euc4ToEuc2Prod z).1‖, ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) ∈
        {p : ℝ × Euc 2 | p.2 ≠ 0} := fun z hz =>
      smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hz.1)) hz.1
    let f_iso : ℝ × Euc 2 → Euc 2 := fun p => s31cCircleIso isB s_star p.1 p.2
    have hiso : ContDiffOn ℝ ∞ (f_iso ∘ fun z : Euc4 =>
        (lam ‖(euc4ToEuc2Prod z).1‖, ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)) U_4 :=
      (s31cCircleIso_contDiffOn isB s_star).comp ((hlam_cd.comp_contDiffOn hnorm).prodMk hθ) hθ_ne
    have hg0 : ContDiffOn ℝ ∞ (fun z : Euc4 => (G (toP3 z)) 0) U_4 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hG_U4
    have hg1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (G (toP3 z)) 1) U_4 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn hG_U4
    have hg2 : ContDiffOn ℝ ∞ (fun z : Euc4 => (G (toP3 z)) 2) U_4 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hG_U4
    have hpair1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![(G (toP3 z)) 0, (G (toP3 z)) 1] : Euc 2)) U_4 :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => by
        fin_cases i; exact hg0; exact hg1)
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (hpair1.prodMk (hg2.smul hiso))
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U_4 := (s31cMerTubeChart4D_contDiff isB).comp_contDiffOn hΨ_cd
  -- Bijectivity of `fderiv ℝ Φ z` on `U_4`:
  have hΦ_bij : ∀ z ∈ U_4, Function.Bijective (fderiv ℝ Φ z) := fun z hz => by
    have hΨ_norm : ‖euc4SndCLM (Ψ z)‖ < 2 := by
      have hg := hG_box (toP3 z) hz.2
      have hθ1 : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1)]
      change ‖(euc4ToEuc2Prod (Ψ z)).2‖ < 2
      dsimp only [Ψ]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith [hg.2.2.2.1]),
        s31cCircleIso_norm, hθ1, mul_one]
      exact hg.2.2.2.2
    have hΨ_diff : DifferentiableAt ℝ Ψ z := (hΨ_cd.contDiffAt (hU4_open.mem_nhds hz)).differentiableAt (by simp)
    have hCh_diff : DifferentiableAt ℝ (s31cMerTubeChart4D isB) (Ψ z) :=
      (s31cMerTubeChart4D_contDiff isB).differentiable (by simp) (Ψ z)
    change Function.Bijective (fderiv ℝ (s31cMerTubeChart4D isB ∘ Ψ) z)
    rw [fderiv_comp z hCh_diff hΨ_diff]
    refine (s31cMerTubeChart4D_bij_fderiv isB hΨ_norm).comp ?_
    suffices hinj : Function.Injective (fderiv ℝ Ψ z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]
    intro v hv
    -- Directional derivative along `γ(t) = z + t • v` vanishes at `t = 0`:
    have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := s31c_hasDerivAt_line z v
    have hΨγ : HasDerivAt (fun t : ℝ => Ψ (z + t • v)) 0 0 :=
      hv ▸ s31c_hasDerivAt_comp_line hΨ_diff
    -- Extract `d(g 0) = 0, d(g 1) = 0, d(g 2) = 0`:
    have hG_diff : DifferentiableAt ℝ G (toP3 z) := (hG_cd.contDiffAt (hU3_open.mem_nhds hz.2)).differentiableAt (by simp)
    have hP_diff : DifferentiableAt ℝ toP3 z := (htoP3_cd.contDiffAt (hOpen_ne.mem_nhds hz.1)).differentiableAt (by simp)
    set dv3 : Euc 3 := fderiv ℝ toP3 z v
    have hPγ : HasDerivAt (fun t : ℝ => toP3 (z + t • v)) dv3 0 :=
      s31c_hasDerivAt_comp_line hP_diff
    have hGγ : HasDerivAt (fun t : ℝ => G (toP3 (z + t • v))) (fderiv ℝ G (toP3 z) dv3) 0 := by
      have hG0 : HasFDerivAt G (fderiv ℝ G (toP3 z)) (toP3 (z + (0 : ℝ) • v)) := by simpa using hG_diff.hasFDerivAt
      exact hG0.comp_hasDerivAt 0 hPγ
    have hd0 : (fderiv ℝ G (toP3 z) dv3) 0 = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (euc4FstCLM (Ψ (z + t • v))) 0) 0 0 :=
        s31c_hasDerivAt_proj (euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hΨγ) 0
      have h2 := s31c_hasDerivAt_proj hGγ 0
      have h1' : HasDerivAt (fun t : ℝ => (G (toP3 (z + t • v))) 0) 0 0 :=
        h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [Ψ, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4])
      exact h2.unique h1'
    have hd1 : (fderiv ℝ G (toP3 z) dv3) 1 = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (euc4FstCLM (Ψ (z + t • v))) 1) 0 0 :=
        s31c_hasDerivAt_proj (euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hΨγ) 1
      have h2 := s31c_hasDerivAt_proj hGγ 1
      have h1' : HasDerivAt (fun t : ℝ => (G (toP3 (z + t • v))) 1) 0 0 :=
        h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [Ψ, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4])
      exact h2.unique h1'
    have hd2 : (fderiv ℝ G (toP3 z) dv3) 2 = 0 := by
      -- Differentiate `‖(Ψ (z + t • v)).2‖^2 = ((G (toP3 (z + t • v))) 2)^2` at `t = 0`:
      have hSndγ : HasDerivAt (fun t : ℝ => euc4SndCLM (Ψ (z + t • v))) 0 0 :=
        (euc4SndCLM.hasFDerivAt.comp_hasDerivAt 0 hΨγ).congr_deriv (map_zero euc4SndCLM)
      have hsq1 : HasDerivAt (fun t : ℝ => inner ℝ (euc4SndCLM (Ψ (z + t • v))) (euc4SndCLM (Ψ (z + t • v)))) 0 0 :=
        (hSndγ.inner ℝ hSndγ).congr_deriv (by simp)
      have hsq2 : HasDerivAt (fun t : ℝ => ((G (toP3 (z + t • v))) 2) ^ 2)
          (2 * (G (toP3 z)) 2 * (fderiv ℝ G (toP3 z) dv3) 2) 0 := by
        have hg2 := s31c_hasDerivAt_proj hGγ 2
        exact (hg2.pow 2).congr_deriv (by simp)
      have hev_sq : (fun t : ℝ => inner ℝ (euc4SndCLM (Ψ (z + t • v))) (euc4SndCLM (Ψ (z + t • v)))) =ᶠ[𝓝 (0 : ℝ)]
          fun t => ((G (toP3 (z + t • v))) 2) ^ 2 := by
        have hopen0 : IsOpen ((fun t : ℝ => z + t • v) ⁻¹' U_4) :=
          hU4_open.preimage (continuous_const.add (continuous_id.smul continuous_const))
        filter_upwards [hopen0.mem_nhds (by simpa using hz)] with t ht
        rw [real_inner_self_eq_norm_sq]
        have hu_ne : (euc4ToEuc2Prod (z + t • v)).1 ≠ 0 := ht.1
        have hθ1 : ‖‖(euc4ToEuc2Prod (z + t • v)).1‖⁻¹ • (euc4ToEuc2Prod (z + t • v)).1‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
        change ‖(euc4ToEuc2Prod (Ψ (z + t • v))).2‖ ^ 2 = _
        dsimp only [Ψ]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, s31cCircleIso_norm, hθ1, mul_one, Real.norm_eq_abs, sq_abs]
      have hmul0 := hsq2.unique (hsq1.congr_of_eventuallyEq hev_sq.symm)
      have hg2_pos : 0 < (G (toP3 z)) 2 := by linarith [(hG_box (toP3 z) hz.2).2.2.2.1]
      nlinarith
    have hdv3_zero : dv3 = 0 := (injective_iff_map_eq_zero _).mp (hG_bij (toP3 z) hz.2).1 dv3 (by
      ext i; fin_cases i; exact hd0; exact hd1; exact hd2)
    -- Therefore `(v 2, v 3) = 0` and radial component `⟨u, v_1⟩ = 0`!
    have hv_snd : (euc4ToEuc2Prod v).2 = 0 := by
      have hw0 : dv3 1 = (euc4ToEuc2Prod v).2 0 := by
        have h1 := s31c_hasDerivAt_proj hPγ 1
        have h2 : HasDerivAt (fun t : ℝ => (euc4ToEuc2Prod (z + t • v)).2 0) ((euc4ToEuc2Prod v).2 0) 0 :=
          s31c_hasDerivAt_proj (euc4SndCLM.hasFDerivAt.comp_hasDerivAt 0 hline) 0
        exact h1.unique h2
      have hw1 : dv3 2 = (euc4ToEuc2Prod v).2 1 := by
        have h1 := s31c_hasDerivAt_proj hPγ 2
        have h2 : HasDerivAt (fun t : ℝ => (euc4ToEuc2Prod (z + t • v)).2 1) ((euc4ToEuc2Prod v).2 1) 0 :=
          s31c_hasDerivAt_proj (euc4SndCLM.hasFDerivAt.comp_hasDerivAt 0 hline) 1
        exact h1.unique h2
      rw [hdv3_zero] at hw0 hw1
      ext i; fin_cases i; exact hw0.symm; exact hw1.symm
    -- Now show `(euc4ToEuc2Prod v).1 = 0` using `dv3 0 = 0` (radial = 0) and `d(s31cCircleIso) = 0` (tangential = 0)!
    set u₀ : Euc 2 := (euc4ToEuc2Prod z).1
    set v₁ : Euc 2 := (euc4ToEuc2Prod v).1
    have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hz.1
    have hnorm_d : HasDerivAt (fun t : ℝ => ‖u₀ + t • v₁‖) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (toP3 (z + t • v)) 0) 0 0 :=
        (s31c_hasDerivAt_proj hPγ 0).congr_deriv (by simp [hdv3_zero])
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      have hfst : (euc4ToEuc2Prod (z + t • v)).1 = u₀ + t • v₁ := by
        ext i; fin_cases i <;> simp [u₀, v₁, euc4ToEuc2Prod, mkEuc2]
      simp [toP3, hfst]
    have hrad0 : inner ℝ u₀ v₁ = 0 := by
      have hsq : HasDerivAt (fun t : ℝ => ‖u₀ + t • v₁‖ ^ 2) 0 0 :=
        (hnorm_d.pow 2).congr_deriv (by simp)
      have hline1 : HasDerivAt (fun t : ℝ => u₀ + t • v₁) v₁ 0 := s31c_hasDerivAt_line u₀ v₁
      have hsq' : HasDerivAt (fun t : ℝ => inner ℝ (u₀ + t • v₁) (u₀ + t • v₁)) (2 * inner ℝ u₀ v₁) 0 := by
        have h := hline1.inner ℝ hline1
        refine h.congr_deriv ?_
        simp only [zero_smul, add_zero]
        rw [real_inner_comm v₁ u₀, two_mul]
      have hsq'' : HasDerivAt (fun t : ℝ => inner ℝ (u₀ + t • v₁) (u₀ + t • v₁)) 0 0 :=
        hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (real_inner_self_eq_norm_sq _))
      have := hsq'.unique hsq''; linarith
    -- Write `u₀ = ‖u₀‖ • rotAngle2D α₀ e₀`, so `v₁ = c_tan • (-sin α₀, cos α₀)`!
    set θ₀ : Euc 2 := ‖u₀‖⁻¹ • u₀
    have hθ₀_norm : ‖θ₀‖ = 1 := by
      dsimp only [θ₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₀_pos.le), inv_mul_cancel₀ hu₀_pos.ne']
    obtain ⟨α₀, hα₀⟩ := s31c_exists_angle_of_unit hθ₀_norm
    set e_tan : Euc 2 := WithLp.toLp 2 ![-Real.sin α₀, Real.cos α₀]
    set c_tan : ℝ := inner ℝ e_tan v₁
    have hv₁_eq : v₁ = c_tan • e_tan := by
      have hu₀_eq : u₀ = ‖u₀‖ • rotAngle2D α₀ torusBaseE0 := by
        rw [← hα₀]; dsimp only [θ₀]; rw [smul_smul, mul_inv_cancel₀ hu₀_pos.ne', one_smul]
      have hrad0' : Real.cos α₀ * v₁ 0 + Real.sin α₀ * v₁ 1 = 0 := by
        rw [hu₀_eq, inner_smul_left, RCLike.conj_to_real] at hrad0
        have h0 : inner ℝ (rotAngle2D α₀ torusBaseE0) v₁ = 0 := (mul_eq_zero.mp hrad0).resolve_left hu₀_pos.ne'
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h0
        simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
          mul_one, mul_zero, sub_zero, add_zero] at h0
        linarith
      have hct : c_tan = -Real.sin α₀ * v₁ 0 + Real.cos α₀ * v₁ 1 := by
        dsimp only [c_tan, e_tan]
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; ring
      have hcs := Real.cos_sq_add_sin_sq α₀
      ext i; fin_cases i
      · simp [e_tan]; linear_combination Real.cos α₀ * hrad0' + Real.sin α₀ * hct - v₁ 0 * hcs
      · simp [e_tan]; linear_combination Real.sin α₀ * hrad0' - Real.cos α₀ * hct - v₁ 1 * hcs
    -- Differentiate `s31cCircleIso isB s_star (lam ‖u₀ + t • v₁‖) (‖u₀ + t • v₁‖⁻¹ • (u₀ + t • v₁))` at `t = 0`:
    have hiso_d0 : HasDerivAt (fun t : ℝ => s31cCircleIso isB s_star (lam ‖u₀ + t • v₁‖)
        (‖u₀ + t • v₁‖⁻¹ • (u₀ + t • v₁))) 0 0 := by
      have hSndγ : HasDerivAt (fun t : ℝ => euc4SndCLM (Ψ (z + t • v))) 0 0 :=
        (euc4SndCLM.hasFDerivAt.comp_hasDerivAt 0 hΨγ).congr_deriv (map_zero euc4SndCLM)
      have hg2_d0 : HasDerivAt (fun t : ℝ => (G (toP3 (z + t • v))) 2) 0 0 :=
        hd2 ▸ s31c_hasDerivAt_proj hGγ 2
      have hSndγ' : HasDerivAt (fun t : ℝ => (G (toP3 (z + t • v))) 2 • s31cCircleIso isB s_star (lam ‖u₀ + t • v₁‖)
          (‖u₀ + t • v₁‖⁻¹ • (u₀ + t • v₁))) 0 0 :=
        hSndγ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
          have h1 : (euc4ToEuc2Prod (z + t • v)).1 = u₀ + t • v₁ := by
            ext i; fin_cases i <;> simp [u₀, v₁, euc4ToEuc2Prod, mkEuc2]
          simp [Ψ, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, h1])
      have hg2_pos : 0 < (G (toP3 z)) 2 := by linarith [(hG_box (toP3 z) hz.2).2.2.2.1]
      have hg2_ne : (G (toP3 (z + (0 : ℝ) • v))) 2 ≠ 0 := by simpa using hg2_pos.ne'
      have hinv := (hg2_d0.inv hg2_ne).smul hSndγ'
      have hev_iso : (fun t : ℝ => ((G (toP3 (z + t • v))) 2)⁻¹ •
          ((G (toP3 (z + t • v))) 2 • s31cCircleIso isB s_star (lam ‖u₀ + t • v₁‖)
            (‖u₀ + t • v₁‖⁻¹ • (u₀ + t • v₁)))) =ᶠ[𝓝 (0 : ℝ)]
          fun t => s31cCircleIso isB s_star (lam ‖u₀ + t • v₁‖) (‖u₀ + t • v₁‖⁻¹ • (u₀ + t • v₁)) := by
        have hopen0 : IsOpen ((fun t : ℝ => z + t • v) ⁻¹' U_4) :=
          hU4_open.preimage (continuous_const.add (continuous_id.smul continuous_const))
        filter_upwards [hopen0.mem_nhds (by simpa using hz)] with t ht
        have hne : (G (toP3 (z + t • v))) 2 ≠ 0 := by linarith [(hG_box (toP3 (z + t • v)) ht.2).2.2.2.1]
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      exact (hinv.congr_of_eventuallyEq hev_iso.symm).congr_deriv (by simp)
    -- Now compute the derivative of the curve `t ↦ s31cCircleIso ... (rotAngle2D (α₀ + t * (c_tan / ‖u₀‖)) e₀)`!
    have hlam_d0 : HasDerivAt (fun t : ℝ => lam ‖u₀ + t • v₁‖) 0 0 := by
      have hn0 : ‖u₀ + (0 : ℝ) • v₁‖ = ‖u₀‖ := by simp
      have h := (hn0 ▸ (hlam_cd.differentiable (by simp) ‖u₀‖).hasDerivAt).comp 0 hnorm_d
      exact h.congr_deriv (by simp)
    have hθ_d : HasDerivAt (fun t : ℝ => ‖u₀ + t • v₁‖⁻¹ • (u₀ + t • v₁)) ((c_tan / ‖u₀‖) • e_tan) 0 := by
      have hline1 : HasDerivAt (fun t : ℝ => u₀ + t • v₁) (c_tan • e_tan) 0 :=
        hv₁_eq ▸ s31c_hasDerivAt_line u₀ v₁
      have hinvn : HasDerivAt (fun t : ℝ => ‖u₀ + t • v₁‖⁻¹) 0 0 :=
        (hnorm_d.inv (by simpa using hu₀_pos.ne')).congr_deriv (by simp)
      exact (hinvn.smul hline1).congr_deriv (by simp [div_eq_inv_mul, smul_smul])
    have hrot_d : HasDerivAt (fun t : ℝ => rotAngle2D (α₀ + t * (c_tan / ‖u₀‖)) torusBaseE0)
        ((c_tan / ‖u₀‖) • e_tan) 0 := by
      have hc_d : HasDerivAt (fun t : ℝ => Real.cos (α₀ + t * (c_tan / ‖u₀‖))) (-Real.sin α₀ * (c_tan / ‖u₀‖)) 0 :=
        ((s31c_hasDerivAt_affine α₀ (c_tan / ‖u₀‖)).cos).congr_deriv (by simp)
      have hs_d : HasDerivAt (fun t : ℝ => Real.sin (α₀ + t * (c_tan / ‖u₀‖))) (Real.cos α₀ * (c_tan / ‖u₀‖)) 0 :=
        ((s31c_hasDerivAt_affine α₀ (c_tan / ‖u₀‖)).sin).congr_deriv (by simp)
      have hpi : HasDerivAt (fun t : ℝ => (fun i : Fin 2 =>
            match i with | ⟨0, _⟩ => Real.cos (α₀ + t * (c_tan / ‖u₀‖)) | ⟨1, _⟩ => Real.sin (α₀ + t * (c_tan / ‖u₀‖))))
          (fun i : Fin 2 =>
            match i with | ⟨0, _⟩ => -Real.sin α₀ * (c_tan / ‖u₀‖) | ⟨1, _⟩ => Real.cos α₀ * (c_tan / ‖u₀‖)) 0 :=
        hasDerivAt_pi.mpr fun i => by fin_cases i; exact hc_d; exact hs_d
      have hcomp := (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
      refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
      · ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
      · ext i; fin_cases i <;> simp [e_tan] <;> ring
    have hF_diff : DifferentiableAt ℝ (fun p : ℝ × Euc 2 => s31cCircleIso isB s_star p.1 p.2)
        (lam ‖u₀‖, rotAngle2D α₀ torusBaseE0) := by
      have hopen : IsOpen {p : ℝ × Euc 2 | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
      refine ((s31cCircleIso_contDiffOn isB s_star).contDiffAt (hopen.mem_nhds ?_)).differentiableAt (by simp)
      exact norm_ne_zero_iff.mp (by rw [norm_rotAngle2D, norm_torusBaseE0]; norm_num)
    have hpair1 : HasDerivAt (fun t : ℝ => (lam ‖u₀ + t • v₁‖, ‖u₀ + t • v₁‖⁻¹ • (u₀ + t • v₁)))
        (0, (c_tan / ‖u₀‖) • e_tan) 0 := hlam_d0.prodMk hθ_d
    have hpair2 : HasDerivAt (fun t : ℝ => (lam ‖u₀‖, rotAngle2D (α₀ + t * (c_tan / ‖u₀‖)) torusBaseE0))
        (0, (c_tan / ‖u₀‖) • e_tan) 0 := (hasDerivAt_const (0 : ℝ) (lam ‖u₀‖)).prodMk hrot_d
    have hval0 : (lam ‖u₀ + (0 : ℝ) • v₁‖, ‖u₀ + (0 : ℝ) • v₁‖⁻¹ • (u₀ + (0 : ℝ) • v₁)) =
        (lam ‖u₀‖, rotAngle2D α₀ torusBaseE0) := by simp [← hα₀, θ₀]
    have hval0' : (lam ‖u₀‖, rotAngle2D (α₀ + (0 : ℝ) * (c_tan / ‖u₀‖)) torusBaseE0) =
        (lam ‖u₀‖, rotAngle2D α₀ torusBaseE0) := by simp
    have hFd1 : HasFDerivAt (fun p : ℝ × Euc 2 => s31cCircleIso isB s_star p.1 p.2)
        (fderiv ℝ (fun p : ℝ × Euc 2 => s31cCircleIso isB s_star p.1 p.2) (lam ‖u₀‖, rotAngle2D α₀ torusBaseE0))
        (lam ‖u₀ + (0 : ℝ) • v₁‖, ‖u₀ + (0 : ℝ) • v₁‖⁻¹ • (u₀ + (0 : ℝ) • v₁)) := by
      rw [hval0]; exact hF_diff.hasFDerivAt
    have hFd2 : HasFDerivAt (fun p : ℝ × Euc 2 => s31cCircleIso isB s_star p.1 p.2)
        (fderiv ℝ (fun p : ℝ × Euc 2 => s31cCircleIso isB s_star p.1 p.2) (lam ‖u₀‖, rotAngle2D α₀ torusBaseE0))
        (lam ‖u₀‖, rotAngle2D (α₀ + (0 : ℝ) * (c_tan / ‖u₀‖)) torusBaseE0) := by
      rw [hval0']; exact hF_diff.hasFDerivAt
    have hd_comp1 := hFd1.comp_hasDerivAt 0 hpair1
    have hd_comp2 := hFd2.comp_hasDerivAt 0 hpair2
    have hd_rot0 : HasDerivAt (fun t : ℝ =>
        s31cCircleIso isB s_star (lam ‖u₀‖) (rotAngle2D (α₀ + t * (c_tan / ‖u₀‖)) torusBaseE0)) 0 0 := by
      have h0eq : fderiv ℝ (fun p : ℝ × Euc 2 => s31cCircleIso isB s_star p.1 p.2)
          (lam ‖u₀‖, rotAngle2D α₀ torusBaseE0) (0, (c_tan / ‖u₀‖) • e_tan) = 0 :=
        hd_comp1.unique hiso_d0
      rwa [h0eq] at hd_comp2
    -- Rewrite using `s31cCircleIso_rotAngle2D_base` and differentiate!
    let β : ℝ → ℝ := fun t => (α₀ + t * (c_tan / ‖u₀‖)) + lam ‖u₀‖ * (s_star + if isB then Real.pi else 0) +
      (lam ‖u₀‖ / 2) * Real.sin (α₀ + t * (c_tan / ‖u₀‖))
    have hd_rot0' : HasDerivAt (fun t : ℝ => rotAngle2D (β t) torusBaseE0) 0 0 :=
      hd_rot0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
        (s31cCircleIso_rotAngle2D_base isB s_star (lam ‖u₀‖) _).symm)
    have hβ_d : HasDerivAt β ((1 + (lam ‖u₀‖ / 2) * Real.cos α₀) * (c_tan / ‖u₀‖)) 0 := by
      have hlin' := s31c_hasDerivAt_affine α₀ (c_tan / ‖u₀‖)
      have hsin' : HasDerivAt (fun t : ℝ => Real.sin (α₀ + t * (c_tan / ‖u₀‖))) (Real.cos α₀ * (c_tan / ‖u₀‖)) 0 :=
        (hlin'.sin).congr_deriv (by simp)
      exact ((hlin'.add_const _).add (hsin'.const_mul (lam ‖u₀‖ / 2))).congr_deriv (by ring)
    have hcos0 : -Real.sin (β 0) * ((1 + (lam ‖u₀‖ / 2) * Real.cos α₀) * (c_tan / ‖u₀‖)) = 0 := by
      have h1 := (Real.hasDerivAt_cos (β 0)).comp 0 hβ_d
      have h2 : HasDerivAt (fun t : ℝ => Real.cos (β t)) 0 0 :=
        (s31c_hasDerivAt_proj hd_rot0' 0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [rotAngle2D, torusBaseE0])
      exact h1.unique h2
    have hsin0 : Real.cos (β 0) * ((1 + (lam ‖u₀‖ / 2) * Real.cos α₀) * (c_tan / ‖u₀‖)) = 0 := by
      have h1 := (Real.hasDerivAt_sin (β 0)).comp 0 hβ_d
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (β t)) 0 0 :=
        (s31c_hasDerivAt_proj hd_rot0' 1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [rotAngle2D, torusBaseE0])
      exact h1.unique h2
    have hprod0 : (1 + (lam ‖u₀‖ / 2) * Real.cos α₀) * (c_tan / ‖u₀‖) = 0 := by
      have hsq : ((1 + (lam ‖u₀‖ / 2) * Real.cos α₀) * (c_tan / ‖u₀‖)) ^ 2 = 0 := by
        nlinarith [Real.cos_sq_add_sin_sq (β 0), hcos0, hsin0]
      exact sq_eq_zero_iff.mp hsq
    have hfac_pos : 0 < 1 + (lam ‖u₀‖ / 2) * Real.cos α₀ := by
      nlinarith [(hlam_bd ‖u₀‖).1, (hlam_bd ‖u₀‖).2, Real.neg_one_le_cos α₀, Real.cos_le_one α₀]
    have hctan0 : c_tan = 0 := by
      have hdiv0 : c_tan / ‖u₀‖ = 0 := (mul_eq_zero.mp hprod0).resolve_left hfac_pos.ne'
      exact (div_eq_zero_iff.mp hdiv0).resolve_right hu₀_pos.ne'
    have hv_fst : v₁ = 0 := by rw [hv₁_eq, hctan0, zero_smul]
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod v, show (euc4ToEuc2Prod v) = (0, 0) from Prod.ext hv_fst hv_snd]
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  -- Global injectivity on `{a ≤ ‖u‖ ≤ b, ‖w‖ ≤ 1}`:
  have hΦ_inj : Set.InjOn Φ {z : Euc4 | a ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ b ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hmem_box : ∀ z, a ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ b → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        Ψ z ∈ {w : Euc4 | -(1 / 2 : ℝ) < w 0 ∧ w 0 < Real.pi ∧ |w 1| < 1 / 2 ∧ ‖euc4SndCLM w‖ < 2} := fun z h1 h2 h3 => by
      have hzU := hU4_sub ⟨h1, h2, h3⟩
      have hg := hG_box (toP3 z) hzU.2
      have hθ1 : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzU.1)]
      refine ⟨by simpa [Ψ, euc2ProdToEuc4] using hg.1, by simpa [Ψ, euc2ProdToEuc4] using hg.2.1,
        by simpa [Ψ, euc2ProdToEuc4] using hg.2.2.1, ?_⟩
      change ‖(euc4ToEuc2Prod (Ψ z)).2‖ < 2
      dsimp only [Ψ]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith [hg.2.2.2.1]),
        s31cCircleIso_norm, hθ1, mul_one]
      exact hg.2.2.2.2
    have hΨeq : Ψ z₁ = Ψ z₂ := s31cMerTubeChart4D_injOn isB
      (hmem_box z₁ hz₁.1 hz₁.2.1 hz₁.2.2) (hmem_box z₂ hz₂.1 hz₂.2.1 hz₂.2.2) hEq
    have hg1 := hG_box (toP3 z₁) (hU4_sub hz₁).2
    have hg2 := hG_box (toP3 z₂) (hU4_sub hz₂).2
    have hθ1 : ‖‖(euc4ToEuc2Prod z₁).1‖⁻¹ • (euc4ToEuc2Prod z₁).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hU4_sub hz₁).1)]
    have hθ2 : ‖‖(euc4ToEuc2Prod z₂).1‖⁻¹ • (euc4ToEuc2Prod z₂).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hU4_sub hz₂).1)]
    have h0eq : (G (toP3 z₁)) 0 = (G (toP3 z₂)) 0 := by
      simpa [Ψ, euc2ProdToEuc4] using congrArg (fun w : Euc4 => w 0) hΨeq
    have h1eq : (G (toP3 z₁)) 1 = (G (toP3 z₂)) 1 := by
      simpa [Ψ, euc2ProdToEuc4] using congrArg (fun w : Euc4 => w 1) hΨeq
    have hveq : (G (toP3 z₁)) 2 • s31cCircleIso isB s_star (lam ‖(euc4ToEuc2Prod z₁).1‖)
          (‖(euc4ToEuc2Prod z₁).1‖⁻¹ • (euc4ToEuc2Prod z₁).1) =
        (G (toP3 z₂)) 2 • s31cCircleIso isB s_star (lam ‖(euc4ToEuc2Prod z₂).1‖)
          (‖(euc4ToEuc2Prod z₂).1‖⁻¹ • (euc4ToEuc2Prod z₂).1) := by
      simpa [Ψ, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).2) hΨeq
    have h2eq : (G (toP3 z₁)) 2 = (G (toP3 z₂)) 2 := by
      have hn := congrArg norm hveq
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hg1.2.2.2.1]),
        Real.norm_of_nonneg (by linarith [hg2.2.2.2.1]),
        s31cCircleIso_norm, s31cCircleIso_norm, hθ1, hθ2, mul_one, mul_one] at hn
      exact hn
    have hGeq : G (toP3 z₁) = G (toP3 z₂) := by ext i; fin_cases i; exact h0eq; exact h1eq; exact h2eq
    have hPeq : toP3 z₁ = toP3 z₂ :=
      hG_inj (htoP3_mem z₁ hz₁.1 hz₁.2.1 hz₁.2.2) (htoP3_mem z₂ hz₂.1 hz₂.2.1 hz₂.2.2) hGeq
    have hnorm_eq : ‖(euc4ToEuc2Prod z₁).1‖ = ‖(euc4ToEuc2Prod z₂).1‖ := by
      simpa [toP3] using congrArg (fun p : Euc 3 => p 0) hPeq
    have hw_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      ext i; fin_cases i
      · simpa [toP3] using congrArg (fun p : Euc 3 => p 1) hPeq
      · simpa [toP3] using congrArg (fun p : Euc 3 => p 2) hPeq
    rw [h2eq, hnorm_eq] at hveq
    rw [hnorm_eq] at hθ1
    have hiso_eq := smul_right_injective (Euc 2) (by linarith [hg2.2.2.2.1] : (G (toP3 z₂)) 2 ≠ 0) hveq
    have hθeq := s31cCircleIso_injOn_sphere isB s_star
      (hlam_bd ‖(euc4ToEuc2Prod z₂).1‖).1 (hlam_bd ‖(euc4ToEuc2Prod z₂).1‖).2 hθ1 hθ2 hiso_eq
    have hu_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
      smul_right_injective (Euc 2) (inv_ne_zero (norm_ne_zero_iff.mpr (hU4_sub hz₂).1)) hθeq
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hu_eq hw_eq]
  exact ⟨hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj⟩

end CircleIsoAndLift

/-! ## Section 3: Smooth 1D Integral Primitives, Monotone Staircase & Quarter-Circle Turn -/

section SmoothStaircaseAndTurn

/-- Antiderivative of any global `C^∞` function `ρ : ℝ → ℝ` is globally `C^∞`. -/
lemma s31c_contDiff_integral {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (a : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => ∫ s in a..t, ρ s) ∧
    ∀ t : ℝ, HasDerivAt (fun x : ℝ => ∫ s in a..x, ρ s) (ρ t) t := by
  have hcont : Continuous ρ := hρ.continuous
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => ∫ s in a..x, ρ s) (ρ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  refine ⟨?_, hd⟩
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  | succ k =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
    have heq : deriv (fun x : ℝ => ∫ s in a..x, ρ s) = ρ := funext fun t => (hd t).deriv
    rw [heq]; exact hρ.of_le (WithTop.coe_le_coe.mpr le_top)

/-- Symmetrized `C^∞` transition function satisfying `σ(u) + σ(1 - u) = 1` identically. -/
def s31cSymTransition (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.smoothTransition u + (1 - Real.smoothTransition (1 - u)))

lemma s31cSymTransition_contDiff : ContDiff ℝ ∞ s31cSymTransition :=
  contDiff_const.mul (Real.smoothTransition.contDiff.add
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))))

lemma s31cSymTransition_nonneg (u : ℝ) : 0 ≤ s31cSymTransition u := by
  unfold s31cSymTransition
  linarith [Real.smoothTransition.nonneg u, Real.smoothTransition.le_one (1 - u)]

lemma s31cSymTransition_le_one (u : ℝ) : s31cSymTransition u ≤ 1 := by
  unfold s31cSymTransition
  linarith [Real.smoothTransition.le_one u, Real.smoothTransition.nonneg (1 - u)]

lemma s31cSymTransition_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : s31cSymTransition u = 0 := by
  unfold s31cSymTransition
  rw [Real.smoothTransition.zero_of_nonpos hu, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

lemma s31cSymTransition_one_of_one_le {u : ℝ} (hu : 1 ≤ u) : s31cSymTransition u = 1 := by
  unfold s31cSymTransition
  rw [Real.smoothTransition.one_of_one_le hu, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Exact unit integral of `s31cSymTransition`: `∫ u in 0..1, s31cSymTransition u = 1 / 2`. -/
lemma s31c_integral_smoothTransition_unit :
    ∫ u in (0 : ℝ)..1, s31cSymTransition u = 1 / 2 := by
  have hcont : Continuous s31cSymTransition := s31cSymTransition_contDiff.continuous
  have hsub : ∫ u in (0 : ℝ)..1, s31cSymTransition (1 - u) =
      ∫ u in (0 : ℝ)..1, s31cSymTransition u := by
    have h := intervalIntegral.integral_comp_sub_left s31cSymTransition (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simpa only [sub_zero, sub_self] using h
  have hsum : ∫ u in (0 : ℝ)..1, (s31cSymTransition u + s31cSymTransition (1 - u)) = 1 := by
    have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) 1, s31cSymTransition u + s31cSymTransition (1 - u) = 1 := fun u _ => by
      dsimp only [s31cSymTransition]; rw [sub_sub_cancel]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]; norm_num
  have hint2 : IntervalIntegrable (fun u : ℝ => s31cSymTransition (1 - u)) MeasureTheory.volume 0 1 :=
    (hcont.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hcont.intervalIntegrable 0 1) hint2, hsub] at hsum
  linarith

/-- Scaled transition integral: for `ρ > 0`, `∫ s in (c - ρ)..(c + ρ), s31cSymTransition ((s - (c - ρ)) / (2 * ρ)) = ρ`. -/
lemma s31c_integral_smoothTransition_scaled (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ s in (c - ρ)..(c + ρ), s31cSymTransition ((s - (c - ρ)) / (2 * ρ)) = ρ := by
  have h := intervalIntegral.integral_comp_sub_right
    (fun x : ℝ => s31cSymTransition (x / (2 * ρ))) (c - ρ) (a := c - ρ) (b := c + ρ)
  have h1 : c - ρ - (c - ρ) = 0 := by ring
  have h2 : c + ρ - (c - ρ) = 2 * ρ := by ring
  rw [h1, h2] at h
  rw [h]
  have hsc := intervalIntegral.integral_comp_div s31cSymTransition (show (2 * ρ) ≠ 0 by positivity)
    (a := (0 : ℝ)) (b := 2 * ρ)
  rw [zero_div, div_self (by positivity : (2 * ρ) ≠ 0), s31c_integral_smoothTransition_unit] at hsc
  rw [hsc]; ring

/-- Scaled `1 - s31cSymTransition` integral equals `ρ` as well. -/
lemma s31c_integral_one_sub_smoothTransition_scaled (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ s in (c - ρ)..(c + ρ), (1 - s31cSymTransition ((s - (c - ρ)) / (2 * ρ))) = ρ := by
  have hcont : Continuous (fun s : ℝ => s31cSymTransition ((s - (c - ρ)) / (2 * ρ))) :=
    s31cSymTransition_contDiff.continuous.comp ((continuous_id.sub continuous_const).div_const _)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
    intervalIntegral.integral_const, s31c_integral_smoothTransition_scaled c hρ, smul_eq_mul, mul_one]
  ring

/-- **Smooth 2D Monotone Staircase Builder (`s31c_smooth_staircase_2d`)**:
Given `m ≥ 1` alternating steps `L : Fin (2 * m) → ℝ` (even indices = `-r` drops, odd indices = `+α` advances)
with `∀ k, 4 * ρ ≤ L k` (`ρ > 0`), and starting point `(α₀, r₀)`:
constructs globally `C^∞` functions `α_s, r_s : ℝ → ℝ` with:
- `α_s'(t) = χ(t) ∈ [0, 1]`, `r_s'(t) = -(1 - χ(t)) ∈ [-1, 0]`, `α_s'(t) - r_s'(t) = 1` identically!
- On every even leg `2j`: `r_s` drops by exact `L (2j)` while `α_s` stays constant (`= α_cum j`)!
- On every odd leg `2j + 1`: `α_s` advances by exact `L (2j + 1)` while `r_s` stays constant (`= r_cum j`)!
- On every corner `[T_k - ρ, T_k + ρ]`: `(α_s t, r_s t)` stays within `ρ` in BOTH coordinates of vertex `k`!
- Flat linear on `t ≤ T_1 - ρ` (`α_s t = α₀`, `r_s t = r₀ - t`) and on `t ≥ T_{2m-1} + ρ`
  (`r_s t = r_end`, `α_s t = α_end - (T_tot - t)`)! -/
theorem s31c_smooth_staircase_2d
    {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    (L : Fin n → ℝ) (hL : ∀ k : Fin n, 4 * ρ ≤ L k)
    (α₀ r₀ : ℝ) :
    let T : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, if h : i < n then L ⟨i, h⟩ else 0
    let A_v : ℕ → ℝ := fun k => α₀ + ∑ i ∈ Finset.range k, if h : i < n then (if i % 2 = 1 then L ⟨i, h⟩ else 0) else 0
    let R_v : ℕ → ℝ := fun k => r₀ - ∑ i ∈ Finset.range k, if h : i < n then (if i % 2 = 0 then L ⟨i, h⟩ else 0) else 0
    ∃ (α_s r_s χ : ℝ → ℝ),
      ContDiff ℝ ∞ α_s ∧ ContDiff ℝ ∞ r_s ∧ ContDiff ℝ ∞ χ ∧
      (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      (∀ t, HasDerivAt α_s (χ t) t) ∧
      (∀ t, HasDerivAt r_s (-(1 - χ t)) t) ∧
      (∀ t, α_s t - r_s t = (α₀ - r₀) + t) ∧
      -- Exact linear behavior on first leg `t ≤ T 1 - ρ` (`-r` leg):
      (∀ t, t ≤ T 1 - ρ → α_s t = α₀ ∧ r_s t = r₀ - t) ∧
      -- Exact linear behavior on last leg `T (n - 1) + ρ ≤ t`:
      (∀ t, T (n - 1) + ρ ≤ t →
        if (n - 1) % 2 = 1 then α_s t = A_v (n - 1) + (t - T (n - 1)) ∧ r_s t = R_v n
        else α_s t = A_v n ∧ r_s t = R_v (n - 1) - (t - T (n - 1))) ∧
      -- Exact containment on every straight middle & corner of `[0, T n]`:
      (∀ t ∈ Set.Icc (0 : ℝ) (T n),
        ∃ k : Fin n,
          (k.1 % 2 = 0 ∧ |α_s t - A_v k.1| ≤ ρ ∧ R_v (k.1 + 1) - ρ ≤ r_s t ∧ r_s t ≤ R_v k.1 + ρ) ∨
          (k.1 % 2 = 1 ∧ |r_s t - R_v k.1| ≤ ρ ∧ A_v k.1 - ρ ≤ α_s t ∧ α_s t ≤ A_v (k.1 + 1) + ρ)) := by
  intro T A_v R_v
  have hT_succ : ∀ k : ℕ, (hk : k < n) → T (k + 1) = T k + L ⟨k, hk⟩ := fun k hk => by
    simp only [T, Finset.sum_range_succ, dite_eq_left hk]
  have hT_gap : ∀ k : ℕ, k < n → 4 * ρ ≤ T (k + 1) - T k := fun k hk => by
    rw [hT_succ k hk]; linarith [hL ⟨k, hk⟩]
  have hT_mono : ∀ i j : ℕ, i ≤ j → T i ≤ T j := fun i j hij => by
    dsimp only [T]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun k _ _ => ?_
    split_ifs with h
    · linarith [hL ⟨k, h⟩]
    · exact le_rfl
  have hT_strict : ∀ i j : ℕ, i < j → j ≤ n → T i + 4 * ρ ≤ T j := fun i j hij hjn => by
    have h1 := hT_gap i (lt_of_lt_of_le hij hjn)
    have h2 := hT_mono (i + 1) j hij
    linarith
  -- Define alternating velocity switch `χ(t) = ∑_{k=1}^{n-1} (-1)^{k-1} σ((t - (T k - ρ)) / (2 * ρ))`:
  let bump (k : ℕ) (t : ℝ) : ℝ := s31cSymTransition ((t - (T k - ρ)) / (2 * ρ))
  let χ : ℝ → ℝ := fun t =>
    ∑ k ∈ Finset.Ico 1 n, if k % 2 = 1 then bump k t else -bump k t
  have hbump_cd : ∀ k, ContDiff ℝ ∞ (bump k) := fun k =>
    s31cSymTransition_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ_cd : ContDiff ℝ ∞ χ :=
    ContDiff.sum fun k _ => by split_ifs; exact hbump_cd k; exact (hbump_cd k).neg
  have hbump_zero : ∀ k t, t ≤ T k - ρ → bump k t = 0 := fun k t ht =>
    s31cSymTransition_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hbump_one : ∀ k t, T k + ρ ≤ t → bump k t = 1 := fun k t ht =>
    s31cSymTransition_one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
  -- Exact telescoping value of `χ` on each interval `[T k - ρ, T (k+1) - ρ]`:
  have hsum_alt : ∀ m : ℕ, (∑ k ∈ Finset.Ico 1 (m + 1), if k % 2 = 1 then (1 : ℝ) else -1) =
      if m % 2 = 1 then 1 else 0 := fun m => by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Ico 1 (k + 1 + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) from by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
      rw [ih]
      by_cases hk : k % 2 = 1
      · have h1 : (k + 1) % 2 ≠ 1 := by omega
        simp [hk, h1]
      · have h1 : (k + 1) % 2 = 1 := by omega
        simp [hk, h1]
  have hχ_mid : ∀ k : ℕ, k < n → ∀ t, (k = 0 ∨ T k + ρ ≤ t) → (k + 1 = n ∨ t ≤ T (k + 1) - ρ) →
      χ t = if k % 2 = 1 then 1 else 0 := fun k hk t hlo hhi => by
    dsimp only [χ]
    have hsplit : Finset.Ico 1 n = Finset.Ico 1 (k + 1) ∪ Finset.Ico (k + 1) n := by
      ext x; simp [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
      simp [Finset.mem_Ico] at hx1 hx2; omega)]
    have h1 : (∑ j ∈ Finset.Ico 1 (k + 1), if j % 2 = 1 then bump j t else -bump j t) =
        ∑ j ∈ Finset.Ico 1 (k + 1), if j % 2 = 1 then (1 : ℝ) else -1 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have hk0 : k ≠ 0 := by omega
      have htk : T k + ρ ≤ t := hlo.resolve_left hk0
      have htj : T j + ρ ≤ t := by linarith [hT_mono j k hjk]
      rw [hbump_one j t htj]
    have h2 : (∑ j ∈ Finset.Ico (k + 1) n, if j % 2 = 1 then bump j t else -bump j t) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlo : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjn : j < n := (Finset.mem_Ico.mp hj).2
      have hk1 : k + 1 ≠ n := by omega
      have htk : t ≤ T (k + 1) - ρ := hhi.resolve_left hk1
      have htj : t ≤ T j - ρ := by linarith [hT_mono (k + 1) j hjlo]
      rw [hbump_zero j t htj]; simp
    rw [h1, h2, add_zero, hsum_alt k]
  have hχ_corner : ∀ k : ℕ, 1 ≤ k → k < n → ∀ t ∈ Set.Icc (T k - ρ) (T k + ρ),
      χ t = if k % 2 = 1 then bump k t else 1 - bump k t := fun k hk1 hkn t ht => by
    dsimp only [χ]
    have hsplit : Finset.Ico 1 n = insert k (Finset.Ico 1 k ∪ Finset.Ico (k + 1) n) := by
      ext x; simp [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Ico, Finset.mem_union, not_or]; omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by simp [Finset.mem_Ico] at hx1 hx2; omega)]
    have h1 : (∑ j ∈ Finset.Ico 1 k, if j % 2 = 1 then bump j t else -bump j t) =
        if (k - 1) % 2 = 1 then 1 else 0 := by
      have hcongr : (∑ j ∈ Finset.Ico 1 k, if j % 2 = 1 then bump j t else -bump j t) =
          ∑ j ∈ Finset.Ico 1 ((k - 1) + 1), if j % 2 = 1 then (1 : ℝ) else -1 := by
        rw [show (k - 1) + 1 = k by omega]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := (Finset.mem_Ico.mp hj).2
        have hgap := hT_strict j k hjk hkn.le
        rw [hbump_one j t (by linarith [ht.1])]
      rw [hcongr, hsum_alt (k - 1)]
    have h2 : (∑ j ∈ Finset.Ico (k + 1) n, if j % 2 = 1 then bump j t else -bump j t) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hkj : k < j := (Finset.mem_Ico.mp hj).1
      have hjn : j < n := (Finset.mem_Ico.mp hj).2
      have hgap := hT_strict k j hkj hjn.le
      rw [hbump_zero j t (by linarith [ht.2])]; simp
    rw [h1, h2, add_zero]
    by_cases hk : k % 2 = 1
    · have hk' : (k - 1) % 2 ≠ 1 := by omega
      simp [hk, hk']
    · have hk' : (k - 1) % 2 = 1 := by omega
      simp [hk, hk']; ring
  -- `0 ≤ χ t ≤ 1` for all `t : ℝ`:
  have hχ_bd : ∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1 := fun t => by
    by_cases hlt : t ≤ T 1 - ρ
    · rw [hχ_mid 0 (by omega) t (Or.inl rfl) (Or.inr hlt)]; norm_num
    · push Not at hlt
      by_cases hgt : T (n - 1) + ρ ≤ t
      · rw [hχ_mid (n - 1) (by omega) t (Or.inr hgt) (Or.inl (by omega))]
        split_ifs <;> norm_num
      · push Not at hgt
        -- Find the largest `k ∈ [1, n-1]` with `T k - ρ ≤ t`:
        have hex : ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ T k - ρ ≤ t ∧ (k + 1 = n ∨ t < T (k + 1) - ρ) := by
          let S : Finset ℕ := (Finset.Ico 1 n).filter (fun k => T k - ρ ≤ t)
          have hSne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hlt.le⟩⟩
          let k := S.max' hSne
          have hkS := Finset.max'_mem S hSne
          have hkIco := (Finset.mem_filter.mp hkS).1
          have hk1' : 1 ≤ k := (Finset.mem_Ico.mp hkIco).1
          have hkn' : k < n := (Finset.mem_Ico.mp hkIco).2
          have hkLe := (Finset.mem_filter.mp hkS).2
          refine ⟨k, hk1', hkn', hkLe, ?_⟩
          by_cases hkn : k + 1 = n
          · exact Or.inl hkn
          · right; by_contra hge; push Not at hge
            have hmem : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hge⟩
            have hle := Finset.le_max' S (k + 1) hmem
            omega
        obtain ⟨k, hk1, hkn, hklo, hkhi⟩ := hex
        by_cases hcor : t ≤ T k + ρ
        · rw [hχ_corner k hk1 hkn t ⟨hklo, hcor⟩]
          have hb0 := s31cSymTransition_nonneg ((t - (T k - ρ)) / (2 * ρ))
          have hb1 := s31cSymTransition_le_one ((t - (T k - ρ)) / (2 * ρ))
          split_ifs <;> constructor <;> linarith
        · push Not at hcor
          rw [hχ_mid k hkn t (Or.inr hcor.le) (hkhi.imp id le_of_lt)]
          split_ifs <;> norm_num
  -- Define `α_s(t) = α₀ + ∫_0^t χ`, `r_s(t) = r₀ - ∫_0^t (1 - χ)`:
  let α_s : ℝ → ℝ := fun t => α₀ + ∫ s in (0 : ℝ)..t, χ s
  let r_s : ℝ → ℝ := fun t => r₀ - ∫ s in (0 : ℝ)..t, (1 - χ s)
  have ⟨hα_int_cd, hα_int_d⟩ := s31c_contDiff_integral hχ_cd 0
  have ⟨hr_int_cd, hr_int_d⟩ := s31c_contDiff_integral (contDiff_const (c := (1 : ℝ)).sub hχ_cd) 0
  have hα_cd : ContDiff ℝ ∞ α_s := contDiff_const.add hα_int_cd
  have hr_cd : ContDiff ℝ ∞ r_s := contDiff_const.sub hr_int_cd
  have hα_d : ∀ t, HasDerivAt α_s (χ t) t := fun t => (hα_int_d t).const_add α₀
  have hr_d : ∀ t, HasDerivAt r_s (-(1 - χ t)) t := fun t =>
    (((hr_int_d t).neg).const_add r₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => (sub_eq_add_neg _ _).symm)
  have hα_sub_r : ∀ t, α_s t - r_s t = (α₀ - r₀) + t := fun t => by
    dsimp only [α_s, r_s]
    have hint : ∫ s in (0 : ℝ)..t, (1 - χ s) = (∫ s in (0 : ℝ)..t, (1 : ℝ)) - ∫ s in (0 : ℝ)..t, χ s :=
      intervalIntegral.integral_sub intervalIntegrable_const (hχ_cd.continuous.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hint
    linarith [hint]
  -- Exact integrals of `χ` up to `T k + ρ` (`1 ≤ k < n`):
  have hχ_int_block : ∀ k : ℕ, 1 ≤ k → k < n →
      ∫ s in (0 : ℝ)..(T k + ρ), χ s =
        (∑ i ∈ Finset.range k, if h : i < n then (if i % 2 = 1 then L ⟨i, h⟩ else 0) else 0) +
        (if k % 2 = 1 then ρ else 0) := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hχ_cd.continuous.intervalIntegrable 0 (T 1 - ρ))
          (hχ_cd.continuous.intervalIntegrable (T 1 - ρ) (T 1 + ρ))]
        have hI1 : ∫ s in (0 : ℝ)..(T 1 - ρ), χ s = 0 := by
          have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) (T 1 - ρ), χ s = 0 := fun s hs => by
            have hT1 : 4 * ρ ≤ T 1 := by have := hT_gap 0 (by omega); simp only [T, Finset.range_zero, Finset.sum_empty, sub_zero] at this; exact this
            rw [Set.uIcc_of_le (by linarith)] at hs
            simpa using hχ_mid 0 (by omega) s (Or.inl rfl) (Or.inr hs.2)
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
        have hI2 : ∫ s in (T 1 - ρ)..(T 1 + ρ), χ s = ρ := by
          have hcongr : ∀ s ∈ Set.uIcc (T 1 - ρ) (T 1 + ρ), χ s = bump 1 s := fun s hs => by
            rw [Set.uIcc_of_le (by linarith)] at hs
            simpa using hχ_corner 1 le_rfl hkn s hs
          rw [intervalIntegral.integral_congr hcongr]
          exact s31c_integral_smoothTransition_scaled (T 1) hρ
        rw [hI1, hI2]; simp
      · have hm1 : 1 ≤ m := by omega
        have hmn : m < n := by omega
        have hgap := hT_gap m hmn
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hχ_cd.continuous.intervalIntegrable 0 (T m + ρ))
          (hχ_cd.continuous.intervalIntegrable (T m + ρ) (T (m + 1) + ρ)),
          ← intervalIntegral.integral_add_adjacent_intervals
          (hχ_cd.continuous.intervalIntegrable (T m + ρ) (T (m + 1) - ρ))
          (hχ_cd.continuous.intervalIntegrable (T (m + 1) - ρ) (T (m + 1) + ρ)),
          ih hm1 hmn]
        have hImid : ∫ s in (T m + ρ)..(T (m + 1) - ρ), χ s =
            if m % 2 = 1 then L ⟨m, hmn⟩ - 2 * ρ else 0 := by
          have hcongr : ∀ s ∈ Set.uIcc (T m + ρ) (T (m + 1) - ρ), χ s = if m % 2 = 1 then 1 else 0 := fun s hs => by
            rw [Set.uIcc_of_le (by linarith)] at hs
            exact hχ_mid m hmn s (Or.inr hs.1) (Or.inr hs.2)
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
          have hTm1 := hT_succ m hmn
          split_ifs <;> linarith
        have hIcor : ∫ s in (T (m + 1) - ρ)..(T (m + 1) + ρ), χ s = ρ := by
          have hcongr : ∀ s ∈ Set.uIcc (T (m + 1) - ρ) (T (m + 1) + ρ),
              χ s = if (m + 1) % 2 = 1 then bump (m + 1) s else 1 - bump (m + 1) s := fun s hs => by
            rw [Set.uIcc_of_le (by linarith)] at hs
            exact hχ_corner (m + 1) (by omega) hkn s hs
          rw [intervalIntegral.integral_congr hcongr]
          split_ifs
          · exact s31c_integral_smoothTransition_scaled (T (m + 1)) hρ
          · exact s31c_integral_one_sub_smoothTransition_scaled (T (m + 1)) hρ
        rw [hImid, hIcor, Finset.sum_range_succ, dite_eq_left hmn]
        by_cases hm : m % 2 = 1
        · have hm' : (m + 1) % 2 ≠ 1 := by omega
          simp [hm, hm']; ring
        · have hm' : (m + 1) % 2 = 1 := by omega
          simp [hm, hm']
  -- Helper: integral of `1 - χ` from `0` to `t` is `t - ∫_0^t χ`:
  have h1sub : ∀ t : ℝ, ∫ s in (0 : ℝ)..t, (1 - χ s) = t - ∫ s in (0 : ℝ)..t, χ s := fun t => by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hχ_cd.continuous.intervalIntegrable 0 t),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  -- Exact value of `α_s (T k + ρ)` and `r_s (T k + ρ)` for `1 ≤ k < n`:
  have hval_corner_hi : ∀ k : ℕ, 1 ≤ k → k < n →
      α_s (T k + ρ) = A_v k + (if k % 2 = 1 then ρ else 0) ∧
      r_s (T k + ρ) = R_v k - (if k % 2 = 0 then ρ else 0) := fun k hk1 hkn => by
    have hA_eq : α_s (T k + ρ) = A_v k + (if k % 2 = 1 then ρ else 0) := by
      dsimp only [α_s, A_v]; rw [hχ_int_block k hk1 hkn]; ring
    have hsum_AR : (∑ i ∈ Finset.range k, if h : i < n then (if i % 2 = 1 then L ⟨i, h⟩ else 0) else 0) +
        (∑ i ∈ Finset.range k, if h : i < n then (if i % 2 = 0 then L ⟨i, h⟩ else 0) else 0) = T k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h h1 h2 <;> try omega
      all_goals simp
    have hR_eq : r_s (T k + ρ) = R_v k - (if k % 2 = 0 then ρ else 0) := by
      dsimp only [r_s, R_v]
      rw [h1sub, hχ_int_block k hk1 hkn]
      by_cases hk : k % 2 = 1
      · simp [hk]; linarith
      · have hk0 : k % 2 = 0 := by omega
        simp [hk0]; linarith
    exact ⟨hA_eq, hR_eq⟩
  -- Monotonicity of `α_s` and anti-monotonicity of `r_s`:
  have hα_mono : Monotone α_s := monotone_of_deriv_nonneg (fun t => (hα_d t).differentiableAt)
    (fun t => by rw [(hα_d t).deriv]; exact (hχ_bd t).1)
  have hr_anti : Antitone r_s := antitone_of_deriv_nonpos (fun t => (hr_d t).differentiableAt)
    (fun t => by rw [(hr_d t).deriv]; linarith [(hχ_bd t).2])
  -- First-leg linear behavior `t ≤ T 1 - ρ`:
  have hfirst : ∀ t, t ≤ T 1 - ρ → α_s t = α₀ ∧ r_s t = r₀ - t := fun t ht => by
    have hT1 : 4 * ρ ≤ T 1 := by
      have := hT_gap 0 (by omega); simp only [T, Finset.range_zero, Finset.sum_empty, sub_zero] at this; exact this
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) t, χ s = 0 := fun s hs => by
      have hsle : s ≤ T 1 - ρ := by
        rcases le_total 0 t with h0t | ht0
        · rw [Set.uIcc_of_le h0t] at hs; linarith [hs.2]
        · rw [Set.uIcc_of_ge ht0] at hs; linarith [hs.2]
      simpa using hχ_mid 0 (by omega) s (Or.inl rfl) (Or.inr hsle)
    have hI : ∫ s in (0 : ℝ)..t, χ s = 0 := by rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    exact ⟨by simp [α_s, hI], by dsimp only [r_s]; rw [h1sub, hI]; ring⟩
  -- Last-leg linear behavior `T (n - 1) + ρ ≤ t`:
  have hlast : ∀ t, T (n - 1) + ρ ≤ t →
      if (n - 1) % 2 = 1 then α_s t = A_v (n - 1) + (t - T (n - 1)) ∧ r_s t = R_v n
      else α_s t = A_v n ∧ r_s t = R_v (n - 1) - (t - T (n - 1)) := fun t ht => by
    have h0 := hval_corner_hi (n - 1) (by omega) (by omega)
    have hsplit_α : α_s t = α_s (T (n - 1) + ρ) + ∫ s in (T (n - 1) + ρ)..t, χ s := by
      dsimp only [α_s]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hχ_cd.continuous.intervalIntegrable 0 (T (n - 1) + ρ))
        (hχ_cd.continuous.intervalIntegrable (T (n - 1) + ρ) t)]; ring
    have hcongr : ∀ s ∈ Set.uIcc (T (n - 1) + ρ) t, χ s = if (n - 1) % 2 = 1 then 1 else 0 := fun s hs => by
      rw [Set.uIcc_of_le ht] at hs
      exact hχ_mid (n - 1) (by omega) s (Or.inr hs.1) (Or.inl (by omega))
    have hI : ∫ s in (T (n - 1) + ρ)..t, χ s = (t - (T (n - 1) + ρ)) * (if (n - 1) % 2 = 1 then 1 else 0) := by
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
    have hAn : A_v n = A_v (n - 1) + (if (n - 1) % 2 = 1 then L ⟨n - 1, by omega⟩ else 0) := by
      dsimp only [A_v]; rw [hrange, Finset.sum_range_succ, dite_eq_left (by omega : n - 1 < n)]; ring
    have hRn : R_v n = R_v (n - 1) - (if (n - 1) % 2 = 0 then L ⟨n - 1, by omega⟩ else 0) := by
      dsimp only [R_v]; rw [hrange, Finset.sum_range_succ, dite_eq_left (by omega : n - 1 < n)]; ring
    have hsplit_r : r_s t = r_s (T (n - 1) + ρ) - ((t - (T (n - 1) + ρ)) - ∫ s in (T (n - 1) + ρ)..t, χ s) := by
      have := hα_sub_r t; have := hα_sub_r (T (n - 1) + ρ); linarith [hsplit_α]
    by_cases hodd : (n - 1) % 2 = 1
    · simp [hodd] at h0 hI hRn ⊢
      exact ⟨by linarith [hsplit_α, h0.1, hI], by linarith [hsplit_r, h0.2, hI, hRn]⟩
    · have hev : (n - 1) % 2 = 0 := by omega
      simp [hev] at h0 hI hAn ⊢
      exact ⟨by linarith [hsplit_α, h0.1, hI, hAn], by linarith [hsplit_r, h0.2, hI]⟩
  -- Values at `T k - ρ` (`1 ≤ k < n`):
  have hval_corner_lo : ∀ k : ℕ, 1 ≤ k → k < n →
      α_s (T k - ρ) = A_v k - (if k % 2 = 0 then ρ else 0) ∧
      r_s (T k - ρ) = R_v k + (if k % 2 = 1 then ρ else 0) := fun k hk1 hkn => by
    have hhi := hval_corner_hi k hk1 hkn
    have hIcor : ∫ s in (T k - ρ)..(T k + ρ), χ s = ρ := by
      have hcongr : ∀ s ∈ Set.uIcc (T k - ρ) (T k + ρ),
          χ s = if k % 2 = 1 then bump k s else 1 - bump k s := fun s hs => by
        rw [Set.uIcc_of_le (by linarith)] at hs
        exact hχ_corner k hk1 hkn s hs
      rw [intervalIntegral.integral_congr hcongr]
      split_ifs
      · exact s31c_integral_smoothTransition_scaled (T k) hρ
      · exact s31c_integral_one_sub_smoothTransition_scaled (T k) hρ
    have hα_diff : α_s (T k + ρ) - α_s (T k - ρ) = ρ := by
      dsimp only [α_s]
      have h : (∫ s in (0 : ℝ)..(T k - ρ), χ s) + ∫ s in (T k - ρ)..(T k + ρ), χ s = ∫ s in (0 : ℝ)..(T k + ρ), χ s :=
        intervalIntegral.integral_add_adjacent_intervals
          (hχ_cd.continuous.intervalIntegrable 0 (T k - ρ))
          (hχ_cd.continuous.intervalIntegrable (T k - ρ) (T k + ρ))
      linarith [h, hIcor]
    have hr_diff : r_s (T k - ρ) - r_s (T k + ρ) = ρ := by
      have := hα_sub_r (T k + ρ); have := hα_sub_r (T k - ρ); linarith [hα_diff]
    by_cases hk : k % 2 = 1
    · simp [hk] at hhi ⊢
      exact ⟨by linarith, by linarith⟩
    · have hk0 : k % 2 = 0 := by omega
      simp [hk0] at hhi ⊢
      exact ⟨by linarith, by linarith⟩
  refine ⟨α_s, r_s, χ, hα_cd, hr_cd, hχ_cd, hχ_bd, hα_d, hr_d, hα_sub_r, hfirst, hlast, ?_⟩
  -- Containment of `(α_s t, r_s t)` on `[0, T n]` within `ρ` of leg `k`:
  intro t ⟨ht0, htN⟩
  have hEx : ∃ k : Fin n, T k.1 ≤ t ∧ t ≤ T (k.1 + 1) := by
    let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => T k.1 ≤ t)
    have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [T] using ht0⟩⟩
    let k := S.max' hSne
    have hklo : T k.1 ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    refine ⟨k, hklo, ?_⟩
    by_cases hkn : k.1 + 1 = n
    · rwa [hkn]
    · by_contra hgt; push Not at hgt
      have hmem : (⟨k.1 + 1, by omega⟩ : Fin n) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
      have hle := Finset.le_max' S ⟨k.1 + 1, by omega⟩ hmem
      exact Nat.not_succ_le_self k.1 (Fin.le_def.mp hle)
  obtain ⟨k, hklo, hkhi⟩ := hEx
  refine ⟨k, ?_⟩
  -- Upper/lower bounds on `α_s` and `r_s` across `[T k, T (k+1)]` using monotonicity + `hval_corner_lo/hi`!
  have hα_lo : A_v k.1 - ρ ≤ α_s t := by
    by_cases hk0 : k.1 = 0
    · rw [hk0]
      have h0 : α_s 0 = α₀ := by simp [α_s]
      have hAv0 : A_v 0 = α₀ := by simp [A_v]
      linarith [hα_mono ht0]
    · have hlo := (hval_corner_lo k.1 (by omega) k.2).1
      have hle := hα_mono (show T k.1 - ρ ≤ t by linarith)
      split_ifs at hlo <;> linarith
  have hr_hi : r_s t ≤ R_v k.1 + ρ := by
    by_cases hk0 : k.1 = 0
    · rw [hk0]
      have h0 : r_s 0 = r₀ := by simp [r_s]
      have hRv0 : R_v 0 = r₀ := by simp [R_v]
      linarith [hr_anti ht0]
    · have hlo := (hval_corner_lo k.1 (by omega) k.2).2
      have hle := hr_anti (show T k.1 - ρ ≤ t by linarith)
      split_ifs at hlo <;> linarith
  have hα_hi : α_s t ≤ A_v (k.1 + 1) + ρ := by
    by_cases hkn : k.1 + 1 = n
    · have hTlast : T (n - 1) + ρ ≤ T n := by
        have := hT_gap (n - 1) (by omega); rw [show (n - 1) + 1 = n by omega] at this; linarith
      have hl := hlast (T n) hTlast
      have hTn : T n - T (n - 1) = L ⟨n - 1, by omega⟩ := by
        have := hT_succ (n - 1) (by omega); rw [show (n - 1) + 1 = n by omega] at this; linarith
      have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
      have hAn : A_v n = A_v (n - 1) + (if (n - 1) % 2 = 1 then L ⟨n - 1, by omega⟩ else 0) := by
        dsimp only [A_v]; rw [hrange, Finset.sum_range_succ, dite_eq_left (by omega : n - 1 < n)]; ring
      have hle := hα_mono htN
      rw [hkn]
      split_ifs at hl hAn <;> linarith [hl.1]
    · have hhi := (hval_corner_hi (k.1 + 1) (by omega) (by omega)).1
      have hle := hα_mono (show t ≤ T (k.1 + 1) + ρ by linarith)
      split_ifs at hhi <;> linarith
  have hr_lo : R_v (k.1 + 1) - ρ ≤ r_s t := by
    by_cases hkn : k.1 + 1 = n
    · have hTlast : T (n - 1) + ρ ≤ T n := by
        have := hT_gap (n - 1) (by omega); rw [show (n - 1) + 1 = n by omega] at this; linarith
      have hl := hlast (T n) hTlast
      have hTn : T n - T (n - 1) = L ⟨n - 1, by omega⟩ := by
        have := hT_succ (n - 1) (by omega); rw [show (n - 1) + 1 = n by omega] at this; linarith
      have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
      have hRn : R_v n = R_v (n - 1) - (if (n - 1) % 2 = 0 then L ⟨n - 1, by omega⟩ else 0) := by
        dsimp only [R_v]; rw [hrange, Finset.sum_range_succ, dite_eq_left (by omega : n - 1 < n)]; ring
      have hle := hr_anti htN
      rw [hkn]
      by_cases hodd : (n - 1) % 2 = 1
      · simp [hodd] at hl hRn; linarith [hl.2]
      · have hev : (n - 1) % 2 = 0 := by omega
        simp [hev] at hl hRn; linarith [hl.2]
    · have hhi := (hval_corner_hi (k.1 + 1) (by omega) (by omega)).2
      have hle := hr_anti (show t ≤ T (k.1 + 1) + ρ by linarith)
      split_ifs at hhi <;> linarith
  by_cases hev : k.1 % 2 = 0
  · left
    have hA_eq : A_v (k.1 + 1) = A_v k.1 := by
      dsimp only [A_v]; rw [Finset.sum_range_succ, dite_eq_left k.2]; simp [show k.1 % 2 ≠ 1 by omega]
    rw [hA_eq] at hα_hi
    exact ⟨hev, abs_le.mpr ⟨by linarith, by linarith⟩, hr_lo, hr_hi⟩
  · right
    have hodd : k.1 % 2 = 1 := by omega
    have hR_eq : R_v (k.1 + 1) = R_v k.1 := by
      dsimp only [R_v]; rw [Finset.sum_range_succ, dite_eq_left k.2]; simp [hev]
    rw [hR_eq] at hr_lo
    exact ⟨hodd, abs_le.mpr ⟨by linarith, by linarith⟩, hα_lo, hα_hi⟩

set_option maxHeartbeats 400000 in
/-- **Smooth 90° Quarter-Circle Turn in 2D (`s31c_quarter_turn_2d`)**:
Given `α₀, r₀, t₀ : ℝ` and `L_q > 0`, constructs a unit-speed `C^∞` curve `(α_q, r_q)` with tangent
angle `θ_q(t) = (π / 2) * Real.smoothTransition ((t - t₀) / L_q)`:
- for `t ≤ t₀`: exact horizontal ray `(α₀ + (t - t₀), r₀)` with normal `(0, 1)`;
- for `t ≥ t₀ + L_q`: exact vertical ray `(α₁, r₁ + (t - (t₀ + L_q)))` with normal `(-1, 0)`;
- for `0 < δ_w ≤ 1 / (2 * M_q)`: the normal tube `(t, u) ↦ (α_q t - δ_w * u * sin(θ_q t), r_q t + δ_w * u * cos(θ_q t))`
  has bijective `fderiv` on `ℝ × (-2, 2)`, is globally injective on `ℝ × [-1, 1]`, and satisfies
  `α_q t - δ_w * u * sin(θ_q t) > α₀` strictly for all `t > t₀, |u| ≤ 1`! -/
theorem s31c_quarter_turn_2d (α₀ r₀ t₀ : ℝ) {L_q : ℝ} (hLq : 0 < L_q) :
    let θ_q : ℝ → ℝ := fun t => (Real.pi / 2) * Real.smoothTransition ((t - t₀) / L_q)
    let α_q : ℝ → ℝ := fun t => α₀ + ∫ s in t₀..t, Real.cos (θ_q s)
    let r_q : ℝ → ℝ := fun t => r₀ + ∫ s in t₀..t, Real.sin (θ_q s)
    ∃ M_q : ℝ, 0 < M_q ∧
      ContDiff ℝ ∞ θ_q ∧ ContDiff ℝ ∞ α_q ∧ ContDiff ℝ ∞ r_q ∧
      (∀ t, 0 ≤ deriv θ_q t ∧ deriv θ_q t ≤ M_q) ∧
      (∀ t, 0 ≤ θ_q t ∧ θ_q t ≤ Real.pi / 2) ∧
      (∀ t, HasDerivAt α_q (Real.cos (θ_q t)) t) ∧
      (∀ t, HasDerivAt r_q (Real.sin (θ_q t)) t) ∧
      (∀ t, t ≤ t₀ → θ_q t = 0 ∧ α_q t = α₀ + (t - t₀) ∧ r_q t = r₀) ∧
      (∀ t, t₀ + L_q ≤ t → θ_q t = Real.pi / 2 ∧ α_q t = α_q (t₀ + L_q) ∧
        r_q t = r_q (t₀ + L_q) + (t - (t₀ + L_q))) ∧
      (α₀ ≤ α_q (t₀ + L_q) ∧ α_q (t₀ + L_q) ≤ α₀ + L_q) ∧
      (r₀ ≤ r_q (t₀ + L_q) ∧ r_q (t₀ + L_q) ≤ r₀ + L_q) ∧
      (∀ {δ_w : ℝ}, 0 < δ_w → δ_w ≤ 1 / (4 * M_q) →
        let F_q : Euc 2 → Euc 2 := fun p =>
          WithLp.toLp 2 ![α_q (p 0) - δ_w * (p 1) * Real.sin (θ_q (p 0)),
                          r_q (p 0) + δ_w * (p 1) * Real.cos (θ_q (p 0))]
        ContDiff ℝ ∞ F_q ∧
        (∀ p : Euc 2, |p 1| ≤ 3 / 2 → Function.Bijective (fderiv ℝ F_q p)) ∧
        Set.InjOn F_q {p : Euc 2 | |p 1| ≤ 1} ∧
        (∀ t u : ℝ, t₀ < t → |u| ≤ 1 → α₀ < α_q t - δ_w * u * Real.sin (θ_q t))) := by
  intro θ_q α_q r_q
  have hθ_cd : ContDiff ℝ ∞ θ_q :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const L_q))
  have hθ_bd : ∀ t, 0 ≤ θ_q t ∧ θ_q t ≤ Real.pi / 2 := fun t => by
    dsimp only [θ_q]
    have h0 := Real.smoothTransition.nonneg ((t - t₀) / L_q)
    have h1 := Real.smoothTransition.le_one ((t - t₀) / L_q)
    exact ⟨mul_nonneg (by linarith [Real.pi_pos]) h0, by nlinarith [Real.pi_pos]⟩
  have hθ_zero : ∀ t, t ≤ t₀ → θ_q t = 0 := fun t ht => by
    dsimp only [θ_q]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hLq.le), mul_zero]
  have hθ_pi2 : ∀ t, t₀ + L_q ≤ t → θ_q t = Real.pi / 2 := fun t ht => by
    dsimp only [θ_q]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hLq).mpr (by linarith)), mul_one]
  have hθ_d_nonneg : ∀ t, 0 ≤ deriv θ_q t := fun t => by
    have hmono : Monotone θ_q := fun a b hab =>
      mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hLq.le))
        (by linarith [Real.pi_pos])
    exact hmono.deriv_nonneg
  -- Bound `deriv θ_q t` globally since `deriv θ_q = 0` outside `[t₀, t₀ + L_q]`:
  have hθd_cont : Continuous (deriv θ_q) := (hθ_cd.continuous_deriv (by simp))
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : t₀ ≤ t₀ + L_q))
    hθd_cont.continuousOn
  let M_q : ℝ := max 1 (deriv θ_q t_max)
  have hMq_pos : 0 < M_q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hθ_d_le : ∀ t, deriv θ_q t ≤ M_q := fun t => by
    by_cases hmem : t ∈ Set.Icc t₀ (t₀ + L_q)
    · exact (ht_max hmem).trans (le_max_right _ _)
    · have h0 : deriv θ_q t = 0 := by
        rcases not_and_or.mp hmem with hlt | hgt
        · push Not at hlt
          have hev : θ_q =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => hθ_zero s hs.le
          rw [hev.deriv_eq, deriv_const]
        · push Not at hgt
          have hev : θ_q =ᶠ[𝓝 t] fun _ => Real.pi / 2 :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs => hθ_pi2 s hs.le
          rw [hev.deriv_eq, deriv_const]
      linarith [hMq_pos]
  have ⟨hα_int_cd, hα_int_d⟩ := s31c_contDiff_integral (Real.contDiff_cos.comp hθ_cd) t₀
  have ⟨hr_int_cd, hr_int_d⟩ := s31c_contDiff_integral (Real.contDiff_sin.comp hθ_cd) t₀
  have hα_cd : ContDiff ℝ ∞ α_q := contDiff_const.add hα_int_cd
  have hr_cd : ContDiff ℝ ∞ r_q := contDiff_const.add hr_int_cd
  have hα_d : ∀ t, HasDerivAt α_q (Real.cos (θ_q t)) t := fun t => by simpa [α_q] using (hα_int_d t).const_add α₀
  have hr_d : ∀ t, HasDerivAt r_q (Real.sin (θ_q t)) t := fun t => by simpa [r_q] using (hr_int_d t).const_add r₀
  have hle_t0 : ∀ t, t ≤ t₀ → θ_q t = 0 ∧ α_q t = α₀ + (t - t₀) ∧ r_q t = r₀ := fun t ht => by
    have hca : ∀ s ∈ Set.uIcc t₀ t, Real.cos (θ_q s) = 1 := fun s hs => by
      rw [Set.uIcc_of_ge ht] at hs; rw [hθ_zero s hs.2, Real.cos_zero]
    have hcr : ∀ s ∈ Set.uIcc t₀ t, Real.sin (θ_q s) = 0 := fun s hs => by
      rw [Set.uIcc_of_ge ht] at hs; rw [hθ_zero s hs.2, Real.sin_zero]
    refine ⟨hθ_zero t ht, ?_, ?_⟩
    · dsimp only [α_q]; rw [intervalIntegral.integral_congr hca, intervalIntegral.integral_const]; simp
    · dsimp only [r_q]; rw [intervalIntegral.integral_congr hcr, intervalIntegral.integral_zero, add_zero]
  have hcos_int : ∀ a b : ℝ, IntervalIntegrable (fun s => Real.cos (θ_q s)) MeasureTheory.volume a b := fun a b =>
    (Real.continuous_cos.comp hθ_cd.continuous).intervalIntegrable a b
  have hsin_int : ∀ a b : ℝ, IntervalIntegrable (fun s => Real.sin (θ_q s)) MeasureTheory.volume a b := fun a b =>
    (Real.continuous_sin.comp hθ_cd.continuous).intervalIntegrable a b
  have hge_t1 : ∀ t, t₀ + L_q ≤ t → θ_q t = Real.pi / 2 ∧ α_q t = α_q (t₀ + L_q) ∧
      r_q t = r_q (t₀ + L_q) + (t - (t₀ + L_q)) := fun t ht => by
    have hca : ∀ s ∈ Set.uIcc (t₀ + L_q) t, Real.cos (θ_q s) = 0 := fun s hs => by
      rw [Set.uIcc_of_le ht] at hs; rw [hθ_pi2 s hs.1, Real.cos_pi_div_two]
    have hcr : ∀ s ∈ Set.uIcc (t₀ + L_q) t, Real.sin (θ_q s) = 1 := fun s hs => by
      rw [Set.uIcc_of_le ht] at hs; rw [hθ_pi2 s hs.1, Real.sin_pi_div_two]
    refine ⟨hθ_pi2 t ht, ?_, ?_⟩
    · dsimp only [α_q]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hcos_int t₀ (t₀ + L_q)) (hcos_int (t₀ + L_q) t),
        intervalIntegral.integral_congr hca, intervalIntegral.integral_zero, add_zero]
    · dsimp only [r_q]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hsin_int t₀ (t₀ + L_q)) (hsin_int (t₀ + L_q) t),
        intervalIntegral.integral_congr hcr, intervalIntegral.integral_const]
      simp [add_assoc]
  have hα_end : α₀ ≤ α_q (t₀ + L_q) ∧ α_q (t₀ + L_q) ≤ α₀ + L_q := by
    have hcos_nn : ∀ s ∈ Set.Icc t₀ (t₀ + L_q), 0 ≤ Real.cos (θ_q s) := fun s _ =>
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hθ_bd s).1, Real.pi_pos], (hθ_bd s).2⟩
    have hcos_le1 : ∀ s ∈ Set.Icc t₀ (t₀ + L_q), Real.cos (θ_q s) ≤ 1 := fun s _ => Real.cos_le_one _
    have h1 : 0 ≤ ∫ s in t₀..(t₀ + L_q), Real.cos (θ_q s) :=
      intervalIntegral.integral_nonneg (by linarith : t₀ ≤ t₀ + L_q) hcos_nn
    have h2 := intervalIntegral.integral_mono_on (by linarith : t₀ ≤ t₀ + L_q)
      (hcos_int t₀ (t₀ + L_q)) intervalIntegrable_const hcos_le1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
    exact ⟨by dsimp only [α_q]; linarith, by dsimp only [α_q]; linarith⟩
  have hr_end : r₀ ≤ r_q (t₀ + L_q) ∧ r_q (t₀ + L_q) ≤ r₀ + L_q := by
    have hsin_nn : ∀ s ∈ Set.Icc t₀ (t₀ + L_q), 0 ≤ Real.sin (θ_q s) := fun s _ =>
      Real.sin_nonneg_of_nonneg_of_le_pi (hθ_bd s).1 (by linarith [(hθ_bd s).2, Real.pi_pos])
    have hsin_le1 : ∀ s ∈ Set.Icc t₀ (t₀ + L_q), Real.sin (θ_q s) ≤ 1 := fun s _ => Real.sin_le_one _
    have h1 : 0 ≤ ∫ s in t₀..(t₀ + L_q), Real.sin (θ_q s) :=
      intervalIntegral.integral_nonneg (by linarith : t₀ ≤ t₀ + L_q) hsin_nn
    have h2 := intervalIntegral.integral_mono_on (by linarith : t₀ ≤ t₀ + L_q)
      (hsin_int t₀ (t₀ + L_q)) intervalIntegrable_const hsin_le1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
    exact ⟨by dsimp only [r_q]; linarith, by dsimp only [r_q]; linarith⟩
  refine ⟨M_q, hMq_pos, hθ_cd, hα_cd, hr_cd, fun t => ⟨hθ_d_nonneg t, hθ_d_le t⟩, hθ_bd,
    hα_d, hr_d, hle_t0, hge_t1, hα_end, hr_end, ?_⟩
  intro δ_w hδw0 hδw_le F_q
  have hδMq : δ_w * M_q ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_q)).mp hδw_le
    linarith
  have hFq_cd : ContDiff ℝ ∞ F_q := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (hα_cd.comp hp0).sub ((contDiff_const.mul hp1).mul (Real.contDiff_sin.comp (hθ_cd.comp hp0)))
    · exact (hr_cd.comp hp0).add ((contDiff_const.mul hp1).mul (Real.contDiff_cos.comp (hθ_cd.comp hp0)))
  have hFq_bij : ∀ p : Euc 2, |p 1| ≤ 3 / 2 → Function.Bijective (fderiv ℝ F_q p) := fun p hp1 => by
    suffices hinj : Function.Injective (fderiv ℝ F_q p) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hdiff := hFq_cd.differentiable (by simp) p
    have hFγ : HasDerivAt (fun s : ℝ => F_q (p + s • v)) 0 0 :=
      hv ▸ s31c_hasDerivAt_comp_line hdiff
    have h0 : HasDerivAt (fun s : ℝ => (F_q (p + s • v)) 0) 0 0 := s31c_hasDerivAt_proj hFγ 0
    have h1 : HasDerivAt (fun s : ℝ => (F_q (p + s • v)) 1) 0 0 := s31c_hasDerivAt_proj hFγ 1
    have hp0_d := s31c_hasDerivAt_affine (p 0) (v 0)
    have hp1_d := s31c_hasDerivAt_affine (p 1) (v 1)
    have hθ_at : HasDerivAt θ_q (deriv θ_q (p 0)) (p 0 + (0 : ℝ) * v 0) := by
      simpa using (hθ_cd.differentiable (by simp) (p 0)).hasDerivAt
    have hα_at : HasDerivAt α_q (Real.cos (θ_q (p 0))) (p 0 + (0 : ℝ) * v 0) := by
      simpa using hα_d (p 0)
    have hr_at : HasDerivAt r_q (Real.sin (θ_q (p 0))) (p 0 + (0 : ℝ) * v 0) := by
      simpa using hr_d (p 0)
    have hθ_d' : HasDerivAt (fun s : ℝ => θ_q (p 0 + s * v 0)) (deriv θ_q (p 0) * v 0) 0 :=
      HasDerivAt.comp (h₂ := θ_q) 0 hθ_at hp0_d
    have hα_d' : HasDerivAt (fun s : ℝ => α_q (p 0 + s * v 0)) (Real.cos (θ_q (p 0)) * v 0) 0 :=
      HasDerivAt.comp (h₂ := α_q) 0 hα_at hp0_d
    have hr_d' : HasDerivAt (fun s : ℝ => r_q (p 0 + s * v 0)) (Real.sin (θ_q (p 0)) * v 0) 0 :=
      HasDerivAt.comp (h₂ := r_q) 0 hr_at hp0_d
    have hsin_d' : HasDerivAt (fun s : ℝ => Real.sin (θ_q (p 0 + s * v 0)))
        (Real.cos (θ_q (p 0)) * (deriv θ_q (p 0) * v 0)) 0 :=
      hθ_d'.sin.congr_deriv (by simp)
    have hcos_d' : HasDerivAt (fun s : ℝ => Real.cos (θ_q (p 0 + s * v 0)))
        (-Real.sin (θ_q (p 0)) * (deriv θ_q (p 0) * v 0)) 0 :=
      hθ_d'.cos.congr_deriv (by simp)
    have hd0 : (1 - δ_w * p 1 * deriv θ_q (p 0)) * Real.cos (θ_q (p 0)) * v 0 -
        δ_w * Real.sin (θ_q (p 0)) * v 1 = 0 := by
      have hc := hα_d'.sub ((hp1_d.const_mul δ_w).mul hsin_d')
      have h0' : HasDerivAt (fun s : ℝ => α_q (p 0 + s * v 0) - δ_w * (p 1 + s * v 1) * Real.sin (θ_q (p 0 + s * v 0))) 0 0 :=
        h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [F_q])
      have hu := hc.unique h0'
      simp only [zero_mul, add_zero] at hu; linarith
    have hd1 : (1 - δ_w * p 1 * deriv θ_q (p 0)) * Real.sin (θ_q (p 0)) * v 0 +
        δ_w * Real.cos (θ_q (p 0)) * v 1 = 0 := by
      have hc := hr_d'.add ((hp1_d.const_mul δ_w).mul hcos_d')
      have h1' : HasDerivAt (fun s : ℝ => r_q (p 0 + s * v 0) + δ_w * (p 1 + s * v 1) * Real.cos (θ_q (p 0 + s * v 0))) 0 0 :=
        h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [F_q])
      have hu := hc.unique h1'
      simp only [zero_mul, add_zero] at hu; linarith
    have hcs := Real.cos_sq_add_sin_sq (θ_q (p 0))
    have hfac_pos : 0 < 1 - δ_w * p 1 * deriv θ_q (p 0) := by
      have h1 : |p 1 * deriv θ_q (p 0)| ≤ (3 / 2) * M_q := by
        rw [abs_mul, abs_of_nonneg (hθ_d_nonneg (p 0))]
        exact mul_le_mul hp1 (hθ_d_le (p 0)) (hθ_d_nonneg (p 0)) (by norm_num)
      have h2 := (abs_le.mp h1).2
      nlinarith [hδw0, hδMq]
    have hv0 : v 0 = 0 := by
      have h : (1 - δ_w * p 1 * deriv θ_q (p 0)) * v 0 = 0 := by
        linear_combination Real.cos (θ_q (p 0)) * hd0 + Real.sin (θ_q (p 0)) * hd1 -
          (1 - δ_w * p 1 * deriv θ_q (p 0)) * v 0 * hcs
      exact (mul_eq_zero.mp h).resolve_left hfac_pos.ne'
    have hv1 : v 1 = 0 := by
      have h : δ_w * v 1 = 0 := by
        linear_combination -Real.sin (θ_q (p 0)) * hd0 + Real.cos (θ_q (p 0)) * hd1 -
          (δ_w * v 1) * hcs
      exact (mul_eq_zero.mp h).resolve_left hδw0.ne'
    ext i; fin_cases i; exact hv0; exact hv1
  -- Global injectivity of `F_q` on `{|p 1| ≤ 1}` via midpoint angle `θ_mid = (θ_q t₁ + θ_q t₂) / 2`!
  have hFq_inj : Set.InjOn F_q {p : Euc 2 | |p 1| ≤ 1} := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h0 := congrArg (fun v : Euc 2 => v 0) hEq
    have h1 := congrArg (fun v : Euc 2 => v 1) hEq
    simp only [F_q, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have htime_eq : p₁ 0 = p₂ 0 := by
      suffices hle : ∀ (a b : Euc 2), |a 1| ≤ 1 → |b 1| ≤ 1 → a 0 ≤ b 0 →
          α_q (a 0) - δ_w * a 1 * Real.sin (θ_q (a 0)) = α_q (b 0) - δ_w * b 1 * Real.sin (θ_q (b 0)) →
          r_q (a 0) + δ_w * a 1 * Real.cos (θ_q (a 0)) = r_q (b 0) + δ_w * b 1 * Real.cos (θ_q (b 0)) →
          a 0 = b 0 by
        rcases le_total (p₁ 0) (p₂ 0) with h | h
        · exact hle p₁ p₂ hp₁ hp₂ h h0 h1
        · exact (hle p₂ p₁ hp₂ hp₁ h h0.symm h1.symm).symm
      intro a b ha hb hab heq0 heq1
      set θm : ℝ := (θ_q (a 0) + θ_q (b 0)) / 2
      have hθ_mono : Monotone θ_q := fun x y hxy =>
        mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hLq.le))
          (by linarith [Real.pi_pos])
      have hΔ_bd : θ_q (b 0) - θ_q (a 0) ≤ M_q * (b 0 - a 0) := by
        have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
          (fun x _ => (hθ_cd.differentiable (by simp) x))
          (fun x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hθ_d_nonneg x)]; exact hθ_d_le x)
          convex_univ (mem_univ (a 0)) (mem_univ (b 0))
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hθ_mono hab)),
          abs_of_nonneg (sub_nonneg.mpr hab)] at hlip
        exact hlip
      -- LHS = `(α_q b - α_q a) * cos θm + (r_q b - r_q a) * sin θm = ∫_{a 0}^{b 0} cos(θ_q s - θm) ds ≥ (1/2) * (b 0 - a 0)`:
      have hLHS_eq : (α_q (b 0) - α_q (a 0)) * Real.cos θm + (r_q (b 0) - r_q (a 0)) * Real.sin θm =
          ∫ s in (a 0)..(b 0), Real.cos (θ_q s - θm) := by
        have hαsub : α_q (b 0) - α_q (a 0) = ∫ s in (a 0)..(b 0), Real.cos (θ_q s) := by
          dsimp only [α_q]
          have h := intervalIntegral.integral_add_adjacent_intervals (hcos_int t₀ (a 0)) (hcos_int (a 0) (b 0))
          linarith
        have hrsub : r_q (b 0) - r_q (a 0) = ∫ s in (a 0)..(b 0), Real.sin (θ_q s) := by
          dsimp only [r_q]
          have h := intervalIntegral.integral_add_adjacent_intervals (hsin_int t₀ (a 0)) (hsin_int (a 0) (b 0))
          linarith
        rw [hαsub, hrsub, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
          ← intervalIntegral.integral_add
            ((hcos_int _ _).mul_const _)
            ((hsin_int _ _).mul_const _)]
        refine intervalIntegral.integral_congr fun s _ => (Real.cos_sub (θ_q s) θm).symm
      have hLHS_ge : (1 / 2 : ℝ) * (b 0 - a 0) ≤ ∫ s in (a 0)..(b 0), Real.cos (θ_q s - θm) := by
        have hpt : ∀ s ∈ Set.Icc (a 0) (b 0), (1 / 2 : ℝ) ≤ Real.cos (θ_q s - θm) := fun s hs => by
          have h1 : θ_q (a 0) ≤ θ_q s := hθ_mono hs.1
          have h2 : θ_q s ≤ θ_q (b 0) := hθ_mono hs.2
          have habs : |θ_q s - θm| ≤ Real.pi / 4 := by
            dsimp only [θm]
            rw [abs_le]; constructor <;> linarith [(hθ_bd (a 0)).1, (hθ_bd (b 0)).2]
          have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos (θ_q s - θm) := by
            rw [← Real.cos_abs (θ_q s - θm)]
            exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, (habs.trans (by linarith [Real.pi_pos]))⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
          rw [Real.cos_pi_div_four] at hcos_ge
          have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          nlinarith [Real.sqrt_nonneg 2]
        have hcos_sub_int : IntervalIntegrable (fun s => Real.cos (θ_q s - θm)) MeasureTheory.volume (a 0) (b 0) :=
          (Real.continuous_cos.comp (hθ_cd.continuous.sub continuous_const)).intervalIntegrable (a 0) (b 0)
        have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const hcos_sub_int hpt
        rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
      -- RHS = `δ_w * (a 1 + b 1) * sin((θ_q b - θ_q a) / 2)` has `|RHS| ≤ δ_w * (θ_q b - θ_q a) ≤ (1/4) * (b 0 - a 0)`:
      have hRHS_eq : (α_q (b 0) - α_q (a 0)) * Real.cos θm + (r_q (b 0) - r_q (a 0)) * Real.sin θm =
          δ_w * (b 1 + a 1) * Real.sin ((θ_q (b 0) - θ_q (a 0)) / 2) := by
        have hda : α_q (b 0) - α_q (a 0) = δ_w * b 1 * Real.sin (θ_q (b 0)) - δ_w * a 1 * Real.sin (θ_q (a 0)) := by linarith
        have hdr : r_q (b 0) - r_q (a 0) = δ_w * a 1 * Real.cos (θ_q (a 0)) - δ_w * b 1 * Real.cos (θ_q (b 0)) := by linarith
        rw [hda, hdr]
        have hsin1 : Real.sin (θ_q (b 0) - θm) = Real.sin ((θ_q (b 0) - θ_q (a 0)) / 2) := by
          congr 1; dsimp only [θm]; ring
        have hsin2 : Real.sin (θm - θ_q (a 0)) = Real.sin ((θ_q (b 0) - θ_q (a 0)) / 2) := by
          congr 1; dsimp only [θm]; ring
        rw [Real.sin_sub] at hsin1 hsin2
        linear_combination δ_w * b 1 * hsin1 + δ_w * a 1 * hsin2
      have hsin_le : |Real.sin ((θ_q (b 0) - θ_q (a 0)) / 2)| ≤ (θ_q (b 0) - θ_q (a 0)) / 2 := by
        have hnn : 0 ≤ (θ_q (b 0) - θ_q (a 0)) / 2 := by linarith [hθ_mono hab]
        simpa [abs_of_nonneg hnn] using Real.abs_sin_le_abs (x := (θ_q (b 0) - θ_q (a 0)) / 2)
      have hab_sum : |b 1 + a 1| ≤ 2 := (abs_add_le _ _).trans (by linarith)
      have hRHS_le : (α_q (b 0) - α_q (a 0)) * Real.cos θm + (r_q (b 0) - r_q (a 0)) * Real.sin θm ≤
          (1 / 4 : ℝ) * (b 0 - a 0) := by
        rw [hRHS_eq]
        have h1 : δ_w * (b 1 + a 1) * Real.sin ((θ_q (b 0) - θ_q (a 0)) / 2) ≤
            δ_w * |b 1 + a 1| * |Real.sin ((θ_q (b 0) - θ_q (a 0)) / 2)| := by
          have := le_abs_self (δ_w * (b 1 + a 1) * Real.sin ((θ_q (b 0) - θ_q (a 0)) / 2))
          rwa [abs_mul, abs_mul, abs_of_pos hδw0] at this
        have h2 : δ_w * |b 1 + a 1| * |Real.sin ((θ_q (b 0) - θ_q (a 0)) / 2)| ≤
            δ_w * 2 * ((θ_q (b 0) - θ_q (a 0)) / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hab_sum hδw0.le) hsin_le (abs_nonneg _) (by positivity)
        have h3 : δ_w * 2 * ((θ_q (b 0) - θ_q (a 0)) / 2) = δ_w * (θ_q (b 0) - θ_q (a 0)) := by ring
        have h4 : δ_w * (θ_q (b 0) - θ_q (a 0)) ≤ δ_w * (M_q * (b 0 - a 0)) :=
          mul_le_mul_of_nonneg_left hΔ_bd hδw0.le
        have h5 : δ_w * M_q * (b 0 - a 0) ≤ (1 / 4 : ℝ) * (b 0 - a 0) :=
          mul_le_mul_of_nonneg_right hδMq (sub_nonneg.mpr hab)
        linarith [h1, h2, h3, h4, h5]
      linarith [hLHS_eq, hLHS_ge, hRHS_le]
    rw [htime_eq] at h0 h1
    have hdiff_s : δ_w * (p₁ 1 - p₂ 1) * Real.sin (θ_q (p₂ 0)) = 0 := by linarith
    have hdiff_c : δ_w * (p₁ 1 - p₂ 1) * Real.cos (θ_q (p₂ 0)) = 0 := by linarith
    have hsq0 : (δ_w * (p₁ 1 - p₂ 1)) ^ 2 = 0 := by
      linear_combination (δ_w * (p₁ 1 - p₂ 1)) * Real.sin (θ_q (p₂ 0)) * hdiff_s +
        (δ_w * (p₁ 1 - p₂ 1)) * Real.cos (θ_q (p₂ 0)) * hdiff_c -
        (δ_w * (p₁ 1 - p₂ 1)) ^ 2 * Real.cos_sq_add_sin_sq (θ_q (p₂ 0))
    have hp1_eq : p₁ 1 = p₂ 1 := by
      have := (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).resolve_left hδw0.ne'; linarith
    ext i; fin_cases i; exact htime_eq; exact hp1_eq
  -- Strict positivity `α_q t - δ_w * u * sin(θ_q t) > α₀` for `t > t₀, |u| ≤ 1`:
  have hgt_α0 : ∀ t u : ℝ, t₀ < t → |u| ≤ 1 → α₀ < α_q t - δ_w * u * Real.sin (θ_q t) := fun t u ht hu => by
    -- By FTC: `sin (θ_q t) = ∫_{t₀}^t deriv θ_q s * cos (θ_q s) ds`, so
    -- `α_q t - α₀ - δ_w * u * sin (θ_q t) = ∫_{t₀}^t (1 - δ_w * u * deriv θ_q s) * cos (θ_q s) ds > 0`!
    have hsin_ftc : Real.sin (θ_q t) = ∫ s in t₀..t, deriv θ_q s * Real.cos (θ_q s) := by
      have hd : ∀ s ∈ Set.uIcc t₀ t, HasDerivAt (fun x => Real.sin (θ_q x)) (deriv θ_q s * Real.cos (θ_q s)) s := fun s _ =>
        ((hθ_cd.differentiable (by simp) s).hasDerivAt).sin.congr_deriv (by ring)
      have hcont : Continuous (fun s => deriv θ_q s * Real.cos (θ_q s)) :=
        hθd_cont.mul (Real.continuous_cos.comp hθ_cd.continuous)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable t₀ t)
      rw [hθ_zero t₀ le_rfl, Real.sin_zero, sub_zero] at h
      exact h.symm
    have hdiff_int : α_q t - δ_w * u * Real.sin (θ_q t) - α₀ =
        ∫ s in t₀..t, (1 - δ_w * u * deriv θ_q s) * Real.cos (θ_q s) := by
      dsimp only [α_q]
      have hmul_int : IntervalIntegrable (fun s => δ_w * u * (deriv θ_q s * Real.cos (θ_q s))) MeasureTheory.volume t₀ t :=
        (continuous_const.mul (hθd_cont.mul (Real.continuous_cos.comp hθ_cd.continuous))).intervalIntegrable t₀ t
      rw [hsin_ftc, ← intervalIntegral.integral_const_mul,
        show (α₀ + ∫ s in t₀..t, Real.cos (θ_q s)) - (∫ x in t₀..t, δ_w * u * (deriv θ_q x * Real.cos (θ_q x))) - α₀ =
          (∫ s in t₀..t, Real.cos (θ_q s)) - ∫ x in t₀..t, δ_w * u * (deriv θ_q x * Real.cos (θ_q x)) by ring,
        ← intervalIntegral.integral_sub (hcos_int t₀ t) hmul_int]
      have hcongr : ∀ s ∈ Set.uIcc t₀ t, Real.cos (θ_q s) - δ_w * u * (deriv θ_q s * Real.cos (θ_q s)) =
          (1 - δ_w * u * deriv θ_q s) * Real.cos (θ_q s) := fun s _ => by ring
      exact intervalIntegral.integral_congr hcongr
    -- Show integral is strictly positive since integrand ≥ (1/2) * cos(θ_q s) ≥ 0 and cos(θ_q t₀) = 1 > 0!
    have hcont_g : Continuous (fun s => (1 - δ_w * u * deriv θ_q s) * Real.cos (θ_q s)) :=
      (continuous_const.sub (continuous_const.mul hθd_cont)).mul (Real.continuous_cos.comp hθ_cd.continuous)
    have hg_nn : ∀ s ∈ Set.Icc t₀ t, 0 ≤ (1 - δ_w * u * deriv θ_q s) * Real.cos (θ_q s) := fun s _ => by
      have hfac : 1 / 2 ≤ 1 - δ_w * u * deriv θ_q s := by
        have h1 : |u * deriv θ_q s| ≤ M_q := by
          rw [abs_mul, abs_of_nonneg (hθ_d_nonneg s)]
          exact (mul_le_mul hu (hθ_d_le s) (hθ_d_nonneg s) zero_le_one).trans (by linarith)
        nlinarith [(abs_le.mp h1).2, hδw0, hδMq]
      have hc_nn : 0 ≤ Real.cos (θ_q s) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hθ_bd s).1, Real.pi_pos], (hθ_bd s).2⟩
      exact mul_nonneg (by linarith) hc_nn
    have hg_t0_pos : 0 < (1 - δ_w * u * deriv θ_q t₀) * Real.cos (θ_q t₀) := by
      rw [hθ_zero t₀ le_rfl, Real.cos_zero, mul_one]
      have h1 : |u * deriv θ_q t₀| ≤ M_q := by
        rw [abs_mul, abs_of_nonneg (hθ_d_nonneg t₀)]
        exact (mul_le_mul hu (hθ_d_le t₀) (hθ_d_nonneg t₀) zero_le_one).trans (by linarith)
      nlinarith [(abs_le.mp h1).2, hδw0, hδMq]
    have hpos_int : 0 < ∫ s in t₀..t, (1 - δ_w * u * deriv θ_q s) * Real.cos (θ_q s) :=
      intervalIntegral.integral_pos ht hcont_g.continuousOn (fun s hs => hg_nn s (Set.Ioc_subset_Icc_self hs))
        ⟨t₀, Set.left_mem_Icc.mpr ht.le, hg_t0_pos⟩
    linarith
  exact ⟨hFq_cd, hFq_bij, hFq_inj, hgt_α0⟩

end SmoothStaircaseAndTurn

#print axioms s31cMerTubeChart4D_injOn
#print axioms s31cMerTubeChart4D_bij_fderiv
#print axioms s31c_merTube4D_of_3D
#print axioms s31c_smooth_staircase_2d
#print axioms s31c_quarter_turn_2d

end Poincare4DModern.Core
