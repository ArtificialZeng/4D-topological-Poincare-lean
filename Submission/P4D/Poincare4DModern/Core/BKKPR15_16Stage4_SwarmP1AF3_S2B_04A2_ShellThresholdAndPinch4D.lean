import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04A1_ShellMidCharts4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` — Module S2B_04A2: Pinched Shell-Torus Charts & Stage-1 Shell Threshold
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04A2_ShellThresholdAndPinch4D`)

Provides the two geometric upgrades on top of `S2B_04A1`:
1. **Circle Pinch Diffeomorphism (`s2bPinch2D`, `s2bPinchTorus`, `s2bShellPinched`)**:
   - `s2bPinch2D y := rotAngle2D ((1 / 2) * (y 1 / ‖y‖)) y` is a smooth, norm-preserving,
     orientation-preserving diffeomorphism of `Euc 2 \ {0}` fixing `±e₀` and pinching the `[-1/8, 1/8]`
     arc around `-e₀` into `[-5/64, 5/64]` (`|t - (1/2) sin t| ≤ (5/8) |t|`).
   - `s2bShellPinched := s2bShellMid ∘ s2bPinchTorus` has the **exact same image** on
     `swarmFullThickTorus4D` as `s2bShellMid` (inheriting every disjointness lemma verbatim!), agrees
     at `torusChordMap 0`, satisfies `hT_flip`, AND maps `torusBasisAMap p` for ALL `p : attachingRegion`
     (`‖p.1.2‖ ≤ 1`) strictly inside the interior `{‖w_B‖ ≤ 13/16 < 7/8}` of the opposite cap's
     `StandardHandle`!
2. **Lifted Stage-1 Shell Threshold (`s2b_stage1Shell_threshold`)**:
   Lifts `G ∘ s2bShellPinched isB` into ANY manifold Stage-1 torus chart `(G, UG)` via
   `r2b_injOn_open_nhds_of_compact`, yielding `ContMDiffOn ∞`, bijective `fderiv`, `InjOn`,
   disjointness from `G '' modelPuncturedTorus4D` and any closed `Z_cl`, and control diameter.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

/-! ## Section 1: Circle Pinch Diffeomorphism (`s2bPinch2D` & `s2bPinchTorus`) -/

section CirclePinchS2B

/-- Scalar angle diffeomorphism `f(α) = α + (1 / 2) sin α` on `ℝ`. -/
def s2bPinchAngle (α : ℝ) : ℝ := α + (1 / 2 : ℝ) * Real.sin α

lemma s2bPinchAngle_hasDerivAt (α : ℝ) :
    HasDerivAt s2bPinchAngle (1 + (1 / 2 : ℝ) * Real.cos α) α := by
  unfold s2bPinchAngle
  exact (hasDerivAt_id α).add ((Real.hasDerivAt_sin α).const_mul (1 / 2 : ℝ))

lemma s2bPinchAngle_deriv_pos (α : ℝ) : (1 / 2 : ℝ) ≤ 1 + (1 / 2 : ℝ) * Real.cos α := by
  linarith [Real.neg_one_le_cos α]

lemma s2bPinchAngle_strictMono : StrictMono s2bPinchAngle :=
  strictMono_of_deriv_pos fun α => by
    rw [(s2bPinchAngle_hasDerivAt α).deriv]; linarith [s2bPinchAngle_deriv_pos α]

lemma s2bPinchAngle_add_int_two_pi (α : ℝ) (k : ℤ) :
    s2bPinchAngle (α + k * (2 * Real.pi)) = s2bPinchAngle α + k * (2 * Real.pi) := by
  unfold s2bPinchAngle
  rw [Real.sin_add_int_mul_two_pi]; ring

lemma s2bPinchAngle_surjective : Function.Surjective s2bPinchAngle := fun y => by
  have hcont : Continuous s2bPinchAngle :=
    continuous_id.add (continuous_const.mul Real.continuous_sin)
  have hlo : s2bPinchAngle (y - 1) ≤ y := by
    unfold s2bPinchAngle; linarith [Real.sin_le_one (y - 1)]
  have hhi : y ≤ s2bPinchAngle (y + 1) := by
    unfold s2bPinchAngle; linarith [Real.neg_one_le_sin (y + 1)]
  obtain ⟨α, _, hα⟩ := intermediate_value_Icc (by linarith : y - 1 ≤ y + 1) hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨α, hα⟩

/-- Exact pinch contraction bound: `|t - (1 / 2) sin t| ≤ (5 / 8) * |t|` for `|t| ≤ 1 / 8`. -/
lemma s2b_pinch_anti_angle_bound {t : ℝ} (ht : |t| ≤ 1 / 8) :
    |t - (1 / 2 : ℝ) * Real.sin t| ≤ (5 / 8 : ℝ) * |t| := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 8 → (3 / 4 : ℝ) * x ≤ Real.sin x := fun x hx0 hx8 => by
    let h (s : ℝ) : ℝ := Real.sin s - (3 / 4 : ℝ) * s
    have hmono : MonotoneOn h (Set.Icc 0 (1 / 8)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 8))
        (Real.continuous_sin.sub (continuous_const.mul continuous_id)).continuousOn
        (fun s _ => ((Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).const_mul (3 / 4 : ℝ))).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hhd : HasDerivAt h (Real.cos s - (3 / 4 : ℝ) * 1) s :=
        (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).const_mul (3 / 4 : ℝ))
      rw [hhd.deriv]
      have hcos : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
        have := Real.cos_two_mul (s / 2)
        have hcs := Real.cos_sq_add_sin_sq (s / 2)
        rw [show 2 * (s / 2) = s by ring] at this; linarith
      have hsin_half : |Real.sin (s / 2)| ≤ |s / 2| := Real.abs_sin_le_abs
      have hs2 : Real.sin (s / 2) ^ 2 ≤ (s / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (s / 2)), ← sq_abs (s / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_half 2
      have hs_sq : (s / 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
        have hs1 := (interior_Icc (a := (0 : ℝ)) (b := 1 / 8) ▸ hs).1
        have hs2' := (interior_Icc (a := (0 : ℝ)) (b := 1 / 8) ▸ hs).2
        nlinarith
      linarith
    have h0le := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx8⟩ hx0
    dsimp only [h] at h0le; simp only [Real.sin_zero, mul_zero, sub_zero] at h0le; linarith
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht ⊢
    have h1 := hnonneg t ht0 ht
    have h2 : Real.sin t ≤ t := Real.sin_le ht0
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hnt0 : 0 ≤ -t := neg_nonneg.mpr ht0
    rw [abs_of_nonpos ht0] at ht ⊢
    have h1 := hnonneg (-t) hnt0 ht
    have h2 : Real.sin (-t) ≤ -t := Real.sin_le hnt0
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_nonpos (by linarith)]; linarith

private lemma s2b_exists_angle_of_unit {u : Euc 2} (hu : ‖u‖ = 1) :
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

/-- Smooth, norm-preserving 2D pinch diffeomorphism on `Euc 2 \ {0}` fixing `±e₀`. -/
def s2bPinch2D (y : Euc 2) : Euc 2 :=
  rotAngle2D ((1 / 2 : ℝ) * (y 1 / ‖y‖)) y

lemma norm_s2bPinch2D (y : Euc 2) : ‖s2bPinch2D y‖ = ‖y‖ :=
  norm_rotAngle2D _ y

lemma s2bPinch2D_smul {c : ℝ} (hc : 0 < c) (y : Euc 2) :
    s2bPinch2D (c • y) = c • s2bPinch2D y := by
  unfold s2bPinch2D
  have hrat : (c • y) 1 / ‖c • y‖ = y 1 / ‖y‖ := by
    rw [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hc.le, mul_div_mul_left _ _ hc.ne']
  rw [hrat]
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

lemma s2bPinch2D_baseE0 : s2bPinch2D torusBaseE0 = torusBaseE0 := by
  unfold s2bPinch2D; simp [torusBaseE0, rotAngle2D]

lemma s2bPinch2D_rotAngle2D_base (α : ℝ) :
    s2bPinch2D (rotAngle2D α torusBaseE0) = rotAngle2D (s2bPinchAngle α) torusBaseE0 := by
  unfold s2bPinch2D s2bPinchAngle
  have hnorm : ‖rotAngle2D α torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have h1 : (rotAngle2D α torusBaseE0) 1 = Real.sin α := by simp [rotAngle2D, torusBaseE0]
  rw [hnorm, div_one, h1]
  ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, Real.cos_add, Real.sin_add] <;> ring

lemma s2bPinch2D_rotAngle2D_anti (t : ℝ) :
    s2bPinch2D (rotAngle2D t torusAntiE0) = rotAngle2D (t - (1 / 2 : ℝ) * Real.sin t) torusAntiE0 := by
  unfold s2bPinch2D
  have hnorm : ‖rotAngle2D t torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have h1 : (rotAngle2D t torusAntiE0) 1 = -Real.sin t := by simp [rotAngle2D_torusAntiE0]
  rw [hnorm, div_one, h1]
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_sub, Real.sin_sub, Real.cos_neg, Real.sin_neg] <;> ring

lemma s2bPinch2D_injOn : Set.InjOn s2bPinch2D {y : Euc 2 | y ≠ 0} := by
  intro y₁ hy₁ y₂ hy₂ hEq
  have hn1 : 0 < ‖y₁‖ := norm_pos_iff.mpr hy₁
  have hnorm : ‖y₁‖ = ‖y₂‖ := by rw [← norm_s2bPinch2D y₁, hEq, norm_s2bPinch2D y₂]
  set r := ‖y₁‖
  set u₁ := r⁻¹ • y₁; set u₂ := r⁻¹ • y₂
  have hu₁ : ‖u₁‖ = 1 := by dsimp [u₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le), inv_mul_cancel₀ hn1.ne']
  have hu₂ : ‖u₂‖ = 1 := by dsimp [u₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le), ← hnorm, inv_mul_cancel₀ hn1.ne']
  have hEq_u : s2bPinch2D u₁ = s2bPinch2D u₂ := by
    dsimp [u₁, u₂]; rw [s2bPinch2D_smul (inv_pos.mpr hn1), s2bPinch2D_smul (inv_pos.mpr hn1), hEq]
  obtain ⟨α₁, hα₁⟩ := s2b_exists_angle_of_unit hu₁
  obtain ⟨α₂, hα₂⟩ := s2b_exists_angle_of_unit hu₂
  rw [hα₁, hα₂, s2bPinch2D_rotAngle2D_base, s2bPinch2D_rotAngle2D_base] at hEq_u
  have hcos : Real.cos (s2bPinchAngle α₁) = Real.cos (s2bPinchAngle α₂) := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 0) hEq_u
  have hsin : Real.sin (s2bPinchAngle α₁) = Real.sin (s2bPinchAngle α₂) := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 1) hEq_u
  have hcos1 : Real.cos (s2bPinchAngle α₁ - s2bPinchAngle α₂) = Real.cos 0 := by
    rw [Real.cos_zero, Real.cos_sub, ← hcos, ← hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.mp hcos1
  have ⟨m, hm⟩ : ∃ m : ℤ, s2bPinchAngle α₁ - s2bPinchAngle α₂ = m * (2 * Real.pi) := by
    rcases hk with h | h
    · refine ⟨-k, ?_⟩; push_cast; linarith
    · refine ⟨k, ?_⟩; linarith
  have hfeq : s2bPinchAngle α₁ = s2bPinchAngle (α₂ + m * (2 * Real.pi)) := by
    rw [s2bPinchAngle_add_int_two_pi]; linarith
  have hαeq : α₁ = α₂ + m * (2 * Real.pi) := s2bPinchAngle_strictMono.injective hfeq
  have hu_eq : u₁ = u₂ := by
    rw [hα₁, hα₂, hαeq]
    ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hy_eq : r • u₁ = r • u₂ := congrArg (r • ·) hu_eq
  dsimp only [u₁, u₂] at hy_eq
  rwa [smul_smul, smul_smul, mul_inv_cancel₀ hn1.ne', one_smul, one_smul] at hy_eq

lemma s2bPinch2D_surj_sphere {v : Euc 2} (hv : ‖v‖ = 1) :
    ∃ u : Euc 2, ‖u‖ = 1 ∧ s2bPinch2D u = v := by
  obtain ⟨β, rfl⟩ := s2b_exists_angle_of_unit hv
  obtain ⟨α, hα⟩ := s2bPinchAngle_surjective β
  exact ⟨rotAngle2D α torusBaseE0, by rw [norm_rotAngle2D, norm_torusBaseE0], by
    rw [s2bPinch2D_rotAngle2D_base, hα]⟩

lemma contDiffOn_s2bPinch2D : ContDiffOn ℝ ∞ s2bPinch2D {y : Euc 2 | y ≠ 0} := by
  have hnorm : ContDiffOn ℝ ∞ (fun y : Euc 2 => ‖y‖) {y : Euc 2 | y ≠ 0} :=
    fun y hy => (contDiffAt_norm ℝ hy).contDiffWithinAt
  have hθ : ContDiffOn ℝ ∞ (fun y : Euc 2 => (1 / 2 : ℝ) * (y 1 / ‖y‖)) {y : Euc 2 | y ≠ 0} :=
    contDiffOn_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn).div hnorm
      fun y hy => norm_ne_zero_iff.mpr hy)
  have hc := Real.contDiff_cos.comp_contDiffOn hθ
  have hs := Real.contDiff_sin.comp_contDiffOn hθ
  have hp0 : ContDiffOn ℝ ∞ (fun y : Euc 2 => y 0) {y : Euc 2 | y ≠ 0} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ ∞ (fun y : Euc 2 => y 1) {y : Euc 2 | y ≠ 0} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hEq : s2bPinch2D = fun y => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
      match i with
      | ⟨0, _⟩ => Real.cos ((1 / 2 : ℝ) * (y 1 / ‖y‖)) * y 0 - Real.sin ((1 / 2 : ℝ) * (y 1 / ‖y‖)) * y 1
      | ⟨1, _⟩ => Real.sin ((1 / 2 : ℝ) * (y 1 / ‖y‖)) * y 0 + Real.cos ((1 / 2 : ℝ) * (y 1 / ‖y‖)) * y 1) := by
    funext y; ext i; fin_cases i <;> simp [s2bPinch2D, rotAngle2D]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
  fin_cases i
  · exact (hc.mul hp0).sub (hs.mul hp1)
  · exact (hs.mul hp0).add (hc.mul hp1)

lemma s2bPinch2D_bijective_fderiv {y : Euc 2} (hy : y ≠ 0) :
    Function.Bijective (fderiv ℝ s2bPinch2D y) := by
  have hopen : IsOpen {x : Euc 2 | x ≠ 0} := isOpen_ne
  have hdiff : DifferentiableAt ℝ s2bPinch2D y :=
    (contDiffOn_s2bPinch2D.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by simp)
  set r := ‖y‖
  have hr : 0 < r := norm_pos_iff.mpr hy
  set u := r⁻¹ • y
  have hu : ‖u‖ = 1 := by dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  obtain ⟨α, hα⟩ := s2b_exists_angle_of_unit hu
  have hy_eq : y = r • rotAngle2D α torusBaseE0 := by
    rw [← hα]; dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  -- Radial derivative: `d(s2bPinch2D)(y) u = rotAngle2D (f α) e₀`.
  let γ₁ : ℝ → Euc 2 := fun t => (r + t) • u
  have hγ₁0 : γ₁ 0 = y := by dsimp [γ₁, u]; rw [add_zero, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hγ₁d : HasDerivAt γ₁ u 0 := by
    simpa [γ₁] using ((hasDerivAt_id (0 : ℝ)).const_add r).smul_const u
  have hcomp₁ : (s2bPinch2D ∘ γ₁) =ᶠ[𝓝 (0 : ℝ)] fun t => (r + t) • rotAngle2D (s2bPinchAngle α) torusBaseE0 := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (-r : ℝ) < 0 by linarith)] with t ht
    change s2bPinch2D ((r + t) • u) = _
    rw [s2bPinch2D_smul (by linarith [show -r < t from ht]), hα, s2bPinch2D_rotAngle2D_base]
  have hd₁ : fderiv ℝ s2bPinch2D y u = rotAngle2D (s2bPinchAngle α) torusBaseE0 := by
    have hfat : HasFDerivAt s2bPinch2D (fderiv ℝ s2bPinch2D y) (γ₁ 0) := by rw [hγ₁0]; exact hdiff.hasFDerivAt
    have h1 := hfat.comp_hasDerivAt 0 hγ₁d
    have h2 : HasDerivAt (fun t : ℝ => (r + t) • rotAngle2D (s2bPinchAngle α) torusBaseE0)
        (rotAngle2D (s2bPinchAngle α) torusBaseE0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add r).smul_const (rotAngle2D (s2bPinchAngle α) torusBaseE0)
    exact h1.unique (h2.congr_of_eventuallyEq hcomp₁)
  -- Angular derivative: `d(s2bPinch2D)(y) u⊥ = f'(α) • (rotAngle2D (f α) e₀)⊥`.
  let uPerp : Euc 2 := WithLp.toLp 2 ![-Real.sin α, Real.cos α]
  let vPerp : Euc 2 := WithLp.toLp 2 ![-Real.sin (s2bPinchAngle α), Real.cos (s2bPinchAngle α)]
  let rotCurve (s : ℝ) : Euc 2 := rotAngle2D s torusBaseE0
  have hrot_deriv (s : ℝ) : HasDerivAt rotCurve (WithLp.toLp 2 ![-Real.sin s, Real.cos s]) s := by
    let e0 : Euc 2 := WithLp.toLp 2 ![1, 0]
    let e1 : Euc 2 := WithLp.toLp 2 ![0, 1]
    have hEq : rotCurve = fun t => Real.cos t • e0 + Real.sin t • e1 := by
      funext t; ext i; fin_cases i <;> simp [rotCurve, rotAngle2D, torusBaseE0, e0, e1]
    have hEq' : (-Real.sin s) • e0 + Real.cos s • e1 = WithLp.toLp 2 ![-Real.sin s, Real.cos s] := by
      ext i; fin_cases i <;> simp [e0, e1]
    rw [hEq, ← hEq']
    exact ((Real.hasDerivAt_cos s).smul_const e0).add ((Real.hasDerivAt_sin s).smul_const e1)
  let γ₂ : ℝ → Euc 2 := fun t => r • rotCurve (α + t)
  have hγ₂0 : γ₂ 0 = y := by dsimp [γ₂, rotCurve]; rw [add_zero, hy_eq]
  have hγ₂d : HasDerivAt γ₂ (r • uPerp) 0 := by
    have h1 := (hrot_deriv (α + 0)).scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add α)
    have h2 := (r • ContinuousLinearMap.id ℝ (Euc 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    simpa [γ₂, uPerp, Function.comp_def] using h2
  have hcomp₂ : (s2bPinch2D ∘ γ₂) = fun t => r • rotCurve (s2bPinchAngle (α + t)) := by
    funext t; change s2bPinch2D (r • rotAngle2D (α + t) torusBaseE0) = _
    rw [s2bPinch2D_smul hr, s2bPinch2D_rotAngle2D_base]
  have hd₂ : fderiv ℝ s2bPinch2D y (r • uPerp) = (r * (1 + (1 / 2 : ℝ) * Real.cos α)) • vPerp := by
    have hfat : HasFDerivAt s2bPinch2D (fderiv ℝ s2bPinch2D y) (γ₂ 0) := by rw [hγ₂0]; exact hdiff.hasFDerivAt
    have h1 := hfat.comp_hasDerivAt 0 hγ₂d
    rw [hcomp₂] at h1
    have hf_at : HasDerivAt (fun t : ℝ => s2bPinchAngle (α + t)) (1 + (1 / 2 : ℝ) * Real.cos α) 0 := by
      simpa [Function.comp_def] using
        (s2bPinchAngle_hasDerivAt (α + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add α)
    have h2 : HasDerivAt (fun t : ℝ => r • rotCurve (s2bPinchAngle (α + t)))
        ((r * (1 + (1 / 2 : ℝ) * Real.cos α)) • vPerp) 0 := by
      have hc := (hrot_deriv (s2bPinchAngle (α + 0))).scomp (0 : ℝ) hf_at
      have hc2 := (r • ContinuousLinearMap.id ℝ (Euc 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
      simpa [vPerp, smul_smul, Function.comp_def, mul_comm] using hc2
    exact h1.unique h2
  have hinj : Function.Injective (fderiv ℝ s2bPinch2D y) := by
    rw [injective_iff_map_eq_zero]; intro h hLh
    let c₁ := h 0 * Real.cos α + h 1 * Real.sin α
    let c₂ := (-h 0 * Real.sin α + h 1 * Real.cos α) / r
    have hh : h = c₁ • u + c₂ • (r • uPerp) := by
      have hcs := Real.cos_sq_add_sin_sq α
      ext i; fin_cases i
      · change h 0 = (c₁ • u + c₂ • (r • uPerp)) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hα, rotAngle2D, torusBaseE0, uPerp,
          WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero, add_zero]
        have hcalc : c₁ * Real.cos α + c₂ * (r * -Real.sin α) = h 0 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
          dsimp only [c₁, c₂]; field_simp [hr.ne']; ring
        rw [hcalc, hcs, mul_one]
      · change h 1 = (c₁ • u + c₂ • (r • uPerp)) 1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hα, rotAngle2D, torusBaseE0, uPerp,
          WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero, add_zero]
        have hcalc : c₁ * Real.sin α + c₂ * (r * Real.cos α) = h 1 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
          dsimp only [c₁, c₂]; field_simp [hr.ne']; ring
        rw [hcalc, hcs, mul_one]
    rw [hh, map_add, map_smul (fderiv ℝ s2bPinch2D y) c₁ u,
      map_smul (fderiv ℝ s2bPinch2D y) c₂ (r • uPerp), hd₁, hd₂, smul_smul] at hLh
    set β := s2bPinchAngle α
    set d := r * (1 + (1 / 2 : ℝ) * Real.cos α)
    have hd_pos : 0 < d := mul_pos hr (by linarith [s2bPinchAngle_deriv_pos α])
    have h0 := congrArg (fun w : Euc 2 => w 0) hLh
    have h1 := congrArg (fun w : Euc 2 => w 1) hLh
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, rotAngle2D, torusBaseE0, vPerp,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero, add_zero] at h0 h1
    change c₁ * Real.cos β + c₂ * d * -Real.sin β = 0 at h0
    change c₁ * Real.sin β + c₂ * d * Real.cos β = 0 at h1
    have hcs := Real.cos_sq_add_sin_sq β
    have hc1 : c₁ = 0 := by linear_combination Real.cos β * h0 + Real.sin β * h1 - c₁ * hcs
    have hc2d : c₂ * d = 0 := by linear_combination -Real.sin β * h0 + Real.cos β * h1 - (c₂ * d) * hcs
    have hc2 : c₂ = 0 := (mul_eq_zero.mp hc2d).resolve_right hd_pos.ne'
    rw [hh, hc1, hc2, zero_smul, zero_smul, add_zero]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- 4D torus-domain pinch `(x, y) ↦ (x, s2bPinch2D y)`: preserves `θ` and `v`, pinches `φ`! -/
def s2bPinchTorus (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (euc4FstCLM z, s2bPinch2D (euc4SndCLM z))

lemma s2bPinchTorus_on_thick {θ φ v : Euc 2} (hv1 : |v 1| < 2) :
    s2bPinchTorus (torusThickMap θ φ v) = torusThickMap θ (s2bPinch2D φ) v := by
  have hc : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  unfold s2bPinchTorus torusThickMap
  change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
    s2bPinch2D (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, s2bPinch2D_smul hc]

lemma s2bPinchTorus_mapsTo_openDom :
    Set.MapsTo s2bPinchTorus swarmParTorusOpenDom swarmParTorusOpenDom := by
  intro z hz
  obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hz.1
  have hv0 : |(torusThickInvV z) 0| < 2 := hz.2.1.trans (by norm_num)
  have hv1 : |(torusThickInvV z) 1| < 2 := hz.2.2.trans (by norm_num)
  rw [← torusThickMap_torusThickInv hz.1, s2bPinchTorus_on_thick hv1]
  have hφ' : ‖s2bPinch2D (torusThickInvPhi z)‖ = 1 := by rw [norm_s2bPinch2D, hφ1]
  obtain ⟨_, _, k3, kdom⟩ := torusThickInv_leftInverse_open hθ1 hφ' hv0 hv1
  exact ⟨kdom, by rw [k3]; exact hz.2.1, by rw [k3]; exact hz.2.2⟩

lemma s2bPinchTorus_image_fullThick :
    s2bPinchTorus '' swarmFullThickTorus4D = swarmFullThickTorus4D := by
  ext z; constructor
  · rintro ⟨_, ⟨θ, φ, v, hθ, hφ, hv, rfl⟩, rfl⟩
    have hv1 : |v 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv).trans_lt (by norm_num)
    rw [s2bPinchTorus_on_thick hv1]
    exact ⟨θ, s2bPinch2D φ, v, hθ, by rw [norm_s2bPinch2D, hφ], hv, rfl⟩
  · rintro ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
    obtain ⟨φ₀, hφ₀, hEq⟩ := s2bPinch2D_surj_sphere hφ
    have hv1 : |v 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv).trans_lt (by norm_num)
    refine ⟨torusThickMap θ φ₀ v, ⟨θ, φ₀, v, hθ, hφ₀, hv, rfl⟩, ?_⟩
    rw [s2bPinchTorus_on_thick hv1, hEq]

lemma contDiffOn_s2bPinchTorus : ContDiffOn ℝ ∞ s2bPinchTorus swarmParTorusOpenDom :=
  euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (euc4FstCLM.contDiff.contDiffOn.prodMk
      (contDiffOn_s2bPinch2D.comp euc4SndCLM.contDiff.contDiffOn fun z hz =>
        norm_pos_iff.mp (by have : 1 / 2 < ‖euc4SndCLM z‖ := hz.1.2.2.1; linarith)))

lemma s2bPinchTorus_injOn : Set.InjOn s2bPinchTorus swarmParTorusOpenDom := fun z₁ hz₁ z₂ hz₂ hEq => by
  have h1 := congrArg euc4FstCLM hEq
  have h2 := congrArg euc4SndCLM hEq
  change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 at h1
  change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 at h2
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
  dsimp only at h1 h2
  have hy := s2bPinch2D_injOn
    (norm_pos_iff.mp (by have : 1 / 2 < ‖euc4SndCLM z₁‖ := hz₁.1.2.2.1; linarith))
    (norm_pos_iff.mp (by have : 1 / 2 < ‖euc4SndCLM z₂‖ := hz₂.1.2.2.1; linarith)) h2
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
  change euc2ProdToEuc4 (euc4FstCLM z₁, euc4SndCLM z₁) = euc2ProdToEuc4 (euc4FstCLM z₂, euc4SndCLM z₂)
  rw [h1, hy]

lemma s2bPinchTorus_bijective_fderiv {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    Function.Bijective (fderiv ℝ s2bPinchTorus z) := by
  have hy_ne : euc4SndCLM z ≠ 0 := norm_pos_iff.mp (by have : 1 / 2 < ‖euc4SndCLM z‖ := hz.1.2.2.1; linarith)
  have hgd : HasFDerivAt s2bPinch2D (fderiv ℝ s2bPinch2D (euc4SndCLM z)) (euc4SndCLM z) :=
    ((contDiffOn_s2bPinch2D.contDiffAt (isOpen_ne.mem_nhds hy_ne)).differentiableAt (by simp)).hasFDerivAt
  have hfd : HasFDerivAt s2bPinchTorus
      (euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((fderiv ℝ s2bPinch2D (euc4SndCLM z)).comp euc4SndCLM))) z :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp z (euc4FstCLM.hasFDerivAt.prodMk (hgd.comp z euc4SndCLM.hasFDerivAt))
  rw [hfd.fderiv]
  have hinj : Function.Injective
      (euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((fderiv ℝ s2bPinch2D (euc4SndCLM z)).comp euc4SndCLM))) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have h1 := congrArg euc4FstCLM hv; have h2 := congrArg euc4SndCLM hv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, map_zero] at h1 h2
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = 0 at h1
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = 0 at h2
    rw [euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    dsimp only at h1 h2
    have h2' : euc4SndCLM v = 0 := (injective_iff_map_eq_zero _).mp (s2bPinch2D_bijective_fderiv hy_ne).1 _ h2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod v]
    change euc2ProdToEuc4 (euc4FstCLM v, euc4SndCLM v) = 0
    rw [h1, h2']; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Pinched Anisotropic Shell-Torus Map (`s2bShellPinched`)**:
Identical image on `swarmFullThickTorus4D` to `s2bShellMid`, agrees at `torusChordMap 0`,
and pinches `torusBasisAMap` strictly into `{‖w_B‖ ≤ 13/16 < 7/8}`! -/
def s2bShellPinched (isB : Bool) (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (s2bPinchTorus z)

lemma s2bShellPinched_image_fullThick (isB : Bool) (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) :
    s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D =
      s2bShellMid isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D := by
  change (s2bShellMid isB τ φ s ε_s ε_t0 ε_t1 sgn ∘ s2bPinchTorus) '' swarmFullThickTorus4D = _
  rw [Set.image_comp, s2bPinchTorus_image_fullThick]

lemma contDiffOn_s2bShellPinched (isB : Bool) (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) :
    ContDiffOn ℝ ∞ (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn) swarmParTorusOpenDom :=
  (contDiffOn_s2bShellMid isB τ φ s ε_s ε_t0 ε_t1 sgn).comp contDiffOn_s2bPinchTorus s2bPinchTorus_mapsTo_openDom

lemma s2bShellPinched_bijective_fderiv (isB : Bool) {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool) {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    Function.Bijective (fderiv ℝ (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn) z) := by
  have hd1 : DifferentiableAt ℝ (s2bShellMid isB τ φ s ε_s ε_t0 ε_t1 sgn) (s2bPinchTorus z) :=
    ((contDiffOn_s2bShellMid isB τ φ s ε_s ε_t0 ε_t1 sgn).contDiffAt
      (isOpen_swarmParTorusOpenDom.mem_nhds (s2bPinchTorus_mapsTo_openDom hz))).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ s2bPinchTorus z :=
    (contDiffOn_s2bPinchTorus.contDiffAt (isOpen_swarmParTorusOpenDom.mem_nhds hz)).differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ (s2bShellMid isB τ φ s ε_s ε_t0 ε_t1 sgn ∘ s2bPinchTorus) z)
  rw [fderiv_comp z hd1 hd2]
  exact (s2bShellMid_bijective_fderiv isB hp sgn (s2bPinchTorus_mapsTo_openDom hz)).comp
    (s2bPinchTorus_bijective_fderiv hz)

lemma s2bShellPinched_injOn (isB : Bool) {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool) :
    Set.InjOn (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn) swarmParTorusOpenDom :=
  fun _ hz₁ _ hz₂ hEq => s2bPinchTorus_injOn hz₁ hz₂
    (s2bShellMid_injOn isB hp sgn (s2bPinchTorus_mapsTo_openDom hz₁) (s2bPinchTorus_mapsTo_openDom hz₂) hEq)

lemma s2bShellPinched_flip (isB : Bool) (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    {θ φ' w : Euc 2} (hθ : ‖θ‖ = 1) (hφ' : ‖φ'‖ = 1) (hw : ‖w‖ ≤ 1) :
    s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 false (torusThickMap θ φ' (tgReflY2D (!sgn) w)) =
      s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ φ' w) := by
  have hw1 : |w 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 2)).trans hw).trans_lt (by norm_num)
  have hwf1 : |(tgReflY2D (!sgn) w) 1| < 2 := by
    have : |(tgReflY2D (!sgn) w) 1| = |w 1| := by cases sgn <;> simp [tgReflY2D]
    rwa [this]
  unfold s2bShellPinched
  rw [s2bPinchTorus_on_thick hwf1, s2bPinchTorus_on_thick hw1]
  exact s2bShellMid_flip isB τ φ s ε_s ε_t0 ε_t1 sgn hθ (by rw [norm_s2bPinch2D, hφ']) hw

lemma s2bShellPinched_at_chord0 (isB : Bool) (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) :
    s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusChordMap 0) =
      s2bShellMid isB τ φ s ε_s ε_t0 ε_t1 sgn (torusChordMap 0) := by
  have hchord0 : torusChordMap 0 = torusThickMap torusBaseE0 torusBaseE0 0 := by
    unfold torusChordMap
    have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
    rw [h0]; simp only [PiLp.zero_apply]
    have hc0 : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
    rw [hc0]
  unfold s2bShellPinched
  rw [hchord0, s2bPinchTorus_on_thick (by simp), s2bPinch2D_baseE0]

lemma s2bShellPinchedA_at_basisA (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (p : attachingRegion) :
    let w := tgReflY2D (!sgn) (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0)
    let t0 := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0
    s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p) =
      torusThickMap
        (rotAngle2D (τ + ε_t1 * w 1) torusAntiE0)
        (rotAngle2D φ (-p.1.1.1))
        ((1 + ε_s + ε_t0 * w 0) • rotAngle2D (s + (t0 - (1 / 2 : ℝ) * Real.sin t0)) torusAntiE0) := by
  intro w t0; unfold s2bShellPinched torusBasisAMap
  set v_in : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0
  have hv : ‖v_in‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hv0 : |v_in 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num)
  have hv1 : |v_in 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num)
  rw [s2bPinchTorus_on_thick hv1, s2bPinch2D_rotAngle2D_anti]
  have hθ : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hφ : ‖rotAngle2D (t0 - (1 / 2 : ℝ) * Real.sin t0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  change s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn _ = _
  rw [s2bShellMidA_on_thick _ _ _ _ _ _ sgn hθ hφ hv0 hv1]
  congr 1; congr 1
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

lemma s2bShellPinchedB_at_basisA (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (p : attachingRegion) :
    let w := tgReflY2D (!sgn) (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0)
    let t0 := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0
    s2bShellPinched true τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p) =
      torusThickMap
        (rotAngle2D φ (-p.1.1.1))
        (rotAngle2D (τ + ε_t1 * w 1) torusAntiE0)
        ((1 + ε_s + ε_t0 * w 0) • rotAngle2D (s + (t0 - (1 / 2 : ℝ) * Real.sin t0)) torusBaseE0) := by
  intro w t0; unfold s2bShellPinched torusBasisAMap
  set v_in : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0
  have hv : ‖v_in‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hv0 : |v_in 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num)
  have hv1 : |v_in 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num)
  rw [s2bPinchTorus_on_thick hv1, s2bPinch2D_rotAngle2D_anti]
  have hθ : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hφ : ‖rotAngle2D (t0 - (1 / 2 : ℝ) * Real.sin t0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  change s2bShellMidB τ φ s ε_s ε_t0 ε_t1 sgn _ = _
  rw [s2bShellMidB_on_thick _ _ _ _ _ _ sgn hθ hφ hv0 hv1]
  congr 1
  ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_add, Real.sin_add] <;> ring

lemma s2bShellPinchedA_at_basisB (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (p : attachingRegion) :
    let w := tgReflY2D (!sgn) (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0)
    s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisBMap p) =
      torusThickMap
        (rotAngle2D (τ + ε_t1 * w 1) torusAntiE0)
        (rotAngle2D (φ + (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusBaseE0)
        ((1 + ε_s + ε_t0 * w 0) • rotAngle2D s (s2bPinch2D p.1.1.1)) := by
  intro w; unfold s2bShellPinched torusBasisBMap
  set v_in : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0
  have hv : ‖v_in‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv0 : |v_in 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num)
  have hv1 : |v_in 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num)
  rw [s2bPinchTorus_on_thick hv1]
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ : ‖s2bPinch2D (p.1.1 : Euc 2)‖ = 1 := by rw [norm_s2bPinch2D, mem_sphere_zero_iff_norm.mp p.2]
  change s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn _ = _
  rw [s2bShellMidA_on_thick _ _ _ _ _ _ sgn hθ hφ hv0 hv1]
  congr 1
  ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_add, Real.sin_add]

lemma s2bShellPinchedB_at_basisB (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (p : attachingRegion) :
    let w := tgReflY2D (!sgn) (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0)
    s2bShellPinched true τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisBMap p) =
      torusThickMap
        (rotAngle2D (φ + (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusBaseE0)
        (rotAngle2D (τ + ε_t1 * w 1) torusAntiE0)
        ((1 + ε_s + ε_t0 * w 0) • rotAngle2D s (-s2bPinch2D p.1.1.1)) := by
  intro w; unfold s2bShellPinched torusBasisBMap
  set v_in : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0
  have hv : ‖v_in‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv0 : |v_in 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num)
  have hv1 : |v_in 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num)
  rw [s2bPinchTorus_on_thick hv1]
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ : ‖s2bPinch2D (p.1.1 : Euc 2)‖ = 1 := by rw [norm_s2bPinch2D, mem_sphere_zero_iff_norm.mp p.2]
  change s2bShellMidB τ φ s ε_s ε_t0 ε_t1 sgn _ = _
  rw [s2bShellMidB_on_thick _ _ _ _ _ _ sgn hθ hφ hv0 hv1]
  congr 1
  · ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_add, Real.sin_add]
  · ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

end CirclePinchS2B

/-! ## Section 2: Lifted Stage-1 Shell Threshold (`s2b_stage1Shell_threshold`) -/

section Stage1ShellThresholdS2B

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Compact subset of `modelPuncturedTorus4D` where `Θ` (Case A) or `Φ` (Case B) stays within
`[-1/8, 1/8]` of `-e₀`, hence strictly bounded away from the Stage-1 neck puncture. -/
def s2bTorusAwayCompact (isB : Bool) : Set Euc4 :=
  modelPuncturedTorus4D ∩
    {z : Euc4 | ∃ t : ℝ, |t| ≤ 1 / 8 ∧
      (if isB then torusThickInvPhi z else torusThickInvTheta z) = rotAngle2D t torusAntiE0}

lemma s2b_isCompact_modelPuncturedTorus4D : IsCompact modelPuncturedTorus4D :=
  SwarmV5.swarm_isCompact_modelPuncturedTorus4D

lemma s2bTorusAwayCompact_isCompact (isB : Bool) : IsCompact (s2bTorusAwayCompact isB) := by
  have hM_sub : modelPuncturedTorus4D ⊆ torusThickOpenDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
    have hv := mem_closedBall_zero_iff.mp v.2
    exact (torusThickInv_leftInverse_open (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans hv).trans_lt (by norm_num))
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans hv).trans_lt (by norm_num))).2.2.2
  have hK_arc : IsCompact ((fun t : ℝ => rotAngle2D t torusAntiE0) '' Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) :=
    isCompact_Icc.image s2b_contDiff_rotAngle2D_anti.continuous
  have hf_cont : ContinuousOn (fun z => if isB then torusThickInvPhi z else torusThickInvTheta z) torusThickOpenDom := by
    cases isB
    · exact (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    · exact ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hcl : IsClosed (modelPuncturedTorus4D ∩ (fun z => if isB then torusThickInvPhi z else torusThickInvTheta z) ⁻¹'
      ((fun t : ℝ => rotAngle2D t torusAntiE0) '' Set.Icc (-(1 / 8 : ℝ)) (1 / 8))) :=
    (hf_cont.mono hM_sub).preimage_isClosed_of_isClosed s2b_isCompact_modelPuncturedTorus4D.isClosed hK_arc.isClosed
  have hEq : s2bTorusAwayCompact isB = modelPuncturedTorus4D ∩
      (fun z => if isB then torusThickInvPhi z else torusThickInvTheta z) ⁻¹'
        ((fun t : ℝ => rotAngle2D t torusAntiE0) '' Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) := by
    ext z; constructor
    · rintro ⟨h1, t, ht, heq⟩; exact ⟨h1, t, abs_le.mp ht, heq.symm⟩
    · rintro ⟨h1, t, ht, heq⟩; exact ⟨h1, t, abs_le.mpr ht, heq.symm⟩
  rw [hEq]
  exact s2b_isCompact_modelPuncturedTorus4D.of_isClosed_subset hcl inter_subset_left

lemma s2bShellMid_mem_thickening_away (isB : Bool)
    {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z ∈
      Metric.thickening (2 * ε_s) (s2bTorusAwayCompact isB) := by
  have hz_dom := s2b_fullThick_sub_openDom hz
  obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hz_dom.1
  obtain ⟨hr1, hr2, _, hang⟩ := s2b_shellMid_v_bounds hp sgn hz_dom
  set w := tgReflY2D (!sgn) (torusThickInvV z)
  set r := 1 + ε_s + ε_t0 * w 0
  set t := τ_star + ε_t1 * w 1
  have ht_le : |t| ≤ 1 / 8 := hang.le
  have hanti_dist : (1 / 16 : ℝ) ≤ ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq t
    have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht_le).1, Real.two_le_pi],
      by linarith [(abs_le.mp ht_le).2, Real.two_le_pi]⟩
    nlinarith
  have hdist_thick (θ₀ φ₀ u : Euc 2) (hθ₀ : ‖θ₀‖ = 1) (hφ₀ : ‖φ₀‖ = 1) (hu : ‖u‖ = 1) :
      dist (torusThickMap θ₀ φ₀ (r • u)) (torusThickMap θ₀ φ₀ u) < 2 * ε_s := by
    rw [dist_eq_norm]
    have hsub : torusThickMap θ₀ φ₀ (r • u) - torusThickMap θ₀ φ₀ u =
        euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r - 1) * u 0) • θ₀), (((1 / 4 : ℝ) * (r - 1) * u 1) • φ₀)) := by
      ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4] <;> ring
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r - 1) * u 0) • θ₀), (((1 / 4 : ℝ) * (r - 1) * u 1) • φ₀))‖ ^ 2 =
        ((1 / 4 : ℝ) * (r - 1)) ^ 2 := by
      have h1 : ‖(((1 / 4 : ℝ) * (r - 1) * u 0) • θ₀)‖ ^ 2 = ((1 / 4 : ℝ) * (r - 1)) ^ 2 * (u 0) ^ 2 := by
        rw [norm_smul, hθ₀, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have h2 : ‖(((1 / 4 : ℝ) * (r - 1) * u 1) • φ₀)‖ ^ 2 = ((1 / 4 : ℝ) * (r - 1)) ^ 2 * (u 1) ^ 2 := by
        rw [norm_smul, hφ₀, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hu2 : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at this
        simpa [Real.norm_eq_abs] using this.symm
      have hsplit : ‖euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r - 1) * u 0) • θ₀),
          (((1 / 4 : ℝ) * (r - 1) * u 1) • φ₀))‖ ^ 2 =
          ‖(((1 / 4 : ℝ) * (r - 1) * u 0) • θ₀)‖ ^ 2 + ‖(((1 / 4 : ℝ) * (r - 1) * u 1) • φ₀)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs]; ring
      rw [hsplit, h1, h2]; nlinarith
    have hnorm_eq : ‖euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r - 1) * u 0) • θ₀),
        (((1 / 4 : ℝ) * (r - 1) * u 1) • φ₀))‖ = (1 / 4 : ℝ) * (r - 1) := by
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r - 1) * u 0) • θ₀),
        (((1 / 4 : ℝ) * (r - 1) * u 1) • φ₀))), hp.hεs0]
    rw [hnorm_eq]; linarith
  cases isB
  · set θ₀ := rotAngle2D t torusAntiE0
    set φ₀ := rotAngle2D φ_star (-torusThickInvTheta z)
    set u := rotAngle2D s_star (torusThickInvPhi z)
    have hθ₀ : ‖θ₀‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hφ₀ : ‖φ₀‖ = 1 := by rw [norm_rotAngle2D, norm_neg, hθ1]
    have hu : ‖u‖ = 1 := by rw [norm_rotAngle2D, hφ1]
    refine Metric.mem_thickening_iff.mpr ⟨torusThickMap θ₀ φ₀ u, ⟨?_, ?_⟩, hdist_thick θ₀ φ₀ u hθ₀ hφ₀ hu⟩
    · refine ⟨((⟨θ₀, mem_sphere_zero_iff_norm.mpr hθ₀⟩, ⟨φ₀, mem_sphere_zero_iff_norm.mpr hφ₀⟩),
        ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩), ⟨?_, trivial⟩, rfl⟩
      change (1 / 16 : ℝ) ≤ ‖θ₀ - torusBaseE0‖ ^ 2 + ‖φ₀ - torusBaseE0‖ ^ 2
      linarith [sq_nonneg ‖φ₀ - torusBaseE0‖]
    · obtain ⟨k1, _, _, _⟩ := torusThickInv_leftInverse_open hθ₀ hφ₀
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u (0 : Fin 2)).trans_eq hu).trans_lt (by norm_num))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u (1 : Fin 2)).trans_eq hu).trans_lt (by norm_num))
      exact ⟨t, ht_le, by simpa using k1⟩
  · set θ₀ := rotAngle2D φ_star (-torusThickInvTheta z)
    set φ₀ := rotAngle2D t torusAntiE0
    set u := -(rotAngle2D s_star (torusThickInvPhi z))
    have hθ₀ : ‖θ₀‖ = 1 := by rw [norm_rotAngle2D, norm_neg, hθ1]
    have hφ₀ : ‖φ₀‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hu : ‖u‖ = 1 := by rw [norm_neg, norm_rotAngle2D, hφ1]
    have hEq_pt : s2bShellMid true τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z = torusThickMap θ₀ φ₀ (r • u) := by
      unfold s2bShellMid; simp only [↓reduceIte]; dsimp only [θ₀, φ₀, u, r, t, w]; rw [smul_neg, neg_smul]
    rw [hEq_pt]
    refine Metric.mem_thickening_iff.mpr ⟨torusThickMap θ₀ φ₀ u, ⟨?_, ?_⟩, hdist_thick θ₀ φ₀ u hθ₀ hφ₀ hu⟩
    · refine ⟨((⟨θ₀, mem_sphere_zero_iff_norm.mpr hθ₀⟩, ⟨φ₀, mem_sphere_zero_iff_norm.mpr hφ₀⟩),
        ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩), ⟨?_, trivial⟩, rfl⟩
      change (1 / 16 : ℝ) ≤ ‖θ₀ - torusBaseE0‖ ^ 2 + ‖φ₀ - torusBaseE0‖ ^ 2
      linarith [sq_nonneg ‖θ₀ - torusBaseE0‖]
    · obtain ⟨_, k2, _, _⟩ := torusThickInv_leftInverse_open hθ₀ hφ₀
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u (0 : Fin 2)).trans_eq hu).trans_lt (by norm_num))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u (1 : Fin 2)).trans_eq hu).trans_lt (by norm_num))
      exact ⟨t, ht_le, by simpa using k2⟩

omit [SecondCountableTopology M] in
/-- **Lifted Stage-1 Pinched Shell Threshold (`s2b_stage1Shell_threshold`)**:
Given ANY Stage-1 torus chart `(G, UG)`, closed obstacle `Z_cl` avoiding `G '' s2bTorusAwayCompact isB`,
and target `R_target` controlling `G '' s2bTorusAwayCompact isB`, produces `ε_0 ∈ (0, 1/64]` and open
injective `V_inj ⊆ UG` such that for ALL admissible shells with `ε_s < ε_0`, `G ∘ s2bShellPinched isB`
is a smooth regular embedding on `swarmFullThickTorus4D`, disjoint from `G '' modelPuncturedTorus4D`
and `Z_cl`, and controlled by `R_target`! -/
theorem s2b_stage1Shell_threshold
    {r : M → HalfLine} (hr : Continuous r) {R_target : ControlRadius}
    {G : Euc4 → M} {UG : Set Euc4}
    (hUG_open : IsOpen UG) (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    (hG_dom : modelPuncturedTorus4D ⊆ UG) (hG_inj : Set.InjOn G modelPuncturedTorus4D)
    (isB : Bool)
    {Z_cl : Set M} (hZ_cl : IsClosed Z_cl)
    (hZ_disj : Disjoint (G '' s2bTorusAwayCompact isB) Z_cl)
    (hG_small : HasControlDiameter r R_target (G '' s2bTorusAwayCompact isB)) :
    ∃ (ε_0 : ℝ) (V_inj : Set Euc4),
      0 < ε_0 ∧ ε_0 ≤ 1 / 64 ∧
      IsOpen V_inj ∧ modelPuncturedTorus4D ⊆ V_inj ∧ V_inj ⊆ UG ∧ Set.InjOn G V_inj ∧
      ∀ {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ},
        S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1 → ∀ sgn : Bool,
        ε_s < ε_0 →
        let S := s2bShellPinched isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
        let U_dom := swarmParTorusOpenDom ∩ S ⁻¹' V_inj
        IsOpen U_dom ∧
        swarmFullThickTorus4D ⊆ U_dom ∧
        S '' swarmFullThickTorus4D ⊆ V_inj ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G ∘ S) U_dom ∧
        (∀ z ∈ U_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 ((G ∘ S) z) ∘ (G ∘ S)) z)) ∧
        Set.InjOn (G ∘ S) swarmFullThickTorus4D ∧
        Disjoint ((G ∘ S) '' swarmFullThickTorus4D) (G '' modelPuncturedTorus4D) ∧
        Disjoint ((G ∘ S) '' swarmFullThickTorus4D) Z_cl ∧
        HasControlDiameter r R_target ((G ∘ S) '' swarmFullThickTorus4D) := by
  classical
  obtain ⟨r_inj, hr_inj0, hr_inj_sub, hr_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUG_open s2b_isCompact_modelPuncturedTorus4D hG_dom hG_cd hG_bij hG_inj
  let V_inj : Set Euc4 := Metric.thickening r_inj modelPuncturedTorus4D
  have hV_open : IsOpen V_inj := Metric.isOpen_thickening
  have hMod_V : modelPuncturedTorus4D ⊆ V_inj := Metric.self_subset_thickening hr_inj0 _
  let K_aw : Set Euc4 := s2bTorusAwayCompact isB
  have hKaw_cpt : IsCompact K_aw := s2bTorusAwayCompact_isCompact isB
  have hKaw_sub : K_aw ⊆ V_inj := fun _ hz => hMod_V hz.1
  let W_Z : Set Euc4 := V_inj ∩ G ⁻¹' Z_clᶜ
  have hWZ_open : IsOpen W_Z :=
    (hG_cd.continuousOn.mono hr_inj_sub).isOpen_inter_preimage hV_open hZ_cl.isOpen_compl
  have hKaw_WZ : K_aw ⊆ W_Z := fun z hz => ⟨hKaw_sub hz, Set.disjoint_left.mp hZ_disj ⟨z, hz, rfl⟩⟩
  obtain ⟨r_Z, hrZ0, hrZ_sub⟩ := hKaw_cpt.exists_thickening_subset_open hWZ_open hKaw_WZ
  have hR_open : IsOpen {p : M × M | dist (r p.1) (r p.2) < R_target (r p.1)} :=
    isOpen_lt ((hr.comp continuous_fst).dist (hr.comp continuous_snd))
      (R_target.continuous_toFun.comp (hr.comp continuous_fst))
  have hCtrl_ex : ∃ r_c : ℝ, 0 < r_c ∧ r_c ≤ r_Z ∧
      HasControlDiameter r R_target (G '' Metric.thickening r_c K_aw) := by
    by_cases hne : K_aw.Nonempty
    · have hprod_cpt : IsCompact (K_aw ×ˢ K_aw) := hKaw_cpt.prod hKaw_cpt
      let U_c : Set (Euc4 × Euc4) :=
        (W_Z ×ˢ W_Z) ∩ (fun p : Euc4 × Euc4 => (G p.1, G p.2)) ⁻¹'
          {p : M × M | dist (r p.1) (r p.2) < R_target (r p.1)}
      have hG_W : ContinuousOn G W_Z := hG_cd.continuousOn.mono (inter_subset_left.trans hr_inj_sub)
      have hUc_open : IsOpen U_c :=
        (hG_W.prodMap hG_W).isOpen_inter_preimage (hWZ_open.prod hWZ_open) hR_open
      have hprod_sub : K_aw ×ˢ K_aw ⊆ U_c := fun p hp =>
        ⟨⟨hKaw_WZ hp.1, hKaw_WZ hp.2⟩, hG_small (G p.1) ⟨p.1, hp.1, rfl⟩ (G p.2) ⟨p.2, hp.2, rfl⟩⟩
      obtain ⟨δ_c, hδc0, hδc_sub⟩ := hprod_cpt.exists_thickening_subset_open hUc_open hprod_sub
      refine ⟨min r_Z δ_c, lt_min hrZ0 hδc0, min_le_left _ _, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨kx, hkx, hdx⟩ := Metric.mem_thickening_iff.mp hx
      obtain ⟨ky, hky, hdy⟩ := Metric.mem_thickening_iff.mp hy
      have hxy : (x, y) ∈ Metric.thickening δ_c (K_aw ×ˢ K_aw) :=
        Metric.mem_thickening_iff.mpr ⟨(kx, ky), ⟨hkx, hky⟩, by
          rw [Prod.dist_eq]
          exact max_lt (hdx.trans_le (min_le_right _ _)) (hdy.trans_le (min_le_right _ _))⟩
      exact (hδc_sub hxy).2
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨r_Z, hrZ0, le_rfl, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, hk, _⟩ := Metric.mem_thickening_iff.mp hx
      rw [hne] at hk; exact hk.elim
  obtain ⟨r_c, hrc0, hrc_le, hCtrl⟩ := hCtrl_ex
  let ε_0 : ℝ := min (r_c / 2) (1 / 64)
  refine ⟨ε_0, V_inj, lt_min (half_pos hrc0) (by norm_num), min_le_right _ _,
    hV_open, hMod_V, hr_inj_sub, hr_inj, fun {τ φ s ε_s ε_t0 ε_t1} hp sgn hεs_lt => ?_⟩
  dsimp only
  set S := s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn
  set U_dom := swarmParTorusOpenDom ∩ S ⁻¹' V_inj
  have hS_cd : ContDiffOn ℝ ∞ S swarmParTorusOpenDom := contDiffOn_s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn
  have hS_bij : ∀ z ∈ swarmParTorusOpenDom, Function.Bijective (fderiv ℝ S z) :=
    fun _ hz => s2bShellPinched_bijective_fderiv isB hp sgn hz
  have hS_inj : Set.InjOn S swarmParTorusOpenDom := s2bShellPinched_injOn isB hp sgn
  have hUdom_open : IsOpen U_dom := hS_cd.continuousOn.isOpen_inter_preimage isOpen_swarmParTorusOpenDom hV_open
  have hS_imEq : S '' swarmFullThickTorus4D = s2bShellMid isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D :=
    s2bShellPinched_image_fullThick isB τ φ s ε_s ε_t0 ε_t1 sgn
  have hS_th : S '' swarmFullThickTorus4D ⊆ Metric.thickening r_c K_aw := by
    rw [hS_imEq]; rintro _ ⟨z, hz, rfl⟩
    obtain ⟨k, hk, hd⟩ := Metric.mem_thickening_iff.mp (s2bShellMid_mem_thickening_away isB hp sgn hz)
    exact Metric.mem_thickening_iff.mpr ⟨k, hk, hd.trans (by linarith [hεs_lt.trans_le (min_le_left _ _)])⟩
  have hS_WZ : S '' swarmFullThickTorus4D ⊆ W_Z :=
    hS_th.trans ((Metric.thickening_mono hrc_le K_aw).trans hrZ_sub)
  have hS_V : S '' swarmFullThickTorus4D ⊆ V_inj := hS_WZ.trans inter_subset_left
  have hFull_U : swarmFullThickTorus4D ⊆ U_dom := fun z hz => ⟨s2b_fullThick_sub_openDom hz, hS_V ⟨z, hz, rfl⟩⟩
  have hGS_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G ∘ S) U_dom :=
    hG_cd.comp (hS_cd.contMDiffOn.mono inter_subset_left) fun _ hz => hr_inj_sub hz.2
  have hGS_bij : ∀ z ∈ U_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 ((G ∘ S) z) ∘ (G ∘ S)) z) := fun z hz => by
    have hGS_eq : chartAt Euc4 ((G ∘ S) z) ∘ (G ∘ S) = (chartAt Euc4 (G (S z)) ∘ G) ∘ S := rfl
    rw [hGS_eq]
    have hGd : DifferentiableAt ℝ (chartAt Euc4 (G (S z)) ∘ G) (S z) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (G (S z)) ∘ G) (S z) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 (G (S z))).open_source.mem_nhds (mem_chart_source Euc4 (G (S z))))).comp (S z)
          (hG_cd.contMDiffAt (hUG_open.mem_nhds (hr_inj_sub hz.2)))
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hSd : DifferentiableAt ℝ S z :=
      (hS_cd.contDiffAt (isOpen_swarmParTorusOpenDom.mem_nhds hz.1)).differentiableAt (by simp)
    rw [fderiv_comp z hGd hSd]
    exact (hG_bij (S z) (hr_inj_sub hz.2)).comp (hS_bij z hz.1)
  have hGS_inj : Set.InjOn (G ∘ S) swarmFullThickTorus4D := fun z₁ hz₁ z₂ hz₂ hEq =>
    hS_inj (s2b_fullThick_sub_openDom hz₁) (s2b_fullThick_sub_openDom hz₂)
      (hr_inj (hS_V ⟨z₁, hz₁, rfl⟩) (hS_V ⟨z₂, hz₂, rfl⟩) hEq)
  have hGS_disj_mod : Disjoint ((G ∘ S) '' swarmFullThickTorus4D) (G '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hSz : z₂ = S z₁ := hr_inj (hMod_V hz₂) (hS_V ⟨z₁, hz₁, rfl⟩) hEq
    have hmem : S z₁ ∈ s2bShellMid isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D := by
      rw [← hS_imEq]; exact ⟨z₁, hz₁, rfl⟩
    exact Set.disjoint_left.mp (s2bShellMid_disj_modelPuncturedTorus4D isB hp sgn) hmem (hSz ▸ hz₂)
  have hGS_disj_Z : Disjoint ((G ∘ S) '' swarmFullThickTorus4D) Z_cl := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hZ
    exact (hS_WZ ⟨z, hz, rfl⟩).2 hZ
  have hGS_small : HasControlDiameter r R_target ((G ∘ S) '' swarmFullThickTorus4D) :=
    hCtrl.mono (by rw [Set.image_comp]; exact Set.image_mono hS_th)
  exact ⟨hUdom_open, hFull_U, hS_V, hGS_cd, hGS_bij, hGS_inj, hGS_disj_mod, hGS_disj_Z, hGS_small⟩

end Stage1ShellThresholdS2B

#print axioms Poincare4DModern.Core.s2b_pinch_anti_angle_bound
#print axioms Poincare4DModern.Core.s2bPinch2D_bijective_fderiv
#print axioms Poincare4DModern.Core.s2bShellPinched_bijective_fderiv
#print axioms Poincare4DModern.Core.s2bShellPinched_flip
#print axioms Poincare4DModern.Core.s2bShellPinchedA_at_basisA
#print axioms Poincare4DModern.Core.s2bShellPinchedB_at_basisA
#print axioms Poincare4DModern.Core.s2b_stage1Shell_threshold

end Poincare4DModern.Core
