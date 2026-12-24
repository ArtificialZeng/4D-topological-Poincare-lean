import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmContractionModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 13 (Part 1A) — Explicit Smooth 4D Symmetric Contraction Model

Constructs a globally `C^∞`, globally embedded, globally 0-framed 4D symmetric contraction sphere
model `symModel` on `SphereS2 × ClosedD2` inside `Metric.ball (0 : Euc4) 2`:

1. **Section 1 — Smooth Cutoff Profiles & Explicit Model `symCore`, `symN1`, `symN2`, `symModel`**:
   - Quadratic cutoffs `symBn` (`[23/32, 3/4]`), `symB1` (`[3/4, 13/16]`), `symB2` (`[13/16, 7/8]`),
     globally `C^∞` on `ℝ` with disjoint `y`- and `z`-supports on `SphereS2` (`2*(23/32)² > 1`).
   - Core `symCore ε q` equals `(x, z, x, y)` on `{|y| ≤ 3/4, |z| ≤ 3/4}`, flattens to
     `((-1, ±ε), (x, y))` on `{|z| ≥ 7/8}` (`±M_B`) and `((x, z), (-1, ±ε))` on `{|y| ≥ 7/8}`
     (`±M_A`).
   - Normal frame `(symN1, symN2)` transitions smoothly on `[23/32, 3/4]` from `((x,z,x,y), (1,0,-1,0))`
     to exact flat meridian frames `((0,±1,0,0), (1,0,0,0))` on `|z| ≥ 3/4` and
     `((0,0,0,±1), (0,0,-1,0))` on `|y| ≥ 3/4`.
2. **Section 2 — Core Injectivity, Ball-2 Containment, Unique Hit & Push-Off Bounds**:
   - `symCore_injective`, `symCore_mem_ball2`, `symModel_norm_lt_two_of_le`,
     `symCore_mem_whitneyQuarter_iff`, `symCore_hitPole_fderiv`,
     `symCore_disjoint_planes_outside_caps`, `symCore_pushoff_B_bound`, `symCore_pushoff_A_bound`.
3. **Section 3 — Everywhere-Regular Differential (`bij_fderiv`) & Uniform Normal Scale**:
   - `exists_symModel_regular_eta` (uniform compactness over both closed hemispheres
     `sphereS2HemispherePlus` and `sphereS2HemisphereMinusOriented`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 0: Small Algebraic & Euclidean Helpers -/

section SymHelpers

lemma sq_le_sq_of_abs_le {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs a]; nlinarith [abs_nonneg a]

lemma sq_lt_sq_of_lt_abs {a b : ℝ} (ha : 0 ≤ a) (h : a < |b|) : a ^ 2 < b ^ 2 := by
  rw [← sq_abs b]; nlinarith [abs_nonneg b]

lemma sq_le_sq_of_le_abs {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ |b|) : a ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs b]; nlinarith [abs_nonneg b]

lemma abs_lt_of_sq_lt {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : |a| < b := by
  rw [← sq_abs a] at h; nlinarith [abs_nonneg a]

lemma abs_le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : |a| ≤ b := by
  rw [← sq_abs a] at h; nlinarith [abs_nonneg a]

lemma norm_sq_toLp4 (a b c d : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c, d] : Euc4)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_sq_toLp2 (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : Euc 2)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma contDiff_euc3_coord (i : Fin 3) : ContDiff ℝ ∞ (fun q : Euc 3 => q i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma contDiff_toLp4 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Fin 4 → X → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x : X => WithLp.toLp 2 (fun i : Fin 4 => f i x)) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr hf)

lemma sphereS2_coord_sq_sum (q : SphereS2) :
    q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.mp q.2
  have hn : ‖q.1‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
  simpa [Real.norm_eq_abs, sq_abs] using hn

lemma sphereS2_tangent_orth {P : Euc 2 → Euc 3} (hP_cd : ContDiff ℝ ∞ P)
    (hP_mem : ∀ u, P u ∈ SphereS2) (u₀ du : Euc 2) :
    P u₀ 0 * (fderiv ℝ P u₀ du) 0 + P u₀ 1 * (fderiv ℝ P u₀ du) 1 +
      P u₀ 2 * (fderiv ℝ P u₀ du) 2 = 0 := by
  have hp_diff : DifferentiableAt ℝ P u₀ := hP_cd.differentiable (by simp) u₀
  have hconst : (fun u : Euc 2 => ‖P u‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext u; rw [mem_sphere_zero_iff_norm.mp (hP_mem u), one_pow]
  have hsum : (fun u : Euc 2 => ‖P u‖ ^ 2) = fun u =>
      (P u 0) ^ 2 + (P u 1) ^ 2 + (P u 2) ^ 2 := by
    funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hderiv0 : fderiv ℝ (fun u : Euc 2 =>
      (P u 0) ^ 2 + (P u 1) ^ 2 + (P u 2) ^ 2) u₀ du = 0 := by
    rw [← hsum, hconst, (hasFDerivAt_const (1 : ℝ) u₀).fderiv]; simp
  have hc_fd (k : Fin 3) : HasFDerivAt (fun u : Euc 2 => (P u k) ^ 2)
      ((2 * P u₀ k) • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ P u₀))) u₀ := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp u₀ hp_diff.hasFDerivAt).pow 2
    have hcoef : ((2 : ℕ) • (P u₀ k) ^ (2 - 1)) = 2 * P u₀ k := by norm_num
    simpa [hcoef] using h1
  have htot : HasFDerivAt (fun u : Euc 2 => (P u 0) ^ 2 + (P u 1) ^ 2 + (P u 2) ^ 2)
      (((2 * P u₀ 0) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (fderiv ℝ P u₀)) +
        (2 * P u₀ 1) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (fderiv ℝ P u₀))) +
        (2 * P u₀ 2) • ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (fderiv ℝ P u₀))) u₀ :=
    ((hc_fd 0).add (hc_fd 1)).add (hc_fd 2)
  rw [htot.fderiv] at hderiv0
  simp only [ContinuousLinearMap.coe_add', ContinuousLinearMap.coe_smul', Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, EuclideanSpace.proj, PiLp.proj_apply,
    smul_eq_mul] at hderiv0
  linarith

end SymHelpers

/-! ## Section 1: Smooth Cutoff Profiles & Explicit Symmetric Contraction Model -/

section SymModelDef

/-- Step sign `+1` for `t ≥ 0` and `-1` for `t < 0`. Used only where multiplied by cutoffs
vanishing on `[-23/32, 23/32]`, so every product is globally `C^∞` on `ℝ`. -/
def symSign (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

lemma symSign_pos {t : ℝ} (ht : 0 < t) : symSign t = 1 := by simp [symSign, ht.le]
lemma symSign_neg {t : ℝ} (ht : t < 0) : symSign t = -1 := by simp [symSign, not_le_of_gt ht]
lemma abs_symSign (t : ℝ) : |symSign t| = 1 := by unfold symSign; split_ifs <;> norm_num
lemma symSign_sq (t : ℝ) : symSign t ^ 2 = 1 := by unfold symSign; split_ifs <;> norm_num

/-- Normal-frame transition cutoff: `0` on `|t| ≤ 23/32`, `1` on `|t| ≥ 3/4`. -/
def symBn (t : ℝ) : ℝ :=
  Real.smoothTransition ((t ^ 2 - 529 / 1024) / (47 / 1024))

/-- First core-flattening cutoff: `0` on `|t| ≤ 3/4`, `1` on `|t| ≥ 13/16`. -/
def symB1 (t : ℝ) : ℝ :=
  Real.smoothTransition ((t ^ 2 - 576 / 1024) / (100 / 1024))

/-- Second core-flattening cutoff: `0` on `|t| ≤ 13/16`, `1` on `|t| ≥ 7/8`. -/
def symB2 (t : ℝ) : ℝ :=
  Real.smoothTransition ((t ^ 2 - 676 / 1024) / (108 / 1024))

lemma contDiff_symBn : ContDiff ℝ ∞ symBn :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)

lemma contDiff_symB1 : ContDiff ℝ ∞ symB1 :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)

lemma contDiff_symB2 : ContDiff ℝ ∞ symB2 :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)

lemma symBn_bounds (t : ℝ) : 0 ≤ symBn t ∧ symBn t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma symB1_bounds (t : ℝ) : 0 ≤ symB1 t ∧ symB1 t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma symB2_bounds (t : ℝ) : 0 ≤ symB2 t ∧ symB2 t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma symBn_eq_zero {t : ℝ} (ht : |t| ≤ 23 / 32) : symBn t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : t ^ 2 ≤ (23 / 32 : ℝ) ^ 2 := sq_le_sq_of_abs_le ht
  linarith

lemma symBn_eq_one {t : ℝ} (ht : 3 / 4 ≤ |t|) : symBn t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : (3 / 4 : ℝ) ^ 2 ≤ t ^ 2 := sq_le_sq_of_le_abs (by norm_num) ht
  linarith

lemma symB1_eq_zero {t : ℝ} (ht : |t| ≤ 3 / 4) : symB1 t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : t ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := sq_le_sq_of_abs_le ht
  linarith

lemma symB1_eq_one {t : ℝ} (ht : 13 / 16 ≤ |t|) : symB1 t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : (13 / 16 : ℝ) ^ 2 ≤ t ^ 2 := sq_le_sq_of_le_abs (by norm_num) ht
  linarith

lemma symB2_eq_zero {t : ℝ} (ht : |t| ≤ 13 / 16) : symB2 t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : t ^ 2 ≤ (13 / 16 : ℝ) ^ 2 := sq_le_sq_of_abs_le ht
  linarith

lemma symB2_eq_one {t : ℝ} (ht : 7 / 8 ≤ |t|) : symB2 t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : (7 / 8 : ℝ) ^ 2 ≤ t ^ 2 := sq_le_sq_of_le_abs (by norm_num) ht
  linarith

lemma contDiff_mul_symSign {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hzero : ∀ t, |t| ≤ 23 / 32 → f t = 0) :
    ContDiff ℝ ∞ (fun t => f t * symSign t) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases hlt : |t| < 23 / 32
  · have hev : (fun s => f s * symSign s) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with s hs
      rw [hzero s hs.le, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hlt
    have hne : t ≠ 0 := by intro h0; rw [h0, abs_zero] at hlt; norm_num at hlt
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hev : (fun s => f s * symSign s) =ᶠ[𝓝 t] fun s => -f s := by
        filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hneg] with s hs
        rw [symSign_neg (by simpa using hs)]; ring
      exact hf.contDiffAt.neg.congr_of_eventuallyEq hev
    · have hev : (fun s => f s * symSign s) =ᶠ[𝓝 t] f := by
        filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hpos] with s hs
        rw [symSign_pos (by simpa using hs), mul_one]
      exact hf.contDiffAt.congr_of_eventuallyEq hev

lemma contDiff_symBn_mul_symSign : ContDiff ℝ ∞ (fun t => symBn t * symSign t) :=
  contDiff_mul_symSign contDiff_symBn (fun _ ht => symBn_eq_zero ht)

lemma contDiff_symB2_mul_symSign : ContDiff ℝ ∞ (fun t => symB2 t * symSign t) :=
  contDiff_mul_symSign contDiff_symB2 (fun _ ht => symB2_eq_zero (ht.trans (by norm_num)))

lemma sphereS2_y_small_of_z_ge {q : SphereS2} (hz : 23 / 32 ≤ |q.1 2|) :
    |q.1 1| < 23 / 32 := by
  have hsq := sphereS2_coord_sq_sum q
  have hzsq : (23 / 32 : ℝ) ^ 2 ≤ q.1 2 ^ 2 := sq_le_sq_of_le_abs (by norm_num) hz
  exact abs_lt_of_sq_lt (by norm_num) (by nlinarith [sq_nonneg (q.1 0)])

lemma sphereS2_z_small_of_y_ge {q : SphereS2} (hy : 23 / 32 ≤ |q.1 1|) :
    |q.1 2| < 23 / 32 := by
  have hsq := sphereS2_coord_sq_sum q
  have hysq : (23 / 32 : ℝ) ^ 2 ≤ q.1 1 ^ 2 := sq_le_sq_of_le_abs (by norm_num) hy
  exact abs_lt_of_sq_lt (by norm_num) (by nlinarith [sq_nonneg (q.1 0)])

/-- Explicit globally `C^∞` core map `Euc 3 → Euc4` of the 4D symmetric contraction model. -/
def symCore (ε : ℝ) (q : Euc 3) : Euc4 :=
  WithLp.toLp 2 ![
    (1 - symB1 (q 2)) * q 0 - symB1 (q 2),
    (1 - symB2 (q 2)) * q 2 + ε * (symB2 (q 2) * symSign (q 2)),
    (1 - symB1 (q 1)) * q 0 - symB1 (q 1),
    (1 - symB2 (q 1)) * q 1 + ε * (symB2 (q 1) * symSign (q 1))
  ]

/-- First normal frame vector `symN1 : Euc 3 → Euc4`. -/
def symN1 (q : Euc 3) : Euc4 :=
  let tz := symBn (q 2)
  let ty := symBn (q 1)
  WithLp.toLp 2 ![
    (1 - tz - ty) * q 0,
    (1 - tz - ty) * q 2 + tz * symSign (q 2),
    (1 - tz - ty) * q 0,
    (1 - tz - ty) * q 1 + ty * symSign (q 1)
  ]

/-- Second normal frame vector `symN2 : Euc 3 → Euc4`. -/
def symN2 (q : Euc 3) : Euc4 :=
  WithLp.toLp 2 ![
    1 - symBn (q 1),
    0,
    -(1 - symBn (q 2)),
    0
  ]

/-- Full framed symmetric contraction model `Euc 3 × Euc 2 → Euc4` with cap offset `ε` and
normal-fiber scale `η`. -/
def symModel (ε η : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  symCore ε p.1 + (η * p.2 0) • symN2 p.1 + (η * p.2 1) • symN1 p.1

lemma contDiff_symCore (ε : ℝ) : ContDiff ℝ ∞ (symCore ε) := by
  have heq : symCore ε = fun q : Euc 3 =>
      WithLp.toLp 2 (fun i : Fin 4 =>
        ![fun q : Euc 3 => (1 - symB1 (q 2)) * q 0 - symB1 (q 2),
          fun q : Euc 3 => (1 - symB2 (q 2)) * q 2 + ε * (symB2 (q 2) * symSign (q 2)),
          fun q : Euc 3 => (1 - symB1 (q 1)) * q 0 - symB1 (q 1),
          fun q : Euc 3 => (1 - symB2 (q 1)) * q 1 + ε * (symB2 (q 1) * symSign (q 1))] i q) := by
    funext q; ext i; fin_cases i <;> rfl
  rw [heq]
  refine contDiff_toLp4 fun i => ?_
  fin_cases i
  · exact ((contDiff_const.sub (contDiff_symB1.comp (contDiff_euc3_coord 2))).mul
      (contDiff_euc3_coord 0)).sub (contDiff_symB1.comp (contDiff_euc3_coord 2))
  · exact ((contDiff_const.sub (contDiff_symB2.comp (contDiff_euc3_coord 2))).mul
      (contDiff_euc3_coord 2)).add
      (contDiff_const.mul (contDiff_symB2_mul_symSign.comp (contDiff_euc3_coord 2)))
  · exact ((contDiff_const.sub (contDiff_symB1.comp (contDiff_euc3_coord 1))).mul
      (contDiff_euc3_coord 0)).sub (contDiff_symB1.comp (contDiff_euc3_coord 1))
  · exact ((contDiff_const.sub (contDiff_symB2.comp (contDiff_euc3_coord 1))).mul
      (contDiff_euc3_coord 1)).add
      (contDiff_const.mul (contDiff_symB2_mul_symSign.comp (contDiff_euc3_coord 1)))

lemma contDiff_symN1 : ContDiff ℝ ∞ symN1 := by
  have heq : symN1 = fun q : Euc 3 =>
      WithLp.toLp 2 (fun i : Fin 4 =>
        ![fun q : Euc 3 => (1 - symBn (q 2) - symBn (q 1)) * q 0,
          fun q : Euc 3 => (1 - symBn (q 2) - symBn (q 1)) * q 2 + symBn (q 2) * symSign (q 2),
          fun q : Euc 3 => (1 - symBn (q 2) - symBn (q 1)) * q 0,
          fun q : Euc 3 => (1 - symBn (q 2) - symBn (q 1)) * q 1 + symBn (q 1) * symSign (q 1)] i q) := by
    funext q; ext i; fin_cases i <;> rfl
  rw [heq]
  have hcoef : ContDiff ℝ ∞ (fun q : Euc 3 => 1 - symBn (q 2) - symBn (q 1)) :=
    (contDiff_const.sub (contDiff_symBn.comp (contDiff_euc3_coord 2))).sub
      (contDiff_symBn.comp (contDiff_euc3_coord 1))
  refine contDiff_toLp4 fun i => ?_
  fin_cases i
  · exact hcoef.mul (contDiff_euc3_coord 0)
  · exact (hcoef.mul (contDiff_euc3_coord 2)).add (contDiff_symBn_mul_symSign.comp (contDiff_euc3_coord 2))
  · exact hcoef.mul (contDiff_euc3_coord 0)
  · exact (hcoef.mul (contDiff_euc3_coord 1)).add (contDiff_symBn_mul_symSign.comp (contDiff_euc3_coord 1))

lemma contDiff_symN2 : ContDiff ℝ ∞ symN2 := by
  have heq : symN2 = fun q : Euc 3 =>
      WithLp.toLp 2 (fun i : Fin 4 =>
        ![fun q : Euc 3 => 1 - symBn (q 1),
          fun _ : Euc 3 => (0 : ℝ),
          fun q : Euc 3 => -(1 - symBn (q 2)),
          fun _ : Euc 3 => (0 : ℝ)] i q) := by
    funext q; ext i; fin_cases i <;> rfl
  rw [heq]
  refine contDiff_toLp4 fun i => ?_
  fin_cases i
  · exact contDiff_const.sub (contDiff_symBn.comp (contDiff_euc3_coord 1))
  · exact contDiff_const
  · exact (contDiff_const.sub (contDiff_symBn.comp (contDiff_euc3_coord 2))).neg
  · exact contDiff_const

lemma contDiff_symModel (ε η : ℝ) : ContDiff ℝ ∞ (symModel ε η) := by
  unfold symModel
  have hw0 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => η * p.2 0) :=
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)
  have hw1 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => η * p.2 1) :=
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd)
  exact ((contDiff_symCore ε).comp contDiff_fst).add
    (hw0.smul (contDiff_symN2.comp contDiff_fst)) |>.add
    (hw1.smul (contDiff_symN1.comp contDiff_fst))

lemma symModel_zero (ε η : ℝ) (q : Euc 3) : symModel ε η (q, 0) = symCore ε q := by
  simp [symModel]

lemma symModel_scale (ε η : ℝ) (q : Euc 3) (w : Euc 2) :
    symModel ε η (q, w) = symModel ε 1 (q, η • w) := by
  ext i; fin_cases i <;> simp [symModel]

lemma symModel_eq_capB {ε η : ℝ} (q : SphereS2) (w : Euc 2) (hz : 7 / 8 ≤ |q.1 2|) :
    symModel ε η (q.1, w) =
      WithLp.toLp 2 ![
        -1 + η * w 0,
        symSign (q.1 2) * (ε + η * w 1),
        q.1 0,
        q.1 1
      ] := by
  have hy : |q.1 1| < 23 / 32 := sphereS2_y_small_of_z_ge (by linarith)
  have hbnz : symBn (q.1 2) = 1 := symBn_eq_one (by linarith)
  have hb1z : symB1 (q.1 2) = 1 := symB1_eq_one (by linarith)
  have hb2z : symB2 (q.1 2) = 1 := symB2_eq_one hz
  have hbny : symBn (q.1 1) = 0 := symBn_eq_zero hy.le
  have hb1y : symB1 (q.1 1) = 0 := symB1_eq_zero (by linarith)
  have hb2y : symB2 (q.1 1) = 0 := symB2_eq_zero (by linarith)
  ext i; fin_cases i
  all_goals simp [symModel, symCore, symN1, symN2, hbnz, hb1z, hb2z, hbny, hb1y, hb2y]; try ring

lemma symModel_eq_capA {ε η : ℝ} (q : SphereS2) (w : Euc 2) (hy : 7 / 8 ≤ |q.1 1|) :
    symModel ε η (q.1, w) =
      WithLp.toLp 2 ![
        q.1 0,
        q.1 2,
        -1 - η * w 0,
        symSign (q.1 1) * (ε + η * w 1)
      ] := by
  have hz : |q.1 2| < 23 / 32 := sphereS2_z_small_of_y_ge (by linarith)
  have hbny : symBn (q.1 1) = 1 := symBn_eq_one (by linarith)
  have hb1y : symB1 (q.1 1) = 1 := symB1_eq_one (by linarith)
  have hb2y : symB2 (q.1 1) = 1 := symB2_eq_one hy
  have hbnz : symBn (q.1 2) = 0 := symBn_eq_zero hz.le
  have hb1z : symB1 (q.1 2) = 0 := symB1_eq_zero (by linarith)
  have hb2z : symB2 (q.1 2) = 0 := symB2_eq_zero (by linarith)
  ext i; fin_cases i
  all_goals simp [symModel, symCore, symN1, symN2, hbnz, hb1z, hb2z, hbny, hb1y, hb2y]; try ring

end SymModelDef

/-! ## Section 2: Core Injectivity, Ball-2 Containment, Unique Hit & Push-Off Bounds -/

section SymCoreGeometry

private lemma symCore_signed_coord_pos {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    0 < (1 - symB2 t) * t + ε * (symB2 t * symSign t) := by
  rw [symSign_pos ht, mul_one]
  have hb := symB2_bounds t
  by_cases h0 : symB2 t = 0
  · rw [h0]; linarith
  · have hbpos : 0 < symB2 t := lt_of_le_of_ne hb.1 (Ne.symm h0)
    nlinarith

private lemma symCore_signed_coord_neg {ε t : ℝ} (hε : 0 < ε) (ht : t < 0) :
    (1 - symB2 t) * t + ε * (symB2 t * symSign t) < 0 := by
  rw [symSign_neg ht]
  have hb := symB2_bounds t
  by_cases h0 : symB2 t = 0
  · rw [h0]; linarith
  · have hbpos : 0 < symB2 t := lt_of_le_of_ne hb.1 (Ne.symm h0)
    nlinarith

private lemma symCore_signed_coord_eq_zero_iff {ε t : ℝ} (hε : 0 < ε) :
    (1 - symB2 t) * t + ε * (symB2 t * symSign t) = 0 ↔ t = 0 := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · linarith [symCore_signed_coord_neg hε hneg]
    · linarith [symCore_signed_coord_pos hε hpos]
  · intro h; subst h; rw [symB2_eq_zero (by norm_num)]; ring

private lemma symCore_fst_norm_ge_of_z {ε : ℝ} {q : SphereS2}
    (hz : 3 / 4 < |q.1 2|) :
    9 / 16 ≤ symCore ε q.1 0 ^ 2 + symCore ε q.1 1 ^ 2 := by
  by_cases h13 : |q.1 2| ≤ 13 / 16
  · have hb2 : symB2 (q.1 2) = 0 := symB2_eq_zero h13
    have h1 : symCore ε q.1 1 = q.1 2 := by simp [symCore, hb2]
    rw [h1]
    have hzsq : (3 / 4 : ℝ) ^ 2 < q.1 2 ^ 2 := sq_lt_sq_of_lt_abs (by norm_num) hz
    nlinarith [sq_nonneg (symCore ε q.1 0)]
  · push Not at h13
    have hb1 : symB1 (q.1 2) = 1 := symB1_eq_one h13.le
    have h0 : symCore ε q.1 0 = -1 := by simp [symCore, hb1]
    rw [h0]
    nlinarith [sq_nonneg (symCore ε q.1 1)]

private lemma symCore_snd_norm_ge_of_y {ε : ℝ} {q : SphereS2}
    (hy : 3 / 4 < |q.1 1|) :
    9 / 16 ≤ symCore ε q.1 2 ^ 2 + symCore ε q.1 3 ^ 2 := by
  by_cases h13 : |q.1 1| ≤ 13 / 16
  · have hb2 : symB2 (q.1 1) = 0 := symB2_eq_zero h13
    have h3 : symCore ε q.1 3 = q.1 1 := by simp [symCore, hb2]
    rw [h3]
    have hysq : (3 / 4 : ℝ) ^ 2 < q.1 1 ^ 2 := sq_lt_sq_of_lt_abs (by norm_num) hy
    nlinarith [sq_nonneg (symCore ε q.1 2)]
  · push Not at h13
    have hb1 : symB1 (q.1 1) = 1 := symB1_eq_one h13.le
    have h2 : symCore ε q.1 2 = -1 := by simp [symCore, hb1]
    rw [h2]
    nlinarith [sq_nonneg (symCore ε q.1 3)]

private lemma symCore_0_of_z_le {ε : ℝ} {q : Euc 3} (hz : |q 2| ≤ 3 / 4) :
    symCore ε q 0 = q 0 := by simp [symCore, symB1_eq_zero hz]

private lemma symCore_1_of_z_le {ε : ℝ} {q : Euc 3} (hz : |q 2| ≤ 13 / 16) :
    symCore ε q 1 = q 2 := by simp [symCore, symB2_eq_zero hz]

private lemma symCore_2_of_y_le {ε : ℝ} {q : Euc 3} (hy : |q 1| ≤ 3 / 4) :
    symCore ε q 2 = q 0 := by simp [symCore, symB1_eq_zero hy]

private lemma symCore_3_of_y_le {ε : ℝ} {q : Euc 3} (hy : |q 1| ≤ 13 / 16) :
    symCore ε q 3 = q 1 := by simp [symCore, symB2_eq_zero hy]

/-- **Global Core Injectivity**: `symCore ε` is globally injective on `SphereS2` for every `ε > 0`. -/
theorem symCore_injective {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (fun q : SphereS2 => symCore ε q.1) := by
  intro q₁ q₂ hEq
  have hc0 : symCore ε q₁.1 0 = symCore ε q₂.1 0 := congrArg (fun z : Euc4 => z 0) hEq
  have hc1 : symCore ε q₁.1 1 = symCore ε q₂.1 1 := congrArg (fun z : Euc4 => z 1) hEq
  have hc2 : symCore ε q₁.1 2 = symCore ε q₂.1 2 := congrArg (fun z : Euc4 => z 2) hEq
  have hc3 : symCore ε q₁.1 3 = symCore ε q₂.1 3 := congrArg (fun z : Euc4 => z 3) hEq
  have hsq1 := sphereS2_coord_sq_sum q₁
  have hsq2 := sphereS2_coord_sq_sum q₂
  have recover_z : ∀ {a b : SphereS2}, a.1 0 = b.1 0 → a.1 1 = b.1 1 →
      symCore ε a.1 1 = symCore ε b.1 1 → a = b := fun {a b} h0 h1 hsc => by
    have ha := sphereS2_coord_sq_sum a
    have hb := sphereS2_coord_sq_sum b
    have hsq : a.1 2 ^ 2 = b.1 2 ^ 2 := by rw [h0, h1] at ha; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hz | hz
    · exact Subtype.ext (by ext i; fin_cases i <;> assumption)
    · by_cases h0z : b.1 2 = 0
      · exact Subtype.ext (by ext i; fin_cases i <;> simp [h0, h1, hz, h0z])
      · exfalso
        change (1 - symB2 (a.1 2)) * a.1 2 + ε * (symB2 (a.1 2) * symSign (a.1 2)) =
          (1 - symB2 (b.1 2)) * b.1 2 + ε * (symB2 (b.1 2) * symSign (b.1 2)) at hsc
        rcases lt_or_gt_of_ne h0z with hneg | hpos
        · have hA := symCore_signed_coord_pos hε (by linarith : 0 < a.1 2)
          have hB := symCore_signed_coord_neg hε hneg
          linarith
        · have hA := symCore_signed_coord_neg hε (by linarith : a.1 2 < 0)
          have hB := symCore_signed_coord_pos hε hpos
          linarith
  have recover_y : ∀ {a b : SphereS2}, a.1 0 = b.1 0 → a.1 2 = b.1 2 →
      symCore ε a.1 3 = symCore ε b.1 3 → a = b := fun {a b} h0 h2 hsc => by
    have ha := sphereS2_coord_sq_sum a
    have hb := sphereS2_coord_sq_sum b
    have hsq : a.1 1 ^ 2 = b.1 1 ^ 2 := by rw [h0, h2] at ha; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hy | hy
    · exact Subtype.ext (by ext i; fin_cases i <;> assumption)
    · by_cases h0y : b.1 1 = 0
      · exact Subtype.ext (by ext i; fin_cases i <;> simp [h0, h2, hy, h0y])
      · exfalso
        change (1 - symB2 (a.1 1)) * a.1 1 + ε * (symB2 (a.1 1) * symSign (a.1 1)) =
          (1 - symB2 (b.1 1)) * b.1 1 + ε * (symB2 (b.1 1) * symSign (b.1 1)) at hsc
        rcases lt_or_gt_of_ne h0y with hneg | hpos
        · have hA := symCore_signed_coord_pos hε (by linarith : 0 < a.1 1)
          have hB := symCore_signed_coord_neg hε hneg
          linarith
        · have hA := symCore_signed_coord_neg hε (by linarith : a.1 1 < 0)
          have hB := symCore_signed_coord_pos hε hpos
          linarith
  by_cases hz1 : 3 / 4 < |q₁.1 2|
  · have hy1 : |q₁.1 1| < 23 / 32 := sphereS2_y_small_of_z_ge (by linarith)
    have h2_q1 := symCore_2_of_y_le (ε := ε) (by linarith : |q₁.1 1| ≤ 3 / 4)
    have h3_q1 := symCore_3_of_y_le (ε := ε) (by linarith : |q₁.1 1| ≤ 13 / 16)
    by_cases hy2 : 3 / 4 < |q₂.1 1|
    · exfalso
      have hge := symCore_fst_norm_ge_of_z (ε := ε) hz1
      have hz2 : |q₂.1 2| < 23 / 32 := sphereS2_z_small_of_y_ge (by linarith)
      have h0_q2 := symCore_0_of_z_le (ε := ε) (by linarith : |q₂.1 2| ≤ 3 / 4)
      have h1_q2 := symCore_1_of_z_le (ε := ε) (by linarith : |q₂.1 2| ≤ 13 / 16)
      rw [hc0, hc1, h0_q2, h1_q2] at hge
      have hysq2 : (3 / 4 : ℝ) ^ 2 < q₂.1 1 ^ 2 := sq_lt_sq_of_lt_abs (by norm_num) hy2
      linarith
    · push Not at hy2
      have h2_q2 := symCore_2_of_y_le (ε := ε) hy2
      have h3_q2 := symCore_3_of_y_le (ε := ε) (by linarith : |q₂.1 1| ≤ 13 / 16)
      exact recover_z (by linarith) (by linarith) hc1
  · push Not at hz1
    by_cases hy1 : 3 / 4 < |q₁.1 1|
    · have h0_q1 := symCore_0_of_z_le (ε := ε) hz1
      have h1_q1 := symCore_1_of_z_le (ε := ε) (by linarith : |q₁.1 2| ≤ 13 / 16)
      by_cases hz2 : 3 / 4 < |q₂.1 2|
      · exfalso
        have hge := symCore_snd_norm_ge_of_y (ε := ε) hy1
        have hy2 : |q₂.1 1| < 23 / 32 := sphereS2_y_small_of_z_ge (by linarith)
        have h2_q2 := symCore_2_of_y_le (ε := ε) (by linarith : |q₂.1 1| ≤ 3 / 4)
        have h3_q2 := symCore_3_of_y_le (ε := ε) (by linarith : |q₂.1 1| ≤ 13 / 16)
        rw [hc2, hc3, h2_q2, h3_q2] at hge
        have hzsq2 : (3 / 4 : ℝ) ^ 2 < q₂.1 2 ^ 2 := sq_lt_sq_of_lt_abs (by norm_num) hz2
        linarith
      · push Not at hz2
        have h0_q2 := symCore_0_of_z_le (ε := ε) hz2
        have h1_q2 := symCore_1_of_z_le (ε := ε) (by linarith : |q₂.1 2| ≤ 13 / 16)
        exact recover_y (by linarith) (by linarith) hc3
    · push Not at hy1
      have h0_q1 := symCore_0_of_z_le (ε := ε) hz1
      have h1_q1 := symCore_1_of_z_le (ε := ε) (by linarith : |q₁.1 2| ≤ 13 / 16)
      have h2_q1 := symCore_2_of_y_le (ε := ε) hy1
      have h3_q1 := symCore_3_of_y_le (ε := ε) (by linarith : |q₁.1 1| ≤ 13 / 16)
      by_cases hz2 : 3 / 4 < |q₂.1 2|
      · exfalso
        have hy2 : |q₂.1 1| < 23 / 32 := sphereS2_y_small_of_z_ge (by linarith)
        have h2_q2 := symCore_2_of_y_le (ε := ε) (by linarith : |q₂.1 1| ≤ 3 / 4)
        have h3_q2 := symCore_3_of_y_le (ε := ε) (by linarith : |q₂.1 1| ≤ 13 / 16)
        have hx : q₁.1 0 = q₂.1 0 := by linarith
        have hy : q₁.1 1 = q₂.1 1 := by linarith
        have h1 : q₁.1 2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := sq_le_sq_of_abs_le hz1
        have h2 : (3 / 4 : ℝ) ^ 2 < q₂.1 2 ^ 2 := sq_lt_sq_of_lt_abs (by norm_num) hz2
        rw [hx, hy] at hsq1; linarith
      · push Not at hz2
        by_cases hy2 : 3 / 4 < |q₂.1 1|
        · exfalso
          have h0_q2 := symCore_0_of_z_le (ε := ε) hz2
          have h1_q2 := symCore_1_of_z_le (ε := ε) (by linarith : |q₂.1 2| ≤ 13 / 16)
          have hx : q₁.1 0 = q₂.1 0 := by linarith
          have hz : q₁.1 2 = q₂.1 2 := by linarith
          have h1 : q₁.1 1 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := sq_le_sq_of_abs_le hy1
          have h2 : (3 / 4 : ℝ) ^ 2 < q₂.1 1 ^ 2 := sq_lt_sq_of_lt_abs (by norm_num) hy2
          rw [hx, hz] at hsq1; linarith
        · push Not at hy2
          have h0_q2 := symCore_0_of_z_le (ε := ε) hz2
          have h1_q2 := symCore_1_of_z_le (ε := ε) (by linarith : |q₂.1 2| ≤ 13 / 16)
          have h3_q2 := symCore_3_of_y_le (ε := ε) (by linarith : |q₂.1 1| ≤ 13 / 16)
          have e0 : q₁.1 0 = q₂.1 0 := by linarith
          have e1 : q₁.1 1 = q₂.1 1 := by linarith
          have e2 : q₁.1 2 = q₂.1 2 := by linarith
          exact Subtype.ext (by ext i; fin_cases i <;> assumption)

/-- Core norm bound `‖symCore ε q‖² < 3` for `0 < ε ≤ 1/4`. -/
lemma symCore_norm_sq_lt_three {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (q : SphereS2) :
    ‖symCore ε q.1‖ ^ 2 < 3 := by
  have hsq := sphereS2_coord_sq_sum q
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  have hcoord_le1 : ∀ t : ℝ, |t| ≤ 1 → |((1 - symB2 t) * t + ε * (symB2 t * symSign t))| ≤ 1 := by
    intro t ht
    have hb := symB2_bounds t
    calc |(1 - symB2 t) * t + ε * (symB2 t * symSign t)|
        ≤ |(1 - symB2 t) * t| + |ε * (symB2 t * symSign t)| := abs_add_le _ _
      _ = (1 - symB2 t) * |t| + ε * symB2 t := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hε0,
            abs_of_nonneg hb.1, abs_symSign, mul_one]
      _ ≤ (1 - symB2 t) * 1 + 1 * symB2 t := by nlinarith
      _ = 1 := by ring
  have hx_le : |q.1 0| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)])
  have hy_le : |q.1 1| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 2)])
  have hz_le : |q.1 2| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)])
  by_cases hz : 3 / 4 < |q.1 2|
  · have hy : |q.1 1| < 23 / 32 := sphereS2_y_small_of_z_ge (by linarith)
    have h2 := symCore_2_of_y_le (ε := ε) (by linarith : |q.1 1| ≤ 3 / 4)
    have h3 := symCore_3_of_y_le (ε := ε) (by linarith : |q.1 1| ≤ 13 / 16)
    have hb1 := symB1_bounds (q.1 2)
    have h0_abs : |symCore ε q.1 0| ≤ 1 := by
      change |(1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2)| ≤ 1
      calc |(1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2)|
          ≤ |(1 - symB1 (q.1 2)) * q.1 0| + |symB1 (q.1 2)| := abs_sub _ _
        _ = (1 - symB1 (q.1 2)) * |q.1 0| + symB1 (q.1 2) := by
            rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb1.1]
        _ ≤ (1 - symB1 (q.1 2)) * 1 + symB1 (q.1 2) := by nlinarith
        _ = 1 := by ring
    have h0sq : symCore ε q.1 0 ^ 2 ≤ 1 := by simpa using sq_le_sq_of_abs_le h0_abs
    have h1sq : symCore ε q.1 1 ^ 2 ≤ 1 := by
      have := sq_le_sq_of_abs_le (hcoord_le1 (q.1 2) hz_le)
      change ((1 - symB2 (q.1 2)) * q.1 2 + ε * (symB2 (q.1 2) * symSign (q.1 2))) ^ 2 ≤ 1
      linarith
    have hzsq : (3 / 4 : ℝ) ^ 2 < q.1 2 ^ 2 := sq_lt_sq_of_lt_abs (by norm_num) hz
    rw [h2, h3]; linarith
  · push Not at hz
    by_cases hy : 3 / 4 < |q.1 1|
    · have h0 := symCore_0_of_z_le (ε := ε) hz
      have h1 := symCore_1_of_z_le (ε := ε) (by linarith : |q.1 2| ≤ 13 / 16)
      have hb1 := symB1_bounds (q.1 1)
      have h2_abs : |symCore ε q.1 2| ≤ 1 := by
        change |(1 - symB1 (q.1 1)) * q.1 0 - symB1 (q.1 1)| ≤ 1
        calc |(1 - symB1 (q.1 1)) * q.1 0 - symB1 (q.1 1)|
            ≤ |(1 - symB1 (q.1 1)) * q.1 0| + |symB1 (q.1 1)| := abs_sub _ _
          _ = (1 - symB1 (q.1 1)) * |q.1 0| + symB1 (q.1 1) := by
              rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb1.1]
          _ ≤ (1 - symB1 (q.1 1)) * 1 + symB1 (q.1 1) := by nlinarith
          _ = 1 := by ring
      have h2sq : symCore ε q.1 2 ^ 2 ≤ 1 := by simpa using sq_le_sq_of_abs_le h2_abs
      have h3sq : symCore ε q.1 3 ^ 2 ≤ 1 := by
        have := sq_le_sq_of_abs_le (hcoord_le1 (q.1 1) hy_le)
        change ((1 - symB2 (q.1 1)) * q.1 1 + ε * (symB2 (q.1 1) * symSign (q.1 1))) ^ 2 ≤ 1
        linarith
      have hysq : (3 / 4 : ℝ) ^ 2 < q.1 1 ^ 2 := sq_lt_sq_of_lt_abs (by norm_num) hy
      rw [h0, h1]; linarith
    · push Not at hy
      have h0 := symCore_0_of_z_le (ε := ε) hz
      have h1 := symCore_1_of_z_le (ε := ε) (by linarith : |q.1 2| ≤ 13 / 16)
      have h2 := symCore_2_of_y_le (ε := ε) hy
      have h3 := symCore_3_of_y_le (ε := ε) (by linarith : |q.1 1| ≤ 13 / 16)
      rw [h0, h1, h2, h3]; nlinarith

lemma symCore_mem_ball2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (q : SphereS2) :
    symCore ε q.1 ∈ Metric.ball (0 : Euc4) 2 := by
  rw [Metric.mem_ball, dist_zero_right]
  have h3 := symCore_norm_sq_lt_three hε0 hε1 q
  nlinarith [norm_nonneg (symCore ε q.1)]

private lemma symN2_norm_le_two (q : SphereS2) : ‖symN2 q.1‖ ≤ 2 := by
  have htz := symBn_bounds (q.1 2)
  have hty := symBn_bounds (q.1 1)
  have hnsq : ‖symN2 q.1‖ ^ 2 ≤ 4 := by
    unfold symN2; rw [norm_sq_toLp4]; nlinarith
  nlinarith [norm_nonneg (symN2 q.1)]

private lemma symN1_norm_le_four (q : SphereS2) : ‖symN1 q.1‖ ≤ 4 := by
  have htz := symBn_bounds (q.1 2)
  have hty := symBn_bounds (q.1 1)
  have hsq := sphereS2_coord_sq_sum q
  have hle : symBn (q.1 2) + symBn (q.1 1) ≤ 1 := by
    by_cases hzm : 23 / 32 ≤ |q.1 2|
    · rw [symBn_eq_zero (sphereS2_y_small_of_z_ge hzm).le]; linarith
    · push Not at hzm; rw [symBn_eq_zero hzm.le]; linarith
  have hcoef : |1 - symBn (q.1 2) - symBn (q.1 1)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hx_le : |q.1 0| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)])
  have hy_le : |q.1 1| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 2)])
  have hz_le : |q.1 2| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)])
  have h0_abs : |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 0| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (q.1 0)]
  have h1_abs : |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 2 + symBn (q.1 2) * symSign (q.1 2)| ≤ 2 := by
    calc _ ≤ |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 2| + |symBn (q.1 2) * symSign (q.1 2)| := abs_add_le _ _
      _ = |1 - symBn (q.1 2) - symBn (q.1 1)| * |q.1 2| + symBn (q.1 2) := by
          rw [abs_mul, abs_mul (symBn _), abs_of_nonneg htz.1, abs_symSign, mul_one]
      _ ≤ 2 := by nlinarith [abs_nonneg (q.1 2)]
  have h3_abs : |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 1 + symBn (q.1 1) * symSign (q.1 1)| ≤ 2 := by
    calc _ ≤ |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 1| + |symBn (q.1 1) * symSign (q.1 1)| := abs_add_le _ _
      _ = |1 - symBn (q.1 2) - symBn (q.1 1)| * |q.1 1| + symBn (q.1 1) := by
          rw [abs_mul, abs_mul (symBn _), abs_of_nonneg hty.1, abs_symSign, mul_one]
      _ ≤ 2 := by nlinarith [abs_nonneg (q.1 1)]
  have hnsq : ‖symN1 q.1‖ ^ 2 ≤ 16 := by
    unfold symN1; dsimp only; rw [norm_sq_toLp4]
    have s0 : ((1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 0) ^ 2 ≤ 1 := by simpa using sq_le_sq_of_abs_le h0_abs
    have s1 : ((1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 2 + symBn (q.1 2) * symSign (q.1 2)) ^ 2 ≤ 4 := by
      have := sq_le_sq_of_abs_le h1_abs; linarith
    have s3 : ((1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 1 + symBn (q.1 1) * symSign (q.1 1)) ^ 2 ≤ 4 := by
      have := sq_le_sq_of_abs_le h3_abs; linarith
    linarith
  nlinarith [norm_nonneg (symN1 q.1)]

lemma symModel_norm_lt_two_of_le {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 64) (q : SphereS2) {w : Euc 2} (hw : ‖w‖ ≤ 2) :
    symModel ε η (q.1, w) ∈ Metric.ball (0 : Euc4) 2 := by
  have hcore_sq := symCore_norm_sq_lt_three hε0 hε1 q
  have hcore : ‖symCore ε q.1‖ ≤ 175 / 100 := by
    have : ‖symCore ε q.1‖ ^ 2 < (175 / 100 : ℝ) ^ 2 := by linarith
    nlinarith [norm_nonneg (symCore ε q.1)]
  have hN2 := symN2_norm_le_two q
  have hN1 := symN1_norm_le_four q
  have hw0 : |w 0| ≤ 2 := (PiLp.norm_apply_le w (0 : Fin 2)).trans hw
  have hw1 : |w 1| ≤ 2 := (PiLp.norm_apply_le w (1 : Fin 2)).trans hw
  rw [Metric.mem_ball, dist_zero_right]
  unfold symModel
  calc ‖symCore ε q.1 + (η * w 0) • symN2 q.1 + (η * w 1) • symN1 q.1‖
      ≤ ‖symCore ε q.1 + (η * w 0) • symN2 q.1‖ + ‖(η * w 1) • symN1 q.1‖ := norm_add_le _ _
    _ ≤ ‖symCore ε q.1‖ + ‖(η * w 0) • symN2 q.1‖ + ‖(η * w 1) • symN1 q.1‖ := by
        linarith [norm_add_le (symCore ε q.1) ((η * w 0) • symN2 q.1)]
    _ = ‖symCore ε q.1‖ + |η * w 0| * ‖symN2 q.1‖ + |η * w 1| * ‖symN1 q.1‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ = ‖symCore ε q.1‖ + (η * |w 0|) * ‖symN2 q.1‖ + (η * |w 1|) * ‖symN1 q.1‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hη0]
    _ < 2 := by
        have ht1 : η * |w 0| ≤ 1 / 32 := by nlinarith [abs_nonneg (w 0)]
        have ht2 : η * |w 1| ≤ 1 / 32 := by nlinarith [abs_nonneg (w 1)]
        have hp1 : (η * |w 0|) * ‖symN2 q.1‖ ≤ 1 / 16 := by nlinarith [mul_nonneg hη0 (abs_nonneg (w 0)), norm_nonneg (symN2 q.1)]
        have hp2 : (η * |w 1|) * ‖symN1 q.1‖ ≤ 1 / 8 := by nlinarith [mul_nonneg hη0 (abs_nonneg (w 1)), norm_nonneg (symN1 q.1)]
        linarith

/-- Canonical Whitney-hit pole `(+1, 0, 0) : SphereS2` of `symCore`. -/
def symHitPole : SphereS2 :=
  ⟨WithLp.toLp 2 ![(1 : ℝ), 0, 0], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0, 0] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0, 0] : Euc 3)]⟩

lemma symCore_at_hitPole (ε : ℝ) :
    symCore ε symHitPole.1 = DiffTop.cliffordParam 1 (0, 0) := by
  have hb1 : symB1 0 = 0 := symB1_eq_zero (by norm_num)
  have hb2 : symB2 0 = 0 := symB2_eq_zero (by norm_num)
  ext i; fin_cases i <;> simp [symCore, symHitPole, DiffTop.cliffordParam, hb1, hb2]

/-- Near `symHitPole`, `symCore ε` is the exact linear map `r ↦ (r 0, r 2, r 0, r 1)`. -/
lemma symCore_eventuallyEq_linear_at_hitPole (ε : ℝ) :
    symCore ε =ᶠ[𝓝 symHitPole.1] fun r : Euc 3 => WithLp.toLp 2 ![r 0, r 2, r 0, r 1] := by
  have hz : |symHitPole.1 2| < 3 / 4 := by simp [symHitPole]
  have hy : |symHitPole.1 1| < 3 / 4 := by simp [symHitPole]
  filter_upwards [Filter.inter_mem
    ((isOpen_lt ((contDiff_euc3_coord 2).continuous.abs) continuous_const).mem_nhds hz)
    ((isOpen_lt ((contDiff_euc3_coord 1).continuous.abs) continuous_const).mem_nhds hy)] with r ⟨hrz, hry⟩
  change |r 2| < 3 / 4 at hrz
  change |r 1| < 3 / 4 at hry
  ext i; fin_cases i <;>
    simp [symCore, symB1_eq_zero hrz.le, symB1_eq_zero hry.le,
      symB2_eq_zero (by linarith : |r 2| ≤ 13 / 16),
      symB2_eq_zero (by linarith : |r 1| ≤ 13 / 16)]

lemma symCore_fderiv_at_hitPole (ε : ℝ) (v : Euc 3) :
    fderiv ℝ (symCore ε) symHitPole.1 v = WithLp.toLp 2 ![v 0, v 2, v 0, v 1] := by
  let L_lin : Euc 3 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi
        ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3),
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3),
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3),
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)])
  have hL_eq : (fun r : Euc 3 => WithLp.toLp 2 ![r 0, r 2, r 0, r 1]) = L_lin := by
    funext r; ext i; fin_cases i <;> rfl
  rw [(symCore_eventuallyEq_linear_at_hitPole ε).fderiv_eq, hL_eq, L_lin.fderiv]
  exact (congrFun hL_eq v).symm

/-- **Unique Hit with `ModelWhitneyQuarter`**: `symCore ε q ∈ ModelWhitneyQuarter` iff
`q = symHitPole`. -/
theorem symCore_mem_whitneyQuarter_iff {ε : ℝ} (hε : 0 < ε) (q : SphereS2) :
    symCore ε q.1 ∈ DiffTop.ModelWhitneyQuarter ↔ q = symHitPole := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have hz0 : q.1 2 = 0 := (symCore_signed_coord_eq_zero_iff hε).mp h1
    have hy0 : q.1 1 = 0 := (symCore_signed_coord_eq_zero_iff hε).mp h3
    have h0' : q.1 0 = symCore ε q.1 0 := by
      simp [symCore, hz0, symB1_eq_zero (by norm_num : |(0 : ℝ)| ≤ 3 / 4)]
    have hsq := sphereS2_coord_sq_sum q
    rw [hy0, hz0] at hsq
    have hx1 : q.1 0 = 1 := by nlinarith
    exact Subtype.ext (by ext i; fin_cases i <;> simp [symHitPole, hx1, hy0, hz0])
  · rintro rfl
    rw [symCore_at_hitPole]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [DiffTop.cliffordParam]

/-- Outside the 4 cap zones `{|z| ≥ 7/8} ∪ {|y| ≥ 7/8}`, `symCore ε` avoids `PlaneA ∪ PlaneB`. -/
theorem symCore_disjoint_planes_outside_caps {ε : ℝ} (hε : 0 < ε) {q : SphereS2}
    (hz : |q.1 2| < 7 / 8) (hy : |q.1 1| < 7 / 8) :
    symCore ε q.1 ∉ DiffTop.PlaneA ∧ symCore ε q.1 ∉ DiffTop.PlaneB := by
  have hsq := sphereS2_coord_sq_sum q
  constructor
  · rintro ⟨h2, h3⟩
    have hy0 : q.1 1 = 0 := (symCore_signed_coord_eq_zero_iff hε).mp h3
    have hx0 : q.1 0 = 0 := by
      simpa [symCore, hy0, symB1_eq_zero (by norm_num : |(0 : ℝ)| ≤ 3 / 4)] using h2
    rw [hx0, hy0] at hsq
    have : q.1 2 ^ 2 = 1 := by linarith
    have hz1 : |q.1 2| = 1 := by rw [← sq_abs (q.1 2)] at this; nlinarith [abs_nonneg (q.1 2)]
    linarith
  · rintro ⟨h0, h1⟩
    have hz0 : q.1 2 = 0 := (symCore_signed_coord_eq_zero_iff hε).mp h1
    have hx0 : q.1 0 = 0 := by
      simpa [symCore, hz0, symB1_eq_zero (by norm_num : |(0 : ℝ)| ≤ 3 / 4)] using h0
    rw [hx0, hz0] at hsq
    have : q.1 1 ^ 2 = 1 := by linarith
    have hy1 : |q.1 1| = 1 := by rw [← sq_abs (q.1 1)] at this; nlinarith [abs_nonneg (q.1 1)]
    linarith

/-- **B-Ribbon Push-Off Half-Space Bound**: whenever `symCore ε q` hits the `z₂.2 = 0` slice,
`q.1 1 = 0` and `-1 ≤ symCore ε q.1 2`. -/
theorem symCore_pushoff_B_bound {ε : ℝ} (hε : 0 < ε) (q : SphereS2)
    (h3 : symCore ε q.1 3 = 0) :
    q.1 1 = 0 ∧ -1 ≤ symCore ε q.1 2 := by
  have hy0 : q.1 1 = 0 := (symCore_signed_coord_eq_zero_iff hε).mp h3
  have h2 : symCore ε q.1 2 = q.1 0 := by
    simp [symCore, hy0, symB1_eq_zero (by norm_num : |(0 : ℝ)| ≤ 3 / 4)]
  have hsq := sphereS2_coord_sq_sum q
  exact ⟨hy0, by rw [h2]; nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)]⟩

/-- **A-Ribbon Push-Off Half-Space Bound**: whenever `symCore ε q` hits the `z₁.2 = 0` slice,
`q.1 2 = 0` and `-1 ≤ symCore ε q.1 0`. -/
theorem symCore_pushoff_A_bound {ε : ℝ} (hε : 0 < ε) (q : SphereS2)
    (h1 : symCore ε q.1 1 = 0) :
    q.1 2 = 0 ∧ -1 ≤ symCore ε q.1 0 := by
  have hz0 : q.1 2 = 0 := (symCore_signed_coord_eq_zero_iff hε).mp h1
  have h0 : symCore ε q.1 0 = q.1 0 := by
    simp [symCore, hz0, symB1_eq_zero (by norm_num : |(0 : ℝ)| ≤ 3 / 4)]
  have hsq := sphereS2_coord_sq_sum q
  exact ⟨hz0, by rw [h0]; nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)]⟩

end SymCoreGeometry

/-! ## Section 3: Everywhere-Regular Differential (`bij_fderiv`) & Uniform Normal Scale -/

section SymModelRegularity

lemma contDiff_sphereLocalParam4D_local (x : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D x) := by
  unfold sphereLocalParam4D
  split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · exact contDiff_sphereS2HemisphereMinusOriented

lemma sphereLocalParam4D_mem_sphere_local (x : SphereS2) (u : Euc 2) :
    sphereLocalParam4D x u ∈ SphereS2 := by
  unfold sphereLocalParam4D
  split_ifs
  · exact sphereS2HemispherePlus_mem_sphere u
  · exact sphereS2HemisphereMinusOriented_mem_sphere u

lemma sphereS2HemispherePlus_fderiv_inj (u : Euc 2) :
    Function.Injective (fderiv ℝ sphereS2HemispherePlus u) := by
  let invP : Euc 3 → Euc 2 := fun q => WithLp.toLp 2 ![q 0 / (1 + q 2), q 1 / (1 + q 2)]
  have hden : 1 + sphereS2HemispherePlus u 2 ≠ 0 := by
    have hpos : 0 < stereoDenom u := stereoDenom_pos u
    change 1 + (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u ≠ 0
    have hsum : 1 + (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = 2 / stereoDenom u := by
      unfold stereoDenom; field_simp [hpos.ne']; ring
    rw [hsum]; exact div_ne_zero (by norm_num) hpos.ne'
  have hinvP_cd : ContDiffAt ℝ ∞ invP (sphereS2HemispherePlus u) := by
    have heq : invP = fun q : Euc 3 => WithLp.toLp 2 (fun i : Fin 2 =>
        ![fun q : Euc 3 => q 0 / (1 + q 2), fun q : Euc 3 => q 1 / (1 + q 2)] i q) := by
      funext q; ext i; fin_cases i <;> rfl
    rw [heq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (contDiff_euc3_coord 0).contDiffAt.div (contDiffAt_const.add (contDiff_euc3_coord 2).contDiffAt) hden
    · exact (contDiff_euc3_coord 1).contDiffAt.div (contDiffAt_const.add (contDiff_euc3_coord 2).contDiffAt) hden
  have hcomp : invP ∘ sphereS2HemispherePlus = id := by
    funext v
    have hpos : 0 < stereoDenom v := stereoDenom_pos v
    have h1 : 1 + (1 - v 0 ^ 2 - v 1 ^ 2) / stereoDenom v = 2 / stereoDenom v := by
      unfold stereoDenom; field_simp [hpos.ne']; ring
    ext i; fin_cases i
    · change (2 * v 0 / stereoDenom v) / (1 + (1 - v 0 ^ 2 - v 1 ^ 2) / stereoDenom v) = v 0
      rw [h1]; field_simp [hpos.ne']
    · change (2 * v 1 / stereoDenom v) / (1 + (1 - v 0 ^ 2 - v 1 ^ 2) / stereoDenom v) = v 1
      rw [h1]; field_simp [hpos.ne']
  have hfd := fderiv_comp u (hinvP_cd.differentiableAt (by simp))
    (contDiff_sphereS2HemispherePlus.differentiable (by simp) u)
  rw [hcomp, fderiv_id] at hfd
  intro v₁ v₂ hv
  have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hfd
  have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hfd
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [h1, h2, hv]

lemma sphereS2HemisphereMinusOriented_fderiv_inj (u : Euc 2) :
    Function.Injective (fderiv ℝ sphereS2HemisphereMinusOriented u) := by
  let invM : Euc 3 → Euc 2 := fun q => WithLp.toLp 2 ![q 0 / (1 - q 2), -(q 1 / (1 - q 2))]
  have hden : 1 - sphereS2HemisphereMinusOriented u 2 ≠ 0 := by
    have hpos : 0 < stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := stereoDenom_pos _
    change 1 - (u 0 ^ 2 + (-u 1) ^ 2 - 1) / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) ≠ 0
    have hsum : 1 - (u 0 ^ 2 + (-u 1) ^ 2 - 1) / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) =
        2 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := by
      unfold stereoDenom; simp; field_simp [hpos.ne']; ring
    rw [hsum]; exact div_ne_zero (by norm_num) hpos.ne'
  have hinvM_cd : ContDiffAt ℝ ∞ invM (sphereS2HemisphereMinusOriented u) := by
    have heq : invM = fun q : Euc 3 => WithLp.toLp 2 (fun i : Fin 2 =>
        ![fun q : Euc 3 => q 0 / (1 - q 2), fun q : Euc 3 => -(q 1 / (1 - q 2))] i q) := by
      funext q; ext i; fin_cases i <;> rfl
    rw [heq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (contDiff_euc3_coord 0).contDiffAt.div (contDiffAt_const.sub (contDiff_euc3_coord 2).contDiffAt) hden
    · exact ((contDiff_euc3_coord 1).contDiffAt.div (contDiffAt_const.sub (contDiff_euc3_coord 2).contDiffAt) hden).neg
  have hcomp : invM ∘ sphereS2HemisphereMinusOriented = id := by
    funext v
    set v' : Euc 2 := WithLp.toLp 2 ![v 0, -v 1]
    have hpos : 0 < stereoDenom v' := stereoDenom_pos v'
    have h1 : 1 - (v' 0 ^ 2 + v' 1 ^ 2 - 1) / stereoDenom v' = 2 / stereoDenom v' := by
      unfold stereoDenom; field_simp [hpos.ne']; ring
    ext i; fin_cases i
    · change (2 * v' 0 / stereoDenom v') / (1 - (v' 0 ^ 2 + v' 1 ^ 2 - 1) / stereoDenom v') = v 0
      rw [h1]; field_simp [hpos.ne']; simp [v']
    · change -((2 * v' 1 / stereoDenom v') / (1 - (v' 0 ^ 2 + v' 1 ^ 2 - 1) / stereoDenom v')) = v 1
      rw [h1]; field_simp [hpos.ne']; simp [v']
  have hfd := fderiv_comp u (hinvM_cd.differentiableAt (by simp))
    (contDiff_sphereS2HemisphereMinusOriented.differentiable (by simp) u)
  rw [hcomp, fderiv_id] at hfd
  intro v₁ v₂ hv
  have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hfd
  have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hfd
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [h1, h2, hv]

private lemma symModel_bij_at_zero_of_param (ε : ℝ) {η : ℝ} (hη : η ≠ 0)
    (P : Euc 2 → Euc 3) (hP_cd : ContDiff ℝ ∞ P) (hP_mem : ∀ u, P u ∈ SphereS2)
    (hP_inj : ∀ u, Function.Injective (fderiv ℝ P u)) (u₀ : Euc 2) :
    let F : Euc4 → Euc4 := fun z =>
      symModel ε η (P (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    Function.Bijective (fderiv ℝ F (euc2ProdToEuc4 (u₀, 0))) := by
  intro F
  set q : SphereS2 := ⟨P u₀, hP_mem u₀⟩
  set z₀ : Euc4 := euc2ProdToEuc4 (u₀, 0)
  suffices hinj : Function.Injective (fderiv ℝ F z₀).toLinearMap by
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  set du : Euc 2 := (euc4ToEuc2Prod v).1
  set dw : Euc 2 := (euc4ToEuc2Prod v).2
  have hp_diff : DifferentiableAt ℝ P u₀ := hP_cd.differentiable (by simp) u₀
  set dq : Euc 3 := fderiv ℝ P u₀ du
  have hdq_orth : q.1 0 * dq 0 + q.1 1 * dq 1 + q.1 2 * dq 2 = 0 :=
    sphereS2_tangent_orth hP_cd hP_mem u₀ du
  have hFv : fderiv ℝ F z₀ v =
      fderiv ℝ (symCore ε) q.1 dq + (η * dw 0) • symN2 q.1 + (η * dw 1) • symN1 q.1 := by
    have h1 : HasFDerivAt (fun z : Euc4 => symCore ε (P (euc4ToEuc2Prod z).1))
        ((fderiv ℝ (symCore ε) q.1).comp ((fderiv ℝ P u₀).comp euc4FstCLM)) z₀ := by
      have ha : HasFDerivAt (fun z : Euc4 => P (euc4ToEuc2Prod z).1)
          ((fderiv ℝ P u₀).comp euc4FstCLM) z₀ := by
        have hP_at : HasFDerivAt P (fderiv ℝ P u₀) (euc4ToEuc2Prod z₀).1 := by
          rw [show (euc4ToEuc2Prod z₀).1 = u₀ by simp [z₀]]
          exact hp_diff.hasFDerivAt
        exact hP_at.comp z₀ euc4FstCLM.hasFDerivAt
      have hcore : HasFDerivAt (symCore ε) (fderiv ℝ (symCore ε) q.1)
          (P (euc4ToEuc2Prod z₀).1) := by
        rw [show (euc4ToEuc2Prod z₀).1 = u₀ by simp [z₀]]
        exact ((contDiff_symCore ε).differentiable (by simp) q.1).hasFDerivAt
      exact hcore.comp z₀ ha
    have h2 : HasFDerivAt (fun z : Euc4 => (η * (euc4ToEuc2Prod z).2 0) • symN2 (P (euc4ToEuc2Prod z).1))
        (((η • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)).smulRight (symN2 q.1))) z₀ := by
      have ha : HasFDerivAt (fun z : Euc4 => η * (euc4ToEuc2Prod z).2 0)
          (η • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) z₀ :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).hasFDerivAt).const_mul η
      have hb : HasFDerivAt (fun z : Euc4 => symN2 (P (euc4ToEuc2Prod z).1))
          (fderiv ℝ (fun z : Euc4 => symN2 (P (euc4ToEuc2Prod z).1)) z₀) z₀ :=
        (contDiff_symN2.comp (hP_cd.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff))).differentiable
          (by simp) z₀ |>.hasFDerivAt
      have hz2 : (euc4ToEuc2Prod z₀).2 = 0 := by simp [z₀]
      have hz1 : P (euc4ToEuc2Prod z₀).1 = q.1 := by simp [z₀, q]
      convert ha.smul hb using 1
      ext y; simp [hz2, hz1]
    have h3 : HasFDerivAt (fun z : Euc4 => (η * (euc4ToEuc2Prod z).2 1) • symN1 (P (euc4ToEuc2Prod z).1))
        (((η • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)).smulRight (symN1 q.1))) z₀ := by
      have ha : HasFDerivAt (fun z : Euc4 => η * (euc4ToEuc2Prod z).2 1)
          (η • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) z₀ :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).hasFDerivAt).const_mul η
      have hb : HasFDerivAt (fun z : Euc4 => symN1 (P (euc4ToEuc2Prod z).1))
          (fderiv ℝ (fun z : Euc4 => symN1 (P (euc4ToEuc2Prod z).1)) z₀) z₀ :=
        (contDiff_symN1.comp (hP_cd.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff))).differentiable
          (by simp) z₀ |>.hasFDerivAt
      have hz2 : (euc4ToEuc2Prod z₀).2 = 0 := by simp [z₀]
      have hz1 : P (euc4ToEuc2Prod z₀).1 = q.1 := by simp [z₀, q]
      convert ha.smul hb using 1
      ext y; simp [hz2, hz1]
    have hF_fd : HasFDerivAt F
        ((fderiv ℝ (symCore ε) q.1).comp ((fderiv ℝ P u₀).comp euc4FstCLM) +
          ((η • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)).smulRight (symN2 q.1)) +
          ((η • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)).smulRight (symN1 q.1))) z₀ :=
      (h1.add h2).add h3
    rw [hF_fd.fderiv]
    simp [du, dw, dq, euc4FstCLM, euc4SndCLM]
  have hzero : fderiv ℝ (symCore ε) q.1 dq + (η * dw 0) • symN2 q.1 + (η * dw 1) • symN1 q.1 = 0 := by
    rw [← hFv]; exact hv
  have hsq := sphereS2_coord_sq_sum q
  have hboth : dq = 0 ∧ dw = 0 := by
    by_cases hz : 3 / 4 ≤ |q.1 2|
    · have hy : |q.1 1| < 23 / 32 := sphereS2_y_small_of_z_ge (by linarith)
      have hbnz : symBn (q.1 2) = 1 := symBn_eq_one hz
      have hbny : symBn (q.1 1) = 0 := symBn_eq_zero hy.le
      have hev2 : (fun r : Euc 3 => symCore ε r 2) =ᶠ[𝓝 q.1] fun r => r 0 := by
        filter_upwards [(isOpen_lt ((contDiff_euc3_coord 1).continuous.abs) continuous_const).mem_nhds hy]
          with r hr
        exact symCore_2_of_y_le (by linarith)
      have hev3 : (fun r : Euc 3 => symCore ε r 3) =ᶠ[𝓝 q.1] fun r => r 1 := by
        filter_upwards [(isOpen_lt ((contDiff_euc3_coord 1).continuous.abs) continuous_const).mem_nhds hy]
          with r hr
        exact symCore_3_of_y_le (by linarith)
      have hc2 : (fderiv ℝ (symCore ε) q.1 dq) 2 = dq 0 := by
        have h := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp q.1
          ((contDiff_symCore ε).differentiable (by simp) q.1).hasFDerivAt).fderiv
        have h' : fderiv ℝ (fun r : Euc 3 => r 0) q.1 = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).fderiv
        simpa [h'] using congrArg (fun L : Euc 3 →L[ℝ] ℝ => L dq) (h.symm.trans hev2.fderiv_eq)
      have hc3 : (fderiv ℝ (symCore ε) q.1 dq) 3 = dq 1 := by
        have h := ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp q.1
          ((contDiff_symCore ε).differentiable (by simp) q.1).hasFDerivAt).fderiv
        have h' : fderiv ℝ (fun r : Euc 3 => r 1) q.1 = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).fderiv
        simpa [h'] using congrArg (fun L : Euc 3 →L[ℝ] ℝ => L dq) (h.symm.trans hev3.fderiv_eq)
      have he2 := congrArg (fun z : Euc4 => z 2) hzero
      have he3 := congrArg (fun z : Euc4 => z 3) hzero
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        symN1, symN2, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, hbnz, hbny] at he2 he3
      have hdq0 : dq 0 = 0 := by rw [hc2] at he2; linarith
      have hdq1 : dq 1 = 0 := by rw [hc3] at he3; linarith
      have hz_ne : q.1 2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hz; norm_num at hz
      have hdq2 : dq 2 = 0 :=
        (mul_eq_zero.mp (by rw [hdq0, hdq1] at hdq_orth; linarith)).resolve_left hz_ne
      have hdq_zero : dq = 0 := by ext i; fin_cases i <;> assumption
      rw [hdq_zero, map_zero, zero_add] at hzero
      have he0 := congrArg (fun z : Euc4 => z 0) hzero
      have he1 := congrArg (fun z : Euc4 => z 1) hzero
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        symN1, symN2, Matrix.cons_val_zero, Matrix.cons_val_one, hbnz, hbny] at he0 he1
      have hdw0 : dw 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hη
      have hdw1 : dw 1 = 0 := by
        have hsne : symSign (q.1 2) ≠ 0 := by
          intro h0; have := symSign_sq (q.1 2); rw [h0] at this; norm_num at this
        exact (mul_eq_zero.mp ((mul_eq_zero.mp (by linarith : η * dw 1 * symSign (q.1 2) = 0)).resolve_right hsne)).resolve_left hη
      exact ⟨hdq_zero, by ext i; fin_cases i <;> assumption⟩
    · push Not at hz
      by_cases hy : 3 / 4 ≤ |q.1 1|
      · have hz' : |q.1 2| < 23 / 32 := sphereS2_z_small_of_y_ge (by linarith)
        have hbny : symBn (q.1 1) = 1 := symBn_eq_one hy
        have hbnz : symBn (q.1 2) = 0 := symBn_eq_zero hz'.le
        have hev0 : (fun r : Euc 3 => symCore ε r 0) =ᶠ[𝓝 q.1] fun r => r 0 := by
          filter_upwards [(isOpen_lt ((contDiff_euc3_coord 2).continuous.abs) continuous_const).mem_nhds hz']
            with r hr
          exact symCore_0_of_z_le (by linarith)
        have hev1 : (fun r : Euc 3 => symCore ε r 1) =ᶠ[𝓝 q.1] fun r => r 2 := by
          filter_upwards [(isOpen_lt ((contDiff_euc3_coord 2).continuous.abs) continuous_const).mem_nhds hz']
            with r hr
          exact symCore_1_of_z_le (by linarith)
        have hc0 : (fderiv ℝ (symCore ε) q.1 dq) 0 = dq 0 := by
          have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp q.1
            ((contDiff_symCore ε).differentiable (by simp) q.1).hasFDerivAt).fderiv
          have h' : fderiv ℝ (fun r : Euc 3 => r 0) q.1 = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).fderiv
          simpa [h'] using congrArg (fun L : Euc 3 →L[ℝ] ℝ => L dq) (h.symm.trans hev0.fderiv_eq)
        have hc1 : (fderiv ℝ (symCore ε) q.1 dq) 1 = dq 2 := by
          have h := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp q.1
            ((contDiff_symCore ε).differentiable (by simp) q.1).hasFDerivAt).fderiv
          have h' : fderiv ℝ (fun r : Euc 3 => r 2) q.1 = EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).fderiv
          simpa [h'] using congrArg (fun L : Euc 3 →L[ℝ] ℝ => L dq) (h.symm.trans hev1.fderiv_eq)
        have he0 := congrArg (fun z : Euc4 => z 0) hzero
        have he1 := congrArg (fun z : Euc4 => z 1) hzero
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
          symN1, symN2, Matrix.cons_val_zero, Matrix.cons_val_one, hbnz, hbny] at he0 he1
        have hdq0 : dq 0 = 0 := by rw [hc0] at he0; linarith
        have hdq2 : dq 2 = 0 := by rw [hc1] at he1; linarith
        have hy_ne : q.1 1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hy; norm_num at hy
        have hdq1 : dq 1 = 0 :=
          (mul_eq_zero.mp (by rw [hdq0, hdq2] at hdq_orth; linarith)).resolve_left hy_ne
        have hdq_zero : dq = 0 := by ext i; fin_cases i <;> assumption
        rw [hdq_zero, map_zero, zero_add] at hzero
        have he2 := congrArg (fun z : Euc4 => z 2) hzero
        have he3 := congrArg (fun z : Euc4 => z 3) hzero
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
          symN1, symN2, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, hbnz, hbny] at he2 he3
        have hdw0 : dw 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hη
        have hdw1 : dw 1 = 0 := by
          have hsne : symSign (q.1 1) ≠ 0 := by
            intro h0; have := symSign_sq (q.1 1); rw [h0] at this; norm_num at this
          exact (mul_eq_zero.mp ((mul_eq_zero.mp (by linarith : η * dw 1 * symSign (q.1 1) = 0)).resolve_right hsne)).resolve_left hη
        exact ⟨hdq_zero, by ext i; fin_cases i <;> assumption⟩
      · push Not at hy
        have hev_lin : symCore ε =ᶠ[𝓝 q.1]
            fun r : Euc 3 => WithLp.toLp 2 ![r 0, r 2, r 0, r 1] := by
          filter_upwards [Filter.inter_mem
            ((isOpen_lt ((contDiff_euc3_coord 2).continuous.abs) continuous_const).mem_nhds hz)
            ((isOpen_lt ((contDiff_euc3_coord 1).continuous.abs) continuous_const).mem_nhds hy)] with r ⟨hrz, hry⟩
          change |r 2| < 3 / 4 at hrz
          change |r 1| < 3 / 4 at hry
          ext i; fin_cases i <;>
            simp [symCore, symB1_eq_zero hrz.le, symB1_eq_zero hry.le,
              symB2_eq_zero (by linarith : |r 2| ≤ 13 / 16),
              symB2_eq_zero (by linarith : |r 1| ≤ 13 / 16)]
        let L_lin : Euc 3 →L[ℝ] Euc4 :=
          (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi
              ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3),
                EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3),
                EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3),
                EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)])
        have hL_eq : (fun r : Euc 3 => WithLp.toLp 2 ![r 0, r 2, r 0, r 1]) = L_lin := by
          funext r; ext i; fin_cases i <;> rfl
        have hfd_lin : fderiv ℝ (symCore ε) q.1 dq = WithLp.toLp 2 ![dq 0, dq 2, dq 0, dq 1] := by
          rw [hev_lin.fderiv_eq, hL_eq, L_lin.fderiv]; exact (congrFun hL_eq dq).symm
        rw [hfd_lin] at hzero
        set tz := symBn (q.1 2)
        set ty := symBn (q.1 1)
        have htz_b := symBn_bounds (q.1 2)
        have hty_b := symBn_bounds (q.1 1)
        have he0 := congrArg (fun z : Euc4 => z 0) hzero
        have he1 := congrArg (fun z : Euc4 => z 1) hzero
        have he2 := congrArg (fun z : Euc4 => z 2) hzero
        have he3 := congrArg (fun z : Euc4 => z 3) hzero
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
          symN1, symN2, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at he0 he1 he2 he3
        have hsub : η * dw 0 * (2 - tz - ty) = 0 := by linarith
        have htz_ty_le : tz + ty ≤ 1 := by
          by_cases hzm : 23 / 32 ≤ |q.1 2|
          · have : ty = 0 := symBn_eq_zero (sphereS2_y_small_of_z_ge hzm).le; linarith
          · push Not at hzm; have : tz = 0 := symBn_eq_zero hzm.le; linarith
        have hdw0 : dw 0 = 0 := by
          have hpos : (0 : ℝ) < 2 - tz - ty := by linarith
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hpos.ne')).resolve_left hη
        simp only [hdw0, mul_zero, zero_mul, add_zero] at he0 he1 he2 he3
        have hdot : η * dw 1 * ((1 - tz - ty) + tz * (q.1 2 * symSign (q.1 2)) +
            ty * (q.1 1 * symSign (q.1 1))) = 0 := by
          calc η * dw 1 * ((1 - tz - ty) + tz * (q.1 2 * symSign (q.1 2)) +
                ty * (q.1 1 * symSign (q.1 1)))
              = q.1 0 * (dq 0 + η * dw 1 * ((1 - tz - ty) * q.1 0)) +
                q.1 1 * (dq 1 + η * dw 1 * ((1 - tz - ty) * q.1 1 + ty * symSign (q.1 1))) +
                q.1 2 * (dq 2 + η * dw 1 * ((1 - tz - ty) * q.1 2 + tz * symSign (q.1 2))) -
                (q.1 0 * dq 0 + q.1 1 * dq 1 + q.1 2 * dq 2) +
                η * dw 1 * (1 - tz - ty) * (1 - (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2)) := by ring
            _ = 0 := by rw [he0, he3, he1, hdq_orth, hsq]; ring
        have hpos_coef : 0 < (1 - tz - ty) + tz * (q.1 2 * symSign (q.1 2)) +
            ty * (q.1 1 * symSign (q.1 1)) := by
          have htsign (t : ℝ) : t * symSign t = |t| := by
            unfold symSign; split_ifs with h
            · rw [mul_one, abs_of_nonneg h]
            · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
          rw [htsign, htsign]
          have hzt : (23 / 32 : ℝ) * tz ≤ tz * |q.1 2| := by
            by_cases hzm : 23 / 32 ≤ |q.1 2|
            · nlinarith
            · push Not at hzm; have : tz = 0 := symBn_eq_zero hzm.le; simp [this]
          have hyt : (23 / 32 : ℝ) * ty ≤ ty * |q.1 1| := by
            by_cases hym : 23 / 32 ≤ |q.1 1|
            · nlinarith
            · push Not at hym; have : ty = 0 := symBn_eq_zero hym.le; simp [this]
          linarith
        have hdw1 : dw 1 = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hdot).resolve_right hpos_coef.ne')).resolve_left hη
        simp only [hdw1, mul_zero, zero_mul, add_zero] at he0 he1 he3
        exact ⟨by ext i; fin_cases i <;> assumption, by ext i; fin_cases i <;> assumption⟩
  have hdu : du = 0 := hP_inj u₀ (by simpa [dq] using hboth.1)
  have hv_eq : v = euc2ProdToEuc4 (du, dw) := (euc2ProdToEuc4_euc4ToEuc2Prod v).symm
  rw [hv_eq, hdu, hboth.2]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]

lemma sphereLocalCoord4D_norm_le_one (q : SphereS2) : ‖sphereLocalCoord4D q‖ ≤ 1 := by
  have hsq := sphereS2_coord_sq_sum q
  unfold sphereLocalCoord4D
  split_ifs with h
  · have hnsq : ‖(WithLp.toLp 2 ![q.1 0 / (1 + q.1 2), q.1 1 / (1 + q.1 2)] : Euc 2)‖ ^ 2 ≤ 1 := by
      rw [norm_sq_toLp2]
      have hpos : 0 < 1 + q.1 2 := by linarith
      rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hpos)]; nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![q.1 0 / (1 + q.1 2), q.1 1 / (1 + q.1 2)] : Euc 2)]
  · push Not at h
    have hnsq : ‖(WithLp.toLp 2 ![q.1 0 / (1 - q.1 2), -(q.1 1 / (1 - q.1 2))] : Euc 2)‖ ^ 2 ≤ 1 := by
      rw [norm_sq_toLp2]
      have hpos : 0 < 1 - q.1 2 := by linarith
      rw [neg_sq, div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hpos)]; nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![q.1 0 / (1 - q.1 2), -(q.1 1 / (1 - q.1 2))] : Euc 2)]

private lemma exists_tube_radius_of_param (ε : ℝ)
    (P : Euc 2 → Euc 3) (hP_cd : ContDiff ℝ ∞ P) (hP_mem : ∀ u, P u ∈ SphereS2)
    (hP_inj : ∀ u, Function.Injective (fderiv ℝ P u)) :
    let F : Euc4 → Euc4 := fun z =>
      symModel ε 1 (P (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (u w : Euc 2), ‖u‖ ≤ 1 → ‖w‖ ≤ δ →
        Function.Bijective (fderiv ℝ F (euc2ProdToEuc4 (u, w))) := by
  intro F
  have hF_cd : ContDiff ℝ ∞ F :=
    (contDiff_symModel ε 1).comp
      ((hP_cd.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
        (contDiff_snd.comp euc4ToEuc2Prod_contDiff))
  let detF : Euc4 → ℝ := fun z => LinearMap.det (fderiv ℝ F z).toLinearMap
  have hdet_cont : Continuous detF := by
    have hfd_cont : Continuous (fun z : Euc4 => fderiv ℝ F z) := hF_cd.continuous_fderiv (by simp)
    let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    have heq : detF = fun z => Matrix.det (LinearMap.toMatrix b b (fderiv ℝ F z).toLinearMap) := by
      funext z; exact (LinearMap.det_toMatrix b _).symm
    rw [heq]
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    have hent : (fun z : Euc4 => (LinearMap.toMatrix b b (fderiv ℝ F z).toLinearMap) i j) =
        fun z => (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ j)) i := by
      funext z; simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
    rw [hent]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (hfd_cont.clm_apply continuous_const)
  have hU_open : IsOpen {z : Euc4 | detF z ≠ 0} := isOpen_ne.preimage hdet_cont
  have hK_cpt : IsCompact (euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) 1 ×ˢ ({0} : Set (Euc 2)))) :=
    ((isCompact_closedBall (0 : Euc 2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hK_sub : euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) 1 ×ˢ ({0} : Set (Euc 2))) ⊆
      {z : Euc4 | detF z ≠ 0} := by
    rintro _ ⟨⟨u, w⟩, ⟨_, rfl⟩, rfl⟩
    exact (det_ne_zero_iff_bijective _).mpr
      (symModel_bij_at_zero_of_param ε one_ne_zero P hP_cd hP_mem hP_inj u)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK_cpt.exists_thickening_subset_open hU_open hK_sub
  refine ⟨δ / 2, half_pos hδ_pos, fun u w hu hw => ?_⟩
  have hz_mem : euc2ProdToEuc4 (u, w) ∈ Metric.thickening δ
      (euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) 1 ×ˢ ({0} : Set (Euc 2)))) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨mem_closedBall_zero_iff.mpr hu, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, w) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsub]
    have hn : ‖euc2ProdToEuc4 (0, w)‖ = ‖w‖ := by
      have hsq : ‖euc2ProdToEuc4 (0, w)‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (euc2ProdToEuc4 (0, w)), norm_nonneg w]
    rw [hn]; linarith
  exact (det_ne_zero_iff_bijective _).mp (hδ_sub hz_mem)

/-- **Uniform Shrunk Model Regularity & Ball-2 Containment**:
For any `0 < ε ≤ 1/4`, there exists `η₀ > 0` (`η₀ ≤ min (ε / 2) (1 / 64)`) such that for every
`0 < η ≤ η₀`, `symModel ε η` has bijective `fderiv` at every `(q, w) ∈ SphereS2 × ClosedD2` and
maps all of `SphereS2 × {‖w‖ ≤ 2}` into `Metric.ball (0 : Euc4) 2`! -/
theorem exists_symModel_regular_eta {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ min (ε / 2) (1 / 64) ∧
      ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
        (∀ (q : SphereS2) {w : Euc 2}, ‖w‖ ≤ 2 →
          symModel ε η (q.1, w) ∈ Metric.ball (0 : Euc4) 2) ∧
        (∀ (q : SphereS2) (w : ClosedD2),
          Function.Bijective (fderiv ℝ
            (fun z : Euc4 => symModel ε η (sphereLocalParam4D q (euc4ToEuc2Prod z).1,
              (euc4ToEuc2Prod z).2))
            (euc2ProdToEuc4 (sphereLocalCoord4D q, w.1)))) := by
  obtain ⟨δP, hδP_pos, hδP⟩ := exists_tube_radius_of_param ε sphereS2HemispherePlus
    contDiff_sphereS2HemispherePlus sphereS2HemispherePlus_mem_sphere sphereS2HemispherePlus_fderiv_inj
  obtain ⟨δM, hδM_pos, hδM⟩ := exists_tube_radius_of_param ε sphereS2HemisphereMinusOriented
    contDiff_sphereS2HemisphereMinusOriented sphereS2HemisphereMinusOriented_mem_sphere
    sphereS2HemisphereMinusOriented_fderiv_inj
  let η₀ : ℝ := min (min δP δM) (min (ε / 2) (1 / 64))
  have hη₀_pos : 0 < η₀ := lt_min (lt_min hδP_pos hδM_pos) (lt_min (half_pos hε0) (by norm_num))
  refine ⟨η₀, hη₀_pos, min_le_right _ _, fun {η} hη_pos hη_le => ⟨fun q w hw =>
    symModel_norm_lt_two_of_le hε0 hε1 hη_pos.le
      (hη_le.trans ((min_le_right _ _).trans (min_le_right _ _))) q hw, fun q w => ?_⟩⟩
  let Sη_lin : Euc4 ≃ₗ[ℝ] Euc4 := {
    toFun := fun z => WithLp.toLp 2 ![z 0, z 1, η * z 2, η * z 3]
    invFun := fun z => WithLp.toLp 2 ![z 0, z 1, η⁻¹ * z 2, η⁻¹ * z 3]
    map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring
    left_inv := fun z => by ext i; fin_cases i <;> simp [hη_pos.ne']
    right_inv := fun z => by ext i; fin_cases i <;> simp [hη_pos.ne'] }
  let Sη : Euc4 ≃L[ℝ] Euc4 := Sη_lin.toContinuousLinearEquiv
  have hSη_apply : ∀ z : Euc4, Sη z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • (euc4ToEuc2Prod z).2) := by
    intro z; ext i; fin_cases i <;> simp [Sη, Sη_lin, euc2ProdToEuc4, euc4ToEuc2Prod]
  have hcomp : (fun z : Euc4 => symModel ε η (sphereLocalParam4D q (euc4ToEuc2Prod z).1,
      (euc4ToEuc2Prod z).2)) =
      (fun z : Euc4 => symModel ε 1 (sphereLocalParam4D q (euc4ToEuc2Prod z).1,
        (euc4ToEuc2Prod z).2)) ∘ Sη := by
    funext z
    dsimp only [Function.comp_apply]
    rw [hSη_apply, euc4ToEuc2Prod_euc2ProdToEuc4, symModel_scale]
  rw [hcomp]
  set z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D q, w.1)
  have hdiff : DifferentiableAt ℝ
      (fun z : Euc4 => symModel ε 1 (sphereLocalParam4D q (euc4ToEuc2Prod z).1,
        (euc4ToEuc2Prod z).2)) (Sη z₀) :=
    ((contDiff_symModel ε 1).comp
      (((contDiff_sphereLocalParam4D_local q).comp
          (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
        (contDiff_snd.comp euc4ToEuc2Prod_contDiff))).differentiable (by simp) _
  rw [fderiv_comp z₀ hdiff Sη.differentiableAt, Sη.fderiv]
  have hηw_norm : ‖η • w.1‖ ≤ min δP δM := by
    rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
    have hw1 := mem_closedBall_zero_iff.mp w.2
    have hηd : η ≤ min δP δM := hη_le.trans (min_le_left _ _)
    nlinarith [norm_nonneg w.1]
  have hSz0 : Sη z₀ = euc2ProdToEuc4 (sphereLocalCoord4D q, η • w.1) := by
    rw [hSη_apply]; simp [z₀]
  rw [hSz0]
  have hu_le : ‖sphereLocalCoord4D q‖ ≤ 1 := sphereLocalCoord4D_norm_le_one q
  have hbij_base : Function.Bijective (fderiv ℝ
      (fun z : Euc4 => symModel ε 1 (sphereLocalParam4D q (euc4ToEuc2Prod z).1,
        (euc4ToEuc2Prod z).2))
      (euc2ProdToEuc4 (sphereLocalCoord4D q, η • w.1))) := by
    unfold sphereLocalParam4D
    split_ifs
    · exact hδP (sphereLocalCoord4D q) (η • w.1) hu_le (hηw_norm.trans (min_le_left _ _))
    · exact hδM (sphereLocalCoord4D q) (η • w.1) hu_le (hηw_norm.trans (min_le_right _ _))
  exact hbij_base.comp Sη.bijective

end SymModelRegularity

end Poincare4DModern.Core
