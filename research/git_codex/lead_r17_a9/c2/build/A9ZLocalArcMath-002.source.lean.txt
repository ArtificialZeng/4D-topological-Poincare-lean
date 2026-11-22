import A9ZProfilesR2
import HalfCollar

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Metric Topology Filter
open scoped ContDiff

namespace Poincare4D.A9Y
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)
open ThreeStageSmoothAtlas (expI smoothMax smoothGraph collarRadius1 collarRadius2 collarBase collarReal
  cS cB cA cS_eq collarReal_eq)

/-! ### Zero-normal local-arc base functions `(σ, θ)` and scaled polar map -/

def localS (b : Bool) (τ : ℝ) : ℝ :=
  leftParameter b + 2 * τ * (rightParameter b - leftParameter b)

def localSigma (b : Bool) (d τ : ℝ) : ℝ := (collarBase b d (localS b τ, 0)).1
def localTheta (b : Bool) (d τ : ℝ) : ℝ := (collarBase b d (localS b τ, 0)).2

def localArcScaled (b : Bool) (s₁ s₂ d τ : ℝ) : Ambient :=
  ((s₁ * collarRadius1 d (localSigma b d τ)) • expI (localTheta b d τ),
   (s₂ * collarRadius2 d (localSigma b d τ)) • expI (localTheta b d τ))

theorem localS_eq_cS (b : Bool) (d τ : ℝ) : localS b τ = cS b ((τ, 0), d) := (cS_eq b ((τ, 0), d)).symm
theorem localSigma_eq_cA (b : Bool) (d τ : ℝ) : localSigma b d τ = (cA b ((τ, 0), d)).1 := by
  unfold localSigma cA cB ThreeStageSmoothAtlas.collarAngle; rw [localS_eq_cS b d τ]; rfl
theorem localTheta_eq_cA1 (b : Bool) (d τ : ℝ) : localTheta b d τ = (cA b ((τ, 0), d)).2.1 := by
  unfold localTheta cA cB ThreeStageSmoothAtlas.collarAngle; rw [localS_eq_cS b d τ]; simp
theorem localTheta_eq_cA2 (b : Bool) (d τ : ℝ) : localTheta b d τ = (cA b ((τ, 0), d)).2.2 := by
  unfold localTheta cA cB ThreeStageSmoothAtlas.collarAngle; rw [localS_eq_cS b d τ]
  cases b
  · simp [collarBase, epsilon, phaseConstant]; ring
  · simp [collarBase, epsilon, phaseConstant]

theorem localArcScaled_one (b : Bool) (d τ : ℝ) :
    localArcScaled b 1 1 d τ = collarReal b ((τ, 0), d) := by
  rw [collarReal_eq]; unfold localArcScaled
  exact Prod.ext (by dsimp; rw [one_mul, localSigma_eq_cA, localTheta_eq_cA1]; rfl)
    (by dsimp; rw [one_mul, localSigma_eq_cA, localTheta_eq_cA2]; rfl)

theorem localS_false (τ : ℝ) : localS false τ = -(1 / 8) + τ / 2 := by
  unfold localS; simp [leftParameter, rightParameter, gap, normalRadius, portRadius]; ring

theorem localS_true (τ : ℝ) : localS true τ = (Real.pi / 2 - 1 / 8) + (2 * Real.pi + 1 / 2) * τ := by
  unfold localS; simp [leftParameter, rightParameter, gap, normalRadius, portRadius]; ring

theorem localSigma_false (d τ : ℝ) : localSigma false d τ = 1 / 8 - τ / 2 := by
  unfold localSigma collarBase; simp [localS_false]; ring

theorem localSigma_true (d τ : ℝ) :
    localSigma true d τ =
      (2 * Real.pi - 2 * localS true τ +
        Real.sqrt ((localS true τ - Real.pi / 2) ^ 2 + d ^ 2) -
        Real.sqrt ((localS true τ - 3 * Real.pi / 2) ^ 2 + d ^ 2)) / 2 := by
  unfold localSigma collarBase smoothGraph smoothMax
  simp only [ite_true, add_zero, zero_div]; ring

theorem localTheta_false (d τ : ℝ) : localTheta false d τ = Real.pi / 2 := by
  unfold localTheta collarBase; simp

theorem localTheta_true (d τ : ℝ) :
    localTheta true d τ =
      Real.pi + (Real.sqrt ((localS true τ - Real.pi / 2) ^ 2 + d ^ 2) -
        Real.sqrt ((localS true τ - 3 * Real.pi / 2) ^ 2 + d ^ 2)) / 2 := by
  unfold localTheta collarBase smoothGraph smoothMax
  simp only [ite_true, add_zero, zero_div]; ring

/-! ### Exact derivatives of `collarRadius1/2` and `localSigma` -/

theorem hasDerivAt_sqrt_sum_left {x d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + d ^ 2)) (x / Real.sqrt (x ^ 2 + d ^ 2)) x := by
  have hpos : x ^ 2 + d ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + d ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (d ^ 2)
  exact (h1.sqrt hpos).congr_deriv (by field_simp)

theorem hasDerivAt_sqrt_sum_right {x d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.sqrt (x ^ 2 + t ^ 2)) (d / Real.sqrt (x ^ 2 + d ^ 2)) d := by
  have hpos : x ^ 2 + d ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * d) d := by
    simpa using (hasDerivAt_pow 2 d).const_add (x ^ 2)
  exact (h1.sqrt hpos).congr_deriv (by field_simp)

theorem hasDerivAt_localSigma_tau (b : Bool) {d : ℝ} (hd : 0 < d) (τ : ℝ) :
    ∃ s' : ℝ, HasDerivAt (fun t => localSigma b d t) s' τ ∧ s' < 0 := by
  cases b
  · refine ⟨-(1 / 2), ?_, by norm_num⟩
    have : (fun t => localSigma false d t) = fun t => 1 / 8 - t / 2 := funext (localSigma_false d)
    rw [this]; exact ((hasDerivAt_id τ).div_const 2).const_sub (1 / 8) |>.congr_deriv (by ring)
  · have hL : HasDerivAt (localS true) (2 * Real.pi + 1 / 2) τ := by
      have : localS true = fun t => (Real.pi / 2 - 1 / 8) + (2 * Real.pi + 1 / 2) * t := funext localS_true
      rw [this]; simpa using ((hasDerivAt_id τ).const_mul (2 * Real.pi + 1 / 2)).const_add (Real.pi / 2 - 1 / 8)
    set A := localS true τ - Real.pi / 2
    set B := localS true τ - 3 * Real.pi / 2
    have hA := (hasDerivAt_sqrt_sum_left hd.ne').comp τ (hL.sub_const (Real.pi / 2))
    have hB := (hasDerivAt_sqrt_sum_left hd.ne').comp τ (hL.sub_const (3 * Real.pi / 2))
    have hfn : (fun t => localSigma true d t) = fun t =>
        (2 * Real.pi - 2 * localS true t +
          Real.sqrt ((localS true t - Real.pi / 2) ^ 2 + d ^ 2) -
          Real.sqrt ((localS true t - 3 * Real.pi / 2) ^ 2 + d ^ 2)) / 2 := funext (localSigma_true d)
    have htot := (((((hL.const_mul 2).const_sub (2 * Real.pi)).add hA).sub hB).div_const 2)
    refine ⟨(2 * Real.pi + 1 / 2) * (-1 + (A / Real.sqrt (A ^ 2 + d ^ 2) - B / Real.sqrt (B ^ 2 + d ^ 2)) / 2),
      ?_, ?_⟩
    · rw [hfn]; exact htot.congr_deriv (by ring)
    have hA1 : A / Real.sqrt (A ^ 2 + d ^ 2) < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
      have hlt : Real.sqrt (A ^ 2) < Real.sqrt (A ^ 2 + d ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg A) (by nlinarith)
      rw [Real.sqrt_sq_eq_abs] at hlt; linarith [le_abs_self A]
    have hB1 : -(1 : ℝ) < B / Real.sqrt (B ^ 2 + d ^ 2) := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have hlt : Real.sqrt (B ^ 2) < Real.sqrt (B ^ 2 + d ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg B) (by nlinarith)
      rw [Real.sqrt_sq_eq_abs] at hlt; linarith [neg_abs_le B]
    have hπ : 0 < 2 * Real.pi + 1 / 2 := by linarith [Real.pi_pos]
    nlinarith

theorem hasDerivAt_localSigma_d (b : Bool) {d : ℝ} (hd : 0 < d) (τ : ℝ) :
    ∃ sd : ℝ, HasDerivAt (fun x => localSigma b x τ) sd d ∧ |sd| ≤ 1 / 2 := by
  cases b
  · refine ⟨0, ?_, by norm_num⟩
    have : (fun x => localSigma false x τ) = fun _ => 1 / 8 - τ / 2 := funext fun x => localSigma_false x τ
    rw [this]; exact hasDerivAt_const d _
  · set A := localS true τ - Real.pi / 2
    set B := localS true τ - 3 * Real.pi / 2
    have hA : HasDerivAt (fun x => Real.sqrt (A ^ 2 + x ^ 2)) (d / Real.sqrt (A ^ 2 + d ^ 2)) d :=
      hasDerivAt_sqrt_sum_right hd.ne'
    have hB : HasDerivAt (fun x => Real.sqrt (B ^ 2 + x ^ 2)) (d / Real.sqrt (B ^ 2 + d ^ 2)) d :=
      hasDerivAt_sqrt_sum_right hd.ne'
    have hfn : (fun x => localSigma true x τ) = fun x =>
        (2 * Real.pi - 2 * localS true τ + Real.sqrt (A ^ 2 + x ^ 2) - Real.sqrt (B ^ 2 + x ^ 2)) / 2 :=
      funext fun x => localSigma_true x τ
    have htot := (((hA.const_add (2 * Real.pi - 2 * localS true τ)).sub hB).div_const 2)
    refine ⟨(d / Real.sqrt (A ^ 2 + d ^ 2) - d / Real.sqrt (B ^ 2 + d ^ 2)) / 2, by rw [hfn]; exact htot.congr_deriv (by ring), ?_⟩
    have ha0 : 0 ≤ d / Real.sqrt (A ^ 2 + d ^ 2) := by positivity
    have hb0 : 0 ≤ d / Real.sqrt (B ^ 2 + d ^ 2) := by positivity
    have ha1 : d / Real.sqrt (A ^ 2 + d ^ 2) ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg A]))
    have hb1 : d / Real.sqrt (B ^ 2 + d ^ 2) ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg B]))
    rw [abs_le]; constructor <;> linarith

theorem hasDerivAt_collarRadii_tau (b : Bool) {d : ℝ} (hd : 0 < d) (τ : ℝ) :
    (∃ r1' : ℝ, HasDerivAt (fun t => collarRadius1 d (localSigma b d t)) r1' τ ∧ r1' < 0) ∧
    (∃ r2' : ℝ, HasDerivAt (fun t => collarRadius2 d (localSigma b d t)) r2' τ ∧ 0 < r2') := by
  obtain ⟨s', hs', hsneg⟩ := hasDerivAt_localSigma_tau b hd τ
  set σ := localSigma b d τ; set Q := Real.sqrt (σ ^ 2 + d ^ 2)
  have hQ : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  have hsq : HasDerivAt (fun t => Real.sqrt (localSigma b d t ^ 2 + d ^ 2)) (σ / Q * s') τ := (hasDerivAt_sqrt_sum_left hd.ne').comp τ hs'
  have hσlt : |σ| < Q := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg σ) (by nlinarith)
  have h1pos : 0 < 1 + σ / Q := by have : -(1 : ℝ) < σ / Q := (lt_div_iff₀ hQ).mpr (by linarith [neg_abs_le σ]); linarith
  have h2neg : -(1 : ℝ) + σ / Q < 0 := by have : σ / Q < 1 := (div_lt_one hQ).mpr (by linarith [le_abs_self σ]); linarith
  refine ⟨⟨((1 + σ / Q) / 2) * s', ?_, by nlinarith⟩, ⟨((-1 + σ / Q) / 2) * s', ?_, by nlinarith⟩⟩
  · exact ((((hs'.add hsq).div_const 2).const_add normalRadius).sub_const d).congr_deriv (by ring)
  · exact ((((hs'.neg.add hsq).div_const 2).const_add normalRadius).sub_const d).congr_deriv (by ring)

theorem hasDerivAt_collarRadii_d (b : Bool) {d : ℝ} (hd : 0 < d) (τ : ℝ) :
    (∃ r1d : ℝ, HasDerivAt (fun x => collarRadius1 x (localSigma b x τ)) r1d d ∧ r1d < -(3 / 16)) ∧
    (∃ r2d : ℝ, HasDerivAt (fun x => collarRadius2 x (localSigma b x τ)) r2d d ∧ r2d < -(3 / 16)) := by
  obtain ⟨sd, hsd, habs⟩ := hasDerivAt_localSigma_d b hd τ
  set σ := localSigma b d τ
  set Q := Real.sqrt (σ ^ 2 + d ^ 2)
  have hQ : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  have hQ2 : Q ^ 2 = σ ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : HasDerivAt (fun x => Real.sqrt (localSigma b x τ ^ 2 + x ^ 2)) ((σ * sd + d) / Q) d := by
    have hsum : HasDerivAt (fun x => localSigma b x τ ^ 2 + x ^ 2) (2 * σ * sd + 2 * d) d :=
      ((hsd.pow 2).add (hasDerivAt_pow 2 d)).congr_deriv (by ring)
    exact (hsum.sqrt (by positivity)).congr_deriv (by field_simp; ring)
  set p := d / Q; set q := σ / Q
  have hpq : p ^ 2 + q ^ 2 = 1 := by
    show (d / Q) ^ 2 + (σ / Q) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, add_comm (d ^ 2), ← hQ2, div_self (pow_ne_zero 2 hQ.ne')]
  have h2p_add : 2 * p + q < 9 / 4 := by
    have : (2 * p + q) ^ 2 ≤ 5 := by nlinarith [sq_nonneg (p - 2 * q), hpq]
    nlinarith
  have h2p_sub : 2 * p - q < 9 / 4 := by
    have : (2 * p - q) ^ 2 ≤ 5 := by nlinarith [sq_nonneg (p + 2 * q), hpq]
    nlinarith
  have hqle : |q| ≤ 1 := by
    have : q ^ 2 ≤ 1 := by nlinarith [sq_nonneg p, hpq]
    rw [abs_le]; constructor <;> nlinarith
  have h1q : 0 ≤ 1 + q := by linarith [(abs_le.mp hqle).1]
  have h2q : 0 ≤ 1 - q := by linarith [(abs_le.mp hqle).2]
  obtain ⟨hsd1, hsd2⟩ := abs_le.mp habs
  constructor
  · refine ⟨(p / 2 - 1) + (1 + q) / 2 * sd, ?_, by nlinarith⟩
    have hfn : (fun x => collarRadius1 x (localSigma b x τ)) = fun x =>
        normalRadius + (localSigma b x τ + Real.sqrt (localSigma b x τ ^ 2 + x ^ 2)) / 2 - x := rfl
    rw [hfn]
    exact ((((hsd.add hsq).div_const 2).const_add normalRadius).sub (hasDerivAt_id d)).congr_deriv
      (by dsimp only [p, q]; ring)
  · refine ⟨(p / 2 - 1) + (-1 + q) / 2 * sd, ?_, by nlinarith⟩
    have hfn : (fun x => collarRadius2 x (localSigma b x τ)) = fun x =>
        normalRadius + (-localSigma b x τ + Real.sqrt (localSigma b x τ ^ 2 + x ^ 2)) / 2 - x := rfl
    rw [hfn]
    exact ((((hsd.neg.add hsq).div_const 2).const_add normalRadius).sub (hasDerivAt_id d)).congr_deriv
      (by dsimp only [p, q]; ring)

/-! ### Sigma and radius bounds for `localArcScaled` -/

theorem abs_localSigma_le (b : Bool) {d τ : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 64)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) : |localSigma b d τ| ≤ 1 / 8 + 2 * d ^ 2 := by
  cases b
  · rw [localSigma_false, abs_le]; constructor <;> nlinarith [sq_nonneg d]
  · have hmono : ∀ t₁ t₂, t₁ ≤ t₂ → localSigma true d t₂ ≤ localSigma true d t₁ := by
      rcases hd0.eq_or_lt with rfl | hpos
      · intro t₁ t₂ hle
        have hS : localS true t₁ ≤ localS true t₂ := by rw [localS_true, localS_true]; nlinarith [Real.pi_pos]
        have h0 : ∀ t, localSigma true 0 t =
            (2 * Real.pi - 2 * localS true t + |localS true t - Real.pi / 2| -
              |localS true t - 3 * Real.pi / 2|) / 2 := fun t => by rw [localSigma_true]; simp [Real.sqrt_sq_eq_abs]
        rw [h0, h0]
        have h1 : |localS true t₂ - Real.pi / 2| - |localS true t₁ - Real.pi / 2| ≤ localS true t₂ - localS true t₁ := by
          have := abs_sub_abs_le_abs_sub (localS true t₂ - Real.pi / 2) (localS true t₁ - Real.pi / 2)
          rw [show localS true t₂ - Real.pi / 2 - (localS true t₁ - Real.pi / 2) = localS true t₂ - localS true t₁ by ring,
            abs_of_nonneg (sub_nonneg.mpr hS)] at this; exact this
        have h2 : |localS true t₁ - 3 * Real.pi / 2| - |localS true t₂ - 3 * Real.pi / 2| ≤ localS true t₂ - localS true t₁ := by
          have := abs_sub_abs_le_abs_sub (localS true t₁ - 3 * Real.pi / 2) (localS true t₂ - 3 * Real.pi / 2)
          rw [show localS true t₁ - 3 * Real.pi / 2 - (localS true t₂ - 3 * Real.pi / 2) = -(localS true t₂ - localS true t₁) by ring,
            abs_neg, abs_of_nonneg (sub_nonneg.mpr hS)] at this; exact this
        linarith
      · exact antitone_of_deriv_nonpos
          (fun t => let ⟨_, h, _⟩ := hasDerivAt_localSigma_tau true hpos t; h.differentiableAt)
          (fun t => let ⟨_, h, hn⟩ := hasDerivAt_localSigma_tau true hpos t; h.deriv ▸ hn.le)
    have hsq1 : Real.sqrt ((1 / 8 : ℝ) ^ 2 + d ^ 2) ≤ 1 / 8 + 4 * d ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg d]
    have hsq2 : Real.pi + 1 / 8 ≤ Real.sqrt ((Real.pi + 1 / 8) ^ 2 + d ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg d])
    have hhi : localSigma true d 0 ≤ 1 / 8 + 2 * d ^ 2 := by
      rw [localSigma_true, localS_true]
      have e1 : (Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * 0 - Real.pi / 2) ^ 2 = (1 / 8 : ℝ) ^ 2 := by ring
      have e2 : (Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * 0 - 3 * Real.pi / 2) ^ 2 = (Real.pi + 1 / 8) ^ 2 := by ring
      rw [e1, e2]; linarith
    have hlo : -(1 / 8 + 2 * d ^ 2) ≤ localSigma true d (1 / 2) := by
      rw [localSigma_true, localS_true]
      have e1 : (Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * (1 / 2) - Real.pi / 2) ^ 2 = (Real.pi + 1 / 8) ^ 2 := by ring
      have e2 : (Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * (1 / 2) - 3 * Real.pi / 2) ^ 2 = (1 / 8 : ℝ) ^ 2 := by ring
      rw [e1, e2]; linarith
    rw [abs_le]; exact ⟨hlo.trans (hmono τ (1 / 2) hτ1), (hmono 0 τ hτ0).trans hhi⟩

theorem collarRadii_local_bounds (b : Bool) {d τ : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 64)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) :
    normalRadius - d ≤ collarRadius1 d (localSigma b d τ) ∧
    normalRadius - d ≤ collarRadius2 d (localSigma b d τ) ∧
    collarRadius1 d (localSigma b d τ) ≤ portRadius - d / 4 ∧
    collarRadius2 d (localSigma b d τ) ≤ portRadius - d / 4 ∧
    (collarRadius1 d (localSigma b d τ) ≤ normalRadius - d / 2 ∨
     collarRadius2 d (localSigma b d τ) ≤ normalRadius - d / 2) := by
  set σ := localSigma b d τ
  have hσ := abs_localSigma_le b hd0 hd hτ0 hτ1
  have hQ1 : |σ| ≤ Real.sqrt (σ ^ 2 + d ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg d])
  have hQ2 : Real.sqrt (σ ^ 2 + d ^ 2) ≤ |σ| + d := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_abs σ, abs_nonneg σ]
  have hnR : normalRadius = 1 / 8 := rfl; have hpR : portRadius = 1 / 4 := rfl
  unfold collarRadius1 collarRadius2
  refine ⟨by linarith [le_abs_self σ, neg_abs_le σ], by linarith [le_abs_self σ, neg_abs_le σ],
    by rw [hnR, hpR]; nlinarith [le_abs_self σ], by rw [hnR, hpR]; nlinarith [neg_abs_le σ], ?_⟩
  rcases le_total σ 0 with h | h
  · left; rw [abs_of_nonpos h] at hQ2; linarith
  · right; rw [abs_of_nonneg h] at hQ2; linarith

theorem localArcScaled_mem_closedCrossSet (b : Bool) {s₁ s₂ d τ : ℝ}
    (hs10 : 0 ≤ s₁) (hs11 : s₁ ≤ 1) (hs20 : 0 ≤ s₂) (hs21 : s₂ ≤ 1)
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / 64) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) :
    localArcScaled b s₁ s₂ d τ ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  obtain ⟨hl1, hl2, hu1, hu2, hmin⟩ := collarRadii_local_bounds b hd0 hd hτ0 hτ1
  have hr1 : 0 ≤ collarRadius1 d (localSigma b d τ) := by norm_num [normalRadius] at hl1; linarith
  have hr2 : 0 ≤ collarRadius2 d (localSigma b d τ) := by norm_num [normalRadius] at hl2; linarith
  have hn1 : ‖(localArcScaled b s₁ s₂ d τ).1‖ = s₁ * collarRadius1 d (localSigma b d τ) := by
    change ‖(s₁ * collarRadius1 d (localSigma b d τ)) • (Circle.exp _ : ℂ)‖ = _
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (mul_nonneg hs10 hr1)]
  have hn2 : ‖(localArcScaled b s₁ s₂ d τ).2‖ = s₂ * collarRadius2 d (localSigma b d τ) := by
    change ‖(s₂ * collarRadius2 d (localSigma b d τ)) • (Circle.exp _ : ℂ)‖ = _
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (mul_nonneg hs20 hr2)]
  have h1p : collarRadius1 d (localSigma b d τ) ≤ portRadius := hu1.trans (sub_le_self _ (by positivity))
  have h2p : collarRadius2 d (localSigma b d τ) ≤ portRadius := hu2.trans (sub_le_self _ (by positivity))
  rcases hmin with h | h
  · right; change ‖(localArcScaled b s₁ s₂ d τ).1‖ ≤ normalRadius ∧ ‖(localArcScaled b s₁ s₂ d τ).2‖ ≤ portRadius
    rw [hn1, hn2]
    exact ⟨(mul_le_of_le_one_left hr1 hs11).trans (h.trans (sub_le_self _ (by positivity))),
      (mul_le_of_le_one_left hr2 hs21).trans h2p⟩
  · left; change ‖(localArcScaled b s₁ s₂ d τ).1‖ ≤ portRadius ∧ ‖(localArcScaled b s₁ s₂ d τ).2‖ ≤ normalRadius
    rw [hn1, hn2]
    exact ⟨(mul_le_of_le_one_left hr1 hs11).trans h1p,
      (mul_le_of_le_one_left hr2 hs21).trans (h.trans (sub_le_self _ (by positivity)))⟩

end Poincare4D.A9Y
