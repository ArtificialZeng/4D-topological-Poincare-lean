import CollarCore

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Topology Filter Metric

namespace Poincare4D.ActualModelFiveDCollarProof
open Poincare4D.Geometric23Cancellation Poincare4D.Geometric23Cancellation.StandardPair
open Poincare4D.ActualOpenCollaredFootprint (modelFrontier modelFaces isClosed_S)

/-! ## The one-dimensional Möbius flow: attractor `1/2`, repeller `3/2` -/

/-- The Möbius denominator. -/
def mD (E x : ℝ) : ℝ := 1 + (E - 1) * (3/2 - x)

/-- The one-dimensional Möbius flow at multiplier `E`. -/
def mψ (E x : ℝ) : ℝ := 1/2 + (x - 1/2) / mD E x

theorem mD_one (x : ℝ) : mD 1 x = 1 := by unfold mD; ring

theorem mψ_one (x : ℝ) : mψ 1 x = x := by unfold mψ; rw [mD_one]; ring

theorem mψ_sub_half {E x : ℝ} : mψ E x - 1/2 = (x - 1/2) / mD E x := by unfold mψ; ring

theorem mψ_sub_three_half {E x : ℝ} (h : mD E x ≠ 0) : mψ E x - 3/2 = E * (x - 3/2) / mD E x := by
  rw [eq_div_iff h]
  unfold mψ
  rw [sub_mul, add_mul, div_mul_cancel₀ _ h]
  unfold mD; ring

theorem mD_comp {E E' x : ℝ} (h : mD E x ≠ 0) : mD E' (mψ E x) * mD E x = mD (E' * E) x := by
  have h1 := mψ_sub_three_half (E := E) h
  have h2 : mD E' (mψ E x) = 1 - (E' - 1) * (mψ E x - 3/2) := by unfold mD; ring
  rw [h2, h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h]
  unfold mD; ring

theorem mψ_comp {E E' x : ℝ} (h : mD E x ≠ 0) (h' : mD (E' * E) x ≠ 0) :
    mψ E' (mψ E x) = mψ (E' * E) x := by
  have hc := mD_comp (E' := E') h
  have hD : mD E' (mψ E x) = mD (E' * E) x / mD E x := by rw [eq_div_iff h, hc]
  show 1/2 + (mψ E x - 1/2) / mD E' (mψ E x) = 1/2 + (x - 1/2) / mD (E' * E) x
  rw [mψ_sub_half, hD]
  field_simp

theorem mψ_sub {E u t : ℝ} (hu : mD E u ≠ 0) (ht : mD E t ≠ 0) :
    mψ E u - mψ E t = E * (u - t) / (mD E u * mD E t) := by
  show (1/2 + (u - 1/2) / mD E u) - (1/2 + (t - 1/2) / mD E t) = _
  rw [show (1/2 + (u - 1/2) / mD E u) - (1/2 + (t - 1/2) / mD E t) =
    (u - 1/2) / mD E u - (t - 1/2) / mD E t by ring, div_sub_div _ _ hu ht]
  congr 1
  unfold mD; ring

/-- `ψ` keeps each side of the attractor `1/2`. -/
theorem mψ_lt_half_iff {E x : ℝ} (hD : 0 < mD E x) : mψ E x < 1/2 ↔ x < 1/2 := by
  rw [← sub_neg, mψ_sub_half, div_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact absurd h (not_lt.mpr hD.le)
    · linarith
  · intro h; exact Or.inr ⟨by linarith, hD⟩

theorem mψ_gt_half_iff {E x : ℝ} (hD : 0 < mD E x) : 1/2 < mψ E x ↔ 1/2 < x := by
  rw [← sub_pos, mψ_sub_half, div_pos_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · linarith
    · exact absurd h (not_lt.mpr hD.le)
  · intro h; exact Or.inl ⟨by linarith, hD⟩

/-! ## The five-dimensional flow -/

/-- The cone coordinate `u = ‖a‖ + t`. -/
def uu (p : Pt) : ℝ := ‖p.1.1‖ + p.2

/-- The scaling of `a`: the closed-form difference quotient of `ψ` on `(u, t)`. -/
def lam (E : ℝ) (p : Pt) : ℝ := E / (mD E (uu p) * mD E p.2)

/-- The scaling of `c`, so that `‖c‖/(2 - t/2)` is multiplied by `E`. -/
def kap (E : ℝ) (p : Pt) : ℝ := E * (2 - mψ E p.2 / 2) / (2 - p.2 / 2)

/-- The flow. -/
def flow (E : ℝ) (p : Pt) : Pt := ((lam E p • p.1.1, kap E p • p.1.2), mψ E p.2)

theorem flow_one (p : Pt) (ht : p.2 < 4) : flow 1 p = p := by
  have h4 : (2 - p.2 / 2) ≠ 0 := by linarith
  unfold flow lam kap
  simp only [mD_one, mψ_one, mul_one, div_one, one_mul, div_self h4, one_smul]

theorem lam_pos {E : ℝ} {p : Pt} (hE : 0 < E) (hu : 0 < mD E (uu p)) (ht : 0 < mD E p.2) : 0 < lam E p :=
  div_pos hE (mul_pos hu ht)

theorem uu_flow {E : ℝ} {p : Pt} (hE : 0 < E) (hu : 0 < mD E (uu p)) (ht : 0 < mD E p.2) :
    uu (flow E p) = mψ E (uu p) := by
  show ‖lam E p • p.1.1‖ + mψ E p.2 = mψ E (uu p)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lam_pos hE hu ht)]
  have h := mψ_sub hu.ne' ht.ne'
  have hr : ‖p.1.1‖ = uu p - p.2 := by unfold uu; ring
  rw [hr]
  unfold lam
  rw [div_mul_eq_mul_div, ← h]
  ring

theorem kap_pos {E : ℝ} {p : Pt} (hE : 0 < E) (ht4 : p.2 < 4) (hψ4 : mψ E p.2 < 4) : 0 < kap E p := by
  unfold kap
  apply div_pos (mul_pos hE (by linarith)) (by linarith)

/-- The group law. -/
theorem flow_comp {E E' : ℝ} {p : Pt} (hE : 0 < E) (hu : 0 < mD E (uu p)) (ht : 0 < mD E p.2)
    (hu' : mD (E' * E) (uu p) ≠ 0) (ht' : mD (E' * E) p.2 ≠ 0) (ht4 : p.2 < 4) (hψ4 : mψ E p.2 < 4) :
    flow E' (flow E p) = flow (E' * E) p := by
  have hU := uu_flow hE hu ht
  have hT : (flow E p).2 = mψ E p.2 := rfl
  have hlam : lam E' (flow E p) * lam E p = lam (E' * E) p := by
    unfold lam
    rw [hU, hT]
    have c1 := mD_comp (E' := E') hu.ne'
    have c2 := mD_comp (E' := E') ht.ne'
    rw [div_mul_div_comm, show mD E' (mψ E (uu p)) * mD E' (mψ E p.2) * (mD E (uu p) * mD E p.2) =
      (mD E' (mψ E (uu p)) * mD E (uu p)) * (mD E' (mψ E p.2) * mD E p.2) by ring, c1, c2]
  have hkap : kap E' (flow E p) * kap E p = kap (E' * E) p := by
    unfold kap
    rw [hT, mψ_comp ht.ne' ht']
    have h1 : (2 - mψ E p.2 / 2) ≠ 0 := by linarith
    have h2 : (2 - p.2 / 2) ≠ 0 := by linarith
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 h2) h2]
    ring
  show ((lam E' (flow E p) • (lam E p • p.1.1), kap E' (flow E p) • (kap E p • p.1.2)),
      mψ E' (mψ E p.2)) = ((lam (E' * E) p • p.1.1, kap (E' * E) p • p.1.2), mψ (E' * E) p.2)
  rw [smul_smul, smul_smul, hlam, hkap, mψ_comp ht.ne' ht']

/-! ## The exact multiplicative time function -/

/-- The wall profile on the cone coordinate. -/
def gg (x : ℝ) : ℝ := max (3/2 - x) (3 * x - 9/2)

/-- The inner/outer wall time, clamped at `2` near the attractor. -/
def PP (x : ℝ) : ℝ := gg x / max (x - 1/2) (gg x / 2)

/-- The side-wall time. -/
def WW (p : Pt) : ℝ := ‖p.1.2‖ / max (2 - p.2 / 2) (1/2)

/-- The reciprocal floor/slab-top time. -/
def HH (t : ℝ) : ℝ := 3 * max (1/2 - t) 0 / max (3/2 - t) 1

def XX (p : Pt) : ℝ := max (PP (uu p)) (WW p)

/-- The time function: `slab ∪ H2 = {TT ≤ 1}`, frontier `= {TT = 1}`, `TT ∘ flow E = E • TT`. -/
def TT (p : Pt) : ℝ := XX p / max 1 (XX p * HH p.2)

theorem gg_nonneg (x : ℝ) : 0 ≤ gg x := by
  unfold gg; rcases le_total x (3/2) with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

theorem PP_den_pos (x : ℝ) : 0 < max (x - 1/2) (gg x / 2) := by
  rcases lt_or_ge (1/2) x with h | h
  · exact lt_max_of_lt_left (by linarith)
  · have : 1 ≤ gg x := le_max_of_le_left (by linarith)
    exact lt_max_of_lt_right (by linarith)

theorem PP_nonneg (x : ℝ) : 0 ≤ PP x := div_nonneg (gg_nonneg x) (PP_den_pos x).le

theorem WW_nonneg (p : Pt) : 0 ≤ WW p := div_nonneg (norm_nonneg _) (by positivity)

theorem HH_nonneg (t : ℝ) : 0 ≤ HH t := div_nonneg (by positivity) (by positivity)

theorem XX_nonneg (p : Pt) : 0 ≤ XX p := le_max_of_le_left (PP_nonneg _)

theorem TT_nonneg (p : Pt) : 0 ≤ TT p := div_nonneg (XX_nonneg p) (by positivity)

theorem continuous_PP : Continuous PP := by
  have hg : Continuous gg := by unfold gg; fun_prop
  exact hg.div (continuous_id.sub continuous_const |>.max (hg.div_const _)) fun x => (PP_den_pos x).ne'

theorem continuous_uu : Continuous uu := by unfold uu; fun_prop

theorem continuous_WW : Continuous WW := by
  unfold WW
  exact (continuous_norm.comp (continuous_snd.comp continuous_fst)).div (by fun_prop)
    fun _ => (lt_max_of_lt_right (by norm_num : (0:ℝ) < 1/2)).ne'

theorem continuous_HH : Continuous HH := by
  unfold HH
  exact (by fun_prop : Continuous fun t : ℝ => 3 * max (1/2 - t) 0).div (by fun_prop)
    fun t => (lt_max_of_lt_right one_pos).ne'

theorem continuous_XX : Continuous XX := (continuous_PP.comp continuous_uu).max continuous_WW

theorem continuous_TT : Continuous TT :=
  continuous_XX.div (continuous_const.max (continuous_XX.mul (continuous_HH.comp continuous_snd)))
    fun p => (lt_max_of_lt_left one_pos).ne'

end Poincare4D.ActualModelFiveDCollarProof
