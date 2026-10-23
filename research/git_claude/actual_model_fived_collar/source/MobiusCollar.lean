import CollarCore

/-!
# CL-ACTUAL-MODEL-FIVED-COLLAR: the Möbius bicollar of the literal intermediate frontier

The literal model: `Pt = (E2 × E2) × ℝ`, `slab Base = {-1 ≤ t ≤ 0}`, and
`H2 = {t ≥ 0, 1 ≤ ‖a‖ + t ≤ 2, ‖c‖ ≤ 2 − t/2}`. The two-sided collar is the restriction of ONE explicit flow;
there is no gluing of local collars and no vertical shift.

**The flow.**
- A one-dimensional Möbius flow `ψ_E(x) = 1/2 + (x − 1/2)/D_E(x)`, with `D_E(x) = 1 + (E − 1)(3/2 − x)`, has
  attractor `1/2` and repeller `3/2`. Then `ψ − 1/2 = (x − 1/2)/D` and `ψ − 3/2 = E (x − 3/2)/D`, and
  `ψ_{E'} ∘ ψ_E = ψ_{E'E}`.
- `flow E` acts by `ψ_E` diagonally on `t` and on the cone coordinate `u = ‖a‖ + t`. It scales `a` by the
  closed-form difference quotient `E/(D_E(u) D_E(t))`, which is continuous on the axis `a = 0`. It scales `c` so
  that `‖c‖/(2 − t/2)` is multiplied by `E`.
- The group law is `flow_comp`.

**The time function** `TT = X/max(1, X·H)` with `X = max(P(u), W)`.
- `H(t)` is the reciprocal floor/slab-top time.
- `P(u)` is the inner/outer wall time: inner `u = 1`, outer `u = 2`.
- `W = ‖c‖/(2 − t/2)` is the side wall.
- Each factor scales exactly. So, with explicit bounds:
  - `TT ∘ flow E = E · TT` near the frontier (`TT_flow`);
  - `slab ∪ H2 = {TT ≤ 1}` (`mem_S_iff`);
  - the literal frontier with `t ≥ 0` is `{TT = 1}` (`frontier_TT`, `mem_frontier_of_TT`).
- The opposite transverse sides of the inner and outer walls, and the `t = 0` joints, are thus handled by the SAME
  flow.

**The collar** (`exists_bicollar`).
- `C(τ, x) = flow (1 + τ) x` on `(−1/20, 1/20) × Ω`, where `Ω` is the given `Ω₀` cut down by an explicit open box
  containing both WHOLE marked faces.
- The inverse is explicit: `y ↦ (TT y − 1, flow (TT y)⁻¹ y)`.
- The image is open in the FIVE-dimensional `Pt`, as a preimage.
- Zero time is the identity. `C(τ, x) ∈ slab ∪ H2 ↔ τ ≤ 0`.

Homeomorphisms only; no smoothness is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Topology Filter Metric TopologicalSpace

namespace Poincare4D.ActualModelFiveDCollarProof
open DifferentialGeometry.Topology Poincare4D.Geometric23Cancellation Poincare4D.Geometric23Cancellation.StandardPair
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
    (ht' : mD (E' * E) p.2 ≠ 0) (ht4 : p.2 < 4) (hψ4 : mψ E p.2 < 4) :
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
    fun _ => (lt_max_of_lt_right one_pos).ne'

theorem continuous_XX : Continuous XX := (continuous_PP.comp continuous_uu).max continuous_WW

theorem continuous_TT : Continuous TT :=
  continuous_XX.div (continuous_const.max (continuous_XX.mul (continuous_HH.comp continuous_snd)))
    fun _ => (lt_max_of_lt_left one_pos).ne'


/-! ## The literal lower region is `{TT ≤ 1}` -/

theorem PP_le_one_iff (x : ℝ) : PP x ≤ 1 ↔ 1 ≤ x ∧ x ≤ 2 := by
  unfold PP
  rw [div_le_one (PP_den_pos x)]
  have l1 := le_max_left (3/2 - x) (3 * x - 9/2)
  have l2 := le_max_right (3/2 - x) (3 * x - 9/2)
  constructor
  · intro h
    rcases le_max_iff.mp h with h1 | h1
    · unfold gg at h1; constructor <;> linarith
    · have h0 : gg x ≤ 0 := by linarith
      unfold gg at h0; constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact le_max_of_le_left (max_le (by linarith) (by linarith))

theorem HH_ge_one_iff (t : ℝ) : 1 ≤ HH t ↔ t ≤ 0 := by
  unfold HH
  rcases lt_or_ge t (1/2) with ht | ht
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ 1/2 - t), max_eq_left (by linarith : (1:ℝ) ≤ 3/2 - t),
      le_div_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith
  · rw [max_eq_right (by linarith : 1/2 - t ≤ 0)]
    constructor <;> intro h
    · norm_num at h
    · linarith

theorem WW_le_one_iff (p : Pt) (ht : p.2 ≤ 3) : WW p ≤ 1 ↔ ‖p.1.2‖ ≤ 2 - p.2 / 2 := by
  unfold WW
  rw [max_eq_left (by linarith), div_le_one (by linarith)]

theorem TT_le_one_iff (p : Pt) : TT p ≤ 1 ↔ XX p ≤ 1 ∨ 1 ≤ HH p.2 := by
  unfold TT
  rw [div_le_one (lt_max_of_lt_left one_pos), le_max_iff]
  have hX := XX_nonneg p
  have hH := HH_nonneg p.2
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · rcases eq_or_lt_of_le hX with h0 | h0
      · exact Or.inl (by rw [← h0]; norm_num)
      · exact Or.inr (by nlinarith)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by nlinarith)

/-- **The literal lower region.** On `-1 ≤ t ≤ 3`, `slab Base ∪ H2 = {TT ≤ 1}`. -/
theorem mem_S_iff (p : Pt) (h1 : -1 ≤ p.2) (h3 : p.2 ≤ 3) : p ∈ slab Base ∪ H2 ↔ TT p ≤ 1 := by
  rw [TT_le_one_iff, HH_ge_one_iff, XX, max_le_iff, PP_le_one_iff, WW_le_one_iff p h3]
  unfold uu
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h1, h2, h3⟩)
    · exact Or.inr h
    · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
  · rintro (⟨⟨ha, hb⟩, hc⟩ | h)
    · by_cases ht : p.2 ≤ 0
      · exact Or.inl ⟨h1, ht⟩
      · exact Or.inr ⟨le_of_lt (not_le.mp ht), ha, hb, hc⟩
    · exact Or.inl ⟨h1, h⟩

/-! ## The exact scaling law `TT ∘ flow E = E • TT` near the frontier -/

theorem gg_mψ {E x : ℝ} (hE : 0 < E) (hD : 0 < mD E x) : gg (mψ E x) = E / mD E x * gg x := by
  have h := mψ_sub_three_half (E := E) hD.ne'
  unfold gg
  rw [show 3/2 - mψ E x = -(mψ E x - 3/2) by ring, show 3 * mψ E x - 9/2 = 3 * (mψ E x - 3/2) by ring, h,
    mul_max_of_nonneg _ _ (div_pos hE hD).le]
  congr 1 <;> ring

theorem PP_eq_two {x : ℝ} (hx : x ≤ 1/2) : PP x = 2 := by
  have hg : 1 ≤ gg x := le_max_of_le_left (by linarith)
  unfold PP
  rw [max_eq_right (by linarith : x - 1/2 ≤ gg x / 2)]
  field_simp

theorem PP_eq_min {x : ℝ} (hx : 1/2 < x) : PP x = min (gg x / (x - 1/2)) 2 := by
  unfold PP
  rcases le_total (x - 1/2) (gg x / 2) with h | h
  · have hg : 0 < gg x := by linarith
    rw [max_eq_right h, min_eq_right ((le_div_iff₀ (by linarith)).mpr (by linarith))]
    field_simp
  · rw [max_eq_left h, min_eq_left ((div_le_iff₀ (by linarith)).mpr (by linarith))]

theorem PP_mψ {E x : ℝ} (hE1 : 9/10 ≤ E) (hE2 : E ≤ 11/10) (hD : 0 < mD E x) :
    (PP x ≤ 11/10 → PP (mψ E x) = E * PP x) ∧ (PP (mψ E x) = E * PP x ∨ 9/5 ≤ PP (mψ E x)) := by
  rcases le_or_gt x (1/2) with hx | hx
  · have hψ : mψ E x ≤ 1/2 := not_lt.mp fun h => absurd ((mψ_gt_half_iff hD).mp h) (not_lt.mpr hx)
    rw [PP_eq_two hx, PP_eq_two hψ]
    exact ⟨fun h => by norm_num at h, Or.inr (by norm_num)⟩
  · have hψ : 1/2 < mψ E x := (mψ_gt_half_iff hD).mpr hx
    have hx' : x - 1/2 ≠ 0 := by linarith
    have hhat : gg (mψ E x) / (mψ E x - 1/2) = E * (gg x / (x - 1/2)) := by
      rw [gg_mψ (by linarith) hD, mψ_sub_half]
      field_simp
    rw [PP_eq_min hx, PP_eq_min hψ, hhat]
    have hq : 0 ≤ gg x / (x - 1/2) := div_nonneg (gg_nonneg x) (by linarith)
    set q := gg x / (x - 1/2)
    refine ⟨fun h => ?_, ?_⟩
    · have hq1 : q ≤ 11/10 := by
        rcases min_le_iff.mp h with h' | h'
        · exact h'
        · norm_num at h'
      rw [min_eq_left (by nlinarith), min_eq_left (by linarith)]
    · rcases le_total q 2 with h1 | h1
      · rcases le_total (E * q) 2 with h2 | h2
        · left; rw [min_eq_left h2, min_eq_left h1]
        · right; rw [min_eq_right h2]; norm_num
      · right; exact le_min (by nlinarith) (by norm_num)

theorem HH_mψ {E t : ℝ} (hE : 0 < E) (hD : 0 < mD E t) : HH (mψ E t) = HH t / E := by
  rcases lt_or_ge t (1/2) with ht | ht
  · have hψ : mψ E t < 1/2 := (mψ_lt_half_iff hD).mpr ht
    unfold HH
    rw [max_eq_left (by linarith : (0:ℝ) ≤ 1/2 - mψ E t), max_eq_left (by linarith : (1:ℝ) ≤ 3/2 - mψ E t),
      max_eq_left (by linarith : (0:ℝ) ≤ 1/2 - t), max_eq_left (by linarith : (1:ℝ) ≤ 3/2 - t)]
    rw [show 1/2 - mψ E t = -(mψ E t - 1/2) by ring, show 3/2 - mψ E t = -(mψ E t - 3/2) by ring,
      mψ_sub_half, mψ_sub_three_half hD.ne']
    have h2 : (3/2 - t) ≠ 0 := by linarith
    have hden : -(E * (t - 3/2) / mD E t) ≠ 0 := by
      rw [neg_ne_zero]; exact div_ne_zero (mul_ne_zero hE.ne' (by linarith)) hD.ne'
    rw [div_div, div_eq_div_iff hden (mul_ne_zero h2 hE.ne')]
    ring
  · have hψ : 1/2 ≤ mψ E t := not_lt.mp fun h => absurd ((mψ_lt_half_iff hD).mp h) (not_lt.mpr ht)
    unfold HH
    rw [max_eq_right (by linarith : 1/2 - mψ E t ≤ 0), max_eq_right (by linarith : 1/2 - t ≤ 0)]
    simp

theorem WW_flow {E : ℝ} {p : Pt} (hE : 0 < E) (ht : p.2 ≤ 3) (hψ : mψ E p.2 ≤ 3) :
    WW (flow E p) = E * WW p := by
  have h1 : 0 < 2 - p.2 / 2 := by linarith
  have h2 : 0 < 2 - mψ E p.2 / 2 := by linarith
  show ‖kap E p • p.1.2‖ / max (2 - mψ E p.2 / 2) (1/2) = E * (‖p.1.2‖ / max (2 - p.2 / 2) (1/2))
  rw [max_eq_left (by linarith), max_eq_left (by linarith), norm_smul, Real.norm_eq_abs,
    abs_of_pos (kap_pos hE (by linarith) (by linarith))]
  unfold kap
  have e : E * (2 - mψ E p.2 / 2) / (2 - p.2 / 2) * ‖p.1.2‖ / (2 - mψ E p.2 / 2) =
      E * (‖p.1.2‖ / (2 - p.2 / 2)) * ((2 - mψ E p.2 / 2) / (2 - mψ E p.2 / 2)) := by ring
  rw [e, div_self h2.ne', mul_one]

theorem XX_flow {E : ℝ} {p : Pt} (hE1 : 9/10 ≤ E) (hE2 : E ≤ 11/10) (hu : 0 < mD E (uu p))
    (ht : 0 < mD E p.2) (ht3 : p.2 ≤ 3) (hψ3 : mψ E p.2 ≤ 3) :
    (XX p ≤ 11/10 → XX (flow E p) = E * XX p) ∧ (XX (flow E p) = E * XX p ∨ 9/5 ≤ XX (flow E p)) := by
  have hE : 0 < E := by linarith
  have hU := uu_flow hE hu ht
  have hW := WW_flow hE ht3 hψ3
  obtain ⟨hP1, hP2⟩ := PP_mψ hE1 hE2 hu
  unfold XX
  rw [hU, hW]
  refine ⟨fun h => ?_, ?_⟩
  · rw [hP1 (le_trans (le_max_left _ _) h), mul_max_of_nonneg _ _ hE.le]
  · rcases hP2 with h | h
    · left; rw [h, mul_max_of_nonneg _ _ hE.le]
    · right; exact le_max_of_le_left h

theorem TT_scale {E X H X' H' : ℝ} (hE1 : 9/10 ≤ E) (hE2 : E ≤ 11/10) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hT1 : 9/10 ≤ X / max 1 (X * H)) (hT2 : X / max 1 (X * H) ≤ 11/10) (hH' : H' = H / E)
    (hs : X ≤ 11/10 → X' = E * X) (hb : X' = E * X ∨ 9/5 ≤ X') :
    X' / max 1 (X' * H') = E * (X / max 1 (X * H)) := by
  have hE : 0 < E := by linarith
  rcases le_total (X * H) 1 with h | h
  · rw [max_eq_left h, div_one] at hT1 hT2 ⊢
    have hX' := hs hT2
    have h' : X' * H' ≤ 1 := by
      rw [hX', hH', show E * X * (H / E) = X * H by field_simp]; exact h
    rw [max_eq_left h', div_one, hX']
  · have hX0 : 0 < X := by
      rcases eq_or_lt_of_le hX with h0 | h0
      · rw [← h0, zero_mul] at h; norm_num at h
      · exact h0
    have hH0 : 0 < H := by
      rcases eq_or_lt_of_le hH with h0 | h0
      · rw [← h0, mul_zero] at h; norm_num at h
      · exact h0
    have hXH : X / max 1 (X * H) = 1 / H := by
      rw [max_eq_right h]; field_simp
    rw [hXH] at hT1 hT2 ⊢
    have hH1 : 10/11 ≤ H := by
      rw [div_le_iff₀ hH0] at hT2; linarith
    have h' : 1 ≤ X' * H' := by
      rcases hb with hb | hb
      · rw [hb, hH', show E * X * (H / E) = X * H by field_simp]; exact h
      · rw [hH']
        have h1 : 10/11 / (11/10) ≤ H / E := by
          rw [div_le_div_iff₀ (by norm_num) hE]; nlinarith
        calc (1:ℝ) ≤ 9/5 * (10/11 / (11/10)) := by norm_num
          _ ≤ X' * (H / E) := mul_le_mul hb h1 (by norm_num) (by linarith)
    rw [max_eq_right h']
    have hX'0 : X' ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h'; norm_num at h'
    rw [hH']
    field_simp

/-- **The exact scaling law.** -/
theorem TT_flow {E : ℝ} {p : Pt} (hE1 : 9/10 ≤ E) (hE2 : E ≤ 11/10) (hu : 0 < mD E (uu p))
    (ht : 0 < mD E p.2) (ht3 : p.2 ≤ 3) (hψ3 : mψ E p.2 ≤ 3) (hT1 : 9/10 ≤ TT p) (hT2 : TT p ≤ 11/10) :
    TT (flow E p) = E * TT p := by
  obtain ⟨hs, hb⟩ := XX_flow hE1 hE2 hu ht ht3 hψ3
  exact TT_scale hE1 hE2 (XX_nonneg p) (HH_nonneg _) hT1 hT2 (HH_mψ (by linarith) ht) hs hb


/-! ## Explicit domain bounds -/

theorem mD_ge {E x : ℝ} (hE : |E - 1| ≤ 1/19) (hx1 : -2/5 < x) (hx2 : x < 12/5) : 9/10 ≤ mD E x := by
  have h1 : |3/2 - x| ≤ 19/10 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |(E - 1) * (3/2 - x)| ≤ 1/10 := by
    rw [abs_mul]
    calc |E - 1| * |3/2 - x| ≤ 1/19 * (19/10) := mul_le_mul hE h1 (abs_nonneg _) (by norm_num)
      _ = 1/10 := by norm_num
  have h3 := neg_abs_le ((E - 1) * (3/2 - x))
  unfold mD; linarith

theorem mψ_sub_self {E x : ℝ} (hD : mD E x ≠ 0) :
    mψ E x - x = (E - 1) * (x - 1/2) * (x - 3/2) / mD E x := by
  rw [eq_div_iff hD]
  unfold mψ
  rw [sub_mul, add_mul, div_mul_cancel₀ _ hD]
  unfold mD; ring

theorem abs_mψ_sub_le {E x c : ℝ} (hE : |E - 1| ≤ 1/19) (hx1 : -2/5 < x) (hx2 : x < 12/5)
    (hc : |x - 1/2| * |x - 3/2| ≤ c) : |mψ E x - x| ≤ |E - 1| * c / (9/10) := by
  have hD := mD_ge hE hx1 hx2
  rw [mψ_sub_self (by linarith), abs_div, abs_of_pos (by linarith : 0 < mD E x), abs_mul, abs_mul,
    mul_assoc]
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  calc |E - 1| * (|x - 1/2| * |x - 3/2|) / mD E x ≤ |E - 1| * c / mD E x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (abs_nonneg _)) (by linarith)
    _ ≤ |E - 1| * c / (9/10) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hD

/-- The inner box: it contains both whole marked faces. -/
def box1 : Set Pt := {p | -1/5 < p.2 ∧ uu p < 11/5}
/-- The outer box: it contains the whole collar. -/
def box2 : Set Pt := {p | -2/5 < p.2 ∧ uu p < 12/5}

theorem t_le_uu (p : Pt) : p.2 ≤ uu p := by unfold uu; linarith [norm_nonneg p.1.1]

theorem isOpen_box1 : IsOpen box1 :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_uu continuous_const)
theorem isOpen_box2 : IsOpen box2 :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_uu continuous_const)

theorem box1_sub_box2 : box1 ⊆ box2 := fun _ hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩

/-- On the outer box, at multipliers `|E - 1| ≤ 1/19`: positive denominators and controlled `t`. -/
theorem box2_bounds {E : ℝ} {p : Pt} (hp : p ∈ box2) (hE : |E - 1| ≤ 1/19) :
    9/10 ≤ mD E (uu p) ∧ 9/10 ≤ mD E p.2 ∧ -1 < mψ E p.2 ∧ mψ E p.2 < 3 := by
  obtain ⟨h1, h2⟩ := hp
  have h3 := t_le_uu p
  refine ⟨mD_ge hE (by linarith) h2, mD_ge hE h1 (by linarith), ?_⟩
  have hc : |p.2 - 1/2| * |p.2 - 3/2| ≤ 19/10 * (19/10) :=
    mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_nonneg _) (by norm_num)
  have hb := abs_mψ_sub_le hE h1 (by linarith) hc
  have hb' : |E - 1| * (19/10 * (19/10)) / (9/10) ≤ 1/19 * (19/10 * (19/10)) / (9/10) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hE (by norm_num)) (by norm_num)
  have := abs_le.mp (hb.trans hb')
  constructor <;> nlinarith [this.1, this.2]

/-- From the inner box, at multipliers `|E - 1| < 1/20`, the flow stays in the outer box. -/
theorem box1_flow {E : ℝ} {p : Pt} (hp : p ∈ box1) (hE : |E - 1| < 1/20) : flow E p ∈ box2 := by
  obtain ⟨h1, h2⟩ := hp
  have h3 := t_le_uu p
  have hE' : |E - 1| ≤ 1/19 := by linarith
  have hEpos : 0 < E := by linarith [(abs_lt.mp hE).1]
  have hDu := mD_ge hE' (by linarith) (by linarith : uu p < 12/5)
  have hDt := mD_ge hE' (by linarith) (by linarith : p.2 < 12/5)
  have key : ∀ x, -1/5 < x → x < 11/5 → |mψ E x - x| < 2/5 - 1/5 := by
    intro x hx1 hx2
    have hc : |x - 1/2| * |x - 3/2| ≤ 17/10 * (17/10) :=
      mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_nonneg _) (by norm_num)
    have hb := abs_mψ_sub_le hE' (by linarith) (by linarith) hc
    calc |mψ E x - x| ≤ |E - 1| * (17/10 * (17/10)) / (9/10) := hb
      _ ≤ 1/20 * (17/10 * (17/10)) / (9/10) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hE.le (by norm_num)) (by norm_num)
      _ < 2/5 - 1/5 := by norm_num
  have kt := abs_lt.mp (key p.2 h1 (by linarith))
  have ku := abs_lt.mp (key (uu p) (by linarith) h2)
  refine ⟨by show -2/5 < mψ E p.2; linarith [kt.1], ?_⟩
  rw [uu_flow hEpos (by linarith) (by linarith)]
  linarith [ku.2]

/-! ## Continuity of the flow -/

theorem continuousAt_mψ {q : ℝ × ℝ} (h : mD q.1 q.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ => mψ q.1 q.2) q := by
  unfold mψ mD at *
  exact (continuousAt_const.add ((continuous_snd.sub continuous_const).continuousAt.div
    (by fun_prop : Continuous fun q : ℝ × ℝ => 1 + (q.1 - 1) * (3/2 - q.2)).continuousAt h))

theorem continuousAt_flow {q : ℝ × Pt} (hu : mD q.1 (uu q.2) ≠ 0) (ht : mD q.1 q.2.2 ≠ 0)
    (h4 : 2 - q.2.2 / 2 ≠ 0) : ContinuousAt (fun q : ℝ × Pt => flow q.1 q.2) q := by
  have hDu : Continuous fun q : ℝ × Pt => mD q.1 (uu q.2) := by
    unfold mD; exact (by fun_prop : Continuous fun q : ℝ × Pt => 1 + (q.1 - 1) * (3/2 - (‖q.2.1.1‖ + q.2.2)))
  have hDt : Continuous fun q : ℝ × Pt => mD q.1 q.2.2 := by unfold mD; fun_prop
  have hψ : ContinuousAt (fun q : ℝ × Pt => mψ q.1 q.2.2) q :=
    ContinuousAt.comp (g := fun q : ℝ × ℝ => mψ q.1 q.2) (f := fun q : ℝ × Pt => (q.1, q.2.2))
      (continuousAt_mψ (q := (q.1, q.2.2)) ht) (by fun_prop)
  have hlam : ContinuousAt (fun q : ℝ × Pt => lam q.1 q.2) q :=
    continuous_fst.continuousAt.div (hDu.mul hDt).continuousAt (mul_ne_zero hu ht)
  have hkap : ContinuousAt (fun q : ℝ × Pt => kap q.1 q.2) q :=
    (continuous_fst.continuousAt.mul (continuousAt_const.sub (hψ.div_const 2))).div
      (by fun_prop : Continuous fun q : ℝ × Pt => 2 - q.2.2 / 2).continuousAt h4
  have ha : ContinuousAt (fun q : ℝ × Pt => lam q.1 q.2 • q.2.1.1) q :=
    hlam.smul (by fun_prop : Continuous fun q : ℝ × Pt => q.2.1.1).continuousAt
  have hc : ContinuousAt (fun q : ℝ × Pt => kap q.1 q.2 • q.2.1.2) q :=
    hkap.smul (by fun_prop : Continuous fun q : ℝ × Pt => q.2.1.2).continuousAt
  exact (ha.prodMk hc).prodMk hψ

/-! ## The literal frontier is `{TT = 1}` -/

theorem TT_lt_one_of_neg {p : Pt} (ht : p.2 < 0) : TT p < 1 := by
  have hH : 1 < HH p.2 := by
    unfold HH
    rw [max_eq_left (by linarith : (0:ℝ) ≤ 1/2 - p.2), max_eq_left (by linarith : (1:ℝ) ≤ 3/2 - p.2),
      lt_div_iff₀ (by linarith)]
    linarith
  have hX := XX_nonneg p
  unfold TT
  rcases eq_or_lt_of_le hX with h0 | h0
  · rw [← h0]; norm_num
  · rw [div_lt_one (lt_max_of_lt_left one_pos)]
    exact lt_max_of_lt_right (by nlinarith)

theorem frontier_TT {p : Pt} (h1 : -1 < p.2) (h3 : p.2 < 3) (hf : p ∈ frontier (slab Base ∪ H2)) :
    TT p = 1 := by
  have hS : p ∈ slab Base ∪ H2 := isClosed_S.frontier_subset hf
  have hle : TT p ≤ 1 := (mem_S_iff p h1.le h3.le).mp hS
  by_contra hne
  have hlt : TT p < 1 := lt_of_le_of_ne hle hne
  apply hf.2
  refine mem_interior.mpr ⟨{y | -1 < y.2 ∧ y.2 < 3 ∧ TT y < 1}, ?_, ?_, ⟨h1, h3, hlt⟩⟩
  · rintro y ⟨hy1, hy3, hy⟩
    exact (mem_S_iff y hy1.le hy3.le).mpr hy.le
  · exact (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter (isOpen_lt continuous_TT continuous_const))

theorem mem_frontier_of_TT {p : Pt} (hp : p ∈ box2) (h : TT p = 1) :
    p ∈ frontier (slab Base ∪ H2) ∧ 0 ≤ p.2 := by
  have h0 : 0 ≤ p.2 := not_lt.mp fun hn => absurd h (TT_lt_one_of_neg hn).ne
  have hp3 : p.2 < 12/5 := lt_of_le_of_lt (t_le_uu p) hp.2
  refine ⟨⟨subset_closure ((mem_S_iff p (by linarith [hp.1]) (by linarith)).mpr h.le), fun hint => ?_⟩, h0⟩
  obtain ⟨U, hUS, hUo, hpU⟩ := mem_interior.mp hint
  -- the curve `τ ↦ flow (1 + τ) p` leaves the lower region immediately
  let γ : ℝ → Pt := fun τ => flow (1 + τ) p
  have hγ : ContinuousAt γ 0 := by
    have hc := continuousAt_flow (q := ((1:ℝ) + 0, p)) (by rw [add_zero, mD_one]; norm_num)
      (by rw [add_zero, mD_one]; norm_num) (by linarith)
    exact ContinuousAt.comp (g := fun q : ℝ × Pt => flow q.1 q.2) (f := fun τ : ℝ => ((1:ℝ) + τ, p)) hc
      (by fun_prop)
  have hγ0 : γ 0 = p := by show flow (1 + 0) p = p; rw [add_zero]; exact flow_one p (by linarith)
  have hmem : γ ⁻¹' U ∈ 𝓝 (0:ℝ) := hγ.preimage_mem_nhds (by rw [hγ0]; exact hUo.mem_nhds hpU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  set τ := min (δ / 2) (1/40) with hτ
  have hτ0 : 0 < τ := lt_min (half_pos hδ) (by norm_num)
  have hτ1 : τ ≤ 1/40 := min_le_right _ _
  have hτδ : τ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hγU : γ τ ∈ U := hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ0]; exact hτδ)
  have hE : |1 + τ - 1| ≤ 1/19 := by rw [add_sub_cancel_left, abs_of_pos hτ0]; linarith
  obtain ⟨hDu, hDt, hψ1, hψ3⟩ := box2_bounds hp hE
  have hT : TT (γ τ) = (1 + τ) * TT p :=
    TT_flow (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hψ3.le
      (by rw [h]; norm_num) (by rw [h]; norm_num)
  have hS := (mem_S_iff (γ τ) (by show -1 ≤ mψ (1 + τ) p.2; linarith)
    (by show mψ (1 + τ) p.2 ≤ 3; linarith)).mp (hUS hγU)
  rw [hT, h] at hS
  linarith


/-! ## The genuine five-dimensional two-sided collar of the literal frontier -/

/-- Both whole marked faces lie in the inner box. -/
theorem faces_box1 : modelFaces ⊆ box1 := by
  rintro _ (⟨⟨N, y⟩, rfl⟩ | ⟨⟨m, w⟩, rfl⟩)
  · show (ReferencePair.φ2 (N, cellBoundaryInclusion 3 y) : Pt) ∈ box1
    obtain ⟨h0, _, h2, _⟩ := (ReferencePair.φ2 ((N, cellBoundaryInclusion 3 y) :
      DifferentialGeometry.Topology.Handle.StandardHandle 2 3)).2
    exact ⟨by linarith, by unfold uu; linarith⟩
  · show (ReferencePair.φ3 (cellBoundaryInclusion 3 m, w) : Pt) ∈ box1
    obtain ⟨h0, h1, _⟩ := (ReferencePair.φ3 ((cellBoundaryInclusion 3 m, w) :
      DifferentialGeometry.Topology.Handle.StandardHandle 3 2)).2
    exact ⟨by linarith, by unfold uu; linarith⟩

theorem inv_close {E : ℝ} (hE : |E - 1| < 1/20) : |E⁻¹ - 1| ≤ 1/19 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hE
  have hE0 : 0 < E := by linarith
  rw [show E⁻¹ - 1 = (1 - E) / E by field_simp, abs_div, abs_of_pos hE0, abs_sub_comm,
    div_le_iff₀ hE0]
  linarith [abs_lt.mpr ⟨h1, h2⟩]

/-- **The bicollar on literal sets.** -/
theorem exists_bicollar (Ω₀ : Opens modelFrontier)
    (hΩ₀ : modelFaces ⊆ (Subtype.val : modelFrontier → Pt) '' (Ω₀ : Set modelFrontier)) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ Ω : Opens modelFrontier,
      (Ω : Set modelFrontier) ⊆ (Ω₀ : Set modelFrontier) ∧
      modelFaces ⊆ (Subtype.val : modelFrontier → Pt) '' (Ω : Set _) ∧
      ∃ V : Opens Pt, ∃ C : ((Ioo (-ε) ε : Set ℝ) × Ω) ≃ₜ V,
        (∀ x : Ω, (C (⟨0, by constructor <;> linarith⟩, x)).val = x.val.val) ∧
        (∀ p : (Ioo (-ε) ε : Set ℝ) × Ω, (C p).val ∈ slab Base ∪ H2 ↔ p.1.val ≤ 0) := by
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp Ω₀.isOpen
  let Ω : Opens modelFrontier :=
    ⟨{x | x.val ∈ O ∧ x.val ∈ box1}, (hO.inter isOpen_box1).preimage continuous_subtype_val⟩
  have hΩT : ∀ x : Ω, TT x.val.val = 1 := fun x =>
    frontier_TT (by linarith [x.2.2.1]) (by linarith [x.2.2.2, t_le_uu x.val.val]) x.val.2.1
  -- the open collar image
  let F : Pt → Pt := fun y => flow (TT y)⁻¹ y
  let W : Set Pt := box2 ∩ {y | |TT y - 1| < 1/20}
  have hWo : IsOpen W := isOpen_box2.inter
    (isOpen_lt ((continuous_TT.sub continuous_const).abs) continuous_const)
  have hFW : ∀ y ∈ W, ContinuousAt F y := by
    rintro y ⟨hy2, hyT⟩
    have hyT : |TT y - 1| < 1/20 := hyT
    obtain ⟨hDu, hDt, _, _⟩ := box2_bounds hy2 (inv_close hyT)
    have hT0 : TT y ≠ 0 := by intro h0; rw [h0] at hyT; norm_num at hyT
    have hy3 : y.2 < 12/5 := lt_of_le_of_lt (t_le_uu y) hy2.2
    exact ContinuousAt.comp (g := fun q : ℝ × Pt => flow q.1 q.2) (f := fun y => ((TT y)⁻¹, y))
      (continuousAt_flow (by linarith) (by linarith) (by linarith))
      ((continuous_TT.continuousAt.inv₀ hT0).prodMk continuousAt_id)
  have hFc : ContinuousOn F W := fun y hy => (hFW y hy).continuousWithinAt
  let V : Opens Pt := ⟨W ∩ F ⁻¹' (O ∩ box1), hFc.isOpen_inter_preimage hWo (hO.inter isOpen_box1)⟩
  -- forward: from `(τ, x)`
  have fwd : ∀ (τ : ℝ) (x : Pt), |τ| < 1/20 → x ∈ box1 → TT x = 1 →
      flow (1 + τ) x ∈ box2 ∧ TT (flow (1 + τ) x) = 1 + τ ∧ F (flow (1 + τ) x) = x := by
    intro τ x hτ hx hT
    have hE : |1 + τ - 1| < 1/20 := by rwa [add_sub_cancel_left]
    have hE0 : 0 < 1 + τ := by linarith [(abs_lt.mp hτ).1]
    obtain ⟨hDu, hDt, hψ1, hψ3⟩ := box2_bounds (E := 1 + τ) (box1_sub_box2 hx) (by linarith)
    have hx3 : x.2 < 12/5 := lt_of_le_of_lt (t_le_uu x) (box1_sub_box2 hx).2
    have hT' : TT (flow (1 + τ) x) = 1 + τ := by
      rw [TT_flow (by linarith [(abs_lt.mp hτ).1]) (by linarith [(abs_lt.mp hτ).2]) (by linarith)
        (by linarith) (by linarith) hψ3.le (by rw [hT]; norm_num) (by rw [hT]; norm_num), hT, mul_one]
    refine ⟨box1_flow hx hE, hT', ?_⟩
    show flow (TT (flow (1 + τ) x))⁻¹ (flow (1 + τ) x) = x
    rw [hT', flow_comp hE0 (by linarith) (by linarith)
      (by rw [inv_mul_cancel₀ hE0.ne', mD_one]; norm_num) (by linarith) (by linarith),
      inv_mul_cancel₀ hE0.ne']
    exact flow_one x (by linarith)
  -- backward: from a point of `V`
  have bwd : ∀ y ∈ (V : Set Pt), F y ∈ modelFrontier ∧ flow (1 + (TT y - 1)) (F y) = y := by
    rintro y ⟨⟨hy2, hyT⟩, hFy, hFb⟩
    have hyT : |TT y - 1| < 1/20 := hyT
    have hE' := inv_close hyT
    obtain ⟨h1, h2⟩ := abs_lt.mp hyT
    have hT0 : 0 < TT y := by linarith
    obtain ⟨hDu, hDt, hψ1, hψ3⟩ := box2_bounds hy2 hE'
    have hy3 : y.2 < 12/5 := lt_of_le_of_lt (t_le_uu y) hy2.2
    have hinv1 : 9/10 ≤ (TT y)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hT0]; linarith
    have hinv2 : (TT y)⁻¹ ≤ 11/10 := by
      rw [inv_le_comm₀ hT0 (by norm_num)]; linarith
    have hTF : TT (F y) = 1 := by
      show TT (flow (TT y)⁻¹ y) = 1
      rw [TT_flow hinv1 hinv2 (by linarith) (by linarith) (by linarith) hψ3.le (by linarith) (by linarith),
        inv_mul_cancel₀ hT0.ne']
    obtain ⟨hfr, ht0⟩ := mem_frontier_of_TT (box1_sub_box2 hFb) hTF
    refine ⟨⟨hfr, ht0⟩, ?_⟩
    show flow (1 + (TT y - 1)) (flow (TT y)⁻¹ y) = y
    rw [show 1 + (TT y - 1) = TT y by ring, flow_comp (inv_pos.mpr hT0) (by linarith) (by linarith)
      (by rw [mul_inv_cancel₀ hT0.ne', mD_one]; norm_num) (by linarith) (by linarith),
      mul_inv_cancel₀ hT0.ne']
    exact flow_one y (by linarith)
  refine ⟨1/20, by norm_num, Ω, ?_, ?_, V, ?_⟩
  · rintro x ⟨hx, -⟩
    rw [← hOeq]; exact hx
  · intro m hm
    obtain ⟨x₀, hx₀, rfl⟩ := hΩ₀ hm
    have hx₀O : x₀.val ∈ O := by
      have : x₀ ∈ Subtype.val ⁻¹' O := by rw [hOeq]; exact hx₀
      exact this
    exact ⟨x₀, ⟨hx₀O, faces_box1 hm⟩, rfl⟩
  have hfw : ∀ p : (Ioo (-(1/20:ℝ)) (1/20) : Set ℝ) × Ω,
      flow (1 + p.1.val) p.2.val.val ∈ box2 ∧ TT (flow (1 + p.1.val) p.2.val.val) = 1 + p.1.val ∧
        F (flow (1 + p.1.val) p.2.val.val) = p.2.val.val := fun p =>
    fwd p.1.val p.2.val.val (abs_lt.mpr ⟨p.1.2.1, p.1.2.2⟩) p.2.2.2 (hΩT p.2)
  have hmemV : ∀ p : (Ioo (-(1/20:ℝ)) (1/20) : Set ℝ) × Ω, flow (1 + p.1.val) p.2.val.val ∈ (V : Set Pt) := by
    intro p
    obtain ⟨hb, hT, hF⟩ := hfw p
    refine ⟨⟨hb, ?_⟩, ?_⟩
    · show |TT (flow (1 + p.1.val) p.2.val.val) - 1| < 1/20
      rw [hT, add_sub_cancel_left]; exact abs_lt.mpr ⟨p.1.2.1, p.1.2.2⟩
    · show F (flow (1 + p.1.val) p.2.val.val) ∈ O ∩ box1
      rw [hF]; exact p.2.2
  have hcontF : Continuous fun y : V => F y.val :=
    (hFc.mono fun y (hy : y ∈ (V : Set Pt)) => hy.1).comp_continuous continuous_subtype_val fun y => y.2
  let C : ((Ioo (-(1/20:ℝ)) (1/20) : Set ℝ) × Ω) ≃ₜ V :=
    { toFun := fun p => ⟨flow (1 + p.1.val) p.2.val.val, hmemV p⟩
      invFun := fun y => (⟨TT y.val - 1, abs_lt.mp y.2.1.2⟩, ⟨⟨F y.val, (bwd y.val y.2).1⟩, y.2.2⟩)
      left_inv := fun p => by
        obtain ⟨_, hT, hF⟩ := hfw p
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext (Subtype.ext hF))
        show TT (flow (1 + p.1.val) p.2.val.val) - 1 = p.1.val
        rw [hT]; ring
      right_inv := fun y => Subtype.ext (bwd y.val y.2).2
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun p => ?_) _
        obtain ⟨hDu, hDt, _, _⟩ := box2_bounds (box1_sub_box2 p.2.2.2)
          (show |1 + p.1.val - 1| ≤ 1/19 by
            rw [add_sub_cancel_left]; linarith [abs_lt.mpr ⟨p.1.2.1, p.1.2.2⟩])
        have hx3 : p.2.val.val.2 < 12/5 :=
          lt_of_le_of_lt (t_le_uu _) (box1_sub_box2 p.2.2.2).2
        exact ContinuousAt.comp (g := fun q : ℝ × Pt => flow q.1 q.2)
          (f := fun p : (Ioo (-(1/20:ℝ)) (1/20) : Set ℝ) × Ω => (1 + p.1.val, p.2.val.val))
          (continuousAt_flow (by linarith) (by linarith) (by linarith)) (by fun_prop)
      continuous_invFun := by
        refine Continuous.prodMk ?_ ?_
        · exact ((continuous_TT.comp continuous_subtype_val).sub continuous_const).subtype_mk _
        · exact (hcontF.subtype_mk _).subtype_mk _ }
  refine ⟨C, fun x => ?_, fun p => ?_⟩
  · show flow (1 + 0) x.val.val = x.val.val
    rw [add_zero]
    exact flow_one _ (by linarith [x.2.2.2, t_le_uu x.val.val])
  · obtain ⟨hb, hT, _⟩ := hfw p
    show flow (1 + p.1.val) p.2.val.val ∈ slab Base ∪ H2 ↔ p.1.val ≤ 0
    have hy3 : (flow (1 + p.1.val) p.2.val.val).2 < 12/5 := lt_of_le_of_lt (t_le_uu _) hb.2
    rw [mem_S_iff _ (by linarith [hb.1]) (by linarith), hT]
    constructor <;> intro h <;> linarith

end Poincare4D.ActualModelFiveDCollarProof
