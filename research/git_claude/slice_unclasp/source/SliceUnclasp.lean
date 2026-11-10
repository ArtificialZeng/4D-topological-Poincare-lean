import SliceUnclaspTarget
import LocalLevelRelUnclasp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Slice-fixing local unclasping and its stage criterion (proofs)

Proofs of the frozen `sliceMoveTarget` and `sliceStagesTarget`.

The model move is `angCIter ∘ sliceTwist ∘ localLift`:
* `localLift` (October) raises the levels near hook A; its bump vanishes for `|θ| ≥ 1/2`, so it fixes the slice.
* `sliceTwist` rotates the lifted levels like `localTwist`, but only on an arc away from the slice: on the real lift
  of the angle it is `lam c`, a composite of two ramps (`ramp a L c`: the identity left of `a`, the shift by `c`
  right of `a + L`), the shift by `c` on `[-1, 1/2]` and the identity off `[-2, 2]`, with the explicit inverse
  `lamInv`. A lifted point of the child has `|θ| < 1/2`, so on the lifted child
  `sliceTwist` is `localTwist` (`sliceTwist_localLift`), and the October box fit applies.
* `angC` contracts the angle towards `locθ₀` and changes nothing else. It is the October `circleContraction` on the
  invariant hyperplane `y₁ = 0`, with the contraction factor passed through the unused fibre coordinate.

The criterion is the October proof of `shrinksInside_rel_of_localLevelStages` with the slice in place of the plane.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.SliceUnclasp

open Set Metric Topology Function Real
open Poincare4D.BingShrinking (ShrinksInside exists_pos_forall_le_fin exists_homeomorph_of_pairwise_disjoint_supports)
open Poincare4D.BingShrinking.Whitehead

/-- `3 < π`, from `sin (π/6) = 1/2 < π/6` (the Mathlib bound module is not in the object bank). -/
theorem three_lt_pi : (3 : ℝ) < π := by
  have h := Real.sin_lt (show (0 : ℝ) < π / 6 by positivity)
  rw [Real.sin_pi_div_six] at h
  linarith

/-! ### Ramps -/

/-- The ramp of length `L`: the identity left of `a`, the shift by `c` right of `a + L`. -/
def ramp (a L c x : ℝ) : ℝ := x + c * clamp01 ((x - a) / L)

/-- Its inverse for `-L < c`. -/
def rampInv (a L c y : ℝ) : ℝ := y - c * clamp01 ((y - a) / (L + c))

theorem clamp01_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  unfold clamp01
  rw [min_eq_right h1, max_eq_right h0]

theorem ramp_of_le {a L c x : ℝ} (hL : 0 < L) (h : x ≤ a) : ramp a L c x = x := by
  unfold ramp
  rw [clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)]
  ring

theorem ramp_of_ge {a L c x : ℝ} (hL : 0 < L) (h : a + L ≤ x) : ramp a L c x = x + c := by
  unfold ramp
  rw [clamp01_of_one_le (by rw [le_div_iff₀ hL]; linarith)]
  ring

theorem rampInv_of_le {a L c y : ℝ} (hc : -L < c) (h : y ≤ a) : rampInv a L c y = y := by
  unfold rampInv
  rw [clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

theorem rampInv_of_ge {a L c y : ℝ} (hc : -L < c) (h : a + L + c ≤ y) : rampInv a L c y = y - c := by
  have hc' : 0 < L + c := by linarith
  unfold rampInv
  rw [clamp01_of_one_le (by rw [le_div_iff₀ hc']; linarith)]
  ring

theorem rampInv_ramp {a L c : ℝ} (hL : 0 < L) (hc : -L < c) (x : ℝ) : rampInv a L c (ramp a L c x) = x := by
  have hc' : 0 < L + c := by linarith
  rcases le_total x a with h | h
  · rw [ramp_of_le hL h, rampInv_of_le hc h]
  · rcases le_total x (a + L) with h1 | h1
    · have hq0 : 0 ≤ (x - a) / L := div_nonneg (by linarith) hL.le
      have hq1 : (x - a) / L ≤ 1 := by
        rw [div_le_one hL]
        linarith
      have hq : (x - a) / L * L = x - a := div_mul_cancel₀ _ hL.ne'
      have e : ramp a L c x = x + c * ((x - a) / L) := by
        unfold ramp
        rw [clamp01_self hq0 hq1]
      have e2 : (x + c * ((x - a) / L) - a) / (L + c) = (x - a) / L := by
        rw [div_eq_iff hc'.ne']
        linarith
      rw [e]
      unfold rampInv
      rw [e2, clamp01_self hq0 hq1]
      ring
    · rw [ramp_of_ge hL h1, rampInv_of_ge hc (by linarith)]
      ring

theorem ramp_rampInv {a L c : ℝ} (hL : 0 < L) (hc : -L < c) (y : ℝ) : ramp a L c (rampInv a L c y) = y := by
  have hc' : 0 < L + c := by linarith
  rcases le_total y a with h | h
  · rw [rampInv_of_le hc h, ramp_of_le hL h]
  · rcases le_total y (a + L + c) with h1 | h1
    · have hq0 : 0 ≤ (y - a) / (L + c) := div_nonneg (by linarith) hc'.le
      have hq1 : (y - a) / (L + c) ≤ 1 := by
        rw [div_le_one hc']
        linarith
      have hq : (y - a) / (L + c) * (L + c) = y - a := div_mul_cancel₀ _ hc'.ne'
      have e : rampInv a L c y = y - c * ((y - a) / (L + c)) := by
        unfold rampInv
        rw [clamp01_self hq0 hq1]
      have e2 : (y - c * ((y - a) / (L + c)) - a) / L = (y - a) / (L + c) := by
        rw [div_eq_iff hL.ne']
        linarith
      rw [e]
      unfold ramp
      rw [e2, clamp01_self hq0 hq1]
      ring
    · rw [rampInv_of_ge hc h1, ramp_of_ge hL (by linarith)]
      ring

theorem ramp_eq (a L c x : ℝ) : ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧ ramp a L c x = x + c * k :=
  ⟨_, clamp01_nonneg _, clamp01_le_one _, rfl⟩

theorem rampInv_eq (a L c y : ℝ) : ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧ rampInv a L c y = y - c * k :=
  ⟨_, clamp01_nonneg _, clamp01_le_one _, rfl⟩

theorem continuous_ramp {a L : ℝ} : Continuous fun q : ℝ × ℝ => ramp a L q.1 q.2 :=
  continuous_snd.add (continuous_fst.mul
    (continuous_clamp01.comp ((continuous_snd.sub continuous_const).div_const _)))

/-! ### The localized shift of the line -/

/-- The shift by `c` on `[-1, 1/2]`, the identity off `[-2, 2]` (for `-1/2 ≤ c ≤ 0`). -/
def lam (c x : ℝ) : ℝ := ramp (1 / 2) 1 (-c) (ramp (-2) 1 c x)

/-- Its inverse. -/
def lamInv (c y : ℝ) : ℝ := rampInv (-2) 1 c (rampInv (1 / 2) 1 (-c) y)

theorem lamInv_lam {c : ℝ} (h1 : -(1 / 2) ≤ c) (h2 : c ≤ 0) (x : ℝ) : lamInv c (lam c x) = x := by
  unfold lamInv lam
  rw [rampInv_ramp one_pos (by linarith), rampInv_ramp one_pos (by linarith)]

theorem lam_lamInv {c : ℝ} (h1 : -(1 / 2) ≤ c) (h2 : c ≤ 0) (y : ℝ) : lam c (lamInv c y) = y := by
  unfold lamInv lam
  rw [ramp_rampInv one_pos (by linarith), ramp_rampInv one_pos (by linarith)]

theorem lam_zero (x : ℝ) : lam 0 x = x := by
  unfold lam ramp
  simp

theorem lam_of_le {c x : ℝ} (hx : x ≤ -2) : lam c x = x := by
  unfold lam
  rw [ramp_of_le one_pos hx, ramp_of_le one_pos (by linarith)]

theorem lam_of_ge {c x : ℝ} (hc : -(1 / 2) ≤ c) (hx : 2 ≤ x) : lam c x = x := by
  unfold lam
  rw [ramp_of_ge one_pos (by linarith : (-2 : ℝ) + 1 ≤ x), ramp_of_ge one_pos (by linarith)]
  ring

theorem lam_of_mem {c x : ℝ} (hc : c ≤ 0) (h1 : -1 ≤ x) (h2 : x ≤ 1 / 2) : lam c x = x + c := by
  unfold lam
  rw [ramp_of_ge one_pos (by linarith : (-2 : ℝ) + 1 ≤ x), ramp_of_le one_pos (by linarith)]

theorem lamInv_of_le {c y : ℝ} (h1 : -(1 / 2) ≤ c) (h2 : c ≤ 0) (hy : y ≤ -2) : lamInv c y = y := by
  unfold lamInv
  rw [rampInv_of_le (by linarith) (by linarith : y ≤ 1 / 2), rampInv_of_le (by linarith) hy]

theorem lamInv_of_ge {c y : ℝ} (h1 : -(1 / 2) ≤ c) (h2 : c ≤ 0) (hy : 2 ≤ y) : lamInv c y = y := by
  unfold lamInv
  rw [rampInv_of_ge (by linarith) (by linarith : 1 / 2 + 1 + -c ≤ y), rampInv_of_ge (by linarith) (by linarith)]
  ring

theorem abs_lam_sub_le {c : ℝ} (h1 : -(1 / 2) ≤ c) (h2 : c ≤ 0) (x : ℝ) : |lam c x - x| ≤ 1 / 2 := by
  obtain ⟨k₁, hk1, hk1', e₁⟩ := ramp_eq (-2) 1 c x
  obtain ⟨k₂, hk2, hk2', e₂⟩ := ramp_eq (1 / 2) 1 (-c) (ramp (-2) 1 c x)
  unfold lam
  rw [e₂, e₁, abs_le]
  have hc : (0 : ℝ) ≤ -c := by linarith
  constructor <;>
    nlinarith [mul_nonneg hc hk1, mul_nonneg hc (sub_nonneg.2 hk1'), mul_nonneg hc hk2,
      mul_nonneg hc (sub_nonneg.2 hk2')]

theorem abs_lamInv_sub_le {c : ℝ} (h1 : -(1 / 2) ≤ c) (h2 : c ≤ 0) (y : ℝ) : |lamInv c y - y| ≤ 1 / 2 := by
  obtain ⟨k₁, hk1, hk1', e₁⟩ := rampInv_eq (1 / 2) 1 (-c) y
  obtain ⟨k₂, hk2, hk2', e₂⟩ := rampInv_eq (-2) 1 c (rampInv (1 / 2) 1 (-c) y)
  unfold lamInv
  rw [e₂, e₁, abs_le]
  have hc : (0 : ℝ) ≤ -c := by linarith
  constructor <;>
    nlinarith [mul_nonneg hc hk1, mul_nonneg hc (sub_nonneg.2 hk1'), mul_nonneg hc hk2,
      mul_nonneg hc (sub_nonneg.2 hk2')]

theorem continuous_lam : Continuous fun q : ℝ × ℝ => lam q.1 q.2 := by
  have h1 : Continuous fun q : ℝ × ℝ => ((-q.1, ramp (-2) 1 q.1 q.2) : ℝ × ℝ) :=
    continuous_fst.neg.prodMk continuous_ramp
  exact (continuous_ramp (a := 1 / 2) (L := 1)).comp h1

/-! ### The localized shift of the circle -/

theorem toReal_mem (θ : Real.Angle) : -π < θ.toReal ∧ θ.toReal ≤ π :=
  ⟨Real.Angle.neg_pi_lt_toReal θ, Real.Angle.toReal_le_pi θ⟩

theorem toReal_coe_lam {c : ℝ} (h1 : -(1 / 2) ≤ c) (h2 : c ≤ 0) (θ : Real.Angle) :
    ((lam c θ.toReal : ℝ) : Real.Angle).toReal = lam c θ.toReal := by
  rw [Real.Angle.toReal_coe_eq_self_iff]
  obtain ⟨ha, hb⟩ := toReal_mem θ
  have hπ := three_lt_pi
  rcases le_total θ.toReal (-2) with h | h
  · rw [lam_of_le h]
    exact ⟨ha, hb⟩
  · rcases le_total 2 θ.toReal with h' | h'
    · rw [lam_of_ge h1 h']
      exact ⟨ha, hb⟩
    · have h3 := abs_le.1 (abs_lam_sub_le h1 h2 θ.toReal)
      constructor <;> linarith [h3.1, h3.2]

theorem toReal_coe_lamInv {c : ℝ} (h1 : -(1 / 2) ≤ c) (h2 : c ≤ 0) (θ : Real.Angle) :
    ((lamInv c θ.toReal : ℝ) : Real.Angle).toReal = lamInv c θ.toReal := by
  rw [Real.Angle.toReal_coe_eq_self_iff]
  obtain ⟨ha, hb⟩ := toReal_mem θ
  have hπ := three_lt_pi
  rcases le_total θ.toReal (-2) with h | h
  · rw [lamInv_of_le h1 h2 h]
    exact ⟨ha, hb⟩
  · rcases le_total 2 θ.toReal with h' | h'
    · rw [lamInv_of_ge h1 h2 h']
      exact ⟨ha, hb⟩
    · have h3 := abs_le.1 (abs_lamInv_sub_le h1 h2 θ.toReal)
      constructor <;> linarith [h3.1, h3.2]

/-! ### The twist away from the slice -/

theorem ψLoc_mem (y : ℝ × ℂ) : -(1 / 2) ≤ ψLoc y ∧ ψLoc y ≤ 0 := by
  have h1 := clamp01_nonneg (32 * y.1)
  have h2 := clamp01_le_one (32 * y.1)
  have h3 := taper_nonneg y.1
  have h4 := taper_le_one y.1
  have h5 := taper_nonneg ‖y.2‖
  have h6 := taper_le_one ‖y.2‖
  have h7 : 0 ≤ clamp01 (32 * y.1) * (taper y.1 * taper ‖y.2‖) := mul_nonneg h1 (mul_nonneg h3 h5)
  have h8 : clamp01 (32 * y.1) * (taper y.1 * taper ‖y.2‖) ≤ 1 := by
    calc clamp01 (32 * y.1) * (taper y.1 * taper ‖y.2‖) ≤ 1 * (1 * 1) :=
          mul_le_mul h2 (mul_le_mul h4 h6 h5 zero_le_one) (mul_nonneg h3 h5) zero_le_one
      _ = 1 := by ring
  unfold ψLoc
  constructor <;> linarith

/-- The twist: on the real lift of the angle, `lam (ψLoc (y₁, w))`. -/
def twistFun (p : Ambient) : Ambient := (((lam (ψLoc p.2) p.1.toReal : ℝ) : Real.Angle), p.2)

/-- Its inverse. -/
def twistInv (p : Ambient) : Ambient := (((lamInv (ψLoc p.2) p.1.toReal : ℝ) : Real.Angle), p.2)

theorem twistInv_twistFun (p : Ambient) : twistInv (twistFun p) = p := by
  obtain ⟨h1, h2⟩ := ψLoc_mem p.2
  show (((lamInv (ψLoc p.2) ((lam (ψLoc p.2) p.1.toReal : ℝ) : Real.Angle).toReal : ℝ) : Real.Angle), p.2) = p
  rw [toReal_coe_lam h1 h2, lamInv_lam h1 h2, Real.Angle.coe_toReal]

theorem twistFun_twistInv (p : Ambient) : twistFun (twistInv p) = p := by
  obtain ⟨h1, h2⟩ := ψLoc_mem p.2
  show (((lam (ψLoc p.2) ((lamInv (ψLoc p.2) p.1.toReal : ℝ) : Real.Angle).toReal : ℝ) : Real.Angle), p.2) = p
  rw [toReal_coe_lamInv h1 h2, lam_lamInv h1 h2, Real.Angle.coe_toReal]

theorem twistFun_of_far {p : Ambient} (h : 2 ≤ ‖p.1‖) : twistFun p = p := by
  obtain ⟨h1, -⟩ := ψLoc_mem p.2
  rw [norm_angle_eq_abs_toReal] at h
  have e : lam (ψLoc p.2) p.1.toReal = p.1.toReal := by
    rcases le_abs.1 h with h' | h'
    · exact lam_of_ge h1 h'
    · exact lam_of_le (by linarith)
  show (((lam (ψLoc p.2) p.1.toReal : ℝ) : Real.Angle), p.2) = p
  rw [e, Real.Angle.coe_toReal]

theorem twistInv_of_far {p : Ambient} (h : 2 ≤ ‖p.1‖) : twistInv p = p := by
  obtain ⟨h1, h2⟩ := ψLoc_mem p.2
  rw [norm_angle_eq_abs_toReal] at h
  have e : lamInv (ψLoc p.2) p.1.toReal = p.1.toReal := by
    rcases le_abs.1 h with h' | h'
    · exact lamInv_of_ge h1 h2 h'
    · exact lamInv_of_le h1 h2 (by linarith)
  show (((lamInv (ψLoc p.2) p.1.toReal : ℝ) : Real.Angle), p.2) = p
  rw [e, Real.Angle.coe_toReal]

theorem far_mem_nhds {p : Ambient} (hp : p.1 = π) : {q : Ambient | 2 < ‖q.1‖} ∈ 𝓝 p := by
  refine (continuous_fst.norm.continuousAt).preimage_mem_nhds (Ioi_mem_nhds ?_)
  show (2 : ℝ) < ‖p.1‖
  rw [hp, norm_angle_eq_abs_toReal, Real.Angle.toReal_pi, abs_of_pos Real.pi_pos]
  linarith [three_lt_pi]

theorem continuous_twistFun : Continuous twistFun := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.1 = π
  · have hev : twistFun =ᶠ[𝓝 p] id := by
      filter_upwards [far_mem_nhds hp] with q hq
      exact twistFun_of_far (le_of_lt hq)
    exact continuousAt_id.congr hev.symm
  · have h1 : ContinuousAt (fun q : Ambient => ((ψLoc q.2, q.1.toReal) : ℝ × ℝ)) p :=
      (continuous_ψLoc.comp continuous_snd).continuousAt.prodMk
        (ContinuousAt.comp (f := fun q : Ambient => q.1) (continuousAt_toReal hp) continuous_fst.continuousAt)
    have h2 : ContinuousAt (fun q : Ambient => lam (ψLoc q.2) q.1.toReal) p :=
      ContinuousAt.comp (g := fun z : ℝ × ℝ => lam z.1 z.2) continuous_lam.continuousAt h1
    exact (ContinuousAt.comp (g := fun x : ℝ => (x : Real.Angle)) Real.Angle.continuous_coe.continuousAt h2).prodMk
      continuous_snd.continuousAt

theorem continuous_lamInv_ψ : Continuous fun z : ℝ × (ℝ × ℂ) => lamInv (ψLoc z.2) z.1 := by
  have hψ : Continuous fun z : ℝ × (ℝ × ℂ) => ψLoc z.2 := continuous_ψLoc.comp continuous_snd
  have hu : Continuous fun z : ℝ × (ℝ × ℂ) =>
      z.1 - -ψLoc z.2 * clamp01 ((z.1 - 1 / 2) / (1 + -ψLoc z.2)) :=
    continuous_fst.sub (hψ.neg.mul (continuous_clamp01.comp
      ((continuous_fst.sub continuous_const).div (continuous_const.add hψ.neg)
        (fun z => ne_of_gt (by have := (ψLoc_mem z.2).2; linarith)))))
  exact hu.sub (hψ.mul (continuous_clamp01.comp
    ((hu.sub continuous_const).div (continuous_const.add hψ)
      (fun z => ne_of_gt (by have := (ψLoc_mem z.2).1; linarith)))))

theorem continuous_twistInv : Continuous twistInv := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.1 = π
  · have hev : twistInv =ᶠ[𝓝 p] id := by
      filter_upwards [far_mem_nhds hp] with q hq
      exact twistInv_of_far (le_of_lt hq)
    exact continuousAt_id.congr hev.symm
  · have h1 : ContinuousAt (fun q : Ambient => ((q.1.toReal, q.2) : ℝ × (ℝ × ℂ))) p :=
      (ContinuousAt.comp (f := fun q : Ambient => q.1) (continuousAt_toReal hp)
        continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
    have h2 : ContinuousAt (fun q : Ambient => lamInv (ψLoc q.2) q.1.toReal) p :=
      ContinuousAt.comp (g := fun z : ℝ × (ℝ × ℂ) => lamInv (ψLoc z.2) z.1) continuous_lamInv_ψ.continuousAt h1
    exact (ContinuousAt.comp (g := fun x : ℝ => (x : Real.Angle)) Real.Angle.continuous_coe.continuousAt h2).prodMk
      continuous_snd.continuousAt

/-- **The twist away from the slice.** -/
def sliceTwist : Ambient ≃ₜ Ambient where
  toFun := twistFun
  invFun := twistInv
  left_inv := twistInv_twistFun
  right_inv := twistFun_twistInv
  continuous_toFun := continuous_twistFun
  continuous_invFun := continuous_twistInv

theorem sliceTwist_apply (p : Ambient) :
    sliceTwist p = (((lam (ψLoc p.2) p.1.toReal : ℝ) : Real.Angle), p.2) := rfl

theorem sliceTwist_snd (p : Ambient) : (sliceTwist p).2 = p.2 := rfl

theorem sliceTwist_of_slice {p : Ambient} (hp : p ∈ slice) : sliceTwist p = p := by
  refine twistFun_of_far ?_
  have hp' : p.1 = locθ₀ := hp
  rw [hp', norm_angle_eq_abs_toReal, locθ₀_toReal, abs_of_pos (by linarith [three_lt_pi])]
  linarith [three_lt_pi]

theorem sliceTwist_of_ψ_eq_zero {p : Ambient} (h : ψLoc p.2 = 0) : sliceTwist p = p := by
  rw [sliceTwist_apply, h, lam_zero, Real.Angle.coe_toReal]

theorem ψLoc_eq_zero_of_notMem {p : Ambient} (hp : p ∉ solidTorus (7 / 8)) : ψLoc p.2 = 0 := by
  have h : 7 / 8 < ‖p.2‖ := lt_of_not_ge hp
  rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs] at h
  unfold ψLoc
  rcases h with h | h
  · rw [taper_of_le_abs h.le]
    ring
  · rw [taper_of_le_abs (show 7 / 8 ≤ |‖p.2.2‖| by rw [abs_norm]; exact h.le)]
    ring

/-- On the lifted child the twist is the October twist. -/
theorem sliceTwist_localLift {p : Ambient} (hp : p ∈ localTube) :
    sliceTwist (localLift p) = localTwist (localLift p) := by
  have hq1 : (localLift p).1 = p.1 := rfl
  have hlev : (localLift p).2.1 = tap (1 / 16 * localBump.b (p.1, p.2.2)) p.2.1 := rfl
  by_cases hβ : βLoc p.1.toReal p.2.2 = 0
  · have hb : localBump.b (p.1, p.2.2) = 0 := by
      show taper ‖p.2.2‖ * βLoc p.1.toReal p.2.2 = 0
      rw [hβ, mul_zero]
    have hψ : ψLoc (localLift p).2 = 0 := by
      unfold ψLoc
      rw [hlev, hb, mul_zero, tap_zero, clamp01_of_nonpos (by linarith [hp.2.2])]
      ring
    rw [sliceTwist_of_ψ_eq_zero hψ]
    exact (circleShear_apply_of_eq_zero _ _ hψ).symm
  · have hu : |p.1.toReal| < 1 / 2 := by
      by_contra hcon
      exact hβ (βLoc_eq_zero _ (not_lt.1 hcon))
    rw [abs_lt] at hu
    obtain ⟨-, h2⟩ := ψLoc_mem (localLift p).2
    show (((lam (ψLoc (localLift p).2) (localLift p).1.toReal : ℝ) : Real.Angle), (localLift p).2) =
      ((localLift p).1 + ((ψLoc (localLift p).2 : ℝ) : Real.Angle), (localLift p).2)
    rw [hq1, lam_of_mem h2 (by linarith [hu.1]) (by linarith [hu.2]), Real.Angle.coe_add, Real.Angle.coe_toReal]

/-! ### The angular contraction -/

/-- The contraction factor: `1/2` on the fibres of `solidTorus (7/8)`, `1` off the fibres of `solidTorus 1`. -/
def facL (y : ℝ × ℂ) : ℝ := 1 - 1 / 2 * cut (7 / 8) 1 ‖y‖

theorem continuous_facL : Continuous facL :=
  continuous_const.sub (continuous_const.mul ((continuous_cut _ _).comp continuous_norm))

theorem facL_mem (y : ℝ × ℂ) : 1 / 2 ≤ facL y ∧ facL y ≤ 1 := by
  have h1 := cut_nonneg (7 / 8) 1 ‖y‖
  have h2 := cut_le_one (7 / 8) 1 ‖y‖
  unfold facL
  constructor <;> linarith

theorem facL_of_le {y : ℝ × ℂ} (h : ‖y‖ ≤ 7 / 8) : facL y = 1 / 2 := by
  unfold facL
  rw [cut_of_abs_le (by norm_num) (by rw [abs_norm]; exact h)]
  norm_num

theorem facL_of_ge {y : ℝ × ℂ} (h : 1 ≤ ‖y‖) : facL y = 1 := by
  unfold facL
  rw [cut_of_le_abs (by norm_num) (by rw [abs_norm]; exact h)]
  norm_num

/-- The factor read from the unused fibre coordinate. -/
def ell (w : ℂ) : ℝ := max (1 / 2) (min 1 w.re)

theorem continuous_ell : Continuous ell := continuous_const.max (continuous_const.min Complex.continuous_re)

theorem half_le_ell (w : ℂ) : 1 / 2 ≤ ell w := le_max_left _ _

theorem ell_le_one (w : ℂ) : ell w ≤ 1 := max_le (by norm_num) (min_le_left _ _)

theorem ell_ofReal {c : ℝ} (h1 : 1 / 2 ≤ c) (h2 : c ≤ 1) : ell (c : ℂ) = c := by
  unfold ell
  rw [Complex.ofReal_re, min_eq_right h2, max_eq_right h1]

/-- The October circle contraction towards `(locθ₀, 0)` with the factor `ell`. -/
def CC : Ambient ≃ₜ Ambient :=
  circleContraction locθ₀ 0 ell locR₁_pos locR₁_lt_pi (by norm_num : (0 : ℝ) < 1) continuous_ell
    (by norm_num : (0 : ℝ) < 1 / 2) half_le_ell ell_le_one

theorem CC_snd_snd (p : Ambient) : (CC p).2.2 = p.2.2 := rfl

theorem CC_level_sub (p : Ambient) : (CC p).2.1 - 0 = cFactor locθ₀ 0 locR₁ 1 ell p * (p.2.1 - 0) :=
  snd_fst_circleContraction_sub locθ₀ 0 ell locR₁_pos locR₁_lt_pi (by norm_num : (0 : ℝ) < 1) continuous_ell
    (by norm_num : (0 : ℝ) < 1 / 2) half_le_ell ell_le_one p

theorem CC_eq (θ : Real.Angle) (c : ℂ) : CC (θ, ((0 : ℝ), c)) = ((CC (θ, ((0 : ℝ), c))).1, ((0 : ℝ), c)) := by
  have h := CC_level_sub (θ, ((0 : ℝ), c))
  have h' : (CC (θ, ((0 : ℝ), c))).2.1 = 0 := by
    have h2 : (CC (θ, ((0 : ℝ), c))).2.1 - 0 = cFactor locθ₀ 0 locR₁ 1 ell (θ, ((0 : ℝ), c)) * ((0 : ℝ) - 0) := h
    linarith
  exact Prod.ext rfl (Prod.ext h' rfl)

theorem CC_symm_eq (θ : Real.Angle) (c : ℂ) :
    CC.symm (θ, ((0 : ℝ), c)) = ((CC.symm (θ, ((0 : ℝ), c))).1, ((0 : ℝ), c)) := by
  set q := CC.symm (θ, ((0 : ℝ), c)) with hq
  have hCq : CC q = (θ, ((0 : ℝ), c)) := CC.apply_symm_apply _
  have hw : q.2.2 = c := by
    have h := CC_snd_snd q
    rw [hCq] at h
    exact h.symm
  have hF : 0 < cFactor locθ₀ 0 locR₁ 1 ell q :=
    cFactor_pos locθ₀ 0 ell (by norm_num : (0 : ℝ) < 1 / 2) half_le_ell q
  have hl : q.2.1 = 0 := by
    have h := CC_level_sub q
    rw [hCq] at h
    have h2 : (0 : ℝ) - 0 = cFactor locθ₀ 0 locR₁ 1 ell q * (q.2.1 - 0) := h
    rw [sub_zero, sub_zero] at h2
    rcases mul_eq_zero.1 h2.symm with h3 | h3
    · exact absurd h3 hF.ne'
    · exact h3
  exact Prod.ext rfl (Prod.ext hl hw)

/-- The angular contraction: only the angle changes. -/
def angFun (p : Ambient) : Ambient := ((CC (p.1, ((0 : ℝ), ((facL p.2 : ℝ) : ℂ)))).1, p.2)

/-- Its inverse. -/
def angInv (p : Ambient) : Ambient := ((CC.symm (p.1, ((0 : ℝ), ((facL p.2 : ℝ) : ℂ)))).1, p.2)

theorem angInv_angFun (p : Ambient) : angInv (angFun p) = p := by
  show ((CC.symm ((CC (p.1, ((0 : ℝ), ((facL p.2 : ℝ) : ℂ)))).1, ((0 : ℝ), ((facL p.2 : ℝ) : ℂ)))).1, p.2) = p
  rw [← CC_eq, CC.symm_apply_apply]

theorem angFun_angInv (p : Ambient) : angFun (angInv p) = p := by
  show ((CC ((CC.symm (p.1, ((0 : ℝ), ((facL p.2 : ℝ) : ℂ)))).1, ((0 : ℝ), ((facL p.2 : ℝ) : ℂ)))).1, p.2) = p
  rw [← CC_symm_eq, CC.apply_symm_apply]

theorem continuous_embed : Continuous fun p : Ambient => ((p.1, ((0 : ℝ), ((facL p.2 : ℝ) : ℂ))) : Ambient) :=
  continuous_fst.prodMk (continuous_const.prodMk (Complex.continuous_ofReal.comp (continuous_facL.comp continuous_snd)))

/-- **The angular contraction towards the slice.** -/
def angC : Ambient ≃ₜ Ambient where
  toFun := angFun
  invFun := angInv
  left_inv := angInv_angFun
  right_inv := angFun_angInv
  continuous_toFun := (continuous_fst.comp (CC.continuous.comp continuous_embed)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.comp (CC.symm.continuous.comp continuous_embed)).prodMk continuous_snd

theorem angC_apply (p : Ambient) : angC p = ((CC (p.1, ((0 : ℝ), ((facL p.2 : ℝ) : ℂ)))).1, p.2) := rfl

theorem angC_snd (p : Ambient) : (angC p).2 = p.2 := rfl

theorem angC_of_slice {p : Ambient} (hp : p ∈ slice) : angC p = p := by
  have hp' : p.1 = locθ₀ := hp
  have h : CC (p.1, ((0 : ℝ), ((facL p.2 : ℝ) : ℂ))) = (p.1, ((0 : ℝ), ((facL p.2 : ℝ) : ℂ))) :=
    circleContraction_apply_of_mem_plane locθ₀ 0 ell locR₁_pos locR₁_lt_pi (by norm_num : (0 : ℝ) < 1)
      continuous_ell (by norm_num : (0 : ℝ) < 1 / 2) half_le_ell ell_le_one hp' rfl
  rw [angC_apply, h]

theorem angC_of_far {p : Ambient} (hp : 1 ≤ ‖p.2‖) : angC p = p := by
  have hl : ell (((facL p.2 : ℝ) : ℂ)) = 1 := by
    rw [facL_of_ge hp]
    exact ell_ofReal (by norm_num) le_rfl
  have h : CC (p.1, ((0 : ℝ), ((facL p.2 : ℝ) : ℂ))) = (p.1, ((0 : ℝ), ((facL p.2 : ℝ) : ℂ))) :=
    circleContraction_apply_of_eq_one locθ₀ 0 ell locR₁_pos locR₁_lt_pi (by norm_num : (0 : ℝ) < 1)
      continuous_ell (by norm_num : (0 : ℝ) < 1 / 2) half_le_ell ell_le_one hl
  rw [angC_apply, h]

/-- The normalized angular distance from the slice. -/
def aN (p : Ambient) : ℝ := ‖p.1 - locθ₀‖ / locR₁

theorem aN_nonneg (p : Ambient) : 0 ≤ aN p := div_nonneg (norm_nonneg _) locR₁_pos.le

theorem cNorm_embed (θ : Real.Angle) (c : ℂ) :
    cNorm locθ₀ 0 locR₁ 1 (θ, ((0 : ℝ), c)) = ‖θ - locθ₀‖ / locR₁ := by
  show max (‖θ - locθ₀‖ / locR₁) (|(0 : ℝ) - 0| / 1) = ‖θ - locθ₀‖ / locR₁
  rw [sub_self, abs_zero, zero_div]
  exact max_eq_left (div_nonneg (norm_nonneg _) locR₁_pos.le)

theorem aN_angC {p : Ambient} (hp : ‖p.2‖ ≤ 7 / 8) : aN (angC p) = profile (1 / 2) (aN p) := by
  have h := cNorm_circleContraction locθ₀ 0 ell locR₁_pos locR₁_lt_pi (by norm_num : (0 : ℝ) < 1)
    continuous_ell (by norm_num : (0 : ℝ) < 1 / 2) half_le_ell ell_le_one (p.1, ((0 : ℝ), ((facL p.2 : ℝ) : ℂ)))
  have h' : cNorm locθ₀ 0 locR₁ 1 (CC (p.1, ((0 : ℝ), ((facL p.2 : ℝ) : ℂ)))) =
      profile (ell (((facL p.2 : ℝ) : ℂ))) (cNorm locθ₀ 0 locR₁ 1 (p.1, ((0 : ℝ), ((facL p.2 : ℝ) : ℂ)))) := h
  have hl : ell (((facL p.2 : ℝ) : ℂ)) = 1 / 2 := by
    rw [facL_of_le hp]
    exact ell_ofReal le_rfl (by norm_num)
  rw [CC_eq, cNorm_embed, cNorm_embed, hl] at h'
  exact h'

/-- The iterated angular contraction. -/
def angCIter (m : ℕ) : Ambient ≃ₜ Ambient := Nat.rec (Homeomorph.refl Ambient) (fun _ h => h.trans angC) m

theorem angCIter_succ_apply (m : ℕ) (p : Ambient) : angCIter (m + 1) p = angC (angCIter m p) := rfl

theorem angCIter_snd (m : ℕ) (p : Ambient) : (angCIter m p).2 = p.2 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [angCIter_succ_apply, angC_snd, ih]

theorem angCIter_of_slice (m : ℕ) {p : Ambient} (hp : p ∈ slice) : angCIter m p = p := by
  induction m with
  | zero => rfl
  | succ m ih => rw [angCIter_succ_apply, ih, angC_of_slice hp]

theorem angCIter_of_far (m : ℕ) {p : Ambient} (hp : 1 ≤ ‖p.2‖) : angCIter m p = p := by
  induction m with
  | zero => rfl
  | succ m ih => rw [angCIter_succ_apply, ih, angC_of_far hp]

theorem aN_angCIter (m : ℕ) {p : Ambient} (hp : ‖p.2‖ ≤ 7 / 8) :
    aN (angCIter m p) = (profile (1 / 2))^[m] (aN p) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [angCIter_succ_apply, aN_angC (by rw [angCIter_snd]; exact hp), ih, Function.iterate_succ_apply']

/-! ### The model move -/

theorem localLift_of_slice {p : Ambient} (hp : p ∈ slice) : localLift p = p := by
  have hp' : p.1 = locθ₀ := hp
  unfold localLift
  refine levelLift_apply_of_eq_zero localBump _ _ ?_
  show taper ‖p.2.2‖ * βLoc p.1.toReal p.2.2 = 0
  rw [hp', locθ₀_toReal,
    βLoc_eq_zero _ (by rw [abs_of_pos (by linarith [Real.two_le_pi])]; linarith [Real.two_le_pi]), mul_zero]

/-- **Slice-fixing local unclasping.** -/
theorem sliceMove_holds : sliceMoveTarget := by
  intro s hs
  obtain ⟨m, hm⟩ := exists_iterate_profile_le_half (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    locR₀_lt_one
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < s / 4) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨(localLift.trans sliceTwist).trans (angCIter (j + m)), ?_, ?_, ?_, ?_⟩
  · intro p hp
    show angCIter (j + m) (sliceTwist (localLift p)) = p
    rw [localLift_of_slice hp, sliceTwist_of_slice hp, angCIter_of_slice _ hp]
  · intro p hp
    have hp' : p ∉ solidTorus (7 / 8) := fun h => hp (solidTorus_mono (by norm_num) h)
    have hlp : localLift p = p := levelLift_apply_of_notMem localBump _ _ hp'
    have hfar : 1 ≤ ‖p.2‖ := le_of_lt (lt_of_not_ge hp)
    show angCIter (j + m) (sliceTwist (localLift p)) = p
    rw [hlp, sliceTwist_of_ψ_eq_zero (ψLoc_eq_zero_of_notMem hp'), angCIter_of_far _ hfar]
  · intro p hp
    show ‖(angCIter (j + m) (sliceTwist (localLift p))).2‖ ≤ 1
    rw [angCIter_snd, sliceTwist_snd]
    exact levelLift_mem_solidTorus localBump _ _ (by norm_num) hp
  · intro p hp
    have hbox := boxNorm_localTwist_localLift_le hp
    rw [← sliceTwist_localLift hp] at hbox
    set q := sliceTwist (localLift p) with hq
    have hR₀ := locR₀_lt_one
    have h1 : aN q ≤ locR₀ := (le_max_left _ _).trans hbox
    have h2 : ‖q.2‖ ≤ 7 / 8 := by
      have h3 : ‖q.2‖ / locR₂ ≤ locR₀ := (le_max_right _ _).trans hbox
      have h4 : ‖q.2‖ / locR₂ ≤ 1 := h3.trans hR₀.le
      rw [div_le_one locR₂_pos] at h4
      unfold locR₂ at h4
      exact h4
    show ‖(angCIter (j + m) q).1 - locθ₀‖ ≤ s
    have h5 : aN (angCIter (j + m) q) ≤ (1 / 2) ^ j * (1 / 2) := by
      rw [aN_angCIter _ h2, Function.iterate_add_apply]
      have hhalf : (profile (1 / 2))^[m] (aN q) ≤ 1 / 2 := hm _ (aN_nonneg q) h1
      have h0 : 0 ≤ (profile (1 / 2))^[m] (aN q) := iterate_profile_nonneg (by norm_num) (aN_nonneg q) m
      calc (profile (1 / 2))^[j] ((profile (1 / 2))^[m] (aN q))
          ≤ (1 / 2) ^ j * (profile (1 / 2))^[m] (aN q) :=
            iterate_profile_le_pow' (by norm_num) (by norm_num) h0 hhalf j
        _ ≤ (1 / 2) ^ j * (1 / 2) := mul_le_mul_of_nonneg_left hhalf (by positivity)
    have h6 : ‖(angCIter (j + m) q).1 - locθ₀‖ = locR₁ * aN (angCIter (j + m) q) := by
      unfold aN
      rw [mul_div_cancel₀ _ locR₁_pos.ne']
    have hR : locR₁ ≤ 4 := by
      unfold locR₁
      linarith [Real.pi_le_four]
    rw [h6]
    calc locR₁ * aN (angCIter (j + m) q) ≤ 4 * ((1 / 2) ^ j * (1 / 2)) :=
          mul_le_mul hR h5 (aN_nonneg _) (by norm_num)
      _ = 2 * (1 / 2) ^ j := by ring
      _ ≤ s := by linarith

/-! ### The stage criterion -/

/-- **The stage criterion with a fixed slice.** -/
theorem sliceStages_holds : sliceStagesTarget := by
  intro X _ T A hnest n φ hsrc hsub hdisj hA hcomp hthin i ε hε
  obtain ⟨K, hK⟩ := hthin (ε / 3) (by positivity)
  set k := max i K with hkdef
  have hki : i ≤ k := le_max_left _ _
  have hkK : K ≤ k := le_max_right _ _
  have hTk : T k ⊆ T i := antitone_nat_of_succ_le hnest hki
  have hunif : ∀ m, ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ solidTorus 1, ∀ q ∈ solidTorus 1,
      dist p q < δ → dist (φ k m p) (φ k m q) < ε / 3 := by
    intro m
    have hc : ContinuousOn (φ k m) (solidTorus 1) := (φ k m).continuousOn.mono (hsrc k m)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_solidTorus 1).uniformContinuousOn_of_continuous hc) (ε / 3) (by positivity)
    exact ⟨δ, hδ, hδ'⟩
  choose δ hδpos hδ using hunif
  obtain ⟨d, hd, hdle⟩ := exists_pos_forall_le_fin δ hδpos
  obtain ⟨g, hgs, hgT, hgtor, hgnear⟩ := sliceMove_holds (d / 2) (half_pos hd)
  have hmove : ∀ m, ∃ H : X ≃ₜ X, (∀ z ∈ (φ k m).source, H (φ k m z) = φ k m (g z)) ∧
      ∀ x, x ∉ φ k m '' solidTorus 1 → H x = x := fun m =>
    (φ k m).exists_transport' g (isCompact_solidTorus _) (hsrc k m) (fun z hz => hgT z hz)
      (fun z hz => hgtor z hz)
  choose H hH using hmove
  have hmaps : ∀ m, ∀ x ∈ φ k m '' solidTorus 1, H m x ∈ φ k m '' solidTorus 1 := by
    rintro m x ⟨z, hz, rfl⟩
    rw [(hH m).1 z (hsrc k m hz)]
    exact ⟨_, hgtor z hz, rfl⟩
  obtain ⟨G, hG₁, hG₂⟩ := exists_homeomorph_of_pairwise_disjoint_supports (fun m => φ k m '' solidTorus 1) H
    (hdisj k) hmaps (fun m x hx => (hH m).2 x hx)
  refine ⟨k + 1, G, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases htor : ∃ m, x ∈ φ k m '' solidTorus 1
    · obtain ⟨m, z, hz2, rfl⟩ := htor
      have hzs : z ∈ slice := hA k m z hz2 hx
      rw [hG₁ m _ ⟨z, hz2, rfl⟩, (hH m).1 z (hsrc k m hz2), hgs z hzs]
    · have htor' : ∀ m, x ∉ φ k m '' solidTorus 1 := fun m hm => htor ⟨m, hm⟩
      exact hG₂ x htor'
  · intro x hx
    exact hG₂ x fun m hm => hx (hTk (hsub k m hm))
  · intro x hx
    by_cases htor : ∃ m, x ∈ φ k m '' solidTorus 1
    · obtain ⟨m, hm⟩ := htor
      rw [hG₁ m x hm]
      have hconn : IsConnected (φ k m '' solidTorus 1) :=
        (isConnected_solidTorus (by norm_num)).image _ ((φ k m).continuousOn.mono (hsrc k m))
      exact hconn.isPreconnected.subset_connectedComponentIn hm ((hsub k m).trans hTk) (hmaps m x hm)
    · have htor' : ∀ m, x ∉ φ k m '' solidTorus 1 := fun m hm => htor ⟨m, hm⟩
      rw [hG₂ x htor']
      exact mem_connectedComponentIn hx
  · intro x hx x' hx'
    obtain ⟨m, hm⟩ := hcomp k x hx
    have key : ∀ y ∈ connectedComponentIn (T (k + 1)) x,
        ∃ q ∈ slice ∩ solidTorus 1, dist (G y) (φ k m q) < ε / 3 := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := hm hy
      have hz2 : z ∈ solidTorus 1 := localTube_subset hz
      rw [hG₁ m _ ⟨z, hz2, rfl⟩, (hH m).1 z (hsrc k m hz2)]
      have hg1 : g z ∈ solidTorus 1 := hgtor z hz2
      have hg2 := hgnear z hz
      have hq1 : ((locθ₀, (g z).2) : Ambient) ∈ solidTorus 1 := hg1
      refine ⟨(locθ₀, (g z).2), ⟨rfl, hq1⟩, hδ m (g z) hg1 _ hq1 ?_⟩
      have hdist : dist (g z) ((locθ₀, (g z).2) : Ambient) ≤ d / 2 := by
        rw [Prod.dist_eq, dist_self, dist_eq_norm]
        exact max_le hg2 (by positivity)
      calc dist (g z) ((locθ₀, (g z).2) : Ambient) ≤ d / 2 := hdist
        _ < d := half_lt_self hd
        _ ≤ δ m := hdle m
    obtain ⟨q, hq, h1⟩ := key x (mem_connectedComponentIn hx)
    obtain ⟨q', hq', h2⟩ := key x' hx'
    have h3 := hK k hkK m q hq q' hq'
    calc dist (G x) (G x') ≤ dist (G x) (φ k m q) + dist (φ k m q) (φ k m q') + dist (φ k m q') (G x') :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [dist_comm (φ k m q') (G x')]
          linarith
      _ = ε := by ring

end Poincare4D.SliceUnclasp
