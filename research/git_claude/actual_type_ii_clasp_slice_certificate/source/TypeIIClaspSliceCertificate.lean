import TypeIIClaspSliceCertificateTarget
import TypeIISecondPortFirst

/-!
# Lead diagnostic certificate: proof

* The angle chain is `Real.Angle.angle_eq_iff_two_pi_dvd_sub` with the integer witnesses `2, 1, 1`.
* The clasp angle `α₄ = −7π/128 + 225/1024` is represented on arc I at the parameters `s₀` and `s₀ + π/2`
  (`ΘI = α₄` and `α₄ + 2π`, both inside `(θB, 2π + θA)`), and on arc III at `s₂` and `s₂ − π/2`.
* The four parameters differ by positive amounts below `2π`, so they are four different angles, and `tubeChart` is
  injective on its source, which contains the normal disk of radius `2`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIClaspCertificate

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT sW1 sW2 sW3 sW4 ΘI ΘIII tubeChart_arcI_fst
  tubeChart_arcIII_fst mem_tubeChart_source wtR pi_gt' pi_lt')
open Poincare4D.ActualTypeIIRamifiedHatch (hatchAlpha sigmaOf)
open Poincare4D.ActualTypeIISecondPort (secondInputAngle angle_secondInput)

/-- Two reals whose difference is positive and below `2π` are different angles. -/
theorem coe_ne_of_lt {a b : ℝ} (h1 : a < b) (h2 : b - a < 2 * π) : ((a : ℝ) : Real.Angle) ≠ ((b : ℝ) : Real.Angle) := by
  intro h
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  have hπ : 0 < π := Real.pi_pos
  rcases le_or_gt 0 k with hk0 | hk0
  · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) hk'
    linarith
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
    have := mul_le_mul_of_nonneg_left hk' (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith

/-- The four meridian parameters of the clasp slice, in increasing order. -/
def p0 : ℝ := (α₄ + 3 * π - 3 / 4) / 4
def p1 : ℝ := (α₄ + 3 * π - 3 / 4) / 4 + π / 2
def p2 : ℝ := (9 * π - 3 / 4 - α₄) / 4 - π / 2
def p3 : ℝ := (9 * π - 3 / 4 - α₄) / 4

def sPar : Fin 4 → ℝ := ![p0, p1, p2, p3]

theorem sPar_zero : sPar 0 = p0 := rfl
theorem sPar_one : sPar 1 = p1 := rfl
theorem sPar_two : sPar 2 = p2 := rfl
theorem sPar_three : sPar 3 = p3 := rfl

theorem p_strict : p0 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧ p3 - p0 < 2 * π := by
  have hπ := pi_gt'
  have hπ4 := pi_lt'
  unfold p0 p1 p2 p3 α₄
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem sPar_strictMono : StrictMono sPar := by
  obtain ⟨h01, h12, h23, -⟩ := p_strict
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · show sPar 0 < sPar 1
    rw [sPar_zero, sPar_one]; exact h01
  · show sPar 1 < sPar 2
    rw [sPar_one, sPar_two]; exact h12
  · show sPar 2 < sPar 3
    rw [sPar_two, sPar_three]; exact h23

theorem sPar_ne {i j : Fin 4} (hij : i ≠ j) : ((sPar i : ℝ) : Real.Angle) ≠ ((sPar j : ℝ) : Real.Angle) := by
  obtain ⟨-, -, -, h30⟩ := p_strict
  have hspan : ∀ {a b : Fin 4}, a < b → sPar a < sPar b ∧ sPar b - sPar a < 2 * π := by
    intro a b hab
    have h0 : sPar 0 ≤ sPar a := sPar_strictMono.monotone (Fin.zero_le a)
    have h3 : sPar b ≤ sPar 3 := sPar_strictMono.monotone (Fin.le_last b)
    rw [sPar_zero] at h0
    rw [sPar_three] at h3
    exact ⟨sPar_strictMono hab, by linarith⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact coe_ne_of_lt (hspan h).1 (hspan h).2
  · exact (coe_ne_of_lt (hspan h).1 (hspan h).2).symm

/-- Each of the four meridian disks lies in the slice at `α₄`. -/
theorem sPar_angle (i : Fin 4) (ζ : ℂ) :
    (tubeChart (((sPar i : ℝ) : Real.Angle), ζ)).1 = ((α₄ : ℝ) : Real.Angle) := by
  have hπ := pi_gt'
  have hπ4 := pi_lt'
  fin_cases i
  · have h1 : sW4 < p0 := by unfold p0 α₄ sW4; linarith
    have h2 : p0 < sW1 := by unfold p0 α₄ sW1; linarith
    show (tubeChart (((sPar 0 : ℝ) : Real.Angle), ζ)).1 = _
    rw [sPar_zero, tubeChart_arcI_fst h1 h2, show ΘI p0 = α₄ by unfold ΘI p0; ring]
  · have h1 : sW4 < p1 := by unfold p1 α₄ sW4; linarith
    have h2 : p1 < sW1 := by unfold p1 α₄ sW1; linarith
    show (tubeChart (((sPar 1 : ℝ) : Real.Angle), ζ)).1 = _
    rw [sPar_one, tubeChart_arcI_fst h1 h2, show ΘI p1 = α₄ + 2 * π by unfold ΘI p1; ring, Real.Angle.coe_add,
      Real.Angle.coe_two_pi, add_zero]
  · have h1 : sW2 < p2 := by unfold p2 α₄ sW2; linarith
    have h2 : p2 < sW3 := by unfold p2 α₄ sW3; linarith
    show (tubeChart (((sPar 2 : ℝ) : Real.Angle), ζ)).1 = _
    rw [sPar_two, tubeChart_arcIII_fst h1 h2, show ΘIII p2 = α₄ + 2 * π by unfold ΘIII p2; ring, Real.Angle.coe_add,
      Real.Angle.coe_two_pi, add_zero]
  · have h1 : sW2 < p3 := by unfold p3 α₄ sW2; linarith
    have h2 : p3 < sW3 := by unfold p3 α₄ sW3; linarith
    show (tubeChart (((sPar 3 : ℝ) : Real.Angle), ζ)).1 = _
    rw [sPar_three, tubeChart_arcIII_fst h1 h2, show ΘIII p3 = α₄ by unfold ΘIII p3; ring]

/-- **The clasp-sector slice certificate.** -/
theorem claspSliceCertificate_holds : claspSliceCertificateTarget := by
  have hπ := Poincare4D.ActualTypeIIRamifiedHatch.pi_gt_three''
  have hπ4 := pi_lt'
  have hπ0 : 0 < π := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sPar, ?_, ?_, ?_⟩
  · simp [α₂, secondInputAngle]
  · have h := angle_secondInput false true
    rw [show secondInputAngle false true = α₂ by simp [α₂, secondInputAngle]] at h
    exact h
  · rw [← Real.Angle.coe_neg, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    simp only [sigmaOf, α₂, α₃, Bool.false_eq_true, ↓reduceIte]
    exact ⟨1, by push_cast; ring⟩
  · rw [← Real.Angle.coe_neg, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    simp only [sigmaOf, α₃, α₄, ↓reduceIte]
    exact ⟨1, by push_cast; ring⟩
  · simp only [Generic, hatchAlpha, Bool.false_eq_true, ↓reduceIte]
    constructor <;> linarith
  · simp only [Generic, α₂]
    constructor <;> linarith
  · simp only [Generic, α₃]
    constructor <;> linarith
  · simp only [α₄]
    constructor <;> linarith
  · rintro θ ⟨h1, h2⟩ h
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
    obtain ⟨k, hk⟩ := h
    simp only [α₄] at hk
    rcases le_or_gt k 0 with hk0 | hk0
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 * π) hk'
      linarith
    · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      have := mul_le_mul_of_nonneg_left hk' (by positivity : (0 : ℝ) ≤ 2 * π)
      linarith
  · rintro i x ⟨⟨u, ζ⟩, ⟨hu, hζ⟩, rfl⟩
    rw [mem_singleton_iff] at hu
    subst hu
    exact ⟨mem_image_of_mem _ ⟨mem_univ _, hζ⟩, sPar_angle i ζ⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨⟨u, ζ⟩, ⟨hu, hζ⟩, rfl⟩ ⟨⟨u', ζ'⟩, ⟨hu', hζ'⟩, he⟩
    have hs : ∀ (v : Real.Angle) (z : ℂ), z ∈ closedBall (0 : ℂ) 2 → (v, z) ∈ tubeChart.source := by
      intro v z hz
      exact mem_tubeChart_source (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz) (by unfold wtR; norm_num))
    have := tubeChart.injOn (hs u' ζ' hζ') (hs u ζ hζ) he
    have h1 : u' = u := congrArg Prod.fst this
    have hu1 : u = ((sPar i : ℝ) : Real.Angle) := hu
    have hu2 : u' = ((sPar j : ℝ) : Real.Angle) := hu'
    rw [hu1, hu2] at h1
    exact sPar_ne hij h1.symm
  · intro i
    exact ⟨tubeChart (((sPar i : ℝ) : Real.Angle), 0),
      mem_image_of_mem _ ⟨mem_singleton _, mem_closedBall_self (by norm_num)⟩⟩

end Poincare4D.ActualTypeIIClaspCertificate

