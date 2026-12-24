import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_54_ExactPositiveGuard4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

def cdx24RadialImbalance (z : Euc4) : ℝ :=
  ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖

def cdx24RadialBarrierWidth : ℝ := Real.sin (1 / 200) / 32

lemma cdx24_radialBarrierWidth_pos : 0 < cdx24RadialBarrierWidth :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])) (by norm_num)

/-- A full solid one-sided radial band (including its circular normal outer
face) is actually covered by permitted full parallel tori. It is not an
artifact of the overlarge shell envelope. -/
theorem cdx24_positive_radial_band_sub_actual
    {z : Euc4} (hz : cliffRhoSq z ≤ cliffR0^2)
    (hd0 : 0 < cdx24RadialImbalance z)
    (hd : cdx24RadialImbalance z ≤ cdx24RadialBarrierWidth) :
    z ∈ cdx24ModelFullParUnion := by
  let r₁ := ‖euc4FstCLM z‖
  let r₂ := ‖euc4SndCLM z‖
  have hbd := cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz
  have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith [hbd.1,cliffR0_lt_16]
  have hr₂ : 0 < r₂ := by dsimp [r₂]; linarith [hbd.2.2.1,cliffR0_lt_16]
  let d := 32 * (r₁-r₂)
  let s := 32 * (r₁+r₂-2)
  have hdsq : d^2 + s^2 ≤ 1 := by
    rw [cliffRhoSq,cliffR0_sq] at hz
    dsimp [d,s,r₁,r₂]; nlinarith
  have hdpos : 0 < d := by dsimp [d,r₁,r₂]; exact mul_pos (by norm_num) hd0
  have hdle : d ≤ Real.sin (1/200) := by
    dsimp [d,r₁,r₂]
    unfold cdx24RadialImbalance cdx24RadialBarrierWidth at hd
    linarith
  let α := Real.arcsin d
  have hα0 : 0 < α := Real.arcsin_pos.mpr hdpos
  have hα : α ≤ 1/200 := by
    have h := Real.arcsin_le_arcsin hdle
    rwa [Real.arcsin_sin (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])] at h
  have hsin : Real.sin α = d := Real.sin_arcsin (by linarith) (hdle.trans (Real.sin_le_one _))
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.two_le_pi],by linarith [Real.two_le_pi]⟩
  let x := s / Real.cos α
  have hcs := Real.cos_sq_add_sin_sq α
  rw [hsin] at hcs
  have hsc : |s| ≤ Real.cos α := by nlinarith [sq_abs s,abs_nonneg s]
  have hx : |x| ≤ 1 := by
    dsimp [x]; rw [abs_div,abs_of_pos hcos,div_le_one hcos]; exact hsc
  have hxcos : x * Real.cos α = s := div_mul_cancel₀ _ hcos.ne'
  let a : Euc 2 := r₁⁻¹ • euc4FstCLM z
  let b : Euc 2 := r₂⁻¹ • euc4SndCLM z
  have ha : ‖a‖ = 1 := by
    dsimp [a]; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr₁.le)]
    change r₁⁻¹ * r₁ = 1
    exact inv_mul_cancel₀ hr₁.ne'
  have hb : ‖b‖ = 1 := by
    dsimp [b]; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr₂.le)]
    change r₂⁻¹ * r₂ = 1
    exact inv_mul_cancel₀ hr₂.ne'
  have h := cdx24_fullParUnion_contains_horizontal_band hα0 hα hx a b ha hb
  rw [hxcos,hsin,show 1+(s+d)/64=r₁ by dsimp [s,d]; ring,
    show 1+(s-d)/64=r₂ by dsimp [s,d]; ring] at h
  have hea : r₁ • a = euc4FstCLM z := by
    dsimp [a]; rw [smul_smul,mul_inv_cancel₀ hr₁.ne',one_smul]
  have heb : r₂ • b = euc4SndCLM z := by
    dsimp [b]; rw [smul_smul,mul_inv_cancel₀ hr₂.ne',one_smul]
  rw [hea,heb] at h
  convert h using 1
  ext i; fin_cases i <;> rfl

/-- A body-preserving repair path cannot move between the two radial sides
while avoiding the literal all-parameter full-torus family. This is a
restriction on body-contained routes, not on unrestricted cap restoration. -/
theorem cdx24_connected_body_clear_radial_dichotomy
    {X : Set Euc4} (hX : IsPreconnected X)
    (hbody : ∀ z ∈ X, cliffRhoSq z ≤ cliffR0^2)
    (hclear : Disjoint X cdx24ModelFullParUnion) :
    (∀ z ∈ X, cdx24RadialImbalance z ≤ 0) ∨
      (∀ z ∈ X, cdx24RadialBarrierWidth < cdx24RadialImbalance z) := by
  by_cases h : ∀ z ∈ X, cdx24RadialImbalance z ≤ 0
  · exact Or.inl h
  push Not at h
  obtain ⟨z,hz,hzp⟩ := h
  have hnotBand : ∀ y ∈ X, 0 < cdx24RadialImbalance y →
      cdx24RadialBarrierWidth < cdx24RadialImbalance y := by
    intro y hy hypos
    by_contra! hyle
    exact Set.disjoint_left.mp hclear hy (cdx24_positive_radial_band_sub_actual (hbody y hy) hypos hyle)
  have hcont : Continuous cdx24RadialImbalance := euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm
  refine Or.inr fun y hy => hnotBand y hy ?_
  by_contra! hyn
  have hmid : cdx24RadialBarrierWidth ∈ cdx24RadialImbalance '' X :=
    (hX.image _ hcont.continuousOn).Icc_subset ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩
      ⟨hyn.trans cdx24_radialBarrierWidth_pos.le,(hnotBand z hz hzp).le⟩
  obtain ⟨w,hw,he⟩ := hmid
  exact Set.disjoint_left.mp hclear hw (cdx24_positive_radial_band_sub_actual (hbody w hw)
    (he.symm ▸ cdx24_radialBarrierWidth_pos) he.le)

#print axioms cdx24_radialBarrierWidth_pos
#print axioms cdx24_positive_radial_band_sub_actual
#print axioms cdx24_connected_body_clear_radial_dichotomy
end Poincare4DModern.Core
