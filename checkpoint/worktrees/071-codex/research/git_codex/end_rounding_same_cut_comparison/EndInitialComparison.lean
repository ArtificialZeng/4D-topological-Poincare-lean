import EndConeRounding

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.EndRoundingSameCut
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open EndLocalRounding

variable {n k : ℕ} (hk : k ≤ n) (c ε r δ R₀ R₁ : ℝ)

theorem endRounded_inner (hR : R₀<R₁) (hR₀ : 0≤R₀)
    (z : MorseModel n × ℝ) (hz : morseNorm n z.1^2+2*z.2≤R₀^2) :
    endRounded hk c ε r δ R₀ R₁ z = modelAttachedFunction hk c ε r δ z.1+z.2 := by
  have hden : 0<R₁^2-R₀^2 := by nlinarith
  have harg : (morseNorm n z.1^2+2*z.2-R₀^2)/(R₁^2-R₀^2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  simp [endRounded, Real.smoothTransition.zero_of_nonpos harg]

/-- The initial rounded sublevel is exactly the attached cap region. This
removes the outer cutoff from the pair comparison without discarding it from
its smooth family. The argument uses the actual linear inward time. -/
theorem endFamily_zero_iff (hε : 0≤ε) (hδ : 0<δ)
    (hR : R₀<R₁) (hR₀ : 0≤R₀) (hbig : 2*(r^2+2*ε+δ)≤R₀^2)
    (z : MorseModel n × ℝ) :
    endFamily hk c ε r δ R₀ R₁ 0 z ≤ 0 ↔
      ‖posPart hk z.1‖^2+2*z.2 ≤ smoothCap ε r δ (‖negPart hk z.1‖^2) := by
  let a := ‖negPart hk z.1‖^2
  let b := ‖posPart hk z.1‖^2
  let C := smoothCap ε r δ a
  let α := Real.smoothTransition ((morseNorm n z.1^2+2*z.2-R₀^2)/(R₁^2-R₀^2))
  have hα₀ : 0≤α := Real.smoothTransition.nonneg _
  have hα₁ : α≤1 := Real.smoothTransition.le_one _
  have hsq : morseNorm n z.1^2=a+b := by
    simpa only [a,b,add_comm] using morseNorm_sq_split hk z.1
  have hformula : endFamily hk c ε r δ R₀ R₁ 0 z =
      (b+2*z.2-(C+(a-2*ε-C)*α))/2 := by
    simp only [endFamily, zero_mul, one_mul, sub_zero, add_zero, endRounded,
      modelAttachedFunction, morseNormalForm_split]
    change c+(1/2:ℝ)*(b-C)+z.2+(c+(1/2:ℝ)*(b-a)+ε-
      (c+(1/2:ℝ)*(b-C)))*α-c = _
    ring
  by_cases ha : r^2+2*ε+δ ≤ a
  · have hC : C=a-2*ε := smoothCap_upper hδ ha
    rw [hformula, hC]
    ring_nf
    constructor <;> intro h <;> linarith
  · have ha' : a<r^2+2*ε+δ := lt_of_not_ge ha
    have hC : C≤r^2+δ := by
      exact smoothCap_le_max_sub.trans (max_le (by linarith) (by linarith))
    have hblend : C+(a-2*ε-C)*α≤r^2+δ := by
      have h₁ := mul_le_mul_of_nonneg_right hC (by linarith : 0≤1-α)
      have h₂ := mul_le_mul_of_nonneg_right
        (show a-2*ε≤r^2+δ by linarith) hα₀
      nlinarith only [h₁,h₂]
    have hinner : ∀h : b+2*z.2≤r^2+δ,
        endFamily hk c ε r δ R₀ R₁ 0 z=(b+2*z.2-C)/2 := by
      intro h
      have hradius : morseNorm n z.1^2+2*z.2≤R₀^2 := by
        nlinarith only [hsq,ha',h,hbig,hε]
      simp only [endFamily, zero_mul, one_mul, sub_zero, add_zero]
      rw [endRounded_inner hk c ε r δ R₀ R₁ hR hR₀ z hradius]
      change c+(1/2:ℝ)*(b-C)+z.2-c = _
      ring
    constructor
    · intro h
      have hb : b+2*z.2≤r^2+δ := by rw [hformula] at h; linarith
      rw [hinner hb] at h
      linarith
    · intro h
      rw [hinner (h.trans hC)]
      linarith

/-- On the original physical halfspace, the map's target is literally the
zero sublevel of the already proved smooth family. -/
theorem coneRound_initial_iff (hε : 0≤ε) (hδ : 0<δ) (hδr : δ<r^2)
    (hR : R₀<R₁) (hR₀ : 0≤R₀) (hbig : 2*(r^2+2*ε+δ)≤R₀^2)
    (z : MorseModel n × ℝ) :
    (0≤(coneRound hk ε r δ z).2 ∧
      endFamily hk c ε r δ R₀ R₁ 0 (coneRound hk ε r δ z)≤0) ↔
      z∈sharpCone hk ε r := by
  rw [endFamily_zero_iff hk c ε r δ R₀ R₁ hε hδ hR hR₀ hbig]
  exact coneRound_mem_iff hk ε r δ hδ hδr z

end Poincare4D.EndRoundingSameCut
