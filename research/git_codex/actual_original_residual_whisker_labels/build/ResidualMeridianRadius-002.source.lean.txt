import ResidualMeridianRadiusLiteral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Classical

namespace Poincare4D.ActualOriginalResidualWhiskerLabels
open ActualRoundedCompressionProfiles (radialProfile)
open ActualTwoCapCompressionSphere (fixedProfileFacts)

private theorem height_sqrt_pos {h : ℝ} (hh : |h|<1) : 0<Real.sqrt (1-h^2) := by
  have hs := (sq_lt_sq₀ (abs_nonneg h) zero_le_one).mpr hh
  rw [sq_abs,one_pow] at hs
  exact Real.sqrt_pos.mpr (sub_pos.mpr hs)

private theorem height_sqrt_antitone {h t : ℝ} (hh : |h|≤|t|) :
    Real.sqrt (1-t^2)≤Real.sqrt (1-h^2) := by
  have hs := (sq_le_sq₀ (abs_nonneg h) (abs_nonneg t)).mpr hh
  rw [sq_abs,sq_abs] at hs
  exact Real.sqrt_le_sqrt (sub_le_sub_left hs 1)

theorem actual_residual_meridian_radius : residualMeridianRadiusTarget := by
  intro κ δ a b hκ hκ4 hProfile
  rcases hProfile with ⟨ha,hAB,hBhalf,_hClock,hRadCont,hRadPos,_hClockL,_hClockU,
    _hClockRank,hOuter,hInner,hMargin⟩
  let r : ℝ := 1-κ/2
  let q : ℝ := (Real.sqrt 3/2)*r
  let hstar : ℝ := Real.sqrt (1-q^2)
  let rho : ℝ → ℝ := fun h => radialProfile a b h*Real.sqrt (1-h^2)
  let α : Circle := 1
  obtain ⟨lat,_hLatCont,hLat,hCuts⟩ := actual_residual_meridian_latitude α
  obtain ⟨hLow,hHigh,_z,_hCut⟩ := hCuts κ hκ hκ4
  have hStarLow : 1/2<hstar := hLow
  have hStarHigh : hstar<1 := hHigh
  have hStarPos : 0<hstar := by linarith
  have hBpos : 0<b := ha.trans hAB
  have hCont : Continuous rho :=
    hRadCont.continuous.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))
  have hSmall (h : ℝ) (hh : |h|≤b) : |rho h-1|<κ/4 := by
    have hAbs : |h|≤(1:ℝ) := hh.trans (by linarith)
    let hi : Icc (-1 : ℝ) 1 := ⟨h,abs_le.mp hAbs⟩
    have hSh : CompressionSphere.sh (lat hi)=h := (hLat hi).1
    have hXY : CompressionSphere.sxy (lat hi)=Real.sqrt (1-h^2) • (α:ℂ) := (hLat hi).2
    have hOld := hMargin (lat hi) (hSh.symm ▸ hh)
    rw [hSh,hXY,smul_smul,norm_smul,
      Real.norm_of_nonneg (mul_nonneg (hRadPos h).le (Real.sqrt_nonneg _)),
      Circle.norm_coe,mul_one] at hOld
    exact hOld
  have h3 : 0<Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hScalePos : 0<(2/Real.sqrt 3:ℝ) := div_pos (by norm_num) h3
  have hr : 0<r := by dsimp [r]; linarith
  have hQ : 0<q := mul_pos (div_pos h3 (by norm_num)) hr
  have hRadicand : 0≤1-q^2 := (Real.sqrt_pos.mp hStarPos).le
  have hStarSq : hstar^2=1-q^2 := Real.sq_sqrt hRadicand
  have hCutSqrt : Real.sqrt (1-hstar^2)=q := by
    rw [hStarSq,show 1-(1-q^2)=q^2 by ring,Real.sqrt_sq hQ.le]
  have hStarB : b≤|hstar| := by
    rw [abs_of_pos hStarPos]
    linarith
  have hBb : b≤|b| := by rw [abs_of_pos hBpos]
  have hOuterFormula (h : ℝ) (hh : b≤|h|) :
      rho h=(2/Real.sqrt 3)*Real.sqrt (1-h^2) := by
    change radialProfile a b h*Real.sqrt (1-h^2)=_
    rw [hOuter h hh]
  have hEnd : rho hstar=r := by
    rw [hOuterFormula hstar hStarB,hCutSqrt]
    dsimp [q]
    field_simp [ne_of_gt h3]
  have hEndNeg : rho (-hstar)=r := by
    rw [hOuterFormula (-hstar) (by simpa only [abs_neg] using hStarB),
      neg_sq,←hOuterFormula hstar hStarB,hEnd]
  have hBand (h : ℝ) (hh : |h|≤hstar) : 0<rho h ∧ |rho h-1|<κ := by
    have hPos : 0<rho h := mul_pos (hRadPos h) (height_sqrt_pos (hh.trans_lt hStarHigh))
    refine ⟨hPos,?_⟩
    by_cases hb : |h|≤b
    · exact (hSmall h hb).trans (by linarith)
    · have hBh : b≤|h| := le_of_lt (lt_of_not_ge hb)
      have hAbsStar : |h|≤|hstar| := by rwa [abs_of_pos hStarPos]
      have hAbsB : |b|≤|h| := by rwa [abs_of_pos hBpos]
      have hLower : r≤rho h := by
        rw [←hEnd,hOuterFormula hstar hStarB,hOuterFormula h hBh]
        exact mul_le_mul_of_nonneg_left (height_sqrt_antitone hAbsStar) hScalePos.le
      have hUpper : rho h≤rho b := by
        rw [hOuterFormula h hBh,hOuterFormula b hBb]
        exact mul_le_mul_of_nonneg_left (height_sqrt_antitone hAbsB) hScalePos.le
      have hbMargin := (abs_lt.mp (hSmall b (by rw [abs_of_pos hBpos]))).2
      dsimp only [r] at hLower
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hOne (h : ℝ) (hh : |h|≤a) : rho h=1 := by
    have hAbs : |h|<1 := hh.trans_lt (by linarith)
    have hSqrt := height_sqrt_pos hAbs
    change radialProfile a b h*Real.sqrt (1-h^2)=1
    rw [hInner h hh,inv_mul_cancel₀ (ne_of_gt hSqrt)]
  exact ⟨hStarLow,hStarHigh,hCont,hBand,hEndNeg,hEnd,hSmall,hOne⟩

theorem actual_residual_meridian_radius_literal :
∀ κ δ a b : ℝ, 0 < κ → κ < 1/4 → fixedProfileFacts κ δ a b →
    let r := 1-κ/2
    let hstar := Real.sqrt (1-((Real.sqrt 3/2)*r)^2)
    let rho := fun h : ℝ => radialProfile a b h * Real.sqrt (1-h^2)
    1/2 < hstar ∧ hstar < 1 ∧ Continuous rho ∧
    (∀ h : ℝ, |h|≤hstar → 0 < rho h ∧ |rho h-1|<κ) ∧
    rho (-hstar)=r ∧ rho hstar=r ∧
    (∀ h : ℝ, |h|≤b → |rho h-1|<κ/4) ∧
    ∀ h : ℝ, |h|≤a → rho h=1 :=
  residualMeridianRadiusTarget_iff_literal.mp actual_residual_meridian_radius

#print axioms actual_residual_meridian_radius
#print axioms actual_residual_meridian_radius_literal
end Poincare4D.ActualOriginalResidualWhiskerLabels
