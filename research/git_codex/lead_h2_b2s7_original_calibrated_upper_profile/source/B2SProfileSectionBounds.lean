import B2SProfileCalibration

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperTransverse DifferentialGeometry.Topology.GradientLikeStrip

/-- At least half the negative radius projects onto the positive axial
direction, and the transverse product bounds the square-radius excess. -/
theorem qArc_modelLift_bounds {n k : ℕ} (hk : k ≤ n) (e : EuclideanSpace ℝ (Fin k))
    (he : ‖e‖ = 1) {c s : ℝ} (hs : s < c) {y : Fin n → ℝ}
    (hy : ‖negPart hk y‖ / 2 < qArc hk e y) :
    Real.sqrt (2 * (c - s)) / 2 < qArc hk e (UpperModel.modelLift hk c s y) ∧
      (qArc hk e (UpperModel.modelLift hk c s y)) ^ 2 ≤
        2 * (c - s) + ‖negPart hk y‖ * ‖posPart hk y‖ := by
  let d := c - s
  let A := ‖negPart hk y‖
  let b := A * ‖posPart hk y‖
  let L := UpperModel.liftScale c s (‖negPart hk y‖ ^ 2 * ‖posPart hk y‖ ^ 2)
  have hd : 0 < d := sub_pos.mpr hs
  have hb : 0 ≤ b := by dsimp [A, b]; positivity
  have hp : 0 < qArc hk e y := by
    have hAn : 0 ≤ ‖negPart hk y‖ := norm_nonneg _
    linarith
  have hA : 0 < A := by
    apply norm_pos_iff.mpr
    intro h
    simp only [qArc, h, inner_zero_left] at hp
    exact (lt_irrefl _ hp)
  have hL : L = Real.sqrt (d + Real.sqrt (d ^ 2 + b ^ 2)) := by
    unfold L UpperModel.liftScale
    simp only [b, A, d, mul_pow]
  have hR : 0 ≤ d ^ 2 + b ^ 2 := by positivity
  have hLpos : 0 < L := by rw [hL]; exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hd (Real.sqrt_nonneg _))
  have hLsq : L ^ 2 = d + Real.sqrt (d ^ 2 + b ^ 2) := by
    rw [hL, Real.sq_sqrt (add_nonneg hd.le (Real.sqrt_nonneg _))]
  have hlow : Real.sqrt (2 * d) ≤ L := by
    rw [hL]
    apply Real.sqrt_le_sqrt
    have hh : d ≤ Real.sqrt (d ^ 2 + b ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg b])
    linarith
  have hhigh : L ^ 2 ≤ 2 * d + b := by
    have hh : Real.sqrt (d ^ 2 + b ^ 2) ≤ d + b := by
      calc
        _ ≤ Real.sqrt ((d + b) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hd.le hb])
        _ = d + b := Real.sqrt_sq (add_nonneg hd.le hb)
    linarith
  let σ := qArc hk e (UpperModel.modelLift hk c s y)
  have hσ : σ = (L / A) * qArc hk e y := by
    unfold σ qArc UpperModel.modelLift
    rw [negPart_recombine, inner_smul_left, RCLike.conj_to_real]
  have hlo : Real.sqrt (2 * d) / 2 < σ := by
    have h := mul_lt_mul_of_pos_left hy (div_pos hLpos hA)
    have heq : L / A * (A / 2) = L / 2 := by field_simp
    change L / A * (A / 2) < L / A * qArc hk e y at h
    rw [heq, ← hσ] at h
    exact (show Real.sqrt (2 * d) / 2 ≤ L / 2 by linarith).trans_lt h
  have hσL : σ ≤ L := by
    have hinner := abs_real_inner_le_norm (negPart hk y) e
    rw [he, mul_one] at hinner
    have hyA : qArc hk e y ≤ A := (le_abs_self _).trans hinner
    rw [hσ]
    calc
      _ ≤ (L / A) * A := mul_le_mul_of_nonneg_left hyA (div_nonneg hLpos.le hA.le)
      _ = L := div_mul_cancel₀ L hA.ne'
  exact ⟨hlo, (pow_le_pow_left₀ ((show 0 ≤ Real.sqrt (2 * d) / 2 by positivity).trans hlo.le) hσL 2).trans hhigh⟩

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C} (B : OriginalLowerModelTube X) (T : OriginalUpperModelTube X)

local notation "dq" => upperNativeChart C
local notation "Q" => upperExtendedModelChart C T.cq
local notation "e₀" => upperSectionDirection T

def qProfileBandMargin : ℝ :=
  qProfileBandCenter B T - 3 * qProfileBandWidth B T - S.f C.p

theorem qProfileBandMargin_pos : 0 < qProfileBandMargin B T := by
  have h := qProfileBand_heights B T (left_mem_Icc.mpr (by linarith [qProfileBandWidth_pos B T]))
  unfold qProfileBandMargin
  linarith [h.1, h.2.1]

def qProfileSectionPatch : Set (Fin 5 → ℝ) :=
  upperModelPatch C T.ρ ∩ {y | ‖negPart (dq).hk y‖ / 2 < qArc (dq).hk e₀ y ∧
    ‖negPart (dq).hk y‖ * ‖posPart (dq).hk y‖ < qProfileBandMargin B T}

omit [T2Space P] in
theorem isOpen_qProfileSectionPatch : IsOpen (qProfileSectionPatch B T) := by
  have hneg := continuous_negPart (dq).hk
  have hpos := continuous_posPart (dq).hk
  have hArc : Continuous (qArc (dq).hk e₀) := by
    rw [← show (⇑(qArcL (dq).hk e₀)) = qArc (dq).hk e₀ from funext (qArcL_apply (dq).hk e₀)]
    exact (qArcL (dq).hk e₀).continuous
  exact ((isOpen_morseNorm_lt T.ρ).inter (isOpen_ne_fun hneg continuous_const)).inter
    ((isOpen_lt (hneg.norm.div_const 2) hArc).inter (isOpen_lt (hneg.norm.mul hpos.norm) continuous_const))

theorem upperCut_in_qProfileSectionPatch :
    upperOrbitCoord X T.τ ∈ qProfileSectionPatch B T := by
  have hp : upperOrbitCoord X T.τ ∈ upperModelPatch C T.ρ := by
    obtain ⟨y, hy, he⟩ := T.section_in_chart
    change (dq).χ.symm (X.gamma T.τ) ∈ upperModelPatch C T.ρ
    rw [← he, (dq).χ.left_inv ((dq).hsrc y (hy.1.le.trans T.radius_le))]
    exact hy
  refine ⟨hp, ?_, ?_⟩
  · rw [upperSection_anchor T, qArc_recombine (dq).hk e₀ (upperSectionDirection_norm T),
      negPart_recombine, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      upperSectionDirection_norm T, mul_one]
    linarith [Real.sqrt_pos.2 (show 0 < 2 * (S.f C.q - T.cq) by linarith [T.cut_lt])]
  · rw [upperOrbit_posPart_zero T le_rfl, norm_zero, mul_zero]
    exact qProfileBandMargin_pos B T

theorem qProfile_anchor_gt_small :
    (dq).r₀ < Real.sqrt (2 * (S.f C.q - T.cq)) := by
  let d := dq
  let hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
  let y := upperOrbitCoord X T.τ
  have hyχ : d.χ y = X.gamma T.τ := by
    apply d.symm_image_eq
    obtain ⟨z, hz, he⟩ := T.section_in_chart
    exact ⟨z, d.mem_ball_of_le (hz.1.le.trans T.radius_le), he⟩
  have hn := morseNorm_sq_eq_negPart_add_posPart d.hk y
  change morseNorm 5 y ^ 2 = ‖negPart d.hk (upperOrbitCoord X T.τ)‖ ^ 2 +
    ‖posPart d.hk (upperOrbitCoord X T.τ)‖ ^ 2 at hn
  rw [upperOrbit_posPart_zero T le_rfl, upperOrbit_negPart_norm T le_rfl, T.section_height,
    norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hn
  have hy : morseNorm 5 y = Real.sqrt (2 * (S.f C.q - T.cq)) := by
    apply le_antisymm
    · exact (pow_le_pow_iff_left₀ (ModelField.morseNorm_nonneg y) (Real.sqrt_nonneg _) two_ne_zero).mp hn.le
    · exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (ModelField.morseNorm_nonneg y) two_ne_zero).mp hn.ge
  by_contra! h
  have hx := T.section_regular.2 0 left_mem_uIcc C.q hq
  rw [C.flow.flow_zero] at hx
  exact hx ⟨y, hy.le.trans h, hyχ⟩

theorem qProfile_band_section_bounds {x : W U} (hx : x ∈ upperModelDomain C T.cq T.ρ)
    (hs : S.f x ∈ Icc (qProfileBandCenter B T - 3 * qProfileBandWidth B T)
      (qProfileBandCenter B T + 3 * qProfileBandWidth B T))
    (hy : (dq).χ.symm (C.flow.π T.cq x) ∈ qProfileSectionPatch B T) :
    qProfileCutoff T < qArc (dq).hk e₀ (Q x) ∧
    qProfileBandMargin B T < qProfileSqSum C - (qArc (dq).hk e₀ (Q x)) ^ 2 ∧
    x ∈ qProfileDomain T ∧ (dq).r₀ / 2 ≤ morseNorm 5 (Q x) := by
  let y := (dq).χ.symm (C.flow.π T.cq x)
  let σ := qArc (dq).hk e₀ (Q x)
  have hs' : S.f x < S.f C.q := hx.1.1.trans T.cut_lt
  have h := qArc_modelLift_bounds (dq).hk e₀ (upperSectionDirection_norm T) hs' hy.2.1
  have hQ : Q x = UpperModel.modelLift (dq).hk (S.f C.q) (S.f x) y :=
    upperExtendedModelChart_on_tube C T.radius_le (Ioo_subset_Icc_self T.cut_mem) T.cut_lt hx
  rw [← hQ] at h
  have hε : qProfileEpsilon T ≤ (S.f C.q - T.cq) / 4 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have ha : qProfileCutoff T ≤ Real.sqrt (2 * (S.f C.q - S.f x)) / 2 := by
    have hv : 0 ≤ Real.sqrt (2 * (S.f C.q - S.f x)) / 2 := by positivity
    exact (pow_le_pow_iff_left₀ (qProfileCutoff_pos T).le hv two_ne_zero).mp (by
      have hh := Real.sq_sqrt (show 0 ≤ 2 * (S.f C.q - S.f x) by linarith)
      have hq := Real.sq_sqrt (show 0 ≤ 2 * qProfileEpsilon T by linarith [qProfileEpsilon_pos T])
      unfold qProfileCutoff
      have hxs : S.f x < T.cq := hx.1.1
      nlinarith)
  have hσ : qProfileCutoff T < σ := ha.trans_lt h.1
  have hmargin : qProfileBandMargin B T < qProfileSqSum C - σ ^ 2 := by
    have hlo := hs.1
    have hprod : ‖negPart (dq).hk y‖ * ‖posPart (dq).hk y‖ < qProfileBandMargin B T := hy.2.2
    have hsq : σ ^ 2 ≤ 2 * (S.f C.q - S.f x) + ‖negPart (dq).hk y‖ * ‖posPart (dq).hk y‖ := h.2
    unfold qProfileBandMargin qProfileSqSum at *
    linarith
  refine ⟨hσ, hmargin, ⟨Or.inr hx, ?_, ?_⟩, ?_⟩
  · change -qProfileRadius C < σ
    linarith [qProfileCutoff_pos T, qProfileRadius_pos C]
  · change σ ^ 2 < qProfileSqSum C
    linarith [qProfileBandMargin_pos B T]
  · have hArc : σ ≤ morseNorm 5 (Q x) := by
      have hInner := abs_real_inner_le_norm (negPart (dq).hk (Q x)) e₀
      rw [upperSectionDirection_norm T, mul_one] at hInner
      exact ((le_abs_self σ).trans hInner).trans (norm_negPart_le_morseNorm (dq).hk (Q x))
    have hbase : Real.sqrt (2 * (S.f C.q - T.cq)) ≤ Real.sqrt (2 * (S.f C.q - S.f x)) :=
      Real.sqrt_le_sqrt (by linarith [show S.f x < T.cq from hx.1.1])
    exact (show (dq).r₀ / 2 ≤ Real.sqrt (2 * (S.f C.q - S.f x)) / 2 by
      linarith [qProfile_anchor_gt_small T, hbase]).trans (h.1.le.trans hArc)

omit [T2Space P] in
theorem qHeightProfile_deriv_sqrt_branch {σ : ℝ}
    (ha : qProfileCutoff T < σ) (hσ : σ ^ 2 < qProfileSqSum C) :
    deriv (qHeightProfile T) σ = -(σ / Real.sqrt (qProfileSqSum C - σ ^ 2)) := by
  let a := qProfileCutoff T
  have hlo : a / 2 < a := by linarith [qProfileCutoff_pos T]
  have hc : UpperProfile.cut (a / 2) a =ᶠ[𝓝 σ] fun _ => (0 : ℝ) := by
    filter_upwards [lt_mem_nhds ha] with t ht
    exact UpperProfile.cut_eq_zero hlo ht.le
  have hcd : deriv (UpperProfile.cut (a / 2) a) σ = 0 := by rw [hc.deriv_eq]; simp
  change deriv (UpperProfile.profile (qProfileSqSum C) (qProfileRadius C) a) σ = _
  rw [(UpperProfile.hasDerivAt_profile (ρ := qProfileRadius C) (a := a) hσ).deriv,
    UpperProfile.cut_eq_zero hlo ha.le, hcd, mul_zero, mul_zero, add_zero, add_zero]

theorem qProfile_band_section_deriv_bounds {x : W U}
    (hx : x ∈ upperModelDomain C T.cq T.ρ)
    (hs : S.f x ∈ Icc (qProfileBandCenter B T - 3 * qProfileBandWidth B T)
      (qProfileBandCenter B T + 3 * qProfileBandWidth B T))
    (hy : (dq).χ.symm (C.flow.π T.cq x) ∈ qProfileSectionPatch B T) :
    -(Real.sqrt (qProfileSqSum C) / Real.sqrt (qProfileBandMargin B T)) ≤
      deriv (qHeightProfile T) (qArc (dq).hk e₀ (Q x)) ∧
    deriv (qHeightProfile T) (qArc (dq).hk e₀ (Q x)) ≤ -qProfileSlope T := by
  obtain ⟨ha, hm, hdom, _⟩ := qProfile_band_section_bounds B T hx hs hy
  let σ := qArc (dq).hk e₀ (Q x)
  have hσ : σ ^ 2 < qProfileSqSum C := hdom.2.2
  have hd := (qHeightProfile_spec T hdom.2.1.le hσ).2.1
  refine ⟨?_, hd⟩
  rw [qHeightProfile_deriv_sqrt_branch T ha hσ]
  apply neg_le_neg
  have hp := Real.sqrt_pos.mpr (qProfileBandMargin_pos B T)
  have hr : Real.sqrt (qProfileBandMargin B T) ≤ Real.sqrt (qProfileSqSum C - σ ^ 2) :=
    Real.sqrt_le_sqrt hm.le
  exact (div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le hσ.le) (hp.le.trans hr)).trans
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hp hr)

/-- The original strip field contracts the calibrated coordinate throughout
the admitted central upper band. -/
theorem qHeightCoordinate_band_field_lt {x : W U}
    (hx : x ∈ upperModelDomain C T.cq T.ρ)
    (hs : S.f x ∈ Icc (qProfileBandCenter B T - 3 * qProfileBandWidth B T)
      (qProfileBandCenter B T + 3 * qProfileBandWidth B T))
    (hy : (dq).χ.symm (C.flow.π T.cq x) ∈ qProfileSectionPatch B T) :
    dfV fiveModel (qHeightCoordinate T) C.strip.V x < 0 := by
  obtain ⟨ha, _, hdom, hsize⟩ := qProfile_band_section_bounds B T hx hs hy
  have hσ := (qProfileCutoff_pos T).trans ha
  have hrate := qHeightCoordinate_field_le T hdom (fun _ => hsize) hσ.le
  exact hrate.trans_lt (neg_neg_of_pos
    (mul_pos (mul_pos (ModelField.theta_pos (dq).hr₀ (Q x)) (qProfileSlope_pos T)) hσ))

omit [T2Space P] in
theorem qProfileEpsilon_lt_anchor :
    qProfileEpsilon T < Real.sqrt (2 * (S.f C.q - T.cq)) := by
  let d := S.f C.q - T.cq
  have hd : 0 < d := sub_pos.mpr T.cut_lt
  have hd1 : d < 1 := by
    have hc : 0 < T.cq := C.window.1.trans T.cut_mem.1
    linarith [C.window.2.2.2.1, C.window.2.2.2.2]
  have hε : qProfileEpsilon T ≤ d / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hε2 := pow_le_pow_left₀ (qProfileEpsilon_pos T).le hε 2
  apply (Real.lt_sqrt (qProfileEpsilon_pos T).le).mpr
  nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1.le)]

/-- Supplies the profile on the actual original upper and lower charts.
The coincidence conclusion is on the common admitted orbit. -/
theorem exists_originalCalibratedUpperProfile (X : OneCrossing C) :
    ∃ (B : OriginalLowerModelTube X) (T : OriginalUpperModelTube X),
      B.sectionData.cp < T.cq ∧
      0 < qProfileEpsilon T ∧ qProfileEpsilon T < S.f C.q - S.f C.p ∧
      qProfileEpsilon T < Real.sqrt (2 * (S.f C.q - T.cq)) ∧
      IsOpen (qProfileDomain T) ∧
      ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (qHeightCoordinate T) (qProfileDomain T) ∧
      IsOpen (qProfileSectionPatch B T) ∧ upperOrbitCoord X T.τ ∈ qProfileSectionPatch B T ∧
      EqOn (qHeightCoordinate T)
        (lowerArc X B.tail.T ∘ lowerExtendedModelChart C B.sectionData.cp)
        (upperModelDomain C T.cq T.ρ ∩ lowerExtendedModelDomain C B.sectionData.cp B.sectionData.ρ ∩
          range X.gamma) := by
  obtain ⟨B⟩ := exists_originalLowerModelTube X
  obtain ⟨T, _, _⟩ := exists_originalUpperModelTube_regular X
  have hε := qProfileEpsilon_le_gap T
  refine ⟨B, T, originalProfile_cuts_ordered B T, qProfileEpsilon_pos T, ?_,
    qProfileEpsilon_lt_anchor T, isOpen_qProfileDomain T, qHeightCoordinate_smooth T,
    isOpen_qProfileSectionPatch B T, upperCut_in_qProfileSectionPatch B T, ?_⟩
  · linarith [qProfileEpsilon_pos T]
  · intro x hx
    exact qHeightCoordinate_eq_lowerArc B T hx.1.1 hx.1.2 hx.2

end Poincare4D.B2S
