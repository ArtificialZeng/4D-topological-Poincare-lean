import B2SUpperProfileScalar
import B2SProfileUpperPotential

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C}

def qProfileSqSum (C : NativePair S) : ℝ := 2 * (S.f C.q - S.f C.p)

def qProfileRadius (C : NativePair S) : ℝ :=
  min (C.strip.rm C.q (by simp) / 2) (Real.sqrt (qProfileSqSum C) / 2)

omit [T2Space P] in
theorem qProfileSqSum_pos (C : NativePair S) : 0 < qProfileSqSum C := by
  unfold qProfileSqSum
  linarith [C.window.2.2.1]

omit [T2Space P] in
theorem qProfileRadius_pos (C : NativePair S) : 0 < qProfileRadius C := by
  unfold qProfileRadius
  apply lt_min
  · exact half_pos (C.strip.rm_pos C.q (by simp))
  · exact half_pos (Real.sqrt_pos.2 (qProfileSqSum_pos C))

omit [T2Space P] in
theorem qProfileRadius_sq_le (C : NativePair S) : qProfileRadius C ^ 2 ≤ qProfileSqSum C / 4 := by
  have h := pow_le_pow_left₀ (qProfileRadius_pos C).le
    (min_le_right (C.strip.rm C.q (by simp) / 2) (Real.sqrt (qProfileSqSum C) / 2)) 2
  nlinarith [Real.sq_sqrt (qProfileSqSum_pos C).le]

def qProfileEpsilon (T : OriginalUpperModelTube X) : ℝ :=
  min (min ((S.f C.q - S.f C.p) / 8) ((S.f C.q - T.cq) / 4)) (qProfileRadius C ^ 2 / 8)

def qProfileCutoff (T : OriginalUpperModelTube X) : ℝ := Real.sqrt (2 * qProfileEpsilon T)

def qHeightProfile (T : OriginalUpperModelTube X) : ℝ → ℝ :=
  UpperProfile.profile (qProfileSqSum C) (qProfileRadius C) (qProfileCutoff T)

def qProfileSlope (T : OriginalUpperModelTube X) : ℝ :=
  UpperProfile.slope (qProfileSqSum C) (qProfileCutoff T)

variable (T : OriginalUpperModelTube X)

omit [T2Space P] in
theorem qProfileEpsilon_pos : 0 < qProfileEpsilon T := by
  unfold qProfileEpsilon
  exact lt_min (lt_min (div_pos (sub_pos.mpr C.window.2.2.1) (by norm_num))
    (div_pos (sub_pos.mpr T.cut_lt) (by norm_num)))
    (div_pos (sq_pos_of_pos (qProfileRadius_pos C)) (by norm_num))

omit [T2Space P] in
theorem qProfileEpsilon_le_gap : qProfileEpsilon T ≤ (S.f C.q - S.f C.p) / 8 :=
  (min_le_left _ _).trans (min_le_left _ _)

omit [T2Space P] in
theorem qProfile_height_clearance : T.cq < S.f C.q - qProfileEpsilon T := by
  have hε : qProfileEpsilon T ≤ (S.f C.q - T.cq) / 4 :=
    (min_le_left _ _).trans (min_le_right _ _)
  linarith [T.cut_lt]

omit [T2Space P] in
theorem qProfileCutoff_pos : 0 < qProfileCutoff T :=
  Real.sqrt_pos.2 (by linarith [qProfileEpsilon_pos T])

omit [T2Space P] in
theorem qProfileCutoff_lt_radius : qProfileCutoff T < qProfileRadius C := by
  rw [qProfileCutoff, Real.sqrt_lt' (qProfileRadius_pos C)]
  have hε : qProfileEpsilon T ≤ qProfileRadius C ^ 2 / 8 := min_le_right _ _
  linarith [sq_pos_of_pos (qProfileRadius_pos C)]

omit [T2Space P] in
theorem qProfileCutoff_lt_anchor : qProfileCutoff T < Real.sqrt (2 * (S.f C.q - T.cq)) := by
  unfold qProfileCutoff
  have hε : qProfileEpsilon T ≤ (S.f C.q - T.cq) / 4 :=
    (min_le_left _ _).trans (min_le_right _ _)
  exact Real.sqrt_lt_sqrt (by linarith [qProfileEpsilon_pos T]) (by linarith [T.cut_lt])

omit [T2Space P] in
theorem qProfileSlope_pos : 0 < qProfileSlope T :=
  UpperProfile.slope_pos (qProfileSqSum_pos C) (qProfileCutoff_pos T)

omit [T2Space P] in
theorem qHeightProfile_spec {σ : ℝ} (hl : -(qProfileRadius C) ≤ σ) (hr : σ ^ 2 < qProfileSqSum C) :
    ContDiffAt ℝ ∞ (qHeightProfile T) σ ∧
    deriv (qHeightProfile T) σ ≤ -qProfileSlope T ∧ deriv (qHeightProfile T) σ < 0 := by
  have hR : qProfileRadius C ^ 2 < qProfileSqSum C :=
    (qProfileRadius_sq_le C).trans_lt (by linarith [qProfileSqSum_pos C])
  have h := UpperProfile.profile_deriv_le_neg_slope (qProfileRadius_pos C).le hR
    (qProfileCutoff_pos T) hl hr
  exact ⟨UpperProfile.profile_smooth_at hr, h, h.trans_lt (neg_neg_of_pos (qProfileSlope_pos T))⟩

omit [T2Space P] in
theorem qHeightProfile_calibrates {s : ℝ} (hs : s ≤ S.f C.q - qProfileEpsilon T) :
    qHeightProfile T (Real.sqrt (2 * (S.f C.q - s))) = Real.sqrt (2 * (s - S.f C.p)) :=
  UpperProfile.profile_calibrates_height (qProfileEpsilon_pos T) hs

local notation "dq" => upperNativeChart C
local notation "Q" => upperExtendedModelChart C T.cq
local notation "e₀" => upperSectionDirection T

def qHeightCoordinate : W U → ℝ := qHeightProfile T ∘ qArc (dq).hk e₀ ∘ Q

def qProfileDomain : Set (W U) :=
  upperExtendedModelDomain C T.cq T.ρ ∩
    Q ⁻¹' (qArc (dq).hk e₀ ⁻¹' {σ | -(qProfileRadius C) < σ ∧ σ ^ 2 < qProfileSqSum C})

omit [T2Space P] in
private theorem qArc_contDiff : ContDiff ℝ ∞ (qArc (dq).hk e₀) := by
  rw [← show (⇑(qArcL (dq).hk e₀)) = qArc (dq).hk e₀ from funext (qArcL_apply (dq).hk e₀)]
  exact (qArcL (dq).hk e₀).contDiff

theorem isOpen_qProfileDomain : IsOpen (qProfileDomain T) := by
  have hr : IsOpen {σ | -(qProfileRadius C) < σ ∧ σ ^ 2 < qProfileSqSum C} :=
    (isOpen_lt continuous_const continuous_id).inter (isOpen_lt (continuous_pow 2) continuous_const)
  exact T.extension_smooth.continuousOn.isOpen_inter_preimage
    (isOpen_upperExtendedModelDomain C T.radius_le) (hr.preimage (qArc_contDiff T).continuous)

theorem qProfile_mem_of_small_coord {x : W U} (hx : x ∈ upperExtendedModelDomain C T.cq T.ρ)
    (hy : morseNorm 5 (Q x) < qProfileRadius C) :
    x ∈ qProfileDomain T ∧
    (qArc (dq).hk e₀ (Q x)) ^ 2 < qProfileSqSum C / 4 := by
  let σ := qArc (dq).hk e₀ (Q x)
  have hinner := abs_real_inner_le_norm (negPart (dq).hk (Q x)) e₀
  rw [upperSectionDirection_norm T, mul_one] at hinner
  have hσn : |σ| ≤ morseNorm 5 (Q x) :=
    hinner.trans (norm_negPart_le_morseNorm (dq).hk (Q x))
  have hl : -qProfileRadius C < σ := (abs_lt.mp (hσn.trans_lt hy)).1
  have hs := pow_lt_pow_left₀ (hσn.trans_lt hy) (abs_nonneg σ) (n := 2) two_ne_zero
  rw [sq_abs] at hs
  have hs' := hs.trans_le (qProfileRadius_sq_le C)
  exact ⟨⟨hx, hl, hs'.trans (by linarith [qProfileSqSum_pos C])⟩, hs'⟩

/-- A literal old-chart neighborhood of the original upper endpoint is admitted. -/
theorem qProfile_contains_native_end :
    ((dq).χ '' {y | morseNorm 5 y < qProfileRadius C}) ⊆ qProfileDomain T := by
  let hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
  have hr : qProfileRadius C ≤ C.strip.rm C.q hq / 2 := min_le_left _ _
  have hp : 0 < C.strip.rm C.q hq := C.strip.rm_pos C.q hq
  have hR : C.strip.rm C.q hq ≤ (dq).R := (C.strip.hrm C.q hq).2
  rintro x ⟨y, hy, rfl⟩
  have hnorm : morseNorm 5 y < qProfileRadius C := hy
  have hyR : morseNorm 5 y ≤ (dq).R := by linarith
  have hc : (dq).χ y ∈ upperNativeCore C := ⟨y, hnorm.trans_le hr, rfl⟩
  apply (qProfile_mem_of_small_coord T (Or.inl hc) ?_).1
  rwa [upperExtendedModelChart, ite_eq_left hc, (dq).χ.left_inv ((dq).hsrc y hyR)]

theorem qHeightCoordinate_smooth : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (qHeightCoordinate T)
    (qProfileDomain T) := by
  intro x hx
  have hσ : (qArc (dq).hk e₀ (Q x)) ^ 2 < qProfileSqSum C := hx.2.2
  have hA := (UpperProfile.profile_smooth_at (ρ := qProfileRadius C) (a := qProfileCutoff T) hσ).comp
    (Q x) (qArc_contDiff T).contDiffAt
  have hQ := T.extension_smooth.contMDiffAt
    ((isOpen_upperExtendedModelDomain C T.radius_le).mem_nhds hx.1)
  exact (hA.contMDiffAt.comp x hQ).contMDiffWithinAt

theorem qHeightCoordinate_at_cut :
    qHeightCoordinate T (X.gamma T.τ) = Real.sqrt (2 * (T.cq - S.f C.p)) := by
  have h := (upperPotential_cut_values T 0).1
  change qHeightProfile T (qArc (dq).hk e₀ (Q (X.gamma T.τ))) = _
  rw [h]
  exact qHeightProfile_calibrates T (qProfile_height_clearance T).le

omit [T2Space P] in
private theorem qHeight_hasFDerivAt {y : Fin 5 → ℝ}
    (hr : (qArc (dq).hk e₀ y) ^ 2 < qProfileSqSum C) :
    HasFDerivAt (qHeightProfile T ∘ qArc (dq).hk e₀)
      (deriv (qHeightProfile T) (qArc (dq).hk e₀ y) • qArcL (dq).hk e₀) y := by
  have hA : HasFDerivAt (qArc (dq).hk e₀) (qArcL (dq).hk e₀) y := by
    rw [← show (⇑(qArcL (dq).hk e₀)) = qArc (dq).hk e₀ from funext (qArcL_apply (dq).hk e₀)]
    exact (qArcL (dq).hk e₀).hasFDerivAt
  have hH : HasDerivAt (qHeightProfile T) (deriv (qHeightProfile T) (qArc (dq).hk e₀ y))
      (qArc (dq).hk e₀ y) := ((UpperProfile.profile_smooth_at hr).differentiableAt (by simp)).hasDerivAt
  exact hH.comp_hasFDerivAt y hA

theorem qHeightCoordinate_field {x : W U} (hx : x ∈ qProfileDomain T)
    (hbig : x ∉ upperNativeCore C → (dq).r₀ / 2 ≤ morseNorm 5 (Q x)) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) (qHeightCoordinate T) x (C.strip.V x) =
      ModelField.theta (dq).r₀ (Q x) *
        (deriv (qHeightProfile T) (qArc (dq).hk e₀ (Q x)) * qArc (dq).hk e₀ (Q x)) := by
  have hr : (qArc (dq).hk e₀ (Q x)) ^ 2 < qProfileSqSum C := hx.2.2
  have hQ := (T.extension_smooth.contMDiffAt
    ((isOpen_upperExtendedModelDomain C T.radius_le).mem_nhds hx.1)).mdifferentiableAt (by simp)
  have h := ((qHeight_hasFDerivAt T hr).hasMFDerivAt.comp x hQ.hasMFDerivAt).mfderiv
  change mfderiv fiveModel 𝓘(ℝ,ℝ) ((qHeightProfile T ∘ qArc (dq).hk e₀) ∘ Q) x (C.strip.V x) = _
  rw [h]
  change (deriv (qHeightProfile T) (qArc (dq).hk e₀ (Q x)) • qArcL (dq).hk e₀)
    (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) Q x (C.strip.V x)) = _
  rw [T.extension_field x hx.1 hbig, smul_apply, smul_eq_mul, qArcL_apply]
  have ha : qArc (dq).hk e₀ (ModelField.modelField (dq).k (dq).r₀ (Q x)) =
      ModelField.theta (dq).r₀ (Q x) * qArc (dq).hk e₀ (Q x) := by
    simp only [qArc, ModelField.negPart_modelField (dq).hk, inner_smul_left, RCLike.conj_to_real]
  rw [ha]
  ring

theorem qHeightCoordinate_field_le {x : W U} (hx : x ∈ qProfileDomain T)
    (hbig : x ∉ upperNativeCore C → (dq).r₀ / 2 ≤ morseNorm 5 (Q x))
    (hσ : 0 ≤ qArc (dq).hk e₀ (Q x)) :
    dfV fiveModel (qHeightCoordinate T) C.strip.V x ≤
      -(ModelField.theta (dq).r₀ (Q x) * qProfileSlope T * qArc (dq).hk e₀ (Q x)) := by
  have hs := (qHeightProfile_spec T hx.2.1.le hx.2.2).2.1
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hσ)
    (ModelField.theta_pos (dq).hr₀ (Q x)).le
  change (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) (qHeightCoordinate T) x (C.strip.V x)) ≤ _
  rw [qHeightCoordinate_field T hx hbig]
  convert hm using 1
  ring

def qProfilePotential (η μ : ℝ) : W U → ℝ :=
  fun x => upperTransversePotential T η x + μ * qHeightCoordinate T x

theorem qProfilePotential_direction {x : W U} (hx : x ∈ qProfileDomain T)
    (η μ : ℝ) {w : TangentSpace fiveModel x}
    (hw : mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) Q x w = recombine (dq).hk e₀ 0) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) (qProfilePotential T η μ) x w =
      μ * deriv (qHeightProfile T) (qArc (dq).hk e₀ (Q x)) := by
  have hH := ((qHeightProfile_spec T hx.2.1.le hx.2.2).1.differentiableAt (by simp)).hasDerivAt
  exact upperPotential_profile_direction T hx.1 η μ hH hw

theorem qProfilePotential_smooth (η μ : ℝ) :
    ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (qProfilePotential T η μ) (qProfileDomain T) := by
  exact ((upperTransversePotential_smooth T η).mono inter_subset_left).add
    (contMDiffOn_const.mul (qHeightCoordinate_smooth T))

theorem qProfilePotential_field {x : W U} (hx : x ∈ qProfileDomain T)
    (hbig : x ∉ upperNativeCore C → (dq).r₀ / 2 ≤ morseNorm 5 (Q x)) (η μ : ℝ) :
    dfV fiveModel (qProfilePotential T η μ) C.strip.V x =
      ModelField.theta (dq).r₀ (Q x) *
        (2 * η * ‖qPerp (dq).hk e₀ (Q x)‖ ^ 2 + 2 * ‖posPart (dq).hk (Q x)‖ ^ 2 +
          μ * deriv (qHeightProfile T) (qArc (dq).hk e₀ (Q x)) * qArc (dq).hk e₀ (Q x)) := by
  let AQ := qHeightProfile T ∘ qArc (dq).hk e₀
  let Q₂ := qQuad (dq).hk e₀ η
  let L := deriv (qHeightProfile T) (qArc (dq).hk e₀ (Q x)) • qArcL (dq).hk e₀
  have hA : HasFDerivAt AQ L (Q x) := qHeight_hasFDerivAt T hx.2.2
  have h₂ : HasFDerivAt Q₂ (fderiv ℝ Q₂ (Q x)) (Q x) :=
    (hasFDerivAt_qQuad (dq).hk e₀ η (Q x)).differentiableAt.hasFDerivAt
  have hfun : HasFDerivAt (Q₂ + fun y => μ * AQ y) (fderiv ℝ Q₂ (Q x) + μ • L) (Q x) :=
    h₂.add (hA.const_mul μ)
  have hQ := (T.extension_smooth.contMDiffAt
    ((isOpen_upperExtendedModelDomain C T.radius_le).mem_nhds hx.1)).mdifferentiableAt (by simp)
  have hder := (hfun.hasMFDerivAt.comp x hQ.hasMFDerivAt).mfderiv
  change (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ)
    ((Q₂ + fun y => μ * AQ y) ∘ Q) x (C.strip.V x)) = _
  rw [hder]
  change (fderiv ℝ Q₂ (Q x) + μ • L)
    (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) Q x (C.strip.V x)) = _
  rw [T.extension_field x hx.1 hbig]
  simp only [add_apply, smul_apply, smul_eq_mul, L, qArcL_apply]
  have ha : qArc (dq).hk e₀ (ModelField.modelField (dq).k (dq).r₀ (Q x)) =
      ModelField.theta (dq).r₀ (Q x) * qArc (dq).hk e₀ (Q x) := by
    simp only [qArc, ModelField.negPart_modelField (dq).hk, inner_smul_left, RCLike.conj_to_real]
  rw [show Q₂ = qQuad (dq).hk e₀ η from rfl, fderiv_qQuad_modelField, ha]
  ring

theorem qProfilePotential_direction_le {x : W U} (hx : x ∈ qProfileDomain T)
    (η : ℝ) {μ : ℝ} (hμ : 0 < μ) {w : TangentSpace fiveModel x}
    (hw : mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) Q x w = recombine (dq).hk e₀ 0) :
    (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) (qProfilePotential T η μ) x w) ≤
      -(μ * qProfileSlope T) := by
  rw [qProfilePotential_direction T hx η μ hw]
  simpa only [mul_neg] using mul_le_mul_of_nonneg_left (qHeightProfile_spec T hx.2.1.le hx.2.2).2.1 hμ.le

end Poincare4D.B2S
