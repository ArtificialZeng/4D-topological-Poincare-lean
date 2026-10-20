import NativeThickProjection

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
namespace RelativeGradientFlow
variable {D:GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)

theorem exists_flow_mem_closedSmallBall_of_mem_rightTube (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {p : (CappedCylinder (U:Set P))}
    (hp : p ∈ crit) {ε : ℝ} (hε : 0 < ε) (hr₀ : (D.chart p hp).r₀ ^ 2 < 2 * ε)
    (hrm : 8 * ε < D.rm p hp ^ 2) {z : Fin 5 → ℝ}
    (hz : z ∈ (D.chart p hp).rightTube ε (D.chart p hp).r₀) :
    ∃ t, 0 ≤ t ∧ F.flow t ((D.chart p hp).χ z) ∈ D.closedSmallBall p hp := by
  set d := D.chart p hp with hd
  set x := d.χ z with hx
  have hr₀pos := d.hr₀
  have hrm0 := D.rm_pos p hp
  have hu2 := d.normSq_negPart_le_of_mem_rightTube hε hz
  have hv2 := d.normSq_posPart_of_mem_rightTube hz
  have hu2' : ‖negPart d.hk z‖ ^ 2 < ε / 2 := by
    have : d.r₀ ^ 4 / (8 * ε) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : d.r₀ ^ 4 = d.r₀ ^ 2 * d.r₀ ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg d.r₀]
    linarith
  have hzsq : morseNorm 5 z ^ 2 < 3 * ε := by
    rw [morseNorm_sq_eq_negPart_add_posPart d.hk, hv2]; linarith
  have hzrm : morseNorm 5 z < D.rm p hp := by
    apply lt_of_pow_lt_pow_left₀ 2 hrm0.le; linarith
  have hzR : morseNorm 5 z ≤ d.R := hzrm.le.trans (D.hrm p hp).2
  have hfx : g x = g p + ε := by rw [hx, d.hnorm z hzR]; exact hz.1
  have hOball := D.modelBall_subset_image_ball p hp
  have hOle := D.modelBall_subset_image_le p hp
  by_cases hu0 : negPart d.hk z = 0
  · have hstay : ∀ t, 0 ≤ t → F.flow t x ∈ d.χ ''
        {w | morseNorm 5 w ≤ morseNorm 5 z ∧ negPart d.hk w = 0} :=
      fun t ht => F.flow_mem_of_negPart_eq_zero hp hzrm hu0 ht
    have hsubrm : {w | morseNorm 5 w ≤ morseNorm 5 z ∧ negPart d.hk w = 0} ⊆
        {w | morseNorm 5 w < D.rm p hp} := fun w hw => hw.1.trans_lt hzrm
    have hsubR' := hsubrm.trans (d.lt_subset_ball (D.rm_lt_R' p hp).le)
    set θ₀ : ℝ := (D.rm p hp ^ 2 + d.r₀ ^ 2)⁻¹ with hθ₀
    have hθ₀pos : 0 < θ₀ := by positivity
    set m := θ₀ * d.r₀ ^ 2 with hm
    have hmpos : 0 < m := by positivity
    set T := ε / m + 1 with hT
    have hTpos : 0 < T := by have := div_pos hε hmpos; linarith
    by_contra hcon
    push Not at hcon
    have hODE : ∀ t ∈ Icc 0 T, F.flow t x ∈ d.χ '' {w | morseNorm 5 w < D.rm p hp} :=
      fun t ht => image_mono (fun w hw => lt_of_le_of_lt hw.1 hzrm) (hstay t ht.1)
    have hγ := F.hasDerivAt_symm_flow_Icc hp hODE
    have hrate : ∀ t ∈ Icc 0 T, m ≤ ModelField.theta d.r₀ (d.χ.symm (F.flow t x)) *
        morseNorm 5 (d.χ.symm (F.flow t x)) ^ 2 := by
      intro t ht
      have hmem := hstay t ht.1
      have hw : d.χ.symm (F.flow t x) ∈ {w | morseNorm 5 w ≤ morseNorm 5 z ∧ negPart d.hk w = 0} :=
        d.symm_mem hsubR' hmem
      have hθ : θ₀ ≤ ModelField.theta d.r₀ (d.χ.symm (F.flow t x)) :=
        ModelField.theta_ge_of_le d.hr₀ (hw.1.trans hzrm.le)
      have hnorm : d.r₀ < morseNorm 5 (d.χ.symm (F.flow t x)) := by
        by_contra hle
        push Not at hle
        exact hcon t ht.1 (d.mem_image_of_symm_mem (hOball (hODE t ht)) hle)
      have h1 : d.r₀ ^ 2 ≤ morseNorm 5 (d.χ.symm (F.flow t x)) ^ 2 :=
        pow_le_pow_left₀ d.hr₀.le hnorm.le 2
      exact mul_le_mul hθ h1 (sq_nonneg _) (ModelField.theta_pos d.hr₀ _).le
    have hlin := ModelField.nf_le_linear_of_rate d.hk (g p) hγ hrate T (right_mem_Icc.2 hTpos.le)
    have hγ0 : d.χ.symm (F.flow 0 x) = z := by
      rw [F.flow_zero, hx, d.χ.left_inv (d.hsrc z hzR)]
    rw [hγ0, hz.1] at hlin
    have hwT : d.χ.symm (F.flow T x) ∈ {w | morseNorm 5 w ≤ morseNorm 5 z ∧ negPart d.hk w = 0} :=
      d.symm_mem hsubR' (hstay T hTpos.le)
    have hge : g p ≤ morseNormalForm d.hk (g p) (d.χ.symm (F.flow T x)) := by
      rw [morseNormalForm_split, hwT.2, norm_zero]
      nlinarith [sq_nonneg ‖posPart d.hk (d.χ.symm (F.flow T x))‖]
    have hTm : m * T = ε + m := by rw [hT]; field_simp
    nlinarith
  · have hball : 2 * ε + 2 * ‖posPart d.hk z‖ ^ 2 < D.rm p hp ^ 2 := by rw [hv2]; linarith
    have hlevel : g p - ε ≤ morseNormalForm d.hk (g p) z := by rw [hz.1]; linarith
    obtain ⟨t, ht0, hft, hstay, -⟩ := F.exists_exit_desc hf hp hε hball hu0 hlevel
    set B := 2 * ε + 2 * ‖posPart d.hk z‖ ^ 2 with hB
    have hSsub : {w : Fin 5 → ℝ | morseNorm 5 w ^ 2 ≤ B} ⊆ {w | morseNorm 5 w < D.rm p hp} :=
      fun w hw => lt_of_pow_lt_pow_left₀ 2 hrm0.le (lt_of_le_of_lt hw hball)
    have hODE : ∀ u ∈ Icc 0 t, F.flow u x ∈ d.χ '' {w | morseNorm 5 w < D.rm p hp} :=
      fun u hu => image_mono hSsub (hstay u hu)
    have hγ := F.hasDerivAt_symm_flow_Icc hp hODE
    have hγ0 : d.χ.symm (F.flow 0 x) = z := by
      rw [F.flow_zero, hx, d.χ.left_inv (d.hsrc z hzR)]
    set φ : ℝ → ℝ := fun u => g (F.flow u x) with hg
    have hgc : Continuous φ := hf.continuous.comp (F.continuous_flow_curve x)
    have hg0 : φ 0 = g p + ε := by simp [hg, hfx]
    have hgt : φ t = g p - ε := hft
    obtain ⟨t', ht', hgt'⟩ : ∃ t' ∈ Icc 0 t, φ t' = g p :=
      intermediate_value_Icc' ht0 hgc.continuousOn ⟨by rw [hgt]; linarith, by rw [hg0]; linarith⟩
    refine ⟨t', ht'.1, ?_⟩
    have hprod := ModelField.normSq_negPart_mul_posPart_const d.hk hγ t' ht'
    rw [hγ0] at hprod
    have heO := hODE t' ht'
    have hfe : g (F.flow t' x) = morseNormalForm d.hk (g p) (d.χ.symm (F.flow t' x)) :=
      d.f_eq_nf_symm (hOle heO)
    have hbal : ‖negPart d.hk (d.χ.symm (F.flow t' x))‖ ^ 2 =
        ‖posPart d.hk (d.χ.symm (F.flow t' x))‖ ^ 2 := by
      have := hgt'
      rw [hg] at this
      simp only at this
      rw [hfe, morseNormalForm_split] at this
      linarith
    have h4 := hz.2
    rw [hbal] at hprod
    have hle : ‖posPart d.hk (d.χ.symm (F.flow t' x))‖ ^ 2 ≤ d.r₀ ^ 2 / 2 := by
      have h1 : (‖posPart d.hk (d.χ.symm (F.flow t' x))‖ ^ 2) ^ 2 ≤ (d.r₀ ^ 2 / 2) ^ 2 := by
        rw [← hprod] at h4
        nlinarith
      exact (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) two_ne_zero).1 h1
    have hmn : morseNorm 5 (d.χ.symm (F.flow t' x)) ≤ d.r₀ := by
      refine MorseNormalChart.morseNorm_le_of_sq_le d.hr₀.le ?_
      rw [morseNorm_sq_eq_negPart_add_posPart d.hk, hbal]
      linarith
    exact d.mem_image_of_symm_mem (hOball heO) hmn

theorem exists_flow_mem_closedSmallBall_of_mem_leftTube (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {p : (CappedCylinder (U:Set P))}
    (hp : p ∈ crit) {ε : ℝ} (hε : 0 < ε) (hr₀ : (D.chart p hp).r₀ ^ 2 < 2 * ε)
    (hrm : 8 * ε < D.rm p hp ^ 2) {z : Fin 5 → ℝ}
    (hz : z ∈ (D.chart p hp).leftTube ε (D.chart p hp).r₀) :
    ∃ t, t ≤ 0 ∧ F.flow t ((D.chart p hp).χ z) ∈ D.closedSmallBall p hp := by
  set d := D.chart p hp with hd
  set x := d.χ z with hx
  have hr₀pos := d.hr₀
  have hrm0 := D.rm_pos p hp
  have hv2 := d.normSq_posPart_le_of_mem_leftTube hε hz
  have hu2 := d.normSq_negPart_of_mem_leftTube hz
  have hv2' : ‖posPart d.hk z‖ ^ 2 < ε / 2 := by
    have : d.r₀ ^ 4 / (8 * ε) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : d.r₀ ^ 4 = d.r₀ ^ 2 * d.r₀ ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg d.r₀]
    linarith
  have hzsq : morseNorm 5 z ^ 2 < 3 * ε := by
    rw [morseNorm_sq_eq_negPart_add_posPart d.hk, hu2]; linarith
  have hzrm : morseNorm 5 z < D.rm p hp := by
    apply lt_of_pow_lt_pow_left₀ 2 hrm0.le; linarith
  have hzR : morseNorm 5 z ≤ d.R := hzrm.le.trans (D.hrm p hp).2
  have hfx : g x = g p - ε := by rw [hx, d.hnorm z hzR]; exact hz.1
  have hOball := D.modelBall_subset_image_ball p hp
  have hOle := D.modelBall_subset_image_le p hp
  by_cases hv0 : posPart d.hk z = 0
  · have hstay : ∀ t, t ≤ 0 → F.flow t x ∈ d.χ ''
        {w | morseNorm 5 w ≤ morseNorm 5 z ∧ posPart d.hk w = 0} :=
      fun t ht => F.flow_mem_of_posPart_eq_zero hp hzrm hv0 ht
    have hsubrm : {w | morseNorm 5 w ≤ morseNorm 5 z ∧ posPart d.hk w = 0} ⊆
        {w | morseNorm 5 w < D.rm p hp} := fun w hw => hw.1.trans_lt hzrm
    have hsubR' := hsubrm.trans (d.lt_subset_ball (D.rm_lt_R' p hp).le)
    set θ₀ : ℝ := (D.rm p hp ^ 2 + d.r₀ ^ 2)⁻¹ with hθ₀
    have hθ₀pos : 0 < θ₀ := by positivity
    set m := θ₀ * d.r₀ ^ 2 with hm
    have hmpos : 0 < m := by positivity
    set T := ε / m + 1 with hT
    have hTpos : 0 < T := by have := div_pos hε hmpos; linarith
    by_contra hcon
    push Not at hcon
    have hODE : ∀ t ∈ Icc (-T) 0, F.flow t x ∈ d.χ '' {w | morseNorm 5 w < D.rm p hp} :=
      fun t ht => image_mono (fun w hw => lt_of_le_of_lt hw.1 hzrm) (hstay t ht.2)
    have hγ := F.hasDerivAt_symm_flow_Icc hp hODE
    have hrate : ∀ t ∈ Icc (-T) 0, m ≤ ModelField.theta d.r₀ (d.χ.symm (F.flow t x)) *
        morseNorm 5 (d.χ.symm (F.flow t x)) ^ 2 := by
      intro t ht
      have hmem := hstay t ht.2
      have hw : d.χ.symm (F.flow t x) ∈ {w | morseNorm 5 w ≤ morseNorm 5 z ∧ posPart d.hk w = 0} :=
        d.symm_mem hsubR' hmem
      have hθ : θ₀ ≤ ModelField.theta d.r₀ (d.χ.symm (F.flow t x)) :=
        ModelField.theta_ge_of_le d.hr₀ (hw.1.trans hzrm.le)
      have hnorm : d.r₀ < morseNorm 5 (d.χ.symm (F.flow t x)) := by
        by_contra hle
        push Not at hle
        exact hcon t ht.2 (d.mem_image_of_symm_mem (hOball (hODE t ht)) hle)
      have h1 : d.r₀ ^ 2 ≤ morseNorm 5 (d.χ.symm (F.flow t x)) ^ 2 :=
        pow_le_pow_left₀ d.hr₀.le hnorm.le 2
      exact mul_le_mul hθ h1 (sq_nonneg _) (ModelField.theta_pos d.hr₀ _).le
    have hlin := ModelField.nf_le_linear_of_rate d.hk (g p) hγ hrate 0
      (right_mem_Icc.2 (by linarith))
    have hγ0 : d.χ.symm (F.flow 0 x) = z := by
      rw [F.flow_zero, hx, d.χ.left_inv (d.hsrc z hzR)]
    rw [hγ0, hz.1] at hlin
    have hwT : d.χ.symm (F.flow (-T) x) ∈
        {w | morseNorm 5 w ≤ morseNorm 5 z ∧ posPart d.hk w = 0} :=
      d.symm_mem hsubR' (hstay (-T) (by linarith))
    have hle : morseNormalForm d.hk (g p) (d.χ.symm (F.flow (-T) x)) ≤ g p := by
      rw [morseNormalForm_split, hwT.2, norm_zero]
      nlinarith [sq_nonneg ‖negPart d.hk (d.χ.symm (F.flow (-T) x))‖]
    have hTm : m * T = ε + m := by rw [hT]; field_simp
    nlinarith
  · have hball : 2 * ε + 2 * ‖negPart d.hk z‖ ^ 2 < D.rm p hp ^ 2 := by rw [hu2]; linarith
    have hlevel : morseNormalForm d.hk (g p) z ≤ g p + ε := by rw [hz.1]; linarith
    obtain ⟨t, ht0, hft, hstay, -⟩ := F.exists_exit_asc hf hp hε hball hv0 hlevel
    set B := 2 * ε + 2 * ‖negPart d.hk z‖ ^ 2 with hB
    have hSsub : {w : Fin 5 → ℝ | morseNorm 5 w ^ 2 ≤ B} ⊆ {w | morseNorm 5 w < D.rm p hp} :=
      fun w hw => lt_of_pow_lt_pow_left₀ 2 hrm0.le (lt_of_le_of_lt hw hball)
    have hODE : ∀ u ∈ Icc (-t) 0, F.flow u x ∈ d.χ '' {w | morseNorm 5 w < D.rm p hp} :=
      fun u hu => image_mono hSsub (hstay u hu)
    have hγ := F.hasDerivAt_symm_flow_Icc hp hODE
    have hγ0 : d.χ.symm (F.flow 0 x) = z := by
      rw [F.flow_zero, hx, d.χ.left_inv (d.hsrc z hzR)]
    set φ : ℝ → ℝ := fun u => g (F.flow u x) with hg
    have hgc : Continuous φ := hf.continuous.comp (F.continuous_flow_curve x)
    have hg0 : φ 0 = g p - ε := by simp [hg, hfx]
    have hgt : φ (-t) = g p + ε := hft
    obtain ⟨t', ht', hgt'⟩ : ∃ t' ∈ Icc (-t) 0, φ t' = g p :=
      intermediate_value_Icc' (by linarith) hgc.continuousOn
        ⟨by rw [hg0]; linarith, by rw [hgt]; linarith⟩
    refine ⟨t', ht'.2, ?_⟩
    have hprod := ModelField.normSq_negPart_mul_posPart_const d.hk hγ
    have hprod0 := hprod 0 (right_mem_Icc.2 (by linarith))
    have hprodt := hprod t' ht'
    rw [hγ0] at hprod0
    rw [← hprod0] at hprodt
    have heO := hODE t' ht'
    have hfe : g (F.flow t' x) = morseNormalForm d.hk (g p) (d.χ.symm (F.flow t' x)) :=
      d.f_eq_nf_symm (hOle heO)
    have hbal : ‖negPart d.hk (d.χ.symm (F.flow t' x))‖ ^ 2 =
        ‖posPart d.hk (d.χ.symm (F.flow t' x))‖ ^ 2 := by
      have := hgt'
      rw [hg] at this
      simp only at this
      rw [hfe, morseNormalForm_split] at this
      linarith
    have h4 := hz.2
    rw [hbal] at hprodt
    have hle : ‖posPart d.hk (d.χ.symm (F.flow t' x))‖ ^ 2 ≤ d.r₀ ^ 2 / 2 := by
      have h1 : (‖posPart d.hk (d.χ.symm (F.flow t' x))‖ ^ 2) ^ 2 ≤ (d.r₀ ^ 2 / 2) ^ 2 := by
        rw [← hprodt] at h4
        nlinarith
      exact (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) two_ne_zero).1 h1
    have hmn : morseNorm 5 (d.χ.symm (F.flow t' x)) ≤ d.r₀ := by
      refine MorseNormalChart.morseNorm_le_of_sq_le d.hr₀.le ?_
      rw [morseNorm_sq_eq_negPart_add_posPart d.hk, hbal]
      linarith
    exact d.mem_image_of_symm_mem (hOball heO) hmn

omit [T2Space P] in
theorem mfderiv_V_eq_zero_of_eventually_const {φ : (CappedCylinder (U:Set P)) → ℝ} {x : (CappedCylinder (U:Set P))}
    (hg : MDifferentiableAt fiveModel 𝓘(ℝ, ℝ) φ x) (h : ∀ᶠ s in 𝓝 (0 : ℝ), φ (F.flow s x) = φ x) :
    (mfderiv fiveModel 𝓘(ℝ, ℝ) φ x) (D.V x) = 0 := by
  have hγ := F.integral x
  have hg' : MDifferentiableAt fiveModel 𝓘(ℝ, ℝ) φ (F.flow 0 x) := by rw [F.flow_zero]; exact hg
  have hcomp := HasMFDerivAt.comp (0 : ℝ) hg'.hasMFDerivAt (hγ 0)
  have hfd := hasMFDerivAt_iff_hasFDerivAt.1 hcomp
  set a : ℝ := (mfderiv fiveModel 𝓘(ℝ, ℝ) φ (F.flow 0 x)) (D.V (F.flow 0 x)) with ha
  have hDl : (mfderiv fiveModel 𝓘(ℝ, ℝ) φ (F.flow 0 x)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (D.V (F.flow 0 x))) = ContinuousLinearMap.toSpanSingleton ℝ a := by
    apply ContinuousLinearMap.ext
    intro r
    change (mfderiv fiveModel 𝓘(ℝ, ℝ) φ (F.flow 0 x)) (((1 : ℝ →L[ℝ] ℝ) r) • D.V (F.flow 0 x)) = r • a
    rw [map_smul]
    rfl
  have hfd' : HasDerivAt (φ ∘ fun s => F.flow s x) a 0 :=
    hasDerivAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv hDl)
  have hconst : HasDerivAt (φ ∘ fun s => F.flow s x) 0 0 := by
    refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const (0 : ℝ) (φ x)) ?_
    filter_upwards [h] with s hs
    simp [Function.comp, hs]
  have key : (mfderiv fiveModel 𝓘(ℝ, ℝ) φ (F.flow 0 x)) (D.V (F.flow 0 x)) = 0 := hfd'.unique hconst
  rw [F.flow_zero] at key
  exact key

theorem exists_flow_mem_closedSmallBall_of_mem_thick (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {p : (CappedCylinder (U:Set P))}
    (hp : p ∈ crit) {ε c : ℝ} (hε : 0 < ε) (hr₀ : (D.chart p hp).r₀ ^ 2 < 2 * ε)
    (hrm : 8 * ε < D.rm p hp ^ 2) {x : (CappedCylinder (U:Set P))} (hx : x ∈ F.thick p hp ε c (D.chart p hp).r₀) :
    ∃ t, F.flow t x ∈ D.closedSmallBall p hp := by
  unfold thick at hx
  split_ifs at hx
  · obtain ⟨w, ⟨z, hz, rfl⟩, rfl⟩ := hx
    obtain ⟨t, -, ht⟩ := F.exists_flow_mem_closedSmallBall_of_mem_rightTube hf hp hε hr₀ hrm hz
    refine ⟨t - (g p + ε - c), ?_⟩
    rw [F.add, add_sub_cancel]
    exact ht
  · obtain ⟨w, ⟨z, hz, rfl⟩, rfl⟩ := hx
    obtain ⟨t, -, ht⟩ := F.exists_flow_mem_closedSmallBall_of_mem_leftTube hf hp hε hr₀ hrm hz
    refine ⟨t - (g p - ε - c), ?_⟩
    rw [F.add, add_sub_cancel]
    exact ht

theorem π_mem_thick (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {p : (CappedCylinder (U:Set P))} (hp : p ∈ crit) {ε c r : ℝ}
    (hε : 0 < ε) (hr : r ^ 2 ≤ 2 * ε) (hrm : 6 * ε < D.rm p hp ^ 2) (hc : c ∈ Icc a b)
    (hcU : ∀ y ∈ D.smallBall p hp, g y ≠ c)
    (hcε : (g p < c → g p + ε < c) ∧ (c < g p → c < g p - ε))
    {x : (CappedCylinder (U:Set P))} (hx : x ∈ F.regularFlowDomain c) (hmem : x ∈ F.throughBall p hp r c) :
    F.π c x ∈ F.thick p hp ε c r := by
  obtain ⟨-, s, hs, hmem⟩ := hmem
  unfold thick
  split_ifs with hlt
  · exact F.π_mem_rightThick hf hp hε hr hrm hc (hcε.1 hlt) hx hs hmem
  · have hne : g p ≠ c := hcU p (D.p_mem_smallBall p hp)
    have hgt : c < g p := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)
    exact F.π_mem_leftThick hf hp hε hr hrm hc (hcε.2 hgt) hx hs hmem

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
