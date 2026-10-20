import NativeModelFlowConfinement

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

theorem exists_exit_desc (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {q : CappedCylinder (U:Set P)} (hq : q ∈ crit) {ε : ℝ}
    (hε : 0 < ε) {y : Fin 5 → ℝ}
    (hball : 2 * ε + 2 * ‖posPart (D.chart q hq).hk y‖ ^ 2 < D.rm q hq ^ 2)
    (hu : negPart (D.chart q hq).hk y ≠ 0)
    (hlevel : g q - ε ≤ morseNormalForm (D.chart q hq).hk (g q) y) :
    ∃ t, 0 ≤ t ∧ g (F.flow t ((D.chart q hq).χ y)) = g q - ε ∧
      (∀ s ∈ Icc 0 t, F.flow s ((D.chart q hq).χ y) ∈ (D.chart q hq).χ ''
        {z | morseNorm 5 z ^ 2 ≤ 2 * ε + 2 * ‖posPart (D.chart q hq).hk y‖ ^ 2}) ∧
      2 * ε * ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm
        (F.flow t ((D.chart q hq).χ y)))‖ ^ 2 ≤
        ‖negPart (D.chart q hq).hk y‖ ^ 2 * ‖posPart (D.chart q hq).hk y‖ ^ 2 := by
  set x := (D.chart q hq).χ y with hx
  set B := 2 * ε + 2 * ‖posPart (D.chart q hq).hk y‖ ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set S : Set (Fin 5 → ℝ) := {z | morseNorm 5 z ^ 2 ≤ B} with hS
  set O := (D.chart q hq).χ '' {z | morseNorm 5 z < D.rm q hq} with hO
  have hOopen : IsOpen O := D.isOpen_modelBall q hq
  have hrm := D.rm_pos q hq
  have hrmR' := D.rm_lt_R' q hq
  have hSsub : S ⊆ {z | morseNorm 5 z < D.rm q hq} := fun z hz =>
    lt_of_pow_lt_pow_left₀ 2 hrm.le (lt_of_le_of_lt hz hball)
  have hSsub' : S ⊆ {z | morseNorm 5 z ≤ Real.sqrt B} := fun z hz =>
    MorseNormalChart.morseNorm_le_sqrt_of_sq_le hz
  have hSclosed : IsClosed S := isClosed_le (continuous_morseNorm.pow 2) continuous_const
  have hSK : IsCompact ((D.chart q hq).χ '' S) :=
    (D.chart q hq).isCompact_image_of_subset
      ((isCompact_morseNorm_le _).of_isClosed_subset hSclosed hSsub')
      (((Real.sqrt_lt' hrm).2 hball).trans hrmR') hSsub'
  have hKO : (D.chart q hq).χ '' S ⊆ O := image_mono hSsub
  have hOball := D.modelBall_subset_image_ball q hq
  have hOle := D.modelBall_subset_image_le q hq
  set φ : ℝ → ℝ := fun s => g (F.flow s x) with hg
  have hgc : Continuous φ := hf.continuous.comp (F.continuous_flow_curve x)
  have hganti : Antitone φ := F.f_flow_antitone hf x
  have hnf : ∀ s, F.flow s x ∈ O →
      φ s = morseNormalForm (D.chart q hq).hk (g q) ((D.chart q hq).χ.symm (F.flow s x)) :=
    fun s hs => (D.chart q hq).f_eq_nf_symm (hOle hs)
  have hyS : y ∈ S := by
    change morseNorm 5 y ^ 2 ≤ B
    rw [morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk]
    rw [morseNormalForm_split] at hlevel
    linarith
  have hγ0 : (D.chart q hq).χ.symm (F.flow 0 x) = y := by
    rw [F.flow_zero, hx, (D.chart q hq).χ.left_inv
      ((D.chart q hq).hball (mem_ball_of_morseNorm_lt ((hSsub hyS).trans hrmR')))]
  have hsymmS : ∀ s, F.flow s x ∈ (D.chart q hq).χ '' S →
      morseNorm 5 ((D.chart q hq).χ.symm (F.flow s x)) ^ 2 ≤ B :=
    fun s hs => (D.chart q hq).symm_mem (hSsub.trans ((D.chart q hq).lt_subset_ball hrmR'.le)) hs
  have claim1 : ∀ T, 0 ≤ T → (∀ s ∈ Icc 0 T, g q - ε ≤ φ s) →
      ∀ s ∈ Icc 0 T, F.flow s x ∈ (D.chart q hq).χ '' S := by
    intro T hT hlev
    have hQc : IsClosed {s : ℝ | F.flow s x ∈ (D.chart q hq).χ '' S} :=
      hSK.isClosed.preimage (F.continuous_flow_curve x)
    have _ := hT
    refine Icc_subset_of_isClosed_of_step hQc ?_ ?_
    · change F.flow 0 x ∈ (D.chart q hq).χ '' S
      rw [F.flow_zero]; exact ⟨y, hyS, rfl⟩
    · intro t ht hIcc
      have htO : F.flow t x ∈ O := hKO (hIcc (right_mem_Icc.2 ht.1))
      obtain ⟨δ, hδ, hδO⟩ := F.exists_Icc_flow_mem_open hOopen htO
      refine mem_nhdsGT_iff_exists_Ioc_subset.2 ⟨min (t + δ) T, ?_, fun s hs => ?_⟩
      · change t < min (t + δ) T
        exact lt_min (by linarith) ht.2
      change F.flow s x ∈ (D.chart q hq).χ '' S
      have hs0 : 0 ≤ s := ht.1.trans hs.1.le
      have hsT : s ≤ T := hs.2.trans (min_le_right _ _)
      have hODE : ∀ u ∈ Icc 0 s, F.flow u x ∈ O := fun u hu => by
        rcases le_or_gt u t with h | h
        · exact hKO (hIcc ⟨hu.1, h⟩)
        · exact hδO u ⟨by linarith, hu.2.trans (hs.2.trans (min_le_left _ _))⟩
      have hγ := F.hasDerivAt_symm_flow_Icc hq hODE
      have hv : ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (F.flow s x))‖ ^ 2 ≤
          ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (F.flow 0 x))‖ ^ 2 :=
        ModelField.normSq_posPart_antitoneOn (D.chart q hq).hk (D.chart q hq).hr₀ hγ
          (left_mem_Icc.2 hs0) (right_mem_Icc.2 hs0) hs0
      rw [hγ0] at hv
      have hlev_s := hlev s ⟨hs0, hsT⟩
      rw [hnf s (hODE s (right_mem_Icc.2 hs0)), morseNormalForm_split] at hlev_s
      refine (D.chart q hq).mem_image_of_symm_mem (hOball (hODE s (right_mem_Icc.2 hs0))) ?_
      change morseNorm 5 ((D.chart q hq).χ.symm (F.flow s x)) ^ 2 ≤ B
      rw [morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk]
      linarith
  set θ₀ : ℝ := (B + (D.chart q hq).r₀ ^ 2)⁻¹ with hθ₀
  have hr₀ := (D.chart q hq).hr₀
  have hθ₀pos : 0 < θ₀ := by positivity
  have hθ : ∀ z : Fin 5 → ℝ, morseNorm 5 z ^ 2 ≤ B → θ₀ ≤ ModelField.theta (D.chart q hq).r₀ z := by
    intro z hz
    have := ModelField.theta_ge_of_le (D.chart q hq).hr₀
      (MorseNormalChart.morseNorm_le_sqrt_of_sq_le hz)
    rwa [Real.sq_sqrt hB0] at this
  have hU₀pos : 0 < ‖negPart (D.chart q hq).hk y‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
  have hθU : 0 < θ₀ * ‖negPart (D.chart q hq).hk y‖ ^ 2 := mul_pos hθ₀pos hU₀pos
  set T := (morseNormalForm (D.chart q hq).hk (g q) y - (g q - ε)) /
    (θ₀ * ‖negPart (D.chart q hq).hk y‖ ^ 2) + 1 with hT
  have hTpos : 0 < T := by
    have : 0 ≤ (morseNormalForm (D.chart q hq).hk (g q) y - (g q - ε)) /
        (θ₀ * ‖negPart (D.chart q hq).hk y‖ ^ 2) :=
      div_nonneg (by linarith) hθU.le
    linarith
  have hdrop : ∃ u₁ ∈ Icc 0 T, φ u₁ < g q - ε := by
    by_contra hcon
    push Not at hcon
    have hK' := claim1 T hTpos.le hcon
    have hODE : ∀ u ∈ Icc 0 T, F.flow u x ∈ O := fun u hu => hKO (hK' u hu)
    have hγ := F.hasDerivAt_symm_flow_Icc hq hODE
    have hθ' : ∀ u ∈ Icc 0 T,
        θ₀ ≤ ModelField.theta (D.chart q hq).r₀ ((D.chart q hq).χ.symm (F.flow u x)) :=
      fun u hu => hθ _ (hsymmS u (hK' u hu))
    have hlin := ModelField.nf_le_linear (D.chart q hq).hk (g q) (D.chart q hq).hr₀ hθ₀pos.le
      hγ hθ' T (right_mem_Icc.2 hTpos.le)
    simp only [hγ0, sub_zero] at hlin
    have hcT := hcon T (right_mem_Icc.2 hTpos.le)
    rw [hnf T (hODE T (right_mem_Icc.2 hTpos.le))] at hcT
    have hTeq : θ₀ * ‖negPart (D.chart q hq).hk y‖ ^ 2 * T =
        morseNormalForm (D.chart q hq).hk (g q) y - (g q - ε) +
          θ₀ * ‖negPart (D.chart q hq).hk y‖ ^ 2 := by
      rw [hT]; field_simp
    nlinarith
  obtain ⟨u₁, hu₁, hu₁lt⟩ := hdrop
  have hg0 : g q - ε ≤ φ 0 := by
    rw [hnf 0 (hKO ⟨y, hyS, by rw [F.flow_zero]⟩), hγ0]; exact hlevel
  obtain ⟨t, ht, hgt⟩ : ∃ t ∈ Icc 0 u₁, φ t = g q - ε :=
    intermediate_value_Icc' hu₁.1 hgc.continuousOn ⟨hu₁lt.le, hg0⟩
  have hlev : ∀ s ∈ Icc 0 t, g q - ε ≤ φ s := fun s hs => by
    rw [← hgt]; exact hganti hs.2
  have hK' := claim1 t ht.1 hlev
  refine ⟨t, ht.1, hgt, hK', ?_⟩
  have hODE : ∀ u ∈ Icc 0 t, F.flow u x ∈ O := fun u hu => hKO (hK' u hu)
  have hγ := F.hasDerivAt_symm_flow_Icc hq hODE
  have hprod := ModelField.normSq_negPart_mul_posPart_const (D.chart q hq).hk hγ t
    (right_mem_Icc.2 ht.1)
  simp only [hγ0] at hprod
  have hgt' := hgt
  rw [hnf t (hODE t (right_mem_Icc.2 ht.1)), morseNormalForm_split] at hgt'
  have hut : ‖negPart (D.chart q hq).hk ((D.chart q hq).χ.symm (F.flow t x))‖ ^ 2 =
      2 * ε + ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (F.flow t x))‖ ^ 2 := by linarith
  rw [hut] at hprod
  nlinarith [sq_nonneg (‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (F.flow t x))‖ ^ 2)]

theorem exists_exit_asc (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {p : CappedCylinder (U:Set P)} (hp : p ∈ crit) {ε : ℝ}
    (hε : 0 < ε) {y : Fin 5 → ℝ}
    (hball : 2 * ε + 2 * ‖negPart (D.chart p hp).hk y‖ ^ 2 < D.rm p hp ^ 2)
    (hv : posPart (D.chart p hp).hk y ≠ 0)
    (hlevel : morseNormalForm (D.chart p hp).hk (g p) y ≤ g p + ε) :
    ∃ t, 0 ≤ t ∧ g (F.flow (-t) ((D.chart p hp).χ y)) = g p + ε ∧
      (∀ s ∈ Icc (-t) 0, F.flow s ((D.chart p hp).χ y) ∈ (D.chart p hp).χ ''
        {z | morseNorm 5 z ^ 2 ≤ 2 * ε + 2 * ‖negPart (D.chart p hp).hk y‖ ^ 2}) ∧
      2 * ε * ‖negPart (D.chart p hp).hk ((D.chart p hp).χ.symm
        (F.flow (-t) ((D.chart p hp).χ y)))‖ ^ 2 ≤
        ‖negPart (D.chart p hp).hk y‖ ^ 2 * ‖posPart (D.chart p hp).hk y‖ ^ 2 := by
  set x := (D.chart p hp).χ y with hx
  set B := 2 * ε + 2 * ‖negPart (D.chart p hp).hk y‖ ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set S : Set (Fin 5 → ℝ) := {z | morseNorm 5 z ^ 2 ≤ B} with hS
  set O := (D.chart p hp).χ '' {z | morseNorm 5 z < D.rm p hp} with hO
  have hOopen : IsOpen O := D.isOpen_modelBall p hp
  have hrm := D.rm_pos p hp
  have hrmR' := D.rm_lt_R' p hp
  have hSsub : S ⊆ {z | morseNorm 5 z < D.rm p hp} := fun z hz =>
    lt_of_pow_lt_pow_left₀ 2 hrm.le (lt_of_le_of_lt hz hball)
  have hSsub' : S ⊆ {z | morseNorm 5 z ≤ Real.sqrt B} := fun z hz =>
    MorseNormalChart.morseNorm_le_sqrt_of_sq_le hz
  have hSclosed : IsClosed S := isClosed_le (continuous_morseNorm.pow 2) continuous_const
  have hSK : IsCompact ((D.chart p hp).χ '' S) :=
    (D.chart p hp).isCompact_image_of_subset
      ((isCompact_morseNorm_le _).of_isClosed_subset hSclosed hSsub')
      (((Real.sqrt_lt' hrm).2 hball).trans hrmR') hSsub'
  have hKO : (D.chart p hp).χ '' S ⊆ O := image_mono hSsub
  have hOball := D.modelBall_subset_image_ball p hp
  have hOle := D.modelBall_subset_image_le p hp
  set φ : ℝ → ℝ := fun s => g (F.flow s x) with hg
  have hgc : Continuous φ := hf.continuous.comp (F.continuous_flow_curve x)
  have hganti : Antitone φ := F.f_flow_antitone hf x
  have hnf : ∀ s, F.flow s x ∈ O →
      φ s = morseNormalForm (D.chart p hp).hk (g p) ((D.chart p hp).χ.symm (F.flow s x)) :=
    fun s hs => (D.chart p hp).f_eq_nf_symm (hOle hs)
  have hyS : y ∈ S := by
    change morseNorm 5 y ^ 2 ≤ B
    rw [morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk]
    rw [morseNormalForm_split] at hlevel
    linarith
  have hγ0 : (D.chart p hp).χ.symm (F.flow 0 x) = y := by
    rw [F.flow_zero, hx, (D.chart p hp).χ.left_inv
      ((D.chart p hp).hball (mem_ball_of_morseNorm_lt ((hSsub hyS).trans hrmR')))]
  have hsymmS : ∀ s, F.flow s x ∈ (D.chart p hp).χ '' S →
      morseNorm 5 ((D.chart p hp).χ.symm (F.flow s x)) ^ 2 ≤ B :=
    fun s hs => (D.chart p hp).symm_mem (hSsub.trans ((D.chart p hp).lt_subset_ball hrmR'.le)) hs
  have claim1 : ∀ T, 0 ≤ T → (∀ s ∈ Icc (-T) 0, φ s ≤ g p + ε) →
      ∀ s ∈ Icc (-T) 0, F.flow s x ∈ (D.chart p hp).χ '' S := by
    intro T hT hlev
    have hQc : IsClosed {s : ℝ | F.flow s x ∈ (D.chart p hp).χ '' S} :=
      hSK.isClosed.preimage (F.continuous_flow_curve x)
    have _ := hT
    refine Icc_neg_subset_of_isClosed_of_step hQc ?_ ?_
    · change F.flow 0 x ∈ (D.chart p hp).χ '' S
      rw [F.flow_zero]; exact ⟨y, hyS, rfl⟩
    · intro t ht hIcc
      have htO : F.flow t x ∈ O := hKO (hIcc (left_mem_Icc.2 ht.2))
      obtain ⟨δ, hδ, hδO⟩ := F.exists_Icc_flow_mem_open hOopen htO
      refine mem_nhdsLT_iff_exists_Ico_subset.2 ⟨max (t - δ) (-T), ?_, fun s hs => ?_⟩
      · change max (t - δ) (-T) < t
        exact max_lt (by linarith) ht.1
      change F.flow s x ∈ (D.chart p hp).χ '' S
      have hs0 : s ≤ 0 := hs.2.le.trans ht.2
      have hsT : -T ≤ s := (le_max_right _ _).trans hs.1
      have hODE : ∀ u ∈ Icc s 0, F.flow u x ∈ O := fun u hu => by
        rcases le_or_gt t u with h | h
        · exact hKO (hIcc ⟨h, hu.2⟩)
        · exact hδO u ⟨(le_max_left _ _).trans (hs.1.trans hu.1), by linarith⟩
      have hγ := F.hasDerivAt_symm_flow_Icc hp hODE
      have hu' : ‖negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (F.flow s x))‖ ^ 2 ≤
          ‖negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (F.flow 0 x))‖ ^ 2 :=
        ModelField.normSq_negPart_monotoneOn (D.chart p hp).hk (D.chart p hp).hr₀ hγ
          (left_mem_Icc.2 hs0) (right_mem_Icc.2 hs0) hs0
      rw [hγ0] at hu'
      have hlev_s := hlev s ⟨hsT, hs0⟩
      rw [hnf s (hODE s (left_mem_Icc.2 hs0)), morseNormalForm_split] at hlev_s
      refine (D.chart p hp).mem_image_of_symm_mem (hOball (hODE s (left_mem_Icc.2 hs0))) ?_
      change morseNorm 5 ((D.chart p hp).χ.symm (F.flow s x)) ^ 2 ≤ B
      rw [morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk]
      linarith
  set θ₀ : ℝ := (B + (D.chart p hp).r₀ ^ 2)⁻¹ with hθ₀
  have hr₀ := (D.chart p hp).hr₀
  have hθ₀pos : 0 < θ₀ := by positivity
  have hθ : ∀ z : Fin 5 → ℝ, morseNorm 5 z ^ 2 ≤ B → θ₀ ≤ ModelField.theta (D.chart p hp).r₀ z := by
    intro z hz
    have := ModelField.theta_ge_of_le (D.chart p hp).hr₀
      (MorseNormalChart.morseNorm_le_sqrt_of_sq_le hz)
    rwa [Real.sq_sqrt hB0] at this
  have hV₀pos : 0 < ‖posPart (D.chart p hp).hk y‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  have hθV : 0 < θ₀ * ‖posPart (D.chart p hp).hk y‖ ^ 2 := mul_pos hθ₀pos hV₀pos
  set T := (g p + ε - morseNormalForm (D.chart p hp).hk (g p) y) /
    (θ₀ * ‖posPart (D.chart p hp).hk y‖ ^ 2) + 1 with hT
  have hTpos : 0 < T := by
    have : 0 ≤ (g p + ε - morseNormalForm (D.chart p hp).hk (g p) y) /
        (θ₀ * ‖posPart (D.chart p hp).hk y‖ ^ 2) :=
      div_nonneg (by linarith) hθV.le
    linarith
  have hdrop : ∃ u₁ ∈ Icc (-T) 0, g p + ε < φ u₁ := by
    by_contra hcon
    push Not at hcon
    have hK' := claim1 T hTpos.le hcon
    have hODE : ∀ u ∈ Icc (-T) 0, F.flow u x ∈ O := fun u hu => hKO (hK' u hu)
    have hγ := F.hasDerivAt_symm_flow_Icc hp hODE
    have hθ' : ∀ u ∈ Icc (-T) 0,
        θ₀ ≤ ModelField.theta (D.chart p hp).r₀ ((D.chart p hp).χ.symm (F.flow u x)) :=
      fun u hu => hθ _ (hsymmS u (hK' u hu))
    have hlin := ModelField.nf_ge_linear (D.chart p hp).hk (g p) (D.chart p hp).hr₀ hθ₀pos.le
      hγ hθ' (by linarith)
    simp only [hγ0, sub_neg_eq_add, zero_add] at hlin
    have hcT := hcon (-T) (left_mem_Icc.2 (by linarith))
    rw [hnf (-T) (hODE (-T) (left_mem_Icc.2 (by linarith)))] at hcT
    have hTeq : θ₀ * ‖posPart (D.chart p hp).hk y‖ ^ 2 * T =
        g p + ε - morseNormalForm (D.chart p hp).hk (g p) y +
          θ₀ * ‖posPart (D.chart p hp).hk y‖ ^ 2 := by
      rw [hT]; field_simp
    nlinarith
  obtain ⟨u₁, hu₁, hu₁lt⟩ := hdrop
  have hg0 : φ 0 ≤ g p + ε := by
    rw [hnf 0 (hKO ⟨y, hyS, by rw [F.flow_zero]⟩), hγ0]; exact hlevel
  obtain ⟨t', ht', hgt⟩ : ∃ t' ∈ Icc u₁ 0, φ t' = g p + ε :=
    intermediate_value_Icc' hu₁.2 hgc.continuousOn ⟨hg0, hu₁lt.le⟩
  have hlev : ∀ s ∈ Icc (-(-t')) 0, φ s ≤ g p + ε := fun s hs => by
    rw [← hgt]; exact hganti (by rw [neg_neg] at hs; exact hs.1)
  have hK' := claim1 (-t') (by linarith [ht'.2]) hlev
  refine ⟨-t', by linarith [ht'.2], by rw [neg_neg]; exact hgt, hK', ?_⟩
  have hODE : ∀ u ∈ Icc (-(-t')) 0, F.flow u x ∈ O := fun u hu => hKO (hK' u hu)
  have hγ := F.hasDerivAt_symm_flow_Icc hp hODE
  have hprod := ModelField.normSq_negPart_mul_posPart_const (D.chart p hp).hk hγ 0
    (right_mem_Icc.2 (by linarith [ht'.2]))
  simp only [hγ0, neg_neg] at hprod
  have hgt' := hgt
  rw [hnf t' (hODE t' (by rw [neg_neg]; exact left_mem_Icc.2 ht'.2)), morseNormalForm_split]
    at hgt'
  have hvt : ‖posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (F.flow t' x))‖ ^ 2 =
      2 * ε + ‖negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (F.flow t' x))‖ ^ 2 := by linarith
  rw [hvt] at hprod
  rw [neg_neg]
  nlinarith [sq_nonneg (‖negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (F.flow t' x))‖ ^ 2)]

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
