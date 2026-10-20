import NativeSeparatedTubes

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

omit [T2Space P] in
theorem hasDerivAt_symm_flow {p : CappedCylinder (U:Set P)} (hp : p ∈ crit) {x : CappedCylinder (U:Set P)} {s : ℝ}
    (hs : F.flow s x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp}) :
    HasDerivAt (fun s => (D.chart p hp).χ.symm (F.flow s x))
      (ModelField.modelField (D.chart p hp).k (D.chart p hp).r₀
        ((D.chart p hp).χ.symm (F.flow s x))) s := by
  obtain ⟨y, hy, hxy⟩ := hs
  have hyb : y ∈ Metric.ball (0 : Fin 5 → ℝ) (D.chart p hp).R' :=
    mem_ball_of_morseNorm_lt ((show morseNorm 5 y < D.rm p hp from hy).trans (D.rm_lt_R' p hp))
  refine F.hasDerivAt_symm_flow_of_pullback (D.chart p hp) ⟨y, hyb, hxy⟩ ?_
  rw [← hxy, (D.chart p hp).χ.left_inv ((D.chart p hp).hball hyb)]
  exact D.model p hp y hy

omit [T2Space P] in
theorem hasDerivAt_symm_flow_Icc {p : CappedCylinder (U:Set P)} (hp : p ∈ crit) {x : CappedCylinder (U:Set P)} {t₀ t₁ : ℝ}
    (h : ∀ s ∈ Icc t₀ t₁, F.flow s x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp}) :
    ∀ s ∈ Icc t₀ t₁, HasDerivAt (fun s => (D.chart p hp).χ.symm (F.flow s x))
      (ModelField.modelField (D.chart p hp).k (D.chart p hp).r₀
        ((D.chart p hp).χ.symm (F.flow s x))) s :=
  fun s hs => F.hasDerivAt_symm_flow hp (h s hs)

theorem flow_mem_of_negPart_eq_zero {p : CappedCylinder (U:Set P)} (hp : p ∈ crit) {y : Fin 5 → ℝ}
    (hy : morseNorm 5 y < D.rm p hp) (hu : negPart (D.chart p hp).hk y = 0) {t : ℝ} (ht : 0 ≤ t) :
    F.flow t ((D.chart p hp).χ y) ∈ (D.chart p hp).χ ''
      {z | morseNorm 5 z ≤ morseNorm 5 y ∧ negPart (D.chart p hp).hk z = 0} := by
  set x := (D.chart p hp).χ y with hx
  set S : Set (Fin 5 → ℝ) :=
    {z | morseNorm 5 z ≤ morseNorm 5 y ∧ negPart (D.chart p hp).hk z = 0} with hS
  set O := (D.chart p hp).χ '' {z | morseNorm 5 z < D.rm p hp} with hO
  have hOopen : IsOpen O := D.isOpen_modelBall p hp
  have hSsub : S ⊆ {z | morseNorm 5 z < D.rm p hp} := fun z hz => lt_of_le_of_lt hz.1 hy
  have hSK : IsCompact ((D.chart p hp).χ '' S) :=
    (D.chart p hp).isCompact_image_of_subset ((isCompact_morseNorm_le _).of_isClosed_subset
      ((isClosed_morseNorm_le _).inter
        (isClosed_eq (D.chart p hp).continuous_negPart continuous_const))
      fun z hz => hz.1) (hy.trans (D.rm_lt_R' p hp)) fun z hz => hz.1
  have hQc : IsClosed {s : ℝ | F.flow s x ∈ (D.chart p hp).χ '' S} :=
    hSK.isClosed.preimage (F.continuous_flow_curve x)
  refine Icc_subset_of_isClosed_of_step hQc ?_ ?_ ⟨ht, le_rfl⟩
  · change F.flow 0 x ∈ (D.chart p hp).χ '' S
    rw [F.flow_zero]; exact ⟨y, ⟨le_rfl, hu⟩, rfl⟩
  · intro s hs hIcc
    have hsO : F.flow s x ∈ O := image_mono hSsub (hIcc (right_mem_Icc.2 hs.1))
    obtain ⟨δ, hδ, hδO⟩ := F.exists_Icc_flow_mem_open hOopen hsO
    refine mem_nhdsGT_iff_exists_Ioc_subset.2 ⟨s + δ, by simp [hδ], fun s' hs' => ?_⟩
    change F.flow s' x ∈ (D.chart p hp).χ '' S
    have hODE : ∀ u ∈ Icc s s', F.flow u x ∈ O := fun u hu =>
      hδO u ⟨by linarith [hu.1], hu.2.trans hs'.2⟩
    have hγ := F.hasDerivAt_symm_flow_Icc hp hODE
    have hss' : s ≤ s' := hs'.1.le
    obtain ⟨z, hz, hzx⟩ := hIcc (right_mem_Icc.2 hs.1)
    have hγs : (D.chart p hp).χ.symm (F.flow s x) = z := by
      rw [← hzx, (D.chart p hp).χ.left_inv
        ((D.chart p hp).hsrc z (hz.1.trans (hy.le.trans (D.hrm p hp).2)))]
    have hu0 : negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (F.flow s x)) = 0 := by
      rw [hγs]; exact hz.2
    have hneg : negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (F.flow s' x)) = 0 :=
      ModelField.negPart_eq_zero_of_left (D.chart p hp).hk (D.chart p hp).hr₀ hγ hu0 hss' s'
        (right_mem_Icc.2 hss')
    have hanti : ‖posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (F.flow s' x))‖ ^ 2 ≤
        ‖posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (F.flow s x))‖ ^ 2 :=
      ModelField.normSq_posPart_antitoneOn (D.chart p hp).hk (D.chart p hp).hr₀ hγ
        (left_mem_Icc.2 hss') (right_mem_Icc.2 hss') hss'
    refine (D.chart p hp).mem_image_of_symm_mem (D.modelBall_subset_image_ball p hp
      (hODE s' (right_mem_Icc.2 hss'))) ⟨?_, hneg⟩
    have h1 := morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk
      ((D.chart p hp).χ.symm (F.flow s' x))
    have h2 := morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk
      ((D.chart p hp).χ.symm (F.flow s x))
    rw [hneg, norm_zero] at h1
    rw [hu0, norm_zero] at h2
    rw [hγs] at h2 hanti
    refine MorseNormalChart.morseNorm_le_of_sq_le (ModelField.morseNorm_nonneg y) ?_
    have hz1 : morseNorm 5 z ^ 2 ≤ morseNorm 5 y ^ 2 :=
      pow_le_pow_left₀ (ModelField.morseNorm_nonneg z) hz.1 2
    nlinarith

theorem flow_mem_of_posPart_eq_zero {p : CappedCylinder (U:Set P)} (hp : p ∈ crit) {y : Fin 5 → ℝ}
    (hy : morseNorm 5 y < D.rm p hp) (hv : posPart (D.chart p hp).hk y = 0) {t : ℝ} (ht : t ≤ 0) :
    F.flow t ((D.chart p hp).χ y) ∈ (D.chart p hp).χ ''
      {z | morseNorm 5 z ≤ morseNorm 5 y ∧ posPart (D.chart p hp).hk z = 0} := by
  set x := (D.chart p hp).χ y with hx
  set S : Set (Fin 5 → ℝ) :=
    {z | morseNorm 5 z ≤ morseNorm 5 y ∧ posPart (D.chart p hp).hk z = 0} with hS
  set O := (D.chart p hp).χ '' {z | morseNorm 5 z < D.rm p hp} with hO
  have hOopen : IsOpen O := D.isOpen_modelBall p hp
  have hSsub : S ⊆ {z | morseNorm 5 z < D.rm p hp} := fun z hz => lt_of_le_of_lt hz.1 hy
  have hSK : IsCompact ((D.chart p hp).χ '' S) :=
    (D.chart p hp).isCompact_image_of_subset ((isCompact_morseNorm_le _).of_isClosed_subset
      ((isClosed_morseNorm_le _).inter
        (isClosed_eq (D.chart p hp).continuous_posPart continuous_const))
      fun z hz => hz.1) (hy.trans (D.rm_lt_R' p hp)) fun z hz => hz.1
  have hQc : IsClosed {s : ℝ | F.flow s x ∈ (D.chart p hp).χ '' S} :=
    hSK.isClosed.preimage (F.continuous_flow_curve x)
  refine Icc_neg_subset_of_isClosed_of_step hQc ?_ ?_ (T := -t) ⟨by rw [neg_neg], ht⟩
  · change F.flow 0 x ∈ (D.chart p hp).χ '' S
    rw [F.flow_zero]; exact ⟨y, ⟨le_rfl, hv⟩, rfl⟩
  · intro s hs hIcc
    have hsO : F.flow s x ∈ O := image_mono hSsub (hIcc (left_mem_Icc.2 hs.2))
    obtain ⟨δ, hδ, hδO⟩ := F.exists_Icc_flow_mem_open hOopen hsO
    refine mem_nhdsLT_iff_exists_Ico_subset.2 ⟨s - δ, by simp [hδ], fun s' hs' => ?_⟩
    change F.flow s' x ∈ (D.chart p hp).χ '' S
    have hODE : ∀ u ∈ Icc s' s, F.flow u x ∈ O := fun u hu =>
      hδO u ⟨hs'.1.trans hu.1, by linarith [hu.2]⟩
    have hγ := F.hasDerivAt_symm_flow_Icc hp hODE
    have hss' : s' ≤ s := hs'.2.le
    obtain ⟨z, hz, hzx⟩ := hIcc (left_mem_Icc.2 hs.2)
    have hγs : (D.chart p hp).χ.symm (F.flow s x) = z := by
      rw [← hzx, (D.chart p hp).χ.left_inv
        ((D.chart p hp).hsrc z (hz.1.trans (hy.le.trans (D.hrm p hp).2)))]
    have hv0 : posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (F.flow s x)) = 0 := by
      rw [hγs]; exact hz.2
    have hpos : posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (F.flow s' x)) = 0 :=
      ModelField.posPart_eq_zero_of_right (D.chart p hp).hk (D.chart p hp).hr₀ hγ hv0 hss' s'
        (left_mem_Icc.2 hss')
    have hmono : ‖negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (F.flow s' x))‖ ^ 2 ≤
        ‖negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (F.flow s x))‖ ^ 2 :=
      ModelField.normSq_negPart_monotoneOn (D.chart p hp).hk (D.chart p hp).hr₀ hγ
        (left_mem_Icc.2 hss') (right_mem_Icc.2 hss') hss'
    refine (D.chart p hp).mem_image_of_symm_mem (D.modelBall_subset_image_ball p hp
      (hODE s' (left_mem_Icc.2 hss'))) ⟨?_, hpos⟩
    have h1 := morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk
      ((D.chart p hp).χ.symm (F.flow s' x))
    have h2 := morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk
      ((D.chart p hp).χ.symm (F.flow s x))
    rw [hpos, norm_zero] at h1
    rw [hv0, norm_zero] at h2
    rw [hγs] at h2 hmono
    refine MorseNormalChart.morseNorm_le_of_sq_le (ModelField.morseNorm_nonneg y) ?_
    have hz1 : morseNorm 5 z ^ 2 ≤ morseNorm 5 y ^ 2 :=
      pow_le_pow_left₀ (ModelField.morseNorm_nonneg z) hz.1 2
    nlinarith

theorem f_p_le_f_flow_of_negPart_eq_zero {p : CappedCylinder (U:Set P)} (hp : p ∈ crit) {y : Fin 5 → ℝ}
    (hy : morseNorm 5 y < D.rm p hp) (hu : negPart (D.chart p hp).hk y = 0) {t : ℝ}
    (ht : 0 ≤ t) : g p ≤ g (F.flow t ((D.chart p hp).χ y)) := by
  obtain ⟨z, ⟨hz1, hz2⟩, hzx⟩ := F.flow_mem_of_negPart_eq_zero hp hy hu ht
  rw [← hzx, (D.chart p hp).hnorm z (hz1.trans (hy.le.trans (D.hrm p hp).2)),
    morseNormalForm_split, hz2]
  simp only [norm_zero]
  nlinarith [sq_nonneg ‖posPart (D.chart p hp).hk z‖]

theorem f_flow_le_f_p_of_posPart_eq_zero {p : CappedCylinder (U:Set P)} (hp : p ∈ crit) {y : Fin 5 → ℝ}
    (hy : morseNorm 5 y < D.rm p hp) (hv : posPart (D.chart p hp).hk y = 0) {t : ℝ}
    (ht : t ≤ 0) : g (F.flow t ((D.chart p hp).χ y)) ≤ g p := by
  obtain ⟨z, ⟨hz1, hz2⟩, hzx⟩ := F.flow_mem_of_posPart_eq_zero hp hy hv ht
  rw [← hzx, (D.chart p hp).hnorm z (hz1.trans (hy.le.trans (D.hrm p hp).2)),
    morseNormalForm_split, hz2]
  simp only [norm_zero]
  nlinarith [sq_nonneg ‖negPart (D.chart p hp).hk z‖]


end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
