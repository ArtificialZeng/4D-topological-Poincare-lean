import NativeFlowChartCalculus

/-! Real native twisted trajectory calculation. Euclidean model calculations
are reused from reference Transversality, and all ambient curves here are the
ACTUAL native-produced RelativeGradientFlow, retaining the physical ends. -/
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
variable {D:GradientLikeStrip fiveModel g a b crit}
  {p:CappedCylinder (U:Set P)} {hp:p∈crit} {η ρ:ℝ}
  {z:EuclideanSpace ℝ (Fin (D.chart p hp).k)}
  (hf:ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hη:0<η) (hρ:0<ρ)
  (hsupp:2*η+18*ρ^2/η<(D.chart p hp).R^2) (hηrm:η≤D.rm p hp^2)
  (hr₀η:4*(D.chart p hp).r₀^2<η)
  (Ft:RelativeGradientFlow (twisted (D:=D) (p:=p) (hp:=hp) (z:=z)
    hf hη hρ hsupp hηrm hr₀η))
theorem hasDerivAt_symm_flow_twisted {x : CappedCylinder (U:Set P)} {s : ℝ}
    (hs : Ft.flow s x ∈
      (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp}) :
    HasDerivAt (fun s => (D.chart p hp).χ.symm (Ft.flow s x))
      (ModelField.modelField (D.chart p hp).k (D.chart p hp).r₀
          ((D.chart p hp).χ.symm (Ft.flow s x)) +
        ModelField.twist (D.chart p hp).hk (g p) η ρ z
          ((D.chart p hp).χ.symm (Ft.flow s x))) s := by
  obtain ⟨y, hy, hxy⟩ := hs
  have hyb : y ∈ Metric.ball (0 : Fin 5 → ℝ) (D.chart p hp).R' :=
    mem_ball_of_morseNorm_lt ((show morseNorm 5 y < D.rm p hp from hy).trans (D.rm_lt_R' p hp))
  refine Ft.hasDerivAt_symm_flow_of_pullback
    (D.chart p hp) (Y := fun y => ModelField.modelField (D.chart p hp).k (D.chart p hp).r₀ y +
      ModelField.twist (D.chart p hp).hk (g p) η ρ z y) ⟨y, hyb, hxy⟩ ?_
  rw [← hxy, (D.chart p hp).χ.left_inv ((D.chart p hp).hball hyb)]
  exact pullback_twistedV hy

theorem twisted_ascent {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀η : ε₀ ≤ η / 2)
    (hr₀ε₀ : (D.chart p hp).r₀ ^ 2 ≤ 8 * ε₀) (hz : ‖z‖ ≤ ρ)
    (hB : 2 * η + ρ ^ 2 / ε₀ < D.rm p hp ^ 2)
    {y₀ : Fin 5 → ℝ} (hJ0 : ModelField.scaledNegativePart (D.chart p hp).hk y₀ = 0)
    (hnf0 : morseNormalForm (D.chart p hp).hk (g p) y₀ = g p + ε₀) :
    ∀ s ∈ Icc (-(η - ε₀)) 0,
      Ft.flow s ((D.chart p hp).χ y₀) ∈
        (D.chart p hp).χ '' {y | morseNorm 5 y ^ 2 ≤ 2 * η + ρ ^ 2 / ε₀} ∧
      morseNormalForm (D.chart p hp).hk (g p) ((D.chart p hp).χ.symm
        (Ft.flow s ((D.chart p hp).χ y₀))) =
          g p + ε₀ - s ∧
      ModelField.scaledNegativePart (D.chart p hp).hk ((D.chart p hp).χ.symm
        (Ft.flow s ((D.chart p hp).χ y₀))) =
        ModelField.levelCutoff (g p) η (morseNormalForm (D.chart p hp).hk (g p) ((D.chart p hp).χ.symm
          (Ft.flow s ((D.chart p hp).χ y₀)))) • z := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : CappedCylinder (U:Set P), (D.chart p hp).χ y₀ = x₀ := ⟨_, rfl⟩
  rw [hx₀]
  set B₀ := 2 * η + ρ ^ 2 / ε₀ with hB₀
  set S : Set (Fin 5 → ℝ) := {y | morseNorm 5 y ^ 2 ≤ B₀} with hS
  set O := (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp} with hO
  have hOopen : IsOpen O := D.isOpen_modelBall p hp
  have hB₀0 : 0 ≤ B₀ := by positivity
  have hrm := D.rm_pos p hp
  have hrmR' := D.rm_lt_R' p hp
  have hSsub : S ⊆ {y | morseNorm 5 y < D.rm p hp} := fun y hy =>
    lt_of_pow_lt_pow_left₀ 2 hrm.le (lt_of_le_of_lt hy hB)
  have hSsub' : S ⊆ {y | morseNorm 5 y ≤ Real.sqrt B₀} := fun y hy =>
    MorseNormalChart.morseNorm_le_sqrt_of_sq_le hy
  have hSclosed : IsClosed S := isClosed_le (continuous_morseNorm.pow 2) continuous_const
  have hSK : IsCompact ((D.chart p hp).χ '' S) :=
    (D.chart p hp).isCompact_image_of_subset
      ((isCompact_morseNorm_le _).of_isClosed_subset hSclosed hSsub')
      (((Real.sqrt_lt' hrm).2 hB).trans hrmR') hSsub'
  have hKO : (D.chart p hp).χ '' S ⊆ O := image_mono hSsub
  have hOball := D.modelBall_subset_image_ball p hp
  have hv₀ : posPart (D.chart p hp).hk y₀ ≠ 0 :=
    ModelField.posPart_ne_zero_of_lt_nf (D.chart p hp).hk (c := g p) (by rw [hnf0]; linarith)
  have hu₀ : negPart (D.chart p hp).hk y₀ = 0 := (ModelField.scaledNegativePart_eq_zero_iff (D.chart p hp).hk hv₀).1 hJ0
  have hy₀S : y₀ ∈ S := by
    change morseNorm 5 y₀ ^ 2 ≤ B₀
    have h1 := ModelField.nf_sub_eq (D.chart p hp).hk (g p) y₀
    rw [hnf0, hu₀, norm_zero] at h1
    rw [morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk, hu₀, norm_zero]
    have : 0 ≤ ρ ^ 2 / ε₀ := by positivity
    nlinarith
  have hγ0 : (D.chart p hp).χ.symm (Ft.flow 0 x₀) = y₀ := by
    rw [Ft.flow_zero, ← hx₀,
      (D.chart p hp).χ.left_inv ((D.chart p hp).hball (mem_ball_of_morseNorm_lt ((hSsub hy₀S).trans hrmR')))]
  have key : ∀ s', s' ≤ 0 → -(η - ε₀) ≤ s' → (∀ u ∈ Icc s' 0, Ft.flow u x₀ ∈ O) →
      ∀ s ∈ Icc s' 0,
        morseNormalForm (D.chart p hp).hk (g p) ((D.chart p hp).χ.symm (Ft.flow s x₀)) =
          g p + ε₀ - s ∧
        ModelField.scaledNegativePart (D.chart p hp).hk ((D.chart p hp).χ.symm (Ft.flow s x₀)) =
          ModelField.levelCutoff (g p) η (morseNormalForm (D.chart p hp).hk (g p)
            ((D.chart p hp).χ.symm (Ft.flow s x₀))) • z ∧
        ‖ModelField.scaledNegativePart (D.chart p hp).hk ((D.chart p hp).χ.symm (Ft.flow s x₀))‖ ≤ ‖z‖ := by
    intro s' hs'0 hs'T hODE
    have hγ : ∀ t ∈ Icc 0 (-s'), HasDerivAt
        (fun t => (D.chart p hp).χ.symm (Ft.flow (-t) x₀))
        (-(ModelField.modelField (D.chart p hp).k (D.chart p hp).r₀
            ((D.chart p hp).χ.symm (Ft.flow (-t) x₀)) +
          ModelField.twist (D.chart p hp).hk (g p) η ρ z
            ((D.chart p hp).χ.symm (Ft.flow (-t) x₀)))) t := by
      intro t ht
      have h := hasDerivAt_symm_flow_twisted (Ft:=Ft) hf hη hρ hsupp hηrm hr₀η (x := x₀) (s := -t)
        (by exact hODE (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      exact ModelField.hasDerivAt_comp_neg'
        (F := fun y => ModelField.modelField (D.chart p hp).k (D.chart p hp).r₀ y +
          ModelField.twist (D.chart p hp).hk (g p) η ρ z y) h
    have hγ0' : (D.chart p hp).χ.symm (Ft.flow (-0) x₀) = y₀ := by
      rw [neg_zero]; exact hγ0
    obtain ⟨h1, h2, h3⟩ := ModelField.ascending_twisted_curve' (D.chart p hp).hk (D.chart p hp).hr₀
      hη hρ hε₀ hr₀ε₀ hz (by linarith) hγ (by rw [hγ0']; exact hJ0) (by rw [hγ0', hnf0])
      (by rw [hγ0', hnf0]; linarith)
    intro s hs
    have hs1 : -s ∈ Icc 0 (-s') := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨?_, ?_, ?_⟩
    · have := h1 (-s) hs1
      simp only [neg_neg, hγ0', hnf0] at this
      rw [this]; ring
    · have := h2 (-s) hs1
      simpa only [neg_neg] using this
    · have := h3 (-s) hs1
      simpa only [neg_neg] using this
  have hbound : ∀ s, -(η - ε₀) ≤ s → s ≤ 0 →
      morseNormalForm (D.chart p hp).hk (g p) ((D.chart p hp).χ.symm (Ft.flow s x₀)) =
        g p + ε₀ - s →
      ‖ModelField.scaledNegativePart (D.chart p hp).hk ((D.chart p hp).χ.symm (Ft.flow s x₀))‖ ≤ ‖z‖ →
      (D.chart p hp).χ.symm (Ft.flow s x₀) ∈ S := by
    intro s hs1 hs2 hnf hJ
    change morseNorm 5 _ ^ 2 ≤ B₀
    refine ModelField.morseNorm_sq_le_of_scaledNegativePart_le (D.chart p hp).hk hε₀ ?_ ?_ (hJ.trans hz)
    · rw [ModelField.nf_sub_eq (D.chart p hp).hk (g p), hnf]; linarith
    · rw [ModelField.nf_sub_eq (D.chart p hp).hk (g p), hnf]; linarith
  have hQc : IsClosed {s : ℝ | Ft.flow s x₀ ∈ (D.chart p hp).χ '' S} :=
    hSK.isClosed.preimage (Ft.continuous_flow_curve x₀)
  have hmain : Icc (-(η - ε₀)) 0 ⊆ {s | Ft.flow s x₀ ∈ (D.chart p hp).χ '' S} := by
    refine Icc_neg_subset_of_isClosed_of_step hQc ?_ ?_
    · change Ft.flow 0 x₀ ∈ (D.chart p hp).χ '' S
      rw [Ft.flow_zero, ← hx₀]; exact ⟨y₀, hy₀S, rfl⟩
    · intro t ht hIcc
      have htO : Ft.flow t x₀ ∈ O := hKO (hIcc (left_mem_Icc.2 ht.2))
      obtain ⟨δ, hδ, hδO⟩ := Ft.exists_Icc_flow_mem_open hOopen htO
      refine mem_nhdsLT_iff_exists_Ico_subset.2 ⟨max (t - δ) (-(η - ε₀)), ?_, fun s hs => ?_⟩
      · change max (t - δ) (-(η - ε₀)) < t
        exact max_lt (by linarith) ht.1
      change Ft.flow s x₀ ∈ (D.chart p hp).χ '' S
      have hs0 : s ≤ 0 := hs.2.le.trans ht.2
      have hsT : -(η - ε₀) ≤ s := (le_max_right _ _).trans hs.1
      have hODE : ∀ u ∈ Icc s 0, Ft.flow u x₀ ∈ O := fun u hu => by
        rcases le_or_gt t u with h | h
        · exact hKO (hIcc ⟨h, hu.2⟩)
        · exact hδO u ⟨(le_max_left _ _).trans (hs.1.trans hu.1), by linarith⟩
      obtain ⟨h1, -, h3⟩ := key s hs0 hsT hODE s (left_mem_Icc.2 hs0)
      exact (D.chart p hp).mem_image_of_symm_mem (hOball (hODE s (left_mem_Icc.2 hs0)))
        (hbound s hsT hs0 h1 h3)
  intro s hs
  have hODE : ∀ u ∈ Icc (-(η - ε₀)) 0, Ft.flow u x₀ ∈ O := fun u hu => hKO (hmain hu)
  obtain ⟨h1, h2, -⟩ := key _ (by linarith) le_rfl hODE s hs
  exact ⟨hmain hs, h1, h2⟩

theorem twisted_ascent_end {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀η : ε₀ ≤ η / 2)
    (hr₀ε₀ : (D.chart p hp).r₀ ^ 2 ≤ 8 * ε₀) (hz : ‖z‖ ≤ ρ)
    (hB : 2 * η + ρ ^ 2 / ε₀ < D.rm p hp ^ 2)
    {y₀ : Fin 5 → ℝ} (hJ0 : ModelField.scaledNegativePart (D.chart p hp).hk y₀ = 0)
    (hnf0 : morseNormalForm (D.chart p hp).hk (g p) y₀ = g p + ε₀) :
    Ft.flow (-(η - ε₀)) ((D.chart p hp).χ y₀) ∈
        (D.chart p hp).χ '' {y | morseNorm 5 y ^ 2 ≤ 2 * η + ρ ^ 2 / ε₀} ∧
      morseNormalForm (D.chart p hp).hk (g p) ((D.chart p hp).χ.symm
        (Ft.flow (-(η - ε₀)) ((D.chart p hp).χ y₀))) =
          g p + η ∧
      ModelField.scaledNegativePart (D.chart p hp).hk ((D.chart p hp).χ.symm
        (Ft.flow (-(η - ε₀)) ((D.chart p hp).χ y₀))) = z := by
  obtain ⟨h1, h2, h3⟩ := twisted_ascent (Ft:=Ft) hf hη hρ hsupp hηrm hr₀η hε₀ hε₀η hr₀ε₀ hz hB hJ0 hnf0
    (-(η - ε₀)) (left_mem_Icc.2 (by linarith))
  have h2' : morseNormalForm (D.chart p hp).hk (g p) ((D.chart p hp).χ.symm
      (Ft.flow (-(η - ε₀)) ((D.chart p hp).χ y₀))) =
        g p + η := by rw [h2]; ring
  refine ⟨h1, h2', ?_⟩
  rw [h3, h2', ModelField.levelCutoff_eq_one hη le_rfl, one_smul]


end Poincare4D.NativeRelativeCriticalSwap
