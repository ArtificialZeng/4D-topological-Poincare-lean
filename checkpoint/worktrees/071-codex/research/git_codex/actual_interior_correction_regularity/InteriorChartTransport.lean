import InteriorMorseCorrection

/-! Local regularity on the original smooth Morse-chart core.  No uniqueness of
critical points away from this chart, or of any same-value fibre, is assumed. -/

noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped Manifold ContDiff

namespace Poincare4D.ActualInteriorCorrectionRegularity

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeCriticalAttachment

variable {m k : ℕ} {hk : k ≤ m + 1} {c η : ℝ}
  {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : X → ℝ}
  {D : MorseChart (m + 1) k hk c I f} {q : RoundingData D η}

/-- The actual chart is smooth, with smooth inverse, at every point of the
original open `R₂` core.  The radius estimate is in the genuine Morse norm. -/
theorem chart_and_inverse_contMDiffAt {y : MorseModel (m + 1)}
    (hy : morseNorm (m + 1) y < q.R₂) :
    ContMDiffAt 𝓘(ℝ, MorseModel (m + 1)) I (↑(⊤ : ℕ∞) : WithTop ℕ∞) D.χ y ∧
    ContMDiffAt I 𝓘(ℝ, MorseModel (m + 1)) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      D.χ.symm (D.χ y) := by
  have hyR : morseNorm (m + 1) y < D.R := lt_of_lt_of_le hy q.R₂_le
  have hys : morseNorm (m + 1) y < D.smoothRadius := lt_of_lt_of_le hy q.R₂_smooth
  have hsrc : y ∈ D.χ.source := D.closedBall_subset_source y hyR.le
  have hyball : y ∈ Metric.ball (0 : MorseModel (m + 1)) D.smoothRadius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (morseNorm_piNorm_le y) hys
  refine ⟨(D.contMDiffOn y hyball).contMDiffAt (Metric.isOpen_ball.mem_nhds hyball), ?_⟩
  let V := D.χ '' (D.χ.source ∩ Metric.ball (0 : MorseModel (m + 1)) D.smoothRadius)
  have hopen : IsOpen V :=
    D.χ.isOpen_image_of_subset_source (D.χ.open_source.inter Metric.isOpen_ball) inter_subset_left
  have hmem : D.χ y ∈ V := ⟨y, ⟨hsrc, hyball⟩, rfl⟩
  have hsub : V ⊆ D.χ '' Metric.ball (0 : MorseModel (m + 1)) D.smoothRadius := by
    rintro z ⟨w, hw, rfl⟩
    exact ⟨w, hw.2, rfl⟩
  exact (D.symm_contMDiffOn.mono hsub _ hmem).contMDiffAt (hopen.mem_nhds hmem)

/-- The derivative of the literal inverse chart has the derivative of the
literal chart as a right inverse.  This is an actual differential identity. -/
theorem chart_inverse_mfderiv_comp {y : MorseModel (m + 1)}
    (hy : morseNorm (m + 1) y < q.R₂) :
    (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) D.χ.symm (D.χ y)).comp
      (mfderiv 𝓘(ℝ, MorseModel (m + 1)) I D.χ y) =
      ContinuousLinearMap.id ℝ (MorseModel (m + 1)) := by
  obtain ⟨hχ, hχs⟩ := chart_and_inverse_contMDiffAt (D := D) (q := q) hy
  have hm := mfderiv_comp (x := y) (f := D.χ) (g := D.χ.symm)
    (hf := hχ.mdifferentiableAt (by simp))
    (hg := hχs.mdifferentiableAt (by simp))
  have hid : (fun z : MorseModel (m + 1) => D.χ.symm (D.χ z)) =ᶠ[𝓝 y] id := by
    exact Filter.Eventually.mono (D.χ.open_source.mem_nhds
      (D.closedBall_subset_source y (le_of_lt (lt_of_lt_of_le hy q.R₂_le))))
      (fun z hz => D.χ.left_inv hz)
  have hder := hid.mfderiv_eq (I := 𝓘(ℝ, MorseModel (m + 1)))
    (I' := 𝓘(ℝ, MorseModel (m + 1)))
  rw [mfderiv_id] at hder
  exact hm.symm.trans hder

/-- A genuinely nonzero model differential stays nonzero after pullback through
the original inverse chart; the chart right-inverse identity is proved above. -/
theorem pullback_mfderiv_ne_zero {y : MorseModel (m + 1)}
    (hy : morseNorm (m + 1) y < q.R₂) {a : MorseModel (m + 1) → ℝ}
    (ha : DifferentiableAt ℝ a y) (hne : fderiv ℝ a y ≠ 0) :
    mfderiv I 𝓘(ℝ, ℝ) (fun z : X => a (D.χ.symm z)) (D.χ y) ≠ 0 := by
  have hsrc : y ∈ D.χ.source := D.closedBall_subset_source y
    (le_of_lt (lt_of_lt_of_le hy q.R₂_le))
  have hsymm := D.χ.left_inv hsrc
  obtain ⟨_, hχs⟩ := chart_and_inverse_contMDiffAt (D := D) (q := q) hy
  have hm := mfderiv_comp (x := D.χ y) (f := D.χ.symm) (g := a)
    (hf := hχs.mdifferentiableAt (by simp))
    (hg := by simpa [hsymm] using ha.mdifferentiableAt)
  rw [hsymm, mfderiv_eq_fderiv] at hm
  intro hzero
  have hz : (fderiv ℝ a y).comp
      (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) D.χ.symm (D.χ y)) = 0 :=
    hm.symm.trans hzero
  apply hne
  ext v
  have hv := congrArg (fun L => L ((mfderiv 𝓘(ℝ, MorseModel (m + 1)) I D.χ y) v)) hz
  have hleft := congrArg (fun L => L v) (chart_inverse_mfderiv_comp (D := D) (q := q) hy)
  change (mfderiv I 𝓘(ℝ, MorseModel (m + 1)) D.χ.symm (D.χ y))
    ((mfderiv 𝓘(ℝ, MorseModel (m + 1)) I D.χ y) v) = v at hleft
  change (fderiv ℝ a y) ((mfderiv I 𝓘(ℝ, MorseModel (m + 1)) D.χ.symm (D.χ y))
    ((mfderiv 𝓘(ℝ, MorseModel (m + 1)) I D.χ y) v)) = 0 at hv
  simpa only [hleft, zero_apply] using hv

/-- The rounding model's strip theorem, transported to the original chart on
its full open smooth core.  No outside-chart regularity is an input. -/
theorem model_pullback_mfderiv_ne_zero {y : MorseModel (m + 1)}
    (hy : morseNorm (m + 1) y < q.R₂) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hval : |modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s y| ≤ 2 * q.τ) :
    mfderiv I 𝓘(ℝ, ℝ)
      (fun z : X => modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s (D.χ.symm z))
      (D.χ y) ≠ 0 := by
  apply pullback_mfderiv_ne_zero (D := D) (q := q) hy
    (differentiableAt_modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s y)
  exact modelSublevelFamily_notCritical_of_strip hk c q.ε q.r q.δ q.R₀ q.R₁ q.τ
    q.ε_pos q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg q.big q.transition q.thin s hs y hval

end Poincare4D.ActualInteriorCorrectionRegularity

#print axioms Poincare4D.ActualInteriorCorrectionRegularity.chart_and_inverse_contMDiffAt
#print axioms Poincare4D.ActualInteriorCorrectionRegularity.chart_inverse_mfderiv_comp
#print axioms Poincare4D.ActualInteriorCorrectionRegularity.pullback_mfderiv_ne_zero
#print axioms Poincare4D.ActualInteriorCorrectionRegularity.model_pullback_mfderiv_ne_zero
