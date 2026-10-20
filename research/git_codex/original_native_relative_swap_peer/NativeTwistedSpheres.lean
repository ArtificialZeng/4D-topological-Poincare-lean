import NativeTwistedAscent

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
def rightSphere (p:CappedCylinder (U:Set P)) (hp:p∈crit) (ε c:ℝ) : Set (CappedCylinder (U:Set P)) :=
  F.flow (g p+ε-c) '' ((D.chart p hp).χ '' (D.chart p hp).rightModelSphere ε)
def leftSphere (q:CappedCylinder (U:Set P)) (hq:q∈crit) (ε c:ℝ) : Set (CappedCylinder (U:Set P)) :=
  F.flow (g q-ε-c) '' ((D.chart q hq).χ '' (D.chart q hq).leftModelSphere ε)
end RelativeGradientFlow
variable {D:GradientLikeStrip fiveModel g a b crit}
  (F:RelativeGradientFlow D) {p:CappedCylinder (U:Set P)} {hp:p∈crit} {η ρ:ℝ}
  {z:EuclideanSpace ℝ (Fin (D.chart p hp).k)}
theorem leftSphere_twisted (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) (hη : 0 < η) (hρ : 0 < ρ)
    (hsupp : 2 * η + 18 * ρ ^ 2 / η < (D.chart p hp).R ^ 2) (hηrm : η ≤ D.rm p hp ^ 2)
    (hr₀η : 4 * (D.chart p hp).r₀ ^ 2 < η) {q : CappedCylinder (U:Set P)} (hq : q ∈ crit) {ε c : ℝ}
    (hε : 2 * ε ≤ (D.chart q hq).R ^ 2) (hc : g p + η < c) (hcq : c ≤ g q - ε)
    (Ft:RelativeGradientFlow (twisted (D:=D) (p:=p) (hp:=hp) (z:=z)
      hf hη hρ hsupp hηrm hr₀η)) :
    Ft.leftSphere q hq ε c = F.leftSphere q hq ε c := by
  unfold RelativeGradientFlow.leftSphere
  rw [twisted_chart]
  refine image_congr fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := hx
  have hfy : g ((D.chart q hq).χ y) = g q - ε := (D.chart q hq).f_chart_of_mem_leftModelSphere hε hy
  refine relative_flow_eq_of_agree F Ft  (isOpen_above hf.continuous (g p + η))
    (fun x hx => (twistedV_eq_of_level_ge hη hρ hsupp (le_of_lt hx)).symm) (fun s hs => ?_) _
    (right_mem_Icc.2 (by linarith))
  change g p + η < g (F.flow s ((D.chart q hq).χ y))
  have := F.sub_le_f_flow hf ((D.chart q hq).χ y) hs.1
  rw [hfy] at this
  linarith [hs.2]

theorem rightSphere_twisted_subset (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) (hη : 0 < η) (hρ : 0 < ρ)
    (hsupp : 2 * η + 18 * ρ ^ 2 / η < (D.chart p hp).R ^ 2) (hηrm : η ≤ D.rm p hp ^ 2)
    (hr₀η : 4 * (D.chart p hp).r₀ ^ 2 < η) {ε c : ℝ} (hε : 0 < ε) (hεη : ε ≤ η / 2)
    (hr₀ε : (D.chart p hp).r₀ ^ 2 ≤ 8 * ε) (hz : ‖z‖ ≤ ρ)
    (hB : 2 * η + ρ ^ 2 / ε < D.rm p hp ^ 2) (hc : g p + η < c) (hcb : c ≤ b)
    (hlev : ∀ y, g y ∈ Icc (g p + η) c → ∀ p' hp', y ∉ D.smallBall p' hp')
    (Ft:RelativeGradientFlow (twisted (D:=D) (p:=p) (hp:=hp) (z:=z)
      hf hη hρ hsupp hηrm hr₀η)) :
    Ft.rightSphere p hp ε c ⊆
      F.flow (g p + η - c) '' ((D.chart p hp).χ ''
        {y | morseNorm 5 y ^ 2 ≤ 2 * η + ρ ^ 2 / ε ∧
          morseNormalForm (D.chart p hp).hk (g p) y = g p + η ∧
          ModelField.scaledNegativePart (D.chart p hp).hk y = z}) := by
  rintro _ ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩
  rw [twisted_chart] at hy₀ ⊢
  have hJ0 : ModelField.scaledNegativePart (D.chart p hp).hk y₀ = 0 := by
    rw [ModelField.scaledNegativePart, hy₀.1, smul_zero]
  have hnf0 : morseNormalForm (D.chart p hp).hk (g p) y₀ = g p + ε :=
    (D.chart p hp).nf_of_mem_rightModelSphere hy₀
  obtain ⟨h1, h2, h3⟩ := twisted_ascent_end (Ft:=Ft) hf hη hρ hsupp hηrm hr₀η hε hεη hr₀ε hz hB hJ0 hnf0
  set w₀ := Ft.flow (-(η - ε)) ((D.chart p hp).χ y₀)
    with hw₀
  obtain ⟨y₁, hy₁, hy₁w⟩ := h1
  have hy₁R : morseNorm 5 y₁ < (D.chart p hp).R := by
    have := lt_of_pow_lt_pow_left₀ 2 (D.rm_pos p hp).le
      (lt_of_le_of_lt (show morseNorm 5 y₁ ^ 2 ≤ _ from hy₁) hB)
    exact this.trans_le (D.hrm p hp).2
  have hsymm : (D.chart p hp).χ.symm w₀ = y₁ := by
    rw [← hy₁w, (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc y₁ hy₁R.le)]
  have hfw₀ : g w₀ = g p + η := by
    rw [← hy₁w, (D.chart p hp).hnorm y₁ hy₁R.le, ← hsymm]
    exact h2
  refine ⟨w₀, ⟨y₁, ⟨hy₁, ?_, ?_⟩, hy₁w⟩, ?_⟩
  · rw [← hsymm]; exact h2
  · rw [← hsymm]; exact h3
  have hw₀strip : g w₀ ∈ Icc a b := by
    rw [← hy₁w]
    have := D.inStrip p hp ⟨y₁, (D.chart p hp).mem_ball_of_le hy₁R.le, rfl⟩
    exact ⟨this.1.le, this.2.le⟩
  have hunit := F.f_flow_eq_sub_of_levels hf  (x := w₀) (T := g p + η - c) hw₀strip
    (by rw [hfw₀, sub_sub_cancel]; exact ⟨by linarith [hw₀strip.1], hcb⟩) (by
      intro y hy
      rw [hfw₀, sub_sub_cancel, uIcc_of_le (by linarith)] at hy
      exact hlev y hy)
  rw [uIcc_of_ge (by linarith)] at hunit
  have hagree := relative_flow_eq_of_agree_neg F Ft  
    (isOpen_above hf.continuous (g p + η))
    (fun x hx => (twistedV_eq_of_level_ge hη hρ hsupp (le_of_lt hx)).symm) (x := w₀)
    (T := c - (g p + η)) (by linarith) (fun s hs => by
      change g p + η < g (F.flow s w₀)
      rw [hunit s ⟨by linarith [hs.1], hs.2.le⟩, hfw₀]
      linarith [hs.2])
  have := hagree (g p + η - c) ⟨by linarith, by linarith⟩
  rw [← this, hw₀, Ft.add]
  congr 1
  ring


end Poincare4D.NativeRelativeCriticalSwap
