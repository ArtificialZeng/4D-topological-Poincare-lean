import ActualNativeDisjointTwist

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
theorem isCompact_leftSphere (q:CappedCylinder (U:Set P)) (hq:q∈crit) {ε:ℝ}
    (hε:2*ε≤(D.chart q hq).R^2) (c:ℝ) : IsCompact (F.leftSphere q hq ε c) :=
  ((D.chart q hq).isCompact_image_leftModelSphere hε).image (F.continuous_flow _)

omit [T2Space P] in
theorem isCompact_rightSphere (p:CappedCylinder (U:Set P)) (hp:p∈crit) {ε:ℝ}
    (hε:2*ε≤(D.chart p hp).R^2) (c:ℝ) : IsCompact (F.rightSphere p hp ε c) :=
  ((D.chart p hp).isCompact_image_rightModelSphere hε).image (F.continuous_flow _)

/-- Actual separated common-level spheres admit actual separated model
tubes transported by the same native-produced complete flow. -/
theorem exists_tube_disjoint (p : CappedCylinder (U:Set P)) (hp : p ∈ crit) (q : CappedCylinder (U:Set P)) (hq : q ∈ crit) {ε c : ℝ}
    (hε : 0 < ε) (hεp : 2 * ε ≤ (D.chart p hp).R ^ 2) (hεq : 2 * ε ≤ (D.chart q hq).R ^ 2)
    (hdisj : Disjoint (F.rightSphere p hp ε c) (F.leftSphere q hq ε c)) :
    ∃ δ, 0 < δ ∧ Disjoint (F.flow (g p + ε - c) '' ((D.chart p hp).χ '' D.rightTube p hp ε δ))
      (F.flow (g q - ε - c) '' ((D.chart q hq).χ '' D.leftTube q hq ε δ)) := by
  obtain ⟨U, V, hU, hV, hSU, hSV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (F.isCompact_rightSphere p hp hεp c) (F.isCompact_leftSphere q hq hεq c) hdisj
  have hΦR : ContinuousOn (fun y => F.flow (g p + ε - c) ((D.chart p hp).χ y))
      (Metric.ball 0 (D.chart p hp).R') :=
    (F.continuous_flow _).comp_continuousOn ((D.chart p hp).χ.continuousOn.mono (D.chart p hp).hball)
  have hΦL : ContinuousOn (fun y => F.flow (g q - ε - c) ((D.chart q hq).χ y))
      (Metric.ball 0 (D.chart q hq).R') :=
    (F.continuous_flow _).comp_continuousOn ((D.chart q hq).χ.continuousOn.mono (D.chart q hq).hball)
  have hWR : IsOpen (Metric.ball (0 : Fin 5 → ℝ) (D.chart p hp).R' ∩
      (fun y => F.flow (g p + ε - c) ((D.chart p hp).χ y)) ⁻¹' U) :=
    hΦR.isOpen_inter_preimage Metric.isOpen_ball hU
  have hWL : IsOpen (Metric.ball (0 : Fin 5 → ℝ) (D.chart q hq).R' ∩
      (fun y => F.flow (g q - ε - c) ((D.chart q hq).χ y)) ⁻¹' V) :=
    hΦL.isOpen_inter_preimage Metric.isOpen_ball hV
  have hSR : (D.chart p hp).rightModelSphere ε ⊆ Metric.ball (0 : Fin 5 → ℝ) (D.chart p hp).R' ∩
      (fun y => F.flow (g p + ε - c) ((D.chart p hp).χ y)) ⁻¹' U := fun y hy =>
    ⟨(D.chart p hp).mem_ball_of_le ((D.chart p hp).morseNorm_le_R_of_mem_rightModelSphere hεp hy),
      hSU ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩
  have hSL : (D.chart q hq).leftModelSphere ε ⊆ Metric.ball (0 : Fin 5 → ℝ) (D.chart q hq).R' ∩
      (fun y => F.flow (g q - ε - c) ((D.chart q hq).χ y)) ⁻¹' V := fun y hy =>
    ⟨(D.chart q hq).mem_ball_of_le ((D.chart q hq).morseNorm_le_R_of_mem_leftModelSphere hεq hy),
      hSV ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩
  obtain ⟨η₁, hη₁, hthR⟩ := ((D.chart p hp).isCompact_rightModelSphere ε).exists_thickening_subset_open
    hWR hSR
  obtain ⟨η₂, hη₂, hthL⟩ := ((D.chart q hq).isCompact_leftModelSphere ε).exists_thickening_subset_open
    hWL hSL
  set η := min η₁ η₂ with hη
  have hηpos : 0 < η := lt_min hη₁ hη₂
  set δ := min 1 (η ^ 2 * ε / (2 * ε + 1)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ η ^ 2 * ε / (2 * ε + 1) := min_le_right _ _
  have hkey : δ + δ ^ 2 / (2 * ε) < η ^ 2 := by
    have h1 : δ ^ 2 ≤ δ := by nlinarith
    have h2 : δ * (2 * ε + 1) ≤ η ^ 2 * ε := by
      rw [le_div_iff₀ (by positivity)] at hδ2; exact hδ2
    have h3 : δ + δ ^ 2 / (2 * ε) ≤ δ + δ / (2 * ε) := by
      gcongr
    have h4 : δ + δ / (2 * ε) = δ * (2 * ε + 1) / (2 * ε) := by field_simp
    have h5 : δ * (2 * ε + 1) / (2 * ε) ≤ η ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h6 : 0 < η ^ 2 := by positivity
    linarith
  refine ⟨δ, hδpos, ?_⟩
  have hR : F.flow (g p + ε - c) '' ((D.chart p hp).χ '' D.rightTube p hp ε δ) ⊆ U := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨y₀, hy₀, hyy₀⟩ := (D.chart p hp).exists_near_rightModelSphere hε hδpos.le hy.1 hy.2
    have hdist : dist y y₀ < η₁ := by
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (morseNorm_piNorm_le (y - y₀)) (lt_of_lt_of_le ?_ (min_le_left η₁ η₂))
      exact lt_of_pow_lt_pow_left₀ 2 hηpos.le (hyy₀.trans_lt hkey)
    exact (hthR (Metric.mem_thickening_iff.2 ⟨y₀, hy₀, hdist⟩)).2
  have hL : F.flow (g q - ε - c) '' ((D.chart q hq).χ '' D.leftTube q hq ε δ) ⊆ V := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨y₀, hy₀, hyy₀⟩ := (D.chart q hq).exists_near_leftModelSphere hε hδpos.le hy.1 hy.2
    have hdist : dist y y₀ < η₂ := by
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (morseNorm_piNorm_le (y - y₀)) (lt_of_lt_of_le ?_ (min_le_right η₁ η₂))
      exact lt_of_pow_lt_pow_left₀ 2 hηpos.le (hyy₀.trans_lt hkey)
    exact (hthL (Metric.mem_thickening_iff.2 ⟨y₀, hy₀, hdist⟩)).2
  exact hUV.mono hR hL

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
