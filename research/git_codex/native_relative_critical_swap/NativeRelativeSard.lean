import NativeGradientRegularTransport
import DifferentialGeometry.Topology.Morse.Rearrangement.Transversality

/-! The finite-dimensional Sard witness in the actual native relative flow.
The explicit landing/map proof follows reference Transversality's Sard section
with its Boundaryless-only D.flow replaced by the genuinely produced native
RelativeGradientFlow. The original five-dimensional half-space is retained. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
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
variable (p : CappedCylinder (U:Set P)) {q : CappedCylinder (U:Set P)} (hq : q ∈ crit) (ε c η : ℝ)

def landing (w : Fin (D.chart q hq).k → ℝ) : CappedCylinder (U:Set P) :=
  F.flow (c - (g p + η)) (F.flow (g q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w)))

variable (hp : p ∈ crit)

def sardMap (w : Fin (D.chart q hq).k → ℝ) : EuclideanSpace ℝ (Fin (D.chart p hp).k) :=
  ModelField.scaledNegativePart (D.chart p hp).hk ((D.chart p hp).χ.symm (F.landing p hq ε c η w))

def sardDom : Set (Fin (D.chart q hq).k → ℝ) :=
  {w | w ≠ 0} ∩ F.landing p hq ε c η ⁻¹' ((D.chart p hp).χ '' {y | morseNorm 5 y < (D.chart p hp).R})

variable {p hq ε c η hp}

omit [T2Space P] in
theorem continuousOn_landing (hε : 0 ≤ ε) (hεR : 2 * ε ≤ (D.chart q hq).R ^ 2) :
    ContinuousOn (F.landing p hq ε c η) {w | w ≠ 0} := by
  intro w hw
  have h1 : ContinuousAt ((D.chart q hq).sphereParam ε) w :=
    ((D.chart q hq).contDiffAt_sphereParam ε hw).continuousAt
  have hmem : (D.chart q hq).sphereParam ε w ∈ (D.chart q hq).χ.source :=
    (D.chart q hq).hsrc _ ((D.chart q hq).morseNorm_sphereParam_le hε hεR hw)
  have h2 : ContinuousAt (D.chart q hq).χ ((D.chart q hq).sphereParam ε w) :=
    (D.chart q hq).χ.continuousAt hmem
  exact ((F.continuous_flow _).continuousAt.comp
    ((F.continuous_flow _).continuousAt.comp (h2.comp h1))).continuousWithinAt

omit [T2Space P] in
theorem isOpen_sardDom (hε : 0 ≤ ε) (hεR : 2 * ε ≤ (D.chart q hq).R ^ 2) :
    IsOpen (F.sardDom p hq ε c η hp) :=
  (F.continuousOn_landing hε hεR).isOpen_inter_preimage isOpen_ne
    ((D.chart p hp).isOpen_image_of_lt (D.chart p hp).hRR'.le)

omit [T2Space P] in
theorem f_landing (hp : p ∈ crit) (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) (hε : 0 < ε) (hη : 0 < η)
    (hεR : 2 * ε ≤ (D.chart q hq).R ^ 2) (hηc : g p + η ≤ c) (hcq : c ≤ g q - ε)
    (hlev : ∀ y, g y ∈ Icc (g p + η) (g q - ε) → ∀ p' hp', y ∉ D.smallBall p' hp')
    {w : Fin (D.chart q hq).k → ℝ} (hw : w ≠ 0) : g (F.landing p hq ε c η w) = g p + η := by
  have hpa : a < g p := (D.f_mem_Ioo p hp).1
  have hqb : g q < b := (D.f_mem_Ioo q hq).2
  set x₁ := (D.chart q hq).χ ((D.chart q hq).sphereParam ε w) with hx₁
  have hfx₁ : g x₁ = g q - ε :=
    (D.chart q hq).f_chart_of_mem_leftModelSphere hεR
      ((D.chart q hq).sphereParam_mem_leftModelSphere hε.le hw)
  have h1 : g (F.flow (g q - ε - c) x₁) = c := by
    have := F.f_flow_eq_sub_of_levels hf  (x := x₁) (T := g q - ε - c)
      (by rw [hfx₁]; exact ⟨by linarith, by linarith⟩)
      (by rw [hfx₁, sub_sub_cancel]; exact ⟨by linarith, by linarith⟩) (by
        intro y hy
        rw [hfx₁, sub_sub_cancel, uIcc_of_ge hcq] at hy
        exact hlev y ⟨by linarith [hy.1], hy.2⟩) _ right_mem_uIcc
    rw [this, hfx₁]; ring
  have h2 := F.f_flow_eq_sub_of_levels hf  (x := F.flow (g q - ε - c) x₁)
    (T := c - (g p + η)) (by rw [h1]; exact ⟨by linarith, by linarith⟩)
    (by rw [h1, sub_sub_cancel]; exact ⟨by linarith, by linarith⟩) (by
      intro y hy
      rw [h1, sub_sub_cancel, uIcc_of_ge hηc] at hy
      exact hlev y ⟨hy.1, by linarith [hy.2]⟩) _ right_mem_uIcc
  change g (F.flow (c - (g p + η)) (F.flow (g q - ε - c) x₁)) = g p + η
  rw [h2, h1]; ring

omit [T2Space P] in
theorem differentiableOn_sardMap (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) (hε : 0 < ε) (hη : 0 < η)
    (hεR : 2 * ε ≤ (D.chart q hq).R ^ 2) (hηc : g p + η ≤ c) (hcq : c ≤ g q - ε)
    (hlev : ∀ y, g y ∈ Icc (g p + η) (g q - ε) → ∀ p' hp', y ∉ D.smallBall p' hp') :
    DifferentiableOn ℝ (F.sardMap p hq ε c η hp) (F.sardDom p hq ε c η hp) := by
  rintro w ⟨hw0, hland⟩
  have hw0' : w ≠ 0 := hw0
  have hland' : F.landing p hq ε c η w ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' :=
    (D.chart p hp).image_lt_subset_image_ball (D.chart p hp).hRR'.le hland
  have hv : posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (F.landing p hq ε c η w)) ≠ 0 := by
    apply ModelField.posPart_ne_zero_of_lt_nf (D.chart p hp).hk (c := g p)
    have hland2 : F.landing p hq ε c η w ∈ (D.chart p hp).χ '' {y | morseNorm 5 y ≤ (D.chart p hp).R} :=
      image_mono (fun y (hy : morseNorm 5 y < (D.chart p hp).R) => le_of_lt hy) hland
    rw [← (D.chart p hp).f_eq_nf_symm hland2, F.f_landing hp hf hε hη hεR hηc hcq hlev hw0']
    linarith
  have hsp : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ∞
      ((D.chart q hq).sphereParam ε) w :=
    contMDiffAt_iff_contDiffAt.2 ((D.chart q hq).contDiffAt_sphereParam ε hw0')
  have hχq : ContMDiffAt 𝓘(ℝ, Fin 5 → ℝ) fiveModel ∞ (D.chart q hq).χ ((D.chart q hq).sphereParam ε w) :=
    (D.chart q hq).contMDiffAt_chart
      ((D.chart q hq).mem_ball_of_le ((D.chart q hq).morseNorm_sphereParam_le hε.le hεR hw0'))
  have hfl1 : ContMDiffAt fiveModel fiveModel ∞ (F.flow (g q - ε - c))
      ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w)) := (F.contMDiff_flow _).contMDiffAt
  have hfl2 : ContMDiffAt fiveModel fiveModel ∞ (F.flow (c - (g p + η)))
      (F.flow (g q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w))) :=
    (F.contMDiff_flow _).contMDiffAt
  have hsymm : ContMDiffAt fiveModel 𝓘(ℝ, Fin 5 → ℝ) ∞ (D.chart p hp).χ.symm
      (F.flow (c - (g p + η)) (F.flow (g q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w)))) :=
    (D.chart p hp).contMDiffAt_symm hland'
  have hJ : ContMDiffAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) ∞
      (ModelField.scaledNegativePart (D.chart p hp).hk) ((D.chart p hp).χ.symm
        (F.flow (c - (g p + η)) (F.flow (g q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w))))) :=
    contMDiffAt_iff_contDiffAt.2 (ModelField.contDiffAt_scaledNegativePart _ hv)
  have c1 : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) fiveModel ∞
      (fun w => (D.chart q hq).χ ((D.chart q hq).sphereParam ε w)) w := hχq.comp w hsp
  have c2 : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) fiveModel ∞
      (fun w => F.flow (g q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w))) w :=
    hfl1.comp w c1
  have c3 : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) fiveModel ∞
      (fun w => F.flow (c - (g p + η))
        (F.flow (g q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w)))) w :=
    hfl2.comp w c2
  have c4 : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) 𝓘(ℝ, Fin 5 → ℝ) ∞
      (fun w => (D.chart p hp).χ.symm (F.flow (c - (g p + η))
        (F.flow (g q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w))))) w :=
    hsymm.comp w c3
  have c5 := hJ.comp w c4
  have c6 := (contMDiffAt_iff_contDiffAt.1 c5).differentiableAt (by simp)
  exact c6.differentiableWithinAt

omit [T2Space P] in
theorem exists_sard_z (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) (hε : 0 < ε) (hη : 0 < η)
    (hεR : 2 * ε ≤ (D.chart q hq).R ^ 2) (hηc : g p + η ≤ c) (hcq : c ≤ g q - ε)
    (hlev : ∀ y, g y ∈ Icc (g p + η) (g q - ε) → ∀ p' hp', y ∉ D.smallBall p' hp')
    (hlt : (D.chart q hq).k < (D.chart p hp).k) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z : EuclideanSpace ℝ (Fin (D.chart p hp).k), ‖z‖ < ρ ∧
      z ∉ F.sardMap p hq ε c η hp '' F.sardDom p hq ε c η hp := by
  obtain ⟨z, hz, hz'⟩ := ModelField.exists_avoid_image_euclidean hlt
    (F.differentiableOn_sardMap hf hε hη hεR hηc hcq hlev) 0 hρ
  exact ⟨z, by simpa using hz, hz'⟩


end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
