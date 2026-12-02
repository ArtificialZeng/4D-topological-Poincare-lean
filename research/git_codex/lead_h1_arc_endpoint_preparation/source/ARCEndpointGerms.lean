import ARCEndpointTraces
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {A : ArcRequest X}

/-- A globally smooth real parameter with bounded image, identical to the
original parameter on a neighborhood of the terminal time. -/
theorem terminal_smooth_saturation {r : ℝ} (hr : 0 < r) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, σ t ∈ ball 1 r) ∧
      σ =ᶠ[𝓝 (1:ℝ)] id := by
  let b : ContDiffBump (1:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let σ : ℝ → ℝ := fun t => 1 + b t * (t-1)
  have hs : ContDiff ℝ ∞ σ :=
    contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const))
  refine ⟨σ,hs,?_,?_⟩
  · intro t
    by_cases h : t ∈ ball (1:ℝ) r
    · have hdist : |t-1| < r := by simpa only [mem_ball,Real.dist_eq] using h
      rw [mem_ball,Real.dist_eq]
      have he : σ t - 1 = b t * (t-1) := by dsimp [σ]; ring
      rw [he,abs_mul,abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans_lt hdist
    · have hb : b t = 0 := b.zero_of_le_dist (not_lt.mp h)
      simp [σ,hb,hr]
  · filter_upwards [ball_mem_nhds (1:ℝ) (half_pos hr)] with t ht
    have hb : b t = 1 := b.one_of_mem_closedBall (ball_subset_closedBall ht)
    change 1 + b t * (t-1) = t
    rw [hb,one_mul]
    ring

/-- A native regular curve germ has a globally smooth coordinate representative
which agrees with the actual chart near time one. The inverse chart law
and its smooth ambient lift transfer nonvanishing of the derivative. -/
theorem native_regular_end_germ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : MoveStratumChart A E) (c : ℝ → St A)
    (hc₁ : c 1 ∈ d.data.chart.source) {J : Set ℝ} (hJ : IsOpen J) (h1 : (1:ℝ) ∈ J)
    (hc : ContMDiffOn 𝓘(ℝ) nativeModel ∞ (realAmbient c) J)
    (hD : mfderiv 𝓘(ℝ) nativeModel (realAmbient c) 1 ≠ 0) :
    ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ g 1 = d.data.chart (c 1) ∧ deriv g 1 ≠ 0 ∧
      (∀ᶠ t in 𝓝 (1:ℝ), c t ∈ d.data.chart.source ∧ g t = d.data.chart (c t)) := by
  let e := d.data.chart
  have hcont : ContinuousAt c 1 := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    (hc.contMDiffAt (hJ.mem_nhds h1)).continuousAt
  have hsrc : c ⁻¹' e.source ∈ 𝓝 (1:ℝ) :=
    hcont.preimage_mem_nhds (e.open_source.mem_nhds hc₁)
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hJ.mem_nhds h1) hsrc)
  have hgOn : ContDiffOn ℝ ∞ (e ∘ c) (ball 1 r) :=
    d.data.curve_smooth ℝ c _ (hc.mono (fun _ ht => (hrsub ht).1))
      (fun _ ht => (hrsub ht).2)
  obtain ⟨σ,hσ,hσrange,hσeq⟩ := terminal_smooth_saturation hr
  let g : ℝ → E := e ∘ c ∘ σ
  have hg : ContDiff ℝ ∞ g := by
    apply contDiffOn_univ.mp
    exact hgOn.comp hσ.contDiffOn (fun t _ => hσrange t)
  have hgNear : ∀ᶠ t in 𝓝 (1:ℝ), c t ∈ e.source ∧ g t = e (c t) := by
    filter_upwards [hsrc,hσeq] with t ht hσt
    refine ⟨ht,?_⟩
    change e (c (σ t)) = e (c t)
    rw [show σ t = t from hσt]
  have hg1 : g 1 = e (c 1) := hgNear.self_of_nhds.2
  refine ⟨g,hg,hg1,?_,hgNear⟩
  let lift : E → W U := fun y => (e.symm y).val
  have heq : realAmbient c =ᶠ[𝓝 (1:ℝ)] lift ∘ g := by
    filter_upwards [hgNear] with t ht
    change (c t).val = (e.symm (g t)).val
    rw [ht.2,e.left_inv ht.1]
  have hgl : g 1 ∈ e.target := hg1.symm ▸ e.map_source hc₁
  have hl : ContMDiffAt 𝓘(ℝ,E) nativeModel ∞ lift (g 1) :=
    d.data.inverse_smooth.contMDiffAt (e.open_target.mem_nhds hgl)
  have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ,E)) (I'' := nativeModel)
    (f := g) (g := lift) (1:ℝ) (hl.mdifferentiableAt (by simp))
    (hg.contMDiff.mdifferentiableAt (by simp))
  intro hz
  have hz' : mfderiv 𝓘(ℝ) 𝓘(ℝ,E) g 1 = 0 := by
    rw [mfderiv_eq_fderiv, ((hg.differentiable (by simp) 1).hasDerivAt.hasFDerivAt).fderiv,
      hz,ContinuousLinearMap.toSpanSingleton_zero]
    simp
  rw [hz',ContinuousLinearMap.comp_zero] at hcomp
  exact hD (heq.mfderiv_eq.trans hcomp)
end Poincare4D.H1.Handle.H1I2.ARCTransport
