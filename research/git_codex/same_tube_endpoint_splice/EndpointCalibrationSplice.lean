import LocalSameTubeLevelCalibration
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Poincare4D.SameTubeEndpointSplice
open ManifoldArcRealization RegularEmbeddedArcTube LocalSameTubeLevelCalibration

/-- Multiplication by a smooth function supported strictly inside the domain
of a local smooth scalar function extends the product smoothly to the whole
space. The local function itself need not be smooth outside its domain. -/
theorem contDiff_supported_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} (hO : IsOpen O) {b f : E → ℝ}
    (hb : ContDiff ℝ ∞ b) (hf : ContDiffOn ℝ ∞ f O)
    (hs : tsupport b ⊆ O) : ContDiff ℝ ∞ (fun x => b x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport b
  · exact (hb.contDiffAt).mul (hf.contDiffAt (hO.mem_nhds (hs hx)))
  · have he : b =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    simp [hy]

/-- A local same-normal coordinate correction supported near one endpoint.
Its scalar part is globally smooth even though the original calibration is
only a partial diffeomorphism. -/
theorem exists_local_endpoint_correction
    (c : ℝ)
    (Ψ : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞)
    (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r)
    (hrect : ∀ t v, |t-c| < ε → ‖v‖ ≤ r → (t,v) ∈ Ψ.source)
    (haxis : ∀ t, |t-c| < ε → Ψ (t,0) = (t,0)) :
    ∃ b : ArcParameters → ℝ,
      ContDiff ℝ ∞ b ∧
      ContDiff ℝ ∞ (fun z => b z * ((Ψ z).1-z.1)) ∧
      (∀ t, b (t,0) * ((Ψ (t,0)).1-t) = 0) ∧
      (∀ z, (1:ℝ)/4 ≤ |z.1-c| → b z = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < (1:ℝ)/4 ∧
        ∀ t v, |t-c| < δ → ‖v‖ ≤ δ → b (t,v) = 1 ∧ (t,v) ∈ Ψ.source := by
  let d : ℝ := min (ε/2) (min (r/2) ((1:ℝ)/8))
  have hd : 0 < d := lt_min (half_pos hε) (lt_min (half_pos hr) (by norm_num))
  have hdε : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hdr : d ≤ r := (min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self hr.le))
  have hdc : d ≤ (1:ℝ)/8 := (min_le_right _ _).trans (min_le_right _ _)
  let B : ContDiffBump (c, (0 : Fin 3 → ℝ)) :=
    { rIn := d/2, rOut := d, rIn_pos := half_pos hd,
      rIn_lt_rOut := half_lt_self hd }
  have hsrc : tsupport B ⊆ Ψ.source := by
    rw [B.tsupport_eq]
    intro z hz
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, dist_zero_right] at hz
    exact hrect z.1 z.2 ((le_max_left _ _).trans hz |>.trans_lt hdε)
      ((le_max_right _ _).trans hz |>.trans hdr)
  have hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source := by
    let ψ : ArcParameters → ArcParameters := Ψ
    let S : Set ArcParameters := Ψ.source
    have hm : ContMDiffOn ArcModel ArcModel ∞ ψ S := Ψ.contMDiffOn
    dsimp only [ArcModel] at hm
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact contMDiffOn_iff_contDiffOn.mp hm
  have hscalar : ContDiffOn ℝ ∞ (fun z : ArcParameters => (Ψ z).1-z.1) Ψ.source :=
    (contDiffOn_fst.comp hΨ (fun _ _ => mem_univ _)).sub contDiffOn_fst
  refine ⟨B, B.contDiff, contDiff_supported_mul Ψ.open_source B.contDiff hscalar hsrc,
    ?_, ?_, d/4, by positivity, ?_, ?_⟩
  · intro t
    by_cases hb : B (t,0) = 0
    · simp [hb]
    · have hm : (t,(0 : Fin 3 → ℝ)) ∈ Function.support B := hb
      rw [B.support_eq, Metric.mem_ball, Prod.dist_eq, Real.dist_eq,
        dist_self, max_eq_left (abs_nonneg _)] at hm
      have ht := haxis t (hm.trans hdε)
      simp [ht]
  · intro z hz
    apply B.zero_of_le_dist
    change d ≤ dist z (c, (0 : Fin 3 → ℝ))
    rw [Prod.dist_eq, Real.dist_eq]
    exact hdc.trans ((by norm_num : (1:ℝ)/8 ≤ (1:ℝ)/4).trans (hz.trans (le_max_left _ _)))
  · linarith
  · intro t v ht hv
    have hdist : dist (t,v) (c,(0 : Fin 3 → ℝ)) ≤ d/2 := by
      rw [Prod.dist_eq, Real.dist_eq, dist_zero_right]
      exact max_le (ht.le.trans (by linarith)) (hv.trans (by linarith))
    have hs : (t,v) ∈ Ψ.source := hrect t v (ht.trans (by linarith))
      (hv.trans ((by linarith : d/4 ≤ d).trans hdr))
    exact ⟨B.one_of_mem_closedBall hdist, hs⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- Both genuine endpoint calibrations are spliced into ONE globally smooth
same-normal coordinate map. The entire old axis and the middle band are fixed.
On true product neighborhoods of both endpoints, the original height is read
exactly along the SAME original axis. No global correction is supplied. -/
theorem exists_same_tube_endpoint_splice
    {D : Set M} {p q : M} (T : RegularArcTube D p q)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f)
    (h₀ : deriv (fun t => f (T.center t)) 0 ≠ 0)
    (h₁ : deriv (fun t => f (T.center t)) 1 ≠ 0) :
    ∃ G : ArcParameters → ArcParameters,
      ContDiff ℝ ∞ G ∧
      (∀ z, (G z).2 = z.2) ∧
      (∀ t, G (t,0) = (t,0)) ∧
      (∀ t ∈ Icc ((1:ℝ)/3) ((2:ℝ)/3), ∀ v : Fin 3 → ℝ, G (t,v) = (t,v)) ∧
      ∃ η : ℝ, 0 < η ∧ η < (1:ℝ)/4 ∧
        ∀ t v, ‖v‖ ≤ η →
          (|t| < η → G (t,v) ∈ T.chart.source ∧
            f (T.chart (G (t,v))) = f (T.center t)) ∧
          (|t-1| < η → G (t,v) ∈ T.chart.source ∧
            f (T.chart (G (t,v))) = f (T.center t)) := by
  obtain ⟨Ψ₀, _, hread₀, ε₀, hε₀, r₀, hr₀, hrect₀, haxis₀⟩ :=
    exists_local_same_tube_level_calibration T hf 0 (by simp) h₀
  obtain ⟨Ψ₁, _, hread₁, ε₁, hε₁, r₁, hr₁, hrect₁, haxis₁⟩ :=
    exists_local_same_tube_level_calibration T hf 1 (by simp) h₁
  obtain ⟨b₀, _, hc₀, ha₀, hz₀, δ₀, hδ₀, _, hn₀⟩ :=
    exists_local_endpoint_correction 0 Ψ₀ ε₀ r₀ hε₀ hr₀ hrect₀ haxis₀
  obtain ⟨b₁, _, hc₁, ha₁, hz₁, δ₁, hδ₁, _, hn₁⟩ :=
    exists_local_endpoint_correction 1 Ψ₁ ε₁ r₁ hε₁ hr₁ hrect₁ haxis₁
  let s : ArcParameters → ℝ := fun z =>
    z.1 + b₀ z * ((Ψ₀ z).1-z.1) + b₁ z * ((Ψ₁ z).1-z.1)
  let G : ArcParameters → ArcParameters := fun z => (s z,z.2)
  have hs : ContDiff ℝ ∞ s := (contDiff_fst.add hc₀).add hc₁
  let η : ℝ := min δ₀ (min δ₁ ((1:ℝ)/8))
  have hη : 0 < η := lt_min hδ₀ (lt_min hδ₁ (by norm_num))
  have hη₀ : η ≤ δ₀ := min_le_left _ _
  have hη₁ : η ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hηsmall : η ≤ (1:ℝ)/8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨G, hs.prodMk contDiff_snd, fun _ => rfl, ?_, ?_, η, hη, ?_, ?_⟩
  · intro t
    apply Prod.ext
    · change t + b₀ (t,0) * ((Ψ₀ (t,0)).1-t) +
        b₁ (t,0) * ((Ψ₁ (t,0)).1-t) = t
      rw [ha₀ t, ha₁ t]
      ring
    · rfl
  · intro t ht v
    have hb₀ : b₀ (t,v) = 0 := hz₀ (t,v) (by
      simp only [sub_zero]
      exact (by linarith [ht.1] : (1:ℝ)/4 ≤ t).trans (le_abs_self t))
    have hb₁ : b₁ (t,v) = 0 := hz₁ (t,v) (by
      rw [abs_of_nonpos (by linarith [ht.2] : t-1 ≤ 0)]
      linarith [ht.2])
    simp only [G, s, hb₀, hb₁, zero_mul, add_zero]
  · linarith
  · intro t v hv
    constructor
    · intro ht
      obtain ⟨hb₀,hsrc₀⟩ := hn₀ t v (by simpa using ht.trans_le hη₀) (hv.trans hη₀)
      have hb₁ : b₁ (t,v) = 0 := hz₁ (t,v) (by
        have ht' : t < (1:ℝ)/8 := (le_abs_self t).trans_lt (ht.trans_le hηsmall)
        rw [abs_of_nonpos (by linarith : t-1 ≤ 0)]
        linarith)
      have he : G (t,v) = Ψ₀ (t,v) := by
        apply Prod.ext
        · change t + b₀ (t,v) * ((Ψ₀ (t,v)).1-t) +
            b₁ (t,v) * ((Ψ₁ (t,v)).1-t) = (Ψ₀ (t,v)).1
          rw [hb₀,hb₁]
          ring
        · exact (hread₀ _ hsrc₀).2.1.symm
      rw [he]
      exact ⟨(hread₀ _ hsrc₀).1, (hread₀ _ hsrc₀).2.2⟩
    · intro ht
      obtain ⟨hb₁,hsrc₁⟩ := hn₁ t v (ht.trans_le hη₁) (hv.trans hη₁)
      have hb₀ : b₀ (t,v) = 0 := hz₀ (t,v) (by
        have ht' : -(1:ℝ)/8 < t-1 := by
          have hu := ht.trans_le hηsmall
          linarith [neg_abs_le (t-1)]
        simp only [sub_zero]
        exact (by linarith : (1:ℝ)/4 ≤ t).trans (le_abs_self t))
      have he : G (t,v) = Ψ₁ (t,v) := by
        apply Prod.ext
        · change t + b₀ (t,v) * ((Ψ₀ (t,v)).1-t) +
            b₁ (t,v) * ((Ψ₁ (t,v)).1-t) = (Ψ₁ (t,v)).1
          rw [hb₀,hb₁]
          ring
        · exact (hread₁ _ hsrc₁).2.1.symm
      rw [he]
      exact ⟨(hread₁ _ hsrc₁).1, (hread₁ _ hsrc₁).2.2⟩

end Poincare4D.SameTubeEndpointSplice
