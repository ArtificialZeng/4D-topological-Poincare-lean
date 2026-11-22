import H3OriginalSheetPairRaw

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.ManifoldRelativeImmersion (IPlane)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.ActualSmoothMorseNormalProducts
  (equalSetChartedSpace cellBoundary3_set_eq_sphere)

namespace Poincare4D.H3.OriginalSheetPair

private def HasPunctures (A : Set (EuclideanSpace ℝ (Fin 3)))
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A] : Prop :=
  ∀ p : A, ∃ e : PartialDiffeomorph SphereModel IPlane A ℂ ∞,
    e.source = {p}ᶜ ∧ e.target = univ ∧ ContMDiff IPlane SphereModel ∞ e.symm ∧
      ∀ z : ℂ, Injective (mfderiv IPlane SphereModel e.symm z)

private theorem transportPunctures
    {A B : Set (EuclideanSpace ℝ (Fin 3))} (h : A = B)
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
    (hA : letI := equalSetChartedSpace (H := EuclideanSpace ℝ (Fin 2)) h
          HasPunctures A) : HasPunctures B := by
  subst A
  exact hA

theorem nativeChart_exists (p : Sphere2) : ∃ χ : NativeChart, χ.pole = p := by
  have h := transportPunctures cellBoundary3_set_eq_sphere
    ActualNativeSpherePunctureChart.actual_native_sphere_puncture
  obtain ⟨e, hs, ht, hm, hi⟩ := h p
  exact ⟨⟨p, e, hs, ht, hm, hi⟩, rfl⟩

private theorem target_mem (χ : NativeChart) (z : ℂ) : z ∈ χ.e.target := by
  rw [χ.target_eq]
  exact mem_univ z

private theorem inverse_injective (χ : NativeChart) : Injective χ.e.symm := by
  intro z w h
  exact χ.e.toPartialEquiv.symm.injOn (target_mem χ z) (target_mem χ w) h

theorem nativeChart_at_endpoints (p q : Sphere2) :
    ∃ χ : NativeChart, p ∈ χ.e.source ∧ q ∈ χ.e.source := by
  obtain ⟨χ, _⟩ := nativeChart_exists p
  let : Infinite Sphere2 := Infinite.of_injective χ.e.symm (inverse_injective χ)
  obtain ⟨pole, hPole⟩ := (finite_singleton q |>.insert p).exists_notMem
  obtain ⟨ψ, hψ⟩ := nativeChart_exists pole
  refine ⟨ψ, ?_, ?_⟩ <;> rw [ψ.source_eq, hψ] <;> simp_all [eq_comm]

private theorem shortRay {O : Set ℂ} (hO : IsOpen O) {x : ℂ} (hx : x ∈ O) (u : ℂ) :
    ∃ a : ℝ, 0 < a ∧ ∀ t ∈ Icc (0 : ℝ) a, x + t • u ∈ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hx
  have hden : 0 < ‖u‖ + 1 := by positivity
  let a := ε / (‖u‖ + 1)
  have ha : 0 < a := div_pos hε hden
  have hmul : a * (‖u‖ + 1) = ε := div_mul_cancel₀ _ hden.ne'
  refine ⟨a, ha, fun t ht => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  calc
    t * ‖u‖ ≤ a * ‖u‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    _ < ε := by linarith [mul_add a ‖u‖ 1]

private theorem chartInitialDerivative {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ)
    {p u : ℂ} {b c : ℝ} (hb : 0 < b)
    (hline : ∀ t ∈ Icc (0 : ℝ) b, γ t = p + (c * t) • u) :
    deriv γ 0 = c • u := by
  have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) b) 0 :=
    uniqueDiffOn_Icc hb 0 ⟨le_rfl, hb.le⟩
  have hlinear : HasDerivAt (fun t : ℝ => p + (c * t) • u) (c • u) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c).smul_const u).const_add p
  have hzero : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  rw [← (hγ.differentiable (by simp) 0).hasDerivAt.hasDerivWithinAt.derivWithin huniq]
  exact (hlinear.hasDerivWithinAt.congr hline (hline 0 hzero)).derivWithin huniq

theorem chartArc_holds : chartArcTarget := by
  intro χ p q hp hq hpq F hF u v hu hv
  let obstacles := F \ {p, q}
  let B := χ.e '' (obstacles ∩ χ.e.source)
  have hB : B.Finite := ((hF.subset sdiff_subset).subset inter_subset_left).image _
  have hmiss (x : Sphere2) (hx : x ∈ χ.e.source) (he : x ∈ ({p, q} : Set Sphere2)) :
      χ.e x ∉ B := by
    rintro ⟨y, ⟨hy, hys⟩, hyx⟩
    exact hy.2 ((χ.e.toPartialEquiv.injOn hys hx hyx).symm ▸ he)
  have hpO : χ.e p ∈ Bᶜ := hmiss p hp (by simp)
  have hqO : χ.e q ∈ Bᶜ := hmiss q hq (by simp)
  have hO : IsOpen Bᶜ := hB.isClosed.isOpen_compl
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  obtain ⟨s, hs, hstart⟩ := shortRay hO hpO u
  obtain ⟨t, ht, hend⟩ := shortRay hO hqO (-v)
  obtain ⟨γ, b, c, d, hb, hb1, hc, hd, hm, h0, h1, hi, hr, havoids, hline, hderiv⟩ :=
    ARC.Final.embeddedArcTarget_holds ℂ (by rw [Complex.finrank_real_complex])
      Bᶜ hO (χ.e p) (χ.e q) (fun h => hpq (χ.e.toPartialEquiv.injOn hp hq h))
      ((hB.countable.isPathConnected_compl_of_one_lt_rank hrank).joinedIn (χ.e p) hpO (χ.e q) hqO)
      u v (min s t) (lt_min hs ht)
      (fun r hr => hstart r ⟨hr.1, hr.2.trans (min_le_left ..)⟩)
      (fun r hr => by
        simpa only [smul_neg, ← sub_eq_add_neg] using hend r ⟨hr.1, hr.2.trans (min_le_right ..)⟩)
      hu hv
  have hSmooth : ContMDiff 𝓘(ℝ, ℝ) SphereModel ∞ (χ.e.symm ∘ γ) :=
    χ.inverse_smooth.comp hm.contMDiff
  let arc : C(unitInterval, Sphere2) :=
    ⟨fun r => χ.e.symm (γ r.val), hSmooth.continuous.comp continuous_subtype_val⟩
  have arcInj : Injective arc := by
    intro r s h
    exact Subtype.ext (hi r.property s.property (inverse_injective χ h))
  have arcStart : arc 0 = p := by
    change χ.e.symm (γ 0) = p
    rw [h0]
    exact χ.e.toPartialEquiv.left_inv hp
  have arcFinish : arc 1 = q := by
    change χ.e.symm (γ 1) = q
    rw [h1]
    exact χ.e.toPartialEquiv.left_inv hq
  have hRegular : ∀ r ∈ Icc (0 : ℝ) 1,
      Injective (mfderiv 𝓘(ℝ, ℝ) SphereModel (χ.e.symm ∘ γ) r) := by
    intro r hrmem
    rw [mfderiv_comp r
      (χ.inverse_smooth.mdifferentiable (by simp) (γ r))
      (hm.contMDiff.mdifferentiable (by simp) r), mfderiv_eq_fderiv]
    have hfi : Injective (fderiv ℝ γ r) := by
      rw [((hm.differentiable (by simp) r).hasDerivAt).hasFDerivAt.fderiv]
      exact smul_left_injective ℝ (hr r hrmem)
    exact (χ.inverse_regular (γ r)).comp
      ((NormedSpace.fromTangentSpace (γ r)).symm.injective.comp
        (hfi.comp (NormedSpace.fromTangentSpace r).injective))
  refine ⟨⟨γ, arc, fun _ => rfl, fun r => χ.e.toPartialEquiv.right_inv (target_mem χ (γ r)),
    arcStart, arcFinish, (arc.continuous.isClosedEmbedding arcInj).isEmbedding, hSmooth, hRegular,
    ⟨b, c, hb, hb1, hc, hline, chartInitialDerivative hm hb hline⟩, ⟨d, hd, hderiv⟩⟩, ?_⟩
  intro r hr0 hr1 hFr
  have hnotStart : arc r ≠ p := fun h =>
    (ne_of_gt hr0) (congrArg Subtype.val (arcInj (h.trans arcStart.symm)))
  have hnotFinish : arc r ≠ q := fun h =>
    (ne_of_lt hr1) (congrArg Subtype.val (arcInj (h.trans arcFinish.symm)))
  have hsrc : arc r ∈ χ.e.source := χ.e.toPartialEquiv.symm.mapsTo (target_mem χ (γ r.val))
  have hhit : γ r.val ∈ B :=
    ⟨arc r, ⟨⟨hFr, by simpa using And.intro hnotStart hnotFinish⟩, hsrc⟩,
      χ.e.toPartialEquiv.right_inv (target_mem χ (γ r.val))⟩
  exact (havoids ⟨r.val, r.property, rfl⟩) hhit

end Poincare4D.H3.OriginalSheetPair
