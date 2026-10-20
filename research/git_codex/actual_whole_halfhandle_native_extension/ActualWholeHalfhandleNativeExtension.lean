import WholeNativeRawCompatibility

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualWholeHalfhandleNativeExtension
open ActualWholeCalibratedHalfhandle ActualCompactEndCollar NativeSmoothEndCollar
  ProperCobordism OriginalCountableMorseDecomposition ManifoldArcRealization
  RegularEmbeddedArcTube ActualOriginalNeatTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart RetainedClosedComponents NativeArcNormalLift
  CalibratedNativeChart GlobalNormalRetimingDiffeomorph

/-- Full physical tube coordinates and the native open-source half clock. -/
def wholeAmbientParameters {r : ℝ} (q : WholeHalfHandleDomain r) : ArcEndParameters :=
  (((q.1.1 : ℝ), (q.1.2 : Fin 3 → ℝ)), halfClock q.2)

/-- Produce a strict inward restriction smaller than any constructed plane width. -/
theorem exists_small_shrink_scale (w : ℝ) (hw : 0 < w) (δ : ℝ) (hδ : 0 < δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ w * σ < δ := by
  let σ := min (1 / 2 : ℝ) (δ / (2 * w))
  have hσ : 0 < σ := lt_min (by norm_num) (div_pos hδ (mul_pos (by norm_num) hw))
  have hσhalf : σ ≤ (1 / 2 : ℝ) := min_le_left _ _
  refine ⟨σ, hσ, by linarith, ?_⟩
  calc
    w * σ ≤ w * (δ / (2 * w)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hw.le
    _ = δ / 2 := by field_simp [hw.ne']
    _ < δ := half_lt_self hδ

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

namespace Bottom
variable {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
  {C : CollaredNeatTube T R.bottom_function a
    {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}

/-- Every already selected actual whole half-handle has a genuine native
C∞ ambient extension after restricting ONLY its inward normal clock. The
old base, old chosen compact collar, scalar retiming and labels are retained. -/
theorem extension_after_shrink (F : BottomWholeCalibratedHalfhandle R C H) :
    ∃ (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1),
      ∃ Φ : PartialDiffeomorph arcEndModel endModel ArcEndParameters
          (CappedCylinder (U:Set P)) ∞,
        (∀ q : WholeHalfHandleDomain F.base.radius, wholeAmbientParameters q ∈ Φ.source) ∧
        (∀ q : WholeHalfHandleDomain F.base.radius,
          Φ (wholeAmbientParameters q) = (shrinkBottom F σ hσ hσ1).map q) := by
  obtain ⟨δ, hδ, B, hsource, _htarget, hformula⟩ :=
    exists_global_normal_retiming_diffeomorph F.parameters.scalar
      F.parameters.scalar_smooth F.parameters.scalar_axis
  obtain ⟨σ, hσ, hσ1, hsmall⟩ := exists_small_shrink_scale
    F.parameters.width F.parameters.width_pos δ hδ
  let F' := shrinkBottom F σ hσ hσ1
  let w : ℝ := 2 * F'.parameters.width
  have hw : 0 < w := mul_pos (by norm_num) F'.parameters.width_pos
  have hwidth : F'.parameters.width < δ := hsmall
  have hn : ∀ z ∈ B.source, (B z).2 = z.2 := by
    intro z _hz
    rw [hformula]
  obtain ⟨p, hp⟩ := R.cap_nonempty
  let u : U := ⟨p, hp⟩
  let N := nativeChart F' u
  let Φ := rawChart H.chart N B hn w hw
  have htime (q : WholeHalfHandleDomain F.base.radius) :
      w * (halfClock q.2 : ℝ) = F'.parameters.width * (q.2 : ℝ) := by
    change (2 * F'.parameters.width) * ((1 / 2 : ℝ) * (q.2 : ℝ)) = _
    ring
  have hplane (q : WholeHalfHandleDomain F.base.radius) :
      ((q.1.1 : ℝ), w * (halfClock q.2 : ℝ)) ∈ B.source := by
    rw [hsource]
    refine ⟨⟨by linarith [q.1.1.property.1], by linarith [q.1.1.property.2]⟩, ?_⟩
    rw [htime]
    have hnonneg : 0 ≤ F'.parameters.width * (q.2 : ℝ) :=
      mul_nonneg F'.parameters.width_pos.le q.2.property.1
    have hle : F'.parameters.width * (q.2 : ℝ) ≤ F'.parameters.width :=
      mul_le_of_le_one_right F'.parameters.width_pos.le q.2.property.2
    exact ⟨by linarith, hle.trans_lt hwidth⟩
  have hLift (q : WholeHalfHandleDomain F.base.radius) :
      arcNormalLift B hn w hw (wholeAmbientParameters q) =
        ((F'.parameters.scalar ((q.1.1 : ℝ), F'.parameters.width * (q.2 : ℝ)),
          (q.1.2 : Fin 3 → ℝ)), halfClock q.2) := by
    rw [arcNormalLift_apply, hformula]
    change ((F'.parameters.scalar ((q.1.1 : ℝ), w * (halfClock q.2 : ℝ)),
      (q.1.2 : Fin 3 → ℝ)), halfClock q.2) = _
    rw [htime]
  refine ⟨σ, hσ, hσ1, Φ, ?_, ?_⟩
  · intro q
    change ((wholeAmbientParameters q ∈ (arcNormalLift B hn w hw).source ∧
      arcNormalLift B hn w hw (wholeAmbientParameters q) ∈ (physicalProduct H.chart).source) ∧
      physicalProduct H.chart (arcNormalLift B hn w hw (wholeAmbientParameters q)) ∈ N.source)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (arcNormalLift_source B hn w hw _).mpr (hplane q)
    · rw [hLift]
      exact ⟨F'.chart_source q, mem_univ _⟩
    · rw [hLift]
      exact nativeChart_whole_source F' u q
  · intro q
    change N (physicalProduct H.chart (arcNormalLift B hn w hw (wholeAmbientParameters q))) = _
    rw [hLift]
    exact nativeChart_restriction F' u q

end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
  {C : CollaredNeatTube T R.top_function a
    {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

/-- Every already selected actual whole half-handle has a genuine native
C∞ ambient extension after restricting ONLY its inward normal clock. The
old base, old chosen compact collar, scalar retiming and labels are retained. -/
theorem extension_after_shrink (F : TopWholeCalibratedHalfhandle R C H) :
    ∃ (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1),
      ∃ Φ : PartialDiffeomorph arcEndModel endModel ArcEndParameters
          (CappedCylinder (U:Set P)) ∞,
        (∀ q : WholeHalfHandleDomain F.base.radius, wholeAmbientParameters q ∈ Φ.source) ∧
        (∀ q : WholeHalfHandleDomain F.base.radius,
          Φ (wholeAmbientParameters q) = (shrinkTop F σ hσ hσ1).map q) := by
  obtain ⟨δ, hδ, B, hsource, _htarget, hformula⟩ :=
    exists_global_normal_retiming_diffeomorph F.parameters.scalar
      F.parameters.scalar_smooth F.parameters.scalar_axis
  obtain ⟨σ, hσ, hσ1, hsmall⟩ := exists_small_shrink_scale
    F.parameters.width F.parameters.width_pos δ hδ
  let F' := shrinkTop F σ hσ hσ1
  let w : ℝ := 2 * F'.parameters.width
  have hw : 0 < w := mul_pos (by norm_num) F'.parameters.width_pos
  have hwidth : F'.parameters.width < δ := hsmall
  have hn : ∀ z ∈ B.source, (B z).2 = z.2 := by
    intro z _hz
    rw [hformula]
  obtain ⟨p, hp⟩ := R.cap_nonempty
  let u : U := ⟨p, hp⟩
  let N := nativeChart F' u
  let Φ := rawChart H.chart N B hn w hw
  have htime (q : WholeHalfHandleDomain F.base.radius) :
      w * (halfClock q.2 : ℝ) = F'.parameters.width * (q.2 : ℝ) := by
    change (2 * F'.parameters.width) * ((1 / 2 : ℝ) * (q.2 : ℝ)) = _
    ring
  have hplane (q : WholeHalfHandleDomain F.base.radius) :
      ((q.1.1 : ℝ), w * (halfClock q.2 : ℝ)) ∈ B.source := by
    rw [hsource]
    refine ⟨⟨by linarith [q.1.1.property.1], by linarith [q.1.1.property.2]⟩, ?_⟩
    rw [htime]
    have hnonneg : 0 ≤ F'.parameters.width * (q.2 : ℝ) :=
      mul_nonneg F'.parameters.width_pos.le q.2.property.1
    have hle : F'.parameters.width * (q.2 : ℝ) ≤ F'.parameters.width :=
      mul_le_of_le_one_right F'.parameters.width_pos.le q.2.property.2
    exact ⟨by linarith, hle.trans_lt hwidth⟩
  have hLift (q : WholeHalfHandleDomain F.base.radius) :
      arcNormalLift B hn w hw (wholeAmbientParameters q) =
        ((F'.parameters.scalar ((q.1.1 : ℝ), F'.parameters.width * (q.2 : ℝ)),
          (q.1.2 : Fin 3 → ℝ)), halfClock q.2) := by
    rw [arcNormalLift_apply, hformula]
    change ((F'.parameters.scalar ((q.1.1 : ℝ), w * (halfClock q.2 : ℝ)),
      (q.1.2 : Fin 3 → ℝ)), halfClock q.2) = _
    rw [htime]
  refine ⟨σ, hσ, hσ1, Φ, ?_, ?_⟩
  · intro q
    change ((wholeAmbientParameters q ∈ (arcNormalLift B hn w hw).source ∧
      arcNormalLift B hn w hw (wholeAmbientParameters q) ∈ (physicalProduct H.chart).source) ∧
      physicalProduct H.chart (arcNormalLift B hn w hw (wholeAmbientParameters q)) ∈ N.source)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (arcNormalLift_source B hn w hw _).mpr (hplane q)
    · rw [hLift]
      exact ⟨F'.chart_source q, mem_univ _⟩
    · rw [hLift]
      exact nativeChart_whole_source F' u q
  · intro q
    change N (physicalProduct H.chart (arcNormalLift B hn w hw (wholeAmbientParameters q))) = _
    rw [hLift]
    exact nativeChart_restriction F' u q

end Top

/-- Original-data bottom producer with a native ambient extension of its
complete closed five-dimensional map, including roof, lateral faces and feet. -/
theorem exists_original_bottom_whole_native_extension
    (R : OriginalRealization U)
    {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
    (C : CollaredNeatTube T R.bottom_function a
      {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}})
    (H : RetainedHalfspaceChart C R.function (bottom (U:Set P)))
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.bottom_function (T.center t)) 1) :
    ∃ F : BottomWholeCalibratedHalfhandle R C H,
      ∃ Φ : PartialDiffeomorph arcEndModel endModel ArcEndParameters
          (CappedCylinder (U:Set P)) ∞,
        (∀ q : WholeHalfHandleDomain F.base.radius, wholeAmbientParameters q ∈ Φ.source) ∧
        (∀ q : WholeHalfHandleDomain F.base.radius, Φ (wholeAmbientParameters q) = F.map q) := by
  obtain ⟨F⟩ := exists_original_bottom_whole_calibrated_halfhandle R C H hd0 hd1
  obtain ⟨σ, hσ, hσ1, Φ, hs, he⟩ := Bottom.extension_after_shrink F
  exact ⟨shrinkBottom F σ hσ hσ1, Φ, hs, he⟩

/-- The original top is genuinely U-valued and has the same whole native
extension conclusion in the actual inherited W atlas. -/
theorem exists_original_top_whole_native_extension
    (R : OriginalRealization U)
    {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
    (C : CollaredNeatTube T R.top_function a
      {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}})
    (H : RetainedHalfspaceChart C R.function (top (U:Set P)))
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.top_function (T.center t)) 1) :
    ∃ F : TopWholeCalibratedHalfhandle R C H,
      ∃ Φ : PartialDiffeomorph arcEndModel endModel ArcEndParameters
          (CappedCylinder (U:Set P)) ∞,
        (∀ q : WholeHalfHandleDomain F.base.radius, wholeAmbientParameters q ∈ Φ.source) ∧
        (∀ q : WholeHalfHandleDomain F.base.radius, Φ (wholeAmbientParameters q) = F.map q) := by
  obtain ⟨F⟩ := exists_original_top_whole_calibrated_halfhandle R C H hd0 hd1
  obtain ⟨σ, hσ, hσ1, Φ, hs, he⟩ := Top.extension_after_shrink F
  exact ⟨shrinkTop F σ hσ hσ1, Φ, hs, he⟩

end Poincare4D.ActualWholeHalfhandleNativeExtension
