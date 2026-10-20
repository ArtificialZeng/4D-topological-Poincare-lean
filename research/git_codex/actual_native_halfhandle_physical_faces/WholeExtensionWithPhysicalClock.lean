import PhysicalClockFaces

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeHalfhandlePhysicalFaces
open ActualWholeCalibratedHalfhandle ActualCompactEndCollar NativeSmoothEndCollar
  ProperCobordism OriginalCountableMorseDecomposition ManifoldArcRealization
  RegularEmbeddedArcTube ActualOriginalNeatTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart RetainedClosedComponents NativeArcNormalLift
  CalibratedNativeChart GlobalNormalRetimingDiffeomorph ActualWholeHalfhandleNativeExtension

/- This strengthens the actual constructor from
ActualWholeHalfhandleNativeExtension.lean. Its SAME choices B/sigma/u are
retained and the literal physical clock/NB/NT laws are exposed, rather than
trying to infer them for an opaque existential or an arbitrary extension. -/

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
theorem extension_after_shrink_with_clock (F : BottomWholeCalibratedHalfhandle R C H) :
    ∃ (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1),
      ∃ Φ : PartialDiffeomorph arcEndModel endModel ArcEndParameters
          (CappedCylinder (U:Set P)) ∞,
        (∀ q : WholeHalfHandleDomain F.base.radius, wholeAmbientParameters q ∈ Φ.source) ∧
        (∀ q : WholeHalfHandleDomain F.base.radius,
          Φ (wholeAmbientParameters q) = (shrinkBottom F σ hσ hσ1).map q) ∧
        (∀ z, ((Φ z).val.2:ℝ) =
          2*(shrinkBottom F σ hσ hσ1).parameters.width*(z.2:ℝ)) ∧
        (∀ z ∈ Φ.source, Φ z ∈ R.data.bottom_neighborhood) := by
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
  let N := ActualWholeHalfhandleNativeExtension.Bottom.nativeChart F' u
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
  refine ⟨σ, hσ, hσ1, Φ, ?_, ?_, ?_, ?_⟩
  · intro q
    change ((wholeAmbientParameters q ∈ (arcNormalLift B hn w hw).source ∧
      arcNormalLift B hn w hw (wholeAmbientParameters q) ∈ (physicalProduct H.chart).source) ∧
      physicalProduct H.chart (arcNormalLift B hn w hw (wholeAmbientParameters q)) ∈ N.source)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (arcNormalLift_source B hn w hw _).mpr (hplane q)
    · rw [hLift]
      exact ⟨F'.chart_source q, mem_univ _⟩
    · rw [hLift]
      exact ActualWholeHalfhandleNativeExtension.Bottom.nativeChart_whole_source F' u q
  · intro q
    change N (physicalProduct H.chart (arcNormalLift B hn w hw (wholeAmbientParameters q))) = _
    rw [hLift]
    exact ActualWholeHalfhandleNativeExtension.Bottom.nativeChart_restriction F' u q

  · intro z
    exact Bottom.rawChart_clock F' u B hn w hw z
  · intro z hz
    exact Bottom.rawChart_in_neighborhood F' u B hn w hw z hz

end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
  {C : CollaredNeatTube T R.top_function a
    {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

/-- Every already selected actual whole half-handle has a genuine native
C∞ ambient extension after restricting ONLY its inward normal clock. The
old base, old chosen compact collar, scalar retiming and labels are retained. -/
theorem extension_after_shrink_with_clock (F : TopWholeCalibratedHalfhandle R C H) :
    ∃ (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1),
      ∃ Φ : PartialDiffeomorph arcEndModel endModel ArcEndParameters
          (CappedCylinder (U:Set P)) ∞,
        (∀ q : WholeHalfHandleDomain F.base.radius, wholeAmbientParameters q ∈ Φ.source) ∧
        (∀ q : WholeHalfHandleDomain F.base.radius,
          Φ (wholeAmbientParameters q) = (shrinkTop F σ hσ hσ1).map q) ∧
        (∀ z, ((Φ z).val.2:ℝ) =
          1-2*(shrinkTop F σ hσ hσ1).parameters.width*(z.2:ℝ)) ∧
        (∀ z ∈ Φ.source, Φ z ∈ R.data.top_neighborhood) := by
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
  let N := ActualWholeHalfhandleNativeExtension.Top.nativeChart F' u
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
  refine ⟨σ, hσ, hσ1, Φ, ?_, ?_, ?_, ?_⟩
  · intro q
    change ((wholeAmbientParameters q ∈ (arcNormalLift B hn w hw).source ∧
      arcNormalLift B hn w hw (wholeAmbientParameters q) ∈ (physicalProduct H.chart).source) ∧
      physicalProduct H.chart (arcNormalLift B hn w hw (wholeAmbientParameters q)) ∈ N.source)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (arcNormalLift_source B hn w hw _).mpr (hplane q)
    · rw [hLift]
      exact ⟨F'.chart_source q, mem_univ _⟩
    · rw [hLift]
      exact ActualWholeHalfhandleNativeExtension.Top.nativeChart_whole_source F' u q
  · intro q
    change N (physicalProduct H.chart (arcNormalLift B hn w hw (wholeAmbientParameters q))) = _
    rw [hLift]
    exact ActualWholeHalfhandleNativeExtension.Top.nativeChart_restriction F' u q

  · intro z
    exact Top.rawChart_clock F' u B hn w hw z
  · intro z hz
    exact Top.rawChart_in_neighborhood F' u B hn w hw z hz

end Top


end Poincare4D.ActualNativeHalfhandlePhysicalFaces
