import B2SOriginalStablePlaqueReads

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C}

private theorem actual_crossing_projection_at_cut {c : ℝ} {τ : ℝ}
    (hc : c ∈ Icc C.a C.b) (hτ : S.f (X.gamma τ) = c)
    {t : ℝ} (ht : X.gamma t ∈ C.flow.regularFlowDomain c) :
    C.flow.π c (X.gamma t) = X.gamma τ := by
  let u := S.f (X.gamma t) - c
  have hp : C.flow.π c (X.gamma t) = X.gamma (u + t) := (X.orbit u t).symm
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have h := C.flow.f_π hf hc ht
  rw [hp, ← hτ] at h
  rw [hp, (crossing_height_strictAnti X).injective h]

omit [T2Space P] in
theorem originalLowerCut_mem_nativeBall (B : OriginalLowerModelTube X) :
    X.gamma B.sectionData.τ ∈ lowerNativeModelBall C := by
  let d := lowerChart C
  let s := B.sectionData
  obtain ⟨y,hy,he⟩ := s.section_in_chart
  have hyR := hy.1.le.trans s.radius_le
  have hread : lowerCoordinates X s.τ = y := by
    change d.χ.symm (X.gamma s.τ) = y
    rw [← he, d.χ.left_inv (d.hsrc y hyR)]
  have hr : morseNorm 5 y = s.r := hread ▸ s.section_radius
  refine ⟨y, ?_, he⟩
  change morseNorm 5 y < C.strip.rm C.p (lower_mem C)
  rw [hr]
  exact s.ring_upper.trans (half_lt_self (C.strip.rm_pos C.p (lower_mem C)))

theorem originalUpperCut_mem_nativeBall (B : OriginalUpperModelTube X) :
    X.gamma B.τ ∈ upperNativeModelBall C := by
  let d := upperNativeChart C
  let hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
  let rm := C.strip.rm C.q hq
  have hr : 0 < rm := C.strip.rm_pos C.q hq
  let K := d.χ '' {y | morseNorm 5 y ≤ rm / 2}
  have hrr : rm < d.R' := C.strip.rm_lt_R' C.q hq
  have hclosed : IsClosed K := (d.isCompact_image_le (show rm / 2 < d.R' by linarith)).isClosed
  have hc : Continuous (fun t : ℝ => X.gamma (t + B.τ)) :=
    (crossing_gamma_continuous X).comp (continuous_id.add continuous_const)
  have hlim : Tendsto (fun t : ℝ => X.gamma (t + B.τ)) (𝓝[>] (0 : ℝ)) (𝓝 (X.gamma B.τ)) := by
    simpa only [zero_add] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hK : X.gamma B.τ ∈ K := by
    apply hclosed.mem_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT B.time_pos] with t ht
    exact image_mono (fun _ hy => (show _ < rm / 2 from hy).le) (B.orbit t ht).2.1
  exact image_mono (fun _ hy => (show _ ≤ rm / 2 from hy).trans_lt (half_lt_self hr)) hK

/-- At the actual central point, the lower tube admission itself forces the
projection into the original lower model ball. -/
theorem lowerPlaque_negative_fderiv_zero_of_mem (B : OriginalLowerModelTube X)
    (hx : X.gamma 0 ∈ lowerModelDomain C B.sectionData.cp B.sectionData.ρ) :
    fderiv ℝ (fun w => negPart (lowerChart C).hk (lowerExtendedModelChart C B.sectionData.cp (X.v w)))
      0 = 0 := by
  apply lowerPlaque_negative_fderiv_zero B hx
  rw [actual_crossing_projection_at_cut (Ioo_subset_Icc_self B.sectionData.cut_mem)
    B.sectionData.section_height hx.1.2]
  exact originalLowerCut_mem_nativeBall B

/-- At the actual central point, the upper tube admission itself forces the
projection into the original upper model ball. -/
theorem upperPlaque_positive_fderiv_zero_of_mem (B : OriginalUpperModelTube X)
    (hx : X.gamma 0 ∈ upperModelDomain C B.cq B.ρ) :
    fderiv ℝ (fun w => posPart (upperNativeChart C).hk (upperExtendedModelChart C B.cq (X.u w)))
      0 = 0 := by
  apply upperPlaque_positive_fderiv_zero B hx
  rw [actual_crossing_projection_at_cut (Ioo_subset_Icc_self B.cut_mem) B.section_height hx.1.2]
  exact originalUpperCut_mem_nativeBall B

end Poincare4D.B2S
