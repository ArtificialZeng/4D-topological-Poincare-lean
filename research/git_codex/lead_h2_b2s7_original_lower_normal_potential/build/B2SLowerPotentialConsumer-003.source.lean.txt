import B2SLowerPotential

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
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

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

open scoped RealInnerProductSpace

omit [T2Space P] in
/-- The dimension of the retained negative block is the original Morse
index. In particular, it is one for an original index-one lower endpoint. -/
theorem lowerChart_index (C : NativePair S) : (lowerChart C).k = Index S C.p := by
  let dp := lowerChart C
  have hI := NormalChartInterior.morseNormalChart_ball_interior dp dp.p_mem_image_ball
  exact dp.hkidx.symm.trans
    (DifferentialGeometry.Morse.sigNeg_chartHessianAt_transContinuousLinearEquiv
      nativeModel fiveCoordinates S.smooth hI C.pcrit.2)

omit [T2Space P] in
/-- On the actual late ray the axial read is its positive radius and the
positive transverse part vanishes. -/
theorem lowerTail_arc_perp (X : OneCrossing C) (tail : OriginalLowerTail X)
    {t : ℝ} (ht : tail.T ≤ t) :
    lowerArc X tail.T (lowerCoordinates X t) = lowerRadius X tail.T t ∧
    lowerPerp X tail.T (lowerCoordinates X t) = 0 := by
  have hr := (tail.ray t ht).2.1
  have hp : posPart (lowerChart C).hk (lowerCoordinates X t) =
      lowerRadius X tail.T t • lowerDirection X tail.T := by
    rw [hr, ModelField.posPart_recombine]
  have ha : lowerArc X tail.T (lowerCoordinates X t) = lowerRadius X tail.T t := by
    rw [lowerArc, hp, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, tail.direction_unit]
    ring
  exact ⟨ha, by rw [lowerPerp, ha, hp, sub_self]⟩

/-- The actual ray has its exact normal-form height in the original band. -/
theorem lowerTail_height (X : OneCrossing C) (tail : OriginalLowerTail X)
    {t : ℝ} (ht : tail.T ≤ t) :
    S.f (X.gamma t) = S.f C.p + (lowerRadius X tail.T t) ^ 2 / 2 ∧
    S.f (X.gamma t) ∈ Ioo C.a C.b := by
  let dp := lowerChart C
  have hR : dp.r₀ / 2 < dp.R :=
    (half_r₀_lt_rm (D := C.strip) (p := C.p) (hp := lower_mem C)).trans_le
      (C.strip.hrm C.p (lower_mem C)).2
  have hchart : X.gamma t ∈ dp.χ '' {y | morseNorm 5 y ≤ dp.R} :=
    image_mono (fun y hy => show morseNorm 5 y ≤ dp.R from (lt_trans hy hR).le)
      (tail.core t ht)
  have h := dp.f_eq_nf_symm hchart
  change S.f (X.gamma t) = morseNormalForm dp.hk (S.f C.p) (lowerCoordinates X t) at h
  rw [morseNormalForm_split, tail.negative_zero t ht, (tail.ray t ht).2.1,
    ModelField.posPart_recombine, norm_smul, tail.direction_unit, norm_zero,
    Real.norm_eq_abs, abs_of_pos (tail.ray t ht).1] at h
  refine ⟨?_, original_closedOrbit_strictBand X (subset_closure (mem_range_self t))⟩
  linarith

omit [T2Space P] in
/-- Express strict native growth at an actual point of the lower chart
inside the original closed height band. -/
theorem lowerQuad_native_pos (X : OneCrossing C) (tail : OriginalLowerTail X) {η : ℝ}
    (hη : 0 < η) {x : W U}
    (hx : x ∈ (lowerChart C).χ '' {y | morseNorm 5 y < C.strip.rm C.p (lower_mem C)} ∩
      S.f ⁻¹' Icc C.a C.b)
    (htrans : negPart (lowerChart C).hk ((lowerChart C).χ.symm x) ≠ 0 ∨
      lowerPerp X tail.T ((lowerChart C).χ.symm x) ≠ 0) :
    0 < NormedSpace.fromTangentSpace (𝕜 := ℝ) (lowerQuad X tail.T η ((lowerChart C).χ.symm x))
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (lowerQuad X tail.T η ∘ (lowerChart C).χ.symm)
        x (toNativeField C.strip.V x)) := by
  obtain ⟨y, hy, rfl⟩ := hx.1
  let dp := lowerChart C
  have hy' : morseNorm 5 y < C.strip.rm C.p (lower_mem C) := hy
  have hb := mem_ball_of_morseNorm_lt (hy'.trans (C.strip.rm_lt_R' C.p (lower_mem C)))
  have he : dp.χ.symm (dp.χ y) = y := dp.χ.left_inv (dp.hball hb)
  change negPart dp.hk (dp.χ.symm (dp.χ y)) ≠ 0 ∨ lowerPerp X tail.T (dp.χ.symm (dp.χ y)) ≠ 0 at htrans
  rw [he] at htrans
  change 0 < NormedSpace.fromTangentSpace (𝕜 := ℝ) (lowerQuad X tail.T η (dp.χ.symm (dp.χ y))) _
  rw [he, (lowerQuad_chart_deriv X tail.T η hy').2]
  exact lowerQuad_rate_pos X tail.T hη htrans

end Poincare4D.B2S
