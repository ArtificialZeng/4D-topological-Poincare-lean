import B2SOriginalRecenterMixedGerms

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
variable {X : OneCrossing C}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem nativePlaque_smooth_five {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → W U} (hg : ContMDiff 𝓘(ℝ,E) nativeModel ∞ g) :
    ContMDiff 𝓘(ℝ,E) fiveModel ∞ g :=
  (modelChange U).contMDiff.comp hg

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
private theorem mixed_read_derivative_zero
    {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {g : E → W U} {f : W U → L} {y : W U}
    (hg : ContMDiff 𝓘(ℝ,E) nativeModel ∞ g) (hy : g 0 = y)
    (hf : MDifferentiableAt fiveModel 𝓘(ℝ,L) f y)
    (hz : (f ∘ g) =ᶠ[𝓝 0] (fun _ => 0)) (w : E) :
    mfderiv fiveModel 𝓘(ℝ,L) f y (mfderiv 𝓘(ℝ,E) fiveModel g 0 w) = 0 := by
  have hg5 := (nativePlaque_smooth_five hg).mdifferentiableAt (by simp) (x := (0 : E))
  have hf' : MDifferentiableAt fiveModel 𝓘(ℝ,L) f (g 0) := hy.symm ▸ hf
  have hc := mfderiv_comp 0 hf' hg5
  have hz' := hz.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,L))
  rw [mfderiv_const] at hz'
  let a : W U → TangentSpace fiveModel y →L[ℝ] L :=
    fun z => mfderiv fiveModel 𝓘(ℝ,L) f z
  have ha := DFunLike.congr_fun hc w
  change _ = a (g 0) (mfderiv 𝓘(ℝ,E) fiveModel g 0 w) at ha
  rw [hy] at ha
  exact ha.symm.trans (DFunLike.congr_fun hz' w)

namespace OriginalCommonRegularTube

variable (B : OriginalCommonRegularTube X)

theorem recenter_lower_mixed_derivative_zero {s : ℝ} (hs : s ∈ Ioo B.cp B.cq)
    (w : Fin (5 - Index S C.p - 1) → ℝ) :
    (mixedDifferential B (X.gamma (B.plaqueTime s))
      (mfderiv 𝓘(ℝ,Fin (5 - Index S C.p - 1) → ℝ) fiveModel
        (B.recenterPlaque s ∘ X.v) 0 w)).1 = 0 := by
  have hy := B.plaque_center_mem hs
  have hf : MDifferentiableAt fiveModel 𝓘(ℝ,LowerMixed C) (lowerMixedRead B)
      (X.gamma (B.plaqueTime s)) := by
    have h := ((B.both_reads_smooth).1.contMDiffAt (B.open_tube.mem_nhds hy)).mdifferentiableAt (by simp)
    exact ((ModelField.negPartL (lowerChart C).hk).hasFDerivAt.hasMFDerivAt.mdifferentiableAt).comp _ h
  have hzero : (B.recenterPlaque s ∘ X.v) 0 = X.gamma (B.plaqueTime s) := by
    rw [Function.comp_apply, X.v_zero, B.recenterPlaque_zero hs]
  exact mixed_read_derivative_zero ((B.recenterPlaque_smooth s).comp X.v_smooth)
    hzero hf (B.recenter_lower_mixed_germ hs) w

theorem recenter_upper_mixed_derivative_zero {s : ℝ} (hs : s ∈ Ioo B.cp B.cq)
    (w : Fin (Index S C.q - 1) → ℝ) :
    (mixedDifferential B (X.gamma (B.plaqueTime s))
      (mfderiv 𝓘(ℝ,Fin (Index S C.q - 1) → ℝ) fiveModel
        (B.recenterPlaque s ∘ X.u) 0 w)).2 = 0 := by
  have hy := B.plaque_center_mem hs
  have hf : MDifferentiableAt fiveModel 𝓘(ℝ,UpperMixed C) (upperMixedRead B)
      (X.gamma (B.plaqueTime s)) := by
    have h := ((B.both_reads_smooth).2.contMDiffAt (B.open_tube.mem_nhds hy)).mdifferentiableAt (by simp)
    exact ((ModelField.posPartL (upperNativeChart C).hk).hasFDerivAt.hasMFDerivAt.mdifferentiableAt).comp _ h
  have hzero : (B.recenterPlaque s ∘ X.u) 0 = X.gamma (B.plaqueTime s) := by
    rw [Function.comp_apply, X.u_zero, B.recenterPlaque_zero hs]
  exact mixed_read_derivative_zero ((B.recenterPlaque_smooth s).comp X.u_smooth)
    hzero hf (B.recenter_upper_mixed_germ hs) w

end OriginalCommonRegularTube
end Poincare4D.B2S
