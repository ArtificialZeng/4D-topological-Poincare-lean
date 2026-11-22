import B2SOriginalRecenterTrajectories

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

omit [T2Space P] in
theorem original_native_fixed_flow_smooth (C : NativePair S) (t : ℝ) :
    ContMDiff nativeModel nativeModel ∞ (C.flow.flow t) :=
  C.flow.native_smooth.comp (contMDiff_const.prodMk contMDiff_id)

omit [T2Space P] in
theorem original_height_native_field (C : NativePair S) (x : W U) :
    (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f x) (toNativeField C.strip.V x) =
      dfV fiveModel S.f C.strip.V x := by
  have h : mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x =
      (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f x).comp
        (mfderiv fiveModel nativeModel (modelChange U).symm x) :=
    mfderiv_comp x (S.smooth.mdifferentiableAt (by simp))
      (((modelChange U).symm.contMDiff x).mdifferentiableAt (by simp))
  exact (DFunLike.congr_fun h (C.strip.V x)).symm

omit [T2Space P] in
theorem original_native_fixed_flow_derivative_injective (C : NativePair S) (t : ℝ) (x : W U) :
    Injective (mfderiv nativeModel nativeModel (C.flow.flow t) x) := by
  have hl : C.flow.flow (-t) ∘ C.flow.flow t = id := funext fun z => C.flow.flow_neg_flow z t
  have hd := mfderiv_comp x
    ((original_native_fixed_flow_smooth C (-t)).mdifferentiableAt (by simp) (x := C.flow.flow t x))
    ((original_native_fixed_flow_smooth C t).mdifferentiableAt (by simp) (x := x))
  rw [hl, mfderiv_id] at hd
  intro a b hab
  have ha := DFunLike.congr_fun hd a
  have hb := DFunLike.congr_fun hd b
  exact ha.trans ((congrArg (mfderiv nativeModel nativeModel (C.flow.flow (-t)) (C.flow.flow t x)) hab).trans hb.symm)

omit [T2Space P] in
theorem original_native_fixed_flow_derivative_surjective (C : NativePair S) (t : ℝ) (x : W U) :
    Surjective (mfderiv nativeModel nativeModel (C.flow.flow t) x) := by
  have hl : C.flow.flow t ∘ C.flow.flow (-t) = id := funext fun z => C.flow.flow_flow_neg z t
  have hd := mfderiv_comp (C.flow.flow t x)
    ((original_native_fixed_flow_smooth C t).mdifferentiableAt (by simp)
      (x := C.flow.flow (-t) (C.flow.flow t x)))
    ((original_native_fixed_flow_smooth C (-t)).mdifferentiableAt (by simp) (x := C.flow.flow t x))
  rw [hl, mfderiv_id, C.flow.flow_neg_flow] at hd
  intro a
  exact ⟨mfderiv nativeModel nativeModel (C.flow.flow (-t)) (C.flow.flow t x) a,
    (DFunLike.congr_fun hd a).symm⟩

omit [T2Space P] in
theorem original_native_time_derivative_zero (C : NativePair S) (x : W U) (u : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) nativeModel (fun r => C.flow.flow r x) 0 u =
      u • toNativeField C.strip.V x := by
  have h := DFunLike.congr_fun (C.flow.native_integral x 0).mfderiv u
  change _ = ((1 : ℝ →L[ℝ] ℝ).smulRight (toNativeField C.strip.V (C.flow.flow 0 x))) u at h
  change _ = u • (toNativeField C.strip.V (C.flow.flow 0 x)) at h
  let V : W U → TangentSpace nativeModel x := fun z => toNativeField C.strip.V z
  change _ = u • V (C.flow.flow 0 x) at h
  rw [C.flow.flow_zero] at h
  exact h

omit [T2Space P] in
theorem original_native_fixed_flow_derivative_field (C : NativePair S) (t : ℝ) (x : W U) :
    (mfderiv nativeModel nativeModel (C.flow.flow t) x) (toNativeField C.strip.V x) =
      toNativeField C.strip.V (C.flow.flow t x) := by
  have hEq : C.flow.flow t ∘ (fun r => C.flow.flow r x) =
      (fun r => C.flow.flow r (C.flow.flow t x)) := by
    funext r
    simp only [Function.comp_apply, C.flow.add, add_comm r t]
  have hc := mfderiv_comp (0 : ℝ)
    ((original_native_fixed_flow_smooth C t).mdifferentiableAt (by simp) (x := C.flow.flow 0 x))
    (C.flow.native_integral x 0).mdifferentiableAt
  rw [hEq] at hc
  have hv := DFunLike.congr_fun hc (1 : ℝ)
  change mfderiv 𝓘(ℝ,ℝ) nativeModel (fun r => C.flow.flow r (C.flow.flow t x)) 0 1 =
    (mfderiv nativeModel nativeModel (C.flow.flow t) (C.flow.flow 0 x))
      (mfderiv 𝓘(ℝ,ℝ) nativeModel (fun r => C.flow.flow r x) 0 1) at hv
  rw [original_native_time_derivative_zero C, original_native_time_derivative_zero C, one_smul,
    one_smul] at hv
  let a : W U → TangentSpace nativeModel (C.flow.flow t x) :=
    fun z => mfderiv nativeModel nativeModel (C.flow.flow t) z (toNativeField C.strip.V x)
  change toNativeField C.strip.V (C.flow.flow t x) = a (C.flow.flow 0 x) at hv
  rw [C.flow.flow_zero] at hv
  exact hv.symm

omit [T2Space P] in
theorem original_projection_native_smooth (C : NativePair S) (s : ℝ) :
    ContMDiff nativeModel nativeModel ∞ (C.flow.π s) :=
  C.flow.native_smooth.comp ((S.smooth.sub contMDiff_const).prodMk contMDiff_id)

omit [T2Space P] in
theorem original_projection_native_derivative (C : NativePair S) {s : ℝ} {y : W U}
    (hy : S.f y = s) (w : TangentSpace nativeModel y) :
    mfderiv nativeModel nativeModel (C.flow.π s) y w =
      w + (show ℝ from mfderiv nativeModel 𝓘(ℝ,ℝ) S.f y w) • toNativeField C.strip.V y := by
  let h : W U → ℝ := fun x => S.f x - s
  let F : ℝ × W U → W U := fun z => C.flow.flow z.1 z.2
  have hh : MDifferentiableAt nativeModel 𝓘(ℝ,ℝ) h y :=
    (S.smooth.sub contMDiff_const).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt (𝓘(ℝ,ℝ).prod nativeModel) nativeModel F (0, y) :=
    C.flow.native_smooth.mdifferentiableAt (by simp)
  have hPair : (h y, id y) = ((0 : ℝ), y) := by simp [h, hy]
  have hDiff :
      mfderiv nativeModel nativeModel (C.flow.π s) y =
        (mfderiv (𝓘(ℝ,ℝ).prod nativeModel) nativeModel F (0, y)).comp
          ((mfderiv nativeModel 𝓘(ℝ,ℝ) S.f y).prod
            (ContinuousLinearMap.id ℝ (TangentSpace nativeModel y))) := by
    change mfderiv nativeModel nativeModel (F ∘ fun x => (h x, id x)) y = _
    have hsub : mfderiv nativeModel 𝓘(ℝ,ℝ) h y = mfderiv nativeModel 𝓘(ℝ,ℝ) S.f y := by
      change mfderiv nativeModel 𝓘(ℝ,ℝ) (S.f - (fun _ : W U => s)) y = _
      rw [mfderiv_sub (S.smooth.mdifferentiableAt (by simp)) mdifferentiableAt_const, mfderiv_const]
      change (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f y : TangentSpace nativeModel y →L[ℝ] ℝ) - 0 = _
      exact sub_zero _
    have hc := mfderiv_comp_of_eq hF (hh.prodMk mdifferentiableAt_id) hPair
    change mfderiv nativeModel nativeModel (F ∘ fun x => (h x, id x)) y =
      (mfderiv (𝓘(ℝ,ℝ).prod nativeModel) nativeModel F (h y, id y)).comp
        (mfderiv nativeModel (𝓘(ℝ,ℝ).prod nativeModel) (fun x => (h x, id x)) y) at hc
    rw [hh.mfderiv_prod mdifferentiableAt_id, mfderiv_id, hsub] at hc
    let d : (ℝ × W U) →
        TangentSpace (𝓘(ℝ,ℝ).prod nativeModel) ((0 : ℝ), y) →L[ℝ] TangentSpace nativeModel y :=
      fun p => mfderiv (𝓘(ℝ,ℝ).prod nativeModel) nativeModel F p
    change _ = (d (h y, id y)).comp _ at hc
    rw [hPair] at hc
    exact hc
  have hf0 : (fun z : W U => F (0, z)) = id := funext C.flow.flow_zero
  have hv := DFunLike.congr_fun hDiff w
  change mfderiv nativeModel nativeModel (C.flow.π s) y w =
    mfderiv (𝓘(ℝ,ℝ).prod nativeModel) nativeModel F (0, y)
        ((mfderiv nativeModel 𝓘(ℝ,ℝ) S.f y w), w) at hv
  rw [hv]
  have he := mfderiv_prod_eq_add_apply
    (v := (((mfderiv nativeModel 𝓘(ℝ,ℝ) S.f y w), w) :
      TangentSpace (𝓘(ℝ,ℝ).prod nativeModel) ((0 : ℝ), y))) hF
  change mfderiv (𝓘(ℝ,ℝ).prod nativeModel) nativeModel F (0, y)
      ((mfderiv nativeModel 𝓘(ℝ,ℝ) S.f y w), w) =
      mfderiv 𝓘(ℝ,ℝ) nativeModel (fun r => C.flow.flow r y) 0
        (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f y w) +
      mfderiv nativeModel nativeModel (fun z => F (0, z)) y w at he
  rw [hf0, mfderiv_id, original_native_time_derivative_zero C] at he
  change _ = (show ℝ from mfderiv nativeModel 𝓘(ℝ,ℝ) S.f y w) • toNativeField C.strip.V y + w at he
  exact he.trans (add_comm _ _)

end Poincare4D.B2S
