import B2CHalfBirthBox

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.HalfBirth
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ HW := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ HW
  infer_instance

def ax : Base := writeBase 1 0

@[simp] theorem ax_zero : ax 0 = 1 := rfl

@[simp] theorem ax_succ (i : Fin 3) : ax i.succ = 0 := rfl

theorem writeBase_eq_add (s : ℝ) (x : Base) :
    writeBase s x = x + (s-x 0) • ax := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change s = x 0 + (s-x 0) * ax 0
    rw [ax_zero,mul_one]
    ring
  · change x j.succ = x j.succ + (s-x 0) * ax j.succ
    simp

def refNative (x : HW) : TangentSpace nativeModel x :=
  mfderiv nativeModel nativeModel lift x.val ((-ax,0) : TangentSpace nativeModel x.val)

theorem refNative_smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x : HW => (⟨x,refNative x⟩ : TangentBundle nativeModel HW)) := by
  have hConst : ContMDiff 𝓘(ℝ,Base) (𝓘(ℝ,Base)).tangent ∞
      (fun x : Base => (⟨x,-ax⟩ : TangentBundle 𝓘(ℝ,Base) Base)) := by
    change ContMDiff 𝓘(ℝ,Base) (𝓘(ℝ,Base)).tangent ∞
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Base)).symm ∘ (fun x : Base => (x,-ax)))
    have h := (contDiff_id.prodMk contDiff_const :
      ContDiff ℝ ∞ (fun x : Base => (x,-ax))).contMDiff
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ,Base))).comp h
  have hZero : ContMDiff (𝓡∂ 1) (𝓡∂ 1).tangent ∞
      (fun t : unitInterval => (⟨t,0⟩ : TangentBundle (𝓡∂ 1) unitInterval)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 1))
  have hProd : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x : HX => (⟨x,(-ax,0)⟩ : TangentBundle nativeModel HX)) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ,Base)) (I' := 𝓡∂ 1)
      (M := Base) (M' := unitInterval)).comp
      ((hConst.comp contMDiff_fst).prodMk (hZero.comp contMDiff_snd))
  exact ((lift_smooth.contMDiff_tangentMap (m := ∞) (by simp)).comp hProd).comp val_smooth

def ref (x : HW) : TangentSpace fiveModel x := toFiveField refNative x

theorem ref_smooth : ContMDiff fiveModel fiveModel.tangent ∞
    (fun x : HW => (⟨x,ref x⟩ : TangentBundle fiveModel HW)) :=
  toFiveField_smooth refNative refNative_smooth

theorem ref_rate (x : HW) : dfV fiveModel baseHeight ref x = -1 := by
  let D := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) 0
  have hDiff : MDifferentiableAt 𝓘(ℝ,Base) 𝓘(ℝ,ℝ) D x.val.1 :=
    (show ContMDiff 𝓘(ℝ,Base) 𝓘(ℝ,ℝ) ∞ D from D.contDiff.contMDiff).mdifferentiableAt (by simp)
  have hDer : mfderiv 𝓘(ℝ,Base) 𝓘(ℝ,ℝ) D x.val.1 = D :=
    mfderiv_eq_fderiv.trans D.fderiv
  have hc := mfderiv_comp x.val (baseHeight_smooth.mdifferentiableAt (by simp))
    (lift_smooth.mdifferentiableAt (by simp))
  have he : baseHeight ∘ lift = D ∘ (Prod.fst : HX → Base) := rfl
  rw [he,mfderiv_comp x.val hDiff
    (mdifferentiableAt_fst (I := 𝓘(ℝ,Base)) (I' := 𝓡∂ 1)),hDer,mfderiv_fst] at hc
  have h := DFunLike.congr_fun hc ((-ax,0) : TangentSpace nativeModel x.val)
  change D (-ax) = (mfderiv nativeModel 𝓘(ℝ,ℝ) baseHeight x) (refNative x) at h
  have hn : D (-ax) = -1 := by rw [map_neg]; rfl
  rw [show ref = toFiveField refNative from rfl,toFiveField_rate baseHeight baseHeight_smooth]
  exact h.symm.trans hn

theorem baseHeight_regular (x : HW) : ¬ IsCriticalPointAt nativeModel baseHeight x := by
  intro h
  have h₅ := (isCriticalPointAt_transContinuousLinearEquiv_iff nativeModel fiveCoordinates baseHeight x).mpr h
  change mfderiv fiveModel 𝓘(ℝ,ℝ) baseHeight x = 0 at h₅
  have hn := ref_rate x
  unfold dfV at hn
  rw [h₅,ContinuousLinearMap.zero_apply] at hn
  exact (by norm_num : (0 : ℝ) ≠ -1) hn

def line (x : HW) (t : ℝ) : HW := ride (baseHeight x-t) x

@[simp] theorem line_zero (x : HW) : line x 0 = x := by
  simp only [line,sub_zero,ride_baseHeight]

@[simp] theorem line_height (x : HW) (t : ℝ) : baseHeight (line x t) = baseHeight x-t := rfl

@[simp] theorem line_read (x : HW) (t : ℝ) (i : Fin 3) : read (line x t) i = read x i := rfl

set_option backward.isDefEq.respectTransparency false in
theorem line_integral (x : HW) : IsMIntegralCurve (I := fiveModel) (line x) ref := by
  intro t
  let v : Base := -ax
  let L : ℝ →L[ℝ] Base := (1 : ℝ →L[ℝ] ℝ).smulRight v
  let q (s : ℝ) : HX := (writeBase (baseHeight x-s) x.val.1,x.val.2)
  have he (s : ℝ) : (q s).1 = L s + x.val.1 := by
    rw [show (q s).1 = writeBase (baseHeight x-s) x.val.1 from rfl,writeBase_eq_add]
    change x.val.1 + (x.val.1 0-s-x.val.1 0) • ax = s • (-ax) + x.val.1
    rw [show x.val.1 0 - s - x.val.1 0 = -s by ring,neg_smul,smul_neg,add_comm]
  have h1 : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Base) (fun s => (q s).1) t L :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((L.hasFDerivAt.add_const x.val.1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall he))
  have h2 : HasMFDerivAt 𝓘(ℝ,ℝ) (𝓡∂ 1) (fun _ : ℝ => x.val.2) t 0 :=
    hasMFDerivAt_const _ _
  have hP : HasMFDerivAt 𝓘(ℝ,ℝ) nativeModel q t
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((v,0) : TangentSpace nativeModel (q t))) := by
    apply (h1.prodMk h2).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    change ℝ at a
    change (L a, (0 : TangentSpace (𝓡∂ 1) x.val.2)) = a • ((v,0) : Base × TangentSpace (𝓡∂ 1) x.val.2)
    simp [L]
  have hL := (lift_smooth.mdifferentiableAt (by simp) (x := q t)).hasMFDerivAt
  have hM := ((modelChange cap).contMDiff.mdifferentiableAt
    (by simp) (x := line x t)).hasMFDerivAt
  apply (hM.comp t (hL.comp t hP)).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  change ℝ at a
  change (mfderiv nativeModel fiveModel (modelChange cap) (line x t))
    ((mfderiv nativeModel nativeModel lift (q t)) (a • ((v,0) : TangentSpace nativeModel (q t)))) =
      a • ref (line x t)
  rw [map_smul,map_smul]
  rfl

end Poincare4D.B2S.HalfBirth
