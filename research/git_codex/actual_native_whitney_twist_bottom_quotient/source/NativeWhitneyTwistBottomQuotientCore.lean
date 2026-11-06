import NativeWhitneyTwistBottomQuotientLiteral
import NativeWhitneyLowerTwistFitCalculus
import IntegerFrequencyFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistBottomQuotient
open WholeWhitneyCollar (Plane planeModel lens)
open ActualBoundaryTwistStrip (Four)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ClosedBoundaryTwistPatch (straightBaseline)
open ActualIntegerFrequencyTwistPatch (angle_m multiPatch integerFrequencyPatchTarget_holds)
open ActualNativeWhitneyLowerTwistChart
  (LowerTwistSource LowerTwistModel lowerTwistBaseline lowerTwistSheetVector)
open ActualNativeWhitneyLowerTwistFit
open ActualNativeWhitneyGlobalIntegerTwist (GlobalIntegerTwistData lowerTwistActualDisk)

private theorem fit_affine_derivative (δ : ℝ) (x : Four) :
    fderiv ℝ (lowerTwistFitAffine δ) x = δ • lowerTwistFitLinear := by
  let c : LowerTwistSource := ((1/2-δ/2,0),(0,0))
  have hAffine : lowerTwistFitAffine δ = fun y => c + (δ • lowerTwistFitLinear) y := by
    funext y
    apply Prod.ext <;> apply Prod.ext
    · change 1/2+δ*(y 0-1/2) = 1/2-δ/2+δ*y 0
      ring
    · change δ*y 1 = 0+δ*y 1
      exact (zero_add _).symm
    · change δ*y 2 = 0+δ*y 2
      exact (zero_add _).symm
    · change δ*y 3 = 0+δ*y 3
      exact (zero_add _).symm
  rw [hAffine]
  exact ((δ • lowerTwistFitLinear).hasFDerivAt.const_add c).fderiv

private theorem fitted_model_bottom_derivative (δ : ℝ) (m : ℤ) (u : ℝ) (w : Plane) :
    mfderiv planeModel LowerTwistModel (lowerTwistFitAffine δ ∘ lowerTwistFitCut m) (u,0) w =
      δ • (w.1 • lowerTwistBottomTime + w.2 • lowerTwistBottomInward m u) := by
  have hGerm : lowerTwistFitCut m =ᶠ[𝓝 ((u,0) : Plane)] multiPatch m := by
    have hOpen : IsOpen {x : Plane | (-1/4 : ℝ) < x.2} := isOpen_lt continuous_const continuous_snd
    have hq : ((u,0) : Plane) ∈ {x : Plane | (-1/4 : ℝ) < x.2} := by norm_num
    filter_upwards [hOpen.mem_nhds hq] with x hx
    exact lowerTwistFitCut_eq_patch m x (le_of_lt hx)
  obtain ⟨_,_,_,_,_,_,hTime,hInward,_⟩ := integerFrequencyPatchTarget_holds.1.2.2 m
  have hT : lowerTwistFitLinear (fderiv ℝ (multiPatch m) (u,0) (1,0)) = lowerTwistBottomTime := by
    rw [hTime u 1]
    rfl
  have hI : lowerTwistFitLinear (fderiv ℝ (multiPatch m) (u,0) (0,1)) = lowerTwistBottomInward m u := by
    rw [hInward u]
    rfl
  have hExpand : w = w.1 • ((1,0) : Plane) + w.2 • ((0,1) : Plane) := by
    apply Prod.ext <;> simp
  have hLinear : lowerTwistFitLinear (fderiv ℝ (multiPatch m) (u,0) w) =
      w.1 • lowerTwistBottomTime + w.2 • lowerTwistBottomInward m u := by
    calc
      _ = lowerTwistFitLinear (fderiv ℝ (multiPatch m) (u,0)
          (w.1 • ((1,0) : Plane) + w.2 • ((0,1) : Plane))) :=
        congrArg (fun z : Plane => lowerTwistFitLinear (fderiv ℝ (multiPatch m) (u,0) z)) hExpand
      _ = _ := by simp only [map_add,map_smul,hT,hI]
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (lowerTwistFitAffine δ ∘ lowerTwistFitCut m) (u,0) w = _
  rw [fderiv_comp (u,0) ((lowerTwistFitAffine_contDiff δ).differentiable (by simp)).differentiableAt
    ((lowerTwistFitCut_contDiff m).differentiable (by simp)).differentiableAt,
    fit_affine_derivative δ,hGerm.fderiv_eq]
  exact congrArg (fun z : LowerTwistSource => δ • z) hLinear

private theorem sheet_vector_outside_bottom_span (m : ℤ) (u : ℝ) :
    lowerTwistSheetVector ∉ Submodule.span ℝ
      ({lowerTwistBottomTime,lowerTwistBottomInward m u} : Set LowerTwistSource) := by
  intro h
  obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp h
  have hSecond := congrArg (fun z : LowerTwistSource => z.1.2) he
  have hFourth := congrArg (fun z : LowerTwistSource => z.2.2) he
  change a*0+b*Real.sin (angle_m m u) = 1 at hSecond
  change a*0+b*(-Real.sin (angle_m m u)/2) = 0 at hFourth
  nlinarith

theorem nativeWhitneyTwistBottomQuotientTarget_holds : nativeWhitneyTwistBottomQuotientTarget := by
  intro X _ _ _ _ β Ψ r V sphereSheet forbidden δ m hBox h u hq q z p β' D C M
  let fit := h.fit
  let A : Plane → LowerTwistSource := lowerTwistFitAffine δ ∘ lowerTwistFitCut m
  have hClosed := lowerTwistFitDomain_subset_closed hq
  have hBaseline : lowerTwistFitAffine δ (straightBaseline q) = p := by
    simp [q,p,lowerTwistFitAffine,straightBaseline,lowerTwistBaseline]
  have hModelAt : A q = p := by
    change lowerTwistFitAffine δ (lowerTwistFitCut m (u,0)) = p
    rw [fit.cut_bottom u]
    exact hBaseline
  have hp : p ∈ Ψ.source := hBox (hModelAt ▸ fit.fit_cut hClosed)
  have hOld : Ψ p = β z := by
    have hRead := (fit.baseline q hClosed).1
    rw [hBaseline] at hRead
    exact hRead
  have hNew : β' z = β z := (h.model_read q hq).trans (fit.physical_bottom q hq rfl)
  have hFront : z ∈ planeCoordinates ⁻¹' frontier lens := (fit.source_side q hq).2.1.mpr rfl
  have hGerm : β' ∘ lowerTwistFitSource δ =ᶠ[𝓝 q] Ψ ∘ A := by
    filter_upwards [fit.domain_open.mem_nhds hq] with x hx
    exact h.model_read x hx
  have hA : ContMDiff planeModel LowerTwistModel ∞ A := (fit.affine_smooth.comp fit.cut_smooth).contMDiff
  have hSrc : ContMDiff planeModel IPlane ∞ (lowerTwistFitSource δ) := fit.source_smooth.contMDiff
  have hInv : ContMDiff IPlane planeModel ∞ (lowerTwistFitInverse δ) := fit.inverse_smooth.contMDiff
  let S : Plane →L[ℝ] ℂ := mfderiv planeModel IPlane (lowerTwistFitSource δ) q
  have hRead (w : Plane) : D (S w) =
      C (δ • (w.1 • lowerTwistBottomTime + w.2 • lowerTwistBottomInward m u)) := by
    have hLeft := mfderiv_comp_apply q (h.smooth.mdifferentiableAt (by simp))
      (hSrc.mdifferentiableAt (by simp)) w
    have hRight := mfderiv_comp_apply_of_eq q (Ψ.mdifferentiableAt (by simp) hp)
      (hA.mdifferentiableAt (by simp)) hModelAt w
    have hEqual := DFunLike.congr_fun (hGerm.mfderiv_eq (I := planeModel) (I' := JFour)) w
    exact hLeft.symm.trans (hEqual.trans (hRight.trans
      (congrArg C (fitted_model_bottom_derivative δ m u w))))
  have hSourceInv : lowerTwistFitSource δ ∘ lowerTwistFitInverse δ =ᶠ[𝓝 z] id :=
    Filter.Eventually.of_forall fit.source_right_inv
  have hSurj : Surjective S := by
    intro w
    refine ⟨mfderiv IPlane planeModel (lowerTwistFitInverse δ) z w,?_⟩
    have hD := mfderiv_comp_apply_of_eq z (hSrc.mdifferentiableAt (by simp))
      (hInv.mdifferentiableAt (by simp)) (fit.source_left_inv q) w
    rw [hSourceInv.mfderiv_eq,mfderiv_id] at hD
    exact hD.symm
  have hSpan : D.range = M.map C.toLinearMap := by
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨a,ha⟩ := hSurj w
      refine ⟨δ • (a.1 • lowerTwistBottomTime + a.2 • lowerTwistBottomInward m u),?_,?_⟩
      · exact M.smul_mem δ (Submodule.mem_span_pair.mpr ⟨a.1,a.2,rfl⟩)
      · exact (hRead a).symm.trans (congrArg D ha)
    · rintro ⟨w,hw,hcw⟩
      obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp hw
      have hScale (x : ℝ) : δ*(x/δ) = x := by field_simp [fit.pos.ne']
      have hModel : δ • ((a/δ) • lowerTwistBottomTime + (b/δ) • lowerTwistBottomInward m u) = w := by
        rw [smul_add,smul_smul,smul_smul,hScale,hScale]
        exact he
      exact ⟨S (a/δ,b/δ),(hRead (a/δ,b/δ)).trans ((congrArg C hModel).trans hcw)⟩
  refine ⟨hFront,hNew,hOld,hp,hRead,hSpan,?_⟩
  intro hZero
  have hMem := (Submodule.Quotient.mk_eq_zero D.range).mp hZero
  rw [hSpan] at hMem
  obtain ⟨v,hv,hCv⟩ := hMem
  have hInj : Injective C :=
    ((Ψ.isLocalDiffeomorphAt LowerTwistModel JFour ∞ hp).isInvertible_mfderiv (by simp)).injective
  have he : v = lowerTwistSheetVector := hInj hCv
  exact sheet_vector_outside_bottom_span m u (he ▸ hv)

#print axioms nativeWhitneyTwistBottomQuotientTarget_holds
end Poincare4D.ActualNativeWhitneyTwistBottomQuotient
