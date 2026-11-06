import NativeWhitneyLowerTwistFitTarget
import IntegerFrequencyFinal
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff

namespace Poincare4D.ActualNativeWhitneyLowerTwistFit
open ActualBoundaryTwistStrip (Plane Four)
open ClosedBoundaryTwistPatch (straightBaseline)
open ActualIntegerFrequencyTwistPatch (multiPatch integerFrequencyPatchTarget_holds)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource lowerTwistCenter)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistOriginalSource lowerTwistClosedBox)
open ActualCollarImmersionBridge (planeCoordinates)

theorem lowerTwistFitDomain_open : IsOpen lowerTwistFitDomain := isOpen_Ioo.prod isOpen_Ioo

theorem lowerTwistFitDomain_closure : closure lowerTwistFitDomain = lowerTwistFitClosed := by
  unfold lowerTwistFitDomain lowerTwistFitClosed
  rw [closure_prod_eq,closure_Ioo (by norm_num : (-1 : ℝ) ≠ 2),
    closure_Ioo (by norm_num : (-1 : ℝ) ≠ 3)]

theorem lowerTwistFitDomain_subset_closed : lowerTwistFitDomain ⊆ lowerTwistFitClosed :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩

theorem lowerTwistFitSupport_compact : IsCompact lowerTwistFitSupport :=
  isCompact_Icc.prod isCompact_Icc

theorem lowerTwistFitSupport_subset : lowerTwistFitSupport ⊆ lowerTwistFitDomain := by
  intro q h
  rcases h with ⟨⟨hu₀,hu₁⟩,⟨hv₀,hv₁⟩⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem lowerTwistFitCutoff_zero (v : ℝ) (hv : v ≤ -1/2) : lowerTwistFitCutoff v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem lowerTwistFitCutoff_one (v : ℝ) (hv : -1/4 ≤ v) : lowerTwistFitCutoff v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem lowerTwistFitCut_eq_patch (m : ℤ) (q : Plane) (hq : -1/4 ≤ q.2) :
    lowerTwistFitCut m q = multiPatch m q := by
  rw [lowerTwistFitCut,lowerTwistFitCutoff_one _ hq,one_smul]
  abel

theorem lowerTwistFitCut_off_support (m : ℤ) :
    EqOn (lowerTwistFitCut m) straightBaseline lowerTwistFitSupportᶜ := by
  intro q hq
  by_cases hv : q.2 ≤ -1/2
  · rw [lowerTwistFitCut,lowerTwistFitCutoff_zero _ hv,zero_smul,add_zero]
  have hOutside : q.1 < 1/4 ∨ 3/4 < q.1 ∨ 1 < q.2 := by
    by_contra! h
    exact hq ⟨⟨h.1,h.2.1⟩,⟨(lt_of_not_ge hv).le,h.2.2⟩⟩
  have hFlat := (integerFrequencyPatchTarget_holds.1.2.2 m).2.2.2.1
  rw [lowerTwistFitCut,hFlat hOutside,sub_self,smul_zero,add_zero]

private theorem lowerTwistFitBaseline_contDiff : ContDiff ℝ ∞ straightBaseline := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [straightBaseline] <;> fun_prop

theorem lowerTwistFitCut_contDiff (m : ℤ) : ContDiff ℝ ∞ (lowerTwistFitCut m) := by
  have hM := (integerFrequencyPatchTarget_holds.1.2.2 m).1
  have hB := lowerTwistFitBaseline_contDiff
  have hχ : ContDiff ℝ ∞ (fun q : Plane => lowerTwistFitCutoff q.2) := by
    unfold lowerTwistFitCutoff
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  exact hB.add (hχ.smul (hM.sub hB))

theorem lowerTwistFitCut_zero : lowerTwistFitCut 0 = straightBaseline := by
  funext q
  rw [lowerTwistFitCut,integerFrequencyPatchTarget_holds.1.1,sub_self,smul_zero,add_zero]

theorem lowerTwistFitCut_bottom (m : ℤ) (u : ℝ) :
    lowerTwistFitCut m (u,0) = straightBaseline (u,0) := by
  rw [lowerTwistFitCut_eq_patch m (u,0) (by norm_num)]
  exact (integerFrequencyPatchTarget_holds.1.2.2 m).2.2.2.2.2.1 u

theorem lowerTwistFitCut_eq_baseline_of_two_zero (m : ℤ) (q : Plane) (hq : 0 ≤ q.2)
    (h₁ : lowerTwistFitCut m q 1 = 0) (h₃ : lowerTwistFitCut m q 3 = 0) :
    lowerTwistFitCut m q = straightBaseline q := by
  by_cases h0 : q.2 = 0
  · rw [show q = (q.1,0) from Prod.ext rfl h0]
    exact lowerTwistFitCut_bottom m _
  have hm := lowerTwistFitCut_eq_patch m q (by linarith)
  rw [hm] at h₁ h₃ ⊢
  let a := ClosedBoundaryTwistPatch.amplitude q.2
  let s := Real.sin (ActualIntegerFrequencyTwistPatch.angle_m m q.1)
  let c := Real.cos (ActualIntegerFrequencyTwistPatch.angle_m m q.1)
  have ha : a*s = 0 := h₁
  have hc : -a*s/2 + q.2*a*(1-c) = 0 := h₃
  have hn : q.2*(a*(1-c)) = 0 := by nlinarith [ha,hc]
  have hz := (mul_eq_zero.mp hn).resolve_left h0
  funext j
  fin_cases j
  · rfl
  · exact h₁
  · change q.2+a*(c-1) = q.2
    nlinarith [hz]
  · exact h₃

def lowerTwistFitLinear : Four →L[ℝ] LowerTwistSource :=
  ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)).prod
    ((ContinuousLinearMap.proj 2).prod (ContinuousLinearMap.proj 3))

theorem lowerTwistFitLinear_injective : Injective lowerTwistFitLinear := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg (fun q : LowerTwistSource => q.1.1) h
  · exact congrArg (fun q : LowerTwistSource => q.1.2) h
  · exact congrArg (fun q : LowerTwistSource => q.2.1) h
  · exact congrArg (fun q : LowerTwistSource => q.2.2) h

private theorem lowerTwistFitAffine_eq (δ : ℝ) (x : Four) :
    lowerTwistFitAffine δ x = (((1/2-δ/2,0),(0,0)) : LowerTwistSource) +
      (δ • lowerTwistFitLinear) x := by
  apply Prod.ext
  · apply Prod.ext
    · change 1/2+δ*(x 0-1/2) = 1/2-δ/2+δ*x 0
      ring
    · change δ*x 1 = 0+δ*x 1
      exact (zero_add _).symm
  · apply Prod.ext
    · change δ*x 2 = 0+δ*x 2
      exact (zero_add _).symm
    · change δ*x 3 = 0+δ*x 3
      exact (zero_add _).symm

private theorem lowerTwistFitAffine_fun (δ : ℝ) :
    lowerTwistFitAffine δ = fun x =>
      (((1/2-δ/2,0),(0,0)) : LowerTwistSource) + (δ • lowerTwistFitLinear) x :=
  funext (lowerTwistFitAffine_eq δ)

theorem lowerTwistFitAffine_contDiff (δ : ℝ) : ContDiff ℝ ∞ (lowerTwistFitAffine δ) := by
  rw [lowerTwistFitAffine_fun]
  exact contDiff_const.add (δ • lowerTwistFitLinear).contDiff

theorem lowerTwistFitAffine_injective {δ : ℝ} (hδ : 0 < δ) :
    Injective (lowerTwistFitAffine δ) := by
  intro x y h
  rw [lowerTwistFitAffine_eq,lowerTwistFitAffine_eq] at h
  apply lowerTwistFitLinear_injective
  exact (smul_right_injective LowerTwistSource hδ.ne') (add_left_cancel h)

theorem lowerTwistFitAffine_rank {δ : ℝ} (hδ : 0 < δ) (x : Four) :
    Injective (fderiv ℝ (lowerTwistFitAffine δ) x) := by
  have hD : HasFDerivAt (lowerTwistFitAffine δ) (δ • lowerTwistFitLinear) x := by
    rw [lowerTwistFitAffine_fun]
    exact (δ • lowerTwistFitLinear).hasFDerivAt.const_add _
  rw [hD.fderiv]
  exact (smul_right_injective LowerTwistSource hδ.ne').comp lowerTwistFitLinear_injective

private def lowerTwistFitDisplacement (x : Four) : LowerTwistSource :=
  ((x 0-1/2,x 1),(x 2,x 3))

private theorem lowerTwistFitDisplacement_continuous : Continuous lowerTwistFitDisplacement := by
  unfold lowerTwistFitDisplacement
  fun_prop

private theorem lowerTwistFitAffine_displacement (δ : ℝ) (x : Four) :
    lowerTwistFitAffine δ x - lowerTwistCenter = δ • lowerTwistFitDisplacement x := by
  apply Prod.ext
  · apply Prod.ext
    · change 1/2+δ*(x 0-1/2)-1/2 = δ*(x 0-1/2)
      ring
    · change δ*x 1 - 0 = δ*x 1
      exact sub_zero _
  · apply Prod.ext
    · change δ*x 2 - 0 = δ*x 2
      exact sub_zero _
    · change δ*x 3 - 0 = δ*x 3
      exact sub_zero _

private theorem lowerTwistClosedBox_eq_closedBall (r : ℝ) :
    lowerTwistClosedBox r = closedBall lowerTwistCenter r := by
  unfold lowerTwistClosedBox lowerTwistCenter
  rw [closedBall_prod_same,closedBall_prod_same,closedBall_prod_same]

theorem lowerTwistFit_common_scale (r : ℝ) (hr : 0 < r) (m : ℤ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
      MapsTo (lowerTwistFitAffine δ ∘ lowerTwistFitCut m) lowerTwistFitClosed
        (lowerTwistClosedBox r) ∧
      MapsTo (lowerTwistFitAffine δ ∘ straightBaseline) lowerTwistFitClosed
        (lowerTwistClosedBox r) := by
  let K := lowerTwistFitClosed
  let G := lowerTwistFitDisplacement ∘ lowerTwistFitCut m
  let H := lowerTwistFitDisplacement ∘ straightBaseline
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hG : Continuous G := lowerTwistFitDisplacement_continuous.comp
    (lowerTwistFitCut_contDiff m).continuous
  have hB := lowerTwistFitBaseline_contDiff.continuous
  have hH : Continuous H := lowerTwistFitDisplacement_continuous.comp hB
  have hCompact := (hK.image hG).union (hK.image hH)
  obtain ⟨C,hC⟩ := hCompact.isBounded.exists_norm_le
  let M := max C 0
  have hM₀ : 0 ≤ M := le_max_right C 0
  have hCM : C ≤ M := le_max_left C 0
  let δ := r/(M+1)
  have hDen : 0 < M+1 := by linarith
  have hδ : 0 < δ := div_pos hr hDen
  have hδr : δ ≤ r := by
    apply (div_le_iff₀ hDen).mpr
    nlinarith [mul_nonneg hr.le hM₀]
  have hFit (x : Four) (hx : ‖lowerTwistFitDisplacement x‖ ≤ M) :
      lowerTwistFitAffine δ x ∈ lowerTwistClosedBox r := by
    rw [lowerTwistClosedBox_eq_closedBall,mem_closedBall,dist_eq_norm,
      lowerTwistFitAffine_displacement,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    calc
      _ ≤ δ*(M+1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = r := div_mul_cancel₀ r hDen.ne'
  refine ⟨δ,hδ,hδr,?_,?_⟩
  · intro q hq
    exact hFit _ ((hC _ (Or.inl ⟨q,hq,rfl⟩)).trans hCM)
  · intro q hq
    exact hFit _ ((hC _ (Or.inr ⟨q,hq,rfl⟩)).trans hCM)

theorem lowerTwistFitSource_coord (δ : ℝ) (q : Plane) :
    planeCoordinates (lowerTwistFitSource δ q) = (1/2+δ*(q.1-1/2),δ*q.2) :=
  planeCoordinates.apply_symm_apply _

theorem lowerTwistFitSource_contDiff (δ : ℝ) : ContDiff ℝ ∞ (lowerTwistFitSource δ) := by
  change ContDiff ℝ ∞ (fun q : Plane =>
    planeCoordinates.symm (1/2+δ*(q.1-1/2),δ*q.2))
  exact planeCoordinates.symm.contDiff.comp (by fun_prop)

theorem lowerTwistFitInverse_contDiff (δ : ℝ) : ContDiff ℝ ∞ (lowerTwistFitInverse δ) := by
  unfold lowerTwistFitInverse
  exact (((planeCoordinates.contDiff.fst.sub contDiff_const).div_const δ).add contDiff_const).prodMk
    (planeCoordinates.contDiff.snd.div_const δ)

theorem lowerTwistFitSource_left_inv {δ : ℝ} (hδ : 0 < δ) :
    LeftInverse (lowerTwistFitInverse δ) (lowerTwistFitSource δ) := by
  intro q
  unfold lowerTwistFitInverse
  rw [lowerTwistFitSource_coord]
  apply Prod.ext
  · change ((1/2+δ*(q.1-1/2))-1/2)/δ+1/2 = q.1
    field_simp [hδ.ne']
    ring
  · change (δ*q.2)/δ = q.2
    exact mul_div_cancel_left₀ q.2 hδ.ne'

theorem lowerTwistFitSource_right_inv {δ : ℝ} (hδ : 0 < δ) :
    RightInverse (lowerTwistFitInverse δ) (lowerTwistFitSource δ) := by
  intro z
  apply planeCoordinates.injective
  rw [lowerTwistFitSource_coord]
  unfold lowerTwistFitInverse
  apply Prod.ext
  · change 1/2+δ*((((planeCoordinates z).1-1/2)/δ+1/2)-1/2) = (planeCoordinates z).1
    field_simp [hδ.ne']
    ring
  · change δ*((planeCoordinates z).2/δ) = (planeCoordinates z).2
    exact mul_div_cancel₀ _ hδ.ne'

theorem lowerTwistFitInverse_rank {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    Injective (fderiv ℝ (lowerTwistFitInverse δ) z) := by
  have hComp : lowerTwistFitSource δ ∘ lowerTwistFitInverse δ = id :=
    funext (lowerTwistFitSource_right_inv hδ)
  have hD := fderiv_comp z
    ((lowerTwistFitSource_contDiff δ).differentiable (by simp) (lowerTwistFitInverse δ z))
    ((lowerTwistFitInverse_contDiff δ).differentiable (by simp) z)
  rw [hComp,fderiv_id] at hD
  have hInv : LeftInverse
      (fderiv ℝ (lowerTwistFitSource δ) (lowerTwistFitInverse δ z))
      (fderiv ℝ (lowerTwistFitInverse δ) z) :=
    fun v => DFunLike.congr_fun hD.symm v
  exact hInv.injective

theorem lowerTwistFitModel_rank {δ : ℝ} (hδ : 0 < δ) (m : ℤ) (q : Plane) (hq : 0 ≤ q.2) :
    Injective (fderiv ℝ (lowerTwistFitAffine δ ∘ lowerTwistFitCut m) q) := by
  have ho : IsOpen {p : Plane | (-1/4 : ℝ) < p.2} := isOpen_lt continuous_const continuous_snd
  have heq : (lowerTwistFitAffine δ ∘ lowerTwistFitCut m) =ᶠ[𝓝 q]
      (lowerTwistFitAffine δ ∘ multiPatch m) := by
    filter_upwards [ho.mem_nhds (show (-1/4 : ℝ) < q.2 by linarith)] with p hp
    exact congrArg (lowerTwistFitAffine δ) (lowerTwistFitCut_eq_patch m p hp.le)
  have hGeo := integerFrequencyPatchTarget_holds.1.2.2 m
  rw [heq.fderiv_eq,fderiv_comp q
    ((lowerTwistFitAffine_contDiff δ).differentiable (by simp) (multiPatch m q))
    (hGeo.1.differentiable (by simp) q)]
  exact (lowerTwistFitAffine_rank hδ _).comp (hGeo.2.1 q)

end Poincare4D.ActualNativeWhitneyLowerTwistFit
