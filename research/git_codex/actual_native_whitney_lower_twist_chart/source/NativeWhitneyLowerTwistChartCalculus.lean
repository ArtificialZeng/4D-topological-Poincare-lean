import NativeWhitneyLowerTwistChartTarget
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyLowerTwistChart
open WholeWhitneyCollar (Plane)

abbrev LowerTwistNormalSource := ℝ × Plane

def lowerTwistTime : LowerTwistSource →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane)

def lowerTwistSide : LowerTwistSource →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane)

def lowerTwistInward : LowerTwistSource →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Plane Plane)

def lowerTwistExtra : LowerTwistSource →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Plane Plane)

def lowerTwistTS : LowerTwistSource →L[ℝ] Plane :=
  lowerTwistTime.prod lowerTwistInward

def lowerTwistDropSide : LowerTwistSource →L[ℝ] LowerTwistNormalSource :=
  lowerTwistTime.prod (ContinuousLinearMap.snd ℝ Plane Plane)

def lowerTwistDropAxis : LowerTwistSource →L[ℝ] LowerTwistNormalSource :=
  lowerTwistTime.prod 0

def lowerTwistInsertSide : LowerTwistNormalSource →L[ℝ] LowerTwistSource :=
  ((ContinuousLinearMap.fst ℝ ℝ Plane).prod 0).prod (ContinuousLinearMap.snd ℝ ℝ Plane)

def lowerTwistNormalRead (G : LowerTwistSource → ℂ × ℂ) (q : LowerTwistNormalSource) :
    ℝ × ℂ := (q.1,(G (lowerTwistInsertSide q)).2)

theorem lowerTwistRead_contDiffOn
    (U : Plane → ℂ × ℂ) (γ ν : ℝ → ℂ) {D : Set Plane} {J : Set ℝ}
    (hU : ContDiffOn ℝ ∞ U D) (hγ : ContDiffOn ℝ ∞ γ J) (hJ : IsOpen J)
    (hν : ContDiff ℝ ∞ ν) (hDJ : MapsTo Prod.fst D J) :
    ContDiffOn ℝ ∞ (lowerTwistRead U γ ν) (lowerTwistTS ⁻¹' D) := by
  have hu : ContDiffOn ℝ ∞ (U ∘ lowerTwistTS) (lowerTwistTS ⁻¹' D) :=
    hU.comp lowerTwistTS.contDiff.contDiffOn (fun _ h => h)
  have hv : ContDiffOn ℝ ∞ (fun t => Complex.I * fderiv ℝ γ t (1 : ℝ)) J :=
    contDiffOn_const.mul
      ((hγ.fderiv_of_isOpen hJ (by simp)).clm_apply contDiffOn_const)
  have hVT : ContDiffOn ℝ ∞ (fun q => Complex.I * fderiv ℝ γ (lowerTwistTime q) (1 : ℝ))
      (lowerTwistTS ⁻¹' D) :=
    hv.comp lowerTwistTime.contDiff.contDiffOn (fun x hx => hDJ (x := lowerTwistTS x) hx)
  have hWT : ContDiffOn ℝ ∞ (fun q => Complex.I * ν (lowerTwistTime q)) (lowerTwistTS ⁻¹' D) :=
    (contDiff_const.mul (hν.comp lowerTwistTime.contDiff)).contDiffOn
  exact (hu.fst.add (lowerTwistSide.contDiff.contDiffOn.smul hVT)).prodMk
    (hu.snd.add (lowerTwistExtra.contDiff.contDiffOn.smul hWT))

theorem lowerTwistRead_fderiv
    (U : Plane → ℂ × ℂ) (γ ν : ℝ → ℂ) {t : ℝ}
    (hU : DifferentiableAt ℝ U (t,0))
    (hγ : DifferentiableAt ℝ (fun x => Complex.I * fderiv ℝ γ x (1 : ℝ)) t)
    (hν : DifferentiableAt ℝ (fun x => Complex.I * ν x) t)
    (q : LowerTwistSource) :
    fderiv ℝ (lowerTwistRead U γ ν) (lowerTwistBaseline t 0) q =
      fderiv ℝ U (t,0) (q.1.1,q.2.1) +
        (q.1.2 • (Complex.I * fderiv ℝ γ t (1 : ℝ)),q.2.2 • (Complex.I * ν t)) := by
  let z := lowerTwistBaseline t 0
  let V : ℝ → ℂ := fun x => Complex.I * fderiv ℝ γ x (1 : ℝ)
  let W : ℝ → ℂ := fun x => Complex.I * ν x
  have hu := hU.hasFDerivAt.comp z lowerTwistTS.hasFDerivAt
  have hv := lowerTwistSide.hasFDerivAt.smul
    (hγ.hasFDerivAt.comp z lowerTwistTime.hasFDerivAt)
  have hw := lowerTwistExtra.hasFDerivAt.smul
    (hν.hasFDerivAt.comp z lowerTwistTime.hasFDerivAt)
  change HasFDerivAt (fun q : LowerTwistSource => lowerTwistSide q • V (lowerTwistTime q))
    (lowerTwistSide z • ((fderiv ℝ V t).comp lowerTwistTime) +
      lowerTwistSide.smulRight (V (lowerTwistTime z))) z at hv
  change HasFDerivAt (fun q : LowerTwistSource => lowerTwistExtra q • W (lowerTwistTime q))
    (lowerTwistExtra z • ((fderiv ℝ W t).comp lowerTwistTime) +
      lowerTwistExtra.smulRight (W (lowerTwistTime z))) z at hw
  have hZeroTerm (A : LowerTwistSource →L[ℝ] ℝ) (B : ℝ → ℂ) (hA : A z = 0) :
      A z • ((fderiv ℝ B t).comp lowerTwistTime) +
        A.smulRight (B (lowerTwistTime z)) = A.smulRight (B t) := by
    apply ContinuousLinearMap.ext
    intro y
    change A z • (fderiv ℝ B t (lowerTwistTime y)) +
      A y • B (lowerTwistTime z) = A y • B t
    rw [hA,show lowerTwistTime z = t from rfl]
    simp only [zero_smul,zero_add]
  rw [hZeroTerm lowerTwistSide V rfl] at hv
  rw [hZeroTerm lowerTwistExtra W rfl] at hw
  have hg : HasFDerivAt (lowerTwistRead U γ ν)
      ((fderiv ℝ U (t,0)).comp lowerTwistTS +
        (lowerTwistSide.smulRight (V t)).prod (lowerTwistExtra.smulRight (W t))) z :=
    hu.add (hv.prodMk hw)
  exact DFunLike.congr_fun hg.fderiv q

theorem lowerTwistAxis_deriv
    (U : Plane → ℂ × ℂ) (γ : ℝ → ℂ) {J : Set ℝ} {t : ℝ}
    (hJ : IsOpen J) (ht : t ∈ J) (hU : DifferentiableAt ℝ U (t,0))
    (hγ : DifferentiableAt ℝ γ t) (hAxis : ∀ x ∈ J, U (x,0) = (γ x,0)) :
    fderiv ℝ U (t,0) (1,0) = (fderiv ℝ γ t (1 : ℝ),0) := by
  have hT : HasDerivAt (fun x : ℝ => (x,(0 : ℝ))) ((1,0) : Plane) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
  have hDU := hU.hasFDerivAt.comp_hasDerivAt t hT
  have hDγ := hγ.hasFDerivAt.hasDerivAt.prodMk (hasDerivAt_const t (0 : ℂ))
  have hGerm : (fun x : ℝ => (γ x,(0 : ℂ))) =ᶠ[𝓝 t] (fun x => U (x,0)) := by
    filter_upwards [hJ.mem_nhds ht] with x hx
    exact (hAxis x hx).symm
  exact (hDU.congr_of_eventuallyEq hGerm).unique hDγ

private theorem pair_smul_eq_zero {a b : ℝ} {z : ℂ} (hz : z ≠ 0)
    (h : a • z + b • (Complex.I * z) = 0) : a = 0 ∧ b = 0 := by
  have hFact : (((a : ℂ) + (b : ℂ) * Complex.I) * z) = 0 := by
    rw [add_mul,mul_assoc,← Complex.real_smul,← Complex.real_smul]
    exact h
  have hSum := (mul_eq_zero.mp hFact).resolve_right hz
  exact ⟨by simpa [Complex.add_re,Complex.mul_re] using congrArg Complex.re hSum,
    by simpa [Complex.add_im,Complex.mul_im] using congrArg Complex.im hSum⟩

private theorem two_column_expansion (L : Plane →L[ℝ] ℂ × ℂ) (a b : ℝ) :
    L (a,b) = a • L (1,0) + b • L (0,1) := by
  have h : a • ((1,0) : Plane) + b • (0,1) = (a,b) := by
    ext <;> simp
  rw [← h,map_add,map_smul,map_smul]

theorem lowerTwistRead_derivative_equiv
    (U : Plane → ℂ × ℂ) (γ ν : ℝ → ℂ) {t : ℝ}
    (hU : DifferentiableAt ℝ U (t,0))
    (hγ : DifferentiableAt ℝ (fun x => Complex.I * fderiv ℝ γ x (1 : ℝ)) t)
    (hν : DifferentiableAt ℝ (fun x => Complex.I * ν x) t)
    (hT : fderiv ℝ U (t,0) (1,0) = (fderiv ℝ γ t (1 : ℝ),0))
    (hS : (fderiv ℝ U (t,0) (0,1)).2 = ν t)
    (hγne : fderiv ℝ γ t (1 : ℝ) ≠ 0) (hνne : ν t ≠ 0) :
    ∃ L : LowerTwistSource ≃L[ℝ] (ℂ × ℂ),
      (L : LowerTwistSource →L[ℝ] (ℂ × ℂ)) =
        fderiv ℝ (lowerTwistRead U γ ν) (lowerTwistBaseline t 0) := by
  let D := fderiv ℝ (lowerTwistRead U γ ν) (lowerTwistBaseline t 0)
  have hZero (q : LowerTwistSource) (hq : D q = 0) : q = 0 := by
    have h := lowerTwistRead_fderiv U γ ν hU hγ hν q
    rw [two_column_expansion,hT] at h
    have hn := congrArg Prod.snd (h.symm.trans hq)
    change q.1.1 • (0 : ℂ) + q.2.1 • (fderiv ℝ U (t,0) (0,1)).2 +
      q.2.2 • (Complex.I * ν t) = 0 at hn
    rw [hS,smul_zero,zero_add] at hn
    obtain ⟨hs,hw⟩ := pair_smul_eq_zero hνne hn
    have hh := congrArg Prod.fst (h.symm.trans hq)
    change q.1.1 • fderiv ℝ γ t (1 : ℝ) + q.2.1 • (fderiv ℝ U (t,0) (0,1)).1 +
      q.1.2 • (Complex.I * fderiv ℝ γ t (1 : ℝ)) = 0 at hh
    rw [hs,zero_smul,add_zero] at hh
    obtain ⟨ht,hv⟩ := pair_smul_eq_zero hγne hh
    exact Prod.ext (Prod.ext ht hv) (Prod.ext hs hw)
  have hInj : Injective D := fun x y hxy =>
    sub_eq_zero.mp (hZero (x-y) (by rw [map_sub,hxy,sub_self]))
  let L := (D.toLinearMap.linearEquivOfInjective hInj
    (by simp [LowerTwistSource,Module.finrank_prod,Complex.finrank_real_complex])).toContinuousLinearEquiv
  exact ⟨L,rfl⟩

theorem lowerTwistNormalRead_derivative_equiv
    (U : Plane → ℂ × ℂ) (γ ν : ℝ → ℂ) {t : ℝ}
    (hG : DifferentiableAt ℝ (lowerTwistRead U γ ν) (lowerTwistBaseline t 0))
    (hU : DifferentiableAt ℝ U (t,0))
    (hγ : DifferentiableAt ℝ (fun x => Complex.I * fderiv ℝ γ x (1 : ℝ)) t)
    (hν : DifferentiableAt ℝ (fun x => Complex.I * ν x) t)
    (hT : fderiv ℝ U (t,0) (1,0) = (fderiv ℝ γ t (1 : ℝ),0))
    (hS : (fderiv ℝ U (t,0) (0,1)).2 = ν t) (hνne : ν t ≠ 0) :
    ∃ L : LowerTwistNormalSource ≃L[ℝ] (ℝ × ℂ),
      HasFDerivAt (lowerTwistNormalRead (lowerTwistRead U γ ν))
        (L : LowerTwistNormalSource →L[ℝ] (ℝ × ℂ)) (t,(0,0)) := by
  let G := lowerTwistRead U γ ν
  let Q := lowerTwistNormalRead G
  let z : LowerTwistNormalSource := (t,(0,0))
  let A := ContinuousLinearMap.fst ℝ ℝ Plane
  let B := ContinuousLinearMap.snd ℝ ℂ ℂ
  let L := A.prod (B.comp ((fderiv ℝ G (lowerTwistBaseline t 0)).comp lowerTwistInsertSide))
  have hAt : lowerTwistInsertSide z = lowerTwistBaseline t 0 := rfl
  have hDG : HasFDerivAt G (fderiv ℝ G (lowerTwistBaseline t 0)) (lowerTwistInsertSide z) := by
    rw [hAt]
    exact hG.hasFDerivAt
  have hL : HasFDerivAt Q L z :=
    A.hasFDerivAt.prodMk (B.hasFDerivAt.comp z (hDG.comp z lowerTwistInsertSide.hasFDerivAt))
  have hZero (q : LowerTwistNormalSource) (hq : L q = 0) : q = 0 := by
    have ht : q.1 = 0 := congrArg Prod.fst hq
    have hn : (fderiv ℝ G (lowerTwistBaseline t 0) (lowerTwistInsertSide q)).2 = 0 :=
      congrArg Prod.snd hq
    have h := lowerTwistRead_fderiv U γ ν hU hγ hν (lowerTwistInsertSide q)
    rw [two_column_expansion,hT] at h
    change fderiv ℝ G (lowerTwistBaseline t 0) (lowerTwistInsertSide q) =
      q.1 • (fderiv ℝ γ t (1 : ℝ), (0 : ℂ)) +
      q.2.1 • fderiv ℝ U (t,0) (0,1) +
      ((0 : ℝ) • (Complex.I * fderiv ℝ γ t (1 : ℝ)),q.2.2 • (Complex.I * ν t)) at h
    rw [h] at hn
    change q.1 • (0 : ℂ) + q.2.1 • (fderiv ℝ U (t,0) (0,1)).2 +
      q.2.2 • (Complex.I * ν t) = 0 at hn
    rw [hS,smul_zero,zero_add] at hn
    obtain ⟨hs,hw⟩ := pair_smul_eq_zero hνne hn
    exact Prod.ext ht (Prod.ext hs hw)
  have hInj : Injective L := fun x y hxy =>
    sub_eq_zero.mp (hZero (x-y) (by rw [map_sub,hxy,sub_self]))
  let E := (L.toLinearMap.linearEquivOfInjective hInj
    (by simp [Module.finrank_prod,Complex.finrank_real_complex])).toContinuousLinearEquiv
  exact ⟨E,hL⟩

end Poincare4D.ActualNativeWhitneyLowerTwistChart
