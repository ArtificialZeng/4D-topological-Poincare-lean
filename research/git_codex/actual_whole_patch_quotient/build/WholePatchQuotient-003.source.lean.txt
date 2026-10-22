import WholePatchReading
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualWholePatchQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFramingObstruction ActualNegativeLocalWinding

def globalQuotientReading (q : Plane) (hv : 0≤q.2) : ClosedBoundaryTwistPatch.Q q→L[ℝ]ℂ :=
  (fderiv ℝ completePatch q).range.liftQL (globalReading q) (le_of_eq (globalReading_kernel q hv).symm)

theorem globalQuotientReading_bijective (q : Plane) (hv : 0≤q.2) : Bijective (globalQuotientReading q hv) := by
  constructor
  · apply (globalQuotientReading q hv).toLinearMap.ker_eq_bot.mp
    ext x
    refine Submodule.Quotient.induction_on _ x ?_
    intro w
    change globalReading q w=0 ↔ (Submodule.Quotient.mk w : ClosedBoundaryTwistPatch.Q q)=0
    rw [Submodule.Quotient.mk_eq_zero,←globalReading_kernel q hv]
    rfl
  · intro z
    obtain ⟨w,hw⟩ := globalReading_surjective q hv z
    exact ⟨Submodule.Quotient.mk w,hw⟩

def globalQuotientEquiv (q : Plane) (hv : 0≤q.2) : ClosedBoundaryTwistPatch.Q q ≃L[ℝ]ℂ := by
  letI : IsClosed ((fderiv ℝ completePatch q).range : Set Four) :=
    (fderiv ℝ completePatch q).range.closed_of_finiteDimensional
  exact (LinearEquiv.ofBijective (globalQuotientReading q hv).toLinearMap (globalQuotientReading_bijective q hv)).toContinuousLinearEquiv

@[simp] theorem globalQuotientEquiv_mk (q : Plane) (hv : 0≤q.2) (w : Four) :
    globalQuotientEquiv q hv (Submodule.Quotient.mk w)=globalReading q w := rfl

theorem global_section_zero {τ : ℝ} (ht : flatTime τ=1/4) (hu : ∀ u : ℝ,flatTime u=1/4 ↔ u=τ)
    (q : Plane) (hq : q∈rectangle) : globalReading q ClosedBoundaryTwistPatch.e1=0 ↔ q=(τ,1/4) := by
  rw [←globalQuotientEquiv_mk q hq.2.1,←map_zero (globalQuotientEquiv q hq.2.1),
    (globalQuotientEquiv q hq.2.1).injective.eq_iff]
  rw [unique_quotient_zero ht hu q.1 q.2 hq.2.1]
  constructor
  · rintro ⟨h1,h2⟩; exact Prod.ext h1 h2
  · rintro rfl; exact ⟨rfl,rfl⟩

theorem global_section_continuous : ContinuousOn (fun q=>globalReading q ClosedBoundaryTwistPatch.e1) rectangle :=
  globalReading_continuous.clm_apply continuousOn_const

theorem center_coefficients {τ : ℝ} (ht : flatTime τ=1/4) :
    aCoeff (τ,1/4)=1 ∧ bCoeff (τ,1/4)=0 ∧ dCoeff (τ,1/4)=0 := by
  have hs := crossing_trig ht
  rw [a_formula,b_formula,d_formula]
  dsimp
  rw [amplitude_low (by norm_num : (1/4:ℝ)≤1/2),amplitude_deriv_low (by norm_num : (1/4:ℝ)<1/2),hs.1,hs.2]
  norm_num

theorem center_normalization {τ : ℝ} (ht : flatTime τ=1/4) (w : Four) :
    globalReading (τ,1/4) w=complexify (ClosedBoundaryTwistPatch.reading (τ,1/4) w) := by
  obtain ⟨ha,hb,hd⟩ := center_coefficients ht
  have hn : lengthV (τ,1/4)=1 := by unfold lengthV; rw [ha,hb,hd]; norm_num
  rw [ClosedBoundaryTwistPatch.reading_apply]
  simp only [ha,hb,hd,zero_div,zero_mul,sub_zero]
  change Complex.equivRealProdCLM.symm ((fullMap (τ,1/4) w) 2,-(fullMap (τ,1/4) w) 1)=_
  unfold complexify
  apply congrArg Complex.equivRealProdCLM.symm
  unfold fullMap
  rw [ha,hb,hd,hn]
  ext <;> simp [reflect,poleFunctional,poleVector,shear,e0,smul_eq_mul,Matrix.vecHead,Matrix.vecTail] <;> ring

end Poincare4D.ActualWholePatchQuotient
