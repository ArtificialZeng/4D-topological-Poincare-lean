import HouseholderAlgebra
import WholePatchPole
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualWholePatchQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFramingObstruction ActualNegativeLocalWinding

def fullMap (q : Plane) : Four→L[ℝ]Four :=
  (reflect (aCoeff q) (bCoeff q) (dCoeff q) (lengthV q)).comp (shear q)
def out : Four→L[ℝ]ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
  ((ContinuousLinearMap.proj 2).prod (-ContinuousLinearMap.proj 1))
def globalReading (q : Plane) : Four→L[ℝ]ℂ := out.comp (fullMap q)

theorem fullMap_injective (q : Plane) (hv : 0≤q.2) : Injective (fullMap q) :=
  (reflect_involutive _ _ _ _ (lengthV_pos q) (pole_clearance q hv) (lengthV_sq q)).injective.comp (shear_injective q)
theorem fullMap_surjective (q : Plane) (hv : 0≤q.2) : Surjective (fullMap q) :=
  (reflect_involutive _ _ _ _ (lengthV_pos q) (pole_clearance q hv) (lengthV_sq q)).surjective.comp (shear_surjective q)

theorem fullMap_zero (q : Plane) (w : Four) : fullMap q w 0=w 0 := by
  change reflect _ _ _ _ (shear q w) 0=w 0
  rw [reflect_zero,shear_zero]
theorem fullMap_u (q : Plane) : fullMap q (uColumn q)=e0 := by
  change reflect _ _ _ _ (shear q (uColumn q))=e0
  rw [shear_u,reflect_e0]
theorem fullMap_v (q : Plane) (hv : 0≤q.2) : fullMap q (vColumn q)= -lengthV q • ClosedBoundaryTwistPatch.e3 := by
  change reflect _ _ _ _ (shear q (vColumn q))= _
  rw [shear_v]
  have he : vColumn q=![0,aCoeff q,bCoeff q,dCoeff q] := by
    ext i; fin_cases i <;> simp [v_zero,v_one,v_two,v_three]
  rw [he]
  exact reflect_vertical _ _ _ _ (lengthV_pos q) (pole_clearance q hv) (lengthV_sq q)

theorem out_zero_iff (w : Four) : out w=0 ↔ w 1=0 ∧ w 2=0 := by
  change Complex.equivRealProdCLM.symm (w 2,-w 1)=0 ↔ _
  rw [←map_zero Complex.equivRealProdCLM.symm,Complex.equivRealProdCLM.symm.injective.eq_iff]
  simp only [Prod.mk_eq_zero,neg_eq_zero]
  exact and_comm

theorem out_surjective : Surjective out := by
  intro z
  refine ⟨![0,-z.im,z.re,0],?_⟩
  change Complex.equivRealProdCLM.symm (z.re,- -z.im)=z
  rw [neg_neg]
  exact Complex.equivRealProdCLM.symm_apply_apply z

theorem globalReading_surjective (q : Plane) (hv : 0≤q.2) : Surjective (globalReading q) :=
  out_surjective.comp (fullMap_surjective q hv)

theorem globalReading_kernel (q : Plane) (hv : 0≤q.2) :
    (globalReading q).ker=(fderiv ℝ completePatch q).range := by
  ext w
  constructor
  · intro hw
    have hz : fullMap q w 1=0 ∧ fullMap q w 2=0 := (out_zero_iff _).mp hw
    refine ⟨(w 0,-(fullMap q w) 3/lengthV q),?_⟩
    apply fullMap_injective q hv
    change fullMap q (fderiv ℝ completePatch q (w 0,-(fullMap q w) 3/lengthV q))=fullMap q w
    rw [column_decomposition,map_add,map_smul,map_smul,fullMap_u,fullMap_v q hv]
    ext i
    fin_cases i
    · simp [e0,ClosedBoundaryTwistPatch.e3,fullMap_zero]
    · simp [e0,ClosedBoundaryTwistPatch.e3,hz.1]
    · simp [e0,ClosedBoundaryTwistPatch.e3,hz.2]
    · simp [e0,ClosedBoundaryTwistPatch.e3,smul_eq_mul]
      field_simp [(lengthV_pos q).ne']
  · rintro ⟨z,rfl⟩
    change out (fullMap q (fderiv ℝ completePatch q z))=0
    rw [column_decomposition,map_add,map_smul,map_smul,fullMap_u,fullMap_v q hv]
    apply (out_zero_iff _).mpr
    simp [e0,ClosedBoundaryTwistPatch.e3]

@[fun_prop] theorem lengthV_continuous : Continuous lengthV := by unfold lengthV; fun_prop

@[fun_prop] theorem continuousAt_smulRight {T : Type*} [TopologicalSpace T]
    {f : T→Four→L[ℝ]ℝ} {v : T→Four} {x : T} (hf : ContinuousAt f x) (hv : ContinuousAt v x) :
    ContinuousAt (fun t=>(f t).smulRight (v t)) x := by
  exact ((ContinuousLinearMap.smulRightL ℝ Four Four).continuous.continuousAt.comp hf).clm_apply hv

theorem globalReading_continuous : ContinuousOn globalReading rectangle := by
  intro q hq
  have hn := lengthV_pos q
  have hh := pole_clearance q hq.2.1
  have ha : ContinuousAt aCoeff q := a_smooth.continuous.continuousAt
  have hb : ContinuousAt bCoeff q := b_smooth.continuous.continuousAt
  have hd : ContinuousAt dCoeff q := d_smooth.continuous.continuousAt
  have hl : ContinuousAt lengthV q := lengthV_continuous.continuousAt
  have hu : ContinuousAt uColumn q := uColumn_smooth.continuous.continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold globalReading fullMap reflect shear poleFunctional poleVector
  fun_prop (disch := positivity)

end Poincare4D.ActualWholePatchQuotient
