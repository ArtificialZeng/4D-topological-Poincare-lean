import WholePatchQuotient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualWholePatchQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFramingObstruction ActualNegativeLocalWinding

theorem globalReading_u (q : Plane) : globalReading q (uColumn q)=0 := by
  change out (fullMap q (uColumn q))=0
  rw [fullMap_u]
  apply (out_zero_iff _).mpr
  simp [e0]
theorem globalReading_v (q : Plane) (hv : 0≤q.2) : globalReading q (vColumn q)=0 := by
  change out (fullMap q (vColumn q))=0
  rw [fullMap_v q hv]
  apply (out_zero_iff _).mpr
  simp [ClosedBoundaryTwistPatch.e3]

theorem transition_apply (q : Plane) (z : ℂ) : transition globalReading q z=
    globalReading q (z.re • ClosedBoundaryTwistPatch.e2+z.im • ClosedBoundaryTwistPatch.e3) := rfl

theorem actual_transition (q : Plane) (hv : 0≤q.2) (ha : aCoeff q≠0) (w : Four) :
    globalReading q w=transition globalReading q (complexify (ClosedBoundaryTwistPatch.reading q w)) := by
  have hd := congrArg (globalReading q) (actual_decomposition q ha w)
  simp only [map_add,map_smul,globalReading_u,globalReading_v q hv,smul_zero,zero_add] at hd
  rw [transition_apply]
  convert hd using 1 <;> simp [complexify,Complex.equivRealProdCLM_symm_apply]

theorem transition_bijective (q : Plane) (hv : 0≤q.2) (ha : aCoeff q≠0) :
    Bijective (transition globalReading q) := by
  constructor
  · apply (transition globalReading q).toLinearMap.ker_eq_bot.mp
    ext z
    change transition globalReading q z=0 ↔ z=0
    constructor
    · intro hz
      have hm : z.re • ClosedBoundaryTwistPatch.e2+z.im • ClosedBoundaryTwistPatch.e3∈
          (fderiv ℝ completePatch q).range := by
        rw [←globalReading_kernel q hv]
        exact hz
      have hr : ClosedBoundaryTwistPatch.reading q
          (z.re • ClosedBoundaryTwistPatch.e2+z.im • ClosedBoundaryTwistPatch.e3)=0 := by
        change _∈(ClosedBoundaryTwistPatch.reading q).ker
        rw [ClosedBoundaryTwistPatch.reading_kernel q ha]
        exact hm
      rw [map_add,map_smul,map_smul,reading_e2,reading_e3] at hr
      have hp : (z.re,z.im)=(0,0) := by simpa [smul_eq_mul] using hr
      exact Complex.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)
    · rintro rfl; exact map_zero _
  · intro z
    obtain ⟨w,hw⟩ := globalReading_surjective q hv z
    exact ⟨complexify (ClosedBoundaryTwistPatch.reading q w),(actual_transition q hv ha w).symm.trans hw⟩

theorem transition_continuous : ContinuousOn (transition globalReading) rectangle := by
  unfold transition
  exact globalReading_continuous.clm_comp continuousOn_const

theorem transition_center {τ : ℝ} (ht : flatTime τ=1/4) :
    transition globalReading (τ,1/4)=ContinuousLinearMap.id ℝ ℂ := by
  ext z
  rw [transition_apply,center_normalization ht,map_add,map_smul,map_smul,reading_e2,reading_e3]
  simpa [complexify,smul_eq_mul] using Complex.equivRealProdCLM.symm_apply_apply z
end Poincare4D.ActualWholePatchQuotient
