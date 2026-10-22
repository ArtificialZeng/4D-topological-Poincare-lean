import TwoSignTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Classical ContDiff
namespace Poincare4D.ActualTwoSignTransitionOrientation
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualPrescribedFramingConsumerSpec ActualFramingCoordinateNaturality
open ActualWholePatchQuotient ActualPositiveBoundaryTwist
open ActualNativePatchBoundaryIndex ActualIntegerFramingObstruction

/-- The actual baseline quotient reading at an unchanged point. -/
theorem globalReading_anchor (w : Four) :
    globalReading anchor.val w=Complex.equivRealProdCLM.symm (-w 3,-w 1) := by
  have ht : angle 0=0 := by simp [angle,flatTime_left (by norm_num : (0:ℝ)≤1/4)]
  have hu : uColumn (0,0)=ActualWholePatchQuotient.e0 := bottom_tangent 0 1
  have hv : vColumn (0,0)=![0,0,1,0] := by simpa [ht,vColumn] using bottom_inward 0
  have ha : aCoeff (0,0)=0 := by simp [aCoeff,hv]
  have hb : bCoeff (0,0)=1 := by simp [bCoeff,hv]
  have hd : dCoeff (0,0)=0 := by simp [dCoeff,hv]
  have hl : lengthV (0,0)=1 := by simp [lengthV,ha,hb,hd]
  apply Complex.ext <;>
    simp [globalReading,fullMap,out,reflect,poleFunctional,poleVector,shear,anchor,hu,ha,hb,hd,hl]

/-- Reflection plus -conjugation changes the WHOLE unchanged reading by -id.
This has positive real determinant; the two coordinates are not equal. -/
theorem modelReading_anchor_neg (w : Four) :
    modelReading true anchor.val w= -(modelReading false anchor.val w) := by
  change -star (globalReading anchor.val (T w))= -(globalReading anchor.val w)
  rw [globalReading_anchor,globalReading_anchor]
  apply Complex.ext <;> simp [T_apply]

/-- Connected-rectangle orientation constancy, reusing the proved genuine
GL homotopy and the winding-one loop instead of assuming an orientation. -/
theorem orientationSign_constant (L : rectangle→(ℂ ≃L[ℝ]ℂ))
    (hc : Continuous (fun p : rectangle × ℂ=>L p.1 p.2)) (q0 q1 : rectangle) :
    orientationSign (L q0)=orientationSign (L q1) := by
  let b : C(Circle,rectangle) := ⟨fun _=>q1,continuous_const⟩
  have h := varyingLinearLoop_winding L hc q0 b (standardTwist 1)
  change integerWinding (linearLoop (L q1) (standardTwist 1))=
    orientationSign (L q0)*integerWinding (standardTwist 1) at h
  rw [linearWindingNaturalityTarget_holds,integerWinding_standardTwist] at h
  simpa using h.symm

theorem twoSignFactorOrientationTarget_holds : twoSignFactorOrientationTarget := by
  intro L0 L1 h0 h1 hread q0 q1
  have he : ∀ z : ℂ,L0 anchor z= -(L1 anchor z) := by
    intro z
    obtain ⟨w,hw⟩ := globalReading_surjective anchor.val anchor.property.2.1 z
    have h := hread w
    rw [modelReading_anchor_neg,map_neg] at h
    change L0 anchor (globalReading anchor.val w)= -(L1 anchor (globalReading anchor.val w)) at h
    simpa only [hw] using h
  have hd : LinearMap.det (L0 anchor : ℂ→ₗ[ℝ]ℂ)=LinearMap.det (L1 anchor : ℂ→ₗ[ℝ]ℂ) := by
    rw [real_det_formula,real_det_formula,he 1,he Complex.I]
    simp
  have hs : orientationSign (L0 anchor)=orientationSign (L1 anchor) := by
    simp only [orientationSign,hd]
  exact (orientationSign_constant L0 h0 q0 anchor).trans
    (hs.trans (orientationSign_constant L1 h1 anchor q1))
end Poincare4D.ActualTwoSignTransitionOrientation
