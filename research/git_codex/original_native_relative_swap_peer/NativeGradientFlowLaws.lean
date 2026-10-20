import NativeRelativeGradientFlow
import DifferentialGeometry.Topology.Morse.Strip.StripFlow

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFlow NativeBoundaryFlow

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

namespace RelativeGradientFlow
variable {D:GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)

omit [T2Space P] in
@[simp] theorem flow_zero (x:CappedCylinder (U:Set P)) : F.flow 0 x=x := F.initial x

omit [T2Space P] in
theorem flow_neg_flow (x:CappedCylinder (U:Set P)) (t:ℝ) :
    F.flow (-t) (F.flow t x)=x := by rw [F.add,add_neg_cancel,F.initial]

omit [T2Space P] in
theorem flow_flow_neg (x:CappedCylinder (U:Set P)) (t:ℝ) :
    F.flow t (F.flow (-t) x)=x := by rw [F.add,neg_add_cancel,F.initial]

omit [T2Space P] in
theorem flow_injective (t:ℝ) : Injective (F.flow t) := by
  intro x y h
  have hh := congrArg (F.flow (-t)) h
  simpa only [F.flow_neg_flow] using hh

omit [T2Space P] in
theorem contMDiff_flow (t:ℝ) : ContMDiff fiveModel fiveModel ∞ (F.flow t) :=
  F.smooth.comp (contMDiff_const.prodMk contMDiff_id)

omit [T2Space P] in
theorem continuous_flow (t:ℝ) : Continuous (F.flow t) := (F.contMDiff_flow t).continuous

/-- A genuine smooth ambient diffeomorphism of the original W, retaining
its physical boundary, is derived from the actual complete flow. -/
def toDiffeomorph (t:ℝ) :
    CappedCylinder (U:Set P) ≃ₘ^∞⟮fiveModel,fiveModel⟯ CappedCylinder (U:Set P) where
  toEquiv := { toFun := F.flow t
               invFun := F.flow (-t)
               left_inv := fun x=>F.flow_neg_flow x t
               right_inv := fun x=>F.flow_flow_neg x t }
  contMDiff_toFun := F.contMDiff_flow t
  contMDiff_invFun := F.contMDiff_flow (-t)

omit [T2Space P] in
/-- Actual chart-interior trajectories remain in the native interior for
ALL times; the physical-end invariants are the proof, not a new assumption. -/
theorem flow_interior_iff (x:CappedCylinder (U:Set P)) (t:ℝ) :
    nativeModel.IsInteriorPoint (F.flow t x) ↔ nativeModel.IsInteriorPoint x := by
  rw [nativeModel.isInteriorPoint_iff_not_isBoundaryPoint,
    nativeModel.isInteriorPoint_iff_not_isBoundaryPoint]
  change F.flow t x∉nativeModel.boundary _ ↔ x∉nativeModel.boundary _
  rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
  simp only [mem_union,(F.ends x t).1,(F.ends x t).2]

/-- Original critical points are actually stationary in this native flow. -/
theorem flow_crit {p:CappedCylinder (U:Set P)} (hp:p∈crit) (t:ℝ) : F.flow t p=p := by
  have hz : toNativeField D.V p=0 := by
    change mfderiv fiveModel nativeModel (modelChange U).symm p (D.V p)=0
    exact (congrArg (mfderiv fiveModel nativeModel (modelChange U).symm p)
      (D.V_crit p hp)).trans (ContinuousLinearMap.map_zero _)
  have heq := NativeFlow.integralCurve_eq (I:=nativeModel) (t₀:=0)
    ((toNativeField_smooth D.V D.smooth).of_le (by simp : (1:ℕ∞ω)≤∞))
    (F.native_integral p) (isMIntegralCurve_const hz) (F.initial p)
  exact congrFun heq t

omit [T2Space P] in
theorem hasDerivAt_f_flow (hg:ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (x:CappedCylinder (U:Set P)) (t:ℝ) :
    HasDerivAt (fun s=>g (F.flow s x)) (dfV fiveModel g D.V (F.flow t x)) t :=
  hasDerivAt_df_comp_integralCurve g hg D.V (F.integral x) t

omit [T2Space P] in
theorem f_flow_antitone (hg:ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (x:CappedCylinder (U:Set P)) : Antitone (fun t=>g (F.flow t x)) := by
  apply antitone_of_deriv_nonpos (fun t=>(F.hasDerivAt_f_flow hg x t).differentiableAt)
  intro t
  rw [(F.hasDerivAt_f_flow hg x t).deriv]
  exact (D.rate _).2

omit [T2Space P] in
theorem f_flow_eq_sub (hg:ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {x:CappedCylinder (U:Set P)} {T:ℝ}
    (hstay:∀s∈Icc 0 T,F.flow s x∈D.unitRegion) :
    ∀s∈Icc 0 T,g (F.flow s x)=g x-s := by
  intro s hs
  have h := f_eq_sub_of_integralCurve_on_set g hg D.V D.unitRegion
    (fun y hy=>D.dfV_eq_neg_one_of_mem_unitRegion hy) (F.integral x) hs.1
    (fun u hu=>hstay u ⟨hu.1,hu.2.trans hs.2⟩)
  simpa only [F.initial] using h

end RelativeGradientFlow

/-- The exact flow-comparison input to interior general-position changes.
Native local uniqueness replaces the old Boundaryless-only uniqueness. -/
theorem relative_flow_eq_of_agree
    {D₁ D₂:GradientLikeStrip fiveModel g a b crit}
    (F₁:RelativeGradientFlow D₁) (F₂:RelativeGradientFlow D₂)
    {O:Set (CappedCylinder (U:Set P))} (hO:IsOpen O)
    (hV:∀x∈O,D₁.V x=D₂.V x) {x:CappedCylinder (U:Set P)} {T:ℝ}
    (hmem:∀s∈Ico 0 T,F₁.flow s x∈O) :
    ∀s∈Icc 0 T,F₂.flow s x=F₁.flow s x := by
  have hQ : IsClosed {s:ℝ | F₂.flow s x=F₁.flow s x} :=
    isClosed_eq (F₂.native_integral x).continuous (F₁.native_integral x).continuous
  refine Icc_subset_of_isClosed_of_step hQ (by simp) fun t ht hIcc=>?_
  have hxt : F₂.flow t x=F₁.flow t x := hIcc (right_mem_Icc.mpr ht.1)
  have hγ₁ : IsMIntegralCurveAt (fun s=>F₁.flow s x) (toNativeField D₁.V) t :=
    (F₁.native_integral x).isMIntegralCurveAt t
  have hγ₂ : IsMIntegralCurveAt (fun s=>F₂.flow s x) (toNativeField D₁.V) t := by
    have hev : ∀ᶠs in 𝓝 t,F₂.flow s x∈O :=
      (F₂.native_integral x).continuous.continuousAt.preimage_mem_nhds
        (hO.mem_nhds (hxt ▸ hmem t ht))
    filter_upwards [hev] with s hs
    have h := F₂.native_integral x s
    have heq : toNativeField D₂.V (F₂.flow s x)=toNativeField D₁.V (F₂.flow s x) :=
      congrArg (mfderiv fiveModel nativeModel (modelChange U).symm (F₂.flow s x))
        (hV _ hs).symm
    exact h.congr_mfderiv (congrArg ((1:ℝ→L[ℝ]ℝ).smulRight) heq)
  have heq := NativeFlow.integralCurveAt_eventuallyEq
    ((toNativeField_smooth D₁.V D₁.smooth).of_le (by simp : (1:ℕ∞ω)≤∞)).contMDiffAt
    hγ₁ hγ₂ hxt.symm
  exact nhdsWithin_le_nhds (heq.mono fun _ hs=>hs.symm)

end Poincare4D.NativeRelativeCriticalSwap
