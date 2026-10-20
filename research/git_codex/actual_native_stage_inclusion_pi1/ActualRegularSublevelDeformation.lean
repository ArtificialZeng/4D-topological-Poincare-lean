import ActualNativeSlabProductsSupplier
import ActualNativeHighHandleUnion
import ActualNativeRegularGap

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap unitInterval

namespace Poincare4D.ActualNativeStageInclusionPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open NativeFlow NativeBoundaryFlow NativeRegularSlabProduct OrderedInteriorSlabs
open ActualNativeRegularSlabProducts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ}

/-- LITERAL original geometric inclusion, not the unrelated regular transport. -/
def sublevelInclusion (hab : a≤b) : C(SublevelSpace g a,SublevelSpace g b) where
  toFun x:=⟨x.val,x.property.trans hab⟩
  continuous_toFun:=continuous_subtype_val.subtype_mk _

/-- Actual output: the literal inclusion has a retraction and a homotopy
fixing EVERY point of the original deep lower, not just a selected basepoint. -/
structure StrongSublevelRetraction (g : CappedCylinder (U:Set P)→ℝ)
    (a b : ℝ) (hab : a≤b) where
  retract : C(SublevelSpace g b,SublevelSpace g a)
  left_inverse : retract.comp (sublevelInclusion hab)=ContinuousMap.id _
  deformation : ContinuousMap.Homotopy (ContinuousMap.id (SublevelSpace g b))
    ((sublevelInclusion hab).comp retract)
  fixes_lower : ∀t (x : SublevelSpace g a),
    deformation (t,sublevelInclusion hab x)=sublevelInclusion hab x

omit [T2Space P] in
/-- Consume the actual whole-band field/complete dynamics, with its rate=-1.
The variable time max(0,g(x)-a) gives a true strong sublevel deformation. -/
theorem exists_strong_sublevel_retraction_of_actual_product
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (hab : a<b)
    (hproduct : HasNativeRegularSlabProduct U g a b) :
    Nonempty (StrongSublevelRetraction g a b hab.le) := by
  obtain ⟨V,_hV,_hcompact,hrate,hbounds,_htan,_hnonzero,_hlocal,_hcomplete,
    Φ,hzero,hcurve,hadd,hcont,_hends,_hstationary,_H,_⟩ := hproduct
  let τ : CappedCylinder (U:Set P)→ℝ := fun x=>max 0 (g x-a)
  have hτ : Continuous τ := continuous_const.max (hg.continuous.sub continuous_const)
  have hτnonneg (x) : 0≤τ x := le_max_left _ _
  have hτzero (x) (hx:g x≤a) : τ x=0 := max_eq_left (sub_nonpos.mpr hx)
  have htarget (x : SublevelSpace g b) : g (Φ x.val (τ x.val))≤a := by
    by_cases hx:g x.val≤a
    · rw [hτzero x.val hx,hzero]
      exact hx
    · have hxa : a<g x.val := lt_of_not_ge hx
      have ht : τ x.val=g x.val-a := max_eq_right (sub_nonneg.mpr hxa.le)
      rw [ht]
      have h := (native_integralCurve_slab_rate g hg V hrate hbounds (hcurve x.val)
        (g x.val-a)
        (by simpa only [hzero] using (show g x.val∈Icc a b from ⟨hxa.le,x.property⟩))
        (by rw [hzero,sub_sub_cancel];exact ⟨le_rfl,hab.le⟩)).1
      rw [hzero,sub_sub_cancel] at h
      exact h.le
  let r : C(SublevelSpace g b,SublevelSpace g a) := {
    toFun:=fun x=>⟨Φ x.val (τ x.val),htarget x⟩
    continuous_toFun:=(hcont.comp ((hτ.comp continuous_subtype_val).prodMk
      continuous_subtype_val)).subtype_mk _ }
  have hleft : r.comp (sublevelInclusion hab.le)=ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact (congrArg (Φ x.val) (hτzero x.val x.property)).trans (hzero x.val)
  have hstay (t : unitInterval) (x : SublevelSpace g b) :
      g (Φ x.val ((t:ℝ)*τ x.val))≤b := by
    have hnonneg : 0≤(t:ℝ)*τ x.val := mul_nonneg t.property.1 (hτnonneg x.val)
    have h := (f_rate_bounds_of_integralCurve g hg V hbounds (hcurve x.val) hnonneg).2
    rw [hzero] at h
    exact h.trans x.property
  let H : ContinuousMap.Homotopy (ContinuousMap.id (SublevelSpace g b))
      ((sublevelInclusion hab.le).comp r) := {
    toContinuousMap:={
      toFun:=fun z=>⟨Φ z.2.val ((z.1:ℝ)*τ z.2.val),hstay z.1 z.2⟩
      continuous_toFun:=(hcont.comp (((continuous_subtype_val.comp continuous_fst).mul
        (hτ.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _ }
    map_zero_left:=by intro x;apply Subtype.ext;change Φ x.val (0*τ x.val)=x.val;rw [zero_mul,hzero]
    map_one_left:=by intro x;apply Subtype.ext;change Φ x.val (1*τ x.val)=Φ x.val (τ x.val);rw [one_mul] }
  refine ⟨{retract:=r,left_inverse:=hleft,deformation:=H,fixes_lower:=?_}⟩
  intro t x
  apply Subtype.ext
  change Φ x.val ((t:ℝ)*τ x.val)=x.val
  rw [hτzero x.val x.property,mul_zero,hzero]

/-- Original actual data internally supply the complete regular field/flow.
No desired deformation, homeomorphism, flow or hproduct is an input. -/
theorem exists_actual_regular_sublevel_retraction
    (D : OriginalMorseData U g f₀ f₁) (hab : a<b)
    (hreg : ∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    Nonempty (StrongSublevelRetraction g a b hab.le) := by
  apply exists_strong_sublevel_retraction_of_actual_product D.smooth hab
  exact has_actual_native_regular_slab_product U g f₀ f₁ D.smooth D.sublevels
    (congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq D))
    (congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq D))
    a b hab hreg hBreg hTreg

end Poincare4D.ActualNativeStageInclusionPi1
