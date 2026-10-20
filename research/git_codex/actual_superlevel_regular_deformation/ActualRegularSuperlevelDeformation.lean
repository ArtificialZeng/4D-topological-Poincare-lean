import ActualRegularSublevelPi1

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap unitInterval

namespace Poincare4D.ActualSuperlevelRegularDeformation
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open NativeFlow NativeBoundaryFlow NativeRegularSlabProduct OrderedInteriorSlabs
open ActualNativeRegularSlabProducts ActualNativeStageInclusionPi1

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {g:CappedCylinder (U:Set P)→ℝ}
  {f₀:P→ℝ} {f₁:U→ℝ} {a b:ℝ}

omit [T2Space P] in
/-- Genuine WHOLE-superlevel deformation using negative time of the actual
positive-g flow, not a presumed negative-function product or compact
superlevel. This fixes every point with g>=b for the entire homotopy. -/
theorem exists_strong_superlevel_retraction_of_actual_product
    (hg:ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (hab:a<b)
    (hproduct:HasNativeRegularSlabProduct U g a b) :
    Nonempty (StrongSublevelRetraction (fun x=>-g x) (-b) (-a)
      (neg_le_neg hab.le)) := by
  obtain ⟨V,_hV,_hcompact,hrate,hbounds,_htan,_hnonzero,_hlocal,_hcomplete,
    Φ,hzero,hcurve,_hadd,hcont,_hends,_hstationary,_H,_⟩:=hproduct
  let τ:CappedCylinder (U:Set P)→ℝ:=fun x=>max 0 (b-g x)
  have hτ:Continuous τ:=continuous_const.max (continuous_const.sub hg.continuous)
  have hτnonneg (x):0≤τ x:=le_max_left _ _
  have hτzero (x) (hx:b≤g x):τ x=0:=max_eq_left (sub_nonpos.mpr hx)
  have htarget (x:SublevelSpace (fun y=>-g y) (-a)):
      -g (Φ x.val (-τ x.val))≤-b:=by
    have hxa:a≤g x.val:=neg_le_neg_iff.mp x.property
    by_cases hx:b≤g x.val
    · rw [hτzero x.val hx,neg_zero,hzero]
      exact neg_le_neg hx
    · have hxb:g x.val<b:=lt_of_not_ge hx
      have ht:τ x.val=b-g x.val:=max_eq_right (sub_nonneg.mpr hxb.le)
      rw [ht]
      have h:=(native_integralCurve_slab_rate g hg V hrate hbounds (hcurve x.val)
        (-(b-g x.val))
        (by simpa only [hzero] using (show g x.val∈Icc a b from ⟨hxa,hxb.le⟩))
        (by rw [hzero];constructor <;> linarith)).1
      rw [hzero] at h
      have heq:g (Φ x.val (-(b-g x.val)))=b:=by linarith
      rw [heq]
  let r:C(SublevelSpace (fun y=>-g y) (-a),SublevelSpace (fun y=>-g y) (-b)):={
    toFun:=fun x=>⟨Φ x.val (-τ x.val),htarget x⟩
    continuous_toFun:=(hcont.comp ((hτ.neg.comp continuous_subtype_val).prodMk
      continuous_subtype_val)).subtype_mk _ }
  have hleft:r.comp (sublevelInclusion (g:=fun y=>-g y) (neg_le_neg hab.le))=
      ContinuousMap.id _:=by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change Φ x.val (-τ x.val)=x.val
    rw [hτzero x.val (neg_le_neg_iff.mp x.property),neg_zero,hzero]
  have hstay (t:unitInterval) (x:SublevelSpace (fun y=>-g y) (-a)):
      -g (Φ x.val (-((t:ℝ)*τ x.val)))≤-a:=by
    have h:=(f_rate_bounds_of_integralCurve_back g hg V hbounds (hcurve x.val)
      (mul_nonneg t.property.1 (hτnonneg x.val))).1
    rw [hzero] at h
    exact neg_le_neg ((neg_le_neg_iff.mp x.property).trans h)
  let H:ContinuousMap.Homotopy (ContinuousMap.id (SublevelSpace (fun y=>-g y) (-a)))
      ((sublevelInclusion (g:=fun y=>-g y) (neg_le_neg hab.le)).comp r):={
    toContinuousMap:={
      toFun:=fun z=>⟨Φ z.2.val (-((z.1:ℝ)*τ z.2.val)),hstay z.1 z.2⟩
      continuous_toFun:=(hcont.comp ((((continuous_subtype_val.comp continuous_fst).mul
        (hτ.comp (continuous_subtype_val.comp continuous_snd))).neg).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _ }
    map_zero_left:=by
      intro x;apply Subtype.ext;change Φ x.val (-(0*τ x.val))=x.val
      rw [zero_mul,neg_zero,hzero]
    map_one_left:=by
      intro x;apply Subtype.ext;change Φ x.val (-(1*τ x.val))=Φ x.val (-τ x.val)
      rw [one_mul] }
  refine ⟨{retract:=r,left_inverse:=hleft,deformation:=H,fixes_lower:=?_}⟩
  intro t x
  apply Subtype.ext
  change Φ x.val (-((t:ℝ)*τ x.val))=x.val
  rw [hτzero x.val (neg_le_neg_iff.mp x.property),mul_zero,neg_zero,hzero]

/-- Original D supplies the POSITIVE-g complete dynamics internally. No
OriginalMorseData(-g), negative compact sublevels, flow or product is input. -/
theorem exists_actual_regular_superlevel_retraction
    (D:OriginalMorseData U g f₀ f₁) (hab:a<b)
    (hreg:∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x)
    (hBreg:∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg:∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    Nonempty (StrongSublevelRetraction (fun x=>-g x) (-b) (-a)
      (neg_le_neg hab.le)) := by
  apply exists_strong_superlevel_retraction_of_actual_product D.smooth hab
  exact has_actual_native_regular_slab_product U g f₀ f₁ D.smooth D.sublevels
    (congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq D))
    (congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq D))
    a b hab hreg hBreg hTreg

end Poincare4D.ActualSuperlevelRegularDeformation
