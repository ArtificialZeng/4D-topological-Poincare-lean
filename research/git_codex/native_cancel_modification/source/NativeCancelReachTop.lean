import NativeCancelTopTools

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelReachTop
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open NativeCancelModificationTargets NativeCancelCollars NativeCancelTopTools

/-- Reference CancelFlowBack uses reaches_bottom through the alpha limit
argument. Thus top has no independent p/q leaf beyond that exact input. -/
theorem nativeReachTopTarget_of_bottom [T2Space P]
    (HB : nativeReachBottomTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeReachTopTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  obtain ⟨h,hh,_,hm⟩ := exists_collar_margin D F hg hp hq hε hchart hlt C K
  have hc := NativeCompactGradientSlab.isCompact_heightSlab D hg le_rfl le_rfl
  have Hhit : ∀ x, g x∈Icc a b → ∃ T : ℝ, 0≤ T ∧ b≤g (Φ (-T) x) := by
    intro x hx
    by_contra H
    push Not at H
    have hstay : ∀ t, 0≤ t → Φ (-t) x∈g ⁻¹' Icc a b := fun t ht=>
      ⟨backward_ge_bottom D F hg hp hq k Φ hcurve h hh hm hx.1 ht,(H t ht).le⟩
    obtain ⟨Ω,⟨w,hw⟩,_,hsub,hinv⟩ := alphaLimit Φ hc hstay
    obtain ⟨t,_,hval,_⟩ := HB D F hg hp hq hε hchart hlt C K G Φ hcurve w (hsub hw)
    have hlt := strict_bottom D F hg hp hq k Φ hcurve h hh hm hval.le (by linarith : t<t+1)
    exact (not_le.mpr hlt) (hsub (hinv (t+1) hw)).1
  have Htop : ∀ x, g x∈Icc a b →
      ∃ t : ℝ, 0≤ t ∧ g (Φ (-t) x)=b ∧ ∀ s∈Ico 0 t, g (Φ (-s) x)<b := by
    intro x hx
    obtain ⟨T,hT,hv⟩ := Hhit x hx
    have hcont : Continuous (fun t=>g (Φ (-t) x)) :=
      hg.continuous.comp (Φ.cont'.comp (continuous_neg.prodMk continuous_const))
    obtain ⟨t,ht,htC,hmin⟩ := first_hit (isClosed_Ici.preimage hg.continuous)
      (Φ.cont'.comp (continuous_neg.prodMk continuous_const)) ⟨T,⟨hT,le_rfl⟩,hv⟩
    have hlt : ∀ s∈Ico 0 t, g (Φ (-s) x)<b := fun s hs=>not_le.mp (hmin s hs)
    refine ⟨t,ht.1,le_antisymm ?_ htC,hlt⟩
    rcases ht.1.eq_or_lt with he|he
    · simpa only [←he,neg_zero,Φ.map_zero_apply] using hx.2
    · apply le_of_tendsto (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio t)))
      filter_upwards [Ico_mem_nhdsLT he] with s hs using (hlt s hs).le
  refine ⟨Htop,?_⟩
  intro x hx hx'
  obtain ⟨t,ht,htC,hs⟩ := Htop x hx
  refine ⟨t,lt_of_le_of_ne ht (fun he=>?_),htC,hs⟩
  rw [←he,neg_zero,Φ.map_zero_apply] at htC
  exact hx'.ne htC
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelReachTop
