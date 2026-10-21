import NativeReachBottomLeaves
import NativeCancelTopTools

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeReachBottomAssembly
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


open NativeReachBottomLeaves NativeCancelModificationTargets NativeCancelTopTools

/-- Literal reference 1060 composition, retaining one internally selected
radius across the entire p-ball and its axial/middle endpoint. -/
theorem pClosedBallBottom_of_axial_entry [T2Space P]
    (HE : nativePClosedBallAxialMiddle (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))
    (HA : nativeAxialMiddleBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativePClosedBallBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  obtain ⟨ρ,hρ,hentry⟩ := HE D F hg hp hq hε hchart hlt C K G Φ hcurve
  intro x hx
  obtain ⟨t,ht,hpa,hm,hlo⟩ := hentry x hx
  obtain ⟨T,hT,hval⟩ := HA D F hg hp hq hε hchart hlt C K G Φ hcurve ρ hρ (Φ t x) hpa hm hlo
  refine ⟨t+T,add_nonneg ht hT,?_⟩
  simpa only [add_comm t T,Φ.map_add] using hval

/-- Native reference 1174: actual carrier cover and region-wise descent.
The radius controls come from the existing first-axial producer; they are
not a new successful trajectory premise. -/
theorem carrierBottom_of_regions [T2Space P]
    (HC : nativeCarrierCover (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))
    (HP : nativePClosedBallBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))
    (HX : nativeCrossingBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))
    (HQ : nativeQRegionBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeCarrierBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  obtain ⟨ρ,hAs,hsB,hcut,hweight,_⟩ := PFirstAxialEntry.nativePFirstAxialEntryTarget_holds
    D F hg hp hq hε hchart hlt C K G Φ hcurve
  have hρ : radiusControls C K hg hε hchart hlt ρ := ⟨hAs,hsB,hcut,hweight⟩
  intro x hx
  have H := HC D F hg hp hq hε hchart hlt C K G Φ hcurve hx
  rcases H with (hP|hM)|hQ
  · exact HP D F hg hp hq hε hchart hlt C K G Φ hcurve x hP
  · exact HX D F hg hp hq hε hchart hlt C K G Φ hcurve ρ hρ x (Or.inl (Or.inr hM))
  · exact HQ D F hg hp hq hε hchart hlt C K G Φ hcurve x hQ

/-- Native reference 1182-1207, with only the two NAMED open Props.
First-hit equality follows from continuity, not an extra certificate. -/
theorem reachBottom_of_carrier [T2Space P]
    (HH : nativeHitCarrierOrBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))
    (HK : nativeCarrierBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeReachBottomTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve x hx
  obtain ⟨t,ht,hhit,_⟩ := HH D F hg hp hq hε hchart hlt C K G Φ hcurve x hx
  have eventual : ∃ T : ℝ, 0≤ T ∧ g (Φ T x)≤a := by
    rcases hhit with hK|hlo
    · obtain ⟨T,hT,hv⟩ := HK D F hg hp hq hε hchart hlt C K G Φ hcurve (Φ t x) hK
      refine ⟨t+T,add_nonneg ht hT,?_⟩
      simpa only [add_comm t T,Φ.map_add] using hv
    · exact ⟨t,ht,hlo⟩
  obtain ⟨T,hT,hv⟩ := eventual
  have hcont : Continuous (fun t=>g (Φ t x)) :=
    hg.continuous.comp (Φ.cont'.comp (continuous_id.prodMk continuous_const))
  obtain ⟨s,hs,hsC,hmin⟩ := first_hit (isClosed_Iic.preimage hg.continuous)
    (Φ.cont'.comp (continuous_id.prodMk continuous_const)) ⟨T,⟨hT,le_rfl⟩,hv⟩
  have hgt : ∀ u∈Ico 0 s, a<g (Φ u x) := fun u hu=>not_le.mp (hmin u hu)
  refine ⟨s,hs.1,le_antisymm hsC ?_,hgt⟩
  rcases hs.1.eq_or_lt with he|he
  · simpa only [←he,Φ.map_zero_apply] using hx.1
  · apply ge_of_tendsto (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio s)))
    filter_upwards [Ico_mem_nhdsLT he] with u hu using (hgt u hu).le

end Poincare4D.NativeRelativeCriticalSwap.NativeReachBottomAssembly
