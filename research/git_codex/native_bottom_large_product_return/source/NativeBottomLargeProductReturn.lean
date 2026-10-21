import NativeBottomLargeProductGeometry

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeBottomLargeProductReturn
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



open NativeReachBottomLeaves NativeQRegionGeometryTargets NativeQPositiveFaceTargets

/-- Original large-product hi1 endpoint; only the two already closed raw
support leaves are explicit Core inputs. -/
theorem nativeHiFaceLargeProductReturn_of_hit_cover [T2Space P]
    (HH : nativeHitCarrierOrBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))
    (HC : nativeCarrierCover (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeHiFaceLargeProductReturn (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve x hx hface hlarge
  have hxK := large_face_outside D F hg hp hq hε hchart hlt C K G hx hface hlarge
  obtain ⟨hy,_,hχ⟩ := NativeQPositiveFaceCore.q_inverse D F hp hq hg hε hchart hlt C K G hx
  obtain ⟨_,hT⟩ := NativeQPositiveFaceCore.hi₁_face D F hp hq hg hε hchart hlt C K G
    NativeQHiFaceSign.nativeQHiFaceSignTarget_proof hy (by rw [hχ];exact hface)
  rw [hχ] at hT
  have hxstrip : g x∈Icc a b := by
    have hr := k.middle.hreg hT.1.1
    exact ⟨hr.1.1.le,hr.1.2.le⟩
  obtain ⟨t,ht,hhit,hbefore⟩ := HH D F hg hp hq hε hchart hlt C K G Φ hcurve x hxstrip
  rcases hhit with hK|hbottom
  · have htpos : 0<t := by
      rcases ht.eq_or_lt with he|he
      · exfalso; rw [←he,Φ.map_zero_apply] at hK; exact hxK hK
      · exact he
    have heq := NativeQSideBottom.flow_eq_cancellationFlow_of_avoid D F hg hp hq hε hchart hlt C K G Φ hcurve
      (fun s hs=>(hbefore s hs).1)
    have hd : HasDerivAt (fun s=>g (F.flow s x)) (-1) 0 := by
      have H := F.hasDerivAt_f_flow hg x 0
      rw [F.initial] at H
      have hunit : dfV fiveModel g D.V x = -1 :=
        NativeMiddleNewFlowDerivatives.dfV_old D F hp hq hg hε hchart hlt ⟨C,K⟩ hT.1
      rwa [hunit] at H
    have hev := Poincare4D.NativeCancelDynamicsTools.eventually_lt_of_hasDerivAt_neg
      (by norm_num : (-1:ℝ)<0) hd
    obtain ⟨s,hslt,hs⟩ := (hev.and (Ioc_mem_nhdsGT htpos)).exists
    have hfw : g (Φ t x)<k.middle.hi₁ := by
      rw [←heq t (right_mem_Icc.mpr ht)]
      have hb := F.f_flow_antitone hg x hs.2
      have hlt : g (F.flow s x)<k.middle.hi₁ := by simpa only [F.initial,hface] using hslt
      exact hb.trans_lt hlt
    have hcases := HC D F hg hp hq hε hchart hlt C K G Φ hcurve hK
    rcases hcases with hPM|hQ
    · exact ⟨t,ht,Or.inr hPM⟩
    · exact False.elim ((not_le.mpr hfw) (qRegion_lower D F hg hp hq hε hchart hlt C K G hQ))
  · exact ⟨t,ht,Or.inl hbottom⟩

/-- Unconditional frozen native endpoint, with actual closed first-hit and
carrier-cover suppliers. -/
theorem nativeHiFaceLargeProductReturn_holds [T2Space P] :
    nativeHiFaceLargeProductReturn (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativeHiFaceLargeProductReturn_of_hit_cover
    NativeBottomSupportHit.nativeHitCarrierOrBottom_holds
    NativeBottomCarrierCoverFinal.nativeCarrierCover_holds

end Poincare4D.NativeRelativeCriticalSwap.NativeBottomLargeProductReturn
