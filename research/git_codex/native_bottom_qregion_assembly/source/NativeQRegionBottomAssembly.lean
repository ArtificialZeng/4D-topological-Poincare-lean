import NativeQRegionBottomAssemblyTarget
import NativeBottomQAdapters
import NativeHiFaceSmallProductMiddle
import NativePFirstAxialEntry
import NativeQRegionFirstFace

/-! Exact q-region-bottom consumer of NativeReachBottomLeaves. No proof is asserted here. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQRegionBottomAssembly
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



open NativeReachBottomLeaves

/-- Exact q-region descent consumer, with only the three named open native
bottom/return Props. All q-face and small-product geometry is already supplied. -/
theorem nativeQRegionBottom_of_pball_crossing_large [T2Space P]
    (HP : nativePClosedBallBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))
    (HX : nativeCrossingBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))
    (HL : nativeHiFaceLargeProductReturn (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeQRegionBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  obtain ⟨ρ,hAs,hsB,hcut,hweight,_⟩ := PFirstAxialEntry.nativePFirstAxialEntryTarget_holds
    D F hg hp hq hε hchart hlt C K G Φ hcurve
  have hρ : radiusControls C K hg hε hchart hlt ρ := ⟨hAs,hsB,hcut,hweight⟩
  intro x hx
  obtain ⟨t,ht,hall,_,hface⟩ := NativeQRegionFirstFace.nativeQRegionFaceTarget_holds
    D F hp hq hg hε hchart hlt C K G Φ hcurve x hx
  have hQ := hall t ⟨ht,le_rfl⟩
  have hdesc : ∃ T : ℝ, 0≤T ∧ g (Φ T (Φ t x))≤a := by
    rcases hface with hu | hhi
    · exact NativeBottomQAdapters.nativeSignedQFaceBottom_holds
        D F hg hp hq hε hchart hlt C K G Φ hcurve (Φ t x) hQ hu
    · by_cases hprod : NativeQPositiveFaceTargets.qNormProductSq C
          ((D.chart q hq).χ.symm (Φ t x))≤NativeQPositiveFaceTargets.qNormProductBound C K
      · have hmid := NativeHiFaceSmallProductMiddle.nativeHiFaceSmallProductMiddle_holds
          D F hg hp hq hε hchart hlt C K G Φ hcurve (Φ t x) hQ hhi hprod
        exact HX D F hg hp hq hε hchart hlt C K G Φ hcurve ρ hρ (Φ t x) (Or.inl (Or.inr hmid))
      · obtain ⟨r,hr,hret⟩ := HL D F hg hp hq hε hchart hlt C K G Φ hcurve
          (Φ t x) hQ hhi (lt_of_not_ge hprod)
        rcases hret with hb | hregions
        · exact ⟨r,hr,hb⟩
        · have hafter : ∃ T : ℝ, 0≤T ∧ g (Φ T (Φ r (Φ t x)))≤a := by
            rcases hregions with hpball | hmid
            · exact HP D F hg hp hq hε hchart hlt C K G Φ hcurve (Φ r (Φ t x)) hpball
            · exact HX D F hg hp hq hε hchart hlt C K G Φ hcurve ρ hρ
                (Φ r (Φ t x)) (Or.inl (Or.inr hmid))
          obtain ⟨T,hT,hval⟩ := hafter
          refine ⟨r+T,add_nonneg hr hT,?_⟩
          simpa only [add_comm r T,Φ.map_add] using hval
  obtain ⟨T,hT,hval⟩ := hdesc
  refine ⟨t+T,add_nonneg ht hT,?_⟩
  simpa only [add_comm t T,Φ.map_add] using hval

end Poincare4D.NativeRelativeCriticalSwap.NativeQRegionBottomAssembly
