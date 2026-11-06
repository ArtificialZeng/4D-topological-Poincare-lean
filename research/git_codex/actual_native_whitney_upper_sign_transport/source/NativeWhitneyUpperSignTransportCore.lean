import NativeWhitneyUpperSignTransportLiteral
import NativeChartGlobalSignBridgeGauge

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyUpperSignTransport
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualSmoothMorseNormalProducts (E2)
open ActualOpenEdgeWhitney (VFour)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyMiddleHorizontalSign (middleHorizontalDerivative)
open ActualNativeChartGlobalSignBridge (actualChartOrientationGauge actual_gauge_locallyConstant)

theorem nativeWhitneyUpperHorizontalColumnTarget_holds :
    nativeWhitneyUpperHorizontalColumnTarget := by
  intro X ι _ _ _ _ S g R E i Γ Δ rev G β Q η Φ b W U ρ l u hB hPure hAxes
    hMiddle hDomain hChart t ht H p c d L h
  obtain ⟨htCentral,_,_,_,_,hCorner,_,_,_,_,_,_,hBase,_⟩ := hPure t ht
  have hp : p = g (Δ t) := hBase
  have hs : seamTime rev t ∈ ball (0 : ℝ) G.radius := hCorner.2
  have htm := hMiddle htCentral
  obtain ⟨hGsrc,_,hGRead,_,_,_,_,_,_,_,_,_,_,hColumn,_⟩ :=
    hAxes t (Ioo_subset_Icc_self (hDomain htm)) hs
  have hpC : p ∈ G.chart.source := hp.symm ▸ hGsrc
  have hTube := (hChart.2.2.2.2.2.2.2.2 t htm).2.2.2.2
  have hpT : p ∈ Φ.target := hp.symm ▸ hTube.2.2.2.2.1
  have hc : p ∈ c.source := by
    change p ∈ G.chart.source ∩ G.chart ⁻¹' univ
    exact ⟨hpC,mem_univ _⟩
  have hd : p ∈ d.source := by
    change p ∈ Φ.target ∩ Φ.symm ⁻¹' univ
    exact ⟨hpT,mem_univ _⟩
  let e := sphereComplexCoordinates.prodCongr sphereComplexCoordinates
  let J := mfderiv CornerModel JFour G.chart.symm (G.chart p)
  have hCornerChain (z : ℂ × ℂ) : mfderiv ICoord JFour c.symm (c p) z = J (e.symm z) := by
    have hPoint : e.symm (c p) = G.chart p := e.symm_apply_apply (G.chart p)
    have hE : HasMFDerivAt ICoord CornerModel (e.symm : (ℂ × ℂ) → (E2 × E2)) (c p)
        e.symm.toContinuousLinearMap :=
      e.symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
    have hComp := mfderiv_comp_apply_of_eq (c p)
      (G.chart.symm.mdifferentiableAt (by simp) (G.chart.map_source hpC))
      hE.mdifferentiableAt hPoint z
    change mfderiv ICoord JFour c.symm (c p) z =
      J (mfderiv ICoord CornerModel (e.symm : (ℂ × ℂ) → (E2 × E2)) (c p) z) at hComp
    rw [hE.mfderiv] at hComp
    exact hComp
  have hTubeChain (w : TangentSpace JFour p) :
      mfderiv JFour ICoord d p w = mfderiv JFour TubeModel Φ.symm p w := by
    have hComp := mfderiv_comp_apply p
      ((b.contMDiff.contMDiffAt (x:=Φ.symm p)).mdifferentiableAt (by simp))
      (Φ.symm.mdifferentiableAt (by simp) hpT) w
    change mfderiv JFour ICoord d p w = mfderiv TubeModel ICoord b
      (Φ.symm p) (mfderiv JFour TubeModel Φ.symm p w) at hComp
    rw [(hB (Φ.symm p)).2] at hComp
    exact hComp
  have hEHorizontal (z : ℂ) : e.symm (z,0) = (sphereComplexCoordinates.symm z,0) := by
    change (sphereComplexCoordinates.symm z,sphereComplexCoordinates.symm 0) = _
    rw [map_zero]
  have hGHorizontal (z : ℂ) :
      J (sphereComplexCoordinates.symm z,0) = mfderiv IPlane JFour g (Δ t) z := by
    have hPoint : G.chart p = ((G.chart (g (Δ t))).1,0) :=
      (congrArg (fun x => G.chart x) hp).trans hGRead
    change mfderiv CornerModel JFour G.chart.symm (G.chart p)
      (sphereComplexCoordinates.symm z,0) = _
    rw [hPoint]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hColumn (sphereComplexCoordinates.symm z)
  have hL (z : ℂ) : L (z,0) = mfderiv JFour TubeModel Φ.symm (g (Δ t))
      (mfderiv IPlane JFour g (Δ t) z) := by
    change mfderiv JFour ICoord d p (mfderiv ICoord JFour c.symm (c p) (z,0)) =
      mfderiv JFour TubeModel Φ.symm (g (Δ t)) (mfderiv IPlane JFour g (Δ t) z)
    have hZ : mfderiv ICoord JFour c.symm (c p) (z,0) = mfderiv IPlane JFour g (Δ t) z := by
      have hRead := hCornerChain (z,0)
      rw [hEHorizontal,hGHorizontal] at hRead
      exact hRead
    let read : VFour → ℂ × ℂ := fun w => mfderiv JFour TubeModel Φ.symm p w
    let along : X → ℂ × ℂ := fun x =>
      mfderiv JFour TubeModel Φ.symm x (mfderiv IPlane JFour g (Δ t) z)
    exact (hTubeChain _).trans ((congrArg read hZ).trans (congrArg along hp))
  refine ⟨hp,hc,hd,hL,?_⟩
  apply ContinuousLinearMap.ext
  intro z
  exact congrArg Prod.fst (hL z)

theorem nativeWhitneyUpperCornerGaugeTransportTarget_holds :
    nativeWhitneyUpperCornerGaugeTransportTarget := by
  intro X ι _ _ _ _ oX S g R E i Γ Δ rev G hAnchor c
  obtain ⟨_,r,hMarked,_,_,_,_,_,_,hBox,_⟩ := hAnchor
  have hSrcEq : c.source = G.chart.source := by
    change G.chart.source ∩ G.chart ⁻¹' univ = G.chart.source
    rw [preimage_univ,inter_univ]
  have hPreTarget : IsPreconnected G.chart.target := by
    rw [hBox]
    exact Metric.isPreconnected_ball.prod Metric.isPreconnected_ball
  have hImage : G.chart.symm '' G.chart.target = G.chart.source := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact G.chart.map_target hz
    · intro hx
      exact ⟨G.chart x,G.chart.map_source hx,G.chart.left_inv hx⟩
  have hPre : IsPreconnected c.source := by
    rw [hSrcEq,←hImage]
    exact hPreTarget.image G.chart.symm G.chart.symm.contMDiffOn.continuousOn
  refine ⟨hSrcEq,hPre,?_⟩
  intro x hx
  let : PreconnectedSpace c.source := Subtype.preconnectedSpace hPre
  have hEnd : S (E i).val.1 ∈ c.source := hSrcEq.symm ▸ hMarked
  exact (actual_gauge_locallyConstant oX c).apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨_,hEnd⟩

theorem nativeWhitneyUpperMiddleGaugeTransportTarget_holds :
    nativeWhitneyUpperMiddleGaugeTransportTarget := by
  intro X _ _ _ _ oX g R Δ Φ b W U ρ l u hg hChart d
  obtain ⟨_,_,_,_,_,hΔ,_,_,hData⟩ := hChart
  have hSource : d.source = Φ.target := by
    change Φ.target ∩ Φ.symm ⁻¹' univ = Φ.target
    rw [preimage_univ,inter_univ]
  have hIn (t : ℝ) (ht : t ∈ Ioo l u) : g (Δ t) ∈ d.source := by
    rw [hSource]
    exact (hData t ht).2.2.2.2.2.2.2.2.1
  let lift : Ioo l u → d.source := fun t => ⟨g (Δ t),hIn t t.property⟩
  have hPath : ContinuousOn (g ∘ Δ) (Ioo l u) :=
    hg.continuous.comp_continuousOn hΔ.continuousOn
  have hLift : Continuous lift :=
    (continuousOn_iff_continuous_domRestrict.mp hPath).subtype_mk _
  have hLoc : IsLocallyConstant (fun t : Ioo l u => actualChartOrientationGauge oX d (g (Δ t))) :=
    (actual_gauge_locallyConstant oX d).comp_continuous hLift
  let : PreconnectedSpace (Ioo l u) := Subtype.preconnectedSpace isPreconnected_Ioo
  refine ⟨hSource,hIn,?_⟩
  intro s hs t ht
  exact hLoc.apply_eq_of_preconnectedSpace ⟨s,hs⟩ ⟨t,ht⟩

end Poincare4D.ActualNativeWhitneyUpperSignTransport
#print axioms Poincare4D.ActualNativeWhitneyUpperSignTransport.nativeWhitneyUpperHorizontalColumnTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyUpperSignTransport.nativeWhitneyUpperCornerGaugeTransportTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyUpperSignTransport.nativeWhitneyUpperMiddleGaugeTransportTarget_holds
