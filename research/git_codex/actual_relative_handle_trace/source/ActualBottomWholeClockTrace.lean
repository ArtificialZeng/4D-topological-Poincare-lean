import ActualWholeClockStripWidth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualRelativeHandleTrace
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart
  ActualSmoothRetainedHalfhandle ActualWholeCalibratedHalfhandle ActualWholeHalfhandleAmbientFeet
  ActualWholeHalfhandleNativeExtension NativeArcNormalLift NativeSmoothEndCollar
  ActualNativeHalfhandlePhysicalFaces

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ}

namespace Bottom
variable {D : Set P} {p q : P} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
    {x | bottom (U:Set P) x∈retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}

/-- The genuine original-W whole-clock strip, using the SAME selected coherent
physical halfhandle. Whole core and both entire foot seams agree with actual G
at EVERY inward clock; the old side and literal physical face are exact. -/
theorem exists_controlled_whole_clock_trace
    (S : BottomPhysicalSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t=>R.bottom_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t=>R.bottom_function (T.center t)) 1)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O)
    (hwholeO : ∀q : WholeHalfHandleDomain S.smooth.calibrated.base.radius,
      S.smooth.calibrated.map q∈O) :
    ∃ε : ℝ,∃hε : 0<ε,ε<(1:ℝ)/4 ∧
      ∃f : C(ExtendedStrip S.smooth.calibrated.base.radius ε,CappedCylinder (U:Set P)),
        IsClosedEmbedding f ∧
        (∀q : ExtendedStrip S.smooth.calibrated.base.radius ε,stripAmbient q∈S.smooth.chart.source) ∧
        (∀q,f q=S.smooth.chart (stripAmbient q)) ∧
        (∀q,f (coreInStrip hε.le q)=S.smooth.calibrated.map q) ∧
        (∀q,f q∈retainedSet R m ↔ (q.1.1:ℝ)≤0 ∨ 1≤(q.1.1:ℝ)) ∧
        (∀q,((f q).val.2:ℝ)=S.smooth.calibrated.parameters.width*(q.2:ℝ)) ∧
        (∀q,f q∈range (bottom (U:Set P)) ↔(q.2:ℝ)=0) ∧
        (∀q,f q∉range (top (U:Set P))) ∧
        (∀q,f q∈O) := by
  obtain ⟨ε,hε,hεsmall,hstrip⟩ := exists_controlled_extended_strip_width
    S.smooth hd0 hd1 O hO hwholeO
  have hsource (q : ExtendedStrip S.smooth.calibrated.base.radius ε) :
      stripAmbient q∈S.smooth.chart.source := (hstrip q).1
  let f : C(ExtendedStrip S.smooth.calibrated.base.radius ε,CappedCylinder (U:Set P)) := {
    toFun := fun q=>S.smooth.chart (stripAmbient q)
    continuous_toFun := S.smooth.chart.contMDiffOn.continuousOn.comp_continuous
      continuous_stripAmbient hsource }
  have hf : IsClosedEmbedding f := f.continuous.isClosedEmbedding (by
    intro q p hqp
    apply stripAmbient_injective
    exact S.smooth.chart.injOn (hsource q) (hsource p) hqp)
  have hcore (q : WholeHalfHandleDomain S.smooth.calibrated.base.radius) :
      f (coreInStrip hε.le q)=S.smooth.calibrated.map q := by
    exact S.smooth.restriction q
  have hclock (q : ExtendedStrip S.smooth.calibrated.base.radius ε) :
      ((f q).val.2:ℝ)=S.smooth.calibrated.parameters.width*(q.2:ℝ) := by
    change ((S.smooth.chart (stripAmbient q)).val.2:ℝ)=_
    rw [S.clock]
    change (2*S.smooth.calibrated.parameters.width)*((1/2:ℝ)*(q.2:ℝ))=_
    ring
  have hbottom (q : ExtendedStrip S.smooth.calibrated.base.radius ε) :
      f q∈range (bottom (U:Set P)) ↔(q.2:ℝ)=0 := by
    rw [mem_bottom_iff_clock_zero,hclock]
    exact mul_eq_zero.trans (or_iff_right S.smooth.calibrated.parameters.width_pos.ne')
  have hopposite (q : ExtendedStrip S.smooth.calibrated.base.radius ε) :
      f q∉range (top (U:Set P)) := by
    rw [mem_top_iff_clock_one,hclock]
    have hw := S.smooth.calibrated.parameters.width_small
    have hw0 := S.smooth.calibrated.parameters.width_pos
    have hs := q.2.property.2
    nlinarith
  exact ⟨ε,hε,hεsmall,f,hf,hsource,fun _=>rfl,hcore,
    fun q=>(hstrip q).2.2,hclock,hbottom,hopposite,fun q=>(hstrip q).2.1⟩

end Bottom
end Poincare4D.ActualRelativeHandleTrace
