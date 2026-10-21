import WholeClockStripParameters
import ActualWholeHalfhandleAmbientFeet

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

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x∈retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

/-- The actual selected chart extends over both full feet at every actual
half clock, stays in O, and reads the OLD side by the original real axis.
O only contains the already given whole handle; the extra strip is supplied. -/
theorem exists_controlled_extended_strip_width (S : TopSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t=>R.top_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t=>R.top_function (T.center t)) 1)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O)
    (hwholeO : ∀q : WholeHalfHandleDomain S.calibrated.base.radius,S.calibrated.map q∈O) :
    ∃ε : ℝ,0<ε ∧ ε<(1:ℝ)/4 ∧
      ∀q : ExtendedStrip S.calibrated.base.radius ε,
        stripAmbient q∈S.chart.source ∧ S.chart (stripAmbient q)∈O ∧
          (S.chart (stripAmbient q)∈retainedSet R m ↔
            (q.1.1:ℝ)≤0 ∨ 1≤(q.1.1:ℝ)) := by
  let V := S.chart.source ∩ S.chart ⁻¹' O
  have hV : IsOpen V := S.chart.contMDiffOn.continuousOn.isOpen_inter_preimage S.chart.open_source hO
  have hwholeV (q : WholeHalfHandleDomain S.calibrated.base.radius) :
      wholeAmbientParameters q∈V := by
    refine ⟨S.whole_source q,?_⟩
    change S.chart (wholeAmbientParameters q)∈O
    rw [S.restriction]
    exact hwholeO q
  obtain ⟨ζ,hζ,hζsmall,hstrip⟩ := exists_extended_strip_in_open hV hwholeV
  obtain ⟨η0,hη0,_hη0small,hfoot0⟩ :=
    ActualWholeHalfhandleAmbientFeet.Top.exists_ambient_foot S hd0 hd1 0 (Or.inl rfl)
  obtain ⟨η1,hη1,_hη1small,hfoot1⟩ :=
    ActualWholeHalfhandleAmbientFeet.Top.exists_ambient_foot S hd0 hd1 1 (Or.inr rfl)
  let ε := min ζ (min η0 η1)
  have hε : 0<ε := lt_min hζ (lt_min hη0 hη1)
  have hεζ : ε≤ζ := min_le_left _ _
  have hε0 : ε≤η0 := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε≤η1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,hε,hεζ.trans_lt hζsmall,?_⟩
  intro q
  have hqV : stripAmbient q∈V := hstrip (widenStrip hεζ q)
  refine ⟨hqV.1,hqV.2,?_⟩
  by_cases hq0 : (0:ℝ)≤(q.1.1:ℝ)
  · by_cases hq1 : (q.1.1:ℝ)≤1
    · let z : WholeHalfHandleDomain S.calibrated.base.radius :=
        ((⟨q.1.1,hq0,hq1⟩,q.1.2),q.2)
      have hr := S.retained z
      rw [←S.restriction z] at hr
      change S.chart (stripAmbient q)∈retainedSet R m ↔
        (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1 at hr
      constructor
      · intro hq
        rcases hr.mp hq with hz | hz
        · exact Or.inl hz.le
        · exact Or.inr hz.ge
      · intro hq
        apply hr.mpr
        rcases hq with hz | hz
        · exact Or.inl (le_antisymm hz hq0)
        · exact Or.inr (le_antisymm hq1 hz)
    · have ht : 1<(q.1.1:ℝ) := lt_of_not_ge hq1
      have hnear : |(q.1.1:ℝ)-1|≤η1 := by
        rw [abs_of_nonneg (by linarith)]
        linarith [q.1.1.property.2]
      have hr := (hfoot1 (q.1.1:ℝ) hnear q.1.2 q.2).2
      simp only [one_ne_zero] at hr
      exact ⟨fun _=>Or.inr ht.le,fun _=>hr.mpr ht.le⟩
  · have ht : (q.1.1:ℝ)<0 := lt_of_not_ge hq0
    have hnear : |(q.1.1:ℝ)-0|≤η0 := by
      rw [sub_zero,abs_of_nonpos ht.le]
      linarith [q.1.1.property.1]
    have hr := (hfoot0 (q.1.1:ℝ) hnear q.1.2 q.2).2
    norm_num at hr
    exact ⟨fun _=>Or.inl ht.le,fun _=>hr.mpr ht.le⟩

/-- The genuine original-W whole-clock strip, using the SAME selected coherent
physical halfhandle. Whole core and both entire foot seams agree with actual G
at EVERY inward clock; the old side and literal physical face are exact. -/
theorem exists_controlled_whole_clock_trace
    (S : TopPhysicalSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t=>R.top_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t=>R.top_function (T.center t)) 1)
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
        (∀q,((f q).val.2:ℝ)=1-S.smooth.calibrated.parameters.width*(q.2:ℝ)) ∧
        (∀q,f q∈range (top (U:Set P)) ↔(q.2:ℝ)=0) ∧
        (∀q,f q∉range (bottom (U:Set P))) ∧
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
      ((f q).val.2:ℝ)=1-S.smooth.calibrated.parameters.width*(q.2:ℝ) := by
    change ((S.smooth.chart (stripAmbient q)).val.2:ℝ)=_
    rw [S.clock]
    change 1-(2*S.smooth.calibrated.parameters.width)*((1/2:ℝ)*(q.2:ℝ))=_
    ring
  have htop (q : ExtendedStrip S.smooth.calibrated.base.radius ε) :
      f q∈range (top (U:Set P)) ↔(q.2:ℝ)=0 := by
    rw [mem_top_iff_clock_one,hclock]
    have hw := S.smooth.calibrated.parameters.width_pos.ne'
    constructor
    · intro he
      have hm : S.smooth.calibrated.parameters.width*(q.2:ℝ)=0 := by linarith
      exact (mul_eq_zero.mp hm).resolve_left hw
    · intro he
      rw [he,mul_zero,sub_zero]
  have hopposite (q : ExtendedStrip S.smooth.calibrated.base.radius ε) :
      f q∉range (bottom (U:Set P)) := by
    rw [mem_bottom_iff_clock_zero,hclock]
    have hw := S.smooth.calibrated.parameters.width_small
    have hw0 := S.smooth.calibrated.parameters.width_pos
    have hs := q.2.property.2
    nlinarith
  exact ⟨ε,hε,hεsmall,f,hf,hsource,fun _=>rfl,hcore,
    fun q=>(hstrip q).2.2,hclock,htop,hopposite,fun q=>(hstrip q).2.1⟩

end Top
end Poincare4D.ActualRelativeHandleTrace
