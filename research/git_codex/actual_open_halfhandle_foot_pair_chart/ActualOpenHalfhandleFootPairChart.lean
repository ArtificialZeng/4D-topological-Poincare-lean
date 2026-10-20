import OpenFootPairChartData
import OpenHeightPairChart
import ActualRetainedNeighborhood

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualOpenHalfhandleFootPairChart
open ActualSmoothRetainedHalfhandle ActualWholeCalibratedHalfhandle ActualCompactEndCollar
  ActualWholeHalfhandleNativeExtension NativeArcNormalLift NativeSmoothEndCollar
  ProperCobordism OriginalCountableMorseDecomposition ManifoldArcRealization
  RegularEmbeddedArcTube CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart
  ActualClosedTailCompactRegion ActualCompensatedRetainedFoot
  ActualWholeHalfhandleAmbientFeet

/-- The orientation follows from the ORIGINAL signed derivatives. -/
theorem signed_time_halfspace (c d t : ℝ) (hc : c=0 ∨ c=1)
    (hd0 : c=0 → d<0) (hd1 : c=1 → 0<d) :
    0 ≤ d*(t-c) ↔ if c=0 then t≤0 else 1≤t := by
  rcases hc with rfl | rfl
  · have hd := hd0 rfl
    simp only [sub_zero]
    constructor
    · intro h
      by_contra ht
      exact (mul_neg_of_neg_of_pos hd (lt_of_not_ge ht)).not_ge h
    · intro ht
      exact mul_nonneg_of_nonpos_of_nonpos hd.le ht
  · have hd := hd1 rfl
    simp only [one_ne_zero,ite_false]
    constructor
    · intro h
      by_contra ht
      have hprod : d*(t-1)<0 := mul_neg_of_pos_of_neg hd (by linarith)
      linarith
    · intro ht
      exact mul_nonneg hd.le (by linarith)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ}

namespace Bottom
variable {D : Set P} {p q : P} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
    {x | bottom (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}

/-- ANY selected bottom whole halfhandle admits a true OPEN native pair chart
around its entire old closed-normal/full-roof foot. No desired inverse, height
germ, smoothness, or retention certificate is an input. -/
theorem exists_open_foot_pair_chart (S : BottomSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.bottom_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    ∃ B : OpenFootPairChart S.chart (retainedSet R m) S.calibrated.base.radius c,
      ∀ z ∈ B.chart.source, R.function (B.chart z) = R.inputs.level m +
        deriv (fun t => R.bottom_function (T.center t)) c * (z.1.1-c) := by
  let d := deriv (fun t => R.bottom_function (T.center t)) c
  have hd0c : c=0 → d<0 := by intro h; simpa [d,h] using hd0
  have hd1c : c=1 → 0<d := by intro h; simpa [d,h] using hd1
  have hd : d ≠ 0 := by
    rcases hc with h | h
    · exact ne_of_lt (hd0c h)
    · exact ne_of_gt (hd1c h)
  have hcI : c ∈ Icc (0:ℝ) 1 := by
    rcases hc with rfl | rfl <;> constructor <;> norm_num
  have hfoot (y : FootParameters S.calibrated.base.radius) : footAmbient c y ∈ S.chart.source :=
    S.whole_source ((⟨c,hcI⟩,y.1),y.2)
  have hheight (y : FootParameters S.calibrated.base.radius) :
      R.function (S.chart (footAmbient c y)) = R.inputs.level m := by
    obtain ⟨e,he,hlocal⟩ := ActualWholeHalfhandleAmbientFeet.Bottom.exists_inner_foot_height_germ S c hc y
    rw [hlocal c hcI (by simpa using he)]
    exact original_axis_foot_level C hc
  have hderiv (y : FootParameters S.calibrated.base.radius) :
      timeDerivative (fun z => R.function (S.chart z)) (footAmbient c y)=d :=
    ActualWholeHalfhandleAmbientFeet.Bottom.foot_time_derivative S c hc y
  have hretained (y : FootParameters S.calibrated.base.radius) :
      S.chart (footAmbient c y) ∈ retainedSet R m := by
    let q : WholeHalfHandleDomain S.calibrated.base.radius := ((⟨c,hcI⟩,y.1),y.2)
    change S.chart (wholeAmbientParameters q) ∈ retainedSet R m
    rw [S.restriction]
    exact (S.retained q).mpr hc
  obtain ⟨V,hV,hRV,hret⟩ := exists_actual_retention_neighborhood R m
  obtain ⟨Θ,Ψ,hsource,hΘ,hΨ,hfix,_hinv,hlinear,hpair⟩ := exists_open_height_pair_chart
    S.chart R.function (retainedSet R m)
    (R.data.smooth.comp_contMDiffOn S.chart.contMDiffOn)
    S.calibrated.base.radius S.calibrated.base.radius_pos.le c (R.inputs.level m) d hd
    hfoot hheight hderiv V hV (fun y => hRV (hretained y)) hret
  refine ⟨{
    coordinates := Θ
    chart := Ψ
    source_old := hsource
    chart_eq := hΨ
    forward_labels := ?_
    inverse_labels := straightening_inverse_labels Θ hΘ
    whole_foot := hfix
    retained_iff := ?_ }, hlinear⟩
  · intro z
    rw [hΘ]
    exact ⟨rfl,rfl⟩
  · intro z hz
    exact (hpair z hz).trans (signed_time_halfspace c d z.1.1 hc hd0c hd1c)

end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

/-- The same open pair construction at the actual top end of the SAME W. -/
theorem exists_open_foot_pair_chart (S : TopSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.top_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    ∃ B : OpenFootPairChart S.chart (retainedSet R m) S.calibrated.base.radius c,
      ∀ z ∈ B.chart.source, R.function (B.chart z) = R.inputs.level m +
        deriv (fun t => R.top_function (T.center t)) c * (z.1.1-c) := by
  let d := deriv (fun t => R.top_function (T.center t)) c
  have hd0c : c=0 → d<0 := by intro h; simpa [d,h] using hd0
  have hd1c : c=1 → 0<d := by intro h; simpa [d,h] using hd1
  have hd : d ≠ 0 := by
    rcases hc with h | h
    · exact ne_of_lt (hd0c h)
    · exact ne_of_gt (hd1c h)
  have hcI : c ∈ Icc (0:ℝ) 1 := by
    rcases hc with rfl | rfl <;> constructor <;> norm_num
  have hfoot (y : FootParameters S.calibrated.base.radius) : footAmbient c y ∈ S.chart.source :=
    S.whole_source ((⟨c,hcI⟩,y.1),y.2)
  have hheight (y : FootParameters S.calibrated.base.radius) :
      R.function (S.chart (footAmbient c y)) = R.inputs.level m := by
    obtain ⟨e,he,hlocal⟩ := ActualWholeHalfhandleAmbientFeet.Top.exists_inner_foot_height_germ S c hc y
    rw [hlocal c hcI (by simpa using he)]
    exact original_axis_foot_level C hc
  have hderiv (y : FootParameters S.calibrated.base.radius) :
      timeDerivative (fun z => R.function (S.chart z)) (footAmbient c y)=d :=
    ActualWholeHalfhandleAmbientFeet.Top.foot_time_derivative S c hc y
  have hretained (y : FootParameters S.calibrated.base.radius) :
      S.chart (footAmbient c y) ∈ retainedSet R m := by
    let q : WholeHalfHandleDomain S.calibrated.base.radius := ((⟨c,hcI⟩,y.1),y.2)
    change S.chart (wholeAmbientParameters q) ∈ retainedSet R m
    rw [S.restriction]
    exact (S.retained q).mpr hc
  obtain ⟨V,hV,hRV,hret⟩ := exists_actual_retention_neighborhood R m
  obtain ⟨Θ,Ψ,hsource,hΘ,hΨ,hfix,_hinv,hlinear,hpair⟩ := exists_open_height_pair_chart
    S.chart R.function (retainedSet R m)
    (R.data.smooth.comp_contMDiffOn S.chart.contMDiffOn)
    S.calibrated.base.radius S.calibrated.base.radius_pos.le c (R.inputs.level m) d hd
    hfoot hheight hderiv V hV (fun y => hRV (hretained y)) hret
  refine ⟨{
    coordinates := Θ
    chart := Ψ
    source_old := hsource
    chart_eq := hΨ
    forward_labels := ?_
    inverse_labels := straightening_inverse_labels Θ hΘ
    whole_foot := hfix
    retained_iff := ?_ }, hlinear⟩
  · intro z
    rw [hΘ]
    exact ⟨rfl,rfl⟩
  · intro z hz
    exact (hpair z hz).trans (signed_time_halfspace c d z.1.1 hc hd0c hd1c)

end Top
end Poincare4D.ActualOpenHalfhandleFootPairChart
