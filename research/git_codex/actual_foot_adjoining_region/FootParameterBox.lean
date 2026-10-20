import FootChartRestriction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualFootAdjoiningRegion
open NativeArcNormalLift NativeSmoothEndCollar ActualWholeHalfhandleAmbientFeet
  ActualWholeCalibratedHalfhandle ActualWholeHalfhandleNativeExtension
  ActualOpenHalfhandleFootPairChart

/-- The original sup norm on Fin 3 is retained, with no Euclidean-ball change. -/
def wholeBox (r c : ℝ) (z : ArcEndParameters) : Prop :=
  (if c=0 then 0≤z.1.1 else z.1.1≤1) ∧
    ‖z.1.2‖≤r ∧ (z.2:ℝ)≤1/2

def fullClock (s : unitInterval) (hs : (s:ℝ)≤1/2) : unitInterval :=
  ⟨2*(s:ℝ),⟨by nlinarith [s.property.1], by linarith⟩⟩

theorem halfClock_fullClock (s : unitInterval) (hs : (s:ℝ)≤1/2) :
    halfClock (fullClock s hs)=s := by
  apply Subtype.ext
  change (1/2:ℝ)*(2*(s:ℝ))=(s:ℝ)
  ring

def footLabels {r : ℝ} (z : ArcEndParameters)
    (hn : ‖z.1.2‖≤r) (hs : (z.2:ℝ)≤1/2) : FootParameters r :=
  (⟨z.1.2,by simpa only [Metric.mem_closedBall,dist_zero_right] using hn⟩,
    fullClock z.2 hs)

theorem footAmbient_footLabels {r : ℝ} (z : ArcEndParameters)
    (hn : ‖z.1.2‖≤r) (hs : (z.2:ℝ)≤1/2) :
    footAmbient z.1.1 (footLabels z hn hs)=z := by
  apply Prod.ext
  · rfl
  · exact halfClock_fullClock z.2 hs

def wholeLabels {r : ℝ} (z : ArcEndParameters)
    (ht : z.1.1 ∈ Icc (0:ℝ) 1) (hn : ‖z.1.2‖≤r) (hs : (z.2:ℝ)≤1/2) :
    WholeHalfHandleDomain r :=
  ((⟨z.1.1,ht⟩,⟨z.1.2,by simpa only [Metric.mem_closedBall,dist_zero_right] using hn⟩),
    fullClock z.2 hs)

theorem wholeAmbient_wholeLabels {r : ℝ} (z : ArcEndParameters)
    (ht : z.1.1 ∈ Icc (0:ℝ) 1) (hn : ‖z.1.2‖≤r) (hs : (z.2:ℝ)≤1/2) :
    wholeAmbientParameters (wholeLabels z ht hn hs)=z := by
  apply Prod.ext
  · rfl
  · exact halfClock_fullClock z.2 hs

/-- Equality at the foot and agreement of the two exterior halfspaces determine
which side is inside the original closed interval in the old narrow band. -/
theorem inward_time_comparison (c η u t : ℝ) (hc : c=0 ∨ c=1)
    (hηsmall : η<(1:ℝ)/4) (hband : |u-c|<η)
    (hout : (if c=0 then u≤0 else 1≤u) ↔ (if c=0 then t≤0 else 1≤t))
    (heq : u=c ↔ t=c) :
    u∈Icc (0:ℝ) 1 ↔ if c=0 then 0≤t else t≤1 := by
  have hb := abs_lt.mp hband
  rcases hc with rfl | rfl
  · simp only [ite_true] at hout ⊢
    constructor
    · intro hu
      by_contra ht
      have ht' : t<0 := lt_of_not_ge ht
      have hu0 : u≤0 := hout.mpr ht'.le
      have hue : u=0 := le_antisymm hu0 hu.1
      have hte := heq.mp hue
      linarith
    · intro ht
      have hu0 : 0≤u := by
        by_contra hu
        have hu' : u<0 := lt_of_not_ge hu
        have ht0 : t≤0 := hout.mp hu'.le
        have hte : t=0 := le_antisymm ht0 ht
        have hue := heq.mpr hte
        linarith
      exact ⟨hu0,by linarith [hb.2]⟩
  · simp only [one_ne_zero,ite_false] at hout ⊢
    constructor
    · intro hu
      by_contra ht
      have ht' : 1<t := lt_of_not_ge ht
      have hu1 : 1≤u := hout.mpr ht'.le
      have hue : u=1 := le_antisymm hu.2 hu1
      have hte := heq.mp hue
      linarith
    · intro ht
      have hu1 : u≤1 := by
        by_contra hu
        have hu' : 1<u := lt_of_not_ge hu
        have ht1 : 1≤t := hout.mp hu'.le
        have hte : t=1 := le_antisymm ht ht1
        have hue := heq.mpr hte
        linarith
      exact ⟨by linarith [hb.1],hu1⟩

end Poincare4D.ActualFootAdjoiningRegion
