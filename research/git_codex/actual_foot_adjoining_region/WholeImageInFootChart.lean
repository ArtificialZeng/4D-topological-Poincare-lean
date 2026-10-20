import FootParameterBox

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualFootAdjoiningRegion
open NativeArcNormalLift NativeSmoothEndCollar ActualWholeHalfhandleAmbientFeet
  ActualWholeCalibratedHalfhandle ActualWholeHalfhandleNativeExtension
  ActualOpenHalfhandleFootPairChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞}
  {A : Set X} {r c : ℝ}

theorem inverse_time_eq_iff (B : OpenFootPairChart old A r c)
    (hfoot : ∀ y : FootParameters r, footAmbient c y ∈ old.source)
    (z : ArcEndParameters) (hz : z ∈ B.chart.source)
    (hn : ‖z.1.2‖≤r) (hs : (z.2:ℝ)≤1/2) :
    (B.coordinates.symm z).1.1=c ↔ z.1.1=c := by
  have hsrc : z ∈ (B.coordinates.symm.trans old).source := by rwa [←B.chart_eq]
  have hl := B.inverse_labels z hsrc.1
  let a := B.coordinates.symm z
  let y := footLabels z hn hs
  have ha : footAmbient a.1.1 y=a := by
    apply Prod.ext
    · exact Prod.ext rfl hl.1.symm
    · exact (halfClock_fullClock z.2 hs).trans hl.2.symm
  have hzmap : B.chart z=old a := by rw [B.chart_eq]; rfl
  constructor
  · intro ht
    have ha' : a=footAmbient c y := by rw [←ha,ht]
    have he : B.chart z=B.chart (footAmbient c y) := by
      rw [hzmap,ha',(B.whole_foot y).2.1]
    have hzeq := chart_source_injective B.chart hz (B.whole_foot y).1 he
    exact congrArg (fun w : ArcEndParameters => w.1.1) hzeq
  · intro ht
    have hz' : z=footAmbient c y := by
      rw [←footAmbient_footLabels z hn hs,ht]
    rw [hz',inverse_foot B hfoot]
    rfl

/-- Old and straightened interior sides agree because BOTH retained germs and
actual foot equality agree. No height inequality is inferred from nonretention. -/
theorem old_interval_iff_inward (B : OpenFootPairChart old A r c)
    (hfoot : ∀ y : FootParameters r, footAmbient c y ∈ old.source)
    (η : ℝ) (hηsmall : η<(1:ℝ)/4)
    (hband : ∀ z ∈ B.chart.source, |(B.coordinates.symm z).1.1-c|<η)
    (hambient : ∀ t, |t-c|≤η → ∀ v : Metric.closedBall (0:Fin 3→ℝ) r,
      ∀ s : unitInterval, old ((t,(v:Fin 3→ℝ)),halfClock s)∈A ↔
        if c=0 then t≤0 else 1≤t)
    (hc : c=0 ∨ c=1) (z : ArcEndParameters) (hz : z∈B.chart.source)
    (hn : ‖z.1.2‖≤r) (hs : (z.2:ℝ)≤1/2) :
    (B.coordinates.symm z).1.1∈Icc (0:ℝ) 1 ↔
      if c=0 then 0≤z.1.1 else z.1.1≤1 := by
  have hsrc : z ∈ (B.coordinates.symm.trans old).source := by rwa [←B.chart_eq]
  have hl := B.inverse_labels z hsrc.1
  let a := B.coordinates.symm z
  let y := footLabels z hn hs
  have ha : footAmbient a.1.1 y=a := by
    apply Prod.ext
    · exact Prod.ext rfl hl.1.symm
    · exact (halfClock_fullClock z.2 hs).trans hl.2.symm
  have hg := hambient a.1.1 (hband z hz).le y.1 y.2
  change old (footAmbient a.1.1 y)∈A ↔ _ at hg
  rw [ha] at hg
  have hnew := B.retained_iff z hz
  rw [B.chart_eq] at hnew
  have hout := hg.symm.trans hnew
  exact inward_time_comparison c η a.1.1 z.1.1 hc hηsmall (hband z hz)
    hout (inverse_time_eq_iff B hfoot z hz hn hs)

/-- Exact whole-image shape on the ENTIRE source of the restricted actual
open pairchart. All bounds are in the old Fin3 sup norm and original halfclock. -/
theorem whole_image_iff_box
    (F : WholeHalfHandleDomain r → X)
    (hwhole : ∀ q : WholeHalfHandleDomain r, wholeAmbientParameters q∈old.source)
    (hmap : ∀ q : WholeHalfHandleDomain r, old (wholeAmbientParameters q)=F q)
    (B : OpenFootPairChart old A r c)
    (hfoot : ∀ y : FootParameters r, footAmbient c y ∈ old.source)
    (η : ℝ) (hηsmall : η<(1:ℝ)/4)
    (hband : ∀ z ∈ B.chart.source, |(B.coordinates.symm z).1.1-c|<η)
    (hambient : ∀ t, |t-c|≤η → ∀ v : Metric.closedBall (0:Fin 3→ℝ) r,
      ∀ s : unitInterval, old ((t,(v:Fin 3→ℝ)),halfClock s)∈A ↔
        if c=0 then t≤0 else 1≤t)
    (hc : c=0 ∨ c=1) (z : ArcEndParameters) (hz : z∈B.chart.source) :
    B.chart z∈range F ↔ wholeBox r c z := by
  have hsrc : z ∈ (B.coordinates.symm.trans old).source := by rwa [←B.chart_eq]
  have hl := B.inverse_labels z hsrc.1
  let a := B.coordinates.symm z
  have hzmap : B.chart z=old a := by rw [B.chart_eq]; rfl
  constructor
  · rintro ⟨q,hq⟩
    have he : wholeAmbientParameters q=a := chart_source_injective old (hwhole q) hsrc.2
      ((hmap q).trans (hq.trans hzmap))
    have hn : ‖z.1.2‖≤r := by
      have hqnorm : ‖(wholeAmbientParameters q).1.2‖≤r := by
        change ‖(q.1.2:Fin 3→ℝ)‖≤r
        simpa only [Metric.mem_closedBall,dist_zero_right] using q.1.2.property
      rw [he,hl.1] at hqnorm
      exact hqnorm
    have hs : (z.2:ℝ)≤1/2 := by
      have hqclock : ((wholeAmbientParameters q).2:ℝ)≤1/2 := by
        change (1/2:ℝ)*(q.2:ℝ)≤1/2
        nlinarith [q.2.property.2]
      rw [he,hl.2] at hqclock
      exact hqclock
    have ht : a.1.1∈Icc (0:ℝ) 1 := by
      rw [←he]
      exact q.1.1.property
    exact ⟨(old_interval_iff_inward B hfoot η hηsmall hband hambient hc z hz hn hs).mp ht,hn,hs⟩
  · rintro ⟨ht,hn,hs⟩
    have hta : a.1.1∈Icc (0:ℝ) 1 :=
      (old_interval_iff_inward B hfoot η hηsmall hband hambient hc z hz hn hs).mpr ht
    have hna : ‖a.1.2‖≤r := by rw [hl.1]; exact hn
    have hsa : (a.2:ℝ)≤1/2 := by rw [hl.2]; exact hs
    let q := wholeLabels a hta hna hsa
    refine ⟨q,?_⟩
    rw [←hmap q,wholeAmbient_wholeLabels]
    exact hzmap.symm

end Poincare4D.ActualFootAdjoiningRegion
