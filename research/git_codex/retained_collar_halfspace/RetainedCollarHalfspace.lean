import ActualOriginalNeatTube
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.RetainedCollarHalfspace
open RetainedClosedComponents

/-- Saturation is applied to the actual connected raw component, including
the actual retained anchor, rather than inferred from a level equality. -/
theorem image_preconnected_mem_retained {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X]
    {K : Set E} (hK : IsPreconnected K) {H : E → X}
    (hH : ContinuousOn H K) {g : X → ℝ} {a : ℝ}
    {z₀ : E} (hz₀ : z₀ ∈ K)
    (ha : H z₀ ∈ retained {x : X | a ≤ g x})
    (hraw : ∀ z ∈ K, a ≤ g (H z)) :
    ∀ z ∈ K, H z ∈ retained {x : X | a ≤ g x} := by
  have himage : IsPreconnected (H '' K) := hK.image H hH
  have hsub : H '' K ⊆ {x : X | a ≤ g x} := by
    rintro _ ⟨z,hz,rfl⟩
    exact hraw z hz
  have hcc := himage.subset_connectedComponentIn (mem_image_of_mem H hz₀) hsub
  intro z hz
  exact component_subset_retained ha (hcc (mem_image_of_mem H hz))

/-- A genuine increasing height collar identifies the retained side, not
merely its level face. The positive product width is internal. -/
theorem retained_iff_time_ge_of_strictMono {X : Type*} [TopologicalSpace X]
    (H : (ℝ × (Fin 3 → ℝ)) → X) (g : X → ℝ) (h : ℝ → ℝ)
    (c η : ℝ) (hη : 0 < η)
    (hH : ContinuousOn H {z | |z.1-c| < η ∧ ‖z.2‖ < η})
    (hread : ∀ t v, |t-c| < η → ‖v‖ < η → g (H (t,v)) = h t)
    (hmono : StrictMonoOn h (Ioo (c-η) (c+η)))
    (ha : H (c,0) ∈ retained {x : X | h c ≤ g x}) :
    ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
      ∀ t v, |t-c| < δ → ‖v‖ ≤ δ →
        (H (t,v) ∈ retained {x : X | h c ≤ g x} ↔ c ≤ t) := by
  let δ : ℝ := η/2
  have hδ : 0 < δ := half_pos hη
  have hδη : δ < η := half_lt_self hη
  refine ⟨δ,hδ,hδη,?_⟩
  intro t v ht hv
  have htη : |t-c| < η := ht.trans hδη
  have hvη : ‖v‖ < η := hv.trans_lt hδη
  have hcI : c ∈ Ioo (c-η) (c+η) := ⟨by linarith,by linarith⟩
  have htI : t ∈ Ioo (c-η) (c+η) := by
    have hab := abs_lt.mp htη
    constructor <;> linarith [hab.1,hab.2]
  constructor
  · intro hm
    by_contra hn
    have htlt : t < c := lt_of_not_ge hn
    have hh : h t < h c := hmono htI hcI htlt
    have hraw : h c ≤ g (H (t,v)) := hm.1
    rw [hread t v htη hvη] at hraw
    exact not_lt_of_ge hraw hh
  · intro hct
    let K : Set (ℝ × (Fin 3 → ℝ)) := Icc c t ×ˢ Metric.closedBall 0 δ
    have hK : IsPreconnected K :=
      (convex_Icc c t).isPreconnected.prod (convex_closedBall (0 : Fin 3 → ℝ) δ).isPreconnected
    have hKsub : K ⊆ {z | |z.1-c| < η ∧ ‖z.2‖ < η} := by
      intro z hz
      have hu : z.1 ∈ Icc c t := hz.1
      have hw : ‖z.2‖ ≤ δ := by
        simpa only [Metric.mem_closedBall,dist_zero_right] using hz.2
      refine ⟨?_,hw.trans_lt hδη⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
      have hab := abs_lt.mp htη
      linarith [hu.2,hab.2]
    have hz₀ : (c,(0 : Fin 3 → ℝ)) ∈ K :=
      ⟨⟨le_rfl,hct⟩,Metric.mem_closedBall_self hδ.le⟩
    have hraw : ∀ z ∈ K, h c ≤ g (H z) := by
      intro z hz
      have hsafe := hKsub hz
      rw [hread z.1 z.2 hsafe.1 hsafe.2]
      apply hmono.monotoneOn hcI
      · have hab := abs_lt.mp hsafe.1
        constructor <;> linarith [hab.1,hab.2]
      · exact hz.1.1
    exact image_preconnected_mem_retained hK (hH.mono hKsub) hz₀ ha hraw
      (t,v) ⟨⟨hct,le_rfl⟩,by simpa only [Metric.mem_closedBall,dist_zero_right] using hv⟩

/-- The decreasing initial collar gives the opposite, actual retained
halfspace. The connected anchor cannot be omitted. -/
theorem retained_iff_time_le_of_strictAnti {X : Type*} [TopologicalSpace X]
    (H : (ℝ × (Fin 3 → ℝ)) → X) (g : X → ℝ) (h : ℝ → ℝ)
    (c η : ℝ) (hη : 0 < η)
    (hH : ContinuousOn H {z | |z.1-c| < η ∧ ‖z.2‖ < η})
    (hread : ∀ t v, |t-c| < η → ‖v‖ < η → g (H (t,v)) = h t)
    (hanti : StrictAntiOn h (Ioo (c-η) (c+η)))
    (ha : H (c,0) ∈ retained {x : X | h c ≤ g x}) :
    ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
      ∀ t v, |t-c| < δ → ‖v‖ ≤ δ →
        (H (t,v) ∈ retained {x : X | h c ≤ g x} ↔ t ≤ c) := by
  let δ : ℝ := η/2
  have hδ : 0 < δ := half_pos hη
  have hδη : δ < η := half_lt_self hη
  refine ⟨δ,hδ,hδη,?_⟩
  intro t v ht hv
  have htη : |t-c| < η := ht.trans hδη
  have hvη : ‖v‖ < η := hv.trans_lt hδη
  have hcI : c ∈ Ioo (c-η) (c+η) := ⟨by linarith,by linarith⟩
  have htI : t ∈ Ioo (c-η) (c+η) := by
    have hab := abs_lt.mp htη
    constructor <;> linarith [hab.1,hab.2]
  constructor
  · intro hm
    by_contra hn
    have hclt : c < t := lt_of_not_ge hn
    have hh : h t < h c := hanti hcI htI hclt
    have hraw : h c ≤ g (H (t,v)) := hm.1
    rw [hread t v htη hvη] at hraw
    exact not_lt_of_ge hraw hh
  · intro htc
    let K : Set (ℝ × (Fin 3 → ℝ)) := Icc t c ×ˢ Metric.closedBall 0 δ
    have hK : IsPreconnected K :=
      (convex_Icc t c).isPreconnected.prod (convex_closedBall (0 : Fin 3 → ℝ) δ).isPreconnected
    have hKsub : K ⊆ {z | |z.1-c| < η ∧ ‖z.2‖ < η} := by
      intro z hz
      have hu : z.1 ∈ Icc t c := hz.1
      have hw : ‖z.2‖ ≤ δ := by
        simpa only [Metric.mem_closedBall,dist_zero_right] using hz.2
      refine ⟨?_,hw.trans_lt hδη⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
      have hab := abs_lt.mp htη
      linarith [hu.1,hab.1]
    have hz₀ : (c,(0 : Fin 3 → ℝ)) ∈ K :=
      ⟨⟨htc,le_rfl⟩,Metric.mem_closedBall_self hδ.le⟩
    have hraw : ∀ z ∈ K, h c ≤ g (H z) := by
      intro z hz
      have hsafe := hKsub hz
      rw [hread z.1 z.2 hsafe.1 hsafe.2]
      apply hanti.antitoneOn
      · have hab := abs_lt.mp hsafe.1
        constructor <;> linarith [hab.1,hab.2]
      · exact hcI
      · exact hz.1.2
    exact image_preconnected_mem_retained hK (hH.mono hKsub) hz₀ ha hraw
      (t,v) ⟨⟨le_rfl,htc⟩,by simpa only [Metric.mem_closedBall,dist_zero_right] using hv⟩

end Poincare4D.RetainedCollarHalfspace
