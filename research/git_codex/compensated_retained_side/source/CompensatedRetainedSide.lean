import CompensatedFootParameters
import RetainedCollarHalfspace

/-!
Retained-side identification for an actual compensated five-dimensional foot
image. The same original raw component is used, including the inward normal.
No compactness or separation assumption on the physical target is required.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology

namespace Poincare4D.CompensatedRetainedSide

open ActualHeightCompensatedFoot RetainedClosedComponents RetainedCollarHalfspace

/-- The actual zero-transverse, zero-inward anchor at the original endpoint. -/
def inwardFootAnchor (c ε r : ℝ) (hε : 0 ≤ ε) (hr : 0 ≤ r) : InwardFootBox c ε r :=
  ((⟨c, by constructor <;> linarith⟩, ⟨0, Metric.mem_closedBall_self hr⟩), ⟨0, le_rfl, hε⟩)

private abbrev InwardSubbox (l u ε r : ℝ) :=
  (Icc l u × Metric.closedBall (0 : FootNormal) r) × Icc (0 : ℝ) ε

/-- Include a genuine whole normal-and-inward subbox in the original foot box. -/
private def subboxInclusion {c ε r l u : ℝ} (hl : c-ε ≤ l) (hu : u ≤ c+ε) :
    InwardSubbox l u ε r → InwardFootBox c ε r := fun q =>
  ((⟨(q.1.1 : ℝ), hl.trans q.1.1.property.1, q.1.1.property.2.trans hu⟩, q.1.2), q.2)

private theorem continuous_subboxInclusion {c ε r l u : ℝ}
    (hl : c-ε ≤ l) (hu : u ≤ c+ε) : Continuous (subboxInclusion (r := r) hl hu) := by
  unfold subboxInclusion
  fun_prop

/-- The entire real side subbox, including both normal factors, is saturated
by the same actual retained raw component containing its canonical anchor. -/
private theorem retained_on_subbox {X : Type*} [TopologicalSpace X]
    {c ε r l u : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hl : c-ε ≤ l) (hu : u ≤ c+ε) (hc : c ∈ Icc l u)
    (E : InwardFootBox c ε r → X) (hE : Continuous E) (g : X → ℝ) (h : ℝ → ℝ)
    (hread : ∀ q, g (E q) = h (q.1.1 : ℝ))
    (hanchor : E (inwardFootAnchor c ε r hε hr) ∈ retained {x | h c ≤ g x})
    (hraw : ∀ t ∈ Icc l u, h c ≤ h t) :
    ∀ q : InwardFootBox c ε r, (q.1.1 : ℝ) ∈ Icc l u → E q ∈ retained {x | h c ≤ g x} := by
  have : PreconnectedSpace (Icc l u) := Subtype.preconnectedSpace (convex_Icc l u).isPreconnected
  have : PreconnectedSpace (Metric.closedBall (0 : FootNormal) r) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : FootNormal) r).isPreconnected
  have : PreconnectedSpace (Icc (0 : ℝ) ε) :=
    Subtype.preconnectedSpace (convex_Icc (0 : ℝ) ε).isPreconnected
  let H : InwardSubbox l u ε r → X := E ∘ subboxInclusion hl hu
  have hH : Continuous H := hE.comp (continuous_subboxInclusion hl hu)
  let z₀ : InwardSubbox l u ε r := ((⟨c, hc⟩, ⟨0, Metric.mem_closedBall_self hr⟩), ⟨0, le_rfl, hε⟩)
  have hz₀ : H z₀ ∈ retained {x | h c ≤ g x} := hanchor
  have hrawH : ∀ z ∈ (univ : Set (InwardSubbox l u ε r)), h c ≤ g (H z) := by
    intro z _
    change h c ≤ g (E (subboxInclusion hl hu z))
    rw [hread]
    exact hraw (z.1.1 : ℝ) z.1.1.property
  have hs := image_preconnected_mem_retained
    (isPreconnected_univ : IsPreconnected (univ : Set (InwardSubbox l u ε r)))
    hH.continuousOn (mem_univ z₀) hz₀ hrawH
  intro q hq
  let z : InwardSubbox l u ε r := ((⟨(q.1.1 : ℝ), hq⟩, q.1.2), q.2)
  exact hs z (mem_univ _)

/-- A decreasing calibrated height identifies the actual retained initial side
on the complete inward five-dimensional foot box. -/
theorem retained_iff_time_le_on_inward_foot {X : Type*} [TopologicalSpace X]
    {c ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    (E : InwardFootBox c ε r → X) (hE : Continuous E) (g : X → ℝ) (h : ℝ → ℝ)
    (hread : ∀ q, g (E q) = h (q.1.1 : ℝ))
    (hanti : StrictAntiOn h (Icc (c-ε) (c+ε)))
    (hanchor : E (inwardFootAnchor c ε r hε.le hr) ∈ retained {x | h c ≤ g x}) :
    ∀ q : InwardFootBox c ε r, E q ∈ retained {x | h c ≤ g x} ↔ (q.1.1 : ℝ) ≤ c := by
  have hc : c ∈ Icc (c-ε) (c+ε) := by constructor <;> linarith
  intro q
  constructor
  · intro hmem
    by_contra hnot
    have hlt : c < (q.1.1 : ℝ) := lt_of_not_ge hnot
    have hheight := hanti hc q.1.1.property hlt
    have hraw : h c ≤ g (E q) := hmem.1
    rw [hread] at hraw
    exact not_lt_of_ge hraw hheight
  · intro htime
    apply retained_on_subbox hε.le hr (l := c-ε) (u := c) le_rfl (by linarith)
      ⟨by linarith, le_rfl⟩ E hE g h hread hanchor
    · intro t ht
      exact hanti.antitoneOn ⟨ht.1, ht.2.trans (by linarith)⟩ hc ht.2
    · exact ⟨q.1.1.property.1, htime⟩

/-- An increasing calibrated height identifies the actual retained terminal
side, using the same genuine subbox and original ambient component argument. -/
theorem retained_iff_time_ge_on_inward_foot {X : Type*} [TopologicalSpace X]
    {c ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    (E : InwardFootBox c ε r → X) (hE : Continuous E) (g : X → ℝ) (h : ℝ → ℝ)
    (hread : ∀ q, g (E q) = h (q.1.1 : ℝ))
    (hmono : StrictMonoOn h (Icc (c-ε) (c+ε)))
    (hanchor : E (inwardFootAnchor c ε r hε.le hr) ∈ retained {x | h c ≤ g x}) :
    ∀ q : InwardFootBox c ε r, E q ∈ retained {x | h c ≤ g x} ↔ c ≤ (q.1.1 : ℝ) := by
  have hc : c ∈ Icc (c-ε) (c+ε) := by constructor <;> linarith
  intro q
  constructor
  · intro hmem
    by_contra hnot
    have hlt : (q.1.1 : ℝ) < c := lt_of_not_ge hnot
    have hheight := hmono q.1.1.property hc hlt
    have hraw : h c ≤ g (E q) := hmem.1
    rw [hread] at hraw
    exact not_lt_of_ge hraw hheight
  · intro htime
    apply retained_on_subbox hε.le hr (l := c) (u := c+ε) (by linarith) le_rfl
      ⟨le_rfl, by linarith⟩ E hE g h hread hanchor
    · intro t ht
      exact hmono.monotoneOn hc ⟨(by linarith : c-ε ≤ c).trans ht.1, ht.2⟩ ht.1
    · exact ⟨htime, q.1.1.property.2⟩

end Poincare4D.CompensatedRetainedSide
