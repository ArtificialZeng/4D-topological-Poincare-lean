import OriginalFootEndpointGeometry
import InwardFootBoxRestriction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCompensatedRetainedFoot
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualHeightCompensatedFoot CompensatedRetainedSide

private theorem exists_retained_endpoint_restriction
    {X : Type*} [TopologicalSpace X] {h : ℝ → ℝ} {c w r : ℝ}
    (hc : c=0 ∨ c=1) (hw : 0 < w) (hr : 0 ≤ r)
    (hh : ContDiff ℝ 1 h) (hd0 : deriv h 0 < 0) (hd1 : 0 < deriv h 1)
    (E : InwardFootBox c w r → X) (hE : Continuous E) (g : X → ℝ)
    (hread : ∀ q, g (E q) = h (q.1.1 : ℝ))
    (hanchor : E (inwardFootAnchor c w r hw.le hr) ∈ retained {x | h c ≤ g x}) :
    ∃ e : ℝ, ∃ _he : 0 < e, ∃ hew : e ≤ w,
      ∀ q : InwardFootBox c e r,
        E (inwardFootBoxInclusion hew q) ∈ retained {x | h c ≤ g x} ↔
          (if c=0 then (q.1.1 : ℝ) ≤ 0 else 1 ≤ (q.1.1 : ℝ)) := by
  obtain ⟨e,he,hew,hmon⟩ :=
    exists_closed_endpoint_monotone_restriction hh hd0 hd1 hc hw
  let E' : InwardFootBox c e r → X := E ∘ inwardFootBoxInclusion hew
  have hE' : Continuous E' := hE.comp (inwardFootBoxInclusion_continuous hew)
  have hread' : ∀ q, g (E' q) = h (q.1.1 : ℝ) := fun q => hread _
  have hanchor' : E' (inwardFootAnchor c e r he.le hr) ∈
      retained {x | h c ≤ g x} := by
    simpa [E',inwardFootBoxInclusion,inwardFootAnchor] using hanchor
  refine ⟨e,he,hew,?_⟩
  rcases hc with rfl | rfl
  · simp only [ite_true] at hmon ⊢
    exact retained_iff_time_le_on_inward_foot he hr E' hE' g h hread' hmon hanchor'
  · simp only [one_ne_zero,ite_false] at hmon ⊢
    exact retained_iff_time_ge_on_inward_foot he hr E' hE' g h hread' hmon hanchor'

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)

/-- The actual produced bottom foot, restricted without changing any coordinate,
with its full closed normal disk and inward interval identified in actual W. -/
structure BottomRetainedCompensatedFoot
    {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
    (C : CollaredNeatTube T R.bottom_function a
      {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}})
    (H : RetainedHalfspaceChart C R.function (bottom (U:Set P))) (c : ℝ) where
  original : BottomCompensatedFoot R C H c
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ original.parameters.width
  retained : ∀ q : InwardFootBox c width original.base.radius,
    original.map (inwardFootBoxInclusion width_le q) ∈ retained {y | a ≤ R.function y} ↔
      (if c=0 then (q.1.1 : ℝ) ≤ 0 else 1 ≤ (q.1.1 : ℝ))

structure TopRetainedCompensatedFoot
    {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
    (C : CollaredNeatTube T R.top_function a
      {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}})
    (H : RetainedHalfspaceChart C R.function (top (U:Set P))) (c : ℝ) where
  original : TopCompensatedFoot R C H c
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ original.parameters.width
  retained : ∀ q : InwardFootBox c width original.base.radius,
    original.map (inwardFootBoxInclusion width_le q) ∈ retained {y | a ≤ R.function y} ↔
      (if c=0 then (q.1.1 : ℝ) ≤ 0 else 1 ≤ (q.1.1 : ℝ))

/-- Original signed endpoint derivatives construct, shrink and identify the
actual bottom foot. No level, retained anchor or monotone window is supplied. -/
theorem exists_original_bottom_retained_compensated_foot
    {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
    (C : CollaredNeatTube T R.bottom_function a
      {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}})
    (H : RetainedHalfspaceChart C R.function (bottom (U:Set P)))
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.bottom_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    Nonempty (BottomRetainedCompensatedFoot R C H c) := by
  have hd : deriv (fun t => R.bottom_function (T.center t)) c ≠ 0 := by
    rcases hc with rfl | rfl
    · exact hd0.ne
    · exact hd1.ne'
  obtain ⟨F⟩ := exists_original_bottom_compensated_foot R C H c hc hd
  have hlevel : R.bottom_function (T.center c) = a := original_axis_foot_level C hc
  have hanchor : F.map (inwardFootAnchor c F.parameters.width F.base.radius
      F.parameters.width_pos.le F.base.radius_pos.le) ∈
      retained {y | R.bottom_function (T.center c) ≤ R.function y} := by
    rw [F.axis _ rfl]
    simpa only [inwardFootAnchor,hlevel] using original_chart_foot_anchor C H hc
  have hh : ContDiff ℝ 1 (fun t => R.bottom_function (T.center t)) :=
    (R.data.bottom_smooth.comp T.smooth).contDiff.of_le (by norm_num)
  obtain ⟨e,he,hew,hside⟩ := exists_retained_endpoint_restriction hc
    F.parameters.width_pos F.base.radius_pos.le hh hd0 hd1 F.map
    F.closed_embedding.continuous R.function F.height hanchor
  refine ⟨⟨F,e,he,hew,?_⟩⟩
  simpa only [hlevel] using hside

/-- The same construction on the original physical top preserves its actual
native base and time, including both feet of the original arc. -/
theorem exists_original_top_retained_compensated_foot
    {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
    (C : CollaredNeatTube T R.top_function a
      {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}})
    (H : RetainedHalfspaceChart C R.function (top (U:Set P)))
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.top_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    Nonempty (TopRetainedCompensatedFoot R C H c) := by
  have hd : deriv (fun t => R.top_function (T.center t)) c ≠ 0 := by
    rcases hc with rfl | rfl
    · exact hd0.ne
    · exact hd1.ne'
  obtain ⟨F⟩ := exists_original_top_compensated_foot R C H c hc hd
  have hlevel : R.top_function (T.center c) = a := original_axis_foot_level C hc
  have hanchor : F.map (inwardFootAnchor c F.parameters.width F.base.radius
      F.parameters.width_pos.le F.base.radius_pos.le) ∈
      retained {y | R.top_function (T.center c) ≤ R.function y} := by
    rw [F.axis _ rfl]
    simpa only [inwardFootAnchor,hlevel] using original_chart_foot_anchor C H hc
  have hh : ContDiff ℝ 1 (fun t => R.top_function (T.center t)) :=
    (R.data.top_smooth.comp T.smooth).contDiff.of_le (by norm_num)
  obtain ⟨e,he,hew,hside⟩ := exists_retained_endpoint_restriction hc
    F.parameters.width_pos F.base.radius_pos.le hh hd0 hd1 F.map
    F.closed_embedding.continuous R.function F.height hanchor
  refine ⟨⟨F,e,he,hew,?_⟩⟩
  simpa only [hlevel] using hside

end Poincare4D.ActualCompensatedRetainedFoot
