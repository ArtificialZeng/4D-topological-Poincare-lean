import WholeExtensionWithPhysicalClock
import ActualSmoothRetainedHalfhandle

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeHalfhandlePhysicalFaces
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeCalibratedHalfhandle
  ActualWholeRetainedHalfhandle ActualWholeHalfhandleNativeExtension
  ActualClosedTailCompactRegion ActualSmoothRetainedHalfhandle NativeArcNormalLift

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (m : ℕ)

/-- A selected ORIGINAL smooth retained halfhandle with its actual physical
clock and original target-neighborhood laws. Arbitrary old S is not asserted
to carry these laws; the supplier below constructs them internally. -/
structure BottomPhysicalSmoothRetainedHalfhandle
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    (C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m})
    (H : RetainedHalfspaceChart C R.function (bottom (U:Set P))) where
  smooth : BottomSmoothRetainedHalfhandle R m C H
  clock : ∀ z, ((smooth.chart z).val.2:ℝ) =
    (2*smooth.calibrated.parameters.width)*(z.2:ℝ)
  in_neighborhood : ∀ z ∈ smooth.chart.source, smooth.chart z ∈ R.data.bottom_neighborhood

structure TopPhysicalSmoothRetainedHalfhandle
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    (C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m})
    (H : RetainedHalfspaceChart C R.function (top (U:Set P))) where
  smooth : TopSmoothRetainedHalfhandle R m C H
  clock : ∀ z, ((smooth.chart z).val.2:ℝ) =
    1-(2*smooth.calibrated.parameters.width)*(z.2:ℝ)
  in_neighborhood : ∀ z ∈ smooth.chart.source, smooth.chart z ∈ R.data.top_neighborhood

/-- The SAME already selected retained packet supplies the coherent chart.
All extra laws share the exact B/sigma/u choices used for its restriction. -/
theorem exists_bottom_physical_of_retained
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (B : BottomWholeRetainedHalfhandle R m C H) :
    ∃ S : BottomPhysicalSmoothRetainedHalfhandle R m C H,
      S.smooth.calibrated.base = B.calibrated.base ∧
      HEq S.smooth.calibrated.collar B.calibrated.collar ∧
      S.smooth.calibrated.parameters.scalar = B.calibrated.parameters.scalar := by
  obtain ⟨σ,hσ,hσ1,Φ,hs,he,hclock,hN⟩ := Bottom.extension_after_shrink_with_clock B.calibrated
  let F := shrinkBottom B.calibrated σ hσ hσ1
  let S : BottomSmoothRetainedHalfhandle R m C H := {
    calibrated := F
    chart := Φ
    whole_source := hs
    restriction := he
    retained := fun q => B.retained_iff_after_shrink σ hσ hσ1 q }
  exact ⟨⟨S,hclock,hN⟩,rfl,HEq.rfl,rfl⟩

theorem exists_top_physical_of_retained
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (B : TopWholeRetainedHalfhandle R m C H) :
    ∃ S : TopPhysicalSmoothRetainedHalfhandle R m C H,
      S.smooth.calibrated.base = B.calibrated.base ∧
      HEq S.smooth.calibrated.collar B.calibrated.collar ∧
      S.smooth.calibrated.parameters.scalar = B.calibrated.parameters.scalar := by
  obtain ⟨σ,hσ,hσ1,Φ,hs,he,hclock,hN⟩ := Top.extension_after_shrink_with_clock B.calibrated
  let F := shrinkTop B.calibrated σ hσ hσ1
  let S : TopSmoothRetainedHalfhandle R m C H := {
    calibrated := F
    chart := Φ
    whole_source := hs
    restriction := he
    retained := fun q => B.retained_iff_after_shrink σ hσ hσ1 q }
  exact ⟨⟨S,hclock,hN⟩,rfl,HEq.rfl,rfl⟩

/-- Only original R/C/H and original signed derivatives are final inputs. -/
theorem exists_original_bottom_physical_smooth_retained_halfhandle
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    (C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m})
    (H : RetainedHalfspaceChart C R.function (bottom (U:Set P)))
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.bottom_function (T.center t)) 1) :
    Nonempty (BottomPhysicalSmoothRetainedHalfhandle R m C H) := by
  obtain ⟨B⟩ := exists_original_bottom_whole_retained_halfhandle R m C H hd0 hd1
  obtain ⟨S,_⟩ := exists_bottom_physical_of_retained R m B
  exact ⟨S⟩

theorem exists_original_top_physical_smooth_retained_halfhandle
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    (C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m})
    (H : RetainedHalfspaceChart C R.function (top (U:Set P)))
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.top_function (T.center t)) 1) :
    Nonempty (TopPhysicalSmoothRetainedHalfhandle R m C H) := by
  obtain ⟨B⟩ := exists_original_top_whole_retained_halfhandle R m C H hd0 hd1
  obtain ⟨S,_⟩ := exists_top_physical_of_retained R m B
  exact ⟨S⟩

end Poincare4D.ActualNativeHalfhandlePhysicalFaces
