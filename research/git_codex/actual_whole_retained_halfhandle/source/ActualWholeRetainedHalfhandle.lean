import ActualWholeRetainedIntersection
import WholeHalfhandleClockRestriction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualWholeRetainedHalfhandle
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualClosedTailCompactRegion ActualWholeHalfhandleNativeExtension

/-- The independently supplied physical shrink uses exactly the same inward clock. -/
theorem shrinkClock_eq_wholeNormalScale {r : ℝ} (τ : unitInterval)
    (hτ : 0 < (τ:ℝ)) (hτ1 : (τ:ℝ) < 1) :
    shrinkClock (r:=r) (τ:ℝ) hτ hτ1 = wholeNormalScale τ := rfl

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (m : ℕ)

/-- The same constructed original bottom half-handle with only its positive
inward clock reduced, and with exact whole actual retained intersection. -/
structure BottomWholeRetainedHalfhandle
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    (C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m})
    (H : RetainedHalfspaceChart C R.function (bottom (U:Set P))) where
  original : BottomWholeCalibratedHalfhandle R C H
  scale : unitInterval
  scale_pos : 0 < (scale:ℝ)
  scale_lt_one : (scale:ℝ) < 1
  retained : ∀ q : WholeHalfHandleDomain original.base.radius,
    (shrinkBottom original (scale:ℝ) scale_pos scale_lt_one).map q ∈ retainedSet R m ↔
      (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1

structure TopWholeRetainedHalfhandle
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    (C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m})
    (H : RetainedHalfspaceChart C R.function (top (U:Set P))) where
  original : TopWholeCalibratedHalfhandle R C H
  scale : unitInterval
  scale_pos : 0 < (scale:ℝ)
  scale_lt_one : (scale:ℝ) < 1
  retained : ∀ q : WholeHalfHandleDomain original.base.radius,
    (shrinkTop original (scale:ℝ) scale_pos scale_lt_one).map q ∈ retainedSet R m ↔
      (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1

/-- Consume any already constructed actual whole packet without reselecting it. -/
theorem exists_bottom_retained_halfhandle_of_whole
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (F : BottomWholeCalibratedHalfhandle R C H)
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.bottom_function (T.center t)) 1) :
    ∃ B : BottomWholeRetainedHalfhandle R m C H, B.original = F := by
  obtain ⟨τ,hτ,hτ1,hret⟩ := exists_bottom_retained_normal_scale F hd0 hd1
  refine ⟨⟨F,τ,hτ,hτ1,?_⟩,rfl⟩
  intro q
  rw [shrinkBottom_map,shrinkClock_eq_wholeNormalScale]
  exact hret q

/-- Consume any already constructed actual whole packet without reselecting it. -/
theorem exists_top_retained_halfhandle_of_whole
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (F : TopWholeCalibratedHalfhandle R C H)
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.top_function (T.center t)) 1) :
    ∃ B : TopWholeRetainedHalfhandle R m C H, B.original = F := by
  obtain ⟨τ,hτ,hτ1,hret⟩ := exists_top_retained_normal_scale F hd0 hd1
  refine ⟨⟨F,τ,hτ,hτ1,?_⟩,rfl⟩
  intro q
  rw [shrinkTop_map,shrinkClock_eq_wholeNormalScale]
  exact hret q

/-- Only same original-R stage data and original signed derivatives are inputs.
The whole map, its positive reduction and its exact intersection are produced. -/
theorem exists_original_bottom_whole_retained_halfhandle
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    (C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m})
    (H : RetainedHalfspaceChart C R.function (bottom (U:Set P)))
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.bottom_function (T.center t)) 1) :
    Nonempty (BottomWholeRetainedHalfhandle R m C H) := by
  obtain ⟨F⟩ := exists_original_bottom_whole_calibrated_halfhandle R C H hd0 hd1
  obtain ⟨B,_hB⟩ := exists_bottom_retained_halfhandle_of_whole R m F hd0 hd1
  exact ⟨B⟩

theorem exists_original_top_whole_retained_halfhandle
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    (C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m})
    (H : RetainedHalfspaceChart C R.function (top (U:Set P)))
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.top_function (T.center t)) 1) :
    Nonempty (TopWholeRetainedHalfhandle R m C H) := by
  obtain ⟨F⟩ := exists_original_top_whole_calibrated_halfhandle R C H hd0 hd1
  obtain ⟨B,_hB⟩ := exists_top_retained_halfhandle_of_whole R m F hd0 hd1
  exact ⟨B⟩

variable {R m}
namespace BottomWholeRetainedHalfhandle
variable {D : Set P} {p q : P} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
    {x | bottom (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}

def calibrated (F : BottomWholeRetainedHalfhandle R m C H) :
    BottomWholeCalibratedHalfhandle R C H :=
  shrinkBottom F.original (F.scale:ℝ) F.scale_pos F.scale_lt_one

def map (F : BottomWholeRetainedHalfhandle R m C H) :
    WholeHalfHandleDomain F.original.base.radius → CappedCylinder (U:Set P) := F.calibrated.map

theorem same_base (F : BottomWholeRetainedHalfhandle R m C H) :
    F.calibrated.base = F.original.base := rfl

theorem same_collar (F : BottomWholeRetainedHalfhandle R m C H) :
    F.calibrated.collar = F.original.collar := rfl

theorem same_scalar (F : BottomWholeRetainedHalfhandle R m C H) :
    F.calibrated.parameters.scalar = F.original.parameters.scalar := rfl

theorem width (F : BottomWholeRetainedHalfhandle R m C H) :
    F.calibrated.parameters.width = F.original.parameters.width*(F.scale:ℝ) := rfl

theorem closed_embedding (F : BottomWholeRetainedHalfhandle R m C H) :
    IsClosedEmbedding F.map := F.calibrated.closed_embedding

theorem retained_iff (F : BottomWholeRetainedHalfhandle R m C H) (q) :
    F.map q ∈ retainedSet R m ↔ (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1 := F.retained q

theorem preimage_retained (F : BottomWholeRetainedHalfhandle R m C H) :
    F.map ⁻¹' retainedSet R m = {q | (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1} := by
  ext q
  exact F.retained_iff q
/-- Exact intersection survives any further positive inward shrink, for native consumers. -/
theorem retained_iff_after_shrink (F : BottomWholeRetainedHalfhandle R m C H)
    (factor : ℝ) (hfactor : 0 < factor) (hfactor1 : factor < 1)
    (q : WholeHalfHandleDomain F.original.base.radius) :
    (shrinkBottom F.calibrated factor hfactor hfactor1).map q ∈ retainedSet R m ↔
      (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1 := by
  rw [shrinkBottom_map]
  exact F.retained_iff (shrinkClock factor hfactor hfactor1 q)

end BottomWholeRetainedHalfhandle

namespace TopWholeRetainedHalfhandle
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

def calibrated (F : TopWholeRetainedHalfhandle R m C H) :
    TopWholeCalibratedHalfhandle R C H :=
  shrinkTop F.original (F.scale:ℝ) F.scale_pos F.scale_lt_one

def map (F : TopWholeRetainedHalfhandle R m C H) :
    WholeHalfHandleDomain F.original.base.radius → CappedCylinder (U:Set P) := F.calibrated.map

theorem same_base (F : TopWholeRetainedHalfhandle R m C H) :
    F.calibrated.base = F.original.base := rfl

theorem same_collar (F : TopWholeRetainedHalfhandle R m C H) :
    F.calibrated.collar = F.original.collar := rfl

theorem same_scalar (F : TopWholeRetainedHalfhandle R m C H) :
    F.calibrated.parameters.scalar = F.original.parameters.scalar := rfl

theorem width (F : TopWholeRetainedHalfhandle R m C H) :
    F.calibrated.parameters.width = F.original.parameters.width*(F.scale:ℝ) := rfl

theorem closed_embedding (F : TopWholeRetainedHalfhandle R m C H) :
    IsClosedEmbedding F.map := F.calibrated.closed_embedding

theorem retained_iff (F : TopWholeRetainedHalfhandle R m C H) (q) :
    F.map q ∈ retainedSet R m ↔ (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1 := F.retained q

theorem preimage_retained (F : TopWholeRetainedHalfhandle R m C H) :
    F.map ⁻¹' retainedSet R m = {q | (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1} := by
  ext q
  exact F.retained_iff q
/-- Exact intersection survives any further positive inward shrink, for native consumers. -/
theorem retained_iff_after_shrink (F : TopWholeRetainedHalfhandle R m C H)
    (factor : ℝ) (hfactor : 0 < factor) (hfactor1 : factor < 1)
    (q : WholeHalfHandleDomain F.original.base.radius) :
    (shrinkTop F.calibrated factor hfactor hfactor1).map q ∈ retainedSet R m ↔
      (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1 := by
  rw [shrinkTop_map]
  exact F.retained_iff (shrinkClock factor hfactor hfactor1 q)

end TopWholeRetainedHalfhandle
end Poincare4D.ActualWholeRetainedHalfhandle
