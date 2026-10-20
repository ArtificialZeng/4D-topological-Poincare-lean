import StrictFootInterior
import FreeStrictInterior

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualStrictHalfhandleInterior
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeCalibratedHalfhandle
  ActualSmoothRetainedHalfhandle ActualWholeHalfhandleAmbientFeet
  NativeArcNormalLift NativeSmoothEndCollar ActualOpenHalfhandleFootPairChart
  ActualWholeHalfhandleNativeExtension ActualClosedCompactComponentDeletion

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

/-- First actual checkpoint: strict points of the entire zero foot of this
already selected whole map are ambient interior points of old ∪ whole. -/
theorem left_foot_mem_interior
    (S : BottomSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.bottom_function (T.center t)) 1)
    (q : WholeHalfHandleDomain S.calibrated.base.radius)
    (ht : (q.1.1:ℝ)=0)
    (hn : ‖(q.1.2:Fin 3→ℝ)‖<S.calibrated.base.radius)
    (hs : (q.2:ℝ)<1) :
    S.calibrated.map q∈interior (retainedSet R m∪range S.calibrated.map) := by
  obtain ⟨B,hwhole⟩ := ActualFootAdjoiningRegion.Bottom.exists_adjoining_foot_chart
    S hd0 hd1 0 (Or.inl rfl)
  exact whole_foot_mem_interior_adjoining S.calibrated.map S.restriction B hwhole q ht hn hs

/-- Both complete feet of the SAME selected bottom whole map are interior
where the original sup-normal and roof inequalities are strict. -/
theorem foot_mem_interior
    (S : BottomSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.bottom_function (T.center t)) 1)
    (q : WholeHalfHandleDomain S.calibrated.base.radius)
    (ht : (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1)
    (hn : ‖(q.1.2:Fin 3→ℝ)‖<S.calibrated.base.radius)
    (hs : (q.2:ℝ)<1) :
    S.calibrated.map q∈interior (retainedSet R m∪range S.calibrated.map) := by
  obtain ⟨B,hwhole⟩ := ActualFootAdjoiningRegion.Bottom.exists_adjoining_foot_chart
    S hd0 hd1 (q.1.1:ℝ) ht
  exact whole_foot_mem_interior_adjoining S.calibrated.map S.restriction B hwhole q rfl hn hs

/-- Axial interior consumes the previously proved free whole neighborhood;
no literal physical-face coherence hypothesis is needed for interior. -/
theorem free_mem_interior
    (S : BottomSmoothRetainedHalfhandle R m C H)
    (q : WholeHalfHandleDomain S.calibrated.base.radius)
    (ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (hn : ‖(q.1.2:Fin 3→ℝ)‖<S.calibrated.base.radius)
    (hs : (q.2:ℝ)<1) :
    S.calibrated.map q∈interior (range S.calibrated.map) :=
  free_whole_mem_interior S.chart S.calibrated.map S.whole_source S.restriction q ht hn hs

/-- All whole points strict in normal and roof coordinates are interior of
old ∪ this whole image. Native clock zero is included at every axial value. -/
theorem strict_mem_interior
    (S : BottomSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.bottom_function (T.center t)) 1)
    (q : WholeHalfHandleDomain S.calibrated.base.radius)
    (hn : ‖(q.1.2:Fin 3→ℝ)‖<S.calibrated.base.radius)
    (hs : (q.2:ℝ)<1) :
    S.calibrated.map q∈interior (retainedSet R m∪range S.calibrated.map) := by
  by_cases h0 : (q.1.1:ℝ)=0
  · exact foot_mem_interior S hd0 hd1 q (Or.inl h0) hn hs
  by_cases h1 : (q.1.1:ℝ)=1
  · exact foot_mem_interior S hd0 hd1 q (Or.inr h1) hn hs
  have ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1 := by
    constructor <;> have hp := q.1.1.property <;> rcases hp with ⟨hl,hu⟩
    · exact lt_of_le_of_ne hl (Ne.symm h0)
    · exact lt_of_le_of_ne hu h1
  exact interior_mono subset_union_right (free_mem_interior S q ht hn hs)

end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x∈retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

/-- Both complete feet of the SAME selected top whole map are interior
where the original sup-normal and roof inequalities are strict. -/
theorem foot_mem_interior
    (S : TopSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.top_function (T.center t)) 1)
    (q : WholeHalfHandleDomain S.calibrated.base.radius)
    (ht : (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1)
    (hn : ‖(q.1.2:Fin 3→ℝ)‖<S.calibrated.base.radius)
    (hs : (q.2:ℝ)<1) :
    S.calibrated.map q∈interior (retainedSet R m∪range S.calibrated.map) := by
  obtain ⟨B,hwhole⟩ := ActualFootAdjoiningRegion.Top.exists_adjoining_foot_chart
    S hd0 hd1 (q.1.1:ℝ) ht
  exact whole_foot_mem_interior_adjoining S.calibrated.map S.restriction B hwhole q rfl hn hs

/-- Axial interior consumes the previously proved free whole neighborhood;
no literal physical-face coherence hypothesis is needed for interior. -/
theorem free_mem_interior
    (S : TopSmoothRetainedHalfhandle R m C H)
    (q : WholeHalfHandleDomain S.calibrated.base.radius)
    (ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (hn : ‖(q.1.2:Fin 3→ℝ)‖<S.calibrated.base.radius)
    (hs : (q.2:ℝ)<1) :
    S.calibrated.map q∈interior (range S.calibrated.map) :=
  free_whole_mem_interior S.chart S.calibrated.map S.whole_source S.restriction q ht hn hs

/-- All whole points strict in normal and roof coordinates are interior of
old ∪ this whole image. Native clock zero is included at every axial value. -/
theorem strict_mem_interior
    (S : TopSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.top_function (T.center t)) 1)
    (q : WholeHalfHandleDomain S.calibrated.base.radius)
    (hn : ‖(q.1.2:Fin 3→ℝ)‖<S.calibrated.base.radius)
    (hs : (q.2:ℝ)<1) :
    S.calibrated.map q∈interior (retainedSet R m∪range S.calibrated.map) := by
  by_cases h0 : (q.1.1:ℝ)=0
  · exact foot_mem_interior S hd0 hd1 q (Or.inl h0) hn hs
  by_cases h1 : (q.1.1:ℝ)=1
  · exact foot_mem_interior S hd0 hd1 q (Or.inr h1) hn hs
  have ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1 := by
    constructor <;> have hp := q.1.1.property <;> rcases hp with ⟨hl,hu⟩
    · exact lt_of_le_of_ne hl (Ne.symm h0)
    · exact lt_of_le_of_ne hu h1
  exact interior_mono subset_union_right (free_mem_interior S q ht hn hs)

end Top
end Poincare4D.ActualStrictHalfhandleInterior
