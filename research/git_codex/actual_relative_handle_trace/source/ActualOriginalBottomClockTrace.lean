import ActualBottomWholeClockTrace
import ActualStrictPhysicalTails

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualRelativeHandleTrace
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  OriginalFinitePi0Augmentation OriginalFiniteProperCollapse ActualPhysicalStageRefinement
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles ActualStrictPhysicalTails
  ActualWholeHalfhandleTailAdjunction ActualNativeHalfhandlePhysicalFaces
  ActualWholeCalibratedHalfhandle NativeArcNormalLift NativeSmoothEndCollar

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- Actual SAME original F/stage/member supplier, with derivative signs and
open outer-tail containment derived internally. No requested strip, source,
seam, derivative, protection-set or whole-containment premise is added.
The control is the previous open tail, not an unproved smaller actualBand. -/
theorem exists_original_bottom_whole_clock_trace (F : CofinalFamily R) (n : ℕ)
    (i : BottomIndex (F.stage (n+1))) :
    let S := ((physicalRefinement (F.stage (n+1))).bottom i).physical
    ∃ε : ℝ,∃hε : 0<ε,ε<(1:ℝ)/4 ∧
      ∃f : C(ExtendedStrip S.smooth.calibrated.base.radius ε,CappedCylinder (U:Set P)),
        IsClosedEmbedding f ∧
        (∀q : ExtendedStrip S.smooth.calibrated.base.radius ε,stripAmbient q∈S.smooth.chart.source) ∧
        (∀q,f q=S.smooth.chart (stripAmbient q)) ∧
        (∀q,f (coreInStrip hε.le q)=S.smooth.calibrated.map q) ∧
        (∀q,f q∈retainedSet R (F.k (n+1)) ↔ (q.1.1:ℝ)≤0 ∨ 1≤(q.1.1:ℝ)) ∧
        (∀q,((f q).val.2:ℝ)=S.smooth.calibrated.parameters.width*(q.2:ℝ)) ∧
        (∀q,f q∈range (bottom (U:Set P)) ↔(q.2:ℝ)=0) ∧
        (∀q,f q∉range (top (U:Set P))) ∧
        (∀q,f q∈interior (physicalTail F n)) := by
  dsimp only
  let D := F.stage (n+1)
  let S := ((physicalRefinement D).bottom i).physical
  let G := physicalFamily D
  have hwholeO (q : WholeHalfHandleDomain S.smooth.calibrated.base.radius) :
      S.smooth.calibrated.map q∈interior (physicalTail F n) := by
    apply physicalTail_next_subset_interior F n
    exact bottom_range_subset_Aplus R (F.k (n+1))
      (fun k=>(G.Sb k).calibrated) (fun j=>(G.St j).calibrated) i ⟨q,rfl⟩
  exact Bottom.exists_controlled_whole_clock_trace S
    (bottomStageDerivativeSigns D i).1 (bottomStageDerivativeSigns D i).2
    (interior (physicalTail F n)) isOpen_interior hwholeO

end Poincare4D.ActualRelativeHandleTrace
