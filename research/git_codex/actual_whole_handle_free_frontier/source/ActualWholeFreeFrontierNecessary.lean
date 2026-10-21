import WholeFreeFrontierEscape

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualWholeHandleFreeFrontier
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  OriginalFinitePi0Augmentation OriginalFiniteProperCollapse ActualPhysicalStageRefinement
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles ActualStrictPhysicalTails
  ActualWholeHalfhandleTailAdjunction ActualNativeHalfhandlePhysicalFaces
  ActualWholeCalibratedHalfhandle ActualStrictHalfhandleInterior

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- The exact original selected bottom whole image can meet the new tail's
frontier only on its normal-cube boundary or roof. All signs are supplied
by the original stage; the physical zero face is not included gratuitously. -/
theorem original_bottom_frontier_normal_or_roof (F : CofinalFamily R) (n : ℕ)
    (i : BottomIndex (F.stage (n+1)))
    (q : WholeHalfHandleDomain ((physicalFamily (F.stage (n+1))).Sb i).calibrated.base.radius)
    (hf : ((physicalFamily (F.stage (n+1))).Sb i).calibrated.map q∈
      frontier (physicalTail F (n+1))) :
    ‖(q.1.2:Fin 3→ℝ)‖=((physicalFamily (F.stage (n+1))).Sb i).calibrated.base.radius ∨
      (q.2:ℝ)=1 :=
  bottom_frontier_normal_or_roof R (physicalFamily (F.stage (n+1))) i
    (bottomStageDerivativeSigns (F.stage (n+1)) i).1
    (bottomStageDerivativeSigns (F.stage (n+1)) i).2 q hf

/-- The same literal original-family alternative at the genuinely U-valued top. -/
theorem original_top_frontier_normal_or_roof (F : CofinalFamily R) (n : ℕ)
    (j : TopIndex (F.stage (n+1)))
    (q : WholeHalfHandleDomain ((physicalFamily (F.stage (n+1))).St j).calibrated.base.radius)
    (hf : ((physicalFamily (F.stage (n+1))).St j).calibrated.map q∈
      frontier (physicalTail F (n+1))) :
    ‖(q.1.2:Fin 3→ℝ)‖=((physicalFamily (F.stage (n+1))).St j).calibrated.base.radius ∨
      (q.2:ℝ)=1 :=
  top_frontier_normal_or_roof R (physicalFamily (F.stage (n+1))) j
    (topStageDerivativeSigns (F.stage (n+1)) j).1
    (topStageDerivativeSigns (F.stage (n+1)) j).2 q hf

end Poincare4D.ActualWholeHandleFreeFrontier
