import Submission.P4D.Port436
import Submission.P4D.IntervalCoordinateMaps

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Consume the point comparison in the original regular/formal germ
quotients, retaining the entire given homotopy on its original interval. -/
noncomputable section
set_option autoImplicit false
open Set CategoryTheory
open scoped Simplicial ContinuousMap
open LashofRegularGermSSet (Parameter)
open LashofFormalSpatialGerms
namespace LashofPointRelativeRepresentatives

variable {E M Q : Type} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace E M] [ChartedSpace E Q]
  {D K : Set M}

theorem exists_interval_germ_comparison (hDK : D ⊆ K)
    (comparison : LashofRelativeComparisonIsoTransport.StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Q) hDK)
      (LashofFormalGermSSet.restriction (E := E) (Q := Q) hDK)
      (LashofFormalGermSSet.differential (E := E) M Q K)
      (LashofFormalGermSSet.differential (E := E) M Q D))
    (fOld : LashofRegularGerms.Germ (Parameter ⦋0⦌) M Q D)
    (φ : FormalGerm (E := E) (Parameter ⦋0⦌) M Q K)
    (hOld : FormalGerm (E := E) unitInterval M Q D)
    (h₀ : reparam hOld (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval)) =
      regularDifferential (E := E) fOld)
    (h₁ : reparam hOld (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval)) =
      restrict hDK φ) :
    ∃ (f : LashofRegularGerms.Germ (Parameter ⦋0⦌) M Q K)
      (H : FormalGerm (E := E) unitInterval M Q K),
      LashofLocalGermRestriction.restrict hDK f = fOld ∧
      reparam H (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval)) =
        regularDifferential (E := E) f ∧
      reparam H (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval)) = φ ∧
      restrict hDK H = hOld := by
  let edge := reparam hOld intervalCoordinate
  have hstart : (LashofFormalGermSSet.formal (E := E) M Q D).δ 1 edge =
      (LashofFormalGermSSet.differential (E := E) M Q D).app _ fOld := by
    change reparam (reparam hOld intervalCoordinate)
      (LashofRegularGermSSet.parameterMap (SimplexCategory.δ (1 : Fin 2))) = _
    rw [reparam_comp,intervalCoordinate_start,h₀]
    rfl
  have hend : (LashofFormalGermSSet.formal (E := E) M Q D).δ 0 edge =
      (LashofFormalGermSSet.restriction (E := E) (Q := Q) hDK).app _ φ := by
    change reparam (reparam hOld intervalCoordinate)
      (LashofRegularGermSSet.parameterMap (SimplexCategory.δ (0 : Fin 2))) = _
    rw [reparam_comp,intervalCoordinate_end,h₁]
    rfl
  obtain ⟨f,H,hf,hH₀,hH₁,hH⟩ := exists_point_edge_comparison
    (LashofRegularGermSSet.restriction (Q := Q) hDK)
    (LashofFormalGermSSet.restriction (E := E) (Q := Q) hDK)
    (LashofFormalGermSSet.differential (E := E) M Q K)
    (LashofFormalGermSSet.differential (E := E) M Q D)
    comparison fOld φ edge hstart hend
  change LashofRegularGerms.Germ (Parameter ⦋0⦌) M Q K at f
  change FormalGerm (E := E) (Parameter ⦋1⦌) M Q K at H
  change restrict hDK H = edge at hH
  refine ⟨f,reparam H intervalSimplex,hf,?_,?_,?_⟩
  · rw [reparam_comp,intervalSimplex_start]
    exact hH₀
  · rw [reparam_comp,intervalSimplex_end]
    exact hH₁
  · rw [restrict_reparam]
    rw [hH]
    exact (reparam_comp hOld intervalCoordinate intervalSimplex).trans
      ((congrArg (reparam hOld) intervalCoordinate_intervalSimplex).trans (reparam_id hOld))

#print axioms exists_interval_germ_comparison
end LashofPointRelativeRepresentatives
