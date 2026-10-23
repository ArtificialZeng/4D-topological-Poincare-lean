import TwoBlockCollapseMain
import TwoBlockCollapseRawType

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTwoBlockRelativeCollapse
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy
open ActualReembeddingContract ActualBlockPortRelativeCollapse CoreFramedTubeBridge

/-- Literal original input signature; all geometric producers are consumed. -/
theorem original_two_block_retract :
    ∀ (n m : ℕ) (sign : Fin n → Bool) (childSign : Fin m → Bool) (k : Fin n),
      Nonempty (StrongDeformationRetract (pairSpine sign childSign k)) :=
  actualTwoBlockRelativeCollapseTarget_holds

/-- The resulting actual homotopy respects every original `(z,w)` seam point
at every time. The shared seam is allowed to move during the second phase. -/
theorem original_whole_marked_seam (n m : ℕ) (sign : Fin n → Bool)
    (childSign : Fin m → Bool) (k : Fin n) :
    ∃ R : StrongDeformationRetract (pairSpine sign childSign k),
      ∀ (s : I) (z : Metric.sphere (0 : GlobalSelfPlumbing.Plane) (FiniteKinkPorts.outerRadius m))
        (w : GlobalPlumbingPushOff.NormalDisk),
        R.homotopy (s,adjunctionCell (FiniteCorrectedOuterMark.correctedMark childSign)
          (explicitAttachMap sign (fun _ => m) k)
          (FiniteCorrectedOuterMark.correctedMark childSign (z,w))) =
        R.homotopy (s,adjunctionLower (i := FiniteCorrectedOuterMark.correctedMark childSign)
          (explicitAttachMap sign (fun _ => m) k)
          (explicitAttachMap sign (fun _ => m) k (z,w))) := by
  obtain ⟨R⟩ := original_two_block_retract n m sign childSign k
  refine ⟨R,?_⟩
  intro s z w
  exact congrArg (fun q => R.homotopy (s,q)) (adjunction_coherence
    (FiniteCorrectedOuterMark.correctedMark childSign)
    (explicitAttachMap sign (fun _ => m) k) (z,w))

/-- A real nonempty-attachment resident; no zero-port vacuity. -/
theorem one_kink_resident : Nonempty (StrongDeformationRetract
    (pairSpine (fun _ : Fin 1 => true) (fun _ : Fin 1 => false) (0 : Fin 1))) :=
  original_two_block_retract 1 1 _ _ 0

#print axioms original_two_block_retract
#print axioms original_whole_marked_seam
#print axioms one_kink_resident
end Poincare4D.ActualTwoBlockRelativeCollapse
