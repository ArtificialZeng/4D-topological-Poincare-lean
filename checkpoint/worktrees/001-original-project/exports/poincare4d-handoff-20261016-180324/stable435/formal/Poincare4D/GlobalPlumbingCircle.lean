import Poincare4D.GlobalPlumbingRetraction
import Poincare4D.GlobalPlumbingCoreCircle

/-!
The actual compact global plumbing quotient has the homotopy type of its
actual double-point connector circle. This uses the proved geometric global
deformation, the proved actual disk fibers, and the constructed convex-source
circle retraction. It assumes no manifold or framed-handle recognition.
-/

noncomputable section

namespace Poincare4D.GlobalPlumbingCircle

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingCoreCircle

def coreInclusion (negative : Bool) : C(CoreImage negative, Space negative) :=
  (ContinuousMap.id (Space negative)).restrict (range (GlobalPlumbingCore.core negative))

def markedCircle (negative : Bool) : C(loopCircle, Space negative) :=
  (coreInclusion negative).comp (circleLoop negative)

theorem markedCircle_isClosedEmbedding (negative : Bool) :
    IsClosedEmbedding (markedCircle negative) :=
  (GlobalPlumbingCore.isCompact_core_image negative).isClosed.isClosedEmbedding_subtypeVal.comp
    (circleLoop_isClosedEmbedding negative)

/-- This is a conclusion about the constructed four-coordinate quotient,
not a field specifying its homotopy type. -/
def homotopyEquivCircle (negative : Bool) : Space negative ≃ₕ loopCircle :=
  (GlobalPlumbingRetraction.homotopyEquivActualCore negative).trans
    (GlobalPlumbingCoreCircle.homotopyEquivCircle negative)

theorem homotopyEquivCircle_symm_apply (negative : Bool) (z : loopCircle) :
    (homotopyEquivCircle negative).symm z = markedCircle negative z := rfl

/-- Filling the actual embedded connector circle kills a map of the entire
actual compact plumbing space. No group-generation assertion is an input. -/
theorem nullhomotopic_of_markedCircle_comp {Y : Type*} [TopologicalSpace Y]
    (negative : Bool) (F : C(Space negative, Y))
    (h : (F.comp (markedCircle negative)).Nullhomotopic) : F.Nullhomotopic := by
  let R := GlobalPlumbingRetraction.strongDeformationRetractActualCore negative
  let j := coreInclusion negative
  have hc : (F.comp j).Nullhomotopic :=
    (pinchData negative).nullhomotopic_of_circle_comp (F.comp j) h
  obtain ⟨y, hy⟩ := hc.comp_left R.retraction
  refine ⟨y, ?_⟩
  have hF := (ContinuousMap.Homotopic.refl F).comp
    (show (ContinuousMap.id (Space negative)).Homotopic (j.comp R.retraction) from
      ⟨R.homotopy.toHomotopy⟩)
  have hid : F.comp (ContinuousMap.id (Space negative)) = F := by ext; rfl
  rw [hid] at hF
  exact hF.trans (by simpa only [ContinuousMap.comp_assoc] using hy)

end Poincare4D.GlobalPlumbingCircle
