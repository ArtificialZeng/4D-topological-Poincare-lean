import H67LiveAssemblyR3
import H67PastingModelR3

/-! Non-vacuity of the narrowed trajectory input, on the three certified
products from the existing component test. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H67.R3.Model

open Section10Skeleton Section10H6 H7S
open H7S.Model (modelU zero_half half_one)
open H7S.R3.Model
open H67.R3

theorem modelEvenAgreement : EvenSideEndpointAgreement system modelStops := by
  intro i i' x hi
  rw [flow_side_empty] at hi
  exact hi.elim

def modelRootedGeometry : RootedTrajectoryGeometry rawSystem modelIncidence where
  stop := modelStops
  bottomRead := modelBottomRead
  roots := modelSources
  agreement := modelEvenAgreement
  evenRoot := by
    intro i hi x hx
    exact (mem_physicalBottom_iff x).mpr (by simpa [modelStart, hi] using lower_time i ⟨x,hx⟩)
  positive := by
    intro i hi y
    simpa [modelStops, modelStop, hi] using zero_half
  incomingBeforeOne := by
    intro i j _ y
    simpa [modelStops, modelStop, i.property] using half_one
  exits := fun i _ y h => modelRemainder.forward i y h
  sides := by
    have hm := bottomPasting_marks
      (RootedSeamReads rawSystem modelIncidence modelStops modelBottomRead modelSources modelEvenAgreement)
    rw [hm, bottomPasting_stops]
    exact modelRemainder.side_agree
  unique := by
    have hm := bottomPasting_marks
      (RootedSeamReads rawSystem modelIncidence modelStops modelBottomRead modelSources modelEvenAgreement)
    rw [hm, bottomPasting_stops]
    exact fun i j x y _ h => modelRemainder.unique i j x y h

theorem model_seamPasting_exact : H7S.R3.SeamPastingLeaf rawSystem modelIncidence :=
  seamPastingLeaf_of_rootedGeometry modelRootedGeometry

end Poincare4D.H67.R3.Model
