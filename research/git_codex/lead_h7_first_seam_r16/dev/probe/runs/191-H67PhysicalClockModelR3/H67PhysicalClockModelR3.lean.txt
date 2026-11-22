import H67PhysicalTrajectoryR3
import H67AssemblyModelR3

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H67.R3.Model

open Section10Skeleton Section10H6 H7S H7S.R3.Model
open H7S.Model (modelU half)

theorem model_physicalStops : physicalStops system = modelStops := by
  funext i
  apply ContinuousMap.ext
  intro y
  have ht := congrArg Prod.snd (line_read i y 1)
  change ((system.product i).e.symm (y,1)).val.val.2 =
    affineTime (modelStart i) (modelStop i) 1 at ht
  rw [affineTime_one] at ht
  exact ht

theorem modelTopRead : TopClockReadLeaf system := by
  intro i x hx ht
  let z : (system.Z i).carrier := ⟨x,hx⟩
  let t := ((system.product i).e z).2
  have h := (modelReads i z).2.trans ht
  refine ((system.product i).upper z).mpr ?_
  change t = 1
  apply Subtype.ext
  change (t : ℝ) = 1
  have h' := congrArg Subtype.val h
  change (1 - (t : ℝ)) * (modelStart i : ℝ) + (t : ℝ) * (modelStop i : ℝ) = 1 at h'
  have hh : (half : ℝ) = 1 / 2 := rfl
  by_cases hi : i % 2 = 0
  · simp only [modelStart, modelStop, ite_eq_left hi, Set.Icc.coe_zero, hh] at h'
    linarith [t.property.2]
  · simp only [modelStart, modelStop, ite_eq_right hi, Set.Icc.coe_one, hh] at h'
    linarith

theorem modelPhysicalExits : EvenNonTopHasExit system := by
  intro i _ x hu ht
  let z : (system.Z i).carrier := ⟨x,(system.Z i).upper_in hu⟩
  let y := ((system.product i).e z).1
  have h₁ : ((system.product i).e z).2 = 1 := ((system.product i).upper z).mp hu
  have hex : ((system.product i).e.symm (y,1)).val = x := by
    change ((system.product i).e.symm (y,1)).val = z.val
    rw [← h₁]
    exact congrArg Subtype.val ((system.product i).e.symm_apply_apply z)
  have hs : modelStops i y ≠ 1 := by
    rw [← model_physicalStops]
    change ((system.product i).e.symm (y,1)).val.val.2 ≠ 1
    simpa only [hex] using ht
  simpa only [hex] using modelRemainder.forward i y
    (lt_of_le_of_ne (modelStops i y).property.2 hs)

private theorem modelSides_at (stop : Stops system) (e : stop = modelStops)
    (agree : EvenSideEndpointAgreement system stop) :
    NormalizedSideAgreement system
      (RootedSeamReads rawSystem modelIncidence stop modelBottomRead modelSources agree).mark
      (finalStops _ stop) := by
  subst stop
  exact modelRootedGeometry.sides

private theorem modelUnique_at (stop : Stops system) (e : stop = modelStops)
    (agree : EvenSideEndpointAgreement system stop) :
    RemainingMarkCollisions system
      (RootedSeamReads rawSystem modelIncidence stop modelBottomRead modelSources agree).mark
      (finalStops _ stop) := by
  subst stop
  exact modelRootedGeometry.unique

theorem modelPhysicalGeometry : PhysicalTrajectoryGeometry rawSystem modelIncidence where
  bottomRead := modelBottomRead
  topRead := modelTopRead
  roots := modelSources
  evenRoot := modelRootedGeometry.evenRoot
  bases := by
    intro i i' x hi
    rw [flow_side_empty] at hi
    exact hi.elim
  continuation := modelPhysicalExits
  sides := modelSides_at (physicalStops system) model_physicalStops _
  unique := modelUnique_at (physicalStops system) model_physicalStops _

theorem model_seamPasting_physical : H7S.R3.SeamPastingLeaf rawSystem modelIncidence :=
  seamPasting_of_physical modelPhysicalGeometry

end Poincare4D.H67.R3.Model
