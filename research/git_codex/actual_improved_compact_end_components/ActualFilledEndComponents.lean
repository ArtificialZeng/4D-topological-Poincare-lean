import OriginalCompactEndControl

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualImprovedCompactEndComponents
open ProperCobordism OriginalCountableMorseDecomposition ProperEndExhaustion FilledCompactHull

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)
include R

/-- Root's compact-hole theorem applies to the literal original W, using its
actual native local topology. No new atlas or boundaryless assumption is an input. -/
theorem original_filledHull_isCompact {K : Set (CappedCylinder (U:Set P))}
    (hK : IsCompact K) : IsCompact (filledHull K) := by
  let : LocallyConnectedSpace (CappedCylinder (U:Set P)) := actual_locallyConnectedSpace
  let : LocallyCompactSpace (CappedCylinder (U:Set P)) := actual_locallyCompactSpace
  let : ConnectedSpace (CappedCylinder (U:Set P)) := original_connectedSpace R
  exact isCompact_filledHull hK

/-- A genuine compact controlling set for the cleaned compactum, with all FIVE
original control clauses. The original Morse exhaustion and R remain unchanged. -/
theorem original_filledHull_control {K : Set (CappedCylinder (U:Set P))}
    (hK : IsCompact K) :
    ∃ L : Set (CappedCylinder (U:Set P)), IsCompact L ∧ filledHull K⊆interior L ∧
      StepControl (bottom (U:Set P)) (top (U:Set P))
        R.bottom_deformation.toHomotopy.toContinuousMap
        R.top_deformation.toHomotopy.toContinuousMap (filledHull K) L :=
  original_compact_control R (original_filledHull_isCompact R hK)

/-- For any honest compact controlling set, root's exact surviving-component
theorem supplies nonprecompactness; no trajectory or component witness is assumed. -/
theorem original_filled_component_trajectories_of_control
    {K L : Set (CappedCylinder (U:Set P))} (hL : IsCompact L)
    (hcontrol : StepControl (bottom (U:Set P)) (top (U:Set P))
      R.bottom_deformation.toHomotopy.toContinuousMap
      R.top_deformation.toHomotopy.toContinuousMap (filledHull K) L)
    (x : CappedCylinder (U:Set P)) (hx : x∈(filledHull K)ᶜ) :
    ∃ y : CappedCylinder (U:Set P),
      y∈connectedComponentIn (filledHull K)ᶜ x ∧ y∉L ∧
      (∀t : unitInterval,R.bottom_deformation (t,y)∈connectedComponentIn (filledHull K)ᶜ x) ∧
      (∀t : unitInterval,R.top_deformation (t,y)∈connectedComponentIn (filledHull K)ᶜ x) :=
  original_noncompact_component_trajectories R hL hcontrol x
    (component_after_filling_noncompact hx)

theorem original_filled_component_meets_both_ends_of_control
    {K L : Set (CappedCylinder (U:Set P))} (hL : IsCompact L)
    (hcontrol : StepControl (bottom (U:Set P)) (top (U:Set P))
      R.bottom_deformation.toHomotopy.toContinuousMap
      R.top_deformation.toHomotopy.toContinuousMap (filledHull K) L)
    (x : CappedCylinder (U:Set P)) (hx : x∈(filledHull K)ᶜ) :
    (∃p : P,bottom (U:Set P) p∈connectedComponentIn (filledHull K)ᶜ x) ∧
    (∃q : U,top (U:Set P) q∈connectedComponentIn (filledHull K)ᶜ x) :=
  original_noncompact_component_meets_both_ends R hL hcontrol x
    (component_after_filling_noncompact hx)

/-- For EVERY original compact K and every surviving component, construct a
compact controlling L and an escaping y with BOTH whole original trajectories
in that same component. There is no new-control or nonprecompactness premise. -/
theorem original_filled_component_trajectories
    {K : Set (CappedCylinder (U:Set P))} (hK : IsCompact K)
    (x : CappedCylinder (U:Set P)) (hx : x∈(filledHull K)ᶜ) :
    ∃ L : Set (CappedCylinder (U:Set P)), IsCompact L ∧ filledHull K⊆interior L ∧
      StepControl (bottom (U:Set P)) (top (U:Set P))
        R.bottom_deformation.toHomotopy.toContinuousMap
        R.top_deformation.toHomotopy.toContinuousMap (filledHull K) L ∧
      ∃ y : CappedCylinder (U:Set P),
        y∈connectedComponentIn (filledHull K)ᶜ x ∧ y∉L ∧
        (∀t : unitInterval,R.bottom_deformation (t,y)∈connectedComponentIn (filledHull K)ᶜ x) ∧
        (∀t : unitInterval,R.top_deformation (t,y)∈connectedComponentIn (filledHull K)ᶜ x) := by
  obtain ⟨L,hL,hKL,hcontrol⟩ := original_filledHull_control R hK
  exact ⟨L,hL,hKL,hcontrol,original_filled_component_trajectories_of_control R hL hcontrol x hx⟩

/-- Every surviving actual open-complement component meets BOTH literal
physical ends. Only compactness of K and the SAME OriginalRealization are inputs. -/
theorem original_filled_component_meets_both_ends
    {K : Set (CappedCylinder (U:Set P))} (hK : IsCompact K)
    (x : CappedCylinder (U:Set P)) (hx : x∈(filledHull K)ᶜ) :
    (∃p : P,bottom (U:Set P) p∈connectedComponentIn (filledHull K)ᶜ x) ∧
    (∃q : U,top (U:Set P) q∈connectedComponentIn (filledHull K)ᶜ x) := by
  obtain ⟨L,hL,_,hcontrol⟩ := original_filledHull_control R hK
  exact original_filled_component_meets_both_ends_of_control R hL hcontrol x hx

/-- The cleaned actual tail is nonempty, rather than merely satisfying an
empty universal conclusion: a compact hull cannot exhaust the actual W. -/
theorem original_filled_complement_nonempty {K : Set (CappedCylinder (U:Set P))}
    (hK : IsCompact K) : (filledHull K)ᶜ.Nonempty := by
  classical
  by_contra h
  apply original_noncompact_univ R
  apply (original_filledHull_isCompact R hK).of_isClosed_subset isClosed_univ
  intro x _
  by_contra hx
  exact h ⟨x,hx⟩

/-- Exact actual-W compact-end cleanup: a larger compactum, a nonempty surviving
tail, unchanged surviving components with noncompact closure, and actual points
of BOTH original physical ends in every such component. This is not a collar,
component-injectivity, handle-exchange, or level simple-connectivity theorem. -/
theorem original_compact_end_cleanup {K : Set (CappedCylinder (U:Set P))}
    (hK : IsCompact K) :
    IsCompact (filledHull K) ∧ K⊆filledHull K ∧ (filledHull K)ᶜ.Nonempty ∧
      ∀x∈(filledHull K)ᶜ,
        connectedComponentIn (filledHull K)ᶜ x=connectedComponentIn Kᶜ x ∧
        ¬IsCompact (closure (connectedComponentIn (filledHull K)ᶜ x)) ∧
        (∃p : P,bottom (U:Set P) p∈connectedComponentIn (filledHull K)ᶜ x) ∧
        (∃q : U,top (U:Set P) q∈connectedComponentIn (filledHull K)ᶜ x) := by
  refine ⟨original_filledHull_isCompact R hK,subset_filledHull K,
    original_filled_complement_nonempty R hK,?_⟩
  intro x hx
  exact ⟨component_after_filling hx,component_after_filling_noncompact hx,
    original_filled_component_meets_both_ends R hK x hx⟩

end Poincare4D.ActualImprovedCompactEndComponents
