import ControlledFilledExhaustion
import ActualFilledEndComponents

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualControlledFilledExhaustion
open ProperCobordism OriginalCountableMorseDecomposition ProperEndExhaustion FilledCompactHull
open ActualImprovedCompactEndComponents

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)

/-- On the SAME original W, fill a cofinal subsequence of the original compact
exhaustion, retaining ALL FIVE original consecutive-stage controls. Every new
tail is nonempty; each of its actual components is an unchanged old component
with noncompact closure, meets BOTH literal physical ends, and contains BOTH
whole original deformation trajectories of a point beyond the next new stage.
The improved exhaustion is separate from R's original Morse sublevels. -/
theorem exists_original_controlled_filled_exhaustion :
    ∃ (k : ℕ→ℕ) (E' : CompactExhaustion (CappedCylinder (U:Set P))),
      k 0=0 ∧ StrictMono k ∧ (∀m : ℕ,∃n : ℕ,m<k n) ∧
      (∀n : ℕ,E' n=filledHull (R.exhaustion (k n))) ∧
      (∀n : ℕ,R.exhaustion n⊆E' n) ∧
      (∀n : ℕ,StepControl (bottom (U:Set P)) (top (U:Set P))
        R.bottom_deformation.toHomotopy.toContinuousMap
        R.top_deformation.toHomotopy.toContinuousMap (E' n) (E' (n+1))) ∧
      (∀n : ℕ,(E' n)ᶜ.Nonempty) ∧
      ∀ (n : ℕ) (x : CappedCylinder (U:Set P)),x∈(E' n)ᶜ→
        connectedComponentIn (E' n)ᶜ x=connectedComponentIn (R.exhaustion (k n))ᶜ x ∧
        ¬IsCompact (closure (connectedComponentIn (E' n)ᶜ x)) ∧
        (∃p : P,bottom (U:Set P) p∈connectedComponentIn (E' n)ᶜ x) ∧
        (∃q : U,top (U:Set P) q∈connectedComponentIn (E' n)ᶜ x) ∧
        ∃ y : CappedCylinder (U:Set P),
          y∈connectedComponentIn (E' n)ᶜ x ∧ y∉E' (n+1) ∧
          (∀t : unitInterval,R.bottom_deformation (t,y)∈connectedComponentIn (E' n)ᶜ x) ∧
          (∀t : unitInterval,R.top_deformation (t,y)∈connectedComponentIn (E' n)ᶜ x) := by
  let : LocallyConnectedSpace (CappedCylinder (U:Set P)) := actual_locallyConnectedSpace
  let : LocallyCompactSpace (CappedCylinder (U:Set P)) := actual_locallyCompactSpace
  let : ConnectedSpace (CappedCylinder (U:Set P)) := original_connectedSpace R
  obtain ⟨k,E',hk0,hkmono,hkcofinal,heq,hdom,hcontrol,hcomponents⟩ :=
    ControlledFilledExhaustion.exists_controlled_filled_exhaustion
      (bottom (U:Set P)) (top (U:Set P))
      R.bottom_deformation.toHomotopy.toContinuousMap
      R.top_deformation.toHomotopy.toContinuousMap R.exhaustion R.control
  refine ⟨k,E',hk0,hkmono,hkcofinal,heq,hdom,hcontrol,?_,?_⟩
  · intro n
    rw [heq n]
    exact original_filled_complement_nonempty R (R.exhaustion.isCompact (k n))
  · intro n x hx
    obtain ⟨he,hC⟩ := hcomponents n x hx
    have hends := original_noncompact_component_meets_both_ends R
      (E'.isCompact (n+1)) (hcontrol n) x hC
    have hpaths := original_noncompact_component_trajectories R
      (E'.isCompact (n+1)) (hcontrol n) x hC
    exact ⟨he,hC,hends.1,hends.2,hpaths⟩

end Poincare4D.ActualControlledFilledExhaustion
