import OriginalRegularTailPush
import InstantPushComponents
import ActualFilledEndComponents

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.ActualClosedTailComponentBridge
open ProperCobordism ActualRegularTailPush InstantPushComponents FilledCompactHull
  OriginalCountableMorseDecomposition ActualImprovedCompactEndComponents

section NativeTopology
variable {P : Type} [TopologicalSpace P] {U : Opens P}
  {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ}

/-- Actual native instant push identifies a CLOSED tail component with the
closure of an OPEN tail component. It does not assert the tails homeomorphic. -/
theorem closed_tail_component_eq_closure
    (hg : Continuous g) (D : InstantTailPush U g a b)
    (x : CappedCylinder (U:Set P)) (hx : a≤g x) :
    connectedComponentIn {z | a≤g z} x =
      closure (connectedComponentIn {z | a<g z} (D.deformation (1,⟨x,hx⟩)).val) :=
  component_eq_closure_of_instant_push {z | a≤g z} {z | a<g z}
    (isClosed_le continuous_const hg) (by
      intro z hz
      change a≤g z
      exact (show a<g z from hz).le)
    D.deformation D.zero D.positive x hx
end NativeTopology

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (n : ℕ)

/-- The open complement is literally the SAME original Morse tail. -/
theorem original_open_tail_eq_compl :
    {z : CappedCylinder (U:Set P) | R.inputs.level n<R.function z} =
      (R.exhaustion n)ᶜ := by
  rw [R.exhaustion_eq n]
  ext z
  simp only [mem_ofPred_eq,mem_compl_iff,not_le]

/-- A closed original tail component is compact iff its ACTUAL pushed
endpoint belongs to the already proved compact filled hull of SAME stage. -/
theorem original_closed_component_compact_iff_hull_endpoint
    (D : InstantTailPush U R.function (R.inputs.level n) (R.inputs.buffer n))
    (x : CappedCylinder (U:Set P)) (hx : R.inputs.level n≤R.function x) :
    IsCompact (connectedComponentIn {z | R.inputs.level n≤R.function z} x) ↔
      (D.deformation (1,⟨x,hx⟩)).val∈filledHull (R.exhaustion n) := by
  change IsCompact (connectedComponentIn {z | R.inputs.level n≤R.function z} x) ↔
    IsCompact (closure (connectedComponentIn (R.exhaustion n)ᶜ
      (D.deformation (1,⟨x,hx⟩)).val))
  rw [←original_open_tail_eq_compl R n]
  rw [closed_tail_component_eq_closure R.data.smooth.continuous D x hx]

/-- No instant push or correspondence is an extra input: the ORIGINAL R
produces the actual D and all closed/open component identities internally. -/
theorem exists_original_closed_tail_component_correspondence :
    ∃ D : InstantTailPush U R.function (R.inputs.level n) (R.inputs.buffer n),
      ∀ (x : CappedCylinder (U:Set P)) (hx : R.inputs.level n≤R.function x),
        connectedComponentIn {z | R.inputs.level n≤R.function z} x =
          closure (connectedComponentIn (R.exhaustion n)ᶜ
            (D.deformation (1,⟨x,hx⟩)).val) ∧
        (IsCompact (connectedComponentIn {z | R.inputs.level n≤R.function z} x) ↔
          (D.deformation (1,⟨x,hx⟩)).val∈filledHull (R.exhaustion n)) := by
  obtain ⟨D⟩ := original_regular_tail_push R n
  refine ⟨D,fun x hx=>⟨?_,original_closed_component_compact_iff_hull_endpoint R n D x hx⟩⟩
  rw [←original_open_tail_eq_compl R n]
  exact closed_tail_component_eq_closure R.data.smooth.continuous D x hx

/-- Every NONCOMPACT CLOSED original tail component contains actual points
of BOTH literal physical ends. The instant push, compactness correspondence,
filled-hull survival and end points are all derived in the SAME original W. -/
theorem original_noncompact_closed_tail_meets_both_ends
    (x : CappedCylinder (U:Set P)) (hx : R.inputs.level n≤R.function x)
    (hC : ¬IsCompact (connectedComponentIn {z | R.inputs.level n≤R.function z} x)) :
    (∃p : P,bottom (U:Set P) p∈connectedComponentIn {z | R.inputs.level n≤R.function z} x) ∧
    (∃q : U,top (U:Set P) q∈connectedComponentIn {z | R.inputs.level n≤R.function z} x) := by
  obtain ⟨D,hD⟩ := exists_original_closed_tail_component_correspondence R n
  let y := (D.deformation (1,⟨x,hx⟩)).val
  have hy : y∉filledHull (R.exhaustion n) := fun hy => hC ((hD x hx).2.mpr hy)
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ :=
    original_filled_component_meets_both_ends R (R.exhaustion.isCompact n) y hy
  have hcomp : connectedComponentIn (filledHull (R.exhaustion n))ᶜ y =
      connectedComponentIn (R.exhaustion n)ᶜ y := component_after_filling hy
  have hsub : connectedComponentIn (filledHull (R.exhaustion n))ᶜ y ⊆
      connectedComponentIn {z | R.inputs.level n≤R.function z} x := by
    intro z hz
    rw [hcomp] at hz
    rw [(hD x hx).1]
    exact subset_closure hz
  exact ⟨⟨p,hsub hp⟩,⟨q,hsub hq⟩⟩

end Poincare4D.ActualClosedTailComponentBridge
