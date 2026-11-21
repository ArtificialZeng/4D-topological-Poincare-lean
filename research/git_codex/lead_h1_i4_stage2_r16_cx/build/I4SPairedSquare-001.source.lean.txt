import I4CStatementsR23

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The controlled output of relative π₁ for a frontier loop is a square
with one frontier edge, the opposite edge on the physical side, and its
other two edges fixed at the chosen corner point. -/
theorem frontier_loop_has_band_relative_square {X B₁ B₂ : Set (W U)} {s : Side}
    (hX : IsClosed X) (hF : frontier X ⊆ B₁) (hPi : BandRelPi1From s B₁ B₂ X)
    (x : frontier X) (hx : x.val ∈ sideSet U s) (γ : Path x x) :
    ∃ H : C(unitInterval × unitInterval,X),
      (∀ z, (H z).val ∈ B₂) ∧ (∀ t, (H (0,t)).val = (γ t).val) ∧
      (∀ t, (H (1,t)).val ∈ sideSet U s) ∧
      (∀ t, (H (t,0)).val = x.val) ∧ (∀ t, (H (t,1)).val = x.val) := by
  let F : C(frontier X,(X ∩ B₁ : Set (W U))) :=
    ⟨fun w => ⟨w.val,hX.frontier_subset w.property,hF w.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let p : (X ∩ B₁ ∩ sideSet U s : Set (W U)) := ⟨x.val,(F x).property,hx⟩
  let γ' := γ.map F.continuous
  obtain ⟨_,δ,⟨H⟩⟩ := hPi.2 p p γ'
  let i : C((X ∩ B₂ : Set (W U)),X) :=
    ⟨fun w => ⟨w.val,w.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨i.comp H.toContinuousMap,(fun z => (H z).property.2),?_,?_,?_,?_⟩
  · intro t
    change (H (0,t)).val = (γ t).val
    rw [H.apply_zero]
    rfl
  · intro t
    change (H (1,t)).val ∈ sideSet U s
    rw [H.apply_one]
    exact (δ t).property.2
  · intro t
    have h := H.source t
    exact congrArg Subtype.val h
  · intro t
    have h := H.target t
    exact congrArg Subtype.val h

end Poincare4D.H1.Handle.I4S
