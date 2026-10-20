import OriginalRetainedFrontierFinite
import ActualFilledRegularTailIdentity
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.OriginalActualFrontierFinite

open ProperCobordism OriginalCountableMorseDecomposition CountableMorseSupplier
  ActualClosedTailCompactRegion ActualClosedCompactComponentDeletion
  ActualRegularMiddleLevelBoundary Poincare4D.OriginalRetainedFrontierFinite

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {U : Opens P} (R : OriginalRealization U) (n : ℕ)

/-- The retained finite-level carrier is exactly the literal ambient frontier of
the retained set. The forward map is the ambient value; the inverse uses the two
conjuncts of the same root identity. -/
def original_frontier_homeomorph :
    {q : FullLevel U R.function (R.inputs.level n) // q.val ∈ retainedSet R n} ≃ₜ
      frontier (retainedSet R n) where
  toFun q :=
    ⟨q.val.val, by
      rw [Poincare4D.ActualFilledRegularTailIdentity.original_retained_frontier_eq_level_inter R n]
      exact ⟨q.property, q.val.property⟩⟩
  invFun z :=
    ⟨⟨z.val, by
        have h : z.val ∈ retainedSet R n ∩
            {x | R.function x = R.inputs.level n} :=
          (Set.ext_iff.mp
            (Poincare4D.ActualFilledRegularTailIdentity.original_retained_frontier_eq_level_inter R n)
            z.val).mp z.property
        exact h.2⟩, by
        have h : z.val ∈ retainedSet R n ∩
            {x | R.function x = R.inputs.level n} :=
          (Set.ext_iff.mp
            (Poincare4D.ActualFilledRegularTailIdentity.original_retained_frontier_eq_level_inter R n)
            z.val).mp z.property
        exact h.1⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv z := by
    apply Subtype.ext
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.subtype_mk _

/-- Point formula for the transport homeomorphism: the forward value is the
literal ambient value of the retained finite-level point. -/
@[simp] theorem original_frontier_homeomorph_apply
    (q : {q : FullLevel U R.function (R.inputs.level n) // q.val ∈ retainedSet R n}) :
    (original_frontier_homeomorph R n q).val = q.val.val := rfl

/-- The literal ambient frontier is compact, transported from the proved compact
retained finite-level carrier. -/
theorem original_actual_frontier_compact :
    CompactSpace (frontier (retainedSet R n)) := by
  haveI : CompactSpace {q : FullLevel U R.function (R.inputs.level n) //
      q.val ∈ retainedSet R n} := original_retained_frontier_compact R n
  exact (original_frontier_homeomorph R n).compactSpace

/-- The literal ambient frontier is locally connected, transported from the
proved locally connected retained finite-level carrier. -/
theorem original_actual_frontier_locallyConnected :
    LocallyConnectedSpace (frontier (retainedSet R n)) := by
  haveI : LocallyConnectedSpace {q : FullLevel U R.function (R.inputs.level n) //
      q.val ∈ retainedSet R n} := original_retained_frontier_locallyConnected R n
  exact (original_frontier_homeomorph R n).symm.locallyConnectedSpace

/-- Finiteness of connected components of the literal ambient frontier, using
the existing Mathlib compact locally connected instance on the transported
target. -/
theorem original_actual_frontier_finite_components :
    Finite (ConnectedComponents (frontier (retainedSet R n))) := by
  haveI : CompactSpace (frontier (retainedSet R n)) :=
    original_actual_frontier_compact R n
  haveI : LocallyConnectedSpace (frontier (retainedSet R n)) :=
    original_actual_frontier_locallyConnected R n
  infer_instance

end Poincare4D.OriginalActualFrontierFinite
