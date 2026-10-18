import Poincare4D.FlatCellBasis
import Poincare4D.TameAvoidance
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Sigma-compact flat-neighborhood avoidance with prescribed support

The support region contains the nowhere-dense set being moved; it need not
contain the obstacle or the closure of the moved set. Only compact pieces of
the obstacle inside the support region are used in the Baire construction.
Their compact-trace cell basis is derived from the collared flat-neighborhood
input, rather than imposed on the entire sigma-compact obstacle.
-/

noncomputable section

open Set Metric Topology

namespace Poincare4D.FlatAvoidance

open CellMoves HomeomorphismSpace AvoidanceBaire TameAvoidance

universe u

variable {X : Type u} [MetricSpace X]
variable {A B U : Set X}

/-- Intersecting a sigma-compact set with an open set in a metric space
preserves sigma-compactness. The proof decomposes the open set into closed sets
and intersects these with the original compact decomposition. -/
theorem isSigmaCompact_inter_open (hA : IsSigmaCompact A) (hU : IsOpen U) :
    IsSigmaCompact (A ∩ U) := by
  obtain ⟨C, hC, hCA⟩ := hA
  obtain ⟨V, hV, hVU⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
  have hcover : (⋃ n, (V n)ᶜ) = U := by
    rw [← compl_iInter, ← hVU, compl_compl]
  rw [← hCA, iUnion_inter]
  apply isSigmaCompact_iUnion
  intro i
  rw [← hcover, inter_iUnion]
  exact isSigmaCompact_iUnion_of_isCompact _ fun n =>
    (hC i).inter_right (hV n).isClosed_compl

variable [CompactSpace X]

/-- The Baire construction only needs to avoid the part of the obstacle lying
inside the open support region. Its compact pieces inherit the cell basis from
the actual flat cell neighborhoods of the original obstacle. -/
theorem dense_avoidance_closure_inter_support (hA : IsSigmaCompact A)
    (hflat : HasFlatCellNeighborhoods A) (hB : IsNowhereDense B) (hU : IsOpen U) :
    Dense (avoidanceSet U (closure B) (A ∩ U)) := by
  obtain ⟨C, hC, hCAU⟩ := isSigmaCompact_inter_open hA hU
  have hsub (n : ℕ) : C n ⊆ A ∩ U := hCAU ▸ subset_iUnion C n
  rw [← hCAU]
  exact dense_avoidance_iUnion_of_compact_basis C hC
    (fun n => hasClopenCellBasis_of_hasFlatCellNeighborhoods_of_isCompact
      hflat (hC n) ((hsub n).trans inter_subset_left))
    hU (fun n => (hsub n).trans inter_subset_right)
    isClosed_closure.isCompact hB.closure

/-- A map fixing the complement of `U` preserves `U`. Thus avoiding the obstacle
inside `U` suffices when the set being moved lies in `U`, even if its closure
meets the boundary of `U`. -/
theorem dense_avoidance_of_flat_sigmaCompact (hA : IsSigmaCompact A)
    (hflat : HasFlatCellNeighborhoods A) (hB : IsNowhereDense B)
    (hU : IsOpen U) (hBU : B ⊆ U) :
    Dense (avoidanceSet U B A) := by
  apply (dense_avoidance_closure_inter_support hA hflat hB hU).mono
  intro p hp
  apply disjoint_left.mpr
  rintro y ⟨b, hb, rfl⟩ hyA
  have hHU := mapsTo_region_of_fixing_complement (supportedToHomeomorph p) p.2
  exact disjoint_left.mp hp ⟨b, subset_closure hb, rfl⟩ ⟨hyA, hHU (hBU hb)⟩

/-- Sigma-compact flat-neighborhood avoidance with the support quantifier on
the moved set. No compactness of `B`, no local compactness of `A`, and no
containment of `A` or `closure B` in `U` is assumed. -/
theorem exists_small_avoidance_of_flat_sigmaCompact (hA : IsSigmaCompact A)
    (hflat : HasFlatCellNeighborhoods A) (hB : IsNowhereDense B)
    (hU : IsOpen U) (hBU : B ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X ≃ₜ X,
      (∀ x ∉ U, H x = x) ∧ Disjoint (H '' B) A ∧
      (∀ x, dist (H x) x < ε) ∧ (∀ x, dist (H.symm x) x < ε) := by
  exact exists_small_homeomorph_of_dense
    (dense_avoidance_of_flat_sigmaCompact hA hflat hB hU hBU) hε

/-- The same supported avoidance can be chosen close in both directions to any
prescribed homeomorphism already fixing the complement of `U`. -/
theorem exists_close_avoidance_of_flat_sigmaCompact (hA : IsSigmaCompact A)
    (hflat : HasFlatCellNeighborhoods A) (hB : IsNowhereDense B)
    (hU : IsOpen U) (hBU : B ⊆ U) (p : SupportedInversePair U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X ≃ₜ X,
      (∀ x ∉ U, H x = x) ∧ Disjoint (H '' B) A ∧
      (∀ x, dist (H x) (supportedToHomeomorph p x) < ε) ∧
      (∀ x, dist (H.symm x) ((supportedToHomeomorph p).symm x) < ε) := by
  exact exists_homeomorph_close_of_dense
    (dense_avoidance_of_flat_sigmaCompact hA hflat hB hU hBU) p hε

end Poincare4D.FlatAvoidance
