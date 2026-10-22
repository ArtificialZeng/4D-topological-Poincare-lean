import ProtectedMixedTripleTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualProtectedMixedTripleExclusion
open ManifoldRelativeImmersion ActualLocalTripleExclusion FiniteNativePatchFamily
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualMixedTripleExclusion ActualMixedTripleFiniteCover ActualMixedTripleFiniteChoice
open ActualFiniteTripleExclusion ActualFiniteSelfTransversality
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

theorem mixed_bump_smooth {n : ℕ} {d : ℂ → X} {g : CellBoundary 3 → X} {U : Set ℂ}
    {center : Fin n → MixedTriple} (D : ∀ i, MixedTripleCoverData d g U (center i))
    (j : Fin (n*2)) : ContDiff ℝ ∞ (mixedPacketBumps D j) := by
  unfold mixedPacketBumps
  split_ifs
  · exact (D (packetIndex j)).smooth_left
  · exact (D (packetIndex j)).smooth_right

theorem mixed_bump_compact {n : ℕ} {d : ℂ → X} {g : CellBoundary 3 → X} {U : Set ℂ}
    {center : Fin n → MixedTriple} (D : ∀ i, MixedTripleCoverData d g U (center i))
    (j : Fin (n*2)) : HasCompactSupport (mixedPacketBumps D j) := by
  unfold mixedPacketBumps
  split_ifs
  · exact (D (packetIndex j)).compact_left
  · exact (D (packetIndex j)).compact_right

theorem mixed_bump_permitted {n : ℕ} {d : ℂ → X} {g : CellBoundary 3 → X} {U : Set ℂ}
    {center : Fin n → MixedTriple} (D : ∀ i, MixedTripleCoverData d g U (center i))
    (j : Fin (n*2)) : tsupport (mixedPacketBumps D j)⊆U := by
  unfold mixedPacketBumps
  split_ifs
  · exact (D (packetIndex j)).support_left_permitted
  · exact (D (packetIndex j)).support_right_permitted

theorem mixed_bump_buffer {n : ℕ} {d : ℂ → X} {g : CellBoundary 3 → X} {U : Set ℂ}
    {center : Fin n → MixedTriple} (D : ∀ i, MixedTripleCoverData d g U (center i))
    (j : Fin (n*2)) : tsupport (mixedPacketBumps D j)⊆mixedPacketBuffers D j := by
  unfold mixedPacketBumps
  split_ifs
  · exact (D (packetIndex j)).support_left_buffer
  · exact (D (packetIndex j)).support_right_buffer

theorem mixed_bump_norm_le_one {n : ℕ} {d : ℂ → X} {g : CellBoundary 3 → X} {U : Set ℂ}
    {center : Fin n → MixedTriple} (D : ∀ i, MixedTripleCoverData d g U (center i))
    (j : Fin (n*2)) (z : ℂ) : ‖mixedPacketBumps D j z‖≤1 := by
  unfold mixedPacketBumps
  split_ifs
  · exact (Real.norm_of_nonneg ((D (packetIndex j)).bounds z).1.1).trans_le
      ((D (packetIndex j)).bounds z).1.2
  · exact (Real.norm_of_nonneg ((D (packetIndex j)).bounds z).2.1).trans_le
      ((D (packetIndex j)).bounds z).2.2

/-- The actual selected master parameter has genuine compact support germs
and its radial relative homotopy in the same X. -/
theorem mixed_master_relative_replacement {n : ℕ} (d : ℂ → X)
    (g : CellBoundary 3 → X) (U : Set ℂ) (center : Fin n → MixedTriple)
    (D : ∀ i, MixedTripleCoverData d g U (center i)) (η : ℝ)
    (hjoint : ContMDiffOn (JointModel (n*2)) JFour ∞
      (uncurry (mixedMasterFamily D)) (ball 0 η ×ˢ univ))
    (v : Parameters (n*2)) (hv : ‖v‖<η) :
    RelativeReplacement d (mixedMasterFamily D v) U := by
  let K := ⋃ j,tsupport (mixedPacketBumps D j)
  have hK : IsCompact K := isCompact_iUnion (fun j=>(mixed_bump_compact D j).isCompact)
  have hKU : K⊆U := iUnion_subset (fun j=>mixed_bump_permitted D j)
  apply family_relative_replacement _ d η hjoint
    (fun z=>congrFun (ordered_zero (mixedPacketCharts D) (mixedPacketBumps D) d
      (List.finRange (n*2))) z) K U hK hKU ?_ v hv
  intro p z hz
  exact ordered_fixed (mixedPacketCharts D) (mixedPacketBumps D) d
    (List.finRange (n*2)) p z (fun j hj=>hz (mem_iUnion.mpr ⟨j,hj⟩))

#print axioms mixed_master_relative_replacement
end Poincare4D.ActualProtectedMixedTripleExclusion
