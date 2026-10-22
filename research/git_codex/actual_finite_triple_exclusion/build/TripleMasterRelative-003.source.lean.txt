import TripleMasterAlgebra
import MasterRelativeReplacement

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteTripleExclusion
open ManifoldRelativeImmersion ActualLocalTripleExclusion FiniteNativePatchFamily
open ActualFiniteSelfTransversality CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

theorem packetBumps_compact {n : ℕ} {d : ℂ → X} {U : Set ℂ}
    {center : Fin n → Triple} (D : ∀ i,TripleCoverData d U (center i))
    (j : Fin (n*2)) : HasCompactSupport (packetBumps D j) := by
  unfold packetBumps
  split_ifs
  · exact (D (packetIndex j)).compact_left
  · exact (D (packetIndex j)).compact_right

theorem packetBumps_permitted {n : ℕ} {d : ℂ → X} {U : Set ℂ}
    {center : Fin n → Triple} (D : ∀ i,TripleCoverData d U (center i))
    (j : Fin (n*2)) : tsupport (packetBumps D j) ⊆ U := by
  unfold packetBumps
  split_ifs
  · exact (D (packetIndex j)).support_left_permitted
  · exact (D (packetIndex j)).support_right_permitted

/-- The actual final master parameter has compact support germs and a
radial relative homotopy, all in the SAME original target manifold. -/
theorem triple_master_relative_replacement {n : ℕ} (d : ℂ → X) (U : Set ℂ)
    (center : Fin n → Triple) (D : ∀ i,TripleCoverData d U (center i))
    (η : ℝ)
    (hjoint : ContMDiffOn (JointModel (n*2)) JFour ∞
      (uncurry (masterFamily (packetCharts D) (packetBumps D) d)) (ball 0 η ×ˢ univ))
    (v : Parameters (n*2)) (hv : ‖v‖<η) :
    RelativeReplacement d (masterFamily (packetCharts D) (packetBumps D) d v) U := by
  let C := ⋃ j,tsupport (packetBumps D j)
  have hC : IsCompact C := isCompact_iUnion (fun j => (packetBumps_compact D j).isCompact)
  have hCU : C⊆U := iUnion_subset (fun j=>packetBumps_permitted D j)
  apply family_relative_replacement _ d η hjoint
    (fun z=>congrFun (ordered_zero (packetCharts D) (packetBumps D) d (List.finRange (n*2))) z)
    C U hC hCU ?_ v hv
  intro p z hz
  exact ordered_fixed (packetCharts D) (packetBumps D) d (List.finRange (n*2)) p z
    (fun j hj=>hz (mem_iUnion.mpr ⟨j,hj⟩))

end Poincare4D.ActualFiniteTripleExclusion
