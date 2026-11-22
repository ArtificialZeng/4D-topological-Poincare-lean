import B2CReversedOrderingR3b
import B2CPreparedZeroOneR3b
import B2COrderedBandedTradeR3b

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U} {D : BoundaryData Z}


/-- The remaining reflected local moves on the same collar. The forward
ordering theorem transports to this collar and the reflection is explicit. -/
def B2CReversedLowSuppliesR3b (A : AdmissibleInputR3 D) : Prop :=
  B2CPreparedZeroOneCrossingSupplyR3b (reverseInputR3b A) ∧
  B2COrderedBandedTradeSupplyR3b (reverseInputR3b A)

variable [T2Space P]

/-- High elimination uses the actual reversed collar without losing the
band. The reversed low producers retain their exact count guarantees. -/
theorem b2s8R3b_of_reversed_low_supplies {A : AdmissibleInputR3 D}
    (low : B2CReversedLowSuppliesR3b A) : B2S8R3b A := by
  refine ⟨⟨reversedTriad Z,reversedBoundaryData D,reverseInputR3b A,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  intro h2forward _ h4 h5 _ _ hπ S hS
  let R : AdmissibleState (reverseInputR3b A) :=
    reversedAdmissibleStateR3 (A := A.toPredecessor) S
  have h2 := b2s2R3b_reversed h2forward
  have h3 := b2s3R3b_of_prepared_zero_one_crossings low.1
  have h6 := b2s6R3b_of_ordered_banded_trade low.2
  have hπ' := pi1Data_reversedTriad hπ
  have cancel := b2s7R3b_holds (reverseInputR3b A)
  have hRhi : Allowed R.val {k | k ≤ 3} := allowed_reversedMorseState_le_three S.val hS
  obtain ⟨B,hRB,hBord,hBcrit,hBidx⟩ := h2 R
  obtain ⟨C,hBC,hClo,hCc⟩ := h3 cancel hπ' B hBord
  obtain ⟨E,hCE,hEord,hEcrit,hEidx⟩ := h2 C
  have hElo := allowed_of_reorder hEcrit hEidx hClo
  obtain ⟨T,hET,hTlo,_,hTc⟩ := h6 h4 h5 cancel hπ' E hEord hElo
  have hz (k : ℕ) (hk : k = 4 ∨ k = 5) : countIndex T.val k = 0 := by
    calc
      countIndex T.val k = countIndex E.val k := hTc k (by omega) (by omega) (by omega)
      _ = countIndex C.val k := b2c_countIndex_reordered hEcrit hEidx k
      _ = countIndex B.val k := hCc k (by omega)
      _ = countIndex R.val k := b2c_countIndex_reordered hBcrit hBidx k
      _ = 0 := (b2c_countIndex_zero_iff R.val k).mpr (fun x hx he => by
        have hle : Index R.val x ≤ 3 := hRhi x hx
        omega)
  have hRT : Changes R.val T.val :=
    b2c_changes_trans hRB (b2c_changes_trans hBC (b2c_changes_trans hCE hET))
  refine ⟨unreversedAdmissibleStateR3 (A := A.toPredecessor) T, (changes_unreversedMorseState_iff S.val T.val).mp hRT, ?_⟩
  intro x hx
  have hx' : x ∈ Crit T.val := crit_unreversedMorseState T.val ▸ hx
  have hlo : 2 ≤ Index T.val x := hTlo x hx'
  have hhi := state_index_le_fiveR3b T.val hx'
  have hn4 := (b2c_countIndex_zero_iff T.val 4).mp (hz 4 (Or.inl rfl)) x hx'
  have hn5 := (b2c_countIndex_zero_iff T.val 5).mp (hz 5 (Or.inr rfl)) x hx'
  change Index (unreversedMorseState T.val) x ∈ ({2,3} : Set ℕ)
  simp only [mem_insert_iff,mem_singleton_iff]
  rw [index_unreversedMorseState T.val x hx']
  omega

end Poincare4D.B2S.StandaloneR3b
