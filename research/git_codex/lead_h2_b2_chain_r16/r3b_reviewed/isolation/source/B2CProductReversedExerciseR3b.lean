import B2CProductZeroOneExerciseR3b
import B2CReversedOrderingR3b

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Reversing the exercised 0/1 move gives a genuine 4/5 elimination
on the same compact carrier, with support in its reflected collar. -/
theorem exists_product_exercised_four_fiveR3b :
    ∃ S T : AdmissibleState (reverseInputR3b compactProductInputR3b),
      Pi1Data (reversedTriad productTriadR2) ∧ Allowed S.val {k | 2 ≤ k} ∧
      0 < countIndex S.val 4 ∧ 0 < countIndex S.val 5 ∧
      Changes S.val T.val ∧ Crit T.val = ∅ := by
  obtain ⟨S,C,X,T,hπ,_,_,hp,hq,hC,_,hMove,_,hEmpty,_,_⟩ := exists_product_exercised_zero_oneR3b
  let S' : AdmissibleState (reverseInputR3b compactProductInputR3b) :=
    reversedAdmissibleStateR3 (A := compactProductInputR3b.toPredecessor) S
  let T' : AdmissibleState (reverseInputR3b compactProductInputR3b) :=
    reversedAdmissibleStateR3 (A := compactProductInputR3b.toPredecessor) T
  have hc : Crit S'.val = Crit S.val := crit_reversedMorseState S.val
  have hIdx (x : W productCapR2) (hx : x ∈ Crit S.val) :
      Index S'.val x = 5 - Index S.val x := index_reversedMorseState S.val x hx
  have h4 : Index S'.val C.q = 4 := by rw [hIdx _ C.qcrit,hq]
  have h5 : Index S'.val C.p = 5 := by rw [hIdx _ C.pcrit,hp]
  have hpos {x : W productCapR2} {k : ℕ} (hx : x ∈ Crit S.val)
      (hi : Index S'.val x = k) : 0 < countIndex S'.val k := by
    apply Nat.zero_lt_of_ne_zero
    intro hz
    exact (b2c_countIndex_zero_iff _ _).mp hz x (hc.symm ▸ hx) hi
  have hST : Changes S'.val T'.val := by
    apply (changes_unreversedMorseState_iff S.val T'.val).mpr
    change Changes S.val (unreversedMorseState (reversedMorseState T.val))
    rwa [unreversedMorseState_reversed]
  refine ⟨S',T',pi1Data_reversedTriad hπ,?_,hpos C.qcrit h4,hpos C.pcrit h5,hST,
    (crit_reversedMorseState T.val).trans hEmpty⟩
  intro x hx
  have hx' := hc ▸ hx
  rw [hC] at hx'
  change 2 ≤ Index S'.val x
  rcases hx' with rfl | rfl
  · rw [h5]; decide
  · rw [h4]; decide

end Poincare4D.B2S.StandaloneR3b
