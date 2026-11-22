import B2CSanityR2
import B2CTradeIteration
import B2SOriginalDualHighIndex

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {D : BoundaryData Z}

private theorem reversed_reference_rate (x : W U) :
    dfV fiveModel (reversedBoundaryData D).base (reversedBoundaryData D).Vref x =
      dfV fiveModel D.base D.Vref x := by
  have hbase : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ D.base :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr D.smooth
  have hlin :
      (mfderiv fiveModel 𝓘(ℝ,ℝ) (fun y => 1 - D.base y) x : TangentSpace fiveModel x →L[ℝ] ℝ) =
        -mfderiv fiveModel 𝓘(ℝ,ℝ) D.base x := by
    change mfderiv fiveModel 𝓘(ℝ,ℝ) ((fun _ => 1) - D.base) x = _
    rw [mfderiv_sub (mdifferentiableAt_const (c := (1 : ℝ)))
      (hbase.mdifferentiableAt (by simp)), mfderiv_const]
    exact zero_sub (mfderiv fiveModel 𝓘(ℝ,ℝ) D.base x : TangentSpace fiveModel x →L[ℝ] ℝ)
  change (mfderiv fiveModel 𝓘(ℝ,ℝ) (fun y => 1 - D.base y) x) (-D.Vref x) =
    (mfderiv fiveModel 𝓘(ℝ,ℝ) D.base x) (D.Vref x)
  rw [hlin]
  let A : TangentSpace fiveModel x →L[ℝ] ℝ := mfderiv fiveModel 𝓘(ℝ,ℝ) D.base x
  change (-A) (-D.Vref x) = A (D.Vref x)
  rw [neg_apply, map_neg, neg_neg]

theorem admissible_reversedR2 (h : AdmissibleInput Z D) :
    AdmissibleInput (reversedTriad Z) (reversedBoundaryData D) := by
  refine ⟨h.upper_nonempty, h.lower_nonempty, ?_, ?_⟩
  · intro x hx
    rw [reversed_reference_rate]
    exact h.frontier_descent x hx
  · intro x hx
    rw [reversed_reference_rate]
    exact h.closed_collar_descent x hx

private theorem state_index_le_five (S : MorseState D) {x : W U} (hx : x ∈ Crit S) :
    Index S x ≤ 5 := by
  have hi := ActualMorseIndexReversal.morseIndex_neg_add_finrank (S.nondegenerate x hx.1 hx.2)
  have he : morseIndex nativeModel (fun y => -S.f y) x + Index S x = 5 := by
    simpa [nativeModel, Euclidean4, Module.finrank_prod] using hi
  omega

variable [T2Space P]

/-- The repaired dual reduction consumes the low producers on the literal
reversed collar. Admissibility and B1 data transfer to it. -/
theorem b2s8R2_of_reversed_leaves (D : BoundaryData Z)
    (h2 : B2S2 (reversedBoundaryData D)) (h3 : B2S3R2 (reversedBoundaryData D))
    (h6 : B2S6R2 (reversedBoundaryData D)) : B2S8R2 D := by
  intro hA
  refine ⟨literal_b2s8_reverse D, ?_⟩
  intro _ _ _ _ _ _ hπ S hS
  let A := reversedMorseState S
  have hAdm := admissible_reversedR2 hA
  have hπ' := pi1Data_reversedTriad hπ
  have hCancel := b2s7R2_holds (reversedBoundaryData D)
  have hAhi : Allowed A {k | k ≤ 3} := allowed_reversedMorseState_le_three S hS
  obtain ⟨B, hAB, hBord, hBcrit, hBidx⟩ := h2 A
  obtain ⟨C, hBC, hClo, hCc⟩ := h3 hAdm hCancel hπ' B hBord
  obtain ⟨E, hCE, hEord, hEcrit, hEidx⟩ := h2 C
  have hElo := allowed_of_reorder hEcrit hEidx hClo
  obtain ⟨T, hET, hTlo, _, hTc⟩ := h6 hAdm literal_b2s4 b2s5_holds hCancel hπ' E hEord hElo
  have hz (k : ℕ) (hk : k = 4 ∨ k = 5) : countIndex T k = 0 := by
    calc
      countIndex T k = countIndex E k := hTc k (by omega) (by omega) (by omega)
      _ = countIndex C k := b2c_countIndex_reordered hEcrit hEidx k
      _ = countIndex B k := hCc k (by omega)
      _ = countIndex A k := b2c_countIndex_reordered hBcrit hBidx k
      _ = 0 := (b2c_countIndex_zero_iff A k).mpr (fun x hx he => by
        have hle : Index A x ≤ 3 := hAhi x hx
        omega)
  have hAT : Changes A T :=
    b2c_changes_trans hAB (b2c_changes_trans hBC (b2c_changes_trans hCE hET))
  refine ⟨unreversedMorseState T, (changes_unreversedMorseState_iff S T).mp hAT, ?_⟩
  intro x hx
  have hx' : x ∈ Crit T := crit_unreversedMorseState T ▸ hx
  have hlo : 2 ≤ Index T x := hTlo x hx'
  have hhi := state_index_le_five T hx'
  have hn4 := (b2c_countIndex_zero_iff T 4).mp (hz 4 (Or.inl rfl)) x hx'
  have hn5 := (b2c_countIndex_zero_iff T 5).mp (hz 5 (Or.inr rfl)) x hx'
  simp only [mem_insert_iff, mem_singleton_iff]
  rw [index_unreversedMorseState T x hx']
  omega

end Poincare4D.B2S
