import B2CStandaloneStatementsR3b
import B2CTradeIteration

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U} {D : BoundaryData Z}

/-- The one-trade residual after literal birth, disk isotopy and cancellation.
It is used only while an index-one point is present. -/
def B2COrderedBandedTradeSupplyR3b (A : AdmissibleInputR3 D) : Prop :=
  Pi1Data Z → ∀ S : AdmissibleState A, Ordered S.val → Allowed S.val {k | 1 ≤ k} →
    0 < countIndex S.val 1 →
    ∃ T : AdmissibleState A, Changes S.val T.val ∧ Ordered T.val ∧
      Allowed T.val {k | 1 ≤ k} ∧ countIndex T.val 1 + 1 = countIndex S.val 1 ∧
      countIndex T.val 3 = countIndex S.val 3 + 1 ∧
      (∀ k, k ≠ 0 → k ≠ 1 → k ≠ 3 → countIndex T.val k = countIndex S.val k)

theorem b2s6R3b_of_ordered_banded_trade {A : AdmissibleInputR3 D}
    (step : B2COrderedBandedTradeSupplyR3b A) : B2S6R3b A := by
  intro _ _ _ hπ S hS hA
  generalize hn : countIndex S.val 1 = n
  induction n generalizing S with
  | zero =>
      refine ⟨S, b2c_changes_refl S.val, ?_, by simp, fun _ _ _ _ => rfl⟩
      intro x hx
      have hlo : 1 ≤ Index S.val x := hA x hx
      have hne := (b2c_countIndex_zero_iff S.val 1).mp hn x hx
      change 2 ≤ Index S.val x
      omega
  | succ n ih =>
      obtain ⟨T, hST, hT, hTA, h1, h3, hk⟩ := step hπ S hS hA (by omega)
      obtain ⟨R, hTR, hR, hR3, hRk⟩ := ih T hT hTA (by omega)
      exact ⟨R, b2c_changes_trans hST hTR, hR, by omega,
        fun k h0 h1 h3 => (hRk k h0 h1 h3).trans (hk k h0 h1 h3)⟩

end Poincare4D.B2S.StandaloneR3b
