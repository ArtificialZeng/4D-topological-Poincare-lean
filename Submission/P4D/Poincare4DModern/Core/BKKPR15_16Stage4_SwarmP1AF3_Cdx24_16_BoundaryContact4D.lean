import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_15_ExactParRadialGuard4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

def cdx24LocalOpenBall (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) : Set M :=
  (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
    ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2})

/-- The closed local-fill ball is exactly the closure of the open local-fill ball.
No chart extension or injectivity is needed for this equality. -/
theorem cdx24_closure_localOpenBall
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    closure (cdx24LocalOpenBall S1 l j) = s24cPunctureClosedBall S1 l j := by
  let Dop := Metric.ball ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.ball (0 : Euc 2) 1
  let Dcl := Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1
  let F := (S1.B.base l).F (S1.ρ l) ∘ euc2ProdToEuc4
  have h_cl : closure Dop = Dcl := by
    dsimp only [Dop, Dcl]
    rw [closure_prod_eq, closure_ball _ ((S1.C l).size_pos (S1.δ l) j).ne',
      closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
  have hF : Continuous F := (s24c_baseF_continuous S1 l).comp euc2ProdToEuc4CLM.continuous
  have hdom : ∀ u : Euc 2, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j →
      ‖u‖ ≤ 1 := by
    intro u hu
    have htri := norm_add_le (u - (S1.C l).u j) ((S1.C l).u j)
    rw [sub_add_cancel] at htri
    linarith [(S1.C l).size_in (S1.δ l) j]
  have hopen : F '' Dop = cdx24LocalOpenBall S1 l j := by
    ext y
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have hu' : ‖u - (S1.C l).u j‖ < (S1.δ l).1 j := by
        simpa [Metric.mem_ball, dist_eq_norm] using hu
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (hdom u hu'.le)⟩,
        ⟨v, Metric.ball_subset_closedBall hv⟩)
      exact ⟨_, ⟨p, ⟨hu', hv⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, ⟨hp, hn⟩, rfl⟩, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hp, hn⟩, rfl⟩
  have hclosed : F '' Dcl = s24cPunctureClosedBall S1 l j := by
    ext y
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have hu' : ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (hdom u hu')⟩, ⟨v, hv⟩)
      exact ⟨_, ⟨p, hu', rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using
        (show ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j from hp), p.2.2⟩, rfl⟩
  apply Subset.antisymm
  · apply closure_minimal _ (s24cPunctureClosedBall_isCompact S1 l j).isClosed
    rw [← hopen, ← hclosed, ← h_cl]
    exact Set.image_mono subset_closure
  · rw [← hclosed, ← hopen, ← h_cl]
    exact image_closure_subset_closure_image hF

/-- A closed local ball cannot meet the interior of an obstacle which its open ball avoids.
Thus an unresolved closed-ball collision must be a boundary contact on the obstacle side too. -/
theorem cdx24_closedLocal_disj_interior_of_open_disj
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) {B : Set M}
    (h : Disjoint (cdx24LocalOpenBall S1 l j) B) :
    Disjoint (s24cPunctureClosedBall S1 l j) (interior B) := by
  rw [← cdx24_closure_localOpenBall S1 l j, Set.disjoint_left]
  intro y hy hyB
  have hN : interior B ∈ 𝓝 y := isOpen_interior.mem_nhds hyB
  obtain ⟨z, hzB, hzA⟩ := mem_closure_iff_nhds.mp hy (interior B) hN
  exact Set.disjoint_left.mp h hzA (interior_subset hzB)

/-- Only boundary-to-boundary contact needs analysis for a foreign Stage-1 thickening. -/
theorem cdx24_localFill_disj_foreign_interior
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (m : Qv.Q.S.κ)
    (hn : ¬ S1.isParTorus l j) (hml : m ≠ l) :
    Disjoint (s24cPunctureClosedBall S1 l j) (interior (S1.T m).stage.toThickened.thickening) := by
  apply cdx24_closedLocal_disj_interior_of_open_disj
  have hopen := S1.localFill_disj_foreign_stage1 l m hml.symm j
  cases hk : S1.kind l j with
  | parallelTorus => exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
  | localFill =>
    rw [hk] at hopen
    rw [S1.stage1_thickening_eq m]
    exact hopen

end
#print axioms cdx24_closure_localOpenBall
#print axioms cdx24_closedLocal_disj_interior_of_open_disj
#print axioms cdx24_localFill_disj_foreign_interior
end Poincare4DModern.Core
