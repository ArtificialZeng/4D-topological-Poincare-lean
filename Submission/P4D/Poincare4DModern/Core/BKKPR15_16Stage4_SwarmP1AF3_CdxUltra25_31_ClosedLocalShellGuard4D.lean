import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_29_WideShellGuard4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02A_Stage1ClosedLocalFillRaw4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The full closed-local-fill strengthening (available for the specially
constructed Stage-1 handoff, not a field of arbitrary frozen V3 input)
supplies the missing exposed-torus external-obstacle guard. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

theorem cdxUltra25_stage1_par_clear_ext_of_closedLoc
    (hClosed : V0Stage1ClosedLocalFillClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hp : S1.isParTorus k j) :
    Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5Close.v5cStage1ExtObstacle S1 k) := by
  have hSub : ((S1.t k).torusMap j '' modelPuncturedTorus4D) ⊆
      (S1.T k).stage.toThickened.thickening :=
    fun _ h => S1.stage1_thickening_eq k ▸ Or.inr (mem_iUnion.mpr ⟨j,h⟩)
  rw [SwarmV5Close.v5cStage1ExtObstacle]
  refine Disjoint.union_right (Disjoint.union_right ?_ ?_)
    (Disjoint.union_right (S1.torus_own_collar k j) ?_)
  · exact disjoint_iUnion_right.mpr fun l => (S1.stage1_pw l.2.symm).mono_left hSub
  · refine disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun i => ?_
    by_cases h : S1.isParTorus l i
    · cases hkind : S1.kind l i <;>
        simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hkind] at h ⊢
    · cases hkind : S1.kind l i with
      | parallelTorus => exact False.elim (h (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hkind]))
      | localFill =>
        simp only
        by_cases hl : l = k
        · subst l
          exact (hClosed.hLoc_disj_own_parTor k i j h hp).symm
        · exact (hClosed.hLoc_disj_foreign_stage1 l i k h (Ne.symm hl)).symm.mono_left hSub
  · exact disjoint_iUnion_right.mpr fun l => S1.torus_foreign_collar k l.1 l.2.symm j

/-- The wide normal expansion has a positive radius avoiding the whole
external obstacle when the stronger closed-local-fill bundle is present.
The original frozen V3 predicate does not assert that bundle. -/
theorem cdxUltra25_wideCaseA_clear_target_ext_of_closedLoc
    (hClosed : V0Stage1ClosedLocalFillClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hp : S1.isParTorus k j) :
    ∃ a : ℝ, 0 < a ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
        S2BShellParams τ φ s ε_s ε_t0 ε_t1 → ∀ sgn : Bool,
        |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16 → ε_s < a →
        Disjoint (((S1.t k).torusMap j ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) ''
          swarmParTorusOpenDom) (SwarmV5Close.v5cStage1ExtObstacle S1 k) :=
  cdxUltra25_wideCaseA_clear_additional_guard k j
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 k)
    ((cdxUltra25_stage1_par_clear_ext_of_closedLoc hClosed k j hp).mono_left
      (Set.image_mono Set.inter_subset_left))

/-- Source labels may differ from the shell's partner label. The full
local-ball obstacle is independent of that label; combined with exclusion of
all Stage-1 thickenings and closed-half collars, target ext-clearance
therefore transfers to every source. -/
theorem cdxUltra25_ext_clear_transfer
    {F : Set M} (k : Qv.Q.S.κ)
    (hExt : Disjoint F (SwarmV5Close.v5cStage1ExtObstacle S1 k))
    (hStage : ∀ l, Disjoint F (S1.T l).stage.toThickened.thickening)
    (hCollar : ∀ l, Disjoint F ((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf)) :
    ∀ l, Disjoint F (SwarmV5Close.v5cStage1ExtObstacle S1 l) := by
  intro l
  rw [SwarmV5Close.v5cStage1ExtObstacle]
  refine Disjoint.union_right (Disjoint.union_right (disjoint_iUnion_right.mpr fun m => hStage m.1)
    (hExt.mono_right (fun _ h => Or.inl (Or.inr h)))) (Disjoint.union_right (hCollar l) ?_)
  refine disjoint_iUnion_right.mpr fun m => ?_
  exact ((hCollar m.1).union_right ((hStage m.1).mono_right
    (fun _ h => S1.stage1_thickening_eq m.1 ▸ Or.inl h))).mono_right
    (s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 m.1)

#print axioms cdxUltra25_stage1_par_clear_ext_of_closedLoc
#print axioms cdxUltra25_wideCaseA_clear_target_ext_of_closedLoc
#print axioms cdxUltra25_ext_clear_transfer
end Poincare4DModern.Core
