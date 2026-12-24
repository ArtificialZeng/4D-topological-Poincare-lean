import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_LiteralWideMetadata4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellGluedLongitude4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16_SelectedLongitudePullback4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The selected wide body is not an arbitrary abstract Body. Its actual
glued longitude has the required opposite-cap framing containment, under
the explicit small-angle bounds used by the longitude pullback theorem.
This proves the exact boundary compatibility condition, not the existence
of the full longitude filling. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}

theorem cdxUltra25_selected_wide_longitude_sub_MB
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : CdxUltra25WideBranchBodyDataGen η_body GN x)
    (j : Fin B.g)
    (hA : (Sel.partner x (B.puncEquiv j)).1.2.1.isRight = false)
    (hτ : |W.old.τ_star ⟨x,B.puncEquiv j⟩| ≤ 1/32)
    (hs : |W.old.s_star ⟨x,B.puncEquiv j⟩| ≤ 1/64) :
    Set.range (B.bA j).map ⊆
      Set.range (sep.M_B1 (r2bChildATargetLabel sep (Sel.partner x (B.puncEquiv j)).1)).disc.framing := by
  let p : S2BPuncIdx Sel := ⟨x,B.puncEquiv j⟩
  let y := (Sel.partner p.1 p.2).1
  intro z hz
  obtain ⟨q,rfl⟩ := hz
  have h := (cdx25p1_selected_bumped_longitude_sub_Mopp W.old p hA hτ hs (GN.glued p).sgnV1 q).2
  change cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1 (torusBasisAMap q) ∈
    Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep y) y.2.1.isRight).disc.framing at h
  rw [r2bChildAMOppCap_range_eq, show y.2.1.isRight = false from hA] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [B.hbA_eq j q]
  change (GN.glued p).torusMap B.ρ_x (torusBasisAMap q) ∈ _
  rw [(GN.glued p).hbasisA_eq B.hρx0 ((B.hρx_le j).trans (GN.hρcap_le_max p))]
  exact h

/-- Actual literal Body, selected puncture identifications, and the
mandatory ChildA boundary containment on every nonempty genus index. -/
theorem cdxUltra25_literal_wide_body_with_longitude_contained
    (hA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hOuterExt : ∀ p : S2BPuncIdx Sel,
      Disjoint (GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1))
    (B : CdxUltra25WideBodyDataGen η_body GN)
    (hτ : ∀ p, |W.old.τ_star p| ≤ 1/32)
    (hs : ∀ p, |W.old.s_star p| ≤ 1/64) :
    ∃ Body : Extra05ESub25BodyData G,
      (∀ x, (Body.branch x).bodyEnv = (B.branch x).bodyEnv) ∧
      ∃ f : ∀ x, Fin (Body.branch x).genus ≃ Fin (B.branch x).g,
        ∀ x (j : Fin (Body.branch x).genus),
          (Body.branch x).bA j = (B.branch x).bA (f x j) ∧
          (Body.branch x).bB j = (B.branch x).bB (f x j) ∧
          (Body.branch x).target j = (Sel.partner x ((B.branch x).puncEquiv (f x j))).1 ∧
          ((Body.branch x).target j).2.1.isRight = false ∧
          Set.range ((Body.branch x).bA j).map ⊆
            Set.range (sep.M_B1 (r2bChildATargetLabel sep ((Body.branch x).target j))).disc.framing := by
  obtain ⟨Body,hEnv,f,hF⟩ := cdxUltra25_literal_body_of_wide_metadata hA hOuterExt B
  refine ⟨Body,hEnv,f,?_⟩
  intro x j
  let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv (f x j)⟩
  obtain ⟨ha,hb,ht⟩ := hF x j
  refine ⟨ha,hb,ht,?_,?_⟩
  · rw [ht]; exact hA p
  · rw [ha,ht]
    exact cdxUltra25_selected_wide_longitude_sub_MB (B.branch x) (f x j) (hA p) (hτ p) (hs p)

#print axioms cdxUltra25_selected_wide_longitude_sub_MB
#print axioms cdxUltra25_literal_wide_body_with_longitude_contained
end Poincare4DModern.Core
