import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_11_ExactShellExitCore4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_10_LiftedMeridianSlide4D

/-! The exact shell departure lifts provided the initial seam is in the
Stage-1 torus chart's open domain. Positive-time path containment alone
does not certify the endpoint of an open domain. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}




/-- Realizing the initial B-core circle in the chart domain is the
additional endpoint condition for the radial exit. -/
def Cdx25BExitStartInDom
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpec Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) : Prop :=
  let y := (Body.branch x).target j
  let t := s2bParBranchTorusIdx y
  ∀ u : BoundaryS1,
    s2bShellPinched y.2.1.isRight (Spec.τ_star x j) (Spec.φ_star x j)
      (Spec.s_star x j) (Spec.ε_s x j) (Spec.ε_t0 x j) (Spec.ε_t1 x j) (Spec.sgn x j)
      (torusBasisBMap ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩)
      ∈ (S1.t t.1).torusOpenDom t.2.1

set_option maxHeartbeats 800000 in
/-- Actual B-core radial exit, with exact attached source and all
positive-time obstacle clearances certified by the literal concrete Spec. -/
theorem cdx25B_lifted_exit_core
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpec Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (hStart : Cdx25BExitStartInDom Body Spec x j) :
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    let isB := y.2.1.isRight
    let T := (S1.t t.1).torusMap t.2.1
    ∃ H : C(unitInterval × BoundaryS1, M),
      (∀ u : BoundaryS1, H (0,u) = ((Body.branch x).bB j).map
        ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩) ∧
      (∀ u : BoundaryS1, H (1,u) = T (torusThickMap
        (s31cMerTubeTorusPt isB (Spec.τ_star x j) (Spec.φ_star x j)).1
        (s31cMerTubeTorusPt isB (Spec.τ_star x j) (Spec.φ_star x j)).2
        (Spec.r_gap x j • cdx25B_exitDirection isB (Spec.s_star x j) u))) ∧
      (∀ u : unitInterval × BoundaryS1, 0 < (u.1 : ℝ) →
        H u ∈ Spec.U_mer x j ∧
        H u ∉ ⋃ z, (Body.branch z).bodyEnv) ∧
      (∀ u : unitInterval × BoundaryS1, 0 < (u.1 : ℝ) →
        H u ∉ stage3WhitneyObstacle P Qv.Q.S.F' ∪
          (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
          SwarmV5Close.v5cStage1ExtObstacle S1 x.1 ∪
          (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) := by
  intro y t isB T
  let h := cdx25B_exitCore isB (Spec.τ_star x j) (Spec.φ_star x j) (Spec.s_star x j)
    (1 + Spec.ε_s x j - Spec.ε_t0 x j) (Spec.r_gap x j)
  have hpos (p : unitInterval × BoundaryS1) (hp : 0 < (p.1 : ℝ)) :
      h p ∈ s31cShellExitOpenSet isB (Spec.τ_star x j) (Spec.φ_star x j) (Spec.s_star x j)
        (Spec.ε_s x j) (Spec.ε_t0 x j) (Spec.ε_t1 x j) (Spec.sgn x j) (Spec.δ_exit x j) :=
    cdx25B_exitCore_positive_mem isB (Spec.sgn x j) (Spec.hp_params x j) (Spec.hRadii x j).2.1
      (Spec.hRadii x j).2.2.2.2.2.2 (Spec.hRadii x j).2.2.2.2.2.1 p hp
  have hdom (p : unitInterval × BoundaryS1) :
      h p ∈ (S1.t t.1).torusOpenDom t.2.1 := by
    by_cases hp : 0 < (p.1 : ℝ)
    · exact Spec.hVinj_dom t (Spec.hExit_sub_Vinj x j (hpos p hp))
    · have he : p.1 = 0 := Subtype.ext (le_antisymm (le_of_not_gt hp) p.1.2.1)
      rcases p with ⟨v,u⟩
      dsimp only at he
      subst v
      change cdx25B_exitCore isB _ _ _ _ _ (0,u) ∈ _
      rw [cdx25B_exitCore_source isB (Spec.sgn x j) _ _ _ _ _ (Spec.ε_t1 x j)]
      exact hStart u
  let H : C(unitInterval × BoundaryS1, M) :=
    ⟨T ∘ h, ((S1.t t.1).htor_cd t.2.1).continuousOn.comp_continuous
      (cdx25B_exitCore_continuous _ _ _ _ _ _) hdom⟩
  refine ⟨H, fun u => ?_, fun u => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · exact (congrArg T (cdx25B_exitCore_source isB (Spec.sgn x j) _ _ _ _ _ _ _ u)).trans
      (Spec.hbB_shell x j _).symm
  · exact congrArg T (cdx25B_exitCore_target _ _ _ _ _ _ u)
  · have hm := hpos u hu
    refine ⟨Spec.hUmer_exit_path x j ⟨_, Or.inl hm, rfl⟩, ?_⟩
    exact fun hz => Set.disjoint_left.mp (Spec.hExit_disj_body x j) ⟨_, hm, rfl⟩ hz
  · exact fun hz => Set.disjoint_left.mp (Spec.hPath_disj_obs x j) ⟨_, Or.inl (hpos u hu), rfl⟩ hz

#print axioms cdx25B_lifted_exit_core
end Poincare4DModern.Core
