import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_26_WideGlobalPlanInterface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Wide Case-A global glued-neck interface, retaining the original
geometric field layout with the actual modified end maps. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Generic
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor η_branch : ControlRadius}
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

structure CdxUltra25WideGluedNeckAndOuterDataGen
    (η_arm : ControlRadius) (W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B) where
  R_cap : S2BPuncIdx Sel → ℝ
  ε_cap : S2BPuncIdx Sel → ℝ
  hRcap : ∀ p, 0 < R_cap p ∧ R_cap p < W.old.R_Ψ p
  hεcap : ∀ p, 0 < ε_cap p ∧ ε_cap p < W.old.ε_Ψ p
  glued : ∀ p : S2BPuncIdx Sel,
    SwarmV5.SwarmGluedNeckFamily (s2bPlanΨ W.old p) (s2bPlanFStart G p) (cdxUltra25_widePlanTEnd W.old p)
      (W.old.r_hit p - W.old.r_lo (Sel.partner p.1 p.2).1 / 2) (R_cap p) (ε_cap p) (W.old.r_H p)
  hr_gap : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u₁ u₂ : Sel.P x),
    u₁ ≠ u₂ → (glued ⟨x, u₁⟩).r + (glued ⟨x, u₂⟩).r < ‖(u₁.1 : Euc 2) - (u₂.1 : Euc 2)‖
  ρ_cap : S2BPuncIdx Sel → ℝ
  hρcap0 : ∀ p, 0 < ρ_cap p
  hρcap_le_max : ∀ p, ρ_cap p ≤ (glued p).ρ_max
  hρcap_le_rH4 : ∀ p, ρ_cap p ≤ W.old.r_H p / 4
  outerShell : S2BPuncIdx Sel → Set M
  hOuter_eq : ∀ p, outerShell p =
    cdxUltra25_widePlanTEnd W.old p (glued p).sgnV1 '' (swarmFullThickTorus4D ∩
      {z : Euc4 | (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) ∪
    cdxUltra25_widePlanTEnd W.old p (glued p).sgnV1 '' (torusChordMap '' {w : Euc4 |
      (glued p).r ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧
      ‖(euc4ToEuc2Prod w).2‖ ≤ ρ_cap p})
  hOuter_cpt : ∀ p, IsCompact (outerShell p)
  hOuter_lf : LocallyFinite outerShell
  hKneck_lf : LocallyFinite (fun p => (glued p).K_neck)
  -- Arm diameter envelope for `05E_04B0.extra05E_sub25_bodyCarrier_small`
  W_arm : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Set M
  hWarm_small : ∀ y, HasControlDiameter r η_arm (W_arm y)
  hWarm_sub : ∀ y, Set.range (G.C y).disc.framing ⊆ W_arm y
  hKneck_Warm : ∀ p, (glued p).K_neck ⊆ W_arm (Sel.partner p.1 p.2).1
  -- Pairwise disjointness & inclusions
  hKneck_pw : Pairwise (Disjoint on fun p => (glued p).K_neck)
  hOuter_pw : Pairwise (Disjoint on outerShell)
  hKneck_disj_outer_ne : ∀ p₁ p₂, p₁ ≠ p₂ → Disjoint (glued p₁).K_neck (outerShell p₂)
  hOuter_sub_shell : ∀ p, outerShell p ⊆ cdxUltra25_widePlanTEnd W.old p (glued p).sgnV1 '' swarmFullThickTorus4D
  hTorus_sub_neck_outer : ∀ p {ρ'}, 0 < ρ' → ρ' ≤ ρ_cap p →
    (glued p).torusMap ρ' '' modelPuncturedTorus4D ⊆ (glued p).K_neck ∪ outerShell p
  -- Core & boundary clearances
  hOuter_disj_core : ∀ p (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    Disjoint (outerShell p) (Set.range (G.C x).disc.core)
  hOuter_disj_bdy : ∀ p (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    Disjoint (outerShell p) (Set.range (s2bParBdry x).map)
  hKneck_disj_core_other : ∀ p (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    x ≠ p.1 → Disjoint (glued p).K_neck (Set.range (G.C x).disc.core)
  hKneck_disj_core_own_far : ∀ p,
    Disjoint (glued p).K_neck
      ((G.C p.1).disc.core '' {u : ClosedD2 | W.old.r_H p / 2 ≤ ‖(u : Euc 2) - (p.2.1 : Euc 2)‖})
  hKneck_disj_zopen : ∀ p, Disjoint (glued p).K_neck (s2bZopen Qv S1)
  hKneck_disj_MA1_exact : ∀ p m,
    Disjoint (glued p).K_neck
      (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hKneck_disj_localFill : ∀ p, Disjoint (glued p).K_neck (s2bLocalFillGropeUnion S1)
  hKneck_disj_ext : ∀ p, Disjoint (glued p).K_neck (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1)
  hKneck_disj_highBand : ∀ p, Disjoint (glued p).K_neck W.Z
  hBox_base_open : ∀ (p : S2BPuncIdx Sel) (w : Euc4),
    ‖(euc4ToEuc2Prod w).1‖ ≤ R_cap p →
    (euc4ToEuc2Prod w).2 0 ∈ Icc (-(ε_cap p))
      ((W.old.r_hit p - W.old.r_lo (Sel.partner p.1 p.2).1 / 2) + ε_cap p) →
    |(euc4ToEuc2Prod w).2 1| ≤ ε_cap p →
    W.old.H_y (Sel.partner p.1 p.2).1
      (s2bRayAffFun (W.old.r_lo (Sel.partner p.1 p.2).1 / 2)
        (rotAngle2D (W.old.τ_p p) torusAntiE0) (euc4SndCLM w)) ∈ OpenD2

end Generic

section Canonical
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}

abbrev CdxUltra25WideGluedNeckAndOuterData
    (W : CdxUltra25WideGlobalPlan Sel V ρ_B) :=
  CdxUltra25WideGluedNeckAndOuterDataGen (extra05_r1WhitRadius η_fill) W

end Canonical
end Poincare4DModern.Core
