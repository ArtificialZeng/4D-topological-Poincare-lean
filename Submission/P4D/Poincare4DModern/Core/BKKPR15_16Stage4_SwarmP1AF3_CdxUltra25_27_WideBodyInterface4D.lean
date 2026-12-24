import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellWideGlobalGNInterface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Internal wide Case-A body interface, with full open-base and external obstacle clearance. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

section Generic
variable {η η_cap η_pre2 η_sep η_tor η_branch η_arm : ControlRadius}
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

structure CdxUltra25WideBranchBodyDataGen (η_body : ControlRadius)
    (GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) where
  C' : SmoothCap4D (s2bParBdry x)
  hSub_G : Set.range C'.disc.framing ⊆ Set.range (G.C x).disc.framing
  g : ℕ
  puncEquiv : Fin g ≃ Sel.P x
  ρ_x : ℝ
  hρx0 : 0 < ρ_x
  hρx_le : ∀ j : Fin g, ρ_x ≤ GN.ρ_cap ⟨x, puncEquiv j⟩
  hu_in : ∀ j : Fin g, ‖((puncEquiv j).1 : Euc 2)‖ + (GN.glued ⟨x, puncEquiv j⟩).r < 1
  hu_disj : Pairwise fun j₁ j₂ : Fin g =>
    (GN.glued ⟨x, puncEquiv j₁⟩).r + (GN.glued ⟨x, puncEquiv j₂⟩).r <
      ‖((puncEquiv j₁).1 : Euc 2) - ((puncEquiv j₂).1 : Euc 2)‖
  hC_inj : Set.InjOn C'.disc.extMap
    (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g,
      (GN.glued ⟨x, puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - ((puncEquiv j).1 : Euc 2)‖})
  hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
    C'.disc.extMap (handleToEuc4 (⟨((puncEquiv j).1 : Euc 2) + (GN.glued ⟨x, puncEquiv j⟩).r • (p.1.1 : Euc 2), by
      rw [mem_closedBall_zero_iff]
      calc ‖((puncEquiv j).1 : Euc 2) + (GN.glued ⟨x, puncEquiv j⟩).r • (p.1.1 : Euc 2)‖
          ≤ ‖((puncEquiv j).1 : Euc 2)‖ + ‖(GN.glued ⟨x, puncEquiv j⟩).r • (p.1.1 : Euc 2)‖ := norm_add_le _ _
        _ = ‖((puncEquiv j).1 : Euc 2)‖ + (GN.glued ⟨x, puncEquiv j⟩).r := by
            rw [norm_smul, Real.norm_of_nonneg (GN.glued ⟨x, puncEquiv j⟩).hr_pos.le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
        _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
    (GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x (torusThickMap
      ((GN.glued ⟨x, puncEquiv j⟩).seamParam ⟨p.1.1.1, p.2⟩).1.1.1
      ((GN.glued ⟨x, puncEquiv j⟩).seamParam ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1)
  hbase_inter_torus : ∀ j : Fin g,
    (C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g,
        (GN.glued ⟨x, puncEquiv l⟩).r ≤ ‖(p.1 : Euc 2) - ((puncEquiv l).1 : Euc 2)‖})) ∩
      ((GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x '' modelPuncturedTorus4D) =
    C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - ((puncEquiv j).1 : Euc 2)‖ = (GN.glued ⟨x, puncEquiv j⟩).r})
  hseam_open : ∀ (j : Fin g) (p : StandardHandle),
    ‖(p.1 : Euc 2) - ((puncEquiv j).1 : Euc 2)‖ = (GN.glued ⟨x, puncEquiv j⟩).r → (p.2 : Euc 2) ∈ OpenD2 →
    ∃ W : Set M, IsOpen W ∧ C'.disc.extMap (handleToEuc4 p) ∈ W ∧
      W ⊆ C'.disc.extMap '' (handleToEuc4 '' (handleInterior ∩
            {q : StandardHandle | ∀ l : Fin g,
              (GN.glued ⟨x, puncEquiv l⟩).r < ‖(q.1 : Euc 2) - ((puncEquiv l).1 : Euc 2)‖})) ∪
          ((GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x '' modelPuncturedTorus4DInt) ∪
          C'.disc.extMap '' (handleToEuc4 '' ({q : StandardHandle |
              ‖(q.1 : Euc 2) - ((puncEquiv j).1 : Euc 2)‖ = (GN.glued ⟨x, puncEquiv j⟩).r} ∩
            {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2}))
  bA : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')
  bB : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')
  hbA_eq : ∀ j (p : attachingRegion),
    (bA j).map p = (GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x (torusBasisAMap p)
  hbB_eq : ∀ j (p : attachingRegion),
    (bB j).map p = (GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x (torusBasisBMap p)
  -- Body carrier, compactness, diameter, and obstacle clearances
  bodyEnv : Set M
  hBody_eq : bodyEnv =
    C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g,
      (GN.glued ⟨x, puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - ((puncEquiv j).1 : Euc 2)‖} ∪
    ⋃ j : Fin g, (GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x '' modelPuncturedTorus4D
  hBody_cpt : IsCompact bodyEnv
  hBody_small : HasControlDiameter r η_body bodyEnv
  hC_open_lower : Disjoint
    (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g,
      (GN.glued ⟨x, puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - ((puncEquiv j).1 : Euc 2)‖})
    (S1.T x.1).stage.toThickened.thickening
  htor_lower : ∀ j : Fin g,
    Disjoint ((GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x '' modelPuncturedTorus4D)
      (S1.T x.1).stage.toThickened.thickening
  htor_K : ∀ j : Fin g,
    Disjoint ((GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x '' modelPuncturedTorus4D)
      (stage3WhitneyObstacle P Qv.Q.S.F')
  htor_pw : Pairwise fun j₁ j₂ : Fin g =>
    Disjoint ((GN.glued ⟨x, puncEquiv j₁⟩).torusMap ρ_x '' modelPuncturedTorus4D)
      ((GN.glued ⟨x, puncEquiv j₂⟩).torusMap ρ_x '' modelPuncturedTorus4D)
  hBody_clear_foreign_stage1 : ∀ l : Qv.Q.S.κ, l ≠ x.1 →
    Disjoint bodyEnv (S1.T l).stage.toThickened.thickening
  hBody_clear_ownCollar : Disjoint bodyEnv ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf)
  hBody_clear_foreignCollar : ∀ l : Qv.Q.S.κ, l ≠ x.1 →
    Disjoint bodyEnv (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hBody_clear_localFill : Disjoint bodyEnv (s2bLocalFillGropeUnion S1)
  hBody_clear_MA1_exact : ∀ m : Qv.Q.S.κ,
    Disjoint bodyEnv (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hBody_clear_crescent : Disjoint bodyEnv (extra05E_crescentUnion Qv)
  hBody_clear_thinB : Disjoint bodyEnv (s2bThinCapBdyB Qv ρ_B)
  hBody_clear_whitObs : Disjoint bodyEnv (stage3WhitneyObstacle P Qv.Q.S.F')

  hBase_clear_ext : Disjoint
    (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g,
      (GN.glued ⟨x,puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2)-((puncEquiv j).1 : Euc 2)‖})
    (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)
  hC_open_capBdy : Disjoint
    (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g,
      (GN.glued ⟨x,puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - ((puncEquiv j).1 : Euc 2)‖})
    (v0AllCapBdy Qv)
  hOpenBody_clear_bB : Disjoint
    (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g,
      (GN.glued ⟨x,puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2)-((puncEquiv j).1 : Euc 2)‖} ∪
      ⋃ j : Fin g, (GN.glued ⟨x,puncEquiv j⟩).torusMap ρ_x '' modelPuncturedTorus4D)
    (v6StepDKbB Qv)

structure CdxUltra25WideBodyDataGen (η_body : ControlRadius) (GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W) where
  branch : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, CdxUltra25WideBranchBodyDataGen η_body GN x
  hBody_pw : Pairwise (Disjoint on fun x => (branch x).bodyEnv)
  hBody_lf : LocallyFinite fun x => (branch x).bodyEnv
  hBody_union_cl : IsClosed (⋃ x, (branch x).bodyEnv)

end Generic

section Canonical
variable {η_fill : ControlRadius}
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
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}

abbrev CdxUltra25WideBranchBodyData (GN : CdxUltra25WideGluedNeckAndOuterData W)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
  CdxUltra25WideBranchBodyDataGen (extra05E_r1BodyRadius η_fill) GN x

abbrev CdxUltra25WideBodyData (GN : CdxUltra25WideGluedNeckAndOuterData W) :=
  CdxUltra25WideBodyDataGen (extra05E_r1BodyRadius η_fill) GN

end Canonical

end Poincare4DModern.Core
