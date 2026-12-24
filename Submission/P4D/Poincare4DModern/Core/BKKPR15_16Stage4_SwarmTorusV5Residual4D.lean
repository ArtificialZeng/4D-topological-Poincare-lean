import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_01_ClosersAndAudit
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusOblig2B_04B_NonVacuitySeal_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `v5_canon` Unified Named Residual (`SwarmV5TorusResidual`)

Implements `coord_lead/W2/CLAUDE_LEAD_MSG_04.md` §3:
- Exports **ONE** named `Prop`, `Poincare4DModern.Core.SwarmV5TorusResidual`, directly matching
  `#62`'s Obstruction-6/7A-free outward-cap-aware V5 Stage-2 geometric contract in
  `SwarmTorusV5Geom_01_ClosersAndAudit.lean`, so `#57` and `#62` converge onto the EXACT same
  statement without splitting work across incompatible interfaces.
- Proves `Poincare4DModern.Core.swarmV5_torus_v5_canon_of_residual : SwarmV5TorusResidual → P1AStage4TorusAttachments_v5_canon`.

## Habitability / Non-Vacuity Rationale (Why `SwarmV5TorusResidual` Holds on Genuine 4D Inputs)
1. **Immune to Obstructions 1–4**: Inherits AGY #52's repaired `SwarmOblig2BBranchResolution` and
   exact-contraction `SwarmRound2ExactCoreUpdateData` (ported & Claude-gated on V5: `57,939` / `57,982`).
2. **Immune to Obstructions 5A/5B**: `#57`'s `01_OutwardCapA4D` (`swarmOutwardMeridianA`) re-bends
   the inward-bending A-cap collar smoothly outward; `#62`'s `01_ClosersAndAudit` lifted this
   clearance onto `P1APreparedStage3Output_v5` (`swarmV5Geom_capA_outwardCollar_disj_ownBody_and_parTorus`).
3. **Immune to Obstruction 6 (6A/6B/6C)**: Bypasses `SwarmOblig2BPushedRoutedSpec` completely and
   targets `SwarmOblig2BBranchResolution` directly (no implicit embeddedness or hollow-box limit-point
   contradiction on immersed caps with transverse self/mutual double points).
4. **Immune to Obstruction 7A**: Allows choosing `Z_extra` (e.g. the closed outward-spliced cap
   carriers disjoint from all Whitney cores & outer collars via `final_cap_whitney_clear` and
   `capA/B_collar_clear`) BEFORE Stage-1 neck handoff `S1`, so retained bases, `.localFill` balls,
   and `.parallelTorus` neck compacta `K_n` all avoid `Z_extra` by construction.
5. **BKKPR Prop. 16.2 (pp. 233–236) Construction Path**: Using `pair` (filled opposite-sign pairings
   of all cap double points inside `Z_fill` disjoint from `bodyObstacle_v4`) and `hParTorusSupply`
   (arbitrarily many pairwise-disjoint parallel tori avoiding Stage-1 tori, contraction necks, and
   `Z_fill`), Stage-2 branch bodies are pushed off Stage-1 bodies and resolved at cap double points
   by attaching fresh parallel tori into `SwarmOblig2BBranchResolution`, followed by the Round-2
   exact contraction `SwarmRound2ExactCoreUpdateData`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- **Single Unified Frontier #3 `v5_canon` Residual (`SwarmV5TorusResidual`)**:
Obstruction-1–7A-free outward-cap-aware Stage-2 branch resolution + Round-2 exact core update
contract on `P1APreparedStage3Output_v5`, shared by both `#57` and `#62`. -/
def SwarmV5TorusResidual : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    ∃ (Z_extra : Set M),
      IsClosed Z_extra ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) ∧
      ∀ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
        SwarmV5.SwarmOblig2BStage1KindClear S1 →
        SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1 Z_extra →
        (∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z_extra) →
        (∀ k m c, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
          (Set.range (Qv.capSmooth m c).disc.framing)) →
        ∀ (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
          (_hIdx : F.Idx = SwarmV5.SwarmCombinedCapIdx S1)
          (pair : ∀ a b : F.Idx,
            SwarmV5.SwarmFilledPairing r (stage4LoopFillRadius_A3 η_fill) Qv.Q.bodyObstacle_v4
              (F.cap a).disc.core (F.cap b).disc.core
              {p : ClosedD2 × ClosedD2 |
                (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
              (fun p => manifoldTransverseSign4D P.orient
                (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
          (Z_fill : Set M),
          IsClosed Z_fill →
          Disjoint Z_fill Qv.Q.bodyObstacle_v4 →
          (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
              (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
              (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
            ∃ D : C(ClosedD2, M),
              (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
                whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                  p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                  ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
              Set.range D ⊆ Z_fill ∧
              HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (Set.range D)) →
          (∀ (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ), (∀ l, 0 < a_cap l) →
            ∃ (α : ∀ l, Fin (n l) → ℝ) (w : Qv.Q.S.κ → ℝ),
              (∀ l, 0 < w l) ∧
              (∀ l i, 0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
              ∀ (sgn : ∀ l, Fin (n l) → Bool) (ρ : ∀ l, Fin (n l) → ℝ)
                (hρ0 : ∀ l i, 0 < ρ l i), (∀ l i, ρ l i ≤ w l) →
                ∃ (hα : ∀ l i, |α l i| ≤ 1 / 16) (hρ : ∀ l i, ρ l i ≤ 1 / 32)
                  (t : ∀ l i, SwarmV5.SwarmLiftedParallelTorus Qv l (sgn l i) (α l i) (ρ l i)
                    (hα l i) (hρ0 l i) (hρ l i)),
                  Pairwise (fun a b : Σ l, Fin (n l) =>
                    Disjoint ((t a.1 a.2).torusMap '' swarmFullThickTorus4D)
                      ((t b.1 b.2).torusMap '' swarmFullThickTorus4D)) ∧
                  (∀ l i (x : SwarmV5.SwarmStage1ParPunctureIdx S1)
                      (hαx : |S1.parTorusAlpha x.1 x.2.1 x.2.2| ≤ 1 / 16)
                      (hρx0 : 0 < S1.parTorusRho x.1 x.2.1 x.2.2)
                      (hρx : S1.parTorusRho x.1 x.2.1 x.2.2 ≤ 1 / 32),
                    Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                      ((SwarmV5.swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
                        (S1.parTorusSgn x.1 x.2.1 x.2.2) hαx hρx0 hρx).torusMap ''
                          swarmFullThickTorus4D)) ∧
                  (∀ l i (η_n : ℝ),
                    Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                      ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
                        (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck)) ∧
                  (∀ l i, Disjoint ((t l i).torusMap '' swarmFullThickTorus4D) Z_fill)) →
          ∃ R : SwarmV5.SwarmOblig2BBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill),
            ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
              (∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) →
              (∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) →
              (∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) →
              (∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) →
              Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
                (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
                (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
                S2_r1)

/-- **Unified Frontier #3 `v5_canon` Reduction (`swarmV5_torus_v5_canon_of_residual`)**:
Reduces `P1AStage4TorusAttachments_v5_canon` to the single named `Prop` `SwarmV5TorusResidual`. -/
theorem swarmV5_torus_v5_canon_of_residual
    (hRes : SwarmV5TorusResidual) :
    P1AStage4TorusAttachments_v5_canon :=
  SwarmV5Geom.swarmV5Geom_torus_v5_canon_of_outward_stage1_and_stage2 hRes

end Poincare4DModern.Core
