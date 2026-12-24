-- AUTO-GENERATED W4 V5 PORT from `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusRound2Prod_03_Round2CapSeparation.lean`
-- by AGY #60 (`../tmp/port_torus_v5.py`). Targets `P1AStage4TorusAttachments_v5_canon`.

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_02_Stage2TubingEngine_V5
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Obligation 2B — Module 03: Round-2 Ambient Diffeomorphism Cap Separation & Exact-Dual Clearance
(`BKKPR15_16Stage4_SwarmTorusRound2Prod_03_Round2CapSeparation`)

Provides the Round-2 2D core-level separation engine targeting our bug-free
`SwarmRound2ExactCoreUpdateData S2` (Module `01B`) and bridging routed Stage-2 caps (Module `02`)
to exact contraction spheres (`Module 01A`):

1. **Exact-Dual Clearance Reductions (`ParTorusExactDualClearance`)**:
   - `swarm_round2Prod_parTorus_clear_exactDual_of_core_clear`: for EVERY lifted parallel Clifford
     torus `swarmLiftParTorus Qv hLift l sgn α ρ` (`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) and EVERY
     Round-2 B-cap `M_B` matching `swarmModelMeridianB` on `{1/2 ≤ ‖p.1‖}`, discharges neck and
     outer `w 1 = 0` slab clearance AUTOMATICALLY, reducing `Disjoint T (swarmRound2ExactDualCore Qv k M_B)`
     to pure 2D core avoidance `Disjoint T (Set.range M_B.disc.core)`!
   - `swarm_round2Prod_route_env_clear_exactDual_of_neck_and_core`: reduces route-envelope clearance
     `Disjoint R.env (swarmRound2ExactDualCore Qv k M_B)` to guide-box avoidance + fresh-torus
     2D-core avoidance!
   - `swarm_round2Prod_exactDualCore_of_diffeo_eq`: when `M_B k = (Qv.capSmooth k B).mapDiffeoRel (Ψ_B k)`
     with `Ψ_B k` fixing `{1/2 ≤ ‖p.1‖}` pointwise, identifies `swarmRound2ExactDualCore Qv k (M_B k)`
     verbatim with the fixed contraction neck + fixed model outer `w 1 = 0` slab + pushed 2D core
     `Ψ_B k '' Set.range (Qv.capSmooth k B).disc.core`!
2. **Bug-Free Ambient Diffeomorphism Round-2 Core Update (`ExactRound2DiffeoPushOff`)**:
   - `swarm_round2Prod_exactCoreUpdate_of_diffeos`: satisfiable exact-dual replacement of AGY #33's
     `swarm_twoRound_replaceTopCaps_of_diffeos`, automatically preserving `doublePoints.Finite` and
     `hMB_collar` and executing `swarm_round2Prod_replaceTopCaps_and_exactContraction` to output
     `(S2', M_B', D_round2)` directly satisfying `swarm_twoRound_torus_v4_canon_of_disjoint_spheres`!
3. **Guided 1D-Arc Ambient Push-Off & Finite Composition (`GuidedArcCapPushOff`)**:
   - `swarm_round2Prod_compose_diffeos`: composes any finite list of `SmoothDiffeo4D M` fixing a
     closed/arbitrary obstacle set `F_fix` pointwise into one `SmoothDiffeo4D M` fixing `F_fix`!
   - `swarm_round2Prod_cap_push_point_along_arc`: wraps `BKKPR17_18PushDownAndTube4D.exists_guidingArcPushDiffeo`
     to push a cap point `p ↦ q` along an arc in `U \ Z` while fixing `F_fix` (e.g. obstacle +
     boundary or outer half-collar) and `Z` pointwise and preserving `doublePoints`!
   - `swarm_round2Prod_capB_push_point_preserving_halfCollar`: specializes to Round-2 B-caps `M_B k`,
     automatically certifying `hMB_collar` verbatim!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Exact-Dual Clearance Reductions for Parallel Tori, Routes & Pushed B-Caps -/

section ParTorusExactDualClearance

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Automatic Neck & Outer-Slab Clearance**: For ANY lifted parallel Clifford torus
`swarmLiftParTorus Qv hLift l sgn α ρ` (`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`) and ANY Round-2 B-cap
`M_B` matching `swarmModelMeridianB` on `{1/2 ≤ ‖p.1‖}`, full clearance from
`swarmRound2ExactDualCore Qv k M_B` reduces to pure 2D core clearance from `Set.range M_B.disc.core`! -/
theorem swarm_round2Prod_parTorus_clear_exactDual_of_core_clear
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k l : Qv.Q.S.κ)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hMB_collar : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (hCore_clear :
      Disjoint
        ((swarmLiftParTorus Qv hLift l sgn
          (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
          swarmFullThickTorus4D)
        (Set.range M_B.disc.core)) :
    Disjoint
      ((swarmLiftParTorus Qv hLift l sgn
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
        swarmFullThickTorus4D)
      (swarmRound2ExactDualCore Qv k M_B) :=
  Disjoint.union_right
    (Disjoint.union_right
      (swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks Qv hLift k l sgn hα0 hα hρ0 hρ (1 / 16))
      (swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab Qv hLift k l M_B hMB_collar sgn hα0 hα hρ0 hρ))
    hCore_clear

/-- Route-envelope exact-dual clearance reduces to guide-box clearance + fresh-torus 2D-core clearance! -/
theorem swarm_round2Prod_route_env_clear_exactDual_of_neck_and_core
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmRound2CapPunctureRoute Qv hLift C)
    (k : Qv.Q.S.κ)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hMB_collar : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (hBox_clear : Disjoint (R.E '' close3GuideBox R.L R.R_cap R.ε_cap)
      (swarmRound2ExactDualCore Qv k M_B))
    (hTorus_core_clear : Disjoint
      ((swarmLiftParTorus Qv hLift R.l_t false
        (show |R.α| ≤ 1 / 16 by rw [abs_of_pos R.hα0]; linarith [R.hα]) R.hρ0
        (by linarith [R.hα, R.hρ])).torusMap '' swarmFullThickTorus4D)
      (Set.range M_B.disc.core)) :
    Disjoint R.env (swarmRound2ExactDualCore Qv k M_B) :=
  Disjoint.union_left hBox_clear
    (swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift k R.l_t M_B hMB_collar false
      R.hα0 R.hα R.hρ0 R.hρ hTorus_core_clear)

/-- Fixed model outer half-collar `w 1 = 0` slab at label `k` (independent of any interior push-off
`Ψ_B k` fixing `{1/2 ≤ ‖p.1‖}`!). -/
def swarmRound2ModelExactNeckAndSlab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) : Set M :=
  ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed
    (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) ∪
  ((Qv.Q.cornerChart k).chart.scaledEmbed ''
    (swarmModelMeridianB.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}))

/-- For ANY `Ψ_B : SmoothDiffeo4D M` fixing the outer half-collar `{1/2 ≤ ‖p.1‖}` of `Qv.capSmooth k B`
pointwise, `swarmRound2ExactDualCore` of the pushed B-cap splits cleanly into the FIXED model neck +
outer slab union the pushed 2D core `Ψ_B '' Set.range (Qv.capSmooth k B).disc.core`! -/
lemma swarm_round2Prod_exactDualCore_of_diffeo_eq
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    (Ψ_B : SmoothDiffeo4D M)
    (hΨ_K : Disjoint (Ψ_B '' Set.range (Qv.capSmooth k
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΨ_fix_half : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      Ψ_B ((Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing p) =
        (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing p) :
    let jB : PreparedCapIndex (Qv.Q.transverseSurface k) :=
      Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
    let hΨ_fix_bdy : ∀ p : attachingRegion,
        Ψ_B ((preparedCapBoundary (Qv.Q.transverseSurface k) jB).map p) =
          (preparedCapBoundary (Qv.Q.transverseSurface k) jB).map p := fun p => by
      rw [← (Qv.capSmooth k jB).disc.agrees_boundary p]
      exact hΨ_fix_half p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
    swarmRound2ExactDualCore Qv k ((Qv.capSmooth k jB).mapDiffeoRel Ψ_B hΨ_K hΨ_fix_bdy) =
      swarmRound2ModelExactNeckAndSlab Qv k ∪
        (Ψ_B '' Set.range (Qv.capSmooth k jB).disc.core) := by
  intro jB hΨ_fix_bdy
  unfold swarmRound2ExactDualCore swarmRound2ModelExactNeckAndSlab
  rw [SmoothCap4D.mapDiffeoRel_core_range_eq_v5]
  congr 1; congr 1
  ext y; constructor
  · rintro ⟨p, ⟨hp_half, hp_w1⟩, rfl⟩
    rw [SmoothCap4D.mapDiffeoRel_collar_eq_v5 _ _ _ _ hΨ_fix_half p hp_half,
      Qv.capSmooth_eq k jB, Qv.capB_matches_model_collar k p hp_half]
    exact ⟨swarmModelMeridianB.framing p, ⟨p, ⟨hp_half, hp_w1⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, ⟨hp_half, hp_w1⟩, rfl⟩, rfl⟩
    refine ⟨p, ⟨hp_half, hp_w1⟩, ?_⟩
    rw [SmoothCap4D.mapDiffeoRel_collar_eq_v5 _ _ _ _ hΨ_fix_half p hp_half,
      Qv.capSmooth_eq k jB, Qv.capB_matches_model_collar k p hp_half]

end ParTorusExactDualClearance

/-! ## Section 2: Bug-Free Ambient Diffeomorphism Round-2 Core Update -/

section ExactRound2DiffeoPushOff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Bug-Free Ambient Diffeomorphism Round-2 Cap Push-Off (`swarm_round2Prod_exactCoreUpdate_of_diffeos`)**:
Satisfiable exact-dual replacement of AGY #33's `swarm_twoRound_replaceTopCaps_of_diffeos`:
given an assembled Round-1 `S2`, per-top-cap ambient diffeomorphisms `Φ_AA, Φ_AB, Φ_BA, Φ_BB`
fixing attaching boundaries pointwise, and per-index B-cap ambient diffeomorphisms `Ψ_B k` fixing
the outer half-collar `{1/2 ≤ ‖p.1‖}` pointwise, builds a literal `SwarmRound2ExactCoreUpdateData S2`
and executes `swarm_round2Prod_replaceTopCaps_and_exactContraction` to output `(S2', M_B', D_round2)`
directly satisfying every hypothesis of `swarm_twoRound_torus_v4_canon_of_disjoint_spheres`! -/
theorem swarm_round2Prod_exactCoreUpdate_of_diffeos
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (S2 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill))
    (Φ_AA : ∀ k j, Fin (S2.GA k j).stage.toThickened.genus → SmoothDiffeo4D M)
    (Φ_AB : ∀ k j, Fin (S2.GA k j).stage.toThickened.genus → SmoothDiffeo4D M)
    (Φ_BA : ∀ k j, Fin (S2.GB k j).stage.toThickened.genus → SmoothDiffeo4D M)
    (Φ_BB : ∀ k j, Fin (S2.GB k j).stage.toThickened.genus → SmoothDiffeo4D M)
    (hΦ_AA_K : ∀ k j r, Disjoint (Φ_AA k j r '' Set.range ((S2.GA k j).childA r).disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΦ_AB_K : ∀ k j r, Disjoint (Φ_AB k j r '' Set.range ((S2.GA k j).childB r).disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΦ_BA_K : ∀ k j r, Disjoint (Φ_BA k j r '' Set.range ((S2.GB k j).childA r).disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΦ_BB_K : ∀ k j r, Disjoint (Φ_BB k j r '' Set.range ((S2.GB k j).childB r).disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΦ_AA_fix : ∀ k j r (p : attachingRegion),
      Φ_AA k j r (((S2.GA k j).stage.toThickened.basisA r).map p) =
        ((S2.GA k j).stage.toThickened.basisA r).map p)
    (hΦ_AB_fix : ∀ k j r (p : attachingRegion),
      Φ_AB k j r (((S2.GA k j).stage.toThickened.basisB r).map p) =
        ((S2.GA k j).stage.toThickened.basisB r).map p)
    (hΦ_BA_fix : ∀ k j r (p : attachingRegion),
      Φ_BA k j r (((S2.GB k j).stage.toThickened.basisA r).map p) =
        ((S2.GB k j).stage.toThickened.basisA r).map p)
    (hΦ_BB_fix : ∀ k j r (p : attachingRegion),
      Φ_BB k j r (((S2.GB k j).stage.toThickened.basisB r).map p) =
        ((S2.GB k j).stage.toThickened.basisB r).map p)
    (Ψ_B : Qv.Q.S.κ → SmoothDiffeo4D M)
    (hΨ_K : ∀ k, Disjoint (Ψ_B k '' Set.range (Qv.capSmooth k
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hΨ_fix_half : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      Ψ_B k ((Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing p) =
        (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing p)
    (hOwnBranch : ∀ k j,
      let ownA := (S1.T k).stage.toThickened.thickening ∪ (S2.GA k j).bodyCarrier
      let ownB := (S1.T k).stage.toThickened.thickening ∪ (S2.GB k j).bodyCarrier
      (∀ r, Disjoint (Φ_AA k j r '' swarmTwoRoundOpenCap ((S2.GA k j).childA r)) ownA) ∧
      (∀ r, Disjoint (Φ_AB k j r '' swarmTwoRoundOpenCap ((S2.GA k j).childB r)) ownA) ∧
      (∀ r, Disjoint (Φ_BA k j r '' swarmTwoRoundOpenCap ((S2.GB k j).childA r)) ownB) ∧
      (∀ r, Disjoint (Φ_BB k j r '' swarmTwoRoundOpenCap ((S2.GB k j).childB r)) ownB))
    (hOtherOwnBranchCore : ∀ k j,
      let otherA := (⋃ j' : {j' // j' ≠ j}, (S2.GA k j'.1).bodyCarrier) ∪
        (⋃ j', (S2.GB k j').bodyCarrier)
      let otherB := (⋃ j', (S2.GA k j').bodyCarrier) ∪
        (⋃ j' : {j' // j' ≠ j}, (S2.GB k j'.1).bodyCarrier)
      (∀ r, Disjoint (Φ_AA k j r '' Set.range ((S2.GA k j).childA r).disc.core) otherA) ∧
      (∀ r, Disjoint (Φ_AB k j r '' Set.range ((S2.GA k j).childB r).disc.core) otherA) ∧
      (∀ r, Disjoint (Φ_BA k j r '' Set.range ((S2.GB k j).childA r).disc.core) otherB) ∧
      (∀ r, Disjoint (Φ_BB k j r '' Set.range ((S2.GB k j).childB r).disc.core) otherB))
    (hForeignBodyCore : ∀ k m, m ≠ k → ∀ j,
      let bodyM := (S1.T m).stage.toThickened.thickening ∪
        (⋃ j', (S2.GA m j').bodyCarrier) ∪ (⋃ j', (S2.GB m j').bodyCarrier)
      (∀ r, Disjoint (Φ_AA k j r '' Set.range ((S2.GA k j).childA r).disc.core) bodyM) ∧
      (∀ r, Disjoint (Φ_AB k j r '' Set.range ((S2.GA k j).childB r).disc.core) bodyM) ∧
      (∀ r, Disjoint (Φ_BA k j r '' Set.range ((S2.GB k j).childA r).disc.core) bodyM) ∧
      (∀ r, Disjoint (Φ_BB k j r '' Set.range ((S2.GB k j).childB r).disc.core) bodyM))
    (hOwnCollarCore : ∀ k j,
      let ownC := (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf
      (∀ r, Disjoint (Φ_AA k j r '' Set.range ((S2.GA k j).childA r).disc.core) ownC) ∧
      (∀ r, Disjoint (Φ_AB k j r '' Set.range ((S2.GA k j).childB r).disc.core) ownC) ∧
      (∀ r, Disjoint (Φ_BA k j r '' Set.range ((S2.GB k j).childA r).disc.core) ownC) ∧
      (∀ r, Disjoint (Φ_BB k j r '' Set.range ((S2.GB k j).childB r).disc.core) ownC))
    (hForeignCollarCore : ∀ k m, m ≠ k → ∀ j,
      let forC := Set.range (Qv.Q.S.outerCollar m).collarMap
      (∀ r, Disjoint (Φ_AA k j r '' Set.range ((S2.GA k j).childA r).disc.core) forC) ∧
      (∀ r, Disjoint (Φ_AB k j r '' Set.range ((S2.GA k j).childB r).disc.core) forC) ∧
      (∀ r, Disjoint (Φ_BA k j r '' Set.range ((S2.GB k j).childA r).disc.core) forC) ∧
      (∀ r, Disjoint (Φ_BB k j r '' Set.range ((S2.GB k j).childB r).disc.core) forC))
    (hSmallA : ∀ k j,
      HasControlDiameter r (swarmGuidePieceRadius η_fill)
        ((S2.GA k j).bodyCarrier ∪
          ((⋃ r, Φ_AA k j r '' swarmTwoRoundOpenCap ((S2.GA k j).childA r)) ∪
           (⋃ r, Φ_AB k j r '' swarmTwoRoundOpenCap ((S2.GA k j).childB r)))))
    (hSmallB : ∀ k j,
      HasControlDiameter r (swarmGuidePieceRadius η_fill)
        ((S2.GB k j).bodyCarrier ∪
          ((⋃ r, Φ_BA k j r '' swarmTwoRoundOpenCap ((S2.GB k j).childA r)) ∪
           (⋃ r, Φ_BB k j r '' swarmTwoRoundOpenCap ((S2.GB k j).childB r)))))
    (hMB_small : ∀ k, HasControlDiameter r
      (chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
      (Ψ_B k '' Set.range (Qv.capSmooth k
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing))
    (hMB_collar_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Ψ_B k '' Set.range (Qv.capSmooth k
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core)
        (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hMB_whitney_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Ψ_B k '' Set.range (Qv.capSmooth k
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core)
        (Set.range (Qv.Q.S.whitney l).core))
    (hTor_clear_exact : ∀ k l j,
      let dualCore := swarmRound2ModelExactNeckAndSlab Qv k ∪
        (Ψ_B k '' Set.range (Qv.capSmooth k
          (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core)
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) dualCore)
    (hS2Body_clear_exact : ∀ k l j,
      let dualCore := swarmRound2ModelExactNeckAndSlab Qv k ∪
        (Ψ_B k '' Set.range (Qv.capSmooth k
          (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core)
      Disjoint (S2.GA l j).bodyCarrier dualCore ∧
      Disjoint (S2.GB l j).bodyCarrier dualCore)
    (hTopCore_clear_exact : ∀ k l j,
      let dualCore := swarmRound2ModelExactNeckAndSlab Qv k ∪
        (Ψ_B k '' Set.range (Qv.capSmooth k
          (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core)
      (∀ r, Disjoint (Φ_AA l j r '' Set.range ((S2.GA l j).childA r).disc.core) dualCore) ∧
      (∀ r, Disjoint (Φ_AB l j r '' Set.range ((S2.GA l j).childB r).disc.core) dualCore) ∧
      (∀ r, Disjoint (Φ_BA l j r '' Set.range ((S2.GB l j).childA r).disc.core) dualCore) ∧
      (∀ r, Disjoint (Φ_BB l j r '' Set.range ((S2.GB l j).childB r).disc.core) dualCore)) :
    ∃ (S2' : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill))
      (M_B' : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
      (D_round2 : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)),
      (∀ k j, (S2'.GA k j).bodyCarrier = (S2.GA k j).bodyCarrier) ∧
      (∀ k j, (S2'.GB k j).bodyCarrier = (S2.GB k j).bodyCarrier) ∧
      (∀ k, Set.range (D_round2 k).sphere.core = swarmRound2ExactSphereCore Qv k (M_B' k)) ∧
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Set.range (D_round2 k).sphere.core)) ∧
      (∀ k l,
        (∀ j, Disjoint (S2'.GA l j).carrier (Set.range (D_round2 k).sphere.core)) ∧
        (∀ j, Disjoint (S2'.GB l j).carrier (Set.range (D_round2 k).sphere.core))) := by
  let jB (k : Qv.Q.S.κ) : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  have hΨ_fix_bdy (k : Qv.Q.S.κ) (p : attachingRegion) :
      Ψ_B k ((preparedCapBoundary (Qv.Q.transverseSurface k) (jB k)).map p) =
        (preparedCapBoundary (Qv.Q.transverseSurface k) (jB k)).map p := by
    rw [← (Qv.capSmooth k (jB k)).disc.agrees_boundary p]
    exact hΨ_fix_half k p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
  let MB (k : Qv.Q.S.κ) := (Qv.capSmooth k (jB k)).mapDiffeoRel (Ψ_B k) (hΨ_K k) (hΨ_fix_bdy k)
  have hDualEq (k : Qv.Q.S.κ) :
      swarmRound2ExactDualCore Qv k (MB k) =
        swarmRound2ModelExactNeckAndSlab Qv k ∪
          (Ψ_B k '' Set.range (Qv.capSmooth k (jB k)).disc.core) :=
    swarm_round2Prod_exactDualCore_of_diffeo_eq Qv k (Ψ_B k) (hΨ_K k) (hΨ_fix_half k)
  let cAA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r : Fin (S2.GA k j).stage.toThickened.genus) :=
    ((S2.GA k j).childA r).mapDiffeoRel (Φ_AA k j r) (hΦ_AA_K k j r) (hΦ_AA_fix k j r)
  let cAB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r : Fin (S2.GA k j).stage.toThickened.genus) :=
    ((S2.GA k j).childB r).mapDiffeoRel (Φ_AB k j r) (hΦ_AB_K k j r) (hΦ_AB_fix k j r)
  let cBA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r : Fin (S2.GB k j).stage.toThickened.genus) :=
    ((S2.GB k j).childA r).mapDiffeoRel (Φ_BA k j r) (hΦ_BA_K k j r) (hΦ_BA_fix k j r)
  let cBB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (r : Fin (S2.GB k j).stage.toThickened.genus) :=
    ((S2.GB k j).childB r).mapDiffeoRel (Φ_BB k j r) (hΦ_BB_K k j r) (hΦ_BB_fix k j r)
  let U : SwarmRound2ExactCoreUpdateData
      (η_branch := swarmGuidePieceRadius η_fill)
      (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega)) S2 :=
    { AA' := cAA
      AB' := cAB
      BA' := cBA
      BB' := cBB
      hFinAA := fun k j r' =>
        (((S2.GA k j).childA r').mapDiffeoRel_doublePoints_eq_v5 _ _ _).symm ▸ S2.finiteAA k j r'
      hFinAB := fun k j r' =>
        (((S2.GA k j).childB r').mapDiffeoRel_doublePoints_eq_v5 _ _ _).symm ▸ S2.finiteAB k j r'
      hFinBA := fun k j r' =>
        (((S2.GB k j).childA r').mapDiffeoRel_doublePoints_eq_v5 _ _ _).symm ▸ S2.finiteBA k j r'
      hFinBB := fun k j r' =>
        (((S2.GB k j).childB r').mapDiffeoRel_doublePoints_eq_v5 _ _ _).symm ▸ S2.finiteBB k j r'
      hOwnBranch := fun k j =>
        ⟨fun r' => (((S2.GA k j).childA r').mapDiffeoRel_openCap_eq_v5 _ _ _).symm ▸ (hOwnBranch k j).1 r',
         fun r' => (((S2.GA k j).childB r').mapDiffeoRel_openCap_eq_v5 _ _ _).symm ▸ (hOwnBranch k j).2.1 r',
         fun r' => (((S2.GB k j).childA r').mapDiffeoRel_openCap_eq_v5 _ _ _).symm ▸ (hOwnBranch k j).2.2.1 r',
         fun r' => (((S2.GB k j).childB r').mapDiffeoRel_openCap_eq_v5 _ _ _).symm ▸ (hOwnBranch k j).2.2.2 r'⟩
      hOtherOwnBranchCore := fun k j =>
        ⟨fun r' => (((S2.GA k j).childA r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hOtherOwnBranchCore k j).1 r',
         fun r' => (((S2.GA k j).childB r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hOtherOwnBranchCore k j).2.1 r',
         fun r' => (((S2.GB k j).childA r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hOtherOwnBranchCore k j).2.2.1 r',
         fun r' => (((S2.GB k j).childB r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hOtherOwnBranchCore k j).2.2.2 r'⟩
      hForeignBodyCore := fun k m hmk j =>
        ⟨fun r' => (((S2.GA k j).childA r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hForeignBodyCore k m hmk j).1 r',
         fun r' => (((S2.GA k j).childB r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hForeignBodyCore k m hmk j).2.1 r',
         fun r' => (((S2.GB k j).childA r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hForeignBodyCore k m hmk j).2.2.1 r',
         fun r' => (((S2.GB k j).childB r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hForeignBodyCore k m hmk j).2.2.2 r'⟩
      hOwnCollarCore := fun k j =>
        ⟨fun r' => (((S2.GA k j).childA r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hOwnCollarCore k j).1 r',
         fun r' => (((S2.GA k j).childB r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hOwnCollarCore k j).2.1 r',
         fun r' => (((S2.GB k j).childA r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hOwnCollarCore k j).2.2.1 r',
         fun r' => (((S2.GB k j).childB r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hOwnCollarCore k j).2.2.2 r'⟩
      hForeignCollarCore := fun k m hmk j =>
        ⟨fun r' => (((S2.GA k j).childA r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hForeignCollarCore k m hmk j).1 r',
         fun r' => (((S2.GA k j).childB r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hForeignCollarCore k m hmk j).2.1 r',
         fun r' => (((S2.GB k j).childA r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hForeignCollarCore k m hmk j).2.2.1 r',
         fun r' => (((S2.GB k j).childB r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hForeignCollarCore k m hmk j).2.2.2 r'⟩
      hSmallA := fun k j => (hSmallA k j).mono (union_subset_union_right _
        (union_subset_union
          (iUnion_mono fun r' => (((S2.GA k j).childA r').mapDiffeoRel_openCap_eq_v5 _ _ _).subset)
          (iUnion_mono fun r' => (((S2.GA k j).childB r').mapDiffeoRel_openCap_eq_v5 _ _ _).subset)))
      hSmallB := fun k j => (hSmallB k j).mono (union_subset_union_right _
        (union_subset_union
          (iUnion_mono fun r' => (((S2.GB k j).childA r').mapDiffeoRel_openCap_eq_v5 _ _ _).subset)
          (iUnion_mono fun r' => (((S2.GB k j).childB r').mapDiffeoRel_openCap_eq_v5 _ _ _).subset)))
      M_B := MB
      hMB_collar := fun k p hp => by
        dsimp only [MB]
        rw [SmoothCap4D.mapDiffeoRel_collar_eq_v5 _ _ _ _ (hΨ_fix_half k) p hp,
          Qv.capSmooth_eq k (jB k), Qv.capB_matches_model_collar k p hp]
      hMB_small := fun k => by
        dsimp only [MB]; rw [SmoothCap4D.mapDiffeoRel_range_eq_v5]; exact hMB_small k
      hMB_collar_core := fun k l => by
        dsimp only [MB]; rw [SmoothCap4D.mapDiffeoRel_core_range_eq_v5]; exact hMB_collar_core k l
      hMB_whitney_core := fun k l => by
        dsimp only [MB]; rw [SmoothCap4D.mapDiffeoRel_core_range_eq_v5]; exact hMB_whitney_core k l
      hTor_clear_exact := fun k l j => by
        rw [hDualEq k]; exact hTor_clear_exact k l j
      hS2Body_clear_exact := fun k l j => by
        rw [hDualEq k]; exact hS2Body_clear_exact k l j
      hTopCore_clear_exact := fun k l j => by
        dsimp only; rw [hDualEq k]
        exact
          ⟨fun r' => (((S2.GA l j).childA r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hTopCore_clear_exact k l j).1 r',
           fun r' => (((S2.GA l j).childB r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hTopCore_clear_exact k l j).2.1 r',
           fun r' => (((S2.GB l j).childA r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hTopCore_clear_exact k l j).2.2.1 r',
           fun r' => (((S2.GB l j).childB r').mapDiffeoRel_core_range_eq_v5 _ _ _).symm ▸ (hTopCore_clear_exact k l j).2.2.2 r'⟩ }
  obtain ⟨S2', M_B', D_round2, hBA, hBB, -, -, hCore, hTor, hS2c⟩ :=
    swarm_round2Prod_replaceTopCaps_and_exactContraction S2 U
  exact ⟨S2', M_B', D_round2, hBA, hBB, hCore, hTor, hS2c⟩

end ExactRound2DiffeoPushOff

/-! ## Section 3: Guided 1D-Arc Ambient Push-Offs & Finite Composition Helpers -/

section GuidedArcCapPushOff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Compose a finite list of `SmoothDiffeo4D M` into a single `SmoothDiffeo4D M` preserving
pointwise fixation on any fixed set `F_fix ⊆ M`. -/
def swarm_round2Prod_compose_diffeos : List (SmoothDiffeo4D M) → SmoothDiffeo4D M
  | [] => SmoothDiffeo4D.refl M
  | φ :: rest => φ.trans (swarm_round2Prod_compose_diffeos rest)

lemma swarm_round2Prod_compose_diffeos_fixes
    (L : List (SmoothDiffeo4D M)) {F_fix : Set M}
    (hFix : ∀ φ ∈ L, ∀ x ∈ F_fix, φ x = x) :
    ∀ x ∈ F_fix, swarm_round2Prod_compose_diffeos L x = x := by
  induction L with
  | nil => intro x _; rfl
  | cons φ rest ih =>
    intro x hx
    change swarm_round2Prod_compose_diffeos rest (φ x) = x
    rw [hFix φ (by simp) x hx]
    exact ih (fun ψ hψ => hFix ψ (by simp [hψ])) x hx

lemma swarm_round2Prod_compose_diffeos_fixes_compl
    (L : List (SmoothDiffeo4D M)) {W : Set M}
    (hSupp : ∀ φ ∈ L, ∀ x ∉ W, φ x = x) :
    ∀ x ∉ W, swarm_round2Prod_compose_diffeos L x = x :=
  swarm_round2Prod_compose_diffeos_fixes L (F_fix := Wᶜ) hSupp

/-- **Guided 1D-Arc Ambient Cap Push-Off (`swarm_round2Prod_cap_push_point_along_arc`)**:
Wraps `BKKPR17_18PushDownAndTube4D.exists_guidingArcPushDiffeo`: given ANY `C : SmoothCap4D b`,
open `U`, closed `Z` with `IsSmooth2DTrace Z`, forbidden/fixed set `F_fix` containing `K_obs ∪ Set.range b.map`
and disjoint from `U \ Z`, and continuous path `α : Path p q` inside `U` (`p ≠ q`, `p, q ∉ Z`),
produces a global `φ : SmoothDiffeo4D M` fixing `F_fix` and `Z` pointwise and mapping `p ↦ q`,
together with the pushed cap `C' : SmoothCap4D b` preserving `doublePoints` verbatim! -/
theorem swarm_round2Prod_cap_push_point_along_arc
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {U Z F_fix : Set M}
    (hU : IsOpen U) (hZ_cl : IsClosed Z) (hZ_tr : IsSmooth2DTrace Z)
    (hK_sub : K_obs ⊆ F_fix) (hb_sub : Set.range b.map ⊆ F_fix)
    (hUF : Disjoint (U \ Z) F_fix)
    {p q : M} (hpq : p ≠ q) (hpZ : p ∉ Z) (hqZ : q ∉ Z)
    (α : Path p q) (hα_U : ∀ t : unitInterval, α t ∈ U) :
    ∃ (φ : SmoothDiffeo4D M) (W : Set M) (C' : SmoothCap4D b),
      IsOpen W ∧ W ⊆ U \ Z ∧
      (∀ x ∉ W, φ x = x) ∧
      (∀ x ∈ F_fix, φ x = x) ∧
      (∀ x ∈ Z, φ x = x) ∧
      φ p = q ∧
      Set.range C'.disc.framing = φ '' Set.range C.disc.framing ∧
      Set.range C'.disc.core = φ '' Set.range C.disc.core ∧
      C'.disc.doublePoints = C.disc.doublePoints := by
  obtain ⟨φ, W, hW_open, hW_sub, hφ_out, hφ_pq⟩ :=
    exists_guidingArcPushDiffeo hU hZ_cl hZ_tr hUF hpq hpZ hqZ α hα_U
  have hφ_fixF : ∀ x ∈ F_fix, φ x = x := fun x hx =>
    hφ_out x fun hxW => Set.disjoint_left.mp hUF (hW_sub hxW) hx
  have hφ_fixZ : ∀ x ∈ Z, φ x = x := fun x hx =>
    hφ_out x fun hxW => (hW_sub hxW).2 hx
  have hφ_K : Disjoint (φ '' Set.range C.disc.framing) K_obs := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hyC, rfl⟩ hyK
    have hfix : φ y = y := hφ_fixF y (hK_sub (by
      have hpre := hφ_fixF (φ y) (hK_sub hyK)
      exact φ.injective hpre ▸ hyK))
    rw [hfix] at hyK
    exact Set.disjoint_left.mp C.disc.disjoint_K hyC hyK
  have hφ_bdy : ∀ p : attachingRegion, φ (b.map p) = b.map p := fun p =>
    hφ_fixF (b.map p) (hb_sub ⟨p, rfl⟩)
  let C' := C.mapDiffeoRel φ hφ_K hφ_bdy
  exact ⟨φ, W, C', hW_open, hW_sub, hφ_out, hφ_fixF, hφ_fixZ, hφ_pq,
    SmoothCap4D.mapDiffeoRel_range_eq_v5 φ C hφ_K hφ_bdy,
    SmoothCap4D.mapDiffeoRel_core_range_eq_v5 φ C hφ_K hφ_bdy,
    SmoothCap4D.mapDiffeoRel_doublePoints_eq_v5 φ C hφ_K hφ_bdy⟩

/-- **Half-Collar-Preserving Guided-Arc Push-Off for Round-2 B-Caps**:
Pushes a point `p ↦ q` on a Round-2 B-cap `M_B` along a guiding arc in `U \ Z` while fixing BOTH
`K_obs` AND the entire outer half-collar `{1/2 ≤ ‖p.1‖}` pointwise, preserving `hMB_collar` verbatim! -/
theorem swarm_round2Prod_capB_push_point_preserving_halfCollar
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (M_B : SmoothCap4D b) {U Z : Set M}
    (hU : IsOpen U) (hZ_cl : IsClosed Z) (hZ_tr : IsSmooth2DTrace Z)
    (hDisj : Disjoint (U \ Z)
      (K_obs ∪ M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}))
    {p q : M} (hpq : p ≠ q) (hpZ : p ∉ Z) (hqZ : q ∉ Z)
    (α : Path p q) (hα_U : ∀ t : unitInterval, α t ∈ U) :
    ∃ (φ : SmoothDiffeo4D M) (M_B' : SmoothCap4D b),
      (∀ x ∈ Z, φ x = x) ∧
      φ p = q ∧
      (∀ r : StandardHandle, 1 / 2 ≤ ‖(r.1 : Euc 2)‖ → M_B'.disc.framing r = M_B.disc.framing r) ∧
      Set.range M_B'.disc.framing = φ '' Set.range M_B.disc.framing ∧
      Set.range M_B'.disc.core = φ '' Set.range M_B.disc.core ∧
      M_B'.disc.doublePoints = M_B.disc.doublePoints := by
  have hb_sub : Set.range b.map ⊆
      K_obs ∪ M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} := by
    rintro _ ⟨r, rfl⟩
    right
    refine ⟨r.1, ?_, M_B.disc.agrees_boundary r⟩
    change (1 / 2 : ℝ) ≤ ‖(r.1.1 : Euc 2)‖
    rw [mem_sphere_zero_iff_norm.mp r.2]; norm_num
  obtain ⟨φ, W, hW_open, hW_sub, hφ_out, hφ_pq⟩ :=
    exists_guidingArcPushDiffeo hU hZ_cl hZ_tr hDisj hpq hpZ hqZ α hα_U
  have hφ_fixF : ∀ x ∈ K_obs ∪ M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖},
      φ x = x := fun x hx =>
    hφ_out x fun hxW => Set.disjoint_left.mp hDisj (hW_sub hxW) hx
  have hφ_fixZ : ∀ x ∈ Z, φ x = x := fun x hx =>
    hφ_out x fun hxW => (hW_sub hxW).2 hx
  have hφ_K : Disjoint (φ '' Set.range M_B.disc.framing) K_obs := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hyC, rfl⟩ hyK
    have hfix : φ y = y := hφ_fixF y (Or.inl (by
      have hpre := hφ_fixF (φ y) (Or.inl hyK)
      exact φ.injective hpre ▸ hyK))
    rw [hfix] at hyK
    exact Set.disjoint_left.mp M_B.disc.disjoint_K hyC hyK
  have hφ_bdy : ∀ r : attachingRegion, φ (b.map r) = b.map r := fun r =>
    hφ_fixF (b.map r) (hb_sub ⟨r, rfl⟩)
  have hφ_half : ∀ r : StandardHandle, 1 / 2 ≤ ‖(r.1 : Euc 2)‖ →
      φ (M_B.disc.framing r) = M_B.disc.framing r := fun r hr =>
    hφ_fixF (M_B.disc.framing r) (Or.inr ⟨r, hr, rfl⟩)
  let M_B' := M_B.mapDiffeoRel φ hφ_K hφ_bdy
  exact ⟨φ, M_B', hφ_fixZ, hφ_pq,
    SmoothCap4D.mapDiffeoRel_collar_eq_v5 φ M_B hφ_K hφ_bdy hφ_half,
    SmoothCap4D.mapDiffeoRel_range_eq_v5 φ M_B hφ_K hφ_bdy,
    SmoothCap4D.mapDiffeoRel_core_range_eq_v5 φ M_B hφ_K hφ_bdy,
    SmoothCap4D.mapDiffeoRel_doublePoints_eq_v5 φ M_B hφ_K hφ_bdy⟩

end GuidedArcCapPushOff



end SwarmV5

end Poincare4DModern.Core
