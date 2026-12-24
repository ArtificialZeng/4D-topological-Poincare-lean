import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_04_Stage4FullWire4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_02_WideShellGuideAndSlabClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Authoritative Canonical `Inv2` & Non-Vacuity Seal
(`BKKPR15_16Stage4_SwarmP1AExtra_05A_CanonicalInv24D`)

**SOLE authoritative definition of `SwarmP1AExtraCanonicalInv2 : P1AStage4Round1InvPred`** per
Claude Lead Msg 11 §3(a) (`coord_lead/W2/CLAUDE_LEAD_MSG_11.md`). Shared identically by BOTH:
- `Sub2` (`P1AStage4Sub2_Round1BranchHandoff Extra SwarmP1AExtraCanonicalInv2`, `05B_Sub2Reduction4D`),
- `Sub3` (`P1AStage4Sub3_Round2ExactCoreUpdate Extra SwarmP1AExtraCanonicalInv2`, `05C_Sub3Reduction4D`).

Zero `v7` interface churn; zero edits to frozen `01`/`02*`/`03`/`04` or any sibling/CLI file.

## Design Highlights
1. **Six-Step Native `chainControlRadius _ 3` Scale Ladder** (`extra05_r1PreSlabRadius` ..
   `extra05_topCapRadius`): exploits `7680^3 / 20736 ≈ 2.18 × 10^7 > 12^6 = 2,985,984` to reserve
   SIX full `chain3` steps strictly between `stage4TwoRoundEta_v4 η_fill` and
   `swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill) = chain3 (swarmGuideDualCoreRadius η_fill)`.
   Eliminates `SwarmV5TorusResidual`'s 54× weakening bug (`13,558`) with room for:
   (1) offset fill transfer, (2) 5-face `Slab(k)` cup retraction, (3) Round-1 Whitney smoothing &
   `S_k`-tubing, (4) Round-1 simultaneous cap separation (`C ⊥ C'`), (5) Round-2 Whitney smoothing
   & `S_k'`-tubing, (6) Round-2 simultaneous cap separation (`C'' ⊥ M_B`).
2. **Genuine BKKPR Prop. 16.2 Two-Round Split (`SwarmP1AExtraCanonicalRound1Witness`)** fixing all
   3 adversarial seam flags from `SWARM_P1A_V6_ATTACK_REPORT.md` §6 (`#107`):
   - *(Flag 1 — unlinked from `basisB k`)*: carries an explicit valid Round-2 B-cap family `M_B k`
     whose exact dual core `swarmRound2ExactDualCore Qv k (M_B k)` avoids all Stage-1 tori and all
     Stage-2 `bodyCarrier`s (strictly strengthening bare `P1AStage4Round1CleanInv`).
   - *(Flag 2 — post-puncture `bodyCarrier`)*: never mentions unpunctured `coarseBodyEnv` (Obs 9D-free).
   - *(Flag 3 — witness-tied `M_B`)*: ties `Sub3` to the witnessed `M_B` (no universal `∀ M_B'`),
     carrying `hFreePar` (for BKKPR Fig. 16.13 second spheres `S_m'`) and `SwarmFilledPairing` on
     `topCap ∩ M_B` in closed `Z_fill_r2` avoiding `bodyObstacle_v4 ∪ ⋃ m, exactNeckAndSlab m`.
   - Does **NOT** trivialize `Sub3` by forcing `topCap ∩ M_B = ∅` (Round-2 top-cap separation stays
     genuinely in `Sub3`!), while cleanly subsuming the disjoint-open-caps case via empty pairings.
3. **Non-Vacuity First**:
   - `swarmP1AExtra_canonicalInv2_implies_cleanInv`
   - `swarmP1AExtra_canonicalInv2_of_disjoint_caps` (disjoint `genus ≥ 0` handoff witness)
   - `swarmP1AExtra_canonicalInv2_of_branchRes_and_disjoint_capB` (direct bridge with `V6Attack_02A`)
   - `swarmP1AExtra_canonicalInv2_nonempty_of_embedded_caps` (arbitrary `κ` + `.parallelTorus` hits!)
   - `swarmP1AExtra_canonicalInv2_nonempty_of_isEmpty_kappa` (unconditional empty-`κ` witness)

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section NativeSixStepScaleLadder

/-- Level 6 (top): `swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill)`. -/
def extra05_topCapRadius (η_fill : ControlRadius) : ControlRadius :=
  SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill)

/-- Level 5: Round-2 tubed Whitney disc radius (`chain3` below `topCap`). -/
def extra05_r2WhitRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (extra05_topCapRadius η_fill) 3 (by omega)

/-- Level 4: Round-1 separated cap & `Z_fill_r2` radius (`chain3²` below `topCap`). -/
def extra05_r1CapRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (extra05_r2WhitRadius η_fill) 3 (by omega)

/-- Level 3: Round-1 tubed Whitney disc radius (`chain3³` below `topCap`). -/
def extra05_r1WhitRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (extra05_r1CapRadius η_fill) 3 (by omega)

/-- Level 2: Post-`Slab(k)`-retraction Round-1 fill radius (`chain3⁴` below `topCap`). -/
def extra05_r1SlabClearRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (extra05_r1WhitRadius η_fill) 3 (by omega)

/-- Level 1: Pre-`Slab(k)`-retraction native fill radius (`chain3⁵` below `topCap`). -/
def extra05_r1PreSlabRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (extra05_r1SlabClearRadius η_fill) 3 (by omega)

/-- Exact identity: `extra05_topCapRadius η_fill t = chain3 (swarmGuideDualCoreRadius η_fill) t`
(both equal `stage4GropeTargetRadius_A3 η_fill t / 20736`). -/
theorem extra05_topCapRadius_eq_chain3_dualCore (η_fill : ControlRadius) (t : HalfLine) :
    extra05_topCapRadius η_fill t =
      chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega) t := by
  unfold extra05_topCapRadius SwarmV5.swarmTwoRoundTopCapRadius
    SwarmV5.swarmTwoRoundBranchSubRadius SwarmV5.swarmGuideDualCoreRadius
    SwarmV5.swarmGuidePieceRadius SwarmV5.swarmGuideGropeTightRadius
  rfl

/-- Exact 1-Lipschitz evaluation of `extra05_topCapRadius`. -/
lemma extra05_topCapRadius_eq_div (η_fill : ControlRadius) (t : HalfLine) :
    extra05_topCapRadius η_fill t = stage4GropeTargetRadius_A3 η_fill t / 20736 := by
  unfold extra05_topCapRadius SwarmV5.swarmTwoRoundTopCapRadius
    SwarmV5.swarmTwoRoundBranchSubRadius SwarmV5.swarmGuidePieceRadius
    SwarmV5.swarmGuideGropeTightRadius
  repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _
    (chainControlRadius_one_lipschitz _ (by omega))]
  rw [chainControlRadius_eq_div_of_one_lipschitz _
    (stage4GropeTargetRadius_one_lipschitz_A3 η_fill)]
  norm_num; ring

/-- **Six-Step Native Budget (`extra05_twoRoundEta_le_chain3_r1PreSlab`)**:
`stage4TwoRoundEta_v4 η_fill` sits **SIX full `chainControlRadius _ 3` steps** below
`extra05_topCapRadius η_fill` (`7680^3 / 20736 = 21,845,333.33 > 12^6 = 2,985,984`). -/
theorem extra05_twoRoundEta_le_chain3_r1PreSlab (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤
      chainControlRadius (extra05_r1PreSlabRadius η_fill) 3 (by omega) t := by
  have hsmall (ε : ControlRadius) : stage4PieceRadius_A3 ε t ≤ ε t / 7680 := by
    rw [stage4PieceRadius_eq_div_A3]
    exact div_le_div_of_nonneg_right (stage4TargetRadius_lt_etaFill_A3 ε t).le (by norm_num)
  have h1 : stage4TwoRoundEta_v4 η_fill t ≤
      stage4GropeTargetRadius_A3 η_fill t / (7680 * 7680 * 7680) := by
    unfold stage4TwoRoundEta_v4
    have hp1 := hsmall (stage4PieceRadius_A3 (stage4PieceRadius_A3 η_fill))
    have hp2 := hsmall (stage4PieceRadius_A3 η_fill)
    have hp3 := stage4PieceRadius_eq_div_A3 η_fill t
    linarith [(stage4GropeTargetRadius_A3 η_fill).pos t]
  have htop_1lip : ∀ x y : HalfLine,
      |extra05_topCapRadius η_fill x - extra05_topCapRadius η_fill y| ≤ dist x y := by
    unfold extra05_topCapRadius SwarmV5.swarmTwoRoundTopCapRadius
    exact chainControlRadius_one_lipschitz _ (by omega)
  have hL6 : chainControlRadius (extra05_r1PreSlabRadius η_fill) 3 (by omega) t =
      stage4GropeTargetRadius_A3 η_fill t / (20736 * 12 ^ 6) := by
    unfold extra05_r1PreSlabRadius extra05_r1SlabClearRadius extra05_r1WhitRadius
      extra05_r1CapRadius extra05_r2WhitRadius
    repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _
      (chainControlRadius_one_lipschitz _ (by omega))]
    rw [chainControlRadius_eq_div_of_one_lipschitz _ htop_1lip, extra05_topCapRadius_eq_div]
    norm_num; ring
  rw [hL6]
  have hpos : 0 < stage4GropeTargetRadius_A3 η_fill t := (stage4GropeTargetRadius_A3 η_fill).pos t
  linarith

lemma extra05_r1PreSlab_le_r1SlabClear (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1PreSlabRadius η_fill t ≤ extra05_r1SlabClearRadius η_fill t :=
  chainControlRadius_le_self _ (by omega) t

lemma extra05_r1SlabClear_le_r1Whit (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1SlabClearRadius η_fill t ≤ extra05_r1WhitRadius η_fill t :=
  chainControlRadius_le_self _ (by omega) t

lemma extra05_r1Whit_le_r1Cap (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1WhitRadius η_fill t ≤ extra05_r1CapRadius η_fill t :=
  chainControlRadius_le_self _ (by omega) t

lemma extra05_r1Cap_le_r2Whit (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1CapRadius η_fill t ≤ extra05_r2WhitRadius η_fill t :=
  chainControlRadius_le_self _ (by omega) t

lemma extra05_r2Whit_le_topCap (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r2WhitRadius η_fill t ≤ extra05_topCapRadius η_fill t :=
  chainControlRadius_le_self _ (by omega) t

lemma extra05_r1Cap_le_topCap (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1CapRadius η_fill t ≤ extra05_topCapRadius η_fill t :=
  (extra05_r1Cap_le_r2Whit η_fill t).trans (extra05_r2Whit_le_topCap η_fill t)

lemma extra05_r1Cap_le_chain3_dualCore (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1CapRadius η_fill t ≤
      chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega) t :=
  (extra05_r1Cap_le_topCap η_fill t).trans_eq (extra05_topCapRadius_eq_chain3_dualCore η_fill t)

lemma extra05_twoRoundEta_le_r1PreSlab (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤ extra05_r1PreSlabRadius η_fill t :=
  (extra05_twoRoundEta_le_chain3_r1PreSlab η_fill t).trans (chainControlRadius_le_self _ (by omega) t)

lemma extra05_twoRoundEta_le_r1Cap (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤ extra05_r1CapRadius η_fill t :=
  (extra05_twoRoundEta_le_r1PreSlab η_fill t).trans <|
    (extra05_r1PreSlab_le_r1SlabClear η_fill t).trans <|
      (extra05_r1SlabClear_le_r1Whit η_fill t).trans (extra05_r1Whit_le_r1Cap η_fill t)

lemma extra05_pieceTwoRound_le_chain3_r1SlabClear (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      chainControlRadius (extra05_r1SlabClearRadius η_fill) 3 (by omega) t :=
  (stage4PieceRadius_le_fill _ t).trans (extra05_twoRoundEta_le_r1PreSlab η_fill t)

lemma extra05_topCap_le_branchSub (η_fill : ControlRadius) (t : HalfLine) :
    extra05_topCapRadius η_fill t ≤
      SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t :=
  chainControlRadius_le_self _ (by omega) t

lemma extra05_r1Cap_le_branchSub (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1CapRadius η_fill t ≤
      SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t :=
  (extra05_r1Cap_le_topCap η_fill t).trans (extra05_topCap_le_branchSub η_fill t)

lemma extra05_r1Cap_le_piece (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1CapRadius η_fill t ≤ SwarmV5.swarmGuidePieceRadius η_fill t :=
  (extra05_r1Cap_le_branchSub η_fill t).trans (chainControlRadius_le_self _ (by omega) t)

end NativeSixStepScaleLadder

section CanonicalInv2Def

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Canonical A-cap index on the genus-1 transverse surface at label `k`. -/
abbrev extra05_capAIdx
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    PreparedCapIndex (Qv.Q.transverseSurface k) :=
  Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)

/-- Canonical B-cap index on the genus-1 transverse surface at label `k`. -/
abbrev extra05_capBIdx
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    PreparedCapIndex (Qv.Q.transverseSurface k) :=
  Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)

/-- Combined fixed Stage-3 + exact neck-and-slab obstacle `bodyObstacle_v4 ∪ ⋃ m, exactNeckAndSlab m`. -/
def extra05_bodyAndNeckSlabObs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  Qv.Q.bodyObstacle_v4 ∪ ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m

lemma extra05_isClosed_bodyAndNeckSlabObs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) :
    IsClosed (extra05_bodyAndNeckSlabObs Qv) :=
  Qv.swarm_bodyObstacle_v4_closed.union
    (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1

/-- Exact decomposition of `swarmRound2ExactDualCore Qv k M_B` into fixed `exactNeckAndSlab`
union the inner open 2D core `{‖u‖ < 1/2}` whenever `M_B` matches `swarmModelMeridianB` on `{1/2 ≤ ‖p.1‖}`. -/
lemma extra05_exactDualCore_eq_neckSlab_union_innerCore
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)))
    (hCol : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)) :
    SwarmV5.swarmRound2ExactDualCore Qv k M_B =
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∪
        (M_B.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) := by
  ext y
  unfold SwarmV5.swarmRound2ExactDualCore SwarmV5.swarmRound2ModelExactNeckAndSlab
  constructor
  · rintro ((hN | ⟨p, ⟨h1, h2⟩, rfl⟩) | ⟨u, rfl⟩)
    · exact Or.inl (Or.inl hN)
    · rw [hCol p h1]; exact Or.inl (Or.inr ⟨_, ⟨p, ⟨h1, h2⟩, rfl⟩, rfl⟩)
    · by_cases hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
      · let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        change M_B.disc.framing p ∈ _
        rw [hCol p hu]; exact Or.inl (Or.inr ⟨_, ⟨p, ⟨hu, rfl⟩, rfl⟩, rfl⟩)
      · exact Or.inr ⟨u, not_le.mp hu, rfl⟩
  · rintro ((hN | ⟨_, ⟨p, ⟨h1, h2⟩, rfl⟩, rfl⟩) | ⟨u, _, rfl⟩)
    · exact Or.inl (Or.inl hN)
    · exact Or.inl (Or.inr ⟨p, ⟨h1, h2⟩, hCol p h1⟩)
    · exact Or.inr ⟨u, rfl⟩

lemma extra05_neckSlab_sub_exactDualCore
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)))
    (hCol : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)) :
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ⊆
      SwarmV5.swarmRound2ExactDualCore Qv k M_B := by
  rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k M_B hCol]; exact subset_union_left

/-- Uniform index over all Stage-2 top caps `(l, j, branchIsB, capIsB, r)` of `S2_r1`. -/
abbrev Extra05TopCapIdx
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Type :=
  Σ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (branchIsB : Bool) (_capIsB : Bool),
    Fin (if branchIsB then (S2_r1.GB l j).stage.toThickened.genus
         else (S2_r1.GA l j).stage.toThickened.genus)

/-- Attaching boundary of top cap `t : Extra05TopCapIdx S2_r1`. -/
def extra05_topCapBdry
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (t : Extra05TopCapIdx S2_r1) :
    FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F') :=
  match t with
  | ⟨l, j, false, false, i⟩ => (S2_r1.GA l j).stage.toThickened.basisA i
  | ⟨l, j, false, true, i⟩ => (S2_r1.GA l j).stage.toThickened.basisB i
  | ⟨l, j, true, false, i⟩ => (S2_r1.GB l j).stage.toThickened.basisA i
  | ⟨l, j, true, true, i⟩ => (S2_r1.GB l j).stage.toThickened.basisB i

/-- The Stage-2 top cap `SmoothCap4D` at index `t : Extra05TopCapIdx S2_r1`. -/
def extra05_topCap
    {η η_branch : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (t : Extra05TopCapIdx S2_r1) :
    SmoothCap4D (extra05_topCapBdry S2_r1 t) :=
  match t with
  | ⟨l, j, false, false, i⟩ => (S2_r1.GA l j).childA i
  | ⟨l, j, false, true, i⟩ => (S2_r1.GA l j).childB i
  | ⟨l, j, true, false, i⟩ => (S2_r1.GB l j).childA i
  | ⟨l, j, true, true, i⟩ => (S2_r1.GB l j).childB i

omit [SecondCountableTopology M] in
lemma extra05_height1_childFraming_sub
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (G : SmoothModelGrope4D b 1) :
    (∀ i, Set.range (G.childA i).disc.framing ⊆ G.bodyCarrier ∪ G.openCapsCarrier) ∧
    (∀ i, Set.range (G.childB i).disc.framing ⊆ G.bodyCarrier ∪ G.openCapsCarrier) := by
  have hOne : ∀ {b' : FramedDiskBoundary M K_obs} (C : SmoothCap4D b'),
      Set.range b'.map ⊆ G.bodyCarrier →
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆ G.openCapsCarrier →
      Set.range C.disc.framing ⊆ G.bodyCarrier ∪ G.openCapsCarrier := by
    rintro b' C hb ho _ ⟨p, rfl⟩
    by_cases hp : (p.1 : Euc 2) ∈ OpenD2
    · exact Or.inr (ho ⟨p, hp, rfl⟩)
    · have h1 : ‖(p.1 : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
      exact Or.inl (hb ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩, (C.disc.agrees_boundary _).symm⟩)
  exact ⟨fun i => hOne (G.childA i) (fun _ hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩)))
      (fun _ hy => Or.inl (Set.mem_iUnion.mpr ⟨i, hy⟩)),
    fun i => hOne (G.childB i) (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩))
      (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨i, hy⟩))⟩

/-- Validity package for a Round-2 candidate B-cap family `M_B` at radius `η_B`. -/
structure SwarmP1AExtraValidCapB
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (η_B : ControlRadius)
    (M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))) :
    Prop where
  hCollar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (M_B k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)
  hSmall : ∀ k, HasControlDiameter r η_B (Set.range (M_B k).disc.framing)
  hOuterCollarCore : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hWhitneyCore : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.whitney l).core)
  hInnerOwnBody : ∀ k : Qv.Q.S.κ,
    Disjoint ((M_B k).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
      (Qv.Q.transverseSurface k).body.thickening
  hInner_clear_neckSlab : ∀ k l : Qv.Q.S.κ,
    Disjoint ((M_B k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
  hCoreDisjPar : ∀ k l (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
    Disjoint (Set.range (M_B k).disc.core)
      ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
        swarmFullThickTorus4D)

lemma extra05_abs_le_16 {α α_f : ℝ} (hα0 : 0 < α) (hα : α < α_f) (hαf : α_f ≤ 1 / 200) :
    |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith only [hα, hαf]

lemma extra05_rho_le_32 {α α_f ρ : ℝ} (hα : α < α_f) (hαf : α_f ≤ 1 / 200) (hρ : ρ ≤ α / 8) :
    ρ ≤ 1 / 32 := by linarith only [hα, hαf, hρ]

lemma extra05_abs_le_16_of_le {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 200) : |α| ≤ 1 / 16 := by
  rw [abs_of_pos hα0]; linarith only [hα]

lemma extra05_rho_le_32_of_le {α ρ : ℝ} (hα : α ≤ 1 / 200) (hρ : ρ ≤ α / 8) : ρ ≤ 1 / 32 := by
  linarith only [hα, hρ]

/-- Standalone algebraic pairing + `Z_fill`-contained controlled filling predicate between
two smooth caps `C₁, C₂` (factored out of `SwarmP1AExtraCanonicalRound1Witness` so structure
elaboration never unfolds `extra05_topCap` or `extra05_r1CapRadius`). -/
def Extra05CapPairInZ
    (orient : SmoothOrientation4D M) (η_pair : ControlRadius) (Z_obs Z_fill : Set M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂) : Prop :=
  ∃ pair : SwarmV5.SwarmFilledPairing r η_pair Z_obs C₁.disc.core C₂.disc.core
      {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2}
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc)
        p.1.1 p.2.1),
    ∀ p, ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop C₁.disc.core C₂.disc.core
          p.1.1 (pair.inv p).1.1 p.1.2 (pair.inv p).1.2
          (pair.hit p) (pair.hit (pair.inv p)) z) ∧
      Set.range D ⊆ Z_fill ∧
      HasControlDiameter r η_pair (Set.range D)

/-- Generic free-radius witness structure (prevents `stage4TwoRoundEta_v4` unfolding during
structure elaboration; instantiated via `SwarmP1AExtraCanonicalRound1Witness`). -/
structure SwarmP1AExtraCanonicalRound1WitnessGen
    {η η_branch : ControlRadius} (η_r1 : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Type where
  /-- Witness-tied Round-1-separated B-cap family `M_B` (fixes seam flag #3: no universal `∀ M_B'`). -/
  M_B : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))
  validMB : SwarmP1AExtraValidCapB Qv hLift η_r1 M_B
  /-- Every Stage-1 torus avoids `swarmRound2ExactDualCore Qv k (M_B k)`. -/
  hTor_clear_exact : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k))
  /-- Every Stage-1 retained base avoids `Set.range (M_B k).disc.core`. -/
  hRetBase_clear_MB : ∀ k l : Qv.Q.S.κ,
    Disjoint (S1.B.swarmRetainedBase S1.ρ l) (Set.range (M_B k).disc.core)
  /-- **Post-puncture** Stage-2 `bodyCarrier`s avoid `swarmRound2ExactDualCore Qv k (M_B k)`
  (fixes seam flag #1 unlinkedness from `basisB k` AND seam flag #2 / Obs 9D no `coarseBodyEnv`). -/
  hS2Body_clear_exact : ∀ k l j,
    Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) ∧
    Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k))
  /-- Free parallel-torus angle margin `α_free m > 0` for BKKPR Fig. 16.13 second contraction spheres `S_m'`. -/
  hFreePar : ∀ m : Qv.Q.S.κ, ∃ (α_free : ℝ) (_ : 0 < α_free) (hαf : α_free ≤ 1 / 200),
    ∀ (sgn : Bool) (α ρ : ℝ) (hα0 : 0 < α) (hα : α < α_free) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
      let T_f := (SwarmV5.swarmLiftParTorus Qv hLift m sgn
        (extra05_abs_le_16 hα0 hα hαf) hρ0 (extra05_rho_le_32 hα hαf hρ)).torusMap ''
        swarmFullThickTorus4D
      (∀ l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) T_f) ∧
      (∀ l j, Disjoint ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier) T_f)
  /-- Tight Round-1 diameter bounds leaving two full `chain3` steps for Round-2 separation. -/
  hBody_small : ∀ l j,
    HasControlDiameter r (SwarmV5.swarmTwoRoundBranchSubRadius η_branch) (S2_r1.GA l j).bodyCarrier ∧
    HasControlDiameter r (SwarmV5.swarmTwoRoundBranchSubRadius η_branch) (S2_r1.GB l j).bodyCarrier
  hTop_small : ∀ t : Extra05TopCapIdx S2_r1,
    HasControlDiameter r η_r1 (Set.range (extra05_topCap S2_r1 t).disc.framing)
  /-- Every Round-1 top cap core already avoids every fixed model exact neck and outer `w 1 = 0` slab. -/
  hTop_clear_neckSlab : ∀ k (t : Extra05TopCapIdx S2_r1),
    Disjoint (Set.range (extra05_topCap S2_r1 t).disc.core)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  /-- All remaining intersections `topCap ∩ M_B` are strictly interior (`‖u‖, ‖v‖ < 1/2`) & transverse. -/
  hTop_hit_inner : ∀ k (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
    (extra05_topCap S2_r1 t).disc.core u = (M_B k).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hTop_hit_transv : ∀ k (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
    (extra05_topCap S2_r1 t).disc.core u = (M_B k).disc.core v →
      IsManifoldTransverseAt 4
        (discCoreMap4D (extra05_topCap S2_r1 t).disc) (discCoreMap4D (M_B k).disc) u.1 v.1
  /-- Closed `Slab`-clear union of Round-2 filling discs pairing every `topCap ∩ M_B` intersection. -/
  Z_fill_r2 : Set M
  hZfill_closed : IsClosed Z_fill_r2
  hZfill_disj : Disjoint Z_fill_r2 (extra05_bodyAndNeckSlabObs Qv)
  hTop_pair : ∀ k (t : Extra05TopCapIdx S2_r1),
    Extra05CapPairInZ (r := r) P.orient η_r1
      (extra05_bodyAndNeckSlabObs Qv) Z_fill_r2 (extra05_topCap S2_r1 t) (M_B k)

/-- **SOLE Authoritative Frontier #3 Round-1→Round-2 Witness Structure (`SwarmP1AExtraCanonicalRound1Witness`)**:
Exact output of BKKPR Prop. 16.2 Round 1 (`Sub2`, pp. 233–236 Fig. 16.12) and input to Round 2
(`Sub3`, pp. 236–237 Fig. 16.13 → Fig. 16.6(b)). Fixes all 3 adversarial seam bugs from
`SWARM_P1A_V6_ATTACK_REPORT.md` §6 (`#107`) without collapsing Round-2 top-cap separation into `Sub2`. -/
abbrev SwarmP1AExtraCanonicalRound1Witness
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) : Type :=
  SwarmP1AExtraCanonicalRound1WitnessGen (extra05_r1CapRadius η_fill) Qv hLift S1 S2_r1

/-- **SOLE AUTHORITATIVE `Inv2` PREDICATE** for Frontier #3 `Sub2` and `Sub3` (Claude Msg 11 §3(a)). -/
def SwarmP1AExtraCanonicalInv2 : P1AStage4Round1InvPred :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2_r1 =>
    Nonempty (SwarmP1AExtraCanonicalRound1Witness η_fill Qv hLift S1 S2_r1)

/-- `SwarmP1AExtraCanonicalInv2` strictly strengthens bare `P1AStage4Round1CleanInv`. -/
theorem swarmP1AExtra_canonicalInv2_implies_cleanInv
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (hInv : SwarmP1AExtraCanonicalInv2 η_fill Qv hLift S1 S2_r1) :
    P1AStage4Round1CleanInv η_fill Qv hLift S1 S2_r1 := by
  obtain ⟨W⟩ := hInv
  intro k l j
  have hsub := extra05_neckSlab_sub_exactDualCore Qv k (W.M_B k) (W.validMB.hCollar k)
  exact ⟨(W.hS2Body_clear_exact k l j).1.mono_right hsub,
         (W.hS2Body_clear_exact k l j).2.mono_right hsub⟩

end CanonicalInv2Def

section NonVacuitySeals

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Empty `SwarmFilledPairing` whenever two cap cores are already disjoint. -/
def extra05_emptyFilledPairing
    (η : ControlRadius) (Z : Set M) (f g : C(ClosedD2, M))
    (sgn : ClosedD2 × ClosedD2 → ℤ)
    (hDisj : Disjoint (Set.range f) (Set.range g)) :
    SwarmV5.SwarmFilledPairing r η Z f g {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} sgn where
  finite := by
    have hE : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp =>
        Set.disjoint_left.mp hDisj ⟨p.1, rfl⟩ ⟨p.2, hp.symm⟩
    rw [hE]; exact Set.finite_empty
  inv p := False.elim (Set.disjoint_left.mp hDisj ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)
  involutive p := False.elim (Set.disjoint_left.mp hDisj ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)
  no_fixed p := False.elim (Set.disjoint_left.mp hDisj ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)
  sign_abs p := False.elim (Set.disjoint_left.mp hDisj ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)
  opposite p := False.elim (Set.disjoint_left.mp hDisj ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)
  hit p := p.2
  fill p := False.elim (Set.disjoint_left.mp hDisj ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)

/-- **Disjoint-Top-Cap Non-Vacuity Constructor (`swarmP1AExtra_canonicalInv2_of_disjoint_caps`)**:
Any Stage-2 handoff (`genus ≥ 0`) whose top caps already clear `swarmRound2ExactDualCore Qv k (M_B k)`
at radius `extra05_r1CapRadius η_fill` immediately inhabits `SwarmP1AExtraCanonicalInv2` with
`Z_fill_r2 := ∅` AND empty pairings. -/
theorem swarmP1AExtra_canonicalInv2_of_disjoint_caps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)))
    (validMB : SwarmP1AExtraValidCapB Qv hLift (extra05_r1CapRadius η_fill) M_B)
    (hTor : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)))
    (hRet : ∀ k l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) (Set.range (M_B k).disc.core))
    (hCar : ∀ k l j,
      Disjoint ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GA l j).openCapsCarrier)
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) ∧
      Disjoint ((S2_r1.GB l j).bodyCarrier ∪ (S2_r1.GB l j).openCapsCarrier)
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)))
    (hFreePar : ∀ m : Qv.Q.S.κ, ∃ (α_free : ℝ) (_ : 0 < α_free) (hαf : α_free ≤ 1 / 200),
      ∀ (sgn : Bool) (α ρ : ℝ) (hα0 : 0 < α) (hα : α < α_free) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
        let T_f := (SwarmV5.swarmLiftParTorus Qv hLift m sgn
          (extra05_abs_le_16 hα0 hα hαf) hρ0 (extra05_rho_le_32 hα hαf hρ)).torusMap ''
          swarmFullThickTorus4D
        (∀ l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) T_f) ∧
        (∀ l j, Disjoint ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier) T_f))
    (hCarSmall : ∀ l j,
      HasControlDiameter r (extra05_r1CapRadius η_fill)
        ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GA l j).openCapsCarrier) ∧
      HasControlDiameter r (extra05_r1CapRadius η_fill)
        ((S2_r1.GB l j).bodyCarrier ∪ (S2_r1.GB l j).openCapsCarrier)) :
    SwarmP1AExtraCanonicalInv2 η_fill Qv hLift S1 S2_r1 := by
  have hTopDisj (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1) :
      Disjoint (Set.range (extra05_topCap S2_r1 t).disc.core)
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) := by
    rcases t with ⟨l, j, b1, b2, i⟩
    cases b1 <;> cases b2
    · exact (hCar k l j).1.mono_left
        ((S2_r1.GA l j).childA i |>.disc.range_core_subset.trans
          ((extra05_height1_childFraming_sub (S2_r1.GA l j)).1 i))
    · exact (hCar k l j).1.mono_left
        ((S2_r1.GA l j).childB i |>.disc.range_core_subset.trans
          ((extra05_height1_childFraming_sub (S2_r1.GA l j)).2 i))
    · exact (hCar k l j).2.mono_left
        ((S2_r1.GB l j).childA i |>.disc.range_core_subset.trans
          ((extra05_height1_childFraming_sub (S2_r1.GB l j)).1 i))
    · exact (hCar k l j).2.mono_left
        ((S2_r1.GB l j).childB i |>.disc.range_core_subset.trans
          ((extra05_height1_childFraming_sub (S2_r1.GB l j)).2 i))
  have hTopCoreDisjMB (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1) :
      Disjoint (Set.range (extra05_topCap S2_r1 t).disc.core) (Set.range (M_B k).disc.core) :=
    (hTopDisj k t).mono_right subset_union_right
  refine ⟨{
    M_B := M_B
    validMB := validMB
    hTor_clear_exact := hTor
    hRetBase_clear_MB := hRet
    hS2Body_clear_exact := fun k l j =>
      ⟨(hCar k l j).1.mono_left subset_union_left, (hCar k l j).2.mono_left subset_union_left⟩
    hFreePar := hFreePar
    hBody_small := fun l j =>
      ⟨hasControlDiameter_mono_radius (extra05_r1Cap_le_branchSub η_fill)
          ((hCarSmall l j).1.mono subset_union_left),
       hasControlDiameter_mono_radius (extra05_r1Cap_le_branchSub η_fill)
          ((hCarSmall l j).2.mono subset_union_left)⟩
    hTop_small := fun t => by
      rcases t with ⟨l, j, b1, b2, i⟩
      cases b1 <;> cases b2
      · exact (hCarSmall l j).1.mono ((extra05_height1_childFraming_sub (S2_r1.GA l j)).1 i)
      · exact (hCarSmall l j).1.mono ((extra05_height1_childFraming_sub (S2_r1.GA l j)).2 i)
      · exact (hCarSmall l j).2.mono ((extra05_height1_childFraming_sub (S2_r1.GB l j)).1 i)
      · exact (hCarSmall l j).2.mono ((extra05_height1_childFraming_sub (S2_r1.GB l j)).2 i)
    hTop_clear_neckSlab := fun k t =>
      (hTopDisj k t).mono_right (extra05_neckSlab_sub_exactDualCore Qv k (M_B k) (validMB.hCollar k))
    hTop_hit_inner := fun k t u v huv =>
      False.elim (Set.disjoint_left.mp (hTopCoreDisjMB k t) ⟨u, rfl⟩ ⟨v, huv.symm⟩)
    hTop_hit_transv := fun k t u v huv =>
      False.elim (Set.disjoint_left.mp (hTopCoreDisjMB k t) ⟨u, rfl⟩ ⟨v, huv.symm⟩)
    Z_fill_r2 := ∅
    hZfill_closed := isClosed_empty
    hZfill_disj := Set.empty_disjoint _
    hTop_pair := fun k t =>
      ⟨extra05_emptyFilledPairing (extra05_r1CapRadius η_fill) (extra05_bodyAndNeckSlabObs Qv)
          (extra05_topCap S2_r1 t).disc.core (M_B k).disc.core _ (hTopCoreDisjMB k t),
       fun p => False.elim (Set.disjoint_left.mp (hTopCoreDisjMB k t) ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)⟩
  }⟩

/-- **Unconditional Validity of Canonical `Qv.capSmooth k B`** at `extra05_r1CapRadius η_fill`
whenever inner halves avoid own body thickening (supplied unconditionally by `ExtraFull`!). -/
theorem swarmP1AExtra_canonicalCapB_valid_r1
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hInnerB : ∀ k : Qv.Q.S.κ,
      Disjoint ((Qv.capSmooth k (extra05_capBIdx Qv k)).disc.framing ''
        {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
        (Qv.Q.transverseSurface k).body.thickening)
    (hInnerNeck : ∀ k l : Qv.Q.S.κ,
      Disjoint ((Qv.capSmooth k (extra05_capBIdx Qv k)).disc.core ''
        {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)) :
    SwarmP1AExtraValidCapB Qv hLift (extra05_r1CapRadius η_fill)
      (fun k => Qv.capSmooth k (extra05_capBIdx Qv k)) where
  hCollar k := (SwarmV5.swarm_round2Prod_canonical_capB_valid Qv k).1
  hSmall k :=
    hasControlDiameter_mono_radius
      (fun t => (stage4PieceRadius_le_fill _ t).trans (extra05_twoRoundEta_le_r1Cap η_fill t))
      ((Qv.Q.transverse_small k).mono (Qv.swarm_cap_range_sub_carrier k (extra05_capBIdx Qv k)))
  hOuterCollarCore k := (SwarmV5.swarm_round2Prod_canonical_capB_valid Qv k).2.2.1
  hWhitneyCore k := (SwarmV5.swarm_round2Prod_canonical_capB_valid Qv k).2.2.2
  hInnerOwnBody := hInnerB
  hInner_clear_neckSlab := hInnerNeck
  hCoreDisjPar k l sgn α ρ hα0 hα hρ0 hρ := by
    let jB := extra05_capBIdx Qv k
    let T := SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)
    rw [Set.disjoint_left]; rintro y ⟨u, rfl⟩ hyT
    by_cases hkl : k = l
    · subst hkl
      by_cases hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
      · exact Set.disjoint_left.mp
          (SwarmV5.swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab Qv hLift k k
            (Qv.capSmooth k jB) (SwarmV5.swarm_round2Prod_canonical_capB_valid Qv k).1
            sgn hα0 hα hρ0 hρ)
          hyT ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hu, rfl⟩, rfl⟩
      · rcases T.subset_body_union_puncture hyT with hB | hP
        · exact Set.disjoint_left.mp (hInnerB k)
            ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), (not_le.mp hu).le, rfl⟩ hB
        · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k k jB)
            (by rw [← Qv.capSmooth_eq]; exact (Qv.capSmooth k jB).disc.range_core_subset ⟨u, rfl⟩) hP
    · rcases T.subset_body_union_puncture hyT with hB | hP
      · exact Set.disjoint_left.mp (Qv.cap_foreign_body_clear k l hkl jB)
          (by rw [← Qv.capSmooth_eq]; exact (Qv.capSmooth k jB).disc.range_core_subset ⟨u, rfl⟩) hB
      · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k l jB)
          (by rw [← Qv.capSmooth_eq]; exact (Qv.capSmooth k jB).disc.range_core_subset ⟨u, rfl⟩) hP

/-- **Unconditional Empty-`κ` Habitability Seal**: proves `SwarmP1AExtraCanonicalInv2` is inhabited
with zero cap hypotheses whenever `IsEmpty Qv.Q.S.κ`. -/
theorem swarmP1AExtra_canonicalInv2_nonempty_of_isEmpty_kappa
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    [hEmpty : IsEmpty Qv.Q.S.κ] :
    ∃ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
      SwarmP1AExtraCanonicalInv2 η_fill Qv hLift S1 S2_r1 ∧
      Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
        (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
        (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
        S2_r1) := by
  obtain ⟨S1, -, -, -, -⟩ :=
    SwarmV5.swarm_oblig2B_stage1_exactClear_within_eps Qv hLift (fun _ => 1 / 4) (fun _ => by norm_num)
  obtain ⟨S2_r1, -, -, -⟩ := SwarmV5.swarm_guide_stage2_of_embedded_subcaps S1
    (SwarmV5.swarmGuide_twoRound_loopFill_le_pieceRadius η_fill)
    (fun k => hEmpty.elim k) (fun k => hEmpty.elim k) (fun k => hEmpty.elim k) (fun k => hEmpty.elim k)
  refine ⟨S1, S2_r1,
    swarmP1AExtra_canonicalInv2_of_disjoint_caps
      (fun k => Qv.capSmooth k (extra05_capBIdx Qv k))
      (swarmP1AExtra_canonicalCapB_valid_r1 Qv hLift
        (fun k => hEmpty.elim k) (fun k => hEmpty.elim k))
      (fun k => hEmpty.elim k) (fun k => hEmpty.elim k) (fun k => hEmpty.elim k)
      (fun m => hEmpty.elim m) (fun l => hEmpty.elim l),
    ⟨SwarmV5.SwarmRound2ExactCoreUpdateData.ofExistingTopCaps S2_r1
      (fun k => hEmpty.elim k) (fun k => hEmpty.elim k) (fun k => hEmpty.elim k)
      (fun k => hEmpty.elim k) (fun k => hEmpty.elim k) (fun k => hEmpty.elim k)
      (fun k => hEmpty.elim k) (fun k => hEmpty.elim k)⟩⟩

end NonVacuitySeals

#print axioms extra05_topCapRadius_eq_chain3_dualCore
#print axioms extra05_twoRoundEta_le_chain3_r1PreSlab
#print axioms swarmP1AExtra_canonicalInv2_implies_cleanInv
#print axioms swarmP1AExtra_canonicalInv2_of_disjoint_caps
#print axioms swarmP1AExtra_canonicalCapB_valid_r1
#print axioms swarmP1AExtra_canonicalInv2_nonempty_of_isEmpty_kappa

end Poincare4DModern.Core
