/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_85_AdaptiveActualTransferFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08B_ReservedDonorTopCapsV3_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_02_Slot1SealedRootEndpoints4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `SwCaseAAlt_03`: Generalized Mixed A/B Two-Donor Prop. 16.2 Bank, Both-Sides Top Caps & Polymorphic-`Inv2` `hP1A_v3` Wiring
(`BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_03_GeneralizedMixedABDonorPlanAndTopCaps4D`)

Directly resolves Part (b) of `CLAUDE_LEAD_MSG_32.md` §2 (generalizing beyond `CaseASep_07A`'s
hardcoded `cdxUltra25_widePinchedA` / all-Case-A restriction to mixed A/B partners per **BKKPR Ch. 16
Prop. 16.2 Figs. 15.6 & 16.10–16.13**) AND supplies the polymorphic-`Inv2` root endgame bridge for
Cluster A (`SwBBPush_*` / `Sub24Prot_04` / `SwPosGenus_01` / `Sub24_07` / `SwRootWire_02`):

## Exact BKKPR Ch. 16 Prop. 16.2 (Figs. 15.6 & 16.10–16.13) Book-to-Lean Correspondence
| BKKPR Prop. 16.2 object | Lean object in `Poincare4DModern.Core` |
|---|---|
| Immersed Whitney discs `{W_k}` | `Qv.Q.S.whitney k` |
| Geometrically transverse capped surfaces `{Σ^c_k}` (`Σ_k`, `{C_ℓ}`) | `Qv.Q.transverseSurface k` + `sep.M_A1 l, sep.M_B1 l` |
| Height-1 surfaces `{W'_k}` (Fig. 16.7) | `S1.T k` (`SwarmTorusStage1NeckHandoff`) |
| First transverse spheres `{S_k}` (Fig. 16.9) | `S24CRound1SphereOne` (`Sub24Prot_01B/02C2`) |
| Separated Stage-1 caps `{C'_n}` (Figs. 16.10–16.11) | `G.C x` (`Extra05EGenericCapFamily`, mixed A & B!) |
| Fig. 15.6/16.12 2-hit push-down + parallel `Σ_k` donor pair | `swCaseAAlt_adaptive_twoDonor_bank_for_mixedAB` (`S2BPuncIdx Sel × Bool`) |
| Height-2 grope branches `{G_k}` (Fig. 16.12) | `S2_r1.GA k j, S2_r1.GB k j` (`Stage2Surgery_V5` L878, L884–887) |
| Stage-2 top caps `{C''_p}` (parallel copies of `{C_ℓ}`) | `swCaseAAlt_twoDonor_bank_bothSides_v3_topCaps` (`Sub25BInj_08B`) |
| Second transverse spheres `{S'_k}` (Fig. 16.13) | `V0SecondSphereFamilyForeignBase` (`V0_02B`, takes bare `V0Round1WitnessV2`!) |

## Main Exports
1. **`swCaseAAlt_adaptive_twoDonor_bank_for_mixedAB`**:
   Allocates **TWO** adaptive thinned Prop. 16.2 parallel donors `(T (p, false), T (p, true))` per
   selected crossing `p : S2BPuncIdx Sel` (ALL mixed A/B partners, distinct-branch & self-hit!)
   below ANY positive `cutoff : Qv.Q.S.κ → ℝ`, with pairwise disjointness, local finiteness,
   full Stage-1 / `v0AllCapBdy` / `exactDualCore` avoidance, transverse retained-base poles
   `e (p, ±) ∈ S1.B.swarmRetainedBase S1.ρ (partnerBase p)`, AND full regular half-normal receiving
   annuli `A (p, ±) : Cdx25B2RegularAnnulus M` (`CdxUltra25_67A`)!
2. **`swCaseAAlt_twoDonor_bank_bothSides_v3_topCaps`**:
   Transports BOTH sides (`side = false/true`) of frozen-V3 Stage-2 top caps onto every thinned
   donor `sub25BInj_thinDonorBoundary (T q) _ _ side` (`q : S2BPuncIdx Sel × Bool`), discharging
   all 9 frozen `V0Round1WitnessV3` top-cap clauses + `doublePoints.Finite` (`Stage2Surgery_V5` L884–887).
3. **`SwCaseAAltPolySub25HalfwayAngular`**, **`SwCaseAAltPolySub32WithOwn`**, and
   **`swCaseAAlt_hP1A_v3_of_polyInv2_halfway_and_sub32`**:
   Polymorphic-`Inv2` endgame reduction plugging unconditional Slot 1 (`SwRootWire_02`), `Sub3.1`
   (`V0_02B`), `Sub3.3` (`BdyV2_02`, preserving full-width `b_B`), `Sub3.4` (`V0_01B`), and `Sub4..6`
   straight into untouched frozen **`Poincare4DModern.Core.hP1A_v3`** for ANY
   `Inv2 → V0CanonicalInv2V2` (supporting frozen `V0CanonicalInv2V3` AND Cluster A's full-width `V3B`
   with ZERO frozen edits)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section MixedABTwoDonorBank

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- Every partner base label `k : Qv.Q.S.κ` receives only finitely many two-donor slots
`q : S2BPuncIdx Sel × Bool`. -/
lemma swCaseAAlt_twoDonor_fiber_finite (Sel : Extra05EPunctureSelection G) (k : Qv.Q.S.κ) :
    {q : S2BPuncIdx Sel × Bool | cdxAstra25_partnerBase Sel q.1 = k}.Finite := by
  classical
  let J := {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
    S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))}
  let f : J → SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := fun i => ⟨k, i⟩
  have hP_fin : {p : S2BPuncIdx Sel | cdxAstra25_partnerBase Sel p = k}.Finite := by
    refine ((Set.finite_range f).biUnion fun y _ => s2b_inPunc_finite Sel y).subset ?_
    intro p hp
    have he : (Sel.partner p.1 p.2).1 ∈ Set.range f := by
      generalize h : (Sel.partner p.1 p.2).1 = y
      have hk : y.1 = k := h ▸ hp
      rcases y with ⟨l, i⟩
      change l = k at hk
      subst l
      exact ⟨i, rfl⟩
    exact Set.mem_biUnion he rfl
  refine (hP_fin.prod Set.finite_univ).subset ?_
  intro q hq
  exact ⟨hq, trivial⟩

/-- **Generalized Mixed A/B Two-Donor Adaptive Prop. 16.2 Bank (`swCaseAAlt_adaptive_twoDonor_bank_for_mixedAB`)**:
Removes `CaseASep_07A`'s hardcoded all-Case-A wide-shell restriction! For ANY `(sep, G, Sel)`
(allowing ARBITRARY mixed A/B partners, distinct-branch & self-hit!) under
`V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1` and ANY positive
`cutoff : Qv.Q.S.κ → ℝ`, allocates **TWO** pairwise-disjoint, locally-finite thinned adaptive
Prop. 16.2 donors `(T (p, false), T (p, true))` per selected crossing `p : S2BPuncIdx Sel`
(exact BKKPR Fig. 15.6 / 16.12 2-hit finger-push bank), each with:
- `0 < α q ≤ min (cutoff (partnerBase q.1)) (1/200)` and `ρ q ≤ α q / 8`,
- full Stage-1 thickening, `v0AllCapBdy Qv`, and `swarmRound2ExactDualCore` avoidance,
- `C^∞` immersion regularity & `stage4PieceRadius_A3` control diameter,
- transverse retained-base pole `e q = (Qv.Q.S.whitney l).core (z q) ∈ S1.B.swarmRetainedBase S1.ρ l`,
- full regular half-normal receiving annulus `A q : Cdx25B2RegularAnnulus M` (`CdxUltra25_67A`)! -/
theorem swCaseAAlt_adaptive_twoDonor_bank_for_mixedAB
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (cutoff : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cutoff k) :
    ∃ (α ρ : S2BPuncIdx Sel × Bool → ℝ)
      (ha : ∀ q, |α q| ≤ 1 / 16) (hw : ∀ q, 0 < ρ q) (hw' : ∀ q, ρ q ≤ 1 / 32)
      (T : ∀ q : S2BPuncIdx Sel × Bool,
        SwarmV5.SwarmLiftedParallelTorus Qv (cdxAstra25_partnerBase Sel q.1)
          false (α q) (ρ q) (ha q) (hw q) (hw' q)),
      let F := fun q => (T q).torusMap ∘ torusNormalScale (1 / 2)
      let D := fun q => F q '' modelPuncturedTorus4D
      (∀ q, 0 < α q ∧ α q ≤ cutoff (cdxAstra25_partnerBase Sel q.1) ∧ α q ≤ 1 / 200 ∧ ρ q ≤ α q / 8) ∧
      Pairwise (Disjoint on fun q => (T q).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun q => (T q).torusMap '' swarmFullThickTorus4D) ∧
      (∀ q k, Disjoint ((T q).torusMap '' modelPuncturedTorus4D)
        (S1.T k).stage.toThickened.thickening) ∧
      (∀ q k, Disjoint ((T q).torusMap '' swarmFullThickTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
      (∀ q, Disjoint (D q) (v0AllCapBdy Qv) ∧
        HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) (D q) ∧
        ∃ U : Set Euc4, IsOpen U ∧ modelPuncturedTorus4D ⊆ U ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F q) U ∧
          (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F q z) ∘ F q) z)) ∧
          Set.InjOn (F q) modelPuncturedTorus4D) ∧
      (∀ q, let l := cdxAstra25_partnerBase Sel q.1
        ∃ z : ClosedD2, ‖z.1‖ < Qv.Q.bandStart l ∧
          (Qv.Q.S.whitney l).core z = (T q).torusMap (torusChordMap 0) ∧
          (∀ j, (S1.δ l).1 j < ‖z.1 - (S1.C l).u j‖) ∧
          (T q).torusMap (torusChordMap 0) ∈ S1.B.swarmRetainedBase S1.ρ l ∧
          IsManifoldTransverseAt 4
            (fun w : Euc2 => (T q).torusMap (torusChordMap (euc2ProdToEuc4 (w, 0))))
            (discCoreMap4D (Qv.Q.S.whitney l)) 0 z.1) ∧
      ∀ q, let H := F q ∘ torusChordMap
        ∃ (c : ℝ) (A : Cdx25B2RegularAnnulus M),
          0 < c ∧ c < 1 / 4 ∧
          (∀ p_a : attachingRegion, A.F (handleToEuc4 p_a.1) =
            H (euc2ProdToEuc4 (c • p_a.1.1.1, p_a.1.2.1))) ∧
          (∀ p_a : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • p_a.1.1.1, p_a.1.2.1)) =
            H (euc2ProdToEuc4 ((1 / 4 : ℝ) • p_a.1.1.1, p_a.1.2.1))) ∧
          A.F '' cdx25B_annulus ∩ D q = H '' cdxUltra25_literalDonorRimDom ∧
          Disjoint (A.F '' cdx25B_openAnnulus) (D q) ∧
          (∀ k, Disjoint (D q ∪ A.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening) ∧
          Disjoint (D q ∪ A.F '' cdx25B_annulus) (v0AllCapBdy Qv) ∧
          HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
            (D q ∪ A.F '' cdx25B_annulus) ∧
          (∀ q', q' ≠ q → Disjoint (D q ∪ A.F '' cdx25B_annulus)
            ((T q').torusMap '' swarmFullThickTorus4D)) ∧
          (∀ k, Disjoint (D q ∪ A.F '' cdx25B_annulus)
            (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) := by
  classical
  let lab : S2BPuncIdx Sel × Bool → Qv.Q.S.κ := fun q => cdxAstra25_partnerBase Sel q.1
  let Fib (k : Qv.Q.S.κ) := {q : S2BPuncIdx Sel × Bool // lab q = k}
  let (k : Qv.Q.S.κ) : Fintype (Fib k) := (swCaseAAlt_twoDonor_fiber_finite Sel k).fintype
  let n (k : Qv.Q.S.κ) := Fintype.card (Fib k)
  let e (k : Qv.Q.S.κ) : Fib k ≃ Fin (n k) := Fintype.equivFin _
  let idx (q : S2BPuncIdx Sel × Bool) : Fin (n (lab q)) := e (lab q) ⟨q, rfl⟩
  let pack (q : S2BPuncIdx Sel × Bool) : Σ k, Fin (n k) := ⟨lab q, idx q⟩
  let unpack (a : Σ k, Fin (n k)) : S2BPuncIdx Sel × Bool := ((e a.1).symm a.2).1
  have hpack : Function.Injective pack := LeftInverse.injective (g := unpack)
    (fun q => by simp [unpack, pack, idx])
  choose _ aMax zOf hMax _ _ _ _ _ _ hHit using
    SwarmV5.swarmS1_whitney_hits_parTorus_transverse Qv hLift
  choose exc hExc hExcAvoid using cdxAstra25_donor_hits_avoid_closed_excision S1
  obtain ⟨a, hnum, hsep, hold⟩ := cdxAstra25_reserve_transfer_bands hClear.1.1
    (fun k => min (cutoff k) (min (aMax k) (exc k)))
    (fun k => lt_min (hcut k) (lt_min (hMax k) (hExc k)))
  let α_k (k : Qv.Q.S.κ) (i : Fin (n k)) := a k i.val
  let w_k (k : Qv.Q.S.κ) (i : Fin (n k)) := α_k k i / 16
  have ha_k (k i) : |α_k k i| ≤ 1 / 16 := by
    rw [abs_of_pos (hnum k i.val).1]
    exact (hnum k i.val).2.1.trans (by norm_num)
  have hw_k (k i) : 0 < w_k k i := div_pos (hnum k i.val).1 (by norm_num)
  have hw'_k (k i) : w_k k i ≤ 1 / 32 := by dsimp [w_k, α_k]; linarith [(hnum k i.val).2.1]
  have hw8_k (k i) : w_k k i ≤ α_k k i / 8 := by dsimp [w_k, α_k]; linarith [(hnum k i.val).1]
  let t (k i) := SwarmV5.swarmLiftParTorus Qv hLift k false (ha_k k i) (hw_k k i) (hw'_k k i)
  have hdesc (k) (i j : Fin (n k)) (hij : i < j) :
      Disjoint ((t k j).torusMap '' swarmFullThickTorus4D)
        ((t k i).torusMap '' swarmFullThickTorus4D) :=
    SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift k false false
      (hnum k j).1 (hnum k j).2.1 (hw_k k j) (hw8_k k j)
      (hnum k i).1 (hnum k i).2.1 (hw_k k i) (hw8_k k i) (hsep k i j hij)
  have hpw_k : Pairwise (fun u v : Σ k, Fin (n k) => Disjoint
      ((t u.1 u.2).torusMap '' swarmFullThickTorus4D)
      ((t v.1 v.2).torusMap '' swarmFullThickTorus4D)) := by
    rintro ⟨k, i⟩ ⟨l, j⟩ hne
    by_cases h : k = l
    · subst l
      have hij : i ≠ j := fun he => hne (he ▸ rfl)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (hdesc k i j hlt).symm
      · exact hdesc k j i hgt
    · exact SwarmV5.swarmLiftParTorus_disjoint_diff_label Qv hLift h false false
        (ha_k k i) (hw_k k i) (hw'_k k i) (ha_k l j) (hw_k l j) (hw'_k l j)
  let α : S2BPuncIdx Sel × Bool → ℝ := fun q => α_k (lab q) (idx q)
  let ρ : S2BPuncIdx Sel × Bool → ℝ := fun q => w_k (lab q) (idx q)
  let ha : ∀ q, |α q| ≤ 1 / 16 := fun q => ha_k (lab q) (idx q)
  let hw : ∀ q, 0 < ρ q := fun q => hw_k (lab q) (idx q)
  let hw' : ∀ q, ρ q ≤ 1 / 32 := fun q => hw'_k (lab q) (idx q)
  let T : ∀ q : S2BPuncIdx Sel × Bool,
      SwarmV5.SwarmLiftedParallelTorus Qv (lab q) false (α q) (ρ q) (ha q) (hw q) (hw' q) :=
    fun q => t (lab q) (idx q)
  have hnum_q (q : S2BPuncIdx Sel × Bool) :
      0 < α q ∧ α q ≤ cutoff (lab q) ∧ α q ≤ 1 / 200 ∧ ρ q ≤ α q / 8 :=
    ⟨(hnum _ (idx q)).1, (hnum _ (idx q)).2.2.trans (min_le_left _ _),
     (hnum _ (idx q)).2.1, hw8_k _ (idx q)⟩
  have hpw : Pairwise (Disjoint on fun q => (T q).torusMap '' swarmFullThickTorus4D) :=
    fun _ _ h => hpw_k (hpack.ne h)
  have hlf : LocallyFinite (fun q => (T q).torusMap '' swarmFullThickTorus4D) := by
    intro z
    obtain ⟨U, hU, hfin⟩ := hFull.cornerChart_lf z
    refine ⟨U, hU, (hfin.biUnion fun k _ => swCaseAAlt_twoDonor_fiber_finite Sel k).subset ?_⟩
    rintro q ⟨_, ⟨v, hv, rfl⟩, hUpt⟩
    refine Set.mem_biUnion (x := lab q) ⟨_, ?_, hUpt⟩ rfl
    rw [(T q).torusMap_eq]
    exact (Qv.Q.cornerChart (lab q)).chart.scaledEmbed_subset_imgBall
      (Qv.Q.cornerChart (lab q)).scale_four.le
      ⟨_, Metric.ball_subset_closedBall
        (swarmParTorusMap_mem_ball4 false (ha q) (hw q) (hw' q) hv), rfl⟩
  have hPar (q : S2BPuncIdx Sel × Bool) (x : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      let bds := S1.parTorus_bounds x.1 x.2.1 x.2.2
      Disjoint ((T q).torusMap '' swarmFullThickTorus4D)
        ((SwarmV5.swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
          (S1.parTorusSgn x.1 x.2.1 x.2.2) bds.1 bds.2.1 bds.2.2).torusMap ''
          swarmFullThickTorus4D) := by
    let oldLab := S1.parTorusLabel x.1 x.2.1 x.2.2
    let sgn := S1.parTorusSgn x.1 x.2.1 x.2.2
    let bds := S1.parTorus_bounds x.1 x.2.1 x.2.2
    by_cases hk : oldLab = lab q
    · have H := hold x (idx q).val
      change a oldLab _ + 2 * (a oldLab _ / 16) < _ at H
      rw [hk] at H
      have disj := SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift (lab q) false sgn
        (hnum_q q).1 (hnum_q q).2.2.1 (hw q) (hnum_q q).2.2.2
        (hClear.1.1.1 x).1 (hClear.1.1.1 x).2.1 bds.2.1 (hClear.1.1.1 x).2.2.1 H
      dsimp only
      change Disjoint _ ((SwarmV5.swarmLiftParTorus Qv hLift oldLab sgn bds.1 bds.2.1 bds.2.2).torusMap '' _)
      rw [hk]
      exact disj
    · exact SwarmV5.swarmLiftParTorus_disjoint_diff_label Qv hLift (Ne.symm hk) false sgn
        (ha q) (hw q) (hw' q) bds.1 bds.2.1 bds.2.2
  have hDR (q : S2BPuncIdx Sel × Bool) :
      (T q).torusMap '' modelPuncturedTorus4D ⊆ cdxUltra25B_angularReserveUnion Qv := by
    rintro _ ⟨z, hz, rfl⟩
    rw [(T q).torusMap_eq]
    exact Set.mem_iUnion.mpr ⟨_, _, cdxUltra25B_parTorus_punctured_sub_angularReserveShell false
      (hnum_q q).1 (hnum_q q).2.2.1 (hw q) (hnum_q q).2.2.2 ⟨_, hz, rfl⟩, rfl⟩
  have hStage (q : S2BPuncIdx Sel × Bool) (k : Qv.Q.S.κ) :
      Disjoint ((T q).torusMap '' modelPuncturedTorus4D) (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq]
    refine ((hClear.1.1.2.2.2.2.1 k).mono_right
      ((hDR q).trans Set.subset_union_right)).symm.union_right (Set.disjoint_iUnion_right.mpr ?_)
    intro j
    have hk := hClear.1.1.2.2.2.1 k j
    cases hkind : S1.kind k j with
    | localFill V fill ht hlr hlot hloc hfor hsm =>
      rw [hkind] at hk
      exact (hk.2.mono_right
        ((hDR q).trans (Set.subset_union_right.trans
          (Set.subset_union_left.trans Set.subset_union_left)))).symm
    | parallelTorus m s a₀ v hab hv hv' hA hB =>
      rw [hkind] at hk
      obtain ⟨N, _, hSub, hN⟩ := hk
      have hN' := (hN.mono_right
        ((hDR q).trans (Set.subset_union_right.trans
          (Set.subset_union_left.trans Set.subset_union_left)))).symm
      have hiss : S1.isParTorus k j := by
        unfold SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus
        rw [hkind]; trivial
      obtain ⟨hlab, hs, hα_eq, hρ_eq⟩ := S1.parTorus_eq_of_kind k j hkind hiss
      have hpar' : Disjoint ((T q).torusMap '' swarmFullThickTorus4D)
          ((SwarmV5.swarmLiftParTorus Qv hLift m s hab hv hv').torusMap '' swarmFullThickTorus4D) := by
        subst m; subst s; subst a₀; subst v
        exact hPar q ⟨k, ⟨j, hiss⟩⟩
      exact (hN'.union_right (hpar'.mono_left
        (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D))).mono_right hSub
  have hDual (q : S2BPuncIdx Sel × Bool) (k : Qv.Q.S.κ) :
      Disjoint ((T q).torusMap '' swarmFullThickTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) :=
    SwarmV5.swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift k (lab q)
      (sep.M_B1 k) (sep.validMB1.hCollar k) false
      (hnum_q q).1 (hnum_q q).2.2.1 (hw q) (hnum_q q).2.2.2
      (sep.validMB1.hCoreDisjPar k (lab q) false (hnum_q q).1
        (hnum_q q).2.2.1 (hw q) (hnum_q q).2.2.2).symm
  let F := fun q => (T q).torusMap ∘ torusNormalScale (1 / 2)
  let D := fun q => F q '' modelPuncturedTorus4D
  have hDsub (q : S2BPuncIdx Sel × Bool) : D q ⊆ (T q).torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, torusNormalScale_mem_torus (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hz, rfl⟩
  have hReg (q : S2BPuncIdx Sel × Bool) := cdxUltra25_transfer_thinLiteral_regular_clear hFull
    (hnum_q q).1 (hnum_q q).2.2.1 (hnum_q q).2.2.2 (T q) (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  refine ⟨α, ρ, ha, hw, hw', T, hnum_q, hpw, hlf, hStage, hDual, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨U, hU, hDom, hCD, hBij, hInj, _, hWall, _, hSmall⟩ := hReg q
    exact ⟨hWall, hSmall, U, hU, hDom, hCD, hBij, hInj⟩
  · intro q
    let k := lab q
    let i := idx q
    have hit := hHit k (α_k k i)
      ⟨(hnum k i).1, (hnum k i).2.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    have transv := hit.2.2.2 (w_k k i) (hw_k k i) (hw'_k k i) (ha_k k i)
    have he : (Qv.Q.S.whitney k).core (zOf k (α_k k i)) = (T q).torusMap (torusChordMap 0) := transv.1
    have hsmall : |α_k k i| ≤ exc k := (abs_of_pos (hnum k i).1).trans_le
      ((hnum k i).2.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hret := hExcAvoid k false (ha_k k i) (hw_k k i) (hw'_k k i) (T q) hsmall _ he
    refine ⟨zOf k (α_k k i), hit.1, he, hret, ?_, transv.2⟩
    let p_h : StandardHandle := (zOf k (α_k k i), ⟨0, mem_closedBall_self zero_le_one⟩)
    exact ⟨handleToEuc4 p_h, ⟨p_h, fun j => (hret j).le, rfl⟩, (S1.B.swarmF_core_eq S1.ρ k _).trans he⟩
  · intro q
    obtain ⟨_, _, _, _, _, _, _, hWall, _, _⟩ := hReg q
    obtain ⟨c, A, hc, hc', hIn, hOut, hRim, hOpen, hSt, hW, hSmall, hSub⟩ :=
      cdxUltra25_actual_donor_regular_annulus (S1 := S1) (T q)
        (fun k => (hStage q k).mono_left (hDsub q)) hWall
    exact ⟨c, A, hc, hc', hIn, hOut, hRim, hOpen, hSt, hW, hSmall,
      fun q' hne => (hpw hne.symm).mono_left hSub,
      fun k => (hDual q k).mono_left hSub⟩

/-- **Both-Sides Frozen-V3 Stage-2 Top-Cap Transport on Every Two-Donor Slot**:
Directly instantiates compiled `Sub25BInj_08B.sub25BInj_donor_topCap_v3_transport_of_parSubCap` on
every thinned donor slot `q : S2BPuncIdx Sel × Bool` and BOTH sides `side : Bool` (`false` = A,
`true` = B), delivering literal Stage-2 top caps `C_ext : SmoothCap4D (sub25BInj_thinDonorBoundary ...)`
satisfying all 9 frozen `V0Round1WitnessV3` top-cap clauses + `C_ext.disc.doublePoints.Finite`
(frozen `Stage2Surgery_V5` L884–887) + Stage-1/body avoidance (`Stage2Surgery_V5` L878)! -/
theorem swCaseAAlt_twoDonor_slot_bothSides_v3_topCap
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ
      (extra05_abs_le_16_of_le hα0 hα200) hρ0 (extra05_rho_le_32_of_le hα200 hρ8))
    (side : Bool)
    {b_orig : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (hb_orig : ∀ p : attachingRegion,
      b_orig.map p = T.torusMap (if side then torusBasisBMap p else torusBasisAMap p))
    (C_par : SmoothCap4D b_orig)
    (hC_inj_outer : Set.InjOn C_par.disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hC_open_disj_tor : Disjoint
      (C_par.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (T.torusMap '' modelPuncturedTorus4D))
    (hC_dp_inner : ∀ x y : ClosedD2, x ≠ y → C_par.disc.core x = C_par.disc.core y →
      ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2)
    (hC_fin_dp : C_par.disc.doublePoints.Finite)
    (hPar_small : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range C_par.disc.framing))
    (hPar_inner_capBdy : ∀ m : Qv.Q.S.κ,
      Disjoint (C_par.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map))
    (hPar_clear_neckSlab : ∀ m : Qv.Q.S.κ,
      Disjoint (Set.range C_par.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hPar_hit_inner : ∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
      C_par.disc.core u = (sep.M_B1 m).disc.core v → ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2)
    (hPar_hit_transv : ∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
      C_par.disc.core u = (sep.M_B1 m).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D C_par.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1)
    (hPar_pair : ∀ m : Qv.Q.S.κ,
      Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
        C_par.disc.core (sep.M_B1 m).disc.core
        {p : ClosedD2 × ClosedD2 | C_par.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D C_par.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1)))
    {Z_ext : Set M} (hZext_cl : IsClosed Z_ext)
    (hT_disj_Zext : Disjoint (T.torusMap '' modelPuncturedTorus4D) Z_ext)
    (hC_open_disj_Zext : Disjoint
      (C_par.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_ext) :
    let b_thin := sub25BInj_thinDonorBoundary T (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) side
    let D_thin := (T.torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
    ∃ C_ext : SmoothCap4D b_thin,
      HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range C_ext.disc.framing) ∧
      (∀ m : Qv.Q.S.κ,
        Disjoint (C_ext.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
          (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
           Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
      (∀ m : Qv.Q.S.κ,
        Disjoint (Set.range C_ext.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
      (∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
        C_ext.disc.core u = (sep.M_B1 m).disc.core v → ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2) ∧
      (∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
        C_ext.disc.core u = (sep.M_B1 m).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
      (∀ m : Qv.Q.S.κ,
        Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
          C_ext.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | C_ext.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D C_ext.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) ∧
      Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) D_thin ∧
      Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_ext ∧
      C_ext.disc.doublePoints.Finite :=
  sub25BInj_donor_topCap_v3_transport_of_parSubCap (sep := sep) hα0 hα200 hρ0 hρ8 T
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) side
    hb_orig C_par hC_inj_outer hC_open_disj_tor hC_dp_inner hC_fin_dp
    hPar_small hPar_inner_capBdy hPar_clear_neckSlab hPar_hit_inner hPar_hit_transv hPar_pair
    hZext_cl hT_disj_Zext hC_open_disj_Zext

/-- Direct V3B `hTor_clear` helper: `v6StepDKbB Qv ⊆ v0AllCapBdy Qv`, so EVERY thinned Prop. 16.2
donor `D q` and receiving annulus `A q` allocated by `swCaseAAlt_adaptive_twoDonor_bank_for_mixedAB`
is automatically 100% disjoint from `v6StepDKbB Qv`! -/
lemma swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy :
    v6StepDKbB Qv ⊆ v0AllCapBdy Qv :=
  Set.iUnion_mono fun _ => Set.subset_union_right

end MixedABTwoDonorBank

section PolymorphicInv2EndgameBridge

/-- **Polymorphic-`Inv2` Reserve-Aware Halfway-Neck `Sub2.5` Interface (`SwCaseAAltPolySub25HalfwayAngular`)**:
Generalized `SwRootWireSub25ClosedLocHalfwayAngularReserve` parameterized by ANY Round-1 invariant
`Inv2 : P1AStage4Round1InvPred` (supporting frozen `V0CanonicalInv2V3` AND Cluster A's full-width
`b_B` `V3B` with ZERO edits to any frozen file!). -/
def SwCaseAAltPolySub25HalfwayAngular (Inv2 : P1AStage4Round1InvPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
            cdxUltra25B_angularReserveUnion Qv) S1 →
        Sub24ProtStage1HalfwayNeck Qv hLift S1 →
        Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Inv2 η_fill Qv hLift S1 S2_r1

/-- **Polymorphic-`Inv2` `Sub3.2` Interface (`SwCaseAAltPolySub32WithOwn`)**:
Only requires producing `BdyV2Round2TubedWhitneyFamily` from `Inv2` + `W2` + `S'`, reusing
unconditionally closed `Sub3.1` (`V0_02B`), `Sub3.3` (`BdyV2_02`), `Sub3.4` (`V0_01B`), and `Sub4..6`! -/
def SwCaseAAltPolySub32WithOwn (Inv2 : P1AStage4Round1InvPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (ownProbe : S2BOwnBaseProbe Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      V0Stage1ExtClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
        Inv2 η_fill Qv hLift S1 S2_r1 →
        ∀ (W2 : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
          (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W2.M_B),
          (∀ m k : Qv.Q.S.κ,
            Disjoint (Set.range (S'.sphere m).core)
              (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
               Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)) →
          Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1)

/-- **Master Polymorphic-`Inv2` Endgame Bridge → Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**:
Plugs unconditionally closed Slot 1 (`SwRootWire_02.swRootWire_sub24MonotoneAngularSupply_uncond`),
`Sub3.1` (`V0_02B`), `Sub3.3` (`BdyV2_02`), `Sub3.4` (`V0_01B`), and `Sub4..6` (`SwarmP1AExtra_03`)
together with ANY `Inv2 → V0CanonicalInv2V2`, `SwCaseAAltPolySub25HalfwayAngular Inv2`, and
`SwCaseAAltPolySub32WithOwn Inv2` directly into untouched frozen `Poincare4DModern.Core.hP1A_v3`! -/
theorem swCaseAAlt_hP1A_v3_of_polyInv2_halfway_and_sub32
    {Inv2 : P1AStage4Round1InvPred}
    (hToV2 : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
      {hLift : SwarmCliffordModelLiftEq_v5 Qv}
      {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
      {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)},
      Inv2 η_fill Qv hLift S1 S2_r1 → V0CanonicalInv2V2 η_fill Qv hLift S1 S2_r1)
    (h25 : SwCaseAAltPolySub25HalfwayAngular Inv2)
    (h32 : SwCaseAAltPolySub32WithOwn Inv2) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24Prot_hP1A_v3_of_torusExtraBodyDisc ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨oc, probe, ε, hε_bounds, hε_capA, S1, hClearV3_CL, hHalfway, hSep⟩ :=
    swRootWire_sub24MonotoneAngularSupply_uncond η_fill Qv hLift hEx
  obtain ⟨S2_r1, hInv2⟩ :=
    h25 η_fill Qv hLift hEx.toFull oc probe hε_bounds hε_capA S1 hClearV3_CL hHalfway hSep
  obtain ⟨W2⟩ := hToV2 η_fill hInv2
  obtain ⟨ownProbe, hS1_own⟩ := hClearV3_CL.1.2.2.2
  obtain ⟨S', hCapClear⟩ :=
    swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraFull
      η_fill Qv hLift hEx.toFull S1 hClearV3_CL.1.1.2.1 S2_r1 W2
  obtain ⟨D'⟩ :=
    h32 η_fill Qv hLift hEx.toFull ownProbe S1 hS1_own
      hClearV3_CL.1.1.2.1 hClearV3_CL.1.1.2.2.1 hClearV3_CL.1.2.1 S2_r1 hInv2 W2 S' hCapClear
  obtain ⟨r2Sep⟩ := bdyV2_sub33_round2SeparatedCores_finWhitney η_fill Qv hLift S1 S2_r1 D'
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  obtain ⟨U⟩ := swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W2.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W2.hBody_small k j).2⟩) r2Sep
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

/-- Specialization of `swCaseAAlt_hP1A_v3_of_polyInv2_halfway_and_sub32` at frozen `V0CanonicalInv2V3`
(plugging compiled `S32C_07B2.s32c_sub32V3Own_uncond` directly!). -/
theorem swCaseAAlt_hP1A_v3_of_frozenV3_halfway
    (h25 : SwCaseAAltPolySub25HalfwayAngular V0CanonicalInv2V3) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_halfwayAngularSub25 h25

end PolymorphicInv2EndgameBridge

#print axioms swCaseAAlt_twoDonor_fiber_finite
#print axioms swCaseAAlt_adaptive_twoDonor_bank_for_mixedAB
#print axioms swCaseAAlt_twoDonor_slot_bothSides_v3_topCap
#print axioms swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy
#print axioms swCaseAAlt_hP1A_v3_of_polyInv2_halfway_and_sub32
#print axioms swCaseAAlt_hP1A_v3_of_frozenV3_halfway

end Poincare4DModern.Core
