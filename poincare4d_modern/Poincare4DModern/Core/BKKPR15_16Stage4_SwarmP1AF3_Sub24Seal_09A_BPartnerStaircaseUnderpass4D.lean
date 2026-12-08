import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_08_CapBCollarUnderpassDock4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_05_BPartnerTwoPatchPushAndFlanks4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_06_ActualBranch2DCoreToV3BBase4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_03_MeridianCollarBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01G_ActualEmptyBandFullWallDocks4D

/-!
# Sub24Seal_09: Simultaneous All-Crossings B-Partner Underpass Staircase, Two-Patch Push & Flanks

Connects compiled `Sub24Seal_07` + `Sub24Seal_08` + `SwAlphaBody_06` + `SwV3BGlue_04A/05` +
`SwBBPush_06` + `CdxAstraV3B_02Y6` into the simultaneous B-partner Link-A closure:
1. `sub24Seal09_P1Obs_subset_allDockObstacles`: `swBBPush06ParBranchP1Obs sep x ⊆ sub24Seal07AllDockObstacles sep`.
2. `sub24Seal09_bLab_finite`: finiteness of B-partner crossings landing at each corner `l : Qv.Q.S.κ`.
3. `sub24Seal09_simultaneous_bPartner_underpass_and_dockStaircase`: across ALL actual B-partner
   crossings `p : Sub24Seal09BIdx Sel` simultaneously (no `[Finite]` hypothesis!), builds
   pairwise-disjoint, locally finite guided-chord slides, pre-wall radial-lane underpass tubes
   `T_under p` & slides `Φ_under p`, and empty-band docks `B_dock' p` via the `η_p = ε₀ * 4^rk / 4^N`
   staircase, proving `∀ p ≠ q, Disjoint (T_under p) (B_dock' q)` plus full obstacle/donor clearance!
4. `sub24Seal09_thin_exterior_v6KbB` + `sub24Seal09_bPartner_branch_twoPatch_to_P1Base_and_flanks`:
   composes `m` pairwise-disjoint `SwV3BGlue_05` two-patch finger pushes inside `B_dock' (p i)`,
   thins the exterior from pure 2D core clearance (a la `NativeExteriorGate.lean:261`), and feeds
   all `2 * m` patches into `SwBBPush_06.swBBPush06_actualParBranch_pure2DCore_to_P1Base`, outputting
   a complete reframed `V3B` pre-puncture base cap + all `2 * m` untouched `v6StepDKbB`-clear flanks!
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-! ## Section 1: B-Partner Crossing Index, Obstacle Inclusion & Corner Finiteness -/

/-- Index type of all selected crossings whose partner branch is a B-partner (`.inr j`). -/
def Sub24Seal09BIdx
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv} {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G) : Type :=
  {p : S2BPuncIdx Sel // (Sel.partner p.1 p.2).1.2.1.isRight}

/-- Extracts the Stage-1 B-partner `(k, j, hp)` from any `p : Sub24Seal09BIdx Sel`. -/
def sub24Seal09BPartner
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv} {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} (p : Sub24Seal09BIdx Sel) :
    Σ k : Qv.Q.S.κ, {j : Fin (S1.T k).stage.toThickened.genus // S1.isParTorus k (j.cast (sep.hG_eq k))} :=
  let y := (Sel.partner p.1.1 p.1.2).1
  ⟨y.1, match h : y.2.1 with
    | Sum.inr j => ⟨j, by simpa [h] using y.2.2⟩
    | Sum.inl _ => False.elim (by dsimp only [y] at h; simpa [h] using p.2)⟩

private lemma sub24Seal09BPartner_eq
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv} {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} (p : Sub24Seal09BIdx Sel) :
    (Sel.partner p.1.1 p.1.2).1 =
      ⟨(sub24Seal09BPartner p).1,
        ⟨Sum.inr (sub24Seal09BPartner p).2.1, (sub24Seal09BPartner p).2.2⟩⟩ := by
  rcases p with ⟨p, hp⟩
  apply Sigma.ext rfl
  simp only [heq_eq_eq, sub24Seal09BPartner]
  apply Subtype.ext
  change (Sel.partner p.1 p.2).1.2.1 = _
  split
  · next j h => exact h
  · next a h => exact False.elim (by simpa [h] using hp)

/-- Receiving corner label `l_y = S1.parTorusLabel k_y j_y' hp_y` of a B-partner crossing. -/
def sub24Seal09BLab
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv} {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} (p : Sub24Seal09BIdx Sel) : Qv.Q.S.κ :=
  S1.parTorusLabel (sub24Seal09BPartner p).1
    ((sub24Seal09BPartner p).2.1.cast (sep.hG_eq _)) (sub24Seal09BPartner p).2.2

/-- Every per-branch `SwBBPush_06` `P₁` obstacle is contained in `sub24Seal07AllDockObstacles sep`. -/
theorem sub24Seal09_P1Obs_subset_allDockObstacles
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv} {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    swBBPush06ParBranchP1Obs sep x ⊆ sub24Seal07AllDockObstacles sep := by
  rintro pt (((((h1 | h2) | h3) | h4) | h5) | h6)
  · rcases Set.mem_iUnion.mp h1 with ⟨l, hl⟩
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l.1, hl⟩)))))
  · exact Or.inl (Or.inl (Or.inl (swM1Donor_s2bLocalFillGropeUnion_sub_staticObs Qv S1 h2)))
  · rcases h3 with ⟨q, _, rfl⟩
    exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨x.1, q, rfl⟩))))
  · rcases Set.mem_iUnion.mp h4 with ⟨l, hl⟩
    exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l.1, hl⟩))))
  · rcases Set.mem_iUnion.mp h5 with ⟨m, hm⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩)
  · exact Or.inl (Or.inr h6)

/-- Only finitely many B-partner crossings land at any single receiving corner `l : Qv.Q.S.κ`. -/
theorem sub24Seal09_bLab_finite
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv} {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G) (l : Qv.Q.S.κ) :
    {p : Sub24Seal09BIdx Sel | sub24Seal09BLab p = l}.Finite := by
  classical
  let K_c : Set M := (Qv.Q.cornerChart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  have hKc_cpt : IsCompact K_c :=
    (isCompact_closedBall (0 : Euc4) 4).image_of_continuousOn
      ((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le)
  have hK_fin : {k : Qv.Q.S.κ | ((S1.T k).stage.toThickened.thickening ∩ K_c).Nonempty}.Finite :=
    (s2b_stage1_thickening_lf S1).finite_nonempty_inter_compact hKc_cpt
  let Y_l : Set (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
    ⋃ k ∈ {k : Qv.Q.S.κ | ((S1.T k).stage.toThickened.thickening ∩ K_c).Nonempty},
      Set.range (fun i : {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
        S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))} =>
        (⟨k, i⟩ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq))
  have hYl_fin : Y_l.Finite := hK_fin.biUnion fun _ _ => Set.finite_range _
  have hP_fin : (⋃ y ∈ Y_l, {p : S2BPuncIdx Sel | (Sel.partner p.1 p.2).1 = y}).Finite :=
    hYl_fin.biUnion fun y _ => s2b_inPunc_finite Sel y
  refine (hP_fin.preimage Subtype.val_injective.injOn).subset ?_
  intro p hlab
  refine Set.mem_biUnion ?_ rfl
  refine Set.mem_biUnion ?_ ⟨(Sel.partner p.1.1 p.1.2).1.2, by rfl⟩
  let bp := sub24Seal09BPartner p
  change ((S1.T bp.1).stage.toThickened.thickening ∩ K_c).Nonempty
  let p₀ : attachingRegion :=
    ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  cases hk : S1.kind bp.1 (bp.2.1.cast (sep.hG_eq bp.1)) with
  | localFill =>
    exact False.elim (by simpa [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] using bp.2.2)
  | parallelTorus m sgn a v ha hv hv' hA hB =>
    obtain ⟨hml, _, _, _⟩ := S1.parTorus_eq_of_kind bp.1 (bp.2.1.cast (sep.hG_eq bp.1)) hk bp.2.2
    have hm_eq : m = l := hml.symm.trans hlab
    subst hm_eq
    let q := swarmParAttachingCoord sgn (extra05E_abs_neg_eight_le_half ha) hv hv' p₀
    refine ⟨(S1.t bp.1).torusMap (bp.2.1.cast (sep.hG_eq bp.1)) (torusBasisBMap p₀), ?_, ?_⟩
    · rw [S1.stage1_thickening_eq]
      exact Or.inr (Set.mem_iUnion.mpr ⟨_, torusBasisBMap p₀, torusBasisBMap_mem_model p₀, rfl⟩)
    · have hEq : (S1.t bp.1).torusMap (bp.2.1.cast (sep.hG_eq bp.1)) (torusBasisBMap p₀) =
          (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing q.1) := by
        rw [hB p₀, ((Qv.capSmooth m (extra05_capBIdx Qv m)).swarmParSubCap sgn
          (extra05E_abs_neg_eight_le_half ha) hv hv').disc.agrees_boundary p₀]
        change (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map q = _
        rw [hLift.basisB_map_eq m q, ← swarmModelMeridianB.agrees_boundary q]
      rw [hEq]
      exact ⟨swarmModelMeridianB.framing q.1,
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨q.1, rfl⟩)), rfl⟩

/-! ## Section 2: Simultaneous B-Partner Guided Chords, Radial-Lane Underpasses & Empty-Band Docks -/

/-- **Simultaneous B-Partner Underpass Staircase & Empty-Band Docks (`sub24Seal09_simultaneous_bPartner_underpass_and_dockStaircase`)**:
Across ALL actual B-partner crossings `p : Sub24Seal09BIdx Sel` simultaneously (no `[Finite]` hypothesis):
- Constructs pairwise-disjoint, locally finite empty-band real-wall docks `B_dock' p` (`0 < α_dock p < α_old p`)
  with shrunken half-width `δ' p = (5/2) * η p` and scaled `e' p`,
- Constructs pairwise-disjoint, locally finite guided-chord slides `Φ_chord p` (`SwAlphaBody_06` +
  `SwV3BGlue_04A`) reaching `u_stop p` at radial lane `r_lane p = 1 - η p`,
- Constructs pairwise-disjoint, locally finite pre-wall collar underpass tubes `T_under p` & global
  slides `Φ_under p` (`Sub24Seal_08`) transporting `(G.C (y p)).disc.core (u_stop p) ↦ F_dock' p ![1 - η p, 0, 0, 0]`,
- Proves **`∀ p ≠ q, Disjoint (T_under p) (B_dock' q)`** via the `η_p = ε₀ * 4^(rk p) / 4^N` staircase
  (separated by `w₁` for `rk p < rk q` and by `r_u` for `rk p > rk q`), plus full `v6StepDKbB Qv`,
  `sub24Seal07AllDockObstacles sep`, and reserved-donor clearance! -/
theorem sub24Seal09_simultaneous_bPartner_underpass_and_dockStaircase
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_rest : Set M}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ Z_rest) ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (hExtra : SwM1DonorSepExtra sep)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (α_forb : Qv.Q.S.κ → ℝ) (hαforb : ∀ l, 0 < α_forb l)
    (sgn_e : Sub24Seal09BIdx Sel → Bool) :
    let BIdx := Sub24Seal09BIdx Sel
    let lab : BIdx → Qv.Q.S.κ := sub24Seal09BLab
    let y : BIdx → SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := fun p => (Sel.partner p.1.1 p.1.2).1
    ∃ (α_dock e' η : BIdx → ℝ) (u_stop : BIdx → ClosedD2)
      (T_chord T_under : BIdx → Set M)
      (Φ_chord Φ_under : BIdx → SmoothDiffeo4D M),
      let F_dock' : BIdx → Euc4 → M := fun p =>
        swCaseAAltRealWallChart Qv (lab p) (Real.arcsin (-(8 * α_dock p))) (swarmParBeta + Real.pi) (e' p)
      let B_dock' : BIdx → Set M := fun p => F_dock' p '' sub24Seal07Box ((5 / 2) * η p)
      (∀ p, 0 < α_dock p ∧ α_dock p ≤ 1 / 200 ∧
        e' p ≠ 0 ∧ |e' p| ≤ 1 / 4 ∧ 0 < η p ∧ (5 / 2) * η p < 1 / 4) ∧
      (∀ p, G.r_col (y p) ≤ ‖(u_stop p).1‖ ∧ ‖(u_stop p).1‖ = 1 - η p) ∧
      Pairwise (Disjoint on T_chord) ∧ LocallyFinite T_chord ∧
      Pairwise (Disjoint on T_under) ∧ LocallyFinite T_under ∧
      Pairwise (Disjoint on B_dock') ∧ LocallyFinite B_dock' ∧
      (∀ p q, p ≠ q → Disjoint (T_under p) (B_dock' q)) ∧
      (∀ p, Disjoint (T_chord p) (s2bZopen Qv S1) ∧ Disjoint (T_chord p) (s2bZcore sep (y p))) ∧
      (∀ p, HasControlDiameter r (extra05_r1WhitRadius η_fill)
        (Set.range (G.C (y p)).disc.framing ∪ T_chord p)) ∧
      (∀ p, Disjoint (T_under p) (v6StepDKbB Qv) ∧
        Disjoint (T_under p) (sub24Seal07AllDockObstacles sep) ∧
        (∀ m sgn a v (ha : |a| ≤ 1 / 16) (hv0 : 0 < v) (hv : v ≤ 1 / 32),
          Disjoint (T_under p) ((SwarmV5.swarmLiftParTorus Qv hLift m sgn ha hv0 hv).torusMap ''
            swarmFullThickTorus4D))) ∧
      (∀ p, B_dock' p ⊆ (Qv.Q.cornerChart (lab p)).chart.imgBall ∧
        Disjoint (B_dock' p) (sub24Seal07AllDockObstacles sep) ∧
        (∀ m sgn a v, 0 < a → a ≤ 1 / 200 → ∀ (hv0 : 0 < v), v ≤ a / 8 →
          ∀ (ha16 : |a| ≤ 1 / 16) (hv32 : v ≤ 1 / 32),
          (m = lab p → α_forb m ≤ a) →
          Disjoint (B_dock' p) ((SwarmV5.swarmLiftParTorus Qv hLift m sgn ha16 hv0 hv32).torusMap ''
            swarmFullThickTorus4D))) ∧
      (∀ p x, x ∉ T_chord p → Φ_chord p x = x) ∧
      (∀ p, Φ_chord p ((G.C p.1.1).disc.core p.1.2.1) = (G.C (y p)).disc.core (u_stop p)) ∧
      (∀ p x, x ∉ T_under p → Φ_under p x = x) ∧
      (∀ p, Φ_under p ((G.C (y p)).disc.core (u_stop p)) =
        F_dock' p (WithLp.toLp 2 ![1 - η p, 0, 0, 0])) := by
  classical
  intro BIdx lab y
  have hCorner_pw := hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
  let α_old : BIdx → ℝ := fun p =>
    S1.parTorusAlpha (sub24Seal09BPartner p).1
      ((sub24Seal09BPartner p).2.1.cast (sep.hG_eq _)) (sub24Seal09BPartner p).2.2
  -- Step 1: Simultaneous empty-band docks strictly below `min (α_forb l) (α_min l)`
  choose α_min hαmin0 _ hαmin_le using fun l => sub24Seal07_exists_corner_minStage1Alpha hClear l
  let α_forb' : Qv.Q.S.κ → ℝ := fun l => min (α_forb l) (α_min l)
  have hαforb' : ∀ l, 0 < α_forb' l := fun l => lt_min (hαforb l) (hαmin0 l)
  obtain ⟨α_dock, e_dock, δ_r, hαd, hed, hδr, hBpw, hBlf, hBimg, hBstat, hBdon, _⟩ :=
    sub24Seal07_exists_simultaneous_emptyBand_realWallDocks hFull hClear hExtra
      lab (sub24Seal09_bLab_finite Sel) α_forb' hαforb'
      (fun _ => swarmParBeta + Real.pi) (fun _ => sub24Seal07_antipodalAngle_clear) sgn_e
  let F_dock : BIdx → Euc4 → M := fun p =>
    swCaseAAltRealWallChart Qv (lab p) (Real.arcsin (-(8 * α_dock p))) (swarmParBeta + Real.pi) (e_dock p)
  let B_dock : BIdx → Set M := fun p => F_dock p '' sub24Seal07Box (δ_r p)
  have hcenter_mem (p : BIdx) : F_dock p (WithLp.toLp 2 ![1, 0, 0, 0]) ∈ B_dock p :=
    ⟨WithLp.toLp 2 ![1, 0, 0, 0], ⟨by simp [(hδr p).1.le], by simp,
      by change (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) ∈ ClosedD2
         rw [show (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) = 0 from by ext i; fin_cases i <;> rfl]
         exact mem_closedBall_self zero_le_one⟩, rfl⟩
  -- Deduce `α_dock p < α_forb' (lab p) ≤ α_old p` from `cdxSolUltra_donorB_center_is_realWall`
  have hα_lt_old (p : BIdx) : α_dock p < α_old p := by
    have hlt_f : α_dock p < α_forb' (lab p) := by
      by_contra hge; push Not at hge
      have ha16 : |α_dock p| ≤ 1 / 16 := by rw [abs_of_pos (hαd p).1]; linarith [(hαd p).2]
      have hv0 : 0 < α_dock p / 8 := by linarith [(hαd p).1]
      have hv32 : α_dock p / 8 ≤ 1 / 32 := by linarith [(hαd p).2]
      let T := SwarmV5.swarmLiftParTorus Qv hLift (lab p) false ha16 hv0 hv32
      obtain ⟨⟨q, _, hqEq⟩, _⟩ := cdxSolUltra_donorB_center_is_realWall (hLift := hLift)
        (lab p) false ha16 hv0 hv32 T (swarmParBeta + Real.pi) (e_dock p)
      exact Set.disjoint_left.mp
        (hBdon p (lab p) false (α_dock p) (α_dock p / 8) (hαd p).1 (hαd p).2 hv0 le_rfl ha16 hv32 (fun _ => hge))
        (hcenter_mem p) ⟨torusBasisBMap q, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
          (torusBasisBMap_mem_model q), hqEq⟩
    exact hlt_f.trans_le ((min_le_right _ _).trans (hαmin_le (lab p) _ _ _ rfl))
  -- `α_dock` is injective on each corner `{p | lab p = l}`
  have hα_inj : ∀ {p q : BIdx}, lab p = lab q → α_dock p = α_dock q → p = q := by
    intro p q hlab hαeq
    by_contra hpq
    have hEq : F_dock p (WithLp.toLp 2 ![1, 0, 0, 0]) = F_dock q (WithLp.toLp 2 ![1, 0, 0, 0]) := by
      dsimp only [F_dock]; rw [hlab, hαeq]
      dsimp only [swCaseAAltRealWallChart, swCaseAAltRealWallModel]
      apply congrArg _; apply congrArg swarmMeridianBExt; apply congrArg euc2ProdToEuc4
      apply Prod.ext <;> simp
    exact Set.disjoint_left.mp (hBpw hpq) (hcenter_mem p) (hEq ▸ hcenter_mem q)
  -- Step 2: Uniform pre-wall collar band `δ_pre l` per corner `l` + guiding chords (`SwAlphaBody_06`)
  let S_fin (l : Qv.Q.S.κ) : Finset BIdx := (sub24Seal09_bLab_finite Sel l).toFinset
  let w_min (l : Qv.Q.S.κ) : ℝ := if h : (S_fin l).Nonempty then 4 * (S_fin l).inf' h α_dock else 1 / 200
  have hwmin0 (l : Qv.Q.S.κ) : 0 < w_min l := by
    dsimp only [w_min]; split_ifs with h
    · exact mul_pos (by norm_num) ((Finset.lt_inf'_iff h).mpr fun p _ => (hαd p).1)
    · norm_num
  have hwmin_le (l : Qv.Q.S.κ) : w_min l ≤ 1 / 20 := by
    dsimp only [w_min]; split_ifs with h
    · obtain ⟨p, hp⟩ := h
      have := Finset.inf'_le α_dock hp; linarith [(hαd p).2]
    · norm_num
  choose δ_pre hδpre0 hδpre14 hPre using fun l =>
    sub24Seal08_capB_preWallBand_clear_all hClear hExtra l (hwmin0 l) (hwmin_le l) le_rfl
  obtain ⟨d, t_max, ε_t, _, w_att, Ψ_aff, hd, ht0, hεt0, _, hw_att, haxis,
      hTcd, hTbij, hTinj, hTpw, hTlf, hTdiam, hTZc, _, _, hT0, _⟩ :=
    swAlphaBody06_actual_simultaneous_straightTubeCharts (sep := sep) hFull G Sel
      (fun _ => 1) (fun _ => 1) (fun _ => zero_lt_one) (fun _ => zero_lt_one)
      (δ_tip := 1 / 2) (by norm_num) (by norm_num)
  -- Step 3: Per-corner gap `gap l`, rank `rk p`, staircase `η p = ε₀ l * 4^(rk p) / 4^(N_l)`
  let P_pair (l : Qv.Q.S.κ) : Finset (BIdx × BIdx) :=
    (S_fin l ×ˢ S_fin l).filter fun pq => α_dock pq.2 < α_dock pq.1
  let gap (l : Qv.Q.S.κ) : ℝ :=
    min (if h : (S_fin l).Nonempty then (S_fin l).inf' h α_dock else 1 / 200)
      (if h : (P_pair l).Nonempty then (P_pair l).inf' h (fun pq => α_dock pq.1 - α_dock pq.2) else 1 / 200)
  have hgap0 (l : Qv.Q.S.κ) : 0 < gap l := by
    refine lt_min ?_ ?_
    · split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun p _ => (hαd p).1
      · norm_num
    · split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun pq hpq => sub_pos.mpr (Finset.mem_filter.mp hpq).2
      · norm_num
  have hgap_diff {p q : BIdx} (hlab : lab p = lab q) (hlt : α_dock q < α_dock p) :
      gap (lab p) ≤ α_dock p - α_dock q := by
    have hpS : p ∈ S_fin (lab p) := (sub24Seal09_bLab_finite Sel _).mem_toFinset.mpr rfl
    have hqS : q ∈ S_fin (lab p) := (sub24Seal09_bLab_finite Sel _).mem_toFinset.mpr hlab.symm
    have hmem : (p, q) ∈ P_pair (lab p) := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpS, hqS⟩, hlt⟩
    refine (min_le_right _ _).trans ?_
    rw [dite_eq_left ⟨(p, q), hmem⟩]; exact Finset.inf'_le _ hmem
  let m_rad (p : BIdx) : ℝ := min (δ_r p) (1 - max (1 / 2) (G.r_col (y p)))
  have hmrad0 (p : BIdx) : 0 < m_rad p :=
    lt_min (hδr p).1 (sub_pos.mpr (max_lt (by norm_num) (G.hr_col (y p)).2))
  let ε₀ (l : Qv.Q.S.κ) : ℝ :=
    min (δ_pre l / 2) (if h : (S_fin l).Nonempty then (S_fin l).inf' h m_rad else 1 / 4)
  have hε0_pos (l : Qv.Q.S.κ) : 0 < ε₀ l := by
    refine lt_min (half_pos (hδpre0 l)) ?_
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun p _ => hmrad0 p
    · norm_num
  have hε0_mrad (p : BIdx) : ε₀ (lab p) ≤ m_rad p := by
    have hpS : p ∈ S_fin (lab p) := (sub24Seal09_bLab_finite Sel _).mem_toFinset.mpr rfl
    refine (min_le_right _ _).trans ?_
    rw [dite_eq_left ⟨p, hpS⟩]; exact Finset.inf'_le m_rad hpS
  let rk (p : BIdx) : ℕ := ((S_fin (lab p)).filter fun q => α_dock p < α_dock q).card
  have hrk_lt (p : BIdx) : rk p < (S_fin (lab p)).card := by
    have hpS : p ∈ S_fin (lab p) := (sub24Seal09_bLab_finite Sel _).mem_toFinset.mpr rfl
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun hEq => by
        have := hEq ▸ hpS; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
  have hrk_anti {p q : BIdx} (hlab : lab p = lab q) (hlt : α_dock q < α_dock p) : rk p < rk q := by
    have hq_eq : S_fin (lab q) = S_fin (lab p) := by rw [hlab]
    dsimp only [rk]; rw [hq_eq]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr => ?_, fun hEq => ?_⟩)
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, hlt.trans (Finset.mem_filter.mp hr).2⟩
    · have hpS : p ∈ S_fin (lab p) := (sub24Seal09_bLab_finite Sel _).mem_toFinset.mpr rfl
      have hp_in : p ∈ (S_fin (lab p)).filter (fun r => α_dock q < α_dock r) :=
        Finset.mem_filter.mpr ⟨hpS, hlt⟩
      rw [← hEq] at hp_in; exact lt_irrefl _ (Finset.mem_filter.mp hp_in).2
  let η : BIdx → ℝ := fun p => ε₀ (lab p) * (4 : ℝ) ^ rk p / (4 : ℝ) ^ (S_fin (lab p)).card
  have hη_pos (p : BIdx) : 0 < η p := by positivity [hε0_pos (lab p)]
  have hη_le4 (p : BIdx) : η p ≤ ε₀ (lab p) / 4 := by
    have hpow : (4 : ℝ) ^ (rk p + 1) ≤ (4 : ℝ) ^ (S_fin (lab p)).card :=
      pow_le_pow_right₀ (by norm_num) (hrk_lt p)
    rw [pow_succ] at hpow
    have hdiv : (4 : ℝ) ^ rk p / (4 : ℝ) ^ (S_fin (lab p)).card ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp only [η]; rw [mul_div_assoc]
    have h4 : ε₀ (lab p) * (1 / 4) = ε₀ (lab p) / 4 := by ring
    rw [← h4]; exact mul_le_mul_of_nonneg_left hdiv (hε0_pos (lab p)).le
  have hη_step {p q : BIdx} (hlab : lab p = lab q) (hlt : α_dock q < α_dock p) : 4 * η p ≤ η q := by
    have h1 : rk p + 1 ≤ rk q := hrk_anti hlab hlt
    have hpow : (4 : ℝ) ^ (rk p + 1) ≤ (4 : ℝ) ^ rk q := pow_le_pow_right₀ (by norm_num) h1
    rw [pow_succ] at hpow
    dsimp only [η]; rw [hlab]
    have hpos : (0 : ℝ) < (4 : ℝ) ^ (S_fin (lab q)).card := by positivity
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hpos]
    nlinarith [hε0_pos (lab q)]
  -- Scaled `e' p` so `|e' p| ≤ min |e_dock p| (gap (lab p) / 4)` and `B_dock' p ⊆ B_dock p`
  have hed_ne (p : BIdx) : e_dock p ≠ 0 := by rw [hed p]; split_ifs <;> linarith [(hαd p).1]
  have hed_abs (p : BIdx) : |e_dock p| ≤ 1 / 4 := by
    rw [hed p]; split_ifs
    · rw [abs_neg, abs_of_pos (half_pos (hαd p).1)]; linarith [(hαd p).2]
    · rw [abs_of_pos (half_pos (hαd p).1)]; linarith [(hαd p).2]
  let lam_e (p : BIdx) : ℝ := min 1 (gap (lab p) / (4 * |e_dock p|))
  have hlam0 (p : BIdx) : 0 < lam_e p :=
    lt_min zero_lt_one (div_pos (hgap0 (lab p)) (mul_pos (by norm_num) (abs_pos.mpr (hed_ne p))))
  have hlam1 (p : BIdx) : lam_e p ≤ 1 := min_le_left _ _
  let e' (p : BIdx) : ℝ := lam_e p * e_dock p
  have he'_ne (p : BIdx) : e' p ≠ 0 := mul_ne_zero (hlam0 p).ne' (hed_ne p)
  have he'_abs (p : BIdx) : |e' p| ≤ |e_dock p| := by
    dsimp only [e']; rw [abs_mul, abs_of_pos (hlam0 p)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hlam1 p)
  have he'_gap (p : BIdx) : |e' p| ≤ gap (lab p) / 4 := by
    dsimp only [e']; rw [abs_mul, abs_of_pos (hlam0 p)]
    have h1 := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (abs_pos.mpr (hed_ne p)))).mp
      (min_le_right 1 (gap (lab p) / (4 * |e_dock p|)))
    linarith
  let F_dock' (p : BIdx) : Euc4 → M :=
    swCaseAAltRealWallChart Qv (lab p) (Real.arcsin (-(8 * α_dock p))) (swarmParBeta + Real.pi) (e' p)
  let B_dock' (p : BIdx) : Set M := F_dock' p '' sub24Seal07Box ((5 / 2) * η p)
  have hB'_sub (p : BIdx) : B_dock' p ⊆ B_dock p := by
    rintro _ ⟨z, hz, rfl⟩
    have hδ_le : (5 / 2) * η p ≤ δ_r p := by
      have h1 := (hη_le4 p).trans (div_le_div_of_nonneg_right ((hε0_mrad p).trans (min_le_left _ _)) (by norm_num))
      linarith [(hδr p).1]
    refine ⟨WithLp.toLp 2 ![z 0, z 1, lam_e p * z 2, lam_e p * z 3],
      ⟨hz.1.trans hδ_le, hz.2.1, ?_⟩, ?_⟩
    · change (WithLp.toLp 2 ![lam_e p * z 2, lam_e p * z 3] : Euc 2) ∈ ClosedD2
      have hvec : (WithLp.toLp 2 ![lam_e p * z 2, lam_e p * z 3] : Euc 2) =
          lam_e p • WithLp.toLp 2 ![z 2, z 3] := by ext i; fin_cases i <;> rfl
      rw [hvec, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hlam0 p).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hlam1 p)).trans (mem_closedBall_zero_iff.mp hz.2.2)
    · dsimp only [F_dock, F_dock', swCaseAAltRealWallChart, e']; congr 1
      have hzeq : z = WithLp.toLp 2 ![z 0, z 1, z 2, z 3] := by ext i; fin_cases i <;> rfl
      conv_rhs => rw [hzeq]
      exact (swV3BGlue05_realWallModel_scale_e _ _ (e_dock p) (lam_e p) (z 0) (z 1) (z 2) (z 3)).symm
  -- Step 4: Per-`p` IVT `s_stop p ∈ (0, 1)` hitting `r_lane p = 1 - η p` + guided-chord slide `Φ_chord p`
  have hZopen_cl : IsClosed (s2bZopen Qv S1) :=
    (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hChord_ex : ∀ p : BIdx, ∃ (u_s : ClosedD2) (T_c : Set M) (Φ_c : SmoothDiffeo4D M),
      G.r_col (y p) ≤ ‖u_s.1‖ ∧ ‖u_s.1‖ = 1 - η p ∧
      T_c ⊆ ((G.C (y p)).disc.extMap ∘ (Ψ_aff p.1).toEquiv) ''
        Metric.thickening (ε_t p.1) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} ∧
      Disjoint T_c (s2bZopen Qv S1) ∧
      (∀ x, x ∉ T_c → Φ_c x = x) ∧
      Φ_c ((G.C p.1.1).disc.core p.1.2.1) = (G.C (y p)).disc.core u_s := by
    intro p
    let v₀ : ClosedD2 := (Sel.partner p.1.1 p.1.2).2
    let γ : ℝ → Euc 2 := fun s => v₀.1 + (s * t_max p.1) • d (y p)
    have hγ_cont : Continuous (fun s : ℝ => ‖γ s‖) :=
      (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).norm
    have hrl_lo : G.r_col (y p) < 1 - η p := by
      have h1 := (hη_le4 p).trans (div_le_div_of_nonneg_right
        ((hε0_mrad p).trans ((min_le_right _ _).trans (sub_le_sub_left (le_max_right _ _) 1))) (by norm_num))
      linarith [(G.hr_col (y p)).2, hη_pos p]
    have h0_lt : ‖γ 0‖ < 1 - η p := by
      simpa [γ] using (Sel.partner_lt_rcol p.1.1 p.1.2).trans hrl_lo
    have h1_eq : ‖γ 1‖ = 1 := by
      have h1 : γ 1 = (w_att p.1).1 := by simpa [γ] using (hw_att p.1).symm
      rw [h1]; exact mem_sphere_zero_iff_norm.mp (w_att p.1).2
    obtain ⟨s_stop, hs_mem, hs_eq⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) hγ_cont.continuousOn
      ⟨h0_lt.le, by rw [h1_eq]; linarith [hη_pos p]⟩
    have hs_pos : 0 < s_stop := lt_of_le_of_ne hs_mem.1 (fun h0 => by rw [← h0] at hs_eq; linarith)
    have hs_lt1 : s_stop < 1 := lt_of_le_of_ne hs_mem.2 (fun h1 => by rw [h1, h1_eq] at hs_eq; linarith [hη_pos p])
    let u_s : ClosedD2 := ⟨γ s_stop, mem_closedBall_zero_iff.mpr (by rw [hs_eq]; linarith [hη_pos p])⟩
    have hγ_lt1 : ∀ s : ℝ, 0 ≤ s → s < 1 → ‖γ s‖ < 1 := fun s hs0 hs1 => by
      have hconv : γ s = (1 - s) • γ 0 + s • γ 1 := by
        dsimp only [γ]; rw [zero_mul, zero_smul, add_zero, one_mul, smul_add, ← add_assoc,
          ← add_smul, sub_add_cancel, one_smul, smul_smul]
      rw [hconv]
      calc ‖(1 - s) • γ 0 + s • γ 1‖ ≤ ‖(1 - s) • γ 0‖ + ‖s • γ 1‖ := norm_add_le _ _
        _ = (1 - s) * ‖γ 0‖ + s * ‖γ 1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
        _ < (1 - s) * 1 + s * 1 := by rw [h1_eq]; nlinarith [h0_lt, hη_pos p]
        _ = 1 := by ring
    let Φ_t := (G.C (y p)).disc.extMap ∘ (Ψ_aff p.1).toEquiv
    have hAxis_out : ∀ s : ℝ, 0 ≤ s → s < 1 → Φ_t (WithLp.toLp 2 ![s, 0, 0, 0]) ∉ s2bZopen Qv S1 := by
      intro s hs0 hs1
      have hEq : Φ_t (WithLp.toLp 2 ![s, 0, 0, 0]) =
          (G.C (y p)).disc.core ⟨γ s, mem_closedBall_zero_iff.mpr (hγ_lt1 s hs0 hs1).le⟩ := by
        dsimp only [Φ_t, Function.comp_apply]; rw [haxis p.1 s]
        exact (G.C (y p)).disc.extMap_eq (⟨γ s, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hEq]; exact G.open_disj (y p) _ (mem_ball_zero_iff.mpr (hγ_lt1 s hs0 hs1))
    obtain ⟨ε_i, hεi0, _, hεi_sub, hεi_disj⟩ := swAlphaBody06_interior_subtube_avoid_closed (hεt0 p.1)
      (sub_pos.mpr hs_lt1) (by linarith) (hTcd p.1).continuousOn hZopen_cl hAxis_out
    let K_i : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) s_stop ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
    have hKi_eq : K_i = {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) (1 - (1 - s_stop)) ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} := by
      simp [K_i]
    rw [← hKi_eq] at hεi_sub hεi_disj
    have hKsub : {z : Euc4 | z 0 ∈ Set.Icc (0 - ε_i / 8 - ε_i / 8) (s_stop + ε_i / 8 + ε_i / 8) ∧
        z 1 ∈ Set.Icc (-(3 * (ε_i / 16))) (3 * (ε_i / 16)) ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ε_i / 4} ⊆
        Metric.thickening ε_i K_i := by
      intro z hz; rw [Metric.mem_thickening_iff]
      let t₀ : ℝ := max 0 (min s_stop (z 0))
      refine ⟨WithLp.toLp 2 ![t₀, 0, 0, 0], ⟨⟨le_max_left _ _, max_le hs_pos.le (min_le_left _ _)⟩,
        rfl, rfl, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have h0_le : |z 0 - t₀| ≤ ε_i / 4 := by
        dsimp only [t₀]; by_cases hlo : z 0 ≤ 0
        · rw [min_eq_right (by linarith), max_eq_left hlo]; exact abs_le.mpr ⟨by linarith [hz.1.1], by linarith⟩
        · by_cases hhi : s_stop ≤ z 0
          · rw [min_eq_left hhi, max_eq_right (by linarith)]; exact abs_le.mpr ⟨by linarith, by linarith [hz.1.2]⟩
          · rw [min_eq_right (le_of_not_ge hhi), max_eq_right (le_of_not_ge hlo), sub_self, abs_zero]; linarith
      have h1_le : |z 1| ≤ 3 * (ε_i / 16) := abs_le.mpr hz.2.1
      have h23_sq : z 2 ^ 2 + z 3 ^ 2 ≤ (ε_i / 4) ^ 2 := by
        have hn : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ (ε_i / 4) ^ 2 := by nlinarith [hz.2.2, norm_nonneg (euc4ToEuc2Prod z).2]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
        simpa [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs] using hn
      have hsq : ‖z - WithLp.toLp 2 ![t₀, 0, 0, 0]‖ ^ 2 = (z 0 - t₀) ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
      have h0sq : (z 0 - t₀) ^ 2 ≤ (ε_i / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0 - t₀)]
      have h1sq : z 1 ^ 2 ≤ (3 * (ε_i / 16)) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
      nlinarith [norm_nonneg (z - WithLp.toLp 2 ![t₀, 0, 0, 0])]
    obtain ⟨Φ_c, hΦc_out, _, hΦc_rig⟩ := swV3BGlue04_guidedTube_slide_diffeo Metric.isOpen_thickening
      ((hTcd p.1).mono hεi_sub) (fun z hz => hTbij p.1 z (hεi_sub hz)) ((hTinj p.1).mono hεi_sub)
      (s₀ := 0) (s₁ := s_stop) (r_t := ε_i / 8) (δ_t := ε_i / 8)
      (r_s := 3 * (ε_i / 16)) (r_in := ε_i / 16) (r_out := ε_i / 4)
      hs_pos (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hKsub
    have hEndS : Φ_t (WithLp.toLp 2 ![s_stop, 0, 0, 0]) = (G.C (y p)).disc.core u_s := by
      dsimp only [Φ_t, Function.comp_apply]; rw [haxis p.1 s_stop]
      exact (G.C (y p)).disc.extMap_eq (u_s, ⟨0, mem_closedBall_self zero_le_one⟩)
    refine ⟨u_s, Φ_t '' Metric.thickening ε_i K_i, Φ_c, hrl_lo.le.trans hs_eq.symm.le, hs_eq,
      Set.image_mono hεi_sub, hεi_disj, fun x hx => hΦc_out x fun ⟨z, hz, hzEq⟩ =>
        hx ⟨z, hKsub ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2.1, hz.2.2.le⟩, hzEq⟩, ?_⟩
    have h0r := hΦc_rig 0 0 0 (by simp; linarith) (by simp; linarith) (by simp; linarith)
    simpa only [zero_add, add_zero, PiLp.zero_apply, hT0 p.1, hEndS] using h0r
  choose u_stop T_chord Φ_chord hu_rcol hu_norm hTc_sub hTc_Zo hΦc_out hΦc_hit using hChord_ex
  -- Step 5: Per-`p` radial-lane underpass tube `T_under p` & slide `Φ_under p` (`Sub24Seal_08`)
  have hUnder_ex : ∀ p : BIdx, ∃ (T_u : Set M) (Φ_u : SmoothDiffeo4D M),
      (∀ x ∈ T_u, ∃ p_cap : StandardHandle,
        1 - (5 / 4) * η p < ‖(p_cap.1 : Euc 2)‖ ∧ ‖(p_cap.1 : Euc 2)‖ < 1 - (3 / 4) * η p ∧
        (p_cap.2 : Euc 2) 1 ≤ -(8 * α_dock p) + gap (lab p) / 2 ∧
        x = (oc.toF3S2.clean.capB (lab p)).disc.framing p_cap ∧
        x ∉ v6StepDKbB Qv ∧ x ∉ sub24Seal07AllDockObstacles sep ∧
        (∀ m sgn a v (ha : |a| ≤ 1 / 16) (hv0 : 0 < v) (hv : v ≤ 1 / 32),
          x ∉ (SwarmV5.swarmLiftParTorus Qv hLift m sgn ha hv0 hv).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ x, x ∉ T_u → Φ_u x = x) ∧
      Φ_u ((G.C (y p)).disc.core (u_stop p)) = F_dock' p (WithLp.toLp 2 ![1 - η p, 0, 0, 0]) := by
    intro p
    let l := lab p
    let r_lane := 1 - η p
    let r_lo := 1 - (5 / 4) * η p
    let r_hi := 1 - (3 / 4) * η p
    have hrlo_pre : 1 - δ_pre l ≤ r_lo := by
      have h1 := (hη_le4 p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      dsimp only [r_lo]; linarith
    have hrlo_half : (1 / 2 : ℝ) < r_lo := by linarith [hδpre14 l, hrlo_pre]
    have hxu_ne : swarmPuncDiskDiffeo2D.toEquiv (u_stop p).1 ≠ 0 := fun h0 => by
      have := norm_swarmPuncDiskDiffeo2D (u_stop p).1
      rw [h0, norm_zero, hu_norm p] at this; linarith [hrlo_half, hη_pos p]
    obtain ⟨φ₀, hφ₀⟩ := swMultiGlue03_exists_polarAngle hxu_ne
    rw [norm_swarmPuncDiskDiffeo2D] at hφ₀
    let ε_r : ℝ := η p / 4
    let ε_φ : ℝ := 1 / 4
    let r_t : ℝ := min (1 / 16) (min (α_dock p / (8 * (α_old p - α_dock p)))
      (gap l / (32 * (α_old p - α_dock p))))
    have hrt0 : 0 < r_t := lt_min (by norm_num) (lt_min
      (div_pos (hαd p).1 (by linarith [hα_lt_old p])) (div_pos (hgap0 l) (by linarith [hα_lt_old p])))
    let δ_t : ℝ := r_t / 2; let r_s : ℝ := δ_pre l / 2
    let U_u : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (-(2 * r_t)) (1 + 2 * r_t) ∧
      |z 1| < δ_pre l ∧ |z 2| < 1 ∧ |z 3| < 1}
    have hU_open : IsOpen U_u :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
          ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
    let coord := sub24Seal08UnderpassCoord r_lane φ₀ (swarmParBeta + Real.pi) (α_old p) (α_dock p) ε_r ε_φ
    let Φ_up : Euc4 → M := (oc.toF3S2.clean.capB l).disc.extMap ∘ coord
    have hαold200 : α_old p ≤ 1 / 200 :=
      (hClear.1.1.1 ⟨(sub24Seal09BPartner p).1, ⟨(sub24Seal09BPartner p).2.1.cast (sep.hG_eq _),
        (sub24Seal09BPartner p).2.2⟩⟩).2.1
    have hwmin_p : w_min l ≤ 4 * α_dock p := by
      have hpS : p ∈ S_fin l := (sub24Seal09_bLab_finite Sel l).mem_toFinset.mpr rfl
      dsimp only [w_min]; rw [dite_eq_left ⟨p, hpS⟩]; exact mul_le_mul_of_nonneg_left (Finset.inf'_le α_dock hpS) (by norm_num)
    have hDom : ∀ z ∈ U_u, 0 < r_lane + ε_r * z 3 ∧ |ε_φ * z 2| < Real.pi / 2 ∧
        r_lo < r_lane + ε_r * z 3 ∧ r_lane + ε_r * z 3 < r_hi ∧
        -(1 / 20 : ℝ) ≤ (1 - z 0) * (-(8 * α_old p)) + z 0 * (-(8 * α_dock p)) ∧
        (1 - z 0) * (-(8 * α_old p)) + z 0 * (-(8 * α_dock p)) ≤ -(w_min l) ∧
        (1 - z 0) * (-(8 * α_old p)) + z 0 * (-(8 * α_dock p)) ≤ -(8 * α_dock p) + gap l / 2 := by
      intro z hz
      have hεr0 : 0 < ε_r := by dsimp only [ε_r]; linarith [hη_pos p]
      have hz3 : |ε_r * z 3| < ε_r := by rw [abs_mul, abs_of_pos hεr0]; nlinarith [hz.2.2.2]
      have hlo : r_lo < r_lane + ε_r * z 3 := by dsimp only [r_lo, r_lane, ε_r]; linarith [(abs_lt.mp hz3).1]
      have hhi : r_lane + ε_r * z 3 < r_hi := by dsimp only [r_hi, r_lane, ε_r]; linarith [(abs_lt.mp hz3).2]
      have hφlt : |ε_φ * z 2| < Real.pi / 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < ε_φ)]; linarith [hz.2.2.1, Real.pi_gt_three]
      have hrt16 : r_t ≤ 1 / 16 := min_le_left _ _
      have hrtA := (le_div_iff₀ (show 0 < 8 * (α_old p - α_dock p) by linarith [hα_lt_old p])).mp
        ((min_le_right _ _).trans (min_le_left _ _))
      have hrtG := (le_div_iff₀ (show 0 < 32 * (α_old p - α_dock p) by linarith [hα_lt_old p])).mp
        ((min_le_right _ _).trans (min_le_right _ _))
      have hw1 : -((2 * r_t) * (8 * (α_old p - α_dock p))) ≤ z 0 * (8 * (α_old p - α_dock p)) := by
        nlinarith [hz.1.1, hα_lt_old p]
      have hw2 : z 0 * (8 * (α_old p - α_dock p)) ≤ (1 + 2 * r_t) * (8 * (α_old p - α_dock p)) := by
        nlinarith [hz.1.2, hα_lt_old p]
      exact ⟨by linarith, hφlt, hlo, hhi, by nlinarith [(hαd p).1, hαold200, hα_lt_old p],
        by linarith, by linarith⟩
    have hH : ∀ z ∈ U_u, ∃ p_cap : StandardHandle, coord z = handleToEuc4 p_cap ∧
        r_lo < ‖(p_cap.1 : Euc 2)‖ ∧ ‖(p_cap.1 : Euc 2)‖ < r_hi ∧
        (p_cap.2 : Euc 2) 1 ≤ -(8 * α_dock p) + gap l / 2 ∧
        Φ_up z = (oc.toF3S2.clean.capB l).disc.framing p_cap ∧
        Φ_up z ∉ v6StepDKbB Qv ∧ Φ_up z ∉ sub24Seal07AllDockObstacles sep ∧
        (∀ m sgn a v (ha : |a| ≤ 1 / 16) (hv0 : 0 < v) (hv : v ≤ 1 / 32),
          Φ_up z ∉ (SwarmV5.swarmLiftParTorus Qv hLift m sgn ha hv0 hv).torusMap '' swarmFullThickTorus4D) := by
      intro z hz
      obtain ⟨hr0, _, hlo, hhi, hwlo, hwhi, hwgap⟩ := hDom z hz
      set rz := r_lane + ε_r * z 3
      set φz := (1 - z 0) * φ₀ + z 0 * (swarmParBeta + Real.pi) + ε_φ * z 2
      set w1z := (1 - z 0) * (-(8 * α_old p)) + z 0 * (-(8 * α_dock p))
      let u_pt : ClosedD2 := ⟨rz • rotAngle2D φz torusBaseE0, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
        dsimp only [r_hi] at hhi; linarith [hη_pos p]⟩
      let w_pt : ClosedD2 := ⟨WithLp.toLp 2 ![z 1, w1z], by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![z 1, w1z] : Euc 2)‖ ^ 2 = z 1 ^ 2 + w1z ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have hz1 : z 1 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1, hδpre14 l]
        have hw1 : w1z ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith [hwmin0 l]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![z 1, w1z] : Euc 2)]⟩
      have hΦeq : Φ_up z = (oc.toF3S2.clean.capB l).disc.framing (u_pt, w_pt) :=
        (oc.toF3S2.clean.capB l).disc.extMap_eq (u_pt, w_pt)
      have hnu : ‖(u_pt : Euc 2)‖ = rz := by
        change ‖rz • rotAngle2D φz torusBaseE0‖ = rz
        rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
      obtain ⟨hW, hObs, hPar⟩ := hPre l rz φz (z 1) w1z (by linarith) (by dsimp only [r_hi] at hhi; linarith [hη_pos p])
        hz.2.1.le hwlo hwhi
      exact ⟨(u_pt, w_pt), rfl, hnu ▸ hlo, hnu ▸ hhi, hwgap, hΦeq, hΦeq ▸ hW, hΦeq ▸ hObs,
        fun m sgn a v ha hv0 hv => hΦeq ▸ hPar m sgn ha hv0 hv⟩
    obtain ⟨hCinj, hCbij⟩ := sub24Seal08UnderpassCoord_injOn_and_bij (r_lane := r_lane) (φ₀ := φ₀)
      (θ₀ := swarmParBeta + Real.pi) (hα_lt_old p) (by dsimp only [ε_r]; linarith [hη_pos p]) (by norm_num)
    have hΦcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_up U_u :=
      ((oc.toF3S2.clean.capB l).disc.contMDiff_extMap.contMDiffOn (s := Set.univ)).comp
        (sub24Seal08UnderpassCoord_contDiff _ _ _ _ _ _ _).contMDiff.contMDiffOn (fun _ _ => trivial)
    have hΦbij : ∀ z ∈ U_u, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_up z) ∘ Φ_up) z) := fun z hz => by
      obtain ⟨pc, hpc, _, _, _, _, _, _, _⟩ := hH z hz
      obtain ⟨hr0, hφlt, _, _, _, _, _⟩ := hDom z hz
      let c := chartAt Euc4 (Φ_up z)
      have hD1 : DifferentiableAt ℝ (c ∘ (oc.toF3S2.clean.capB l).disc.extMap) (coord z) :=
        (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (n := ∞)
          (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt (c.open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp (coord z)
          (oc.toF3S2.clean.capB l).disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hD2 := (sub24Seal08UnderpassCoord_contDiff r_lane φ₀ (swarmParBeta + Real.pi)
        (α_old p) (α_dock p) ε_r ε_φ).differentiable (by simp) z
      change Function.Bijective (fderiv ℝ ((c ∘ (oc.toF3S2.clean.capB l).disc.extMap) ∘ coord) z)
      rw [fderiv_comp z hD1 hD2]
      exact (by simpa only [c, Φ_up, Function.comp_apply, hpc] using (oc.toF3S2.clean.capB l).bij_fderiv pc).comp
        (hCbij z ⟨hr0, hφlt⟩)
    have hΦinj : Set.InjOn Φ_up U_u := fun z₁ hz₁ z₂ hz₂ hEq => by
      obtain ⟨p₁, hp₁, hlo₁, _, _, hΦ₁, _, _, _⟩ := hH z₁ hz₁
      obtain ⟨p₂, hp₂, hlo₂, _, _, hΦ₂, _, _, _⟩ := hH z₂ hz₂
      rw [hΦ₁, hΦ₂, oc.toF3S2.clean.capB_outer_eq l p₁ (by linarith),
        oc.toF3S2.clean.capB_outer_eq l p₂ (by linarith)] at hEq
      have hmod := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (swarmModelMeridianB_framing_subset_ball2 ⟨p₁, rfl⟩)))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (swarmModelMeridianB_framing_subset_ball2 ⟨p₂, rfl⟩))) hEq
      have hw0 : |(p₁.2 : Euc 2) 0| ≤ 4 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.2.1 0).trans (mem_closedBall_zero_iff.mp p₁.2.2)).trans (by norm_num)
      have hw1 : |(p₁.2 : Euc 2) 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.2.1 1).trans (mem_closedBall_zero_iff.mp p₁.2.2)
      have hpr := (swCaseAAlt_swarmMeridianBExt_eq_handle_iff p₁.1.1 p₁.2.1 hw0 hw1 p₂).mp hmod
      exact hCinj ⟨(hDom z₁ hz₁).1, (hDom z₁ hz₁).2.1⟩ ⟨(hDom z₂ hz₂).1, (hDom z₂ hz₂).2.1⟩
        (by rw [hp₁, hp₂]; unfold handleToEuc4; rw [hpr.1, hpr.2])
    have hKsub : {z : Euc4 | z 0 ∈ Set.Icc (0 - r_t - δ_t) (1 + r_t + δ_t) ∧
        z 1 ∈ Set.Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 / 2} ⊆ U_u := fun z ⟨h0, h1, h23⟩ => by
      have hn (i : Fin 2) : |((euc4ToEuc2Prod z).2) i| ≤ 1 / 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 i).trans h23
      exact ⟨⟨by dsimp only [δ_t] at h0; linarith [h0.1, hrt0], by dsimp only [δ_t] at h0; linarith [h0.2, hrt0]⟩,
        abs_lt.mpr ⟨by dsimp only [r_s] at h1; linarith [h1.1, hδpre0 l], by dsimp only [r_s] at h1; linarith [h1.2, hδpre0 l]⟩,
        (hn 0).trans_lt (by norm_num), (hn 1).trans_lt (by norm_num)⟩
    obtain ⟨Φ_u, hΦu_out, _, hΦu_rig⟩ := swV3BGlue04_guidedTube_slide_diffeo hU_open hΦcd hΦbij hΦinj
      (s₀ := 0) (s₁ := 1) (r_t := r_t) (δ_t := δ_t) (r_s := r_s) (r_in := 1 / 4) (r_out := 1 / 2)
      zero_lt_one hrt0 (half_pos hrt0) (half_pos (hδpre0 l)) (by norm_num) (by norm_num) hKsub
    have hEnd0 : Φ_up (WithLp.toLp 2 ![0, 0, 0, 0]) = (G.C (y p)).disc.core (u_stop p) := by
      let bp := sub24Seal09BPartner p
      let v0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      have hy_eq : y p = ⟨bp.1, ⟨Sum.inr bp.2.1, bp.2.2⟩⟩ := sub24Seal09BPartner_eq p
      have hcol : G.r_col ⟨bp.1, ⟨Sum.inr bp.2.1, bp.2.2⟩⟩ ≤ ‖(u_stop p).1‖ := by rw [← hy_eq]; exact hu_rcol p
      have hhalf : (1 / 2 : ℝ) ≤ ‖(u_stop p).1‖ := (G.hr_col _).1.trans hcol
      have hb := S1.parTorus_bounds bp.1 (bp.2.1.cast (sep.hG_eq bp.1)) bp.2.2
      obtain ⟨u', w', hu', hw', _, _, hsub⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capB l)
        (S1.parTorusSgn bp.1 (bp.2.1.cast (sep.hG_eq bp.1)) bp.2.2) (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2 (u_stop p, v0)
      have hGC : (G.C (y p)).disc.core (u_stop p) = (oc.toF3S2.clean.capB l).disc.framing (u', w') := by
        rw [hy_eq]; exact (G.collar _ (u_stop p, v0) hcol).trans ((sep.hCpar_collar bp.1 bp.2.1 bp.2.2 (u_stop p, v0) hhalf).2.trans hsub)
      rw [hGC, ← (oc.toF3S2.clean.capB l).disc.extMap_eq (u', w')]
      dsimp only [Φ_up, Function.comp_apply]; congr 1
      dsimp only [coord, sub24Seal08UnderpassCoord, handleToEuc4]; congr 1; apply Prod.ext
      · rw [hu', hφ₀, hu_norm p]; simp [r_lane]
      · rw [hw']; ext i; fin_cases i <;> simp [v0, α_old, bp]
    have hEnd1 : Φ_up (WithLp.toLp 2 ![1, 0, 0, 0]) = F_dock' p (WithLp.toLp 2 ![r_lane, 0, 0, 0]) := by
      have hz1 : (WithLp.toLp 2 ![1, 0, 0, 0] : Euc4) ∈ U_u :=
        ⟨⟨by change -(2 * r_t) < 1; linarith, by change (1 : ℝ) < 1 + 2 * r_t; linarith⟩,
         by simp [hδpre0 l], by simp, by simp⟩
      obtain ⟨p₁, hp₁, hlo₁, _, _, hΦ₁, _, _, _⟩ := hH _ hz1
      rw [hΦ₁, oc.toF3S2.clean.capB_outer_eq l p₁ (by linarith)]
      unfold F_dock' swCaseAAltRealWallChart swCaseAAltRealWallModel; congr 1
      change swarmMeridianBExt (handleToEuc4 p₁) = _; rw [← hp₁]
      have hsin : Real.sin (Real.arcsin (8 * α_dock p)) = 8 * α_dock p :=
        Real.sin_arcsin (by linarith [(hαd p).1]) (by linarith [(hαd p).2])
      dsimp only [coord, sub24Seal08UnderpassCoord]
      apply congrArg swarmMeridianBExt; apply congrArg euc2ProdToEuc4; apply Prod.ext
      · simp
      · ext i; fin_cases i; simp; simp [hsin]
    refine ⟨Φ_up '' U_u, Φ_u, fun _ ⟨z, hz, rfl⟩ => by
        obtain ⟨pc, _, hlo, hhi, hwgap, hΦ, hW, hObs, hPar⟩ := hH z hz
        exact ⟨pc, hlo, hhi, hwgap, hΦ, hW, hObs, hPar⟩,
      fun x hx => hΦu_out x fun ⟨z, hz, hzEq⟩ =>
        hx ⟨z, hKsub ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2.1, hz.2.2.le⟩, hzEq⟩, ?_⟩
    have h0 := hΦu_rig 0 0 0 (by simp [hrt0.le]) (by simp; linarith [hδpre0 l]) (by simp)
    simpa only [add_zero, PiLp.zero_apply, hEnd0, hEnd1] using h0
  choose T_under Φ_under hTu_prop hΦu_out hΦu_hit using hUnder_ex
  -- Step 6: Pairwise disjointness & local finiteness of `T_under` and `Disjoint (T_under p) (B_dock' q)`!
  have hTu_img (p : BIdx) : T_under p ⊆ (Qv.Q.cornerChart (lab p)).chart.imgBall := by
    intro x hx; obtain ⟨pc, hlo, _, _, hEq, _, _, _⟩ := hTu_prop p x hx
    have hr12 : (1 / 2 : ℝ) ≤ ‖(pc.1 : Euc 2)‖ := by
      have h1 := (hη_le4 p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      linarith [hδpre14 (lab p)]
    rw [hEq, oc.toF3S2.clean.capB_outer_eq (lab p) pc hr12]
    exact (Qv.Q.cornerChart (lab p)).chart.scaledEmbed_mem_imgBall
      (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmModelMeridianB_framing_subset_ball2 ⟨pc, rfl⟩))
  have hTu_pw : Pairwise (Disjoint on T_under) := by
    intro p q hpq; rw [Set.disjoint_left]; intro x hxp hxq
    by_cases hlab : lab p = lab q
    · obtain ⟨p₁, hlo₁, hhi₁, _, hEq₁, _, _, _⟩ := hTu_prop p x hxp
      obtain ⟨p₂, hlo₂, hhi₂, _, hEq₂, _, _, _⟩ := hTu_prop q x hxq
      have h12 : (1 / 2 : ℝ) ≤ ‖(p₁.1 : Euc 2)‖ ∧ (1 / 2 : ℝ) ≤ ‖(p₂.1 : Euc 2)‖ := by
        have h1 := (hη_le4 p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        have h2 := (hη_le4 q).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        exact ⟨by linarith [hδpre14 (lab p)], by linarith [hδpre14 (lab q)]⟩
      have hmod := (Qv.Q.cornerChart (lab p)).chart.scaledEmbed_injOn (Qv.Q.cornerChart (lab p)).scale_four.le
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (swarmModelMeridianB_framing_subset_ball2 ⟨p₁, rfl⟩)))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (swarmModelMeridianB_framing_subset_ball2 ⟨p₂, rfl⟩)))
        (by rw [← oc.toF3S2.clean.capB_outer_eq (lab p) p₁ h12.1, ← hEq₁, hEq₂, ← hlab,
          oc.toF3S2.clean.capB_outer_eq (lab p) p₂ h12.2])
      have hw0 : |(p₁.2 : Euc 2) 0| ≤ 4 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.2.1 0).trans (mem_closedBall_zero_iff.mp p₁.2.2)).trans (by norm_num)
      have hw1 : |(p₁.2 : Euc 2) 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.2.1 1).trans (mem_closedBall_zero_iff.mp p₁.2.2)
      have hn_eq : ‖(p₁.1 : Euc 2)‖ = ‖(p₂.1 : Euc 2)‖ :=
        congrArg norm ((swCaseAAlt_swarmMeridianBExt_eq_handle_iff p₁.1.1 p₁.2.1 hw0 hw1 p₂).mp hmod).1
      rcases lt_or_gt_of_ne (fun h => hpq (hα_inj hlab h)) with hlt | hgt
      · linarith [hη_step hlab.symm hlt, hη_pos q]
      · linarith [hη_step hlab hgt, hη_pos p]
    · exact Set.disjoint_left.mp (hCorner_pw hlab) (hTu_img p hxp) (hTu_img q hxq)
  have hTu_lf : LocallyFinite T_under := by
    intro x
    obtain ⟨U, hUx, hFinK⟩ := hFull.toExtraCore.cornerChart_imgBall_lf x
    refine ⟨U, hUx, (hFinK.biUnion fun l _ => sub24Seal09_bLab_finite Sel l).subset fun p ⟨y, hyT, hyU⟩ => ?_⟩
    exact Set.mem_biUnion ⟨y, hTu_img p hyT, hyU⟩ rfl
  have hTu_disj_Bd : ∀ p q, p ≠ q → Disjoint (T_under p) (B_dock' q) := by
    intro p q hpq; rw [Set.disjoint_left]; intro x hxp hxq
    by_cases hlab : lab p = lab q
    · obtain ⟨p₁, hlo₁, hhi₁, hwgap₁, hEq₁, _, _, _⟩ := hTu_prop p x hxp
      rcases hxq with ⟨z, hz, hzEq⟩
      have h12 : (1 / 2 : ℝ) ≤ ‖(p₁.1 : Euc 2)‖ := by
        have h1 := (hη_le4 p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        linarith [hδpre14 (lab p)]
      have hθq : |Real.arcsin (-(8 * α_dock q))| ≤ 3 / 4 := by
        have h1 : |-(8 * α_dock q)| ≤ 1 / 2 := by rw [abs_neg, abs_of_pos (by linarith [(hαd q).1])]; linarith [(hαd q).2]
        have h2 := Real.abs_arcsin_le_two_mul_abs (x := -(8 * α_dock q)) (by linarith)
        linarith
      have hcosq : (1 / 2 : ℝ) < Real.cos (Real.arcsin (-(8 * α_dock q))) := by
        have hsq : Real.arcsin (-(8 * α_dock q)) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Real.arcsin (-(8 * α_dock q)))]
        linarith [Real.one_sub_sq_div_two_le_cos (x := Real.arcsin (-(8 * α_dock q)))]
      have hz_box : z ∈ sub24Seal06WallBox := by
        have hδq : (5 / 2) * η q < 1 / 4 := by
          have h1 := (hη_le4 q).trans (div_le_div_of_nonneg_right ((hε0_mrad q).trans (min_le_left _ _)) (by norm_num))
          linarith [(hδr q).1, (hδr q).2]
        have hn2 : |z 2| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![z 2, z 3] : Euc 2) 0).trans
          (mem_closedBall_zero_iff.mp hz.2.2)
        have hn3 : |z 3| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![z 2, z 3] : Euc 2) 1).trans
          (mem_closedBall_zero_iff.mp hz.2.2)
        exact ⟨by linarith [(abs_le.mp hz.1).1], by linarith [(abs_le.mp hz.1).2],
          by linarith [hz.2.1], by linarith, by linarith⟩
      have hmod := (Qv.Q.cornerChart (lab q)).chart.scaledEmbed_injOn (Qv.Q.cornerChart (lab q)).scale_four.le
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          ((sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw (lab q) hθq (he'_ne q)
            ((he'_abs q).trans (hed_abs q))).2.2.2.2 z hz_box)))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (swarmModelMeridianB_framing_subset_ball2 ⟨p₁, rfl⟩)))
        (by rw [← hlab] at hzEq ⊢; exact hzEq.trans (hEq₁.trans (oc.toF3S2.clean.capB_outer_eq (lab p) p₁ h12)))
      let u_q : Euc 2 := z 0 • rotAngle2D (swarmParBeta + Real.pi + e' q * z 2) torusBaseE0
      let w_q : Euc 2 := WithLp.toLp 2 ![z 1 * (Real.cos (Real.arcsin (-(8 * α_dock q)) + e' q * z 3) /
        Real.cos (Real.arcsin (-(8 * α_dock q)))), Real.sin (Real.arcsin (-(8 * α_dock q)) + e' q * z 3)]
      have hw0 : |w_q 0| ≤ 4 := by
        change |z 1 * _| ≤ 4
        rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < Real.cos (Real.arcsin (-(8 * α_dock q))))]
        have h1 : |Real.cos (Real.arcsin (-(8 * α_dock q)) + e' q * z 3)| /
            Real.cos (Real.arcsin (-(8 * α_dock q))) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith [Real.abs_cos_le_one (Real.arcsin (-(8 * α_dock q)) + e' q * z 3)]
        nlinarith [hz.2.1, abs_nonneg (z 1)]
      have hw1 : |w_q 1| ≤ 1 := Real.abs_sin_le_one _
      have hpr := (swCaseAAlt_swarmMeridianBExt_eq_handle_iff u_q w_q hw0 hw1 p₁).mp hmod
      have hnu_q : ‖(p₁.1 : Euc 2)‖ = z 0 := by
        rw [← hpr.1]; dsimp only [u_q]
        rw [norm_smul, Real.norm_of_nonneg hz_box.1.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
      have hw1_eq : Real.sin (Real.arcsin (-(8 * α_dock q)) + e' q * z 3) = (p₁.2 : Euc 2) 1 :=
        congrArg (fun v : Euc 2 => v 1) hpr.2
      rcases lt_or_gt_of_ne (fun h => hpq (hα_inj hlab h)) with hlt | hgt
      · -- `α_dock p < α_dock q`, so `rk p > rk q`, hence `4 * η q ≤ η p` → `‖p₁.1‖ < 1 - (3/4) η p < 1 - (5/2) η q ≤ z 0`!
        linarith [hη_step hlab.symm hlt, hη_pos q, (abs_le.mp hz.1).1, hnu_q, hhi₁]
      · -- `α_dock q < α_dock p` → `w₁` separated by `gap (lab p)`!
        have hn3 : |z 3| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![z 2, z 3] : Euc 2) 1).trans
          (mem_closedBall_zero_iff.mp hz.2.2)
        have hlip := Real.lipschitzWith_sin.dist_le_mul (Real.arcsin (-(8 * α_dock q)) + e' q * z 3)
          (Real.arcsin (-(8 * α_dock q)))
        rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, NNReal.coe_one, one_mul,
          Real.sin_arcsin (by linarith [(hαd q).2]) (by linarith [(hαd q).1])] at hlip
        have hez : |e' q * z 3| ≤ gap (lab p) / 4 := by
          rw [abs_mul]; nlinarith [he'_gap q, hlab, abs_nonneg (e' q), abs_nonneg (z 3)]
        linarith [(abs_le.mp (hlip.trans hez)).1, hw1_eq, hwgap₁, hgap_diff hlab hgt, hgap0 (lab p)]
    · exact Set.disjoint_left.mp (hCorner_pw hlab) (hTu_img p hxp) (hBimg q (hB'_sub q hxq))
  refine ⟨α_dock, e', η, u_stop, T_chord, T_under, Φ_chord, Φ_under,
    fun p => ⟨(hαd p).1, (hαd p).2, he'_ne p, (he'_abs p).trans (hed_abs p), hη_pos p, by
      have h1 := (hη_le4 p).trans (div_le_div_of_nonneg_right ((hε0_mrad p).trans (min_le_left _ _)) (by norm_num))
      linarith [(hδr p).1, (hδr p).2]⟩,
    fun p => ⟨hu_rcol p, hu_norm p⟩,
    fun p q hpq => (hTpw (Subtype.val_injective.ne hpq)).mono (hTc_sub p) (hTc_sub q),
    (hTlf.comp_injective Subtype.val_injective).subset hTc_sub,
    hTu_pw, hTu_lf,
    fun p q hpq => (hBpw hpq).mono (hB'_sub p) (hB'_sub q), hBlf.subset hB'_sub,
    hTu_disj_Bd,
    fun p => ⟨hTc_Zo p, (hTZc p.1).mono_left (hTc_sub p)⟩,
    fun p => (hTdiam p.1).mono (Set.union_subset_union_right _ (hTc_sub p)),
    fun p => ⟨Set.disjoint_left.mpr fun x hx => (hTu_prop p x hx).2.2.2.2.2.1,
      Set.disjoint_left.mpr fun x hx => (hTu_prop p x hx).2.2.2.2.2.2.1,
      fun m sgn a v ha hv0 hv => Set.disjoint_left.mpr fun x hx =>
        (hTu_prop p x hx).2.2.2.2.2.2.2 m sgn a v ha hv0 hv⟩,
    fun p => ⟨(hB'_sub p).trans (hBimg p), (hBstat p).mono_left (hB'_sub p),
      fun m sgn a v ha0 ha200 hv0 hva ha16 hv32 hforb =>
        (hBdon p m sgn a v ha0 ha200 hv0 hva ha16 hv32 fun hm => (min_le_left _ _).trans (hforb hm)).mono_left
          (hB'_sub p)⟩,
    hΦc_out, hΦc_hit, hΦu_out, hΦu_hit⟩


#print axioms sub24Seal09_P1Obs_subset_allDockObstacles
#print axioms sub24Seal09_bLab_finite
#print axioms sub24Seal09_simultaneous_bPartner_underpass_and_dockStaircase

end Poincare4DModern.Core
