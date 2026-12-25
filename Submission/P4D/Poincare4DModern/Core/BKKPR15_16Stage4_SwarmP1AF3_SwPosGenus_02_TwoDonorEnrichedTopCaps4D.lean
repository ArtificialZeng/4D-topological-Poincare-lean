/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_01_DonorCapAndDoublePts4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01A_EnrichedSepSupply4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02G1_AssignedDisjointExteriorTubes4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02B_ArbitraryWidthAssignedDonorCollars4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha (`SwPosGenus_02`): Non-Circular Two-Bank Donor Package (Both-Sides Thinned Top Caps + Variable-Width Receiving Collars + Pairwise-Disjoint Exterior Tubes)

Directly couples ALREADY-COMPILED:
- `SwM1Donor_01A` (`SwM1DonorSepExtra sep` at `c = 1 / 512`),
- `SwPosGenus_01` (`swPosGenus_family_reservedDonor_topCaps_clear_all`, `swPosGenus_staticObs`),
- `CdxSolUltra_02` / `CdxSolUltra_02B` (`cdxSolUltra_receivingAnnulus_fullWallClear`,
  `cdxSolUltra_assignedDonor_variableWidth_receivingCollar`),
- `CdxAstraV3B_02G1` (`cdxAstraV3B_assigned_disjoint_exterior_tubes`),

in the exact **non-circular** dependency order on `J = Bool × S2BPuncIdx Sel` (`false ↦ D`, `true ↦ E`):
1. Choose `α_top` once from `swPosGenus_staticObs Qv S1 ∪ Z_extra_bodies` (closed, avoided by
   `sep.M_A1/M_B1` and `cdxUltra25B_angularReserveUnion Qv`).
2. Allocate TWO mutually disjoint donor banks `R : Bool → CdxAstraV3BDonorFamily Sel` (`false => D`,
   `true => E`) strictly below `α_top`!
3. Equip EVERY donor `i : Bool × S2BPuncIdx Sel` (thinned at literal `d = 1 / 2`) with BOTH top caps
   `(CA_ext i, CB_ext i)` satisfying `CdxUltra25TopCapGood`, `doublePoints.Finite`, open-cap
   clearance from `D_thin i`, `swPosGenus_staticObs Qv S1 ∪ Z_extra_bodies`, AND ALL other donors
   `((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D` (`j ≠ i`, hence ALSO all other framed
   receiving collars from `CdxSolUltra_02` / `CdxSolUltra_02B`!).
4. Prove the union `Z_topCaps := ⋃ j, Set.range (CA_ext j).disc.framing ∪ Set.range (CB_ext j).disc.framing`
   is locally finite, closed, and disjoint from EVERY `(S1.T k).stage.toThickened.thickening` (hence
   every `S1.B.swarmRetainedBase S1.ρ k`).
5. Feed `Z := Z_tube_extra ∪ Z_topCaps` directly into `CdxAstraV3B_02G1.cdxAstraV3B_assigned_disjoint_exterior_tubes`
   to obtain pairwise-disjoint, locally finite exterior tubes `A_ext : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M`
   simultaneously clearing `cdxAstraV3B_donorTubeObstacle sep`, full-width `v6StepDKbB Qv`, `Z_tube_extra`,
   `⋃ l, S1.T l`, ALL thinned donors `D_thin j`, AND ALL donor top-cap full framings `TopFull j`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

section TwoDonorEnrichedPackage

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

private lemma swPosGenus02_thinDonorBdy_sub_model
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (side : Bool) :
    Set.range (sub25BInj_thinDonorBoundary T hd0 hd1 side).map ⊆
      T.torusMap '' modelPuncturedTorus4D := by
  rintro _ ⟨p, rfl⟩
  have hm : (if side then torusBasisBMap p else torusBasisAMap p) ∈ modelPuncturedTorus4D := by
    cases side
    · exact (torusBasis_mem_and_not_bdry.1 p).1
    · exact (torusBasis_mem_and_not_bdry.2 p).1
  exact ⟨torusNormalScale d (if side then torusBasisBMap p else torusBasisAMap p),
    torusNormalScale_mem_torus hd0 hd1.le hm, rfl⟩

private lemma swPosGenus02_thinDonorCap_fullFraming_disj_stage1
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (side : Bool)
    (C : SmoothCap4D (sub25BInj_thinDonorBoundary T hd0 hd1 side))
    (hOpen : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (swPosGenus_staticObs Qv S1))
    (hTor : ∀ k, Disjoint (T.torusMap '' modelPuncturedTorus4D) (S1.T k).stage.toThickened.thickening)
    (k : Qv.Q.S.κ) :
    Disjoint (Set.range C.disc.framing) (S1.T k).stage.toThickened.thickening := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hmem
  by_cases hlt : ‖(p.1 : Euc2)‖ < 1
  · exact Set.disjoint_left.mp hOpen ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩
      (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, hmem⟩)))
  · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
    have hEq : C.disc.framing p = (sub25BInj_thinDonorBoundary T hd0 hd1 side).map q :=
      C.disc.agrees_boundary q
    rw [hEq] at hmem
    exact Set.disjoint_left.mp (hTor k) (swPosGenus02_thinDonorBdy_sub_model T hd0 hd1 side ⟨q, rfl⟩) hmem

private lemma swPosGenus02_donor_sub_imgBall
    {Sel : Extra05EPunctureSelection G} (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) :
    (D.torus p).torusMap '' swarmFullThickTorus4D ⊆
      (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel p)).chart.imgBall := by
  rintro _ ⟨z, hz, rfl⟩
  rw [(D.torus p).torusMap_eq]
  exact (Qv.Q.cornerChart _).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart _).scale_four.le
    ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2
        (s24c_parTorus_subset_modelParTorusShell false (D.num.offset_pos p) (D.num.offset_le p)
          (D.num.width_pos p) (D.num.width_le p) ⟨z, hz, rfl⟩))), rfl⟩

private lemma swPosGenus02_donor_punctured_sub_angularReserve
    {Sel : Extra05EPunctureSelection G} (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) :
    (D.torus p).torusMap '' modelPuncturedTorus4D ⊆ cdxUltra25B_angularReserveUnion Qv := by
  rintro _ ⟨z, hz, rfl⟩
  rw [(D.torus p).torusMap_eq]
  exact Set.mem_iUnion.mpr ⟨cdxAstra25_partnerBase Sel p, _,
    cdxUltra25B_parTorus_punctured_sub_angularReserveShell false (D.num.offset_pos p)
      (D.num.offset_le p) (D.num.width_pos p) (D.num.width_le p) ⟨z, hz, rfl⟩, rfl⟩

/-- **Non-Circular Two-Bank Enriched Donor Package (`swPosGenus02_twoDonorBanks_topCaps_and_disjoint_exteriorTubes`)**:
On fixed `(oc, probe, S1, sep, hClear, H, hExtra, G, Sel)` (the exact inputs handed to
`SwRootWireEnrichedV3BControlledSupply`) plus ANY closed pre-donor obstacle `Z_extra_bodies` avoided by
`sep.M_A1/M_B1` and `cdxUltra25B_angularReserveUnion Qv`, ANY closed tube obstacle `Z_tube_extra`
avoided by every `S1.B.swarmRetainedBase S1.ρ k`, and ANY incoming neck-ray assignment
`θ : Bool × S2BPuncIdx Sel → BoundaryS1`, builds:
1. Two mutually disjoint donor banks `R : Bool → CdxAstraV3BDonorFamily Sel` (`false ↦ D`, `true ↦ E`),
2. BOTH thinned (`d = 1/2`) donor top caps `(CA_ext i, CB_ext i)` for every `i : Bool × S2BPuncIdx Sel`,
   carrying `CdxUltra25TopCapGood`, `doublePoints.Finite`, open-cap clearance from `D_thin i`,
   `swPosGenus_staticObs Qv S1 ∪ Z_extra_bodies`, AND ALL other donors
   `((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D` (`j ≠ i`, hence ALSO every other
   variable-width receiving collar from `CdxSolUltra_02B`), PLUS full-framing local finiteness and
   disjointness from every `(S1.T k).stage.toThickened.thickening`,
3. Pairwise-disjoint, locally finite exterior tubes `A_ext : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M`
   (via `CdxAstraV3B_02G1.cdxAstraV3B_assigned_disjoint_exterior_tubes`) simultaneously clearing
   `cdxAstraV3B_donorTubeObstacle sep`, full-width `v6StepDKbB Qv`, `Z_tube_extra`, `⋃ l, S1.T l`,
   ALL thinned donors `D_thin j`, AND ALL donor top-cap full framings `TopFull j`! -/
theorem swPosGenus02_twoDonorBanks_topCaps_and_disjoint_exteriorTubes
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (hExtra : SwM1DonorSepExtra sep)
    {Z_extra_bodies Z_tube_extra : Set M}
    (hZeb_cl : IsClosed Z_extra_bodies)
    (hM1_clear_Zeb : ∀ l : Qv.Q.S.κ,
      Disjoint (Set.range (sep.M_A1 l).disc.core) Z_extra_bodies ∧
      Disjoint (Set.range (sep.M_B1 l).disc.core) Z_extra_bodies)
    (hZeb_disj_ang : Disjoint (cdxUltra25B_angularReserveUnion Qv) Z_extra_bodies)
    (hZte_cl : IsClosed Z_tube_extra)
    (hRet_clear_Zte : ∀ k : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z_tube_extra)
    (θ : Bool × S2BPuncIdx Sel → BoundaryS1) :
    let J := Bool × S2BPuncIdx Sel
    let lab : J → Qv.Q.S.κ := fun i => cdxAstra25_partnerBase Sel i.2
    ∃ (R : Bool → CdxAstraV3BDonorFamily Sel)
      (CA_ext : ∀ i : J,
        SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
      (CB_ext : ∀ i : J,
        SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
      (A_ext : J → Cdx25B2RegularAnnulus M),
      let D_thin (i : J) : Set M :=
        (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
      let TopFull (i : J) : Set M :=
        Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing
      -- 1. Combined two-bank donor disjointness & local finiteness:
      Pairwise (Disjoint on fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ∧
      -- 2. Both-sides thinned top caps (`CdxUltra25TopCapGood`, `doublePoints.Finite`, all clearances):
      LocallyFinite TopFull ∧
      (∀ i : J,
        CdxUltra25TopCapGood (sep := sep) (CA_ext i) ∧
        CdxUltra25TopCapGood (sep := sep) (CB_ext i) ∧
        (CA_ext i).disc.doublePoints.Finite ∧
        (CB_ext i).disc.doublePoints.Finite ∧
        Disjoint (D_thin i) (v6StepDKbB Qv) ∧
        Disjoint ((CA_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (D_thin i) ∧
        Disjoint ((CB_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (D_thin i) ∧
        Disjoint ((CA_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (swPosGenus_staticObs Qv S1 ∪ Z_extra_bodies) ∧
        Disjoint ((CB_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (swPosGenus_staticObs Qv S1 ∪ Z_extra_bodies) ∧
        (∀ j : J, j ≠ i →
          Disjoint ((CA_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D) ∧
          Disjoint ((CB_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D)) ∧
        (∀ k : Qv.Q.S.κ, Disjoint (TopFull i) (S1.T k).stage.toThickened.thickening)) ∧
      -- 3. Pairwise-disjoint locally finite exterior tubes avoiding ALL thinned donors & ALL top caps:
      Pairwise (Disjoint on fun i : J => (A_ext i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i : J => (A_ext i).F '' cdx25B_annulus) ∧
      (∀ i : J,
        let tIdx := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
        ∃ (z : ClosedD2) (t ρ : ℝ),
          (S1.B.base (lab i)).F (S1.ρ (lab i)) (euc2ProdToEuc4 (z.1, 0)) =
            ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
          1 / 4 - 1 / 1024 < t ∧ t < 1 / 4 ∧ 1 < ρ ∧ ρ < 9 / 8 ∧
          (∀ u : BoundaryS1, (A_ext i).F (euc2ProdToEuc4 (u.1, 0)) =
            (S1.t (lab i)).torusMap tIdx.2.1 (torusChordMap (euc2ProdToEuc4 (t • (θ i).1, ρ • u.1)))) ∧
          (∀ u : BoundaryS1, (A_ext i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • u.1, 0)) =
            (S1.B.base (lab i)).F (S1.ρ (lab i)) (euc2ProdToEuc4 (z.1, ρ • u.1))) ∧
          Disjoint ((A_ext i).F '' cdx25B_annulus) (cdxAstraV3B_donorTubeObstacle sep) ∧
          Disjoint ((A_ext i).F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
          Disjoint ((A_ext i).F '' cdx25B_annulus) Z_tube_extra ∧
          (∀ l : Qv.Q.S.κ, Disjoint ((A_ext i).F '' cdx25B_annulus) (S1.T l).stage.toThickened.thickening) ∧
          (∀ j : J, Disjoint ((A_ext i).F '' cdx25B_annulus) (D_thin j)) ∧
          (∀ j : J, Disjoint ((A_ext i).F '' cdx25B_annulus) (TopFull j)) ∧
          (A_ext i).F '' cdx25B_annulus ⊆ interior (S1.B.N (lab i)) ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
            ((A_ext i).F '' cdx25B_annulus)) := by
  classical
  intro J lab
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hZstat_cl : IsClosed (swPosGenus_staticObs Qv S1) := swPosGenus_staticObs_isClosed Qv S1
  have hM1_stat := swPosGenus_M1_clear_staticObs sep
  let Z_bodies : Set M := swPosGenus_staticObs Qv S1 ∪ Z_extra_bodies
  have hZb_cl : IsClosed Z_bodies := hZstat_cl.union hZeb_cl
  have hM1_Zb : ∀ l : Qv.Q.S.κ,
      Disjoint (Set.range (sep.M_A1 l).disc.core) Z_bodies ∧
      Disjoint (Set.range (sep.M_B1 l).disc.core) Z_bodies := fun l =>
    ⟨(hM1_stat l).1.union_right (hM1_clear_Zeb l).1, (hM1_stat l).2.union_right (hM1_clear_Zeb l).2⟩
  -- Step 1: Choose `α_top` once from `Z_bodies` (independent of donors!)
  obtain ⟨α_top, hα_top, hFam⟩ :=
    swPosGenus_family_reservedDonor_topCaps_clear_all (sep := sep) hFull (c := 1 / 512) (by norm_num)
      hExtra.hM1_inner_clear_narrow512_global hExtra.hMA1_dp_inner hExtra.hMA1_self_transv hZb_cl hM1_Zb
  -- Step 2: Allocate TWO disjoint donor banks `(D, E)` strictly below `α_top`
  obtain ⟨D, E, hD_le, hE_le, hDE_disj⟩ :=
    cdxAstraV3B_two_donor_families Sel hFull hClear (fun l => α_top l / 2) (fun l => half_pos (hα_top l).1)
  let R : Bool → CdxAstraV3BDonorFamily Sel := fun b => if b then E else D
  have hR_le : ∀ i : J, (R i.1).num.offset i.2 < α_top (lab i) := fun ⟨b, p⟩ => by
    cases b
    · exact (hD_le p).trans_lt (half_lt_self (hα_top _).1)
    · exact (hE_le p).trans_lt (half_lt_self (hα_top _).1)
  have hPW : Pairwise (Disjoint on fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) := by
    rintro ⟨b₁, p₁⟩ ⟨b₂, p₂⟩ hne
    cases b₁ <;> cases b₂
    · exact D.properties.1 (fun h => hne (by subst h; rfl))
    · exact hDE_disj p₁ p₂
    · exact (hDE_disj p₂ p₁).symm
    · exact E.properties.1 (fun h => hne (by subst h; rfl))
  have hLF : LocallyFinite (fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) := by
    intro x
    obtain ⟨U1, hU1, hF1⟩ := D.properties.2.1 x
    obtain ⟨U2, hU2, hF2⟩ := E.properties.2.1 x
    refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2, ((hF1.image (Prod.mk false)).union (hF2.image (Prod.mk true))).subset ?_⟩
    rintro ⟨b, p⟩ ⟨y, hyT, hy1, hy2⟩
    cases b
    · exact Or.inl ⟨p, ⟨y, hyT, hy1⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨y, hyT, hy2⟩, rfl⟩
  have hAng_clear_loc : Disjoint (cdxUltra25B_angularReserveUnion Qv) (s24cLocalFillUnion S1) := by
    refine disjoint_iUnion_right.mpr fun k => disjoint_iUnion_right.mpr fun j => ?_
    have hkj := hClear.1.1.2.2.2.1 k j
    cases hk : S1.kind k j with
    | parallelTorus => exact disjoint_empty _
    | localFill =>
      rw [hk] at hkj
      exact (hkj.1.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))).symm
  have hAng_clear_col : Disjoint (cdxUltra25B_angularReserveUnion Qv)
      (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) :=
    disjoint_iUnion_right.mpr fun m =>
      ((cdxUltra25B_angularReserveUnion_admissible Qv hLift hFull).2.2 m).symm
  have hT_Zb : ∀ i : J, Disjoint (((R i.1).torus i.2).torusMap '' modelPuncturedTorus4D) Z_bodies := fun i => by
    have hSub := swPosGenus02_donor_punctured_sub_angularReserve (R i.1) i.2
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_
    · exact disjoint_iUnion_right.mpr fun k => (R i.1).properties.2.2.1 i.2 k
    · exact hAng_clear_loc.mono_left hSub
    · exact hAng_clear_col.mono_left hSub
    · exact hZeb_disj_ang.mono_left hSub
  -- Step 3: Build BOTH thinned (`d = 1 / 2`) top caps for every `i : Bool × S2BPuncIdx Sel`
  have hBoth := hFam lab (fun _ => false) (fun i => (R i.1).num.offset i.2) (fun i => (R i.1).num.width i.2)
    (fun _ => 1 / 2)
    (fun i => (R i.1).num.offset_pos i.2) hR_le
    (fun i => (R i.1).num.width_pos i.2) (fun i => (R i.1).num.width_le i.2)
    (fun i => (R i.1).num.offset_bd i.2) (fun i => (R i.1).num.width_bd i.2)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun i => (R i.1).torus i.2) hPW hLF hT_Zb
  choose CA_ext hCA_good hCA_dthin hCA_zb hCA_other hCA_fin using fun i => hBoth i false
  choose CB_ext hCB_good hCB_dthin hCB_zb hCB_other hCB_fin using fun i => hBoth i true
  -- Step 4: Local finiteness, closedness & Stage-1 disjointness of ALL top-cap full framings
  have hFib (l : Qv.Q.S.κ) : {i : J | lab i = l}.Finite :=
    ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (partnerBase_finite Sel l)).subset
      (fun _ h => ⟨Set.mem_univ _, h⟩)
  have hCA_lf : LocallyFinite fun i : J => Set.range (CA_ext i).disc.framing :=
    extra05E_lf_of_finite_fiber_and_control (η := extra05_r1CapRadius η_fill)
      P.continuous_r P.proper_r lab hFib Qv.swarm_corner_balls_lf
      (fun i => ⟨(sub25BInj_thinDonorBoundary ((R i.1).torus i.2) (by norm_num) (by norm_num) false).map
          extra05E_baseAttPt,
        ⟨extra05E_baseAttPt.1, (CA_ext i).disc.agrees_boundary extra05E_baseAttPt⟩,
        swPosGenus02_donor_sub_imgBall (R i.1) i.2
          (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (swPosGenus02_thinDonorBdy_sub_model ((R i.1).torus i.2) (by norm_num) (by norm_num) false
              ⟨extra05E_baseAttPt, rfl⟩))⟩)
      (fun i => (hCA_good i).1)
  have hCB_lf : LocallyFinite fun i : J => Set.range (CB_ext i).disc.framing :=
    extra05E_lf_of_finite_fiber_and_control (η := extra05_r1CapRadius η_fill)
      P.continuous_r P.proper_r lab hFib Qv.swarm_corner_balls_lf
      (fun i => ⟨(sub25BInj_thinDonorBoundary ((R i.1).torus i.2) (by norm_num) (by norm_num) true).map
          extra05E_baseAttPt,
        ⟨extra05E_baseAttPt.1, (CB_ext i).disc.agrees_boundary extra05E_baseAttPt⟩,
        swPosGenus02_donor_sub_imgBall (R i.1) i.2
          (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (swPosGenus02_thinDonorBdy_sub_model ((R i.1).torus i.2) (by norm_num) (by norm_num) true
              ⟨extra05E_baseAttPt, rfl⟩))⟩)
      (fun i => (hCB_good i).1)
  let TopFull (i : J) : Set M := Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing
  have hTopFull_lf : LocallyFinite TopFull := by
    intro x
    obtain ⟨U1, hU1, hF1⟩ := hCA_lf x
    obtain ⟨U2, hU2, hF2⟩ := hCB_lf x
    refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2, (hF1.union hF2).subset ?_⟩
    rintro i ⟨y, hy | hy, hy1, hy2⟩
    · exact Or.inl ⟨y, hy, hy1⟩
    · exact Or.inr ⟨y, hy, hy2⟩
  have hTopFull_union_cl : IsClosed (⋃ i : J, TopFull i) :=
    hTopFull_lf.isClosed_iUnion fun i =>
      ((isCompact_range (CA_ext i).disc.framing.continuous).isClosed).union
        ((isCompact_range (CB_ext i).disc.framing.continuous).isClosed)
  have hTopFull_disj_S1 (i : J) (k : Qv.Q.S.κ) :
      Disjoint (TopFull i) (S1.T k).stage.toThickened.thickening :=
    Disjoint.union_left
      (swPosGenus02_thinDonorCap_fullFraming_disj_stage1 ((R i.1).torus i.2) (by norm_num) (by norm_num) false
        (CA_ext i) ((hCA_zb i).mono_right subset_union_left) ((R i.1).properties.2.2.1 i.2) k)
      (swPosGenus02_thinDonorCap_fullFraming_disj_stage1 ((R i.1).torus i.2) (by norm_num) (by norm_num) true
        (CB_ext i) ((hCB_zb i).mono_right subset_union_left) ((R i.1).properties.2.2.1 i.2) k)
  have hRet_clear_top (k : Qv.Q.S.κ) : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (⋃ i : J, TopFull i) :=
    disjoint_iUnion_right.mpr fun i =>
      (hTopFull_disj_S1 i k).symm.mono_left (by rw [S1.stage1_thickening_eq]; exact subset_union_left)
  -- Step 5: Pairwise-disjoint locally finite exterior tubes avoiding `Z_tube_extra ∪ ⋃ i, TopFull i`!
  have hw (k : Qv.Q.S.κ) : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Qv) :=
    (hClear.1.1.2.2.2.2.1 k).mono_right ((cdx24P2_allCapBdy_sub_outCaps oc).trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  obtain ⟨A_ext, hA_pw, hA_lf, hA_dthin, hA_props⟩ :=
    cdxAstraV3B_assigned_disjoint_exterior_tubes R H hw θ
      (hZte_cl.union hTopFull_union_cl) (fun k => (hRet_clear_Zte k).union_right (hRet_clear_top k))
  have hWall_sub : v6StepDKbB Qv ⊆ cdxAstraV3B_donorTubeObstacle sep :=
    swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy.trans (subset_union_right.trans subset_union_left)
  refine ⟨R, CA_ext, CB_ext, A_ext, hPW, hLF, hTopFull_lf, fun i => ?_, hA_pw, hA_lf, fun i => ?_⟩
  · exact ⟨hCA_good i, hCB_good i, hCA_fin i, hCB_fin i,
      ((R i.1).properties.2.2.2.2.1 i.2).mono_right (swPosGenus_v6KbB_sub_v0AllCapBdy Qv),
      hCA_dthin i, hCB_dthin i, hCA_zb i, hCB_zb i,
      fun j hji => ⟨hCA_other i j hji, hCB_other i j hji⟩,
      hTopFull_disj_S1 i⟩
  · obtain ⟨z, t, ρ, hpole, ht1, ht2, hρ1, hρ2, hIn, hOut, hDisj, hSubN, hSmall⟩ := hA_props i
    exact ⟨z, t, ρ, hpole, ht1, ht2, hρ1, hρ2, hIn, hOut,
      hDisj.mono_right (subset_union_left.trans subset_union_left),
      hDisj.mono_right (hWall_sub.trans (subset_union_left.trans subset_union_left)),
      hDisj.mono_right (subset_union_left.trans (subset_union_right.trans subset_union_left)),
      fun l => hDisj.mono_right ((Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) l).trans
        subset_union_right),
      fun j => hA_dthin i j.1 j.2,
      fun j => hDisj.mono_right ((Set.subset_iUnion TopFull j).trans
        (subset_union_right.trans (subset_union_right.trans subset_union_left))),
      hSubN, hSmall⟩

end TwoDonorEnrichedPackage

#print axioms swPosGenus02_twoDonorBanks_topCaps_and_disjoint_exteriorTubes

end Poincare4DModern.Core
