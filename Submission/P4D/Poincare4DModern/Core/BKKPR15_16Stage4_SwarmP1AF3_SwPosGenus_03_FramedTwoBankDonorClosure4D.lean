/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_02_TwoDonorEnrichedTopCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04D_AssignedFramedDisjointExteriorTubes4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha (`SwPosGenus_03`): Full-Framed 4D Non-Circular Two-Bank Donor Package (`SwPosGenus_02` + `Sub24Prot_04D` + `CdxSolUltra_02B`)

Compact zero-duplication upgrade of `SwPosGenus_02` directly coupling ALREADY-COMPILED:
- `SwPosGenus_02.swPosGenus02_twoDonorBanks_topCaps_and_disjoint_exteriorTubes`,
- `Sub24Prot_04D.sub24Prot_04D_assigned_framed_disjoint_exterior_tubes` (full-framed 4D
  `∀ q : attachingRegion` torus-side-to-pole pairwise-disjoint exterior tubes!),
- `CdxSolUltra_02B.cdxSolUltra_assignedDonor_variableWidth_receivingCollar` (arbitrary-width,
  arbitrary-reflection framed donor receiving collars clearing `S1.T k` and full-width `v6StepDKbB Qv`!).

On fixed `(oc, probe, S1, sep, hClear, H, hExtra, G, Sel)` (the exact signature of
`SwRootWire_04.SwRootWireEnrichedV3BControlledSupply`), produces simultaneously with **ZERO circularity**:
1. Two mutually disjoint donor banks `R : Bool → CdxAstraV3BDonorFamily Sel` (`false ↦ D`, `true ↦ E`),
2. For every `i : Bool × S2BPuncIdx Sel`, BOTH thinned (`d = 1/2`) donor top caps `(CA_ext i, CB_ext i)`
   with `CdxUltra25TopCapGood`, `doublePoints.Finite`, `LocallyFinite TopFull`, open-cap clearance
   from `D_thin i`, `swPosGenus_staticObs Qv S1 ∪ Z_extra_bodies`, and EVERY other donor
   `((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D` (`j ≠ i`), AND full-framing clearance
   from every `(S1.T k).stage.toThickened.thickening`,
3. Variable-width framed receiving collars (`c_rec i ∈ (0, 1/4)`) for EVERY `i : Bool × S2BPuncIdx Sel`,
   every width `d ∈ (0, 1]`, and every reflection bit pair `(bq, bw)`, whose entire closed union
   `D_thin i ∪ A_rec '' cdx25B_annulus ⊆ ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D` clears
   every `S1.T k`, `v0AllCapBdy Qv`, `v6StepDKbB Qv`, AND every other donor's top caps (`j ≠ i`),
4. Pairwise-disjoint, locally finite **FULL-FRAMED 4D** (`∀ q : attachingRegion`) torus-side-to-pole
   exterior tubes `A_ext : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M` simultaneously avoiding
   `⋃ m, (S1.T m).stage.toThickened.thickening`, `cdxAstraV3B_donorTubeObstacle sep`, full-width
   `v6StepDKbB Qv`, `Z_tube_extra`, ALL thinned donor bodies `D_thin j`, AND ALL donor top-cap full
   framings `TopFull j`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section FramedTwoBankDonorClosure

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

/-- **Full-Framed 4D Non-Circular Two-Bank Donor Package (`swPosGenus03_framed_twoDonorBanks_topCaps_receiving_and_exteriorTubes`)**:
Combines `SwPosGenus_02` (both-sides thinned top caps) + `CdxSolUltra_02B` (variable-width framed
receiving collars) + `Sub24Prot_04D` (pairwise-disjoint full-framed 4D torus-side-to-pole exterior
tubes avoiding ALL thinned donors AND ALL top-cap full framings `TopFull j`). -/
theorem swPosGenus03_framed_twoDonorBanks_topCaps_receiving_and_exteriorTubes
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
    (hTor_clear_Zte : ∀ k (j : Fin (S1.C k).g), S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_tube_extra)
    (flipW : Bool × S2BPuncIdx Sel → Bool)
    (ρ_cap : Bool × S2BPuncIdx Sel → ℝ) (hρcap : ∀ i, 0 < ρ_cap i) :
    let J := Bool × S2BPuncIdx Sel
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
      -- 3. Variable-width arbitrary-reflection framed receiving collars (`CdxSolUltra_02B`):
      (∀ i : J,
        let H_i := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
        ∃ c : ℝ, 0 < c ∧ c < 1 / 4 ∧
          ∀ (d : ℝ), 0 < d → d ≤ 1 → ∀ (bq bw : Bool), ∃ A_rec : Cdx25B2RegularAnnulus M,
            (∀ q : attachingRegion, A_rec.F (handleToEuc4 q.1) =
              H_i (euc2ProdToEuc4 (c • tgReflX2D bq q.1.1.1, d • tgReflX2D bw q.1.2.1))) ∧
            (∀ q : attachingRegion, A_rec.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              H_i (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D bq q.1.1.1, tgReflX2D bw q.1.2.1))) ∧
            Disjoint (A_rec.F '' cdx25B_openAnnulus) (D_thin i) ∧
            (∀ k, Disjoint (D_thin i ∪ A_rec.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening) ∧
            Disjoint (D_thin i ∪ A_rec.F '' cdx25B_annulus) (v0AllCapBdy Qv) ∧
            Disjoint (D_thin i ∪ A_rec.F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
            HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
              (D_thin i ∪ A_rec.F '' cdx25B_annulus) ∧
            D_thin i ∪ A_rec.F '' cdx25B_annulus ⊆
              ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ∧
      -- 4. Pairwise-disjoint locally-finite FULL-FRAMED 4D exterior tubes avoiding ALL thinned donors & ALL top caps:
      Pairwise (Disjoint on fun i : J => (A_ext i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i : J => (A_ext i).F '' cdx25B_annulus) ∧
      (∀ i : J,
        let idx := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
        let k := idx.1
        let Φ_B := (S1.B.base k).F (S1.ρ k)
        ∃ (z : ClosedD2) (b_q : Bool) (a_exit : Euc 2) (δ_out ρ_pole R_lo R_hi : ℝ),
          Φ_B (euc2ProdToEuc4 (z.1, 0)) = ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
          0 < δ_out ∧ 0 < ρ_pole ∧ ρ_pole ≤ ρ_cap i ∧ 1 < R_lo ∧ R_lo < R_hi ∧ R_hi < 9 / 8 ∧
          (∀ u ∈ Metric.closedBall a_exit δ_out,
            (1 - 1 / 128 : ℝ) * (S1.δ k).1 idx.2.1 < ‖u - (S1.C k).u idx.2.1‖ ∧
            ‖u - (S1.C k).u idx.2.1‖ < (S1.δ k).1 idx.2.1 ∧
            1 / 4 < ‖sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u‖ ∧
            ‖sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u‖ < 1 / 4 + 1 / 1024) ∧
          (∀ q : attachingRegion,
            let u_q := a_exit + δ_out • tgReflY2D (flipW i) q.1.2.1
            (A_ext i).F (handleToEuc4 q.1) = Φ_B (euc2ProdToEuc4 (u_q, R_lo • q.1.1.1)) ∧
            (A_ext i).F (handleToEuc4 q.1) = (S1.t k).torusMap idx.2.1 (torusChordMap (euc2ProdToEuc4
              (sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u_q,
                R_lo • q.1.1.1)))) ∧
          (∀ q : attachingRegion,
            (A_ext i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              Φ_B (euc2ProdToEuc4 (z.1 + ρ_pole • tgReflY2D (flipW i) q.1.2.1,
                R_hi • q.1.1.1))) ∧
          (A_ext i).F '' cdx25B_annulus ⊆ interior (S1.B.N k) ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
            ((A_ext i).F '' cdx25B_annulus) ∧
          Disjoint ((A_ext i).F '' cdx25B_annulus) (cdxAstraV3B_donorTubeObstacle sep) ∧
          Disjoint ((A_ext i).F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
          Disjoint ((A_ext i).F '' cdx25B_annulus) Z_tube_extra ∧
          (∀ m : Qv.Q.S.κ, Disjoint ((A_ext i).F '' cdx25B_annulus) (S1.T m).stage.toThickened.thickening) ∧
          (∀ j : J, Disjoint ((A_ext i).F '' cdx25B_annulus) (D_thin j)) ∧
          (∀ j : J, Disjoint ((A_ext i).F '' cdx25B_annulus) (TopFull j))) := by
  classical
  intro J
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let θ₀ : BoundaryS1 := ⟨torusBaseE0, mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  obtain ⟨R, CA_ext, CB_ext, _, hPW, hLF, hTopFull_lf, hTopProps, _, _, _⟩ :=
    swPosGenus02_twoDonorBanks_topCaps_and_disjoint_exteriorTubes (sep := sep) Sel hFull probe
      hClear H hExtra hZeb_cl hM1_clear_Zeb hZeb_disj_ang isClosed_empty (fun _ => disjoint_empty _)
      (fun _ => θ₀)
  let TopFull (i : J) : Set M :=
    Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing
  have hTopFull_union_cl : IsClosed (⋃ i : J, TopFull i) :=
    hTopFull_lf.isClosed_iUnion fun i =>
      ((isCompact_range (CA_ext i).disc.framing.continuous).isClosed).union
        ((isCompact_range (CB_ext i).disc.framing.continuous).isClosed)
  have hTop_clear_S1 (k : Qv.Q.S.κ) :
      Disjoint (S1.T k).stage.toThickened.thickening (⋃ i : J, TopFull i) :=
    disjoint_iUnion_right.mpr fun i => ((hTopProps i).2.2.2.2.2.2.2.2.2.2 k).symm
  have hTop_base (k : Qv.Q.S.κ) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ k) (⋃ i : J, TopFull i) :=
    (hTop_clear_S1 k).mono_left (by rw [S1.stage1_thickening_eq]; exact subset_union_left)
  have hTop_tor (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (_hp : S1.isParTorus k j) :
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (⋃ i : J, TopFull i) :=
    (hTop_clear_S1 k).mono_left (by
      rw [S1.stage1_thickening_eq]
      exact (Set.subset_iUnion (fun m => (S1.t k).torusMap m '' modelPuncturedTorus4D) j).trans subset_union_right)
  have hCar : oc.toF3S2.clean.carrierUnion ⊆
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) :=
    (subset_union_left.trans subset_union_left).trans subset_union_left
  obtain ⟨A_ext, hA_pw, hA_lf, hA_dthin, hA_props⟩ :=
    sub24Prot_04D_assigned_framed_disjoint_exterior_tubes (sep := sep) R hCar hClear H flipW ρ_cap hρcap
      (hZte_cl.union hTopFull_union_cl)
      (fun k => (hRet_clear_Zte k).union_right (hTop_base k))
      (fun k j hp => (hTor_clear_Zte k j hp).union_right (hTop_tor k j hp))
  refine ⟨R, CA_ext, CB_ext, A_ext, hPW, hLF, hTopFull_lf, hTopProps,
    fun i => cdxSolUltra_assignedDonor_variableWidth_receivingCollar (R i.1) i.2,
    hA_pw, hA_lf, fun i => ?_⟩
  obtain ⟨z, b_q, a_exit, δ_out, ρ_pole, R_lo, R_hi, hpole, hδ0, hρp0, hρple,
    hRlo, hRlh, hRhi, hball, hIn, hOut, hSubN, hDiam, hD, hWall⟩ := hA_props i
  exact ⟨z, b_q, a_exit, δ_out, ρ_pole, R_lo, R_hi, hpole, hδ0, hρp0, hρple,
    hRlo, hRlh, hRhi, hball, hIn, hOut, hSubN, hDiam,
    hD.mono_right (subset_union_right.trans subset_union_left),
    hWall,
    hD.mono_right (subset_union_left.trans subset_union_right),
    fun m => hD.mono_right ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) m).trans
      (subset_union_left.trans subset_union_left)),
    fun j => hA_dthin i j.1 j.2,
    fun j => hD.mono_right ((Set.subset_iUnion TopFull j).trans
      (subset_union_right.trans subset_union_right))⟩

end FramedTwoBankDonorClosure

#print axioms swPosGenus03_framed_twoDonorBanks_topCaps_receiving_and_exteriorTubes

end Poincare4DModern.Core
