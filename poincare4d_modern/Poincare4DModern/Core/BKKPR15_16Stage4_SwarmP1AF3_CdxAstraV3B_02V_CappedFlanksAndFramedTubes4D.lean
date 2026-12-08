import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_02_TwoDonorEnrichedTopCaps4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04D_AssignedFramedDisjointExteriorTubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02U_TwoFlankSelectedPoleTransfers4D

/-! Two assigned donor banks, their top caps, and source parameters on a
fixed puncture selection. The exterior annuli avoid all of the chosen top
framings, and their retained-base coordinates use the actual flank images. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Classical Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

theorem cdxAstraV3B_capped_flanks_with_framed_tubes
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1) (hExtra : SwM1DonorSepExtra sep)
    (dir : S2BPuncIdx Sel → Euc2) (hdir : ∀ p, ‖dir p‖ = 1)
    (cut : S2BPuncIdx Sel → ℝ) (hcut : ∀ p, 0 < cut p)
    (flipW : Bool × S2BPuncIdx Sel → Bool) (ρ_cap : Bool × S2BPuncIdx Sel → ℝ)
    (hρcap : ∀ i, 0 < ρ_cap i) :
    let J := Bool × S2BPuncIdx Sel
    ∃ (R : Bool → CdxAstraV3BDonorFamily Sel)
      (CA : ∀ i : J, SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1) false))
      (CB : ∀ i : J, SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1) true))
      (C : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Bool → ClosedD2)
      (A : J → Cdx25B2RegularAnnulus M),
      let Top (i : J) := range (CA i).disc.framing ∪ range (CB i).disc.framing
      let D_thin (i : J) := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D
      Pairwise (Disjoint on fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite Top ∧
      (∀ i : J,
        CdxUltra25TopCapGood (sep := sep) (CA i) ∧
        CdxUltra25TopCapGood (sep := sep) (CB i) ∧
        (CA i).disc.doublePoints.Finite ∧
        (CB i).disc.doublePoints.Finite ∧
        Disjoint (D_thin i) (v6StepDKbB Qv) ∧
        Disjoint ((CA i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (D_thin i) ∧
        Disjoint ((CB i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (D_thin i) ∧
        Disjoint ((CA i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (swPosGenus_staticObs Qv S1) ∧
        Disjoint ((CB i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (swPosGenus_staticObs Qv S1) ∧
        (∀ j : J, j ≠ i →
          Disjoint ((CA i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D) ∧
          Disjoint ((CB i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D)) ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Top i) (S1.T k).stage.toThickened.thickening)) ∧
      (∀ p, 0 < s p ∧ s p < cut p) ∧
      (∀ p, (w p true).1 = p.2.1.1 + s p • dir p ∧ (w p false).1 = p.2.1.1 - s p • dir p) ∧
      (∀ p b, (C p.1).disc.core (w p b) = ((R b).torus p).torusMap (torusChordMap 0)) ∧
      (∀ (p : S2BPuncIdx Sel) (v : ClosedD2), let y := Sel.partner p.1 p.2
        (C y.1).disc.framing (y.2,v) = (G.C y.1).disc.framing (y.2,v)) ∧
      (∀ x (q : StandardHandle), G.r_col x ≤ ‖q.1.1‖ →
        (C x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (C x).disc.framing)) ∧
      LocallyFinite (fun x => range (C x).disc.framing) ∧
      Pairwise (Disjoint on fun i => (A i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i => (A i).F '' cdx25B_annulus) ∧
      (∀ i b p, Disjoint ((A i).F '' cdx25B_annulus)
        ((((R b).torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D)) ∧
      ∀ i : Bool × S2BPuncIdx Sel,
        let idx := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
        let k := idx.1
        let Φ_B := (S1.B.base k).F (S1.ρ k)
        ∃ (z : ClosedD2) (b_q : Bool) (a_exit : Euc 2) (δ_out ρ_pole R_lo R_hi : ℝ),
          Φ_B (euc2ProdToEuc4 (z.1, 0)) = (C i.2.1).disc.core (w i.2 i.1) ∧
          0 < δ_out ∧ 0 < ρ_pole ∧ ρ_pole ≤ ρ_cap i ∧ 1 < R_lo ∧ R_lo < R_hi ∧ R_hi < 9 / 8 ∧
          (∀ u ∈ Metric.closedBall a_exit δ_out,
            (1 - 1 / 128 : ℝ) * (S1.δ k).1 idx.2.1 < ‖u - (S1.C k).u idx.2.1‖ ∧
            ‖u - (S1.C k).u idx.2.1‖ < (S1.δ k).1 idx.2.1 ∧
            1 / 4 < ‖sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u‖ ∧
            ‖sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u‖ < 1 / 4 + 1 / 1024) ∧
          (∀ q : attachingRegion,
            let u_q := a_exit + δ_out • tgReflY2D (flipW i) q.1.2.1
            (A i).F (handleToEuc4 q.1) = Φ_B (euc2ProdToEuc4 (u_q, R_lo • q.1.1.1)) ∧
            (A i).F (handleToEuc4 q.1) = (S1.t k).torusMap idx.2.1 (torusChordMap (euc2ProdToEuc4
              (sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u_q,
                R_lo • q.1.1.1)))) ∧
          (∀ q : attachingRegion,
            (A i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              Φ_B (euc2ProdToEuc4 (z.1 + ρ_pole • tgReflY2D (flipW i) q.1.2.1,
                R_hi • q.1.1.1))) ∧
          (A i).F '' cdx25B_annulus ⊆ interior (S1.B.N k) ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
            ((A i).F '' cdx25B_annulus) ∧
          Disjoint ((A i).F '' cdx25B_annulus)
            ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
              cdxAstraV3B_donorTubeObstacle sep ∪ ⋃ j, Top j) ∧
          Disjoint ((A i).F '' cdx25B_annulus) (v6StepDKbB Qv) := by
  classical
  intro J
  obtain ⟨R, CA, CB, _, hR, _, hTop, hCaps, _⟩ :=
    swPosGenus02_twoDonorBanks_topCaps_and_disjoint_exteriorTubes Sel hFull probe hClear H hExtra
      (Z_extra_bodies := ∅) (Z_tube_extra := ∅) isClosed_empty (by simp)
      (disjoint_empty _) isClosed_empty (by simp) (fun _ => s32cOrthoS1)
  let Top (i : J) := range (CA i).disc.framing ∪ range (CB i).disc.framing
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  have hClosed : IsClosed (⋃ i, Top i) := hTop.isClosed_iUnion fun i =>
    (isCompact_range (CA i).disc.framing.continuous).isClosed.union
      (isCompact_range (CB i).disc.framing.continuous).isClosed
  have hStage k : Disjoint (S1.T k).stage.toThickened.thickening (⋃ i, Top i) := by
    apply disjoint_iUnion_right.mpr
    intro i
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := hCaps i
    exact (h k).symm
  obtain ⟨A, hDis, hLF, hBodies, hFaces⟩ :=
    sub24Prot_04D_assigned_framed_disjoint_exterior_tubes R
      (subset_union_left.trans (subset_union_left.trans subset_union_left)) hClear H flipW ρ_cap hρcap hClosed
      (fun k => (hStage k).mono_left (by rw [S1.stage1_thickening_eq]; exact subset_union_left))
      (fun k j _ => (hStage k).mono_left (by
        rw [S1.stage1_thickening_eq]
        exact (subset_iUnion (fun m => (S1.t k).torusMap m '' modelPuncturedTorus4D) j).trans subset_union_right))
  obtain ⟨C, s, w, hs, hw, hpole, _, hPartners, hCollar, hdiam, hCLF⟩ :=
    cdxAstraV3B_two_flank_selected_pole_transfers hFull R dir hdir cut hcut
  refine ⟨R, CA, CB, C, s, w, A, hR, hTop, ?_, hs, hw, hpole, hPartners, hCollar, hdiam, hCLF, hDis, hLF, hBodies, ?_⟩
  · simpa only [Set.union_empty] using hCaps
  · intro i
    obtain ⟨z, b, a, δ, ρ, lo, hi, hz, rest⟩ := hFaces i
    exact ⟨z, b, a, δ, ρ, lo, hi, hz.trans (hpole i.2 i.1).symm, rest⟩

#print axioms cdxAstraV3B_capped_flanks_with_framed_tubes
end Poincare4DModern.Core
