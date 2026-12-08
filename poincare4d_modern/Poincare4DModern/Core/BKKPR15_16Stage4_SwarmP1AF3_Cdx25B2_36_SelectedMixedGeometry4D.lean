import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_33_OnlyStereoResidual4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_67_WideVerticalBaseExit4D
import Poincare4DModern.Core.GPTLead29MixedHitPuncture4D

/-! Same-body geometry at a prescribed physical mixed crossing.
The output keeps both annuli on the identical selected body, with
literal boundary maps and no change in the mixed puncture.
The middle torus-to-base connector is not included. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

theorem cdx25B2_mixed_hit_sphere_and_turn
    (hProfile : Cdx25B2StereoProfilePiece)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hCase : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = false)
    {u v : ClosedD2} (hit : (G.C x).disc.core u = (G.C y).disc.core v)
    (z : BoundaryS1) {T : ℝ} (hT : 0 < T) :
    ∃ (i : Fin (D.Body.branch x).genus) (hu : u ∈ Sel.P x),
      cdx25p1_selectedPunc D x i = ⟨x,u,hu⟩ ∧
      Sel.partner x ⟨u,hu⟩ = (y,v) ∧ v ∉ Sel.P y ∧
      0 < (D.B.branch x).g ∧
      let j := D.f x i
      let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
        (⋃ w, (D.B.branch w).bodyEnv) t.1)
        (a_exit : Euc 2) (δ_out R_out : ℝ) (A : Cdx25B2RegularAnnulus M) (d : ℝ),
        0 < δ_out ∧ 1 < R_out ∧
        (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
        (∀ q : attachingRegion,
          A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
            (S1.B.base t.1).F (S1.ρ t.1)
              (euc2ProdToEuc4 (a_exit+δ_out • q.1.2.1,R_out • q.1.1.1))) ∧
        Disjoint (A.F '' cdx25B_annulus) (⋃ w, (D.B.branch w).bodyEnv) ∧
        Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B x) ∧
        Disjoint (A.F '' cdx25B_annulus)
          (stage3WhitneyObstacle P Qv.Q.S.F' ∪
            ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
        Disjoint (A.F '' cdx25B_annulus)
          (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
        HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) ∧
        Cdx25BWideExitReady D.B x j Sph d := by
  obtain ⟨i,hu,hi,hpartner,hoff,_⟩ := gpt29_mixed_hit_on_fixed_body D hCase hx hy hit
  let j := D.f x i
  let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
  have hg : 0 < (D.B.branch x).g := Nat.zero_lt_of_lt j.2
  obtain ⟨Sph⟩ := cdx25B_wide_dualSphereV2_on_body
    (cdx25B2_dualSpherePieceV2_of_profile hProfile) D.B hFull probe hClear t.1
  obtain ⟨Sph',a,δ,R,A,_,_,hδ,hR,hIn,hOut,hCar,hExact,hSphere,hSmall⟩ :=
    cdx25B_wide_vertical_base_exit D.B hFull probe hClear x j Sph z hT
  obtain ⟨d,hExit⟩ := cdx25B_wide_exit_ready_exists D.B x j Sph'
  refine ⟨i,hu,hi,hpartner,hoff,hg,Sph',a,δ,R,A,d,hδ,hR,hIn,hOut,?_,hCar,
    hExact,hSphere,hSmall,hExit⟩
  exact hCar.mono_right (subset_union_left.trans
    (subset_union_left.trans (subset_union_left.trans subset_union_left)))

#print axioms cdx25B2_mixed_hit_sphere_and_turn
end Poincare4DModern.Core
