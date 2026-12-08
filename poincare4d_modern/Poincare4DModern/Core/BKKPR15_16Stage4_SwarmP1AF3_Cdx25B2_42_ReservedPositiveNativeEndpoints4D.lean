import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_41_ActualMixedNativeEndpoints4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_65_ReservedPositiveRegularExit4D

/-! Given an actual original puncture, choose a single positive-genus
body with the closed longitudinal corridor reserved and both meridian
endpoints on that same selected body. No nonempty-puncture claim is
implicit in this theorem. -/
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

theorem cdx25B2_reserved_positive_native_endpoints
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (p : S2BPuncIdx Sel)
    (lam a : Qv.Q.S.κ → ℝ) (hlam : ∀ m, 0 < lam m) (ha : ∀ m, a m < 1)
    {T : ℝ} (hT : 0 < T) :
    ∃ (δ lo hi : Qv.Q.S.κ → ℝ),
      (∀ m, 0 < δ m ∧ δ m ≤ 1/8 ∧ max (a m) (3/4 : ℝ) ≤ lo m ∧ lo m < hi m ∧ hi m < 1) ∧
      ∃ (G' : Cdx25p1CorridorGenericFamily sep)
        (hr : ∀ x, G.r_col x ≤ G'.r_col x)
        (hc : ∀ x, (G'.C x).disc.core = (G.C x).disc.core)
        (hm : ∀ x, discCoreMap4D (G'.C x).disc = discCoreMap4D (G.C x).disc),
        let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
        ∃ (D : CdxUltra25SelectedWideBodyData Sel')
          (i : Fin (D.Body.branch p.1).genus),
          cdx25p1_selectedPunc D p.1 i = (show S2BPuncIdx Sel' from p) ∧
          0 < (D.B.branch p.1).g ∧
          Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
          Disjoint (⋃ m, cdx25p1_BInteriorCorridor sep m (lam m) (δ m) (lo m) (hi m))
            (⋃ x, (D.Body.branch x).bodyEnv) ∧
          let j := D.f p.1 i
          let t := s2bParBranchTorusIdx (Sel'.partner p.1 ((D.B.branch p.1).puncEquiv j)).1
          let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
          ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
            (⋃ w, (D.B.branch w).bodyEnv) t.1)
            (a_exit : Euc 2) (δ_out R_out : ℝ) (A : Cdx25B2RegularAnnulus M) (U_nat : Set Euc4) (d : ℝ),
            IsOpen U_nat ∧
            cdx25B_nativeRetProduct (S1 := S1) t.1 (1+2*Sph.ε_punc) ⊆ U_nat ∧
            ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ ((S1.B.base t.1).F (S1.ρ t.1)) U_nat ∧
            (∀ p ∈ U_nat, Function.Bijective (fderiv ℝ
              (chartAt Euc4 ((S1.B.base t.1).F (S1.ρ t.1) p) ∘ (S1.B.base t.1).F (S1.ρ t.1)) p)) ∧
            InjOn ((S1.B.base t.1).F (S1.ρ t.1)) U_nat ∧
            A.F '' cdx25B_openAnnulus ⊆ (S1.B.base t.1).F (S1.ρ t.1) ''
              (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}) ∧
            A.F '' cdx25B_annulus ⊆ (S1.B.base t.1).F (S1.ρ t.1) ''
              (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}) ∧
            dist a_exit ((S1.C t.1).u t.2.1+(S1.δ t.1).1 t.2.1 • z.1) < T ∧
            0 < δ_out ∧ 1 < R_out ∧ R_out < 1+Sph.ε_punc ∧
            (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
            (∀ q : attachingRegion,
              A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
                (S1.B.base t.1).F (S1.ρ t.1)
                  (euc2ProdToEuc4 (a_exit+δ_out • q.1.2.1,R_out • q.1.1.1))) ∧
            Disjoint (A.F '' cdx25B_annulus) (⋃ w, (D.B.branch w).bodyEnv) ∧
            Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B p.1) ∧
            Disjoint (A.F '' cdx25B_annulus)
              (stage3WhitneyObstacle P Qv.Q.S.F' ∪
                ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
            Disjoint (A.F '' cdx25B_annulus)
              (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
            HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) ∧
            Cdx25BWideExitReady D.B p.1 j Sph d := by
  obtain ⟨δ,lo,hi,hBand,G',hr,hc,hm,D,i,hi_eq,hg,hCert,hCorr,_⟩ :=
    cdx25B_reserved_positive_regular_exit hFull probe hClear hCaseA p lam a hlam ha
  let j := D.f p.1 i
  let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
  let t := s2bParBranchTorusIdx (Sel'.partner p.1 ((D.B.branch p.1).puncEquiv j)).1
  let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  obtain ⟨Sph⟩ := cdx25B_wide_dualSphereV2_on_body cdx25B2_dualSpherePieceV2
    D.B hFull probe hClear.1 t.1
  obtain ⟨Sph',a_exit,δ_out,R_out,A,U_nat,hU,hUsub,hUcd,hUbij,hUinj,hOpen,hClosed,hDist,_,_,
    hδ,hR,hRhi,hIn,hOut,hCar,hExact,hSphere,hSmall⟩ :=
    cdx25B_wide_native_radial_exit D.B hFull probe hClear.1 p.1 j Sph z hT
  obtain ⟨d,hExit⟩ := cdx25B_wide_exit_ready_exists D.B p.1 j Sph'
  refine ⟨δ,lo,hi,hBand,G',hr,hc,hm,D,i,hi_eq,hg,hCert,hCorr,Sph',a_exit,δ_out,R_out,A,U_nat,d,
    hU,hUsub,hUcd,hUbij,hUinj,hOpen,hClosed,hDist,hδ,hR,hRhi,hIn,hOut,?_,hCar,hExact,hSphere,hSmall,hExit⟩
  exact hCar.mono_right (subset_union_left.trans
    (subset_union_left.trans (subset_union_left.trans subset_union_left)))

#print axioms cdx25B2_reserved_positive_native_endpoints
end Poincare4DModern.Core
