import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_33_OnlyStereoResidual4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00E3_MasterStereoPuncture4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_67_WideVerticalBaseExit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_69_ReservedPositiveSphereAndExit4D

/-!
# Frontier #3 `Sub2.5` `ChildB` — Module ChildBWire_03: Unconditional Closure of `S31CSub25DualSpherePieceV2` & Same-Body Positive-Genus Vertical Base Exit
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_03_CloseDualSpherePieceV2_4D`)

Discharges the final 2D stereographic profile residual `Cdx25B2StereoProfilePiece`
(`Cdx25B2_33_OnlyStereoResidual4D`) unconditionally from `childBWire_exists_sphere_stereo_puncture`
(`ChildBWire_01_StereoPunctureModel4D`), thereby closing:

1. `childBWire_stereoProfilePiece_uncond : Cdx25B2StereoProfilePiece`,
2. `childBWire_dualSpherePieceV2_uncond : S31CSub25DualSpherePieceV2` (Slot 4 Piece 1, `k = 0`),
3. `childBWire_wide_dualSphereV2_uncond` (unconditional `S31CSub25PuncturedDualSphereV2` on any concrete wide body `B`),
4. `childBWire_wide_vertical_base_exit_uncond` (unconditional sphere-to-vertical-base-exit annulus `A` on any `(B, x, j)` with zero `Sph` hypothesis), and
5. `childBWire_reserved_positive_punctured_sphere_and_vertical_exit` (on ONE SAME concrete positive-genus reserved wide body `D`, simultaneously exhibiting the ChildA corridor, punctured dual sphere `Sph'`, sphere-to-vertical-base-exit regular annulus `A`, and meridian departure regular annulus `E` at the exact same `(p, i)`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ChildBWireCloseDualSphereV2

/-- Exact field-for-field conversion `S31SStereoPunctureData → Cdx25B2StereoProfileData`. -/
def childBWire_stereoProfile_of_s31s {ε r₀ : ℝ} {γ : Euc 2 → Euc 3}
    (P : S31SStereoPunctureData ε r₀ γ) :
    Cdx25B2StereoProfileData ε r₀ γ where
  σ := P.σ
  δ_σ := P.δ_σ
  δ_col := P.δ_col
  γ_rad := P.γ_rad
  hδσ_pos := P.hδσ_pos
  hδσ_le := P.hδσ_le
  hδcol_pos := P.hδcol_pos
  hδcol_lt := P.hδcol_lt
  hγrad_cd := P.hγrad_cd
  hγrad_1 := P.hγrad_1
  hγrad_deriv_neg := P.hγrad_deriv_neg
  hγrad_strictAnti := P.hγrad_strictAnti
  hγrad_bounds := P.hγrad_bounds
  hγrad_ext_bounds := P.hγrad_ext_bounds
  hσ_cd := P.hσ_cd
  hσ_sphere := P.hσ_sphere
  hσ_imm := P.hσ_imm
  hσ_inj := P.hσ_inj
  hσ_collar := P.hσ_collar
  hσ_range := P.hσ_range
  c_s := P.c_s
  R_s := P.R_s
  δ_s := P.δ_s
  φ_s := P.φ_s
  hR_pos := P.hR_pos
  hδ_pos := P.hδ_pos
  hBall_half := P.hBall_half
  hBalls_disj := P.hBalls_disj
  hφ_cd := P.hφ_cd
  hφ_bij := P.hφ_bij
  hφ_inj := P.hφ_inj
  hφ_image := P.hφ_image
  hφ_image_open := P.hφ_image_open
  hφ_le1 := P.hφ_le1
  hCap_eq := P.hCap_eq
  hCap_mem_iff := P.hCap_mem_iff

/-- **Unconditional 2D Stereographic Profile Piece (`Cdx25B2StereoProfilePiece`)**. -/
theorem childBWire_stereoProfilePiece_uncond : Cdx25B2StereoProfilePiece := by
  intro ε r₀ hε0 hε1 hr₀0 hr₀1 γ hγcd hγS hγ0 hγneck hγinj hγimm
  obtain ⟨P⟩ := s31s_exists_sphere_stereo_puncture hε0 hε1 hr₀0 hr₀1
    hγcd hγS hγ0 hγneck hγinj hγimm
  exact ⟨childBWire_stereoProfile_of_s31s P⟩

/-- **Unconditional Closure of Frontier #3 `Sub2.5` Slot 4 (`ChildB`) Piece 1
(`S31CSub25DualSpherePieceV2`)**! -/
theorem childBWire_dualSpherePieceV2_uncond : S31CSub25DualSpherePieceV2 :=
  cdx25B2_dualSpherePieceV2_of_profile childBWire_stereoProfilePiece_uncond

section WideBodyApplications

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- Unconditional punctured dual sphere V2 on any concrete wide body `B`. -/
theorem childBWire_wide_dualSphereV2_uncond
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (k : Qv.Q.S.κ) :
    Nonempty (S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k) :=
  cdx25B_wide_dualSphereV2_on_body childBWire_dualSpherePieceV2_uncond B hFull probe hClear k

/-- Unconditional sphere-to-vertical-base-exit annulus `A` on any concrete wide body `(B, x, j)`
(eliminating the `Sph` hypothesis of `cdx25B_wide_vertical_base_exit`). -/
theorem childBWire_wide_vertical_base_exit_uncond
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    (z : BoundaryS1) {T : ℝ} (hT : 0 < T) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    ∃ (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) t.1)
      (a_exit : Euc 2) (δ_out R_out : ℝ) (A : Cdx25B2RegularAnnulus M),
      0 < δ_out ∧ 1 < R_out ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph'.b_punc.map q) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.B.base t.1).F (S1.ρ t.1)
            (euc2ProdToEuc4 (a_exit + δ_out • q.1.2.1, R_out • q.1.1.1))) ∧
      Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) := by
  intro t
  obtain ⟨Sph⟩ := childBWire_wide_dualSphereV2_uncond B hFull probe hClear t.1
  obtain ⟨Sph', a_exit, δ_out, R_out, A, _, _, hδ, hR, hIn, hOut, hCar, hEx, hSph, hSmall⟩ :=
    cdx25B_wide_vertical_base_exit B hFull probe hClear x j Sph z hT
  exact ⟨Sph', a_exit, δ_out, R_out, A, hδ, hR, hIn, hOut, hCar, hEx, hSph, hSmall⟩

end WideBodyApplications

section ReservedPositiveBody

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv} {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

/-- On ONE SAME concrete positive-genus reserved wide body `D` carrying a specified puncture `p`,
simultaneously produces:
- the ChildA `Sub25SealOutCorBodyCert` & reserved interior corridor,
- the full punctured dual sphere V2 `Sph'` on `D.B`,
- the full regular sphere-to-vertical-base-exit annulus `A` starting at `Sph'.b_punc` and ending at
  the exact native vertical base collar `(S1.B.base t.1).F (S1.ρ t.1) (a_exit + δ_out • w, R_out • u)`, AND
- the full regular meridian departure annulus `E` ending at `((D.Body.branch p.1).bB i).map`. -/
theorem childBWire_reserved_positive_punctured_sphere_and_vertical_exit
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (p : S2BPuncIdx Sel)
    (lam a : Qv.Q.S.κ → ℝ) (hlam : ∀ m, 0 < lam m) (ha : ∀ m, a m < 1)
    (z : BoundaryS1) {T : ℝ} (hT : 0 < T) :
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
          (let t := s2bParBranchTorusIdx (Sel'.partner p.1 ((D.B.branch p.1).puncEquiv (D.f p.1 i))).1
           ∃ (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (D.B.branch y).bodyEnv) t.1)
             (a_exit : Euc 2) (δ_out R_out : ℝ) (A : Cdx25B2RegularAnnulus M),
             0 < δ_out ∧ 1 < R_out ∧
             (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph'.b_punc.map q) ∧
             (∀ q : attachingRegion,
               A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1, q.1.2.1)) =
                 (S1.B.base t.1).F (S1.ρ t.1)
                   (euc2ProdToEuc4 (a_exit + δ_out • q.1.2.1, R_out • q.1.1.1))) ∧
             Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B p.1) ∧
             Disjoint (A.F '' cdx25B_annulus)
               (stage3WhitneyObstacle P Qv.Q.S.F' ∪
                 ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
             Disjoint (A.F '' cdx25B_annulus)
               (Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
             HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus)) ∧
          ∃ (d : ℝ) (E : Cdx25B2RegularAnnulus M),
            0 < d ∧ d ≤ 1/16 ∧
            (∀ q : attachingRegion,
              E.F (handleToEuc4 q.1) =
                cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D p.1 i)
                  (D.GN.glued (cdx25p1_selectedPunc D p.1 i)).sgnV1
                    (cdxUltra25_wideExitRawFramed d (1, q))) ∧
            (∀ q : attachingRegion,
              E.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1, q.1.2.1)) =
                ((D.Body.branch p.1).bB i).map q) ∧
            Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs D.B p.1) ∧
            Disjoint (E.F '' cdx25B_annulus)
              (stage3WhitneyObstacle P Qv.Q.S.F' ∪
                ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
            HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E.F '' cdx25B_annulus) := by
  obtain ⟨δ, lo, hi, hBand, G', hr, hc, hm, D, i, hi_eq, hg, hCert, hCorr, _, hExit⟩ :=
    cdx25B_reserved_positive_sphere_and_exit hFull probe hClear hCaseA p lam a hlam ha
  refine ⟨δ, lo, hi, hBand, G', hr, hc, hm, D, i, hi_eq, hg, hCert, hCorr, ?_, hExit⟩
  exact childBWire_wide_vertical_base_exit_uncond D.B hFull probe hClear.1 p.1 (D.f p.1 i) z hT

end ReservedPositiveBody

end ChildBWireCloseDualSphereV2

#print axioms childBWire_stereoProfilePiece_uncond
#print axioms childBWire_dualSpherePieceV2_uncond
#print axioms childBWire_wide_dualSphereV2_uncond
#print axioms childBWire_wide_vertical_base_exit_uncond
#print axioms childBWire_reserved_positive_punctured_sphere_and_vertical_exit

end Poincare4DModern.Core
