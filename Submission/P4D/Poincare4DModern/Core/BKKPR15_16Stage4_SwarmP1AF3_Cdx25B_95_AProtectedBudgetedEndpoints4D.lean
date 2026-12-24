import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_94_FixedMixedSeamAndDescent4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_51_ActualSpheresAndBaseExitsOffChildA4D
import Submission.P4D.Poincare4DModern.Core.GPTLead29MixedHitPuncture4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Fix the already constructed ChildA and its literal body, then
take the new budgeted base endpoint and shorten the native shell
departure away from BOTH the full ChildA family and the chosen
base annulus. Sph and both regular ends are on precisely that D. -/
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

theorem cdx25B_budgeted_seam_ready_clear_body
    (D : CdxUltra25SelectedWideBodyData Sel) (i : Cdx25p1SelectedBodyPuncIdx D)
    {C : ℝ} {Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      (⋃ y, (D.B.branch y).bodyEnv) (cdx25p1_selectedPartnerTorus D i).1}
    {A : Cdx25B2RegularAnnulus M}
    (h : Cdx25BActualBudgetedSeamReady D.B i.1 (D.f i.1 i.2) C Sph A) :
    Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B i.1) := by
  rcases h with ⟨U,Room,d_box,Wtr,Ttr,Est,src,a_exit,δ,R,hU,hUsub,hUcd,hUbij,hUinj,hRoom,hRoomSub,
    hRoomSmall,hd_box,hBoxSub,hBoxRoom,hBoxClear,hW,hWsub,hTcd,hTbij,hTinj,hCompat,hsrc,hsrc_box,
    hδout,hRout,hRbox,hRε,hRsrc,hFace,hFullFaceBox,hAin,hAout,hAabove,hAclosed,hAroom,hAcar,
    hAexact,hAsphere,hAsmall⟩
  exact hAcar

theorem cdx25B_Aprotected_budgeted_endpoints_at
    (D : CdxUltra25SelectedWideBodyData Sel)
    (CA : Extra05ESub25ChildAData D.Body)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (i : Cdx25p1SelectedBodyPuncIdx D) {C : ℝ} (hC : 0 < C) :
    ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
        (⋃ y, (D.B.branch y).bodyEnv) (cdx25p1_selectedPartnerTorus D i).1)
      (A : Cdx25B2RegularAnnulus M) (d : ℝ) (E : Cdx25B2RegularAnnulus M),
      Cdx25BActualBudgetedSeamReady D.B i.1 (D.f i.1 i.2) C Sph A ∧
      Cdx25BWideExitReady D.B i.1 (D.f i.1 i.2) Sph d ∧
      E.F = cdx25p1_nativeExit D i d ∧
      (∀ q : attachingRegion, E.F (handleToEuc4 q.1) =
        cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D i.1 i.2)
          (D.GN.glued (cdx25p1_selectedPunc D i.1 i.2)).sgnV1
            (cdxUltra25_wideExitRawFramed d (1,q))) ∧
      (∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        ((D.Body.branch i.1).bB i.2).map q) ∧
      Disjoint (E.F '' cdx25B_annulus) (cdx25p1_actualChildAFullUnion D CA) ∧
      Disjoint (E.F '' cdx25B_annulus) (A.F '' cdx25B_annulus) := by
  obtain ⟨Sph,A,hReadyA⟩ := cdx25B_actual_budgeted_seam_ready D.B hFull probe hClear
    i.1 (D.f i.1 i.2) hC
  have hAcar := cdx25B_budgeted_seam_ready_clear_body D i hReadyA
  let Z := cdx25p1_actualChildAFullUnion D CA
  let ZB := A.F '' cdx25B_annulus
  obtain ⟨hZ,hZAvoid⟩ := cdx25p1_actualChildAFull_closed_clear_meridianSeams D CA
  have hZB : IsClosed ZB := (cdx25B_regular_annulus_compact A).isClosed
  have hAvoidB : Disjoint (cdx25p1_meridianSeam D (cdx25p1_selectedPunc D i.1 i.2)) ZB := by
    rw [cdx25p1_meridianSeam_eq_literal_bB,(D.hSelected i.1 i.2).2.1]
    exact hAcar.symm.mono_left (cdx25B_wide_seam_in_body D.B i.1 (D.f i.1 i.2))
  have hRoom : cdx25p1_meridianSeam D (cdx25p1_selectedPunc D i.1 i.2) ⊆ (Z ∪ ZB)ᶜ := by
    intro w hw hbad
    exact hbad.elim (Set.disjoint_left.mp (hZAvoid i) hw) (Set.disjoint_left.mp hAvoidB hw)
  obtain ⟨d,_,hRd,hSub⟩ := cdx25p1_sphereReady_exit_in_room D i Sph (Z ∪ ZB)ᶜ
    (hZ.union hZB).isOpen_compl hRoom (b := 1) one_pos
  have hRd' := hRd
  obtain ⟨hd,hd',_,_,_,_⟩ := hRd'
  obtain ⟨hEU,hEsub,hEcd,hEbij,hEinj,hOut,hIn,_,_,_,_⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus D.GN D.B i.1 (D.f i.1 i.2) hd hd'
  let E : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := cdx25p1_nativeExit D i d
    hU := hEU, hSub := hEsub, hcd := hEcd, hbij := hEbij, hinj := hEinj.mono hEsub }
  refine ⟨Sph,A,d,E,hReadyA,hRd,rfl,hIn,fun q =>
    (hOut q).trans (congrArg (fun b => b.map q) (D.hSelected i.1 i.2).2.1).symm,?_,?_⟩
  · exact Set.disjoint_left.mpr fun _ hw hA => hSub hw (Or.inl hA)
  · exact Set.disjoint_left.mpr fun _ hw hB => hSub hw (Or.inr hB)

#print axioms cdx25B_budgeted_seam_ready_clear_body
#print axioms cdx25B_Aprotected_budgeted_endpoints_at
end Poincare4DModern.Core
