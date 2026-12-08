import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_51_ActualSpheresAndBaseExitsOffChildA4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_03_CloseV15Slot3_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_38_SelectedCoreEntryAssembly4D

/-! A positive-genus selected wide witness over the original legal
input and its specified actual puncture. The full path-specific
ChildA and actual longitude cap family are constructed, together with
the actual V2 sphere and both regular meridian endpoints on that
identical body. Only the middle incoming connector is still absent.
This theorem does not supply the origin of the input puncture. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv} {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

theorem cdx25p1_positive_actual_childA_and_meridian_endpoints
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1/4)
    (hεA : ∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (p : S2BPuncIdx Sel) :
    ∃ (D : CdxUltra25SelectedWideBodyData Sel) (j : Fin (D.Body.branch p.1).genus)
      (CA : Extra05ESub25ChildAData D.Body),
      cdx25p1_selectedPunc D p.1 j = p ∧
      0 < (D.B.branch p.1).g ∧
      Nonempty (Cdx25p1ChildAPathSpec D.Body) ∧
      Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
      (∀ x (l : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA l)) ∧
      let i : Cdx25p1SelectedBodyPuncIdx D := ⟨p.1,j⟩
      let t := cdx25p1_selectedPartnerTorus D i
      ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
          (⋃ y, (D.B.branch y).bodyEnv) t.1)
        (a : Euc 2) (δ R d : ℝ) (A : Cdx25B2RegularAnnulus M),
        0 < δ ∧ 1 < R ∧
        (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
        (∀ q : attachingRegion,
          A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
            (S1.B.base t.1).F (S1.ρ t.1)
              (euc2ProdToEuc4 (a+δ • q.1.2.1,R • q.1.1.1))) ∧
        Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B p.1) ∧
        Disjoint (A.F '' cdx25B_annulus)
          (stage3WhitneyObstacle P Qv.Q.S.F' ∪
            ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
        Disjoint (A.F '' cdx25B_annulus)
          (Sph.D_sph.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) ∧
        HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) ∧
        Cdx25BWideExitReady D.B p.1 (D.f p.1 j) Sph d ∧
        Disjoint (cdx25p1_nativeExit D i d '' cdx25B_annulus)
          (cdx25p1_actualChildAFullUnion D CA) ∧
        Disjoint (cdx25p1_nativeExit D i d '' cdx25B_annulus)
          (A.F '' cdx25B_annulus) := by
  obtain ⟨D,⟨S⟩,⟨CA⟩⟩ := childALead_03_exists_selectedWide_caseA_body_and_childA
    Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel hCaseA
  obtain ⟨j,hj⟩ := cdx25p1_selectedWide_realizes_puncture D p
  let i : Cdx25p1SelectedBodyPuncIdx D := ⟨p.1,j⟩
  let z : BoundaryS1 := ⟨torusBaseE0,mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  obtain ⟨Sph,a,δ,R,A,d,hData,_,_⟩ :=
    cdx25p1_actual_spheres_base_and_Aprotected_departures D CA hFull probe hClear.1
      (fun _ => z) (fun _ => 1) (fun _ => one_pos)
  have h := hData i
  rcases h with ⟨hδ,hR,hIn,hOut,hCar,hExact,hSphere,hSize,_,hReady,hCA,hAB⟩
  refine ⟨D,j,CA,hj,Nat.zero_lt_of_lt (D.f p.1 j).2,
    ⟨cdx25p1_pathSpec_of_specV3 S⟩,cdx25p1_selectedWide_OutCor_cert D,
    fun x l => cdx25p1_selected_childA_coreEntry D CA x l,?_⟩
  exact ⟨Sph i,a i,δ i,R i,d i,A i,hδ,hR,hIn,hOut,hCar,hExact,hSphere,hSize,hReady,hCA,hAB⟩

#print axioms cdx25p1_positive_actual_childA_and_meridian_endpoints
end Poincare4DModern.Core
