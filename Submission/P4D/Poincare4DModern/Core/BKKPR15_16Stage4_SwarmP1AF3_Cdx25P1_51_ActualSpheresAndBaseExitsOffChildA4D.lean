import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_50_SphereReadyExitsOffActualChildA4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_34_DualSphereClosure4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_67_WideVerticalBaseExit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual V2 sphere caps and base-side framed exits for every original
puncture on one fixed body, with simultaneous sphere-ready shell-side
departures preserving the actual ChildA family. The middle connector
is not included. -/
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

def cdx25p1_selectedPartnerTorus
    (D : CdxUltra25SelectedWideBodyData Sel) (i : Cdx25p1SelectedBodyPuncIdx D) :
    SwarmV5.SwarmStage1ParPunctureIdx S1 :=
  s2bParBranchTorusIdx (Sel.partner i.1 ((D.B.branch i.1).puncEquiv (D.f i.1 i.2))).1

/-- The actual base-side endpoint data on the selected B. In
particular the sphere has filled pairings, with no auxiliary factory. -/
theorem cdx25p1_actual_sphere_base_exit_at
    (D : CdxUltra25SelectedWideBodyData Sel)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (i : Cdx25p1SelectedBodyPuncIdx D) (z : BoundaryS1) :
    let t := cdx25p1_selectedPartnerTorus D i
    ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      (⋃ y, (D.B.branch y).bodyEnv) t.1)
      (a : Euc 2) (δ R : ℝ) (A : Cdx25B2RegularAnnulus M),
      0 < δ ∧ 1 < R ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
          (S1.B.base t.1).F (S1.ρ t.1)
            (euc2ProdToEuc4 (a+δ • q.1.2.1,R • q.1.1.1))) ∧
      Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B i.1) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) := by
  intro t
  obtain ⟨Sph⟩ := cdx25B_wide_dualSphereV2_on_body cdx25B2_dualSpherePieceV2
    D.B hFull probe hClear t.1
  obtain ⟨Sph',a,δ,R,A,_,_,hδ,hR,hIn,hOut,hCar,hExact,hSphere,hSize⟩ :=
    cdx25B_wide_vertical_base_exit D.B hFull probe hClear i.1 (D.f i.1 i.2)
      Sph z (T := 1) one_pos
  exact ⟨Sph',a,δ,R,A,hδ,hR,hIn,hOut,hCar,hExact,hSphere,hSize⟩

/-- Same-body actual sphere and base annulus for every puncture, with
native sphere-ready shell annuli off the full literal ChildA family.
The incoming connector must still be constructed between these
two sides; this does not require or replace a new selected body. -/
theorem cdx25p1_actual_spheres_base_and_Aprotected_departures
    (D : CdxUltra25SelectedWideBodyData Sel)
    (CA : Extra05ESub25ChildAData D.Body)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (z : Cdx25p1SelectedBodyPuncIdx D → BoundaryS1)
    (b : Cdx25p1SelectedBodyPuncIdx D → ℝ) (hb : ∀ i, 0 < b i) :
    ∃ (Sph : ∀ i : Cdx25p1SelectedBodyPuncIdx D, S31CSub25PuncturedDualSphereV2
        Qv hLift S1 sep (⋃ y, (D.B.branch y).bodyEnv) (cdx25p1_selectedPartnerTorus D i).1)
      (a : Cdx25p1SelectedBodyPuncIdx D → Euc 2)
      (δ R : Cdx25p1SelectedBodyPuncIdx D → ℝ)
      (A : Cdx25p1SelectedBodyPuncIdx D → Cdx25B2RegularAnnulus M)
      (d : Cdx25p1SelectedBodyPuncIdx D → ℝ),
      (∀ i, let t := cdx25p1_selectedPartnerTorus D i
        0 < δ i ∧ 1 < R i ∧
        (∀ q : attachingRegion, (A i).F (handleToEuc4 q.1) = (Sph i).b_punc.map q) ∧
        (∀ q : attachingRegion,
          (A i).F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
            (S1.B.base t.1).F (S1.ρ t.1)
              (euc2ProdToEuc4 (a i+δ i • q.1.2.1,R i • q.1.1.1))) ∧
        Disjoint ((A i).F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B i.1) ∧
        Disjoint ((A i).F '' cdx25B_annulus)
          (stage3WhitneyObstacle P Qv.Q.S.F' ∪
            ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
        Disjoint ((A i).F '' cdx25B_annulus)
          ((Sph i).D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
        HasControlDiameter r (cdx25B_directIncomingRadius η_fill) ((A i).F '' cdx25B_annulus) ∧
        d i ≤ b i ∧
        Cdx25BWideExitReady D.B i.1 (D.f i.1 i.2) (Sph i) (d i) ∧
        Disjoint (cdx25p1_nativeExit D i (d i) '' cdx25B_annulus)
          (cdx25p1_actualChildAFullUnion D CA) ∧
        Disjoint (cdx25p1_nativeExit D i (d i) '' cdx25B_annulus)
          ((A i).F '' cdx25B_annulus)) ∧
      LocallyFinite (fun i => cdx25p1_nativeExit D i (d i) '' cdx25B_annulus) ∧
      Pairwise (fun i j => Disjoint (cdx25p1_nativeExit D i (d i) '' cdx25B_annulus)
        (cdx25p1_nativeExit D j (d j) '' cdx25B_annulus)) := by
  choose Sph a δ R A hδ hR hIn hOut hCar hExact hSphere hSize using
    fun i : Cdx25p1SelectedBodyPuncIdx D =>
      cdx25p1_actual_sphere_base_exit_at D hFull probe hClear i (z i)
  let Z := cdx25p1_actualChildAFullUnion D CA
  let ZB (i : Cdx25p1SelectedBodyPuncIdx D) := (A i).F '' cdx25B_annulus
  have hBcl (i : Cdx25p1SelectedBodyPuncIdx D) : IsClosed (ZB i) :=
    (cdx25B_regular_annulus_compact (A i)).isClosed
  have hBavoid (i : Cdx25p1SelectedBodyPuncIdx D) :
      Disjoint (cdx25p1_meridianSeam D (cdx25p1_selectedPunc D i.1 i.2)) (ZB i) := by
    rw [cdx25p1_meridianSeam_eq_literal_bB,(D.hSelected i.1 i.2).2.1]
    exact (hCar i).symm.mono_left (cdx25B_wide_seam_in_body D.B i.1 (D.f i.1 i.2))
  obtain ⟨hZ,hZavoid⟩ := cdx25p1_actualChildAFull_closed_clear_meridianSeams D CA
  obtain ⟨U,hU,hSeam,hLF,hPW⟩ := cdx25p1_exists_simultaneous_meridian_rooms D
  let f := cdx25p1_selectedPuncEquiv D
  have hRoom (i : Cdx25p1SelectedBodyPuncIdx D) :
      cdx25p1_meridianSeam D (cdx25p1_selectedPunc D i.1 i.2) ⊆ U (f i) ∩ (Z ∪ ZB i)ᶜ := by
    intro w hw
    exact ⟨hSeam (f i) hw,fun h => h.elim
      (Set.disjoint_left.mp (hZavoid i) hw) (Set.disjoint_left.mp (hBavoid i) hw)⟩
  choose d hd hReady hSub using fun i : Cdx25p1SelectedBodyPuncIdx D =>
    cdx25p1_sphereReady_exit_in_room D i (Sph i) (U (f i) ∩ (Z ∪ ZB i)ᶜ)
      ((hU (f i)).inter (hZ.union (hBcl i)).isOpen_compl) (hRoom i) (hb i)
  refine ⟨Sph,a,δ,R,A,d,fun i => ⟨hδ i,hR i,hIn i,hOut i,hCar i,hExact i,hSphere i,hSize i,
    hd i,hReady i,?_,?_⟩,
    (hLF.comp_injective f.injective).subset (fun i => (hSub i).trans inter_subset_left),
    fun i j hij => (hPW (fun hf => hij (f.injective hf))).mono
      ((hSub i).trans inter_subset_left) ((hSub j).trans inter_subset_left)⟩
  · exact Set.disjoint_left.mpr fun _ hw hA => (hSub i hw).2 (Or.inl hA)
  · exact Set.disjoint_left.mpr fun _ hw hB => (hSub i hw).2 (Or.inr hB)

#print axioms cdx25p1_selectedPartnerTorus
#print axioms cdx25p1_actual_sphere_base_exit_at
#print axioms cdx25p1_actual_spheres_base_and_Aprotected_departures
end Poincare4DModern.Core
