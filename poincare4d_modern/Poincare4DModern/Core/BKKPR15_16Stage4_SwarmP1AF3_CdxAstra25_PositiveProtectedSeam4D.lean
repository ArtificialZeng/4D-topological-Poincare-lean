import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ActualInput4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SameBodyGeometry4D

/-! A positive handle and meridian seam annuli protecting one literal longitude
family, chosen once on the returned body. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private cdx25p1_cap_cast cdx25p1_cap_cast_facts cdx25p1_cap_cast_good from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_30_SelectedWideDirectCapAssembly4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- The protected cap and the cap providing the longitude entry have the
same framing on all of the standard handle, including each normal fiber. -/
theorem cdxAstra25_positive_protected_meridian_seams
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1/4)
    (hεA : ∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (G : Cdx25p1CorridorGenericFamily sep) (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (a : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (ha : a.2.1.isRight = false) :
    ∃ (H : Cdx25p1CorridorGenericFamily sep) (S : Extra05EPunctureSelection H)
      (p : S2BPuncIdx S) (D : CdxUltra25SelectedWideBodyData S)
      (j : Fin (D.Body.branch p.1).genus) (CA : Extra05ESub25ChildAData D.Body),
      cdx25p1_selectedPunc D p.1 j = p ∧ 0 < (D.B.branch p.1).g ∧
      (∀ q : S2BPuncIdx S, (S.partner q.1 q.2).1.2.1.isRight = false) ∧
      Nonempty (Cdx25p1ChildAPathSpec D.Body) ∧
      ∀ i : Cdx25p1SelectedBodyPuncIdx D,
        let x := i.1
        let C := cdx25p1_cap_cast (D.hSelected x i.2).1 (CA.CA x i.2)
        let t := cdx25p1_selectedPartnerTorus D i
        let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
        let a₀ := (S1.C t.1).u t.2.1+(S1.δ t.1).1 t.2.1 • z.1
        C.disc.framing = (CA.CA x i.2).disc.framing ∧
        C.disc.doublePoints.Finite ∧ CdxUltra25TopCapGood (sep := sep) C ∧
        Disjoint (C.disc.framing '' {q : StandardHandle | q.1.1 ∈ OpenD2})
          (cdxUltra25_directChildCarrierObs D.B x) ∧
        ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (D.B.branch y).bodyEnv) t.1)
          (A J E : Cdx25B2RegularAnnulus M) (r₁ ν d : ℝ),
          1 < r₁ ∧ 0 < ν ∧
          (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
          (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
            J.F (handleToEuc4 q.1)) ∧
          (∀ q : attachingRegion, J.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
            (S1.B.base t.1).F (S1.ρ t.1) (euc2ProdToEuc4 (a₀+ν • q.1.2.1,r₁ • q.1.1.1))) ∧
          (∀ w ∈ J.F '' cdx25B_annulus, ∃ v : Euc4,
            (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false v) = w) ∧
          Disjoint (A.F '' cdx25B_openAnnulus) (J.F '' cdx25B_annulus) ∧
          Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs D.B x) ∧
          Disjoint (A.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
            ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
          Disjoint (A.F '' cdx25B_annulus)
            (Sph.D_sph.disc.framing '' {q : StandardHandle | q.1.1 ∈ OpenD2}) ∧
          HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) ∧
          Disjoint (J.F '' cdx25B_annulus) (cdx25B2_seamFixedObs D.B t.1 Sph ∪
            S1.B.swarmRetainedBase S1.ρ t.1) ∧
          HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (J.F '' cdx25B_annulus) ∧
          Cdx25BWideExitReady D.B x (D.f x i.2) Sph d ∧ E.F = cdx25p1_nativeExit D i d ∧
          (∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
            ((D.Body.branch x).bB i.2).map q) ∧
          Disjoint (E.F '' cdx25B_annulus)
            (cdx25p1_actualChildAFullUnion D CA ∪ A.F '' cdx25B_annulus ∪ J.F '' cdx25B_annulus) := by
  obtain ⟨H,S,p,D,j,hj,hg,hCase,_,⟨Spec⟩,_⟩ :=
    cdxAstra25_positive_longitudes_on_selected_A hFull probe hε hεA hClear G Sel hCaseA a ha
  obtain ⟨CA⟩ := cdx25p1_childA_of_pathSpec Qv hLift hFull outCaps probe hε hεA S1 hClear.1.1 sep H D.Body Spec
  refine ⟨H,S,p,D,j,CA,hj,hg,hCase,⟨Spec⟩,?_⟩
  intro i x C t z a₀
  have hf := cdx25p1_cap_cast_facts (D.hSelected x i.2).1 (CA.CA x i.2)
  have hGood := cdx25p1_cap_cast_good (D.hSelected x i.2).1 (CA.CA x i.2)
    (cdx25p1_literal_childA_good CA x i.2)
  refine ⟨hf.2,hf.1.symm ▸ CA.hFin x i.2,hGood,?_,?_⟩
  · rw [show C.disc.framing = (CA.CA x i.2).disc.framing from hf.2]
    unfold cdxUltra25_directChildCarrierObs
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (disjoint_iUnion_right.mpr fun y => ?_) (disjoint_iUnion_right.mpr (CA.hOpen_disj_stage1 x i.2)))
      ((CA.hOpen_disj_ext x i.2).mono_right (cdx25p1_localFillGrope_sub_ext x.1)))
      ((CA.hOpen_disj_ext x i.2).mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 x.1))) ?_
    · rw [← D.hEnv y]
      exact CA.hOpen_disj_body x i.2 y
    · exact disjoint_iUnion_right.mpr fun l =>
        (CA.hOpen_disj_ext x i.2).mono_right (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 l.2.symm)
  obtain ⟨Sph,A,J,r₁,ν,hr,hν,hIn,hMatch,hOut,hTorus,hSep,hCar,hEx,hSp,hAS,hJ,hJS⟩ :=
    cdxAstra25_actual_sphere_to_torus_seam D.B hFull probe hClear.1 i.1 (D.f i.1 i.2)
  let seam := cdx25p1_meridianSeam D (cdx25p1_selectedPunc D i.1 i.2)
  let Z := cdx25p1_actualChildAFullUnion D CA ∪ A.F '' cdx25B_annulus ∪ J.F '' cdx25B_annulus
  obtain ⟨hZA,hCA⟩ := cdx25p1_actualChildAFull_closed_clear_meridianSeams D CA
  have hZA' : IsClosed Z :=
    (hZA.union (cdx25B_regular_annulus_compact A).isClosed).union (cdx25B_regular_annulus_compact J).isClosed
  have hsA : Disjoint seam (A.F '' cdx25B_annulus) := by
    dsimp only [seam]
    rw [cdx25p1_meridianSeam_eq_literal_bB,(D.hSelected i.1 i.2).2.1]
    exact hCar.symm.mono_left (cdx25B_wide_seam_in_body D.B i.1 (D.f i.1 i.2))
  have hsBody : seam ⊆ ⋃ y, (D.B.branch y).bodyEnv := by
    have hb := cdx25p1_meridianSeam_subset_body D i
    rw [D.hEnv] at hb
    exact fun w hw => mem_iUnion.mpr ⟨i.1,hb hw⟩
  have hsFixed : seam ⊆ cdx25B2_seamFixedObs D.B t.1 Sph := by
    intro w hw
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hsBody hw)))))))
  have hsJ : Disjoint seam (J.F '' cdx25B_annulus) := hJ.symm.mono_left (hsFixed.trans subset_union_left)
  have hsZ : seam ⊆ Zᶜ := fun _ hw => disjoint_left.mp (((hCA i).union_right hsA).union_right hsJ) hw
  obtain ⟨d,_,hReady,hExit⟩ := cdx25p1_sphereReady_exit_in_room D i Sph Zᶜ hZA'.isOpen_compl hsZ (b := 1) one_pos
  have hReady' := hReady
  obtain ⟨hd,hd',_,_,_,_⟩ := hReady'
  obtain ⟨hU,hSub,hcd,hbij,hinj,hOutE,_,_,_,_,_⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus D.GN D.B i.1 (D.f i.1 i.2) hd hd'
  let E : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := cdx25p1_nativeExit D i d
    hU := hU, hSub := hSub, hcd := hcd, hbij := hbij, hinj := hinj.mono hSub }
  exact ⟨Sph,A,J,E,r₁,ν,d,hr,hν,hIn,hMatch,hOut,hTorus,hSep,hCar,hEx,hSp,hAS,hJ,hJS,
    hReady,rfl,fun q => (hOutE q).trans (congrArg (fun b => b.map q) (D.hSelected i.1 i.2).2.1).symm,
    disjoint_left.mpr (fun _ hw => hExit hw)⟩

#print axioms cdxAstra25_positive_protected_meridian_seams
end Poincare4DModern.Core
