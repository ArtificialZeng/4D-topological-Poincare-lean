import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_34_DualSphereClosure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_84_FullBaseExitFace4D
import Poincare4DModern.Core.GPTLead29MixedHitPuncture4D

/-! Actual paired sphere and actual regular base and shell
departures at the same physical mixed crossing on a fixed selected
wide body. The former profile assumption is discharged by the
compiled S31S master stereo construction. The full native face is
arbitrarily close to the literal Stage-1 seam. -/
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

theorem cdx25B_mixed_hit_actual_radial_endpoints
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
    {T : ℝ} (hT : 0 < T) :
    ∃ (i : Fin (D.Body.branch x).genus) (hu : u ∈ Sel.P x),
      cdx25p1_selectedPunc D x i = ⟨x,u,hu⟩ ∧
      Sel.partner x ⟨u,hu⟩ = (y,v) ∧ v ∉ Sel.P y ∧
      0 < (D.B.branch x).g ∧
      let j := D.f x i
      let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
      let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
      ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
        (⋃ w, (D.B.branch w).bodyEnv) t.1)
        (a_exit : Euc 2) (δ_out R_out : ℝ) (A : Cdx25B2RegularAnnulus M) (U_nat : Set Euc4) (d : ℝ) (E : Cdx25B2RegularAnnulus M),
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
        (∀ w : Euc 2, ‖w‖ ≤ 1 →
          a_exit+δ_out • w ∈ Metric.ball ((S1.C t.1).u t.2.1+(S1.δ t.1).1 t.2.1 • z.1) T) ∧
        0 < δ_out ∧ 1 < R_out ∧ R_out < 1+Sph.ε_punc ∧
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
        Cdx25BWideExitReady D.B x j Sph d ∧
        E.F = cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D x i)
            (D.GN.glued (cdx25p1_selectedPunc D x i)).sgnV1 ∘ cdxUltra25_meridianExitAnnulusModel d ∧
        (∀ q : attachingRegion, E.F (handleToEuc4 q.1) =
          cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D x i)
            (D.GN.glued (cdx25p1_selectedPunc D x i)).sgnV1
              (cdxUltra25_wideExitRawFramed d (1,q))) ∧
        (∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
          ((D.Body.branch x).bB i).map q) ∧
        Disjoint (E.F '' cdx25B_openAnnulus) (⋃ w, (D.Body.branch w).bodyEnv) ∧
        Disjoint (E.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) := by
  obtain ⟨i,hu,hi,hpartner,hoff,_⟩ := gpt29_mixed_hit_on_fixed_body D hCase hx hy hit
  let j := D.f x i
  let t := s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv j)).1
  let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  have hg : 0 < (D.B.branch x).g := Nat.zero_lt_of_lt j.2
  obtain ⟨Sph⟩ := cdx25B_wide_dualSphereV2_on_body
    cdx25B2_dualSpherePieceV2 D.B hFull probe hClear t.1
  obtain ⟨Sph',a,δ,R,A,U_nat,hU,hUsub,hUcd,hUbij,hUinj,hOpen,hClosed,hDist,_,_,hδ,hR,hRhi,
    hIn,hOut,hCar,hExact,hSphere,hSmall⟩ :=
    cdx25B_wide_native_radial_exit D.B hFull probe hClear x j Sph z (half_pos hT)
  obtain ⟨δ',A',hδ',_,_,hcl,hop,hI,hO,hFace⟩ :=
    cdx25B_full_base_exit_face_in_ball A ((S1.B.base t.1).F (S1.ρ t.1)) a _ hδ hT hDist hOut
  obtain ⟨d,hExit⟩ := cdx25B_wide_exit_ready_exists D.B x j Sph'
  obtain ⟨hd,hd',hEopen,hEexact,hESphere,hESmall⟩ := hExit
  obtain ⟨hEU,hEsub,hEcd,hEbij,hEinj,hEout,hEin,_,_,_,_⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus D.GN D.B x j hd hd'
  let E : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D x i)
      (D.GN.glued (cdx25p1_selectedPunc D x i)).sgnV1 ∘ cdxUltra25_meridianExitAnnulusModel d
    hU := hEU, hSub := hEsub, hcd := hEcd, hbij := hEbij, hinj := hEinj.mono hEsub }
  have hEnv : (⋃ y, (D.Body.branch y).bodyEnv) = ⋃ y, (D.B.branch y).bodyEnv :=
    congrArg (fun C => ⋃ y, C y) (funext D.hEnv)
  have hBody : (⋃ y, (D.B.branch y).bodyEnv) ⊆ cdxUltra25_directChildCarrierObs D.B x :=
    subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))
  refine ⟨i,hu,hi,hpartner,hoff,hg,Sph',a,δ',R,A',U_nat,d,E,hU,hUsub,hUcd,hUbij,hUinj,
    hop.trans hOpen,hcl.trans hClosed,hDist.trans (by linarith),hFace,hδ',hR,hRhi,
    fun q => (hI q).trans (hIn q),hO,(hCar.mono_right hBody).mono_left hcl,hCar.mono_left hcl,
    hExact.mono_left hcl,hSphere.mono_left hcl,hSmall.mono hcl,⟨hd,hd',hEopen,hEexact,hESphere,hESmall⟩,
    rfl,hEin,fun q => (hEout q).trans (congrArg (fun b => b.map q) (D.hSelected x i).2.1).symm,?_,hESphere⟩
  rw [hEnv]
  exact hEopen.mono_right hBody

#print axioms cdx25B_mixed_hit_actual_radial_endpoints
end Poincare4DModern.Core
