import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_87_BudgetedCarrierBaseAnnulus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_70_NativeTurnChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Propagate the displacement-dependent radius cap to the actual
turn-ready native chart. The same chosen source and sphere are
retained, along with the support and normal preservation needed
for the radial separator. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}


def Cdx25BCarrierBudgetedBaseSegment
    (Z_body : Set M) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k)
    (j : Fin (S1.C k).g) (z : BoundaryS1) (T : ℝ) (W : Set M) (budget : ℝ → ℝ) : Prop :=
    ∃ (H : SmoothEucDiffeo 4) (t R : ℝ) (U : Set Euc4) (F : Euc4 → M),
      0 < t ∧ t < T ∧ 1 < R ∧ R < 1+Sph.ε_punc ∧ R < 1+budget t ∧
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
      (∀ p ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F p) ∘ F) p)) ∧
      Set.InjOn F cdx25B_annulus ∧
      (∀ q : Euc4, euc4SndCLM (H.toEquiv q) = euc4SndCLM q) ∧
      (∀ u v : Euc 2, u ∉ cdx25B_strictBase S1 k →
        H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) ∧
      (∃ d : ℝ, 0 < d ∧ ∀ u v : Euc 2, u ∈ Metric.ball Sph.x_hit.1 d →
        H.toEquiv (euc2ProdToEuc4 (u,v)) = Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v))) ∧
      (∃ d : ℝ, 0 < d ∧ ∀ u v : Euc 2,
        u ∈ Metric.ball ((S1.C k).u j+((S1.δ k).1 j+t) • z.1) d →
        H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 (u.1,0)) =
        (S1.B.base k).F (S1.ρ k)
          (euc2ProdToEuc4 ((S1.C k).u j+((S1.δ k).1 j+t) • z.1,R • u.1))) ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 ((3/2 : ℝ) • u.1,0)) =
        ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv)
          (euc2ProdToEuc4 (Sph.x_hit.1,R • u.1))) ∧
      F '' cdx25B_annulus ⊆ W ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (F '' cdx25B_annulus) ∧
      Disjoint (F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          Z_body ∪
          (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
          (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
            SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      Disjoint (F '' cdx25B_annulus) (cdx25B_carrierLocalAndCollar S1 k) ∧
      Disjoint (F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      ∃ (Ψ : SmoothEucDiffeo 2) (y d w : ℝ),
        0 < d ∧ 0 < w ∧
        Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y]) =
          (S1.C k).u j+((S1.δ k).1 j+t) • z.1 ∧
        Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y]) = Sph.x_hit.1 ∧
        (∀ v : Euc4, F v =
          ((S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) (cdx25B_baseAnnulusCoord Ψ y d R w v)) ∧
        ∃ e_band : ℝ, 0 < e_band ∧ 1 < R-e_band ∧ R+2*e_band < 1+Sph.ε_punc ∧ R+2*e_band < 1+budget t ∧
          ∀ p : Euc 2, |p 0| ≤ 1/4+d → |p 1-y| ≤ d →
            ∀ v : Euc 2, R-e_band ≤ ‖v‖ → ‖v‖ ≤ R+e_band →
              let q := ((S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) (euc2ProdToEuc4 (Ψ.toEquiv p,v))
              Ψ.toEquiv p ∈ cdx25B_strictBase S1 k ∧
              q ∉ (((cdx25B_carrierFixedObs (sep := sep) Z_body k ∪ Wᶜ) ∪ cdx25B_carrierLocalAndCollar S1 k) ∪
                ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
                  SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∧
              q ∉ Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}


set_option maxHeartbeats 2000000 in
theorem cdx25B_carrier_turn_ready_budgeted_native
    (Z_body : Set M) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k)
    (j : Fin (S1.C k).g) (z : BoundaryS1) (T : ℝ) (W : Set M)
    (budget : ℝ → ℝ)
    (h : Cdx25BCarrierBudgetedBaseSegment Z_body k Sph j z T W budget) :
    ∃ Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k,
      Sph'.D_sph.disc.core = Sph.D_sph.disc.core ∧
      discCoreMap4D Sph'.D_sph.disc = discCoreMap4D Sph.D_sph.disc ∧
      Sph'.ε_punc = Sph.ε_punc ∧
      Set.range Sph'.D_sph.disc.framing ⊆ Set.range Sph.D_sph.disc.framing ∧
      ∃ A : Cdx25BTurnReadyChart M, A.CarrierValid Z_body k Sph' j z T W ∧
        A.R+2*A.e_band < 1+budget A.t ∧
        (∀ p : Euc4, euc4SndCLM (A.H.toEquiv p) = euc4SndCLM p) ∧
        (∀ u v : Euc 2, u ∉ cdx25B_strictBase S1 k →
          A.H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) ∧
        cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band ∪ cdx25B_turnArrival Sph' ⊆
          euc2ProdToEuc4 '' (cdx25B_strictBase S1 k ×ˢ
            Metric.closedBall (0 : Euc 2) (1+Sph'.ε_punc)) := by
  obtain ⟨H,t,R,U,F,ht,htT,hR,hR',hRb,hU,hAnn,hcd,hbij,hinj,hHsnd,hHfix,
    ⟨δB,hδB,hGermB⟩,hGermA,hIn,hOut,hFW,hSmall,hDisj,hLocal,hSph,
    ⟨Ψ,y,d,w,hd,hw,ha,hb,hF,⟨e_band,he,hRlo,hRhi,hRhib,hBand⟩⟩⟩ := h
  obtain ⟨Sph',hx,hΦ,hε,hρ,hcore,hmap,hRange,hOpen⟩ :=
    cdx25B_sphere_puncture_in_germ Sph hδB
  have hArrEq (u v : Euc 2) (hu : u ∈ Metric.closedBall Sph'.x_hit.1 Sph'.ρ_punc) :
      H.toEquiv (euc2ProdToEuc4 (u,v)) = Sph'.Φ_str.toEquiv (euc2ProdToEuc4 (u,v)) := by
    rw [hΦ]
    apply hGermB
    rw [← hx]
    exact Metric.closedBall_subset_ball hρ hu
  obtain ⟨V,hV,hVdom,hVcd,hVbij,hVinj⟩ :=
    cdx25B_relative_chart_regular Sph'.toS31CSub25PuncturedDualSphere H hHsnd hHfix
  have hBandSpec (p v : Euc 2) (hp : |p 0| ≤ 1/4+d) (hq : |p 1-y| ≤ d)
      (hv₁ : R-e_band ≤ ‖v‖) (hv₂ : ‖v‖ ≤ R+e_band) := hBand p hp hq v hv₁ hv₂
  have hBandDom : cdx25B_turnBand Ψ y d R e_band ⊆ V := by
    rintro _ ⟨⟨u,v⟩,⟨⟨p,⟨hp,hq⟩,rfl⟩,hv⟩,rfl⟩
    apply hVdom
    refine ⟨(Ψ.toEquiv p,v),⟨(hBandSpec p v hp hq hv.1 hv.2).1,mem_closedBall_zero_iff.mpr ?_⟩,rfl⟩
    rw [hε]
    linarith [Sph.hε_pos,hv.2]
  have hArrDom : cdx25B_turnArrival Sph' ⊆ V := by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    apply hVdom
    refine ⟨(u,v),⟨Sph'.hBox_ret u (Metric.closedBall_subset_closedBall (by linarith [Sph'.hρ_lt_box,Sph'.hρ_pos]) hu),
      mem_closedBall_zero_iff.mpr (by linarith [Sph'.hε_pos,hv.2])⟩,rfl⟩
  have hArrImg :
      ((S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) '' cdx25B_turnArrival Sph' ⊆
        ((S1.B.base k).F (S1.ρ k) ∘ Sph'.Φ_str.toEquiv) '' cdx25B_turnArrival Sph' := by
    rintro _ ⟨_,⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨(u,v),⟨hu,hv⟩,rfl⟩,?_⟩
    exact congrArg ((S1.B.base k).F (S1.ρ k)) (hArrEq u v hu).symm
  let A : Cdx25BTurnReadyChart M := {
    H := H, Frel := (S1.B.base k).F (S1.ρ k) ∘ H.toEquiv,
    Ψ := Ψ, t := t, y := y, d := d, R := R, e_band := e_band, U := V }
  refine ⟨Sph',hcore,hmap,hε,hRange,A,⟨rfl,ht,htT,hd,he,hRlo,hε.symm ▸ hRhi,ha,hx.symm ▸ hb,
    hGermA,hArrEq,hV,union_subset hBandDom hArrDom,hVcd,hVbij,hVinj,?_,?_,?_,
    Sph'.hArr_disj_obs.mono_left hArrImg⟩,hRhib,hHsnd,hHfix,?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨_,⟨⟨u,v⟩,⟨⟨p,⟨hp,hq⟩,rfl⟩,hv⟩,rfl⟩,rfl⟩ hb
    exact (hBandSpec p v hp hq hv.1 hv.2).2.1 hb
  · rw [Set.disjoint_left]
    rintro _ ⟨_,⟨⟨u,v⟩,⟨⟨p,⟨hp,hq⟩,rfl⟩,hv⟩,rfl⟩,rfl⟩ hb
    exact (hBandSpec p v hp hq hv.1 hv.2).2.2 (hOpen hb)
  · apply Sph'.hOpen_disj_innerShell.symm.mono_left
    exact hArrImg.trans (Set.image_mono (Set.image_mono (Set.prod_mono
      (fun u hu => ⟨(Sph'.hBox_ret _ (Metric.closedBall_subset_closedBall (by
        linarith [Sph'.hρ_lt_box,Sph'.hρ_pos]) hu)).1.le,
        fun j => ((Sph'.hBox_ret _ (Metric.closedBall_subset_closedBall (by
          linarith [Sph'.hρ_lt_box,Sph'.hρ_pos]) hu)).2 j).le⟩) Subset.rfl)))

  · apply union_subset
    · rintro _ ⟨⟨u,v⟩,⟨⟨p,⟨hp,hq⟩,rfl⟩,hv⟩,rfl⟩
      refine ⟨(Ψ.toEquiv p,v),⟨(hBandSpec p v hp hq hv.1 hv.2).1,mem_closedBall_zero_iff.mpr ?_⟩,rfl⟩
      rw [hε]
      linarith [hv.2]
    · rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      refine ⟨(u,v),⟨?_,mem_closedBall_zero_iff.mpr hv.2⟩,rfl⟩
      exact Sph'.hBox_ret u (Metric.closedBall_subset_closedBall
        (by linarith [Sph'.hρ_lt_box,Sph'.hρ_pos]) hu)

end
#print axioms cdx25B_carrier_turn_ready_budgeted_native

section Pointwise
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
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}



theorem cdx25B_wide_budgeted_base_segment_in_room
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)
    (z : BoundaryS1) {T : ℝ} (hT : 0 < T)
    (budget : ℝ → ℝ) (hBudget : ∀ t > 0, 0 < budget t)
    {U_mer : Set M} (hU : IsOpen U_mer)
    (hRoom : let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
      (S1.T t.1).stage.toThickened.thickening ⊆ U_mer)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) U_mer) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    Cdx25BCarrierBudgetedBaseSegment (⋃ y, (B.branch y).bodyEnv) t.1 Sph t.2.1 z T U_mer budget := by
  intro t
  obtain ⟨own,hOwn⟩ := hClear.2.2.2
  have hNS (m : Qv.Q.S.κ) (hm : m ≠ t.1) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ t.1) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3 probe hClear m t.1 hm
  have hRet : S1.B.swarmRetainedBase S1.ρ t.1 ⊆ U_mer :=
    (show S1.B.swarmRetainedBase S1.ρ t.1 ⊆ (S1.T t.1).stage.toThickened.thickening from
      by rw [S1.stage1_thickening_eq]; exact subset_union_left).trans hRoom
  exact cdx25B_carrier_base_annulus_radius_budget _ t.1 Sph B.hBody_union_cl
    (cdx25B_wide_body_clear_retained B t.1).symm hFull own hOwn hNS t.2.1 z hT budget hBudget
    (cdx25B_carrierLocalAndCollar_closed S1 t.1)
    (cdx25B_straight_carrier_patch_clear Sph.toS31CSub25PuncturedDualSphere)
    hU hRet hSmall

end Pointwise
#print axioms cdx25B_wide_budgeted_base_segment_in_room
end Poincare4DModern.Core
