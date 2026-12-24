import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_67_WideVerticalBaseExit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Retain the native base support and normal-preserving transport
that are needed to separate a subsequent seam bridge from the base turn. -/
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


set_option maxHeartbeats 2000000 in
theorem cdx25B_carrier_turn_ready_native
    (Z_body : Set M) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k)
    (j : Fin (S1.C k).g) (z : BoundaryS1) (T : ℝ) (W : Set M)
    (h : Cdx25BCarrierBaseSegment Z_body k Sph j z T W) :
    ∃ Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k,
      Sph'.D_sph.disc.core = Sph.D_sph.disc.core ∧
      discCoreMap4D Sph'.D_sph.disc = discCoreMap4D Sph.D_sph.disc ∧
      ∃ A : Cdx25BTurnReadyChart M, A.CarrierValid Z_body k Sph' j z T W ∧
        (∀ p : Euc4, euc4SndCLM (A.H.toEquiv p) = euc4SndCLM p) ∧
        (∀ u v : Euc 2, u ∉ cdx25B_strictBase S1 k →
          A.H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) ∧
        cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band ∪ cdx25B_turnArrival Sph' ⊆
          euc2ProdToEuc4 '' (cdx25B_strictBase S1 k ×ˢ
            Metric.closedBall (0 : Euc 2) (1+Sph'.ε_punc)) := by
  obtain ⟨H,t,R,U,F,ht,htT,hR,hR',hU,hAnn,hcd,hbij,hinj,hHsnd,hHfix,
    ⟨δB,hδB,hGermB⟩,hGermA,hIn,hOut,hFW,hSmall,hDisj,hLocal,hSph,
    ⟨Ψ,y,d,w,hd,hw,ha,hb,hF,⟨e_band,he,hRlo,hRhi,hBand⟩⟩⟩ := h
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
  refine ⟨Sph',hcore,hmap,A,⟨rfl,ht,htT,hd,he,hRlo,hε.symm ▸ hRhi,ha,hx.symm ▸ hb,
    hGermA,hArrEq,hV,union_subset hBandDom hArrDom,hVcd,hVbij,hVinj,?_,?_,?_,
    Sph'.hArr_disj_obs.mono_left hArrImg⟩,hHsnd,hHfix,?_⟩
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
#print axioms cdx25B_carrier_turn_ready_native
end Poincare4DModern.Core
