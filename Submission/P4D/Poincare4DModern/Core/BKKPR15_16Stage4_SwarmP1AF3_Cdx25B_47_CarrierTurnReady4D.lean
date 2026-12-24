import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_46_WideBaseSegment4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Turn-ready relative coordinate chart on an actual closed carrier.
No access to the stronger closed-local-fill body interface is needed. -/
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


set_option maxHeartbeats 1500000 in
def Cdx25BTurnReadyChart.CarrierValid
    (A : Cdx25BTurnReadyChart M)
    (Z_body : Set M) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k)
    (j : Fin (S1.C k).g) (z : BoundaryS1) (T : ℝ) (W : Set M) : Prop :=
  let H := A.H
  let Frel := A.Frel
  let Ψ := A.Ψ
  let t := A.t
  let y := A.y
  let d := A.d
  let R := A.R
  let e_band := A.e_band
  let U := A.U
  (Frel = (S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) ∧
  (0 < t) ∧
  (t < T) ∧
  (0 < d) ∧
  (0 < e_band) ∧
  (1 < R-e_band) ∧
  (R+2*e_band < 1+Sph.ε_punc) ∧
  (Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y]) =
    (S1.C k).u j+((S1.δ k).1 j+t) • z.1) ∧
  (Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y]) = Sph.x_hit.1) ∧
  (∃ δ : ℝ, 0 < δ ∧ ∀ u v : Euc 2,
    u ∈ Metric.ball ((S1.C k).u j+((S1.δ k).1 j+t) • z.1) δ →
    H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) ∧
  (∀ u v : Euc 2, u ∈ Metric.closedBall Sph.x_hit.1 Sph.ρ_punc →
    H.toEquiv (euc2ProdToEuc4 (u,v)) = Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v))) ∧
  (IsOpen U) ∧
  (cdx25B_turnBand Ψ y d R e_band ∪ cdx25B_turnArrival Sph ⊆ U) ∧
  (ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Frel U) ∧
  (∀ p ∈ U, Function.Bijective (fderiv ℝ
    (chartAt Euc4 (Frel p) ∘ Frel) p)) ∧
  (Set.InjOn Frel U) ∧
  (Disjoint (Frel '' cdx25B_turnBand Ψ y d R e_band)
    ((((cdx25B_carrierFixedObs (sep := sep) Z_body k ∪ Wᶜ) ∪ cdx25B_carrierLocalAndCollar S1 k) ∪
    ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) ∧
  (Disjoint (Frel '' cdx25B_turnBand Ψ y d R e_band)
    (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) ∧
  (Disjoint (Frel '' cdx25B_turnArrival Sph)
    (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) ∧
  (Disjoint (Frel '' cdx25B_turnArrival Sph)
    (stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_body ∪
    (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
    s2bLocalFillGropeUnion S1 ∪
    (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))))

set_option maxHeartbeats 2000000 in
theorem cdx25B_carrier_turn_ready_chart
    (Z_body : Set M) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k)
    (j : Fin (S1.C k).g) (z : BoundaryS1) (T : ℝ) (W : Set M)
    (h : Cdx25BCarrierBaseSegment Z_body k Sph j z T W) :
    ∃ Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k,
      Sph'.D_sph.disc.core = Sph.D_sph.disc.core ∧
      discCoreMap4D Sph'.D_sph.disc = discCoreMap4D Sph.D_sph.disc ∧
      ∃ A : Cdx25BTurnReadyChart M, A.CarrierValid Z_body k Sph' j z T W := by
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
  refine ⟨Sph',hcore,hmap,A,rfl,ht,htT,hd,he,hRlo,hε.symm ▸ hRhi,ha,hx.symm ▸ hb,
    hGermA,hArrEq,hV,union_subset hBandDom hArrDom,hVcd,hVbij,hVinj,?_,?_,?_,
    Sph'.hArr_disj_obs.mono_left hArrImg⟩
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

end
#print axioms cdx25B_carrier_turn_ready_chart
end Poincare4DModern.Core
