import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_25_ExtendedSphereCap4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_09_JointExteriorCorridor4D

set_option maxSynthPendingDepth 3

noncomputable section

/-! No-loss control budget for the extended dual cap on any literal body. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}





set_option maxHeartbeats 1000000 in
/-- The sphere-arrival cap has the literal ChildB corner-ball envelope
at the unchanged native radius. A compact controlled corner ball has
an open neighborhood with the same strict control diameter; use it
for the smoothing support of the extended cap. -/
theorem cdx25B_controlled_extended_sphere_cap
    (Body : Extra05ESub25BodyData G) {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      (⋃ y, (Body.branch y).bodyEnv) k)
    {R : ℝ} (hR : 1 < R) (hR' : R < 1+Sph.ε_punc) :
    let Fstr := (S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv
    ∃ (b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
      (D : SmoothCap4D b) (C_ball : Set M),
      (∀ q : attachingRegion, b.map q =
        Fstr (euc2ProdToEuc4 (Sph.x_hit.1+Sph.ρ_punc • q.1.2.1,R • q.1.1.1))) ∧
      D.disc.doublePoints.Finite ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) C_ball ∧
      (C_ball ∩ Set.range (sep.M_B1 k).disc.framing).Nonempty ∧
      Set.range D.disc.framing ⊆ C_ball ∪ Set.range (sep.M_B1 k).disc.framing ∧
      Disjoint (Set.range D.disc.framing) (⋃ y, (Body.branch y).bodyEnv) ∧
      (∀ l : Qv.Q.S.κ, Disjoint (Set.range D.disc.framing) (S1.T l).stage.toThickened.thickening) ∧
      (∀ m : Qv.Q.S.κ, Disjoint (Set.range D.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
      (∀ m (u v : ClosedD2), D.disc.core u = (sep.M_B1 m).disc.core v →
        ‖(u : Euc 2)‖ < 1/2 ∧ ‖(v : Euc 2)‖ < 1/2) ∧
      (∀ m (u v : ClosedD2), D.disc.core u = (sep.M_B1 m).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
      (∀ m : Qv.Q.S.κ,
        Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
          D.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D D.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) := by
  intro Fstr
  let C := (Qv.Q.cornerChart k).chart.imgBall
  obtain ⟨hCsmall,hCmeet⟩ := s31c_sub25_cball_props Qv sep k
  obtain ⟨W,hW,hCW,hSmall⟩ :=
    s2b_exists_open_nhd_controlDiam P.continuous_r
      (Qv.Q.cornerChart k).chart.isCompact_imgBall hCsmall
  have hSeam : Set.range Sph.b_punc.map ⊆ W := by
    apply subset_trans _ hCW
    rintro _ ⟨q,rfl⟩
    rw [Sph.hb_punc_eq]
    apply Sph.hArr_sub_cball
    refine ⟨euc2ProdToEuc4 (Sph.x_hit.1+Sph.ρ_punc • q.1.2.1,
      (1+Sph.ε_punc) • q.1.1.1),⟨(_, _),⟨?_,?_⟩,rfl⟩,rfl⟩
    · rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg Sph.hρ_pos.le]
      exact mul_le_of_le_one_right Sph.hρ_pos.le (mem_closedBall_zero_iff.mp q.1.2.2)
    · change 1 < ‖(1+Sph.ε_punc) • q.1.1.1‖ ∧ ‖(1+Sph.ε_punc) • q.1.1.1‖ ≤ 1+Sph.ε_punc
      rw [show ‖(1+Sph.ε_punc) • q.1.1.1‖ = 1+Sph.ε_punc by
        rw [norm_smul,Real.norm_of_nonneg (by linarith [Sph.hε_pos]),
          mem_sphere_zero_iff_norm.mp q.2,mul_one]]
      exact ⟨by linarith [Sph.hε_pos],le_rfl⟩
  obtain ⟨b,D,hb,hFin,hRange,hBody,hStage,hNeck,hHit,hTrans,hPair⟩ :=
    cdx25B_extended_sphere_cap Sph (r2b_bodyEnv_union_isClosed Body) hW hSeam hR hR'
  refine ⟨b,D,W,hb,hFin,hSmall,hCmeet.mono (inter_subset_inter_left _ hCW),?_,
    hBody,hStage,hNeck,hHit,hTrans,hPair⟩
  intro y hy
  rcases hRange hy with (hC|hMB)|hW
  · exact Or.inl (hCW hC)
  · exact Or.inr hMB
  · exact Or.inl hW

#print axioms cdx25B_controlled_extended_sphere_cap
end Poincare4DModern.Core
