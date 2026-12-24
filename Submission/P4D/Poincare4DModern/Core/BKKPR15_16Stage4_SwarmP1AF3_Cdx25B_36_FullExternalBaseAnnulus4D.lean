import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_34_ExactCoreClearBaseAnnulus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_35_StrictBaseExternalClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Full fixed-obstacle clearance of the base annulus on the ClosedLoc
route. This includes all closed local-fill disks, every full outer collar,
all Stage-1 thickenings, all Round-2 exact dual cores and all body
carriers; it does not assume the entire retained base avoids its own
neck/slab. -/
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
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

theorem cdx25B_exactCore_clear_base_annulus_closedLoc
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      (⋃ y, (Body.branch y).bodyEnv) k)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    (hRetNS : ∀ m : Qv.Q.S.κ, m ≠ k →
      Disjoint (S1.B.swarmRetainedBase S1.ρ k) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (j : Fin (S1.C k).g) (z : BoundaryS1) {T : ℝ} (hT : 0 < T)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    {W : Set M} (hW : IsOpen W) (hRoom : S1.B.swarmRetainedBase S1.ρ k ⊆ W)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) W) :
    ∃ (H : SmoothEucDiffeo 4) (t R : ℝ) (U : Set Euc4) (F : Euc4 → M),
      0 < t ∧ t < T ∧ 1 < R ∧ R < 1+Sph.ε_punc ∧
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
          (⋃ y, (Body.branch y).bodyEnv) ∪
          (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
          (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
            SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      Disjoint (F '' cdx25B_annulus) (cdx25B_allLocalAndCollar S1 k) ∧
      (∀ l : Qv.Q.S.κ, Disjoint (F '' cdx25B_annulus) (SwarmV5Close.v5cStage1ExtObstacle S1 l)) ∧
      Disjoint (F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      ∃ (Ψ : SmoothEucDiffeo 2) (y d w : ℝ),
        0 < d ∧ 0 < w ∧
        Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y]) =
          (S1.C k).u j+((S1.δ k).1 j+t) • z.1 ∧
        Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y]) = Sph.x_hit.1 ∧
        (∀ v : Euc4, F v =
          ((S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) (cdx25B_baseAnnulusCoord Ψ y d R w v)) ∧
        ∃ e_band : ℝ, 0 < e_band ∧ 1 < R-e_band ∧ R+2*e_band < 1+Sph.ε_punc ∧
          ∀ p : Euc 2, |p 0| ≤ 1/4+d → |p 1-y| ≤ d →
            ∀ v : Euc 2, R-e_band ≤ ‖v‖ → ‖v‖ ≤ R+e_band →
              let q := ((S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) (euc2ProdToEuc4 (Ψ.toEquiv p,v))
              Ψ.toEquiv p ∈ cdx25B_strictBase S1 k ∧
              q ∉ (((cdx25B_baseAnnulusFixedObs Body k ∪ Wᶜ) ∪ cdx25B_allLocalAndCollar S1 k) ∪
                ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
                  SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∧
              q ∉ Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
  obtain ⟨H,t,R,U,F,ht,htT,hR,hR',hU,hAnn,hcd,hbij,hinj,hHsnd,hHfix,hGerm,hSrcGerm,hIn,hOut,hFW,hSmall',hDisj,hLocal,hSph,hStrip⟩ :=
    cdx25B_exactCore_clear_base_annulus_of_strict_patch Body k Sph hFull own hOwn hRetNS j z hT
      (cdx25B_allLocalAndCollar_closed S1 k)
      (cdx25B_straightened_strict_clear_localAndCollar hCL Sph.toS31CSub25PuncturedDualSphere)
      hW hRoom hSmall
  have hStage := hDisj.mono_right (show (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ⊆ _ from
    subset_union_right.trans subset_union_left)
  have hCollar := cdx25B_clear_all_collars_of_stage1 k hStage hLocal
  refine ⟨H,t,R,U,F,ht,htT,hR,hR',hU,hAnn,hcd,hbij,hinj,hHsnd,hHfix,hGerm,hSrcGerm,hIn,hOut,hFW,hSmall',hDisj,hLocal,?_,hSph,hStrip⟩
  intro l
  refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
  · exact hStage.mono_right (iUnion_subset fun m =>
      Set.subset_iUnion (fun l : Qv.Q.S.κ => (S1.T l).stage.toThickened.thickening) m.1)
  · refine hLocal.mono_right ?_
    intro v hv
    obtain ⟨a,ha⟩ := mem_iUnion.mp hv
    obtain ⟨b,hb⟩ := mem_iUnion.mp ha
    cases hk : S1.kind a b with
    | parallelTorus => simp [hk] at hb
    | localFill =>
      have hnot : ¬ S1.isParTorus a b := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk]
      left
      refine mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨⟨b,hnot⟩,?_⟩⟩
      simpa only [hk] using hb
  · exact hCollar.mono_right (union_subset ((Set.image_subset_range _ _).trans
      (Set.subset_iUnion (fun l : Qv.Q.S.κ => Set.range (Qv.Q.S.outerCollar l).collarMap) l))
      (iUnion_subset fun m => Set.subset_iUnion
        (fun l : Qv.Q.S.κ => Set.range (Qv.Q.S.outerCollar l).collarMap) m.1))

end

#print axioms cdx25B_exactCore_clear_base_annulus_closedLoc
end Poincare4DModern.Core
