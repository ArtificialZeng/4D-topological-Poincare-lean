import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_36_FullExternalBaseAnnulus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_01_ConcreteSub25Assembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact retained-base segment interface on the two concrete body
certificates. The construction uses the actual target puncture, the
native control room, the actual V2 sphere, and the ClosedLoc handoff.
It does not assert that the remaining torus and turn segments exist. -/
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


def Cdx25BConcreteBaseSegment
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv) k)
    (j : Fin (S1.C k).g) (z : BoundaryS1) (T : ℝ) (W : Set M) : Prop :=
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
              q ∉ Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}

section Handoff
variable (Body : Extra05ESub25BodyData G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
include hFull probe hClear hCL

/-- Shape-independent segment for any certified room containing the
actual target Stage-1 thickening. -/
theorem cdx25B_concrete_base_segment_in_room
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv)
      (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
    (z : BoundaryS1) {T : ℝ} (hT : 0 < T)
    {W : Set M} (hW : IsOpen W)
    (hRoom : let t := s2bParBranchTorusIdx ((Body.branch x).target j)
      (S1.T t.1).stage.toThickened.thickening ⊆ W)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) W) :
    let t := s2bParBranchTorusIdx ((Body.branch x).target j)
    Cdx25BConcreteBaseSegment Body t.1 Sph t.2.1 z T W := by
  intro t
  obtain ⟨own,hOwn⟩ := hClear.2.2.2
  have hNS (m : Qv.Q.S.κ) (hm : m ≠ t.1) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ t.1) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3 probe hClear m t.1 hm
  have hRet : S1.B.swarmRetainedBase S1.ρ t.1 ⊆ W :=
    (show S1.B.swarmRetainedBase S1.ρ t.1 ⊆ (S1.T t.1).stage.toThickened.thickening from
      by rw [S1.stage1_thickening_eq]; exact subset_union_left).trans hRoom
  exact cdx25B_exactCore_clear_base_annulus_closedLoc Body t.1 Sph hFull own hOwn hNS
    t.2.1 z hT hCL hW hRet hSmall

/-- Original concrete shell certificate. -/
theorem cdx25B_concrete_base_segment_s31c
    (Spec : S31CSub25ConcreteShellBodySpec Body)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv)
      (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
    (z : BoundaryS1) {T : ℝ} (hT : 0 < T) :
    let t := s2bParBranchTorusIdx ((Body.branch x).target j)
    Cdx25BConcreteBaseSegment Body t.1 Sph t.2.1 z T (Spec.U_mer x j) :=
  cdx25B_concrete_base_segment_in_room Body hFull probe hClear hCL x j Sph z hT
    (Spec.hUmer_open x j) (Spec.hUmer_stage1 x j) (Spec.hUmer_small x j)

/-- Exterior-corridor and wide bumped-shell certificate. -/
theorem cdx25B_concrete_base_segment_outCor
    (Spec : Sub25SealOutCorBodyCert Body)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv)
      (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
    (z : BoundaryS1) {T : ℝ} (hT : 0 < T) :
    let t := s2bParBranchTorusIdx ((Body.branch x).target j)
    Cdx25BConcreteBaseSegment Body t.1 Sph t.2.1 z T (Spec.U_mer x j) :=
  cdx25B_concrete_base_segment_in_room Body hFull probe hClear hCL x j Sph z hT
    (Spec.hUmer_open x j) (Spec.hUmer_stage1 x j) (Spec.hUmer_small x j)

end Handoff
end
#print axioms cdx25B_concrete_base_segment_in_room
#print axioms cdx25B_concrete_base_segment_s31c
#print axioms cdx25B_concrete_base_segment_outCor
end Poincare4DModern.Core
