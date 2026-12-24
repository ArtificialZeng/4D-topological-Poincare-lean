import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_39_ThinExactEndpointFrames4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Concrete framed middle segment for the merger with a shell-side
annulus and the smooth sphere-side frame turn. The two whole boundary
solid tori are now expressed in the original base chart and the actual
sphere chart, with strictly positive widths and no clearance loss. -/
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

def Cdx25BFramedConcreteBaseSegment
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv) k)
    (j : Fin (S1.C k).g) (z : BoundaryS1) (T : ℝ) (W : Set M) : Prop :=
  ∃ (t R : ℝ) (Ψ : SmoothEucDiffeo 2) (y d w : ℝ) (U : Set Euc4) (F : Euc4 → M),
    0 < t ∧ t < T ∧ 1 < R ∧ R < 1+Sph.ε_punc ∧
    0 < d ∧ 0 < w ∧
    Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y]) =
      (S1.C k).u j+((S1.δ k).1 j+t) • z.1 ∧
    Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y]) = Sph.x_hit.1 ∧
    IsOpen U ∧ cdx25B_annulus ⊆ U ∧
    ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
    (∀ p ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F p) ∘ F) p)) ∧
    Set.InjOn F cdx25B_annulus ∧
    (∀ q : attachingRegion, F (handleToEuc4 q.1) =
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4
        (Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y+d*(q.1.2 : Euc 2) 0]),
        (R+w*(q.1.2 : Euc 2) 1) • q.1.1.1))) ∧
    (∀ q : attachingRegion, F (euc2ProdToEuc4 ((3/2 : ℝ) • q.1.1.1,q.1.2.1)) =
      ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) (euc2ProdToEuc4
        (Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y+d*(q.1.2 : Euc 2) 0]),
        (R+w*(q.1.2 : Euc 2) 1) • q.1.1.1))) ∧
    F '' cdx25B_annulus ⊆ W ∧
    HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (F '' cdx25B_annulus) ∧
    Disjoint (F '' cdx25B_annulus)
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪
        (⋃ y, (Body.branch y).bodyEnv) ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
          SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
    (∀ l : Qv.Q.S.κ, Disjoint (F '' cdx25B_annulus) (SwarmV5Close.v5cStage1ExtObstacle S1 l)) ∧
    Disjoint (F '' cdx25B_annulus)
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})

theorem cdx25B_framed_concrete_base_segment
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv) k)
    (j : Fin (S1.C k).g) (z : BoundaryS1) (T : ℝ) (W : Set M)
    (h : Cdx25BConcreteBaseSegment Body k Sph j z T W) :
    Cdx25BFramedConcreteBaseSegment Body k Sph j z T W := by
  obtain ⟨H,t,R,U,F,ht,htT,hR,hR',hU,hAnn,hcd,hbij,hinj,hHsnd,hHfix,
    ⟨δB,hδB,hGermB⟩,⟨δA,hδA,hGermA⟩,hIn,hOut,hFW,hSmall,hDisj,hLocal,hExt,hSph,
    ⟨Ψ,y,d,w,hd,hw,ha,hb,hF,_⟩⟩ := h
  obtain ⟨s,hs,hs1,hSub,hA,hB⟩ :=
    cdx25B_thin_into_endpoint_germs ((S1.B.base k).F (S1.ρ k)) H (SmoothEucDiffeo.refl 4)
      Sph.Φ_str Ψ y d R w hδA hδB ha hb hGermA hGermB hF
  obtain ⟨hV,hAnn',hcd',hbij',hinj',_⟩ := cdx25B_thin_regular_annulus hU hAnn hcd hbij hinj hs hs1
  exact ⟨t,R,Ψ,y,d*s,w*s,(cdx25B_annulusThin s hs).toEquiv ⁻¹' U,
    F ∘ (cdx25B_annulusThin s hs).toEquiv,ht,htT,hR,hR',mul_pos hd hs,mul_pos hw hs,
    ha,hb,hV,hAnn',hcd',hbij',hinj',hA,hB,hSub.trans hFW,hSmall.mono hSub,
    hDisj.mono_left hSub,fun l => (hExt l).mono_left hSub,hSph.mono_left hSub⟩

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

theorem cdx25B_framed_concrete_base_segment_s31c
    (Spec : S31CSub25ConcreteShellBodySpec Body)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv)
      (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
    (z : BoundaryS1) {T : ℝ} (hT : 0 < T) :
    let t := s2bParBranchTorusIdx ((Body.branch x).target j)
    Cdx25BFramedConcreteBaseSegment Body t.1 Sph t.2.1 z T (Spec.U_mer x j) :=
  cdx25B_framed_concrete_base_segment Body _ Sph _ z T _
    (cdx25B_concrete_base_segment_s31c Body hFull probe hClear hCL x j Spec Sph z hT)

theorem cdx25B_framed_concrete_base_segment_outCor
    (Spec : Sub25SealOutCorBodyCert Body)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv)
      (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
    (z : BoundaryS1) {T : ℝ} (hT : 0 < T) :
    let t := s2bParBranchTorusIdx ((Body.branch x).target j)
    Cdx25BFramedConcreteBaseSegment Body t.1 Sph t.2.1 z T (Spec.U_mer x j) :=
  cdx25B_framed_concrete_base_segment Body _ Sph _ z T _
    (cdx25B_concrete_base_segment_outCor Body hFull probe hClear hCL x j Spec Sph z hT)

end Handoff
end
#print axioms cdx25B_framed_concrete_base_segment
#print axioms cdx25B_framed_concrete_base_segment_s31c
#print axioms cdx25B_framed_concrete_base_segment_outCor
end Poincare4DModern.Core
