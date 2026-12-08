import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_05_WideExitJoin4D

/-! Instantiate seam composition on the literal selected Case-A shell
and the actual body B attaching map. The remaining input is a
geometrically matched, disjoint incoming corridor in a common room. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}

theorem cdx25B2_join_selected_wide_exit
    (GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W)
    (Body : CdxUltra25WideBodyDataGen η_body GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).g)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/16)
    (A : Cdx25B2RegularAnnulus M)
    {Z Room : Set M} (hZ : IsClosed Z) (hRoom : IsOpen Room)
    (hAroom : A.F '' cdx25B_annulus ⊆ Room)
    (hSmall : HasControlDiameter r η Room) :
    let p : S2BPuncIdx Sel := ⟨x,(Body.branch x).puncEquiv j⟩
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
      F (cdxUltra25_wideExitRawFramed d (1,q))) →
    Disjoint (A.F '' cdx25B_openAnnulus)
      ((F ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus) →
    Disjoint (A.F '' cdx25B_annulus) (Z ∪ F '' swarmFullThickTorus4D) →
    Disjoint (F '' swarmParTorusOpenDom) Z →
    F '' swarmParTorusOpenDom ⊆ Room →
    ∃ C : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, C.F (handleToEuc4 q.1) = A.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion,
        C.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = ((Body.branch x).bB j).map q) ∧
      C.F '' cdx25B_annulus ⊆ Room ∧
      Disjoint (C.F '' cdx25B_annulus) Z ∧
      Disjoint (C.F '' cdx25B_openAnnulus) (F '' swarmFullThickTorus4D) ∧
      HasControlDiameter r η (C.F '' cdx25B_annulus) := by
  intro p F hMatch hDisj hAclear hFclear hFroom
  obtain ⟨hFcd,hFbij,hFinj,_,_,_⟩ := W.regular p (GN.glued p).sgnV1
  have hSeam (q : attachingRegion) : F (torusBasisBMap q) = ((Body.branch x).bB j).map q := by
    rw [(Body.branch x).hbB_eq j q]
    exact ((GN.glued p).hbasisB_eq (Body.branch x).hρx0
      (((Body.branch x).hρx_le j).trans (GN.hρcap_le_max p)) q).symm
  exact cdx25B2_join_wide_exit F hFcd hFbij hFinj hSeam hd hd' A hMatch hDisj hZ hRoom
    hAclear hFclear hAroom hFroom η hSmall

#print axioms cdx25B2_join_selected_wide_exit
end Poincare4DModern.Core
