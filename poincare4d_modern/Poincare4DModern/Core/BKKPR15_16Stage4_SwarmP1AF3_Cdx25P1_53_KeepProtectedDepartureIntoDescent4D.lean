import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_52_PositiveActualChildAAndMeridianEndpoints4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_66A_ActualDescentFramedEntry4D

/-! The prescribed positive native width can be retained when
thinning its distant full frame into the selected descent reserve.
Both closed and open images are subsets of the previously chosen
annulus, so the actual ChildA family and base-side disjointness
already established by 51 or 52 are preserved verbatim. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv} {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

theorem cdx25p1_keep_nativeExit_into_descentReserve
    (D : CdxUltra25SelectedWideBodyData Sel)
    (i : Cdx25p1SelectedBodyPuncIdx D) {d τ_m : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1/16) (hτm : 0 < τ_m) :
    let p := cdx25p1_selectedPunc D i.1 i.2
    ∃ (σ : ℝ) (A : Cdx25B2RegularAnnulus M),
      0 < σ ∧ σ ≤ 1 ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        ((D.Body.branch i.1).bB i.2).map q) ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
        cdxUltra25_widePlanTEnd D.W.old p (D.GN.glued p).sgnV1
          (torusThickMap (rotAngle2D ((1/8:ℝ)*(σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
            q.1.1.1 ((1+d) • rotAngle2D ((1/8:ℝ)*(σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) ∈ cdxUltra25_selectedDescentReserve D.W p τ_m) ∧
      A.F '' cdx25B_annulus ⊆ cdx25p1_nativeExit D i d '' cdx25B_annulus ∧
      A.F '' cdx25B_openAnnulus ⊆ cdx25p1_nativeExit D i d '' cdx25B_openAnnulus := by
  intro p
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  let F := cdxUltra25_widePlanTEnd D.W.old p (D.GN.glued p).sgnV1
  obtain ⟨hU,hSub,hcd,hbij,hinj,hOut,hIn,_,_,_,_⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus D.GN D.B i.1 (D.f i.1 i.2) hd hd'
  let E : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := F ∘ cdxUltra25_meridianExitAnnulusModel d
    hU := hU, hSub := hSub, hcd := hcd, hbij := hbij, hinj := hinj.mono hSub }
  obtain ⟨σ,hσ,hσ1,hFit⟩ := cdxUltra25_exists_exitFrame_in_descentBand
    (D.W.old.hp_params p) (D.W.old.hεmin_pos t) (D.W.old.hεmin_le p) hd hd'
    (show 0 < τ_m/64 by positivity) (D.GN.glued p).sgnV1
  obtain ⟨A,hFull,hOpenSub,hOuter,hInner⟩ :=
    cdxUltra25_relative_regularMeridianThin E hσ hσ1
  have hInnerEq (q : attachingRegion) :
      A.F (handleToEuc4 q.1) =
        F (torusThickMap (rotAngle2D ((1/8:ℝ)*(σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
          q.1.1.1 ((1+d) • rotAngle2D ((1/8:ℝ)*(σ • (q.1.2 : Euc 2)) 1) torusAntiE0)) := by
    let q' : attachingRegion := ⟨(q.1.1, ⟨σ • q.1.2.1,
      mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg hσ.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hσ1).trans
          (mem_closedBall_zero_iff.mp q.1.2.2))⟩),q.2⟩
    rw [hInner]
    change F (cdxUltra25_meridianExitAnnulusModel d (handleToEuc4 q'.1)) = _
    rw [cdxUltra25_meridianExitAnnulus_inner hd.le hd' q']
    simp [cdxUltra25_wideExitRawFramed,q']
  refine ⟨σ,A,hσ,hσ1,?_,hInnerEq,?_,hFull,hOpenSub⟩
  · intro q
    rw [(D.hSelected i.1 i.2).2.1]
    exact (hOuter q).trans (hOut q)
  · intro q
    rw [hInnerEq]
    have hq : ‖σ • (q.1.2 : Euc 2)‖ ≤ σ := by
      rw [norm_smul,Real.norm_of_nonneg hσ.le]
      exact (mul_le_of_le_one_right hσ.le (mem_closedBall_zero_iff.mp q.1.2.2))
    have hfit := hFit q.1.1.1 (σ • q.1.2.1) (mem_sphere_zero_iff_norm.mp q.2) hq
    exact ⟨_,hfit,rfl⟩

#print axioms cdx25p1_keep_nativeExit_into_descentReserve
end Poincare4DModern.Core
