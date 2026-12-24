import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_36_SelectedPathGeometry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_37_PathReservationMargins4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09D1A_ChildATaperV3_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_MeridianAllBodyClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact conversion of the corrected compact-slab certificate to the
full actual-entry path certificate, plus preservation of a specified
puncture and a positive framed meridian exit on the SAME wide body. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Converse
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
  {Body : Extra05ESub25BodyData G}

/-- The lower entry band omitted from the V3 field is precisely the
compact radial slab, so V3 in fact gives the entire required path. -/
def cdx25p1_pathSpec_of_specV3
    (S : R2BSub25ChildAShellSpecV3 Body) : Cdx25p1ChildAPathSpec Body where
  toV1 := {
    hBody_union_cl := S.hBody_union_cl
    V_inj := S.V_inj
    hVinj_open := S.hVinj_open
    hMod_Vinj := S.hMod_Vinj
    hVinj_dom := S.hVinj_dom
    hVinj_inj := S.hVinj_inj
    tr_opp := S.tr_opp
    τ_star := S.τ_star
    φ_star := S.φ_star
    s_star := S.s_star
    ε_s := S.ε_s
    ε_t0 := S.ε_t0
    ε_t1 := S.ε_t1
    sgn := S.sgn
    hp_params := S.hp_params
    hτ_pos := S.hτ_pos
    hτ_tight := S.hτ_tight
    hφ_tight := S.hφ_tight
    hs_tight := S.hs_tight
    hbA_shell := S.hbA_shell
    r_near := S.r_near
    c_bound := S.c_bound
    c₀ := S.c₀
    δ_t_max := S.δ_t_max
    hr_near_bounds := S.hr_near_bounds
    hc_bounds := S.hc_bounds
    hNear_clear_inner := S.hNear_clear_inner
    hV0_lt_c0 := S.hv0_lt_c0 }
  r_cor_hi := S.r_cor_hi
  hr_cor_hi := S.hr_cor_hi
  δ_τ := S.δ_τ
  hδτ_gt := S.hδτ_gt
  entryBundle := S.entryBundle
  hParRoom := S.hParRoom
  hCorridor_uniform := S.hCorridor_uniform
  hInteriorSlab_clear_body := fun x j q h1 _ h3 h4 h5 =>
    S.hCompactSlab_clear_body x j q h1 h5 h3 h4
  hActualEntry_clear_body := fun x j =>
    cdx25p1_entry_clear_of_reserved_slab_and_outer_path (S.entryBundle x j)
      (S.hp_params x j).hεt1_pos (S.hδτ_gt x j)
      (⋃ z, (Body.branch z).bodyEnv)
      (fun q h1 _ h3 h4 h5 => S.hCompactSlab_clear_body x j q h1 h5 h3 h4)
      (S.hEntryImg_clear_body x j)
end Converse

section ActualPuncture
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
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

/-- Preserve a specified original selected puncture, rather than
discarding the positive genus by selecting another family. -/
theorem cdx25p1_selectedWide_realizes_puncture
    (D : CdxUltra25SelectedWideBodyData Sel) (p : S2BPuncIdx Sel) :
    ∃ i : Fin (D.Body.branch p.1).genus,
      cdx25p1_selectedPunc D p.1 i = p := by
  refine ⟨(D.f p.1).symm ((D.B.branch p.1).puncEquiv.symm p.2), ?_⟩
  simp [cdx25p1_selectedPunc]

/-- On the same literal selected body, the full framed meridian has
a strictly positive outward exit disjoint from the entire body union.
No longitude certificate or change to the selected body is used. -/
theorem cdx25p1_selectedWide_meridian_room
    (D : CdxUltra25SelectedWideBodyData Sel)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (D.Body.branch x).genus) :
    let p := cdx25p1_selectedPunc D x j
    let F := cdxUltra25_widePlanTEnd D.W.old p (D.GN.glued p).sgnV1
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/16 ∧
      ∀ u : unitInterval × attachingRegion, 0 < (u.1 : ℝ) →
        F (cdxUltra25_wideExitRawFramed d u) ∉ (⋃ y, (D.Body.branch y).bodyEnv) := by
  dsimp only
  have hEnv : (⋃ y, (D.Body.branch y).bodyEnv) = ⋃ y, (D.B.branch y).bodyEnv :=
    congrArg (fun C => ⋃ y, C y) (funext D.hEnv)
  rw [hEnv]
  exact cdxUltra25_selected_wide_meridian_exit_clear_allBody D.B x (D.f x j)

end ActualPuncture

#print axioms cdx25p1_pathSpec_of_specV3
#print axioms cdx25p1_selectedWide_realizes_puncture
#print axioms cdx25p1_selectedWide_meridian_room
end Poincare4DModern.Core
