import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_45_WideDirectRound1Closure4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_MeridianAllBodyClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A direct child-entry construction on the actual positive-genus wide
body. Neither a closed local-fill ball guard nor an open-chart external
obstacle guard is needed. The distant end of the child filling is not
constructed by this collar theorem. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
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
  {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}

/-- Shrinking the actual geometric collar preserves both its boundary
and any positive-time avoidance condition. -/
theorem cdxUltra25_direct_exit_rescale
    {d e : ℝ} (hd0 : 0 < d) (he0 : 0 < e) (hed : e ≤ d)
    (p : unitInterval × attachingRegion) :
    ∃ q : unitInterval × attachingRegion,
      (0 < (p.1 : ℝ) → 0 < (q.1 : ℝ)) ∧
      cdxUltra25_wideExitRawFramed e p = cdxUltra25_wideExitRawFramed d q := by
  let q : unitInterval × attachingRegion :=
    (⟨p.1.1 * (e / d), mul_nonneg p.1.2.1 (div_nonneg he0.le hd0.le),
      (mul_le_of_le_one_left (div_nonneg he0.le hd0.le) p.1.2.2).trans
        ((div_le_one hd0).2 hed)⟩,p.2)
  refine ⟨q,fun hp => mul_pos hp (div_pos he0 hd0),?_⟩
  unfold cdxUltra25_wideExitRawFramed
  change torusThickMap _ _ ((1+p.1.1*e) • _) =
    torusThickMap _ _ ((1+p.1.1*(e/d)*d) • _)
  rw [show 1+p.1.1*(e/d)*d = 1+p.1.1*e by field_simp]

/-- All obstacle fields imposed on a direct meridian child at its entry
are simultaneously cleared by a positive-width framed collar, in the
actual selected wide body. The entire full closed B wall is avoided,
including at time zero. -/
theorem cdxUltra25_direct_wide_meridian_collar
    (C : CdxUltra25WideBodyDataGen η_body GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (C.branch x).g) :
    let p : S2BPuncIdx Sel := ⟨x,(C.branch x).puncEquiv j⟩
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/16 ∧
      ∃ H : C(unitInterval × attachingRegion,M),
        Function.Injective H ∧
        (∀ u, H u = F (cdxUltra25_wideExitRawFramed d u)) ∧
        (∀ q : attachingRegion, H (0,q) = ((C.branch x).bB j).map q) ∧
        (∀ u : unitInterval × attachingRegion, 0 < (u.1 : ℝ) →
          H u ∉ ⋃ y, (C.branch y).bodyEnv) ∧
        Disjoint (Set.range H) (v6StepDKbB Qv) ∧
        (∀ l, Disjoint (Set.range H) (S1.T l).stage.toThickened.thickening) ∧
        Disjoint (Set.range H) (s2bLocalFillGropeUnion S1) ∧
        Disjoint (Set.range H) ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf) ∧
        (∀ l, l ≠ x.1 → Disjoint (Set.range H) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
        (∀ m, Disjoint (Set.range H) (Set.range (sep.M_A1 m).disc.core ∪
          SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
        Disjoint (Set.range H) (extra05E_crescentUnion Qv) ∧
        HasControlDiameter r η (Set.range H) ∧ HasControlDiameter r η_branch (Set.range H) := by
  dsimp only
  let B := C.branch x
  let p : S2BPuncIdx Sel := ⟨x,B.puncEquiv j⟩
  let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  let Z := (Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf ∪
    ⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap
  have hR := W.regular p (GN.glued p).sgnV1
  have hSeam (q : attachingRegion) : F (torusBasisBMap q) = (B.bB j).map q := by
    rw [B.hbB_eq j q]
    exact ((GN.glued p).hbasisB_eq B.hρx0 ((B.hρx_le j).trans (GN.hρcap_le_max p)) q).symm
  have hBsub : Set.range (F ∘ torusBasisBMap) ⊆ B.bodyEnv := by
    rintro _ ⟨q,rfl⟩
    change F (torusBasisBMap q) ∈ B.bodyEnv
    rw [hSeam, B.hBody_eq, B.hbB_eq j q]
    exact Or.inr (mem_iUnion.mpr ⟨j, _, s2bCollarOutPt_mem_model true q, rfl⟩)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hZcl : IsClosed Z :=
    (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar x.1).isEmbedding.continuous).isClosed.union
      ((Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed)
  have hZdis : Disjoint (Set.range (F ∘ torusBasisBMap)) Z :=
    (Disjoint.union_right B.hBody_clear_ownCollar
      (disjoint_iUnion_right.mpr fun (l : {l : Qv.Q.S.κ // l ≠ x.1}) => B.hBody_clear_foreignCollar l.1 l.2)).mono_left hBsub
  obtain ⟨d₁, hd₁0, hd₁, hAvoid₁⟩ := cdxUltra25_selected_wide_meridian_exit_clear_allBody C x j
  obtain ⟨d₂, hd₂0, hd₂, hAvoid₂⟩ := cdxUltra25_wide_framed_exit_shrink_closed F
    hR.1.continuousOn Z hZcl hZdis
  let d := min d₁ d₂
  have hd0 : 0 < d := lt_min hd₁0 hd₂0
  have hd : d ≤ 1/16 := (min_le_left _ _).trans hd₁
  let Zfixed := v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
    cdxUltra25_fixedShellObs sep t.1 t.2.1
  obtain ⟨H,hInj,hH,hH0,hClear,hSmall1,hSmall2⟩ :=
    cdxUltra25_lifted_wide_framed_exit F hR.1.continuousOn hR.2.2.1 hSeam
      Zfixed hR.2.2.2.1 η η_branch hR.2.2.2.2.1 hR.2.2.2.2.2 hd0 hd
  have hHsub : Set.range H ⊆ F '' swarmParTorusOpenDom := by
    rintro _ ⟨u,rfl⟩
    rw [hH]
    exact ⟨_, (cdxUltra25_wideExitRawFramed_radial_project hd0.le hd u).1, rfl⟩
  have hFixed : Disjoint (Set.range H) Zfixed := hR.2.2.2.1.mono_left hHsub
  have hCol : Disjoint (Set.range H) Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ hu
    obtain ⟨v,_,heq⟩ := cdxUltra25_direct_exit_rescale hd₂0 hd0 (min_le_right d₁ d₂) u
    exact hAvoid₂ v (by simpa only [hH,heq] using hu)
  refine ⟨d,hd0,hd,H,hInj,hH,hH0,?_,?_,?_,?_,?_,?_,?_,?_,hSmall1,hSmall2⟩
  · intro u hu hbad
    obtain ⟨v,hv,heq⟩ := cdxUltra25_direct_exit_rescale hd₁0 hd0 (min_le_left d₁ d₂) u
    exact hAvoid₁ v (hv hu) (by simpa only [hH,heq] using hbad)
  · exact hFixed.mono_right (subset_union_left.trans subset_union_left)
  · intro l
    exact hFixed.mono_right ((subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) l).trans
      (subset_union_right.trans subset_union_left))
  · exact hFixed.mono_right ((show s2bLocalFillGropeUnion S1 ⊆ cdxUltra25_fixedShellObs sep t.1 t.2.1 from
      fun _ hz => Or.inl (Or.inl (Or.inr hz))).trans subset_union_right)
  · exact hCol.mono_right subset_union_left
  · intro l hl
    exact hCol.mono_right ((subset_iUnion (fun l : {l : Qv.Q.S.κ // l ≠ x.1} =>
      Set.range (Qv.Q.S.outerCollar l.1).collarMap) ⟨l,hl⟩).trans subset_union_right)
  · intro m
    exact hFixed.mono_right (fun z hz => Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨m,hz⟩))))
  · exact hFixed.mono_right (fun z hz => Or.inr (Or.inr hz))

#print axioms cdxUltra25_direct_exit_rescale
#print axioms cdxUltra25_direct_wide_meridian_collar
end Poincare4DModern.Core
