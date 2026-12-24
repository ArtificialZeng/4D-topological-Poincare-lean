import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_MeridianOwnBody4D

set_option maxSynthPendingDepth 3

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section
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

/-- The actual wide meridian exits the whole selected Stage-2 body union,
including its own retained base and glued neck, while remaining in the
controlled open wide chart. No additional closed-local-fill guard is needed. -/
theorem cdxUltra25_selected_wide_meridian_exit_clear_allBody
    (C : CdxUltra25WideBodyDataGen η_body GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (C.branch x).g) :
    let p : S2BPuncIdx Sel := ⟨x,(C.branch x).puncEquiv j⟩
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/16 ∧
      ∀ u : unitInterval × attachingRegion, 0 < (u.1 : ℝ) →
        F (cdxUltra25_wideExitRawFramed d u) ∉ (⋃ y, (C.branch y).bodyEnv) := by
  dsimp only
  let B := C.branch x
  let p : S2BPuncIdx Sel := ⟨x,B.puncEquiv j⟩
  let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
  let T (k : Fin B.g) : Euc4 → M := (GN.glued ⟨x,B.puncEquiv k⟩).torusMap B.ρ_x
  let Z₁ := ⋃ y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y ≠ x}, (C.branch y.1).bodyEnv
  let Z₂ := ⋃ k : {k : Fin B.g // k ≠ j}, T k.1 '' modelPuncturedTorus4D
  let K_base : Set StandardHandle := {q | ∀ k : Fin B.g,
    (GN.glued ⟨x,B.puncEquiv k⟩).r ≤ ‖(q.1 : Euc 2)-((B.puncEquiv k).1 : Euc 2)‖}
  let Z₃ := B.C'.disc.framing '' K_base
  let Z₄ := T j '' cdxUltra25_nearPuncture
  let Z := (Z₁ ∪ Z₂) ∪ (Z₃ ∪ Z₄)
  have hZ₁ : IsClosed Z₁ := (C.hBody_lf.comp_injective Subtype.val_injective).isClosed_iUnion
    fun y => (C.branch y.1).hBody_cpt.isClosed
  have hTcont (k : Fin B.g) : ContinuousOn (T k) modelPuncturedTorus4D := by
    let q : S2BPuncIdx Sel := ⟨x,B.puncEquiv k⟩
    have hρ := (B.hρx_le k).trans (GN.hρcap_le_max q)
    exact ((GN.glued q).htor_cd B.hρx0 hρ).continuousOn.mono ((GN.glued q).htor_dom B.hρx0 hρ)
  have hZ₂ : IsClosed Z₂ := isClosed_iUnion_of_finite fun k =>
    (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn (hTcont k.1)).isClosed
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hKb : IsClosed K_base := by
    have hEq : K_base = ⋂ k : Fin B.g, {q : StandardHandle |
        (GN.glued ⟨x,B.puncEquiv k⟩).r ≤ ‖(q.1 : Euc 2)-((B.puncEquiv k).1 : Euc 2)‖} := by
      ext q; simp [K_base]
    rw [hEq]
    exact isClosed_iInter fun k => isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
  have hZ₃ : IsClosed Z₃ := (hKb.isCompact.image B.C'.disc.framing.continuous).isClosed
  have hZ₄ : IsClosed Z₄ :=
    (cdxUltra25_nearPuncture_compact.image_of_continuousOn ((hTcont j).mono inter_subset_left)).isClosed
  have hZ : IsClosed Z := (hZ₁.union hZ₂).union (hZ₃.union hZ₄)
  have hρ := (B.hρx_le j).trans (GN.hρcap_le_max p)
  have hbasis (q : attachingRegion) : T j (torusBasisBMap q) = F (torusBasisBMap q) :=
    (GN.glued p).hbasisB_eq B.hρx0 hρ q
  have hSub : Set.range (F ∘ torusBasisBMap) ⊆ T j '' modelPuncturedTorus4D := by
    rintro _ ⟨q,rfl⟩
    exact ⟨_,(cdxUltra25_basisB_model_far q).1,hbasis q⟩
  have hTsub : T j '' modelPuncturedTorus4D ⊆ B.bodyEnv := by
    rw [B.hBody_eq]
    exact (Set.subset_iUnion (fun k => T k '' modelPuncturedTorus4D) j).trans subset_union_right
  have hEq : F ∘ torusBasisBMap = (B.bB j).map := by
    funext q
    exact (hbasis q).symm.trans (B.hbB_eq j q).symm
  have hDisj : Disjoint (Set.range (F ∘ torusBasisBMap)) Z := by
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
    · exact disjoint_iUnion_right.mpr fun y => (C.hBody_pw y.2.symm).mono_left (hSub.trans hTsub)
    · exact disjoint_iUnion_right.mpr fun k => (B.htor_pw k.2.symm).mono_left hSub
    · rw [hEq]; exact cdxUltra25_wide_meridian_boundary_disj_retained B j
    · rw [Set.disjoint_left]
      rintro _ ⟨q,rfl⟩ ⟨z,hz,he⟩
      have hze := (GN.glued p).htor_inj B.hρx0 hρ hz.1 (cdxUltra25_basisB_model_far q).1
        (he.trans (hbasis q).symm)
      rw [hze] at hz
      have hfar := (cdxUltra25_basisB_model_far q).2
      have hn := hz.2
      change ‖torusThickInvTheta (torusBasisBMap q)-torusBaseE0‖^2 +
        ‖torusThickInvPhi (torusBasisBMap q)-torusBaseE0‖^2 ≤ (5/16:ℝ)^2 at hn
      linarith
  have hR := W.regular p (GN.glued p).sgnV1
  obtain ⟨d,hd0,hd,hAvoid⟩ := cdxUltra25_wide_framed_exit_shrink_closed F hR.1.continuousOn Z hZ hDisj
  refine ⟨d,hd0,hd,fun u hu hbad => ?_⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp hbad
  by_cases hxy : y = x
  · subst y
    change F (cdxUltra25_wideExitRawFramed d u) ∈ B.bodyEnv at hy
    rw [B.hBody_eq] at hy
    rcases hy with hbase|htor
    · exact hAvoid u (Or.inr (Or.inl hbase))
    · obtain ⟨k,hk⟩ := mem_iUnion.mp htor
      by_cases hkj : k = j
      · subst k
        rcases cdxUltra25_glued_torus_sub_near_or_shell B j hk with hnear|hraw
        · exact hAvoid u (Or.inr (Or.inr hnear))
        · have hmem : F (cdxUltra25_wideExitRawFramed d u) ∈ F '' cdxUltra25_wideExitRawSet d :=
            ⟨_,cdxUltra25_wideExitRawFramed_positive_mem hd0 u hu,rfl⟩
          exact Set.disjoint_left.mp (cdxUltra25_wideExit_disj_own_shell F hR.2.2.1 hd) hmem hraw
      · exact hAvoid u (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨k,hkj⟩,hk⟩)))
  · exact hAvoid u (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨y,hxy⟩,hy⟩)))

#print axioms cdxUltra25_selected_wide_meridian_exit_clear_allBody
end Poincare4DModern.Core
