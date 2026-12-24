import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The closed-obstacle parts of the concrete ChildB interface follow from the
literal body package. Only the geometric continuation of the shell seam needs
extra data. -/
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


lemma cdx25B_parBdry_disj_retBase
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    Disjoint (Set.range (extra05E_sub25_parBdry x).map) (S1.B.swarmRetainedBase S1.ρ x.1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ hret
  rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
  · refine Set.disjoint_left.mp (s2b_stage1ParTorus_away_clear_retBase S1 kx (jx.cast (sep.hG_eq kx)) true) ?_ hret
    refine ⟨torusBasisAMap q, ⟨s2bCollarOutPt_mem_model false q, (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0, ?_, ?_⟩, rfl⟩
    · have h1 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [h1]
    · simp only [↓reduceIte, torusBasisAMap]
      set v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0
      have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
      exact (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q.2)
        (by rw [norm_rotAngle2D, norm_torusAntiE0]) hv.le).2.1
  · refine Set.disjoint_left.mp (s2b_stage1ParTorus_away_clear_retBase S1 kx (jx.cast (sep.hG_eq kx)) false) ?_ hret
    refine ⟨torusBasisBMap q, ⟨s2bCollarOutPt_mem_model true q, (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0, ?_, ?_⟩, rfl⟩
    · have h1 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [h1]
    · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisBMap]
      set v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0
      have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
      exact (torusThickInv_leftInverse (by rw [norm_rotAngle2D, norm_torusAntiE0])
        (mem_sphere_zero_iff_norm.mp q.2) hv.le).1

lemma cdx25B_body_clear_ext
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    Disjoint (Body.branch x).bodyEnv (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := by
  cases hBx : Body.branch x with
  | embedded E => exact E.hRange_clear_ext
  | punctured Q => exact Q.hBody_clear_ext

lemma cdx25B_body_union_clear_exact
    (Body : Extra05ESub25BodyData G) (m : Qv.Q.S.κ) :
    Disjoint (⋃ x, (Body.branch x).bodyEnv) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  refine disjoint_iUnion_left.mpr fun x => ?_
  cases hBx : Body.branch x with
  | embedded E => exact E.hRange_clear_exact m
  | punctured Q => exact Q.hBody_clear_exact m

set_option maxHeartbeats 1200000 in
/-- Even the arbitrary literal Body carries the retained-base clearance
required by the dual-sphere piece. -/
theorem cdx25B_body_union_clear_retBase
    (Body : Extra05ESub25BodyData G) (l : Qv.Q.S.κ) :
    Disjoint (⋃ x, (Body.branch x).bodyEnv) (S1.B.swarmRetainedBase S1.ρ l) := by
  refine disjoint_iUnion_left.mpr fun x => ?_
  by_cases hl : l = x.1
  · subst l
    have hret_sub : S1.B.swarmRetainedBase S1.ρ x.1 ⊆ (S1.T x.1).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]; exact subset_union_left
    have hcore (C : SmoothCap4D (extra05E_sub25_parBdry x)) {A : Set StandardHandle}
        (hOpen : Disjoint (C.disc.framing '' (A ∩ {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
          (S1.T x.1).stage.toThickened.thickening) :
        Disjoint (C.disc.framing '' A) (S1.B.swarmRetainedBase S1.ρ x.1) := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hr
      by_cases hopen : (p.1 : Euc 2) ∈ OpenD2
      · exact Set.disjoint_left.mp hOpen ⟨p, ⟨hp, hopen⟩, rfl⟩ (hret_sub hr)
      · have hn1 : ‖(p.1 : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hn1⟩
        have hbdy : C.disc.framing p = (extra05E_sub25_parBdry x).map q := C.disc.agrees_boundary q
        rw [hbdy] at hr
        exact Set.disjoint_left.mp (cdx25B_parBdry_disj_retBase (sep := sep) x) ⟨q, rfl⟩ hr
    cases hBx : Body.branch x with
    | embedded E =>
      change Disjoint (Set.range E.C.disc.framing) _
      rw [← Set.image_univ]
      exact hcore E.C (by simpa using E.hOpen_lower)
    | punctured Q =>
      change Disjoint (_ ∪ ⋃ j, Q.torusMap j '' modelPuncturedTorus4D) _
      exact Disjoint.union_left
        (hcore Q.C (A := {p : StandardHandle | ∀ j, Q.δ j ≤ ‖(p.1 : Euc 2) - Q.u j‖}) (by
          rw [Set.inter_comm]; exact Q.hC_punc_lower))
        (disjoint_iUnion_left.mpr fun j => (Q.htor_lower j).mono_right hret_sub)
  · apply (cdx25B_body_clear_ext Body x).mono_right
    intro z hz
    exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hl⟩, by rw [S1.stage1_thickening_eq]; exact Or.inl hz⟩))

lemma cdx25B_bB_subset_body
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Extra05ESub25BodyBranch G x) (j : Fin B.genus) :
    Set.range (B.bB j).map ⊆ B.bodyEnv := by
  cases B with
  | embedded E => exact Fin.elim0 j
  | punctured Q =>
    rintro _ ⟨p, rfl⟩
    exact Or.inr (mem_iUnion.mpr ⟨j, torusBasisBMap p, s2bCollarOutPt_mem_model true p, (Q.hbB_eq j p).symm⟩)

lemma cdx25B_bB_clear_own_stage1
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Extra05ESub25BodyBranch G x) (j : Fin B.genus) :
    Disjoint (Set.range (B.bB j).map) (S1.T x.1).stage.toThickened.thickening := by
  cases B with
  | embedded E => exact Fin.elim0 j
  | punctured Q =>
    refine (Q.htor_lower j).mono_left ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨torusBasisBMap p, s2bCollarOutPt_mem_model true p, (Q.hbB_eq j p).symm⟩

/-- The B seam of each punctured branch really is outside every Stage-1
thickening, not merely outside its own branch's thickening. -/
theorem cdx25B_bB_clear_stage1
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) (l : Qv.Q.S.κ) :
    Disjoint (Set.range ((Body.branch x).bB j).map) (S1.T l).stage.toThickened.thickening := by
  by_cases hl : l = x.1
  · subst l
    exact cdx25B_bB_clear_own_stage1 (Body.branch x) j
  · exact (cdx25B_body_clear_ext Body x).mono (cdx25B_bB_subset_body (Body.branch x) j)
      ((Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ x.1} =>
        (S1.T m.1).stage.toThickened.thickening) ⟨l, hl⟩).trans (subset_union_left.trans subset_union_left))

#print axioms cdx25B_body_union_clear_exact
#print axioms cdx25B_body_union_clear_retBase
#print axioms cdx25B_bB_clear_stage1
end Poincare4DModern.Core
