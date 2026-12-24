import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_01_StaticObstacleSplit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02B_Sub24StepCNoUFAndClosedLoc4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M]

theorem cdx24_torus_strictQ_disj_retainedBase
    [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {θ φ : BoundaryS1} (hQ : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2)
    (v : ClosedD2) :
    (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ S1.B.swarmRetainedBase S1.ρ l := by
  intro hret
  have hmod : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D :=
    ⟨((θ, φ), v), ⟨hQ.le, Set.mem_univ _⟩, rfl⟩
  have hinter : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈
      (S1.B.base l).F (S1.ρ l) ''
        (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) := by
    rw [← (S1.t l).hbase_inter_torus j]; exact ⟨hret, _, hmod, rfl⟩
  rcases hinter with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
  have hδpos : 0 < (S1.δ l).1 j := (S1.C l).size_pos (S1.δ l) j
  let z : BoundaryS1 := ⟨((S1.δ l).1 j)⁻¹ • ((p.1 : Euc 2) - (S1.C l).u j), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδpos.le),
      hpj, inv_mul_cancel₀ hδpos.ne']⟩
  let p_att : attachingRegion := ⟨(boundaryS1ToD2 z, p.2), z.2⟩
  have hp_eq : (S1.C l).u j + (S1.δ l).1 j • z.1 = p.1.1 := by
    dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ hδpos.ne', one_smul, add_sub_cancel]
  have hglue := (S1.t l).hseam_glue j p_att
  have hF_eq : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) =
      (S1.t l).torusMap j (torusThickMap ((S1.t l).seamParam j z).1.1.1
        ((S1.t l).seamParam j z).1.2.1 p.2.1) := by
    convert hglue using 2
    · ext i; fin_cases i <;> simp [handleToEuc4, p_att, boundaryS1ToD2, hp_eq]
    · rfl
  have hbd_mem : ((S1.t l).seamParam j z).1 ∈ torusPuncturedBdry := ((S1.t l).seamParam j z).2
  have hmod_s : torusThickMap ((S1.t l).seamParam j z).1.1.1 ((S1.t l).seamParam j z).1.2.1 p.2.1 ∈
      modelPuncturedTorus4D := ⟨(((S1.t l).seamParam j z).1, p.2), ⟨hbd_mem.ge, Set.mem_univ _⟩, rfl⟩
  have hz_eq := (S1.t l).htor_inj j hmod hmod_s (hEq.symm.trans hF_eq)
  have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  have hp2 : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
  have hU1 := (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := v.1)
    (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v.1 0).trans hv1); linarith)
    (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le v.1 1).trans hv1); linarith)).2
  have hU2 := (r2bTorusUnpack_torusThickMap (θ := ((S1.t l).seamParam j z).1.1)
    (φ := ((S1.t l).seamParam j z).1.2) (v := p.2.1)
    (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le p.2.1 0).trans hp2); linarith)
    (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le p.2.1 1).trans hp2); linarith)).2
  have hθe : θ.1 = ((S1.t l).seamParam j z).1.1.1 := by
    have := congrArg r2bTorusUnpackTheta hz_eq; rwa [hU1.2.1, hU2.2.1] at this
  have hφe : φ.1 = ((S1.t l).seamParam j z).1.2.1 := by
    have := congrArg r2bTorusUnpackPhi hz_eq; rwa [hU1.2.2, hU2.2.2] at this
  have hQeq : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 = 1 / 16 := by
    rw [hθe, hφe]; exact hbd_mem
  linarith

theorem cdx24_torus_seam_in_retainedBase
    [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {q : BoundaryS1 × BoundaryS1} (hq : q ∈ torusPuncturedBdry) (v : ClosedD2) :
    (S1.t l).torusMap j (torusThickMap q.1.1 q.2.1 v.1) ∈ S1.B.swarmRetainedBase S1.ρ l := by
  let z : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨q, hq⟩
  let p_att : attachingRegion := ⟨(boundaryS1ToD2 z, v), z.2⟩
  have hglue := (S1.t l).hseam_glue j p_att
  have hqz : ((S1.t l).seamParam j z).1 = q := congrArg Subtype.val (((S1.t l).seamParam j).apply_symm_apply ⟨q, hq⟩)
  have hu_eq : ‖(S1.C l).u j + (S1.δ l).1 j • z.1‖ ≤ 1 := by
    have := norm_add_le ((S1.C l).u j) ((S1.δ l).1 j • z.1)
    rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, norm_eq_one_of_boundaryS1 z, mul_one] at this
    linarith [(S1.C l).size_in (S1.δ l) j]
  let p : StandardHandle := (⟨(S1.C l).u j + (S1.δ l).1 j • z.1, mem_closedBall_zero_iff.mpr hu_eq⟩, v)
  have hp_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖ := fun m => by
    by_cases hmj : m = j
    · subst hmj; change (S1.δ l).1 m ≤ ‖((S1.C l).u m + (S1.δ l).1 m • z.1) - (S1.C l).u m‖
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le,
        norm_eq_one_of_boundaryS1 z, mul_one]
    · have hgap := (S1.C l).size_gap (S1.δ l) hmj
      have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((S1.δ l).1 j • z.1)
      rw [show ((S1.C l).u m - (S1.C l).u j) - (S1.δ l).1 j • z.1 = (S1.C l).u m - p.1.1 by dsimp only [p]; abel,
        norm_sub_rev ((S1.C l).u m) p.1.1, norm_smul,
        Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, norm_eq_one_of_boundaryS1 z, mul_one] at htri
      linarith
  have heq_tor : (S1.t l).torusMap j (torusThickMap q.1.1 q.2.1 v.1) = (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) := by
    have h1 : torusThickMap q.1.1 q.2.1 v.1 =
        torusThickMap ((S1.t l).seamParam j z).1.1.1 ((S1.t l).seamParam j z).1.2.1 v.1 := by rw [hqz]
    rw [h1]
    exact hglue.symm
  rw [heq_tor]; exact ⟨handleToEuc4 p, ⟨p, hp_ret, rfl⟩, rfl⟩


end

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- The static obstacle plus a closed accumulated obstacle disjoint from the current torus
admits a closed two-wall decomposition. This is the actual form of the finite Step-C sweep. -/
theorem cdx24_accumulated_obstacle_split
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {Z_other : Set M} (hOther_cl : IsClosed Z_other)
    (hOther_disj : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) Z_other) :
    ∃ K_avoid : Set M, IsClosed K_avoid ∧
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_avoid ∧
      s24cBaseObs Qv ∅ ∪ Z_other = K_avoid ∪ v0AllCapBdy Qv := by
  obtain ⟨hCl, hDisj⟩ := cdx24_stage1_torus_static_noWalls Qv hLift hFull hCr_sub S1 hClear l j
  refine ⟨(v0Stage4Obs_noCapBdy Qv ∪ extra05E_crescentUnion Qv) ∪ Z_other,
    hCl.union hOther_cl, hDisj.union_right hOther_disj, ?_⟩
  rw [cdx24_baseObs_empty_split]
  ext y
  simp only [Set.mem_union]
  tauto

/-- Closed local fills, already processed tori, and foreign Stage-1 components are legitimate
accumulated non-wall obstacles for a parallel torus. -/
theorem cdx24_parallelTorus_disj_sweep_other
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hpar : S1.isParTorus l j)
    {Z_foreign Z_prev : Set M}
    (hForeign : Z_foreign ⊆ ⋃ m : {m : Qv.Q.S.κ // m ≠ l},
      (S1.T m.1).stage.toThickened.thickening)
    (hPrev : Z_prev ⊆ ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j},
      (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D) :
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (s24cLocalFillUnion S1 ∪ Z_foreign ∪ Z_prev) := by
  have hTor_T : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆
      (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]
    exact fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  refine (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
  · rw [Set.disjoint_right]
    intro y hyLoc hyJ
    rcases Set.mem_iUnion.mp hyLoc with ⟨m, hm⟩
    rcases Set.mem_iUnion.mp hm with ⟨j', hj'⟩
    cases hk : S1.kind m j' with
    | parallelTorus => simp [hk] at hj'
    | localFill =>
      simp only [hk] at hj'
      have hnp : ¬ S1.isParTorus m j' := by
        simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      by_cases hml : m = l
      · subst hml
        exact Set.disjoint_left.mp (hCL.hLoc_disj_own_parTor m j' j hnp hpar) hj' hyJ
      · exact Set.disjoint_left.mp (hCL.hLoc_disj_foreign_stage1 m j' l hnp (Ne.symm hml))
          hj' (hTor_T hyJ)
  · rw [Set.disjoint_right]
    intro y hyF hyJ
    rcases Set.mem_iUnion.mp (hForeign hyF) with ⟨m, hm⟩
    exact Set.disjoint_left.mp (S1.stage1_pw m.2) hm (hTor_T hyJ)
  · rw [Set.disjoint_right]
    intro y hyP hyJ
    rcases Set.mem_iUnion.mp (hPrev hyP) with ⟨j', hj'⟩
    exact Set.disjoint_left.mp ((S1.t l).htor_pw j'.2) hj' hyJ

end
#print axioms cdx24_torus_strictQ_disj_retainedBase
#print axioms cdx24_torus_seam_in_retainedBase
#print axioms cdx24_accumulated_obstacle_split
#print axioms cdx24_parallelTorus_disj_sweep_other

end Poincare4DModern.Core
