import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_02B_ConvexPrefixPushdown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Module 02C: Complete Two-Tier Pass 2B (Single-Lens Clear)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_02C_Pass2BFullClear4D`)

Clears ALL Stage-1 `.parallelTorus` necks from a single Pass-2A filling `f₁₅` (`< (7 / 20) * R`,
avoiding `s24cBaseObs Qv K_out ∪ s24cLocalFillUnion S1 ∪ ⋃ m, retainedBase m`) inside `< (2 / 5) * R`,
preserving `s24cBaseObs Qv K_in ∪ s24cLocalFillUnion S1 ∪ ⋃ m, retainedBase m` (`c_in ≤ c_out`),
with ZERO `hParRet`, ZERO `ownProbe`, and ZERO graph shear `Φ`.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Pass2BHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Strict interior retained-base points avoid every own punctured torus `(S1.t l).torusMap j`. -/
lemma sub24Trim_base_open_disj_own_torus
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    {u : Euc 2} (hu1 : ‖u‖ < 1)
    (huret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖)
    (v : ClosedD2) (j : Fin (S1.C l).g) :
    (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉
      (S1.t l).torusMap j '' modelPuncturedTorus4D := by
  intro hj
  let p0 : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v)
  have hinter : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p0) ∈
      ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 ''
        {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
      ((S1.t l).torusMap j '' modelPuncturedTorus4D) :=
    ⟨⟨handleToEuc4 p0, ⟨p0, fun m => (huret m).le, rfl⟩, rfl⟩, hj⟩
  rw [(S1.t l).hbase_inter_torus j] at hinter
  rcases hinter with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
  have hp_ret : ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖ := fun m => by
    by_cases hmj : m = j
    · subst hmj; exact hpj.ge
    · have hgap := (S1.C l).size_gap (S1.δ l) hmj
      have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((p.1 : Euc 2) - (S1.C l).u j)
      rw [show ((S1.C l).u m - (S1.C l).u j) - ((p.1 : Euc 2) - (S1.C l).u j) =
          (S1.C l).u m - p.1 by abel, norm_sub_rev ((S1.C l).u m) p.1, hpj] at htri
      linarith
  have hz := ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.1
    ⟨p, hp_ret, rfl⟩ ⟨p0, fun m => (huret m).le, rfl⟩ hEq
  have huEq : (p.1 : Euc 2) = u := by
    simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using
      congrArg (fun z => (euc4ToEuc2Prod z).1) hz
  change ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j at hpj
  rw [huEq] at hpj; linarith [huret j]

/-- Strict interior retained-base points avoid every closed `.localFill` ball in `s24cLocalFillUnion S1`. -/
lemma sub24Trim_base_open_disj_localFillUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hCL : V0Stage1ClosedLocalFillClear S1) (l : Qv.Q.S.κ)
    {u : Euc 2} (hu1 : ‖u‖ < 1)
    (huret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖)
    (v : ClosedD2) :
    (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉ s24cLocalFillUnion S1 := by
  intro hloc
  let p0 : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v)
  have hy_ret : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p0) ∈ S1.B.swarmRetainedBase S1.ρ l :=
    ⟨handleToEuc4 p0, ⟨p0, fun m => (huret m).le, rfl⟩, rfl⟩
  rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
  rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
  cases hk : S1.kind m j with
  | parallelTorus => simp [hk] at hj
  | localFill =>
    simp only [hk] at hj
    have hnp : ¬ S1.isParTorus m j := by
      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
    by_cases hml : m = l
    · subst hml
      rcases hj with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
      rcases lt_or_eq_of_le (show ‖(p.1 : Euc 2) - (S1.C m).u j‖ ≤ (S1.δ m).1 j from hpj) with hlt | heq
      · exact Set.disjoint_left.mp (hCL.hLoc_disj_ret m j hnp) ⟨_, ⟨p, hlt, rfl⟩, hEq⟩ hy_ret
      · have hp_ret : ∀ k, (S1.δ m).1 k ≤ ‖(p.1 : Euc 2) - (S1.C m).u k‖ := fun k => by
          by_cases hkj : k = j
          · subst hkj; exact heq.ge
          · have hgap := (S1.C m).size_gap (S1.δ m) hkj
            have htri := norm_sub_norm_le ((S1.C m).u k - (S1.C m).u j) ((p.1 : Euc 2) - (S1.C m).u j)
            rw [show ((S1.C m).u k - (S1.C m).u j) - ((p.1 : Euc 2) - (S1.C m).u j) =
                (S1.C m).u k - p.1 by abel, norm_sub_rev ((S1.C m).u k) p.1, heq] at htri
            linarith
        have hz := ((S1.B.base m).chartOK (S1.ρ m)).2.2.2.2.1
          ⟨p, hp_ret, rfl⟩ ⟨p0, fun k => (huret k).le, rfl⟩ hEq
        have huEq : (p.1 : Euc 2) = u := by
          simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using
            congrArg (fun z => (euc4ToEuc2Prod z).1) hz
        rw [huEq] at heq; linarith [huret j]
    · have hy_T : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p0) ∈ (S1.T l).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq l]; exact Or.inl hy_ret
      exact Set.disjoint_left.mp (hCL.hLoc_disj_foreign_stage1 m j l hnp (Ne.symm hml)) hj hy_T

end Pass2BHelpers

section Pass2BFullClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 2800000 in
/-- **Complete Two-Tier Pass 2B (`sub24Trim_pass2B_clear_all_necks_one`)**:
Clears ALL Stage-1 `.parallelTorus` necks from a Pass-2A filling `f₁₅` (`< (7 / 20) * R`, avoiding
`s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪ s24cLocalFillUnion S1 ∪ ⋃ m, retainedBase m`)
inside `< (2 / 5) * R`, outputting `f₂` avoiding ALL of
`s24cStage1Obs Qv hLift S1 (sub24NarrowClosedShellUnionC Qv c_in)` (`1 / 5120 ≤ c_in ≤ c_out`). -/
theorem sub24Trim_pass2B_clear_all_necks_one
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε₀ : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε₀ Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    {c_in c_out : ℝ} (hcin_le : c_in ≤ c_out)
    (hLo_clear : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      ∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (9 / 32 : ℝ) ^ 2 →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ sub24NarrowClosedShellUnionC Qv c_in)
    (hHi_in_out : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      (S1.t l).torusMap j '' sub24TrimHiNeckModel ⊆ sub24NarrowClosedShellUnionC Qv c_out)
    (G_base : ∀ l : Qv.Q.S.κ, Sub24TrimConvexBaseGuard Qv hLift S1 l
      (Set.range (sph l).sphere.core) (sph l).x_hit.1
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out)))
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f₁₅ : Euc 2 → M}
    (hf_cont : ContinuousOn f₁₅ parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f₁₅ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f₁₅ '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪
        s24cLocalFillUnion S1 ∪ ⋃ m : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ m))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f₁₅ p)) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₂ : Euc 2 → M,
      ContinuousOn f₂ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₂ '' parabLens2D)
        (s24cStage1Obs Qv hLift S1 (sub24NarrowClosedShellUnionC Qv c_in)) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₂ p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  classical
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let K_in := sub24NarrowClosedShellUnionC Qv c_in
  let K_out := sub24NarrowClosedShellUnionC Qv c_out
  have hKin_cl : IsClosed K_in := sub24_narrowClosedShellUnionC_isClosed Qv c_in hFull.cornerChart_lf
  have hKin_sub_out : K_in ⊆ K_out := sub24_narrowClosedShellUnionC_mono Qv hcin_le
  have hKin_sub_shell : K_in ⊆ s24cParTorusShellUnion Qv := sub24_narrowClosedShellUnionC_sub_shell Qv c_in
  have hK0_cl : IsClosed (s24cBaseObs Qv K_in ∪ s24cLocalFillUnion S1) :=
    (s24cBaseObs_isClosed Qv hLift hFull hKin_cl).union (s24cLocalFillUnion_isClosed S1)
  have hK0_sub_big : s24cBaseObs Qv K_in ∪ s24cLocalFillUnion S1 ⊆
      s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
    rintro y (hb | hl)
    · exact Or.inl (Or.inl (hb.imp_right fun hp => hKin_sub_shell hp))
    · exact Or.inr hl
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (2 / 5)).toFinset
  have hRet_cl : ∀ m : Qv.Q.S.κ, IsClosed (S1.B.swarmRetainedBase S1.ρ m) := fun m =>
    (s31c_retainedBase_isCompact Qv hLift S1 m).isClosed
  have hT_cl : ∀ m : Qv.Q.S.κ, IsClosed (S1.T m).stage.toThickened.thickening := fun m =>
    (S1.T m).stage.toThickened.isCompact_thickening.isClosed
  have hTor_cl : ∀ m (j : Fin (S1.C m).g), IsClosed ((S1.t m).torusMap j '' modelPuncturedTorus4D) :=
    fun m j => (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t m).htor_cd j).continuousOn.mono ((S1.t m).htor_dom j))).isClosed
  have hHi_cl : ∀ m (j : Fin (S1.C m).g), IsClosed ((S1.t m).torusMap j '' sub24TrimHiNeckModel) :=
    fun m j => (isCompact_sub24TrimHiNeckModel.image_of_continuousOn
      (((S1.t m).htor_cd j).continuousOn.mono
        (sub24TrimHiNeckModel_subset_modelPuncturedTorus4D.trans ((S1.t m).htor_dom j)))).isClosed
  have hRet_sub_T : ∀ m, S1.B.swarmRetainedBase S1.ρ m ⊆ (S1.T m).stage.toThickened.thickening := fun m => by
    rw [S1.stage1_thickening_eq m]; exact Set.subset_union_left
  have hTor_sub_T : ∀ m j, (S1.t m).torusMap j '' modelPuncturedTorus4D ⊆
      (S1.T m).stage.toThickened.thickening := fun m j => by
    rw [S1.stage1_thickening_eq m]
    exact (Set.subset_iUnion (fun i => (S1.t m).torusMap i '' modelPuncturedTorus4D) j).trans Set.subset_union_right
  have hHi_sub_Tor : ∀ m j, (S1.t m).torusMap j '' sub24TrimHiNeckModel ⊆
      (S1.t m).torusMap j '' modelPuncturedTorus4D := fun _ _ =>
    Set.image_mono sub24TrimHiNeckModel_subset_modelPuncturedTorus4D
  have hSph_disj_K0 : ∀ l : Qv.Q.S.κ,
      Disjoint (Set.range (sph l).sphere.core) (s24cBaseObs Qv K_in ∪ s24cLocalFillUnion S1) := fun l => by
    rw [Set.disjoint_left]; rintro y hy (((hV | hCr) | hP) | hloc)
    · exact Set.disjoint_left.mp (sph l).clear_stage4Obs hy hV
    · rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph l).clear_crescent m) hy hm
    · rcases Set.mem_iUnion.mp (hKin_sub_shell hP) with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph l).clear_parTorusShell m) hy hm
    · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
      cases hk : S1.kind m j with
      | parallelTorus => simp [hk] at hj
      | localFill =>
        simp only [hk] at hj
        exact Set.disjoint_left.mp ((sph l).clear_allLocalFill m j
          (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk])) hy hj
  have hSph_disj_T : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (Set.range (sph l).sphere.core) (S1.T m).stage.toThickened.thickening := fun l m hne => by
    rw [S1.stage1_thickening_eq m, Set.disjoint_left]; rintro y hy (hret | htor)
    · exact Set.disjoint_left.mp ((sph l).clear_foreignRetBase m hne.symm) hy hret
    · rcases Set.mem_iUnion.mp htor with ⟨j, hj⟩
      exact Set.disjoint_left.mp ((sph l).clear_stage1Tor m j) hy hj
  let HiAt (m : Qv.Q.S.κ) : Set M :=
    ⋃ j ∈ (Finset.univ : Finset (Fin (S1.C m).g)).filter (fun j => S1.isParTorus m j),
      (S1.t m).torusMap j '' sub24TrimHiNeckModel
  have hHiAt_cl : ∀ m, IsClosed (HiAt m) := fun m =>
    (Finset.finite_toSet _).isClosed_biUnion fun j _ => hHi_cl m j
  have hHiAt_sub_T : ∀ m, HiAt m ⊆ (S1.T m).stage.toThickened.thickening := fun m => by
    rintro y hy; rcases Set.mem_iUnion₂.mp hy with ⟨j, _, hj⟩
    exact hTor_sub_T m j (hHi_sub_Tor m j hj)
  have hInd : ∀ done : Finset Qv.Q.S.κ, done ⊆ L_fin →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          ((s24cBaseObs Qv K_in ∪ s24cLocalFillUnion S1) ∪
            (⋃ m ∈ L_fin, S1.B.swarmRetainedBase S1.ρ m) ∪
            (⋃ m ∈ done, (S1.T m).stage.toThickened.thickening) ∪
            (⋃ m ∈ L_fin \ done, HiAt m)) ∧
        (∀ m ∈ L_fin \ done, ∀ y ∈ f '' parabLens2D ∩ (S1.T m).stage.toThickened.thickening,
          dist (r p₀) (r y) < (7 / 20 : ℝ) * R) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * R) := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₁₅, hf_cont, hf_bdry, ?_, fun m _ y hy => ?_, fun p hp => ?_⟩
      · rw [Set.disjoint_left]
        rintro y hy ((((hb | hloc) | hret) | hd) | hhi)
        · exact Set.disjoint_left.mp hf_disj hy (Or.inl (Or.inl (hb.imp_right fun hp => hKin_sub_out hp)))
        · exact Set.disjoint_left.mp hf_disj hy (Or.inl (Or.inr hloc))
        · rcases Set.mem_iUnion₂.mp hret with ⟨m, _, hm⟩
          exact Set.disjoint_left.mp hf_disj hy (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
        · simp at hd
        · rcases Set.mem_iUnion₂.mp hhi with ⟨m, _, hm⟩
          rcases Set.mem_iUnion₂.mp hm with ⟨j, hjF, hj⟩
          exact Set.disjoint_left.mp hf_disj hy
            (Or.inl (Or.inl (Or.inr (hHi_in_out m j (Finset.mem_filter.mp hjF).2 hj))))
      · rcases hy.1 with ⟨p, hp, rfl⟩; exact hf_shell p hp
      · exact (hf_shell p hp).trans (by dsimp only [R]; linarith)
    | @insert l s hl_not ih =>
      intro hsub
      have hlL : l ∈ L_fin := hsub (Finset.mem_insert_self l s)
      have hsL : s ⊆ L_fin := fun m hm => hsub (Finset.mem_insert_of_mem hm)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_far, hf_s⟩ := ih hsL
      by_cases hAlready : Disjoint (f '' parabLens2D) (S1.T l).stage.toThickened.thickening
      · refine ⟨f, hf_c, hf_b, ?_, fun m hm => hf_far m (by
            have hmsd := Finset.mem_sdiff.mp hm
            exact Finset.mem_sdiff.mpr ⟨hmsd.1, fun h => hmsd.2 (Finset.mem_insert_of_mem h)⟩), hf_s⟩
        rw [Set.disjoint_left]; rintro y hy (((h0 | hret) | hd) | hhi)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inl h0)))
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inr hret)))
        · rcases Set.mem_iUnion₂.mp hd with ⟨m, hm, hym⟩
          rcases Finset.mem_insert.mp hm with rfl | hms
          · exact Set.disjoint_left.mp hAlready hy hym
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩)))
        · rcases Set.mem_iUnion₂.mp hhi with ⟨m, hm, hym⟩
          have hmsd := Finset.mem_sdiff.mp hm
          exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr
            ⟨m, Finset.mem_sdiff.mpr ⟨hmsd.1, fun h => hmsd.2 (Finset.mem_insert_of_mem h)⟩, hym⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_T⟩ := Set.not_disjoint_iff.mp hAlready
        have hSh := s24c_stage1_localFill_and_sphere_in_shell Qv hLift S1 sph l
          ⟨y₁, Or.inl hy₁_T, hf_far l (Finset.mem_sdiff.mpr ⟨hlL, hl_not⟩) y₁ ⟨hy₁_f, hy₁_T⟩⟩
        let K_far : Set M :=
          (⋃ m ∈ L_fin \ insert l s, (S1.T m).stage.toThickened.thickening) ∩
            {y : M | (7 / 20 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_base_l : Set M :=
          (s24cBaseObs Qv K_in ∪ s24cLocalFillUnion S1) ∪
            (⋃ m ∈ L_fin.erase l, S1.B.swarmRetainedBase S1.ρ m) ∪
            (⋃ m ∈ s, (S1.T m).stage.toThickened.thickening) ∪
            (⋃ m ∈ L_fin \ insert l s, HiAt m) ∪ K_far
        have hKbl_cl : IsClosed K_base_l :=
          (((hK0_cl.union ((L_fin.erase l).finite_toSet.isClosed_biUnion fun m _ => hRet_cl m)).union
            (s.finite_toSet.isClosed_biUnion fun m _ => hT_cl m)).union
            ((L_fin \ insert l s).finite_toSet.isClosed_biUnion fun m _ => hHiAt_cl m)).union
            (((L_fin \ insert l s).finite_toSet.isClosed_biUnion fun m _ => hT_cl m).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
        have hKbl_sub_big : K_base_l ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
          rintro y ((((h0 | hret) | hd) | hhi) | hfar)
          · exact hK0_sub_big h0
          · rcases Set.mem_iUnion₂.mp hret with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hRet_sub_T m hm⟩))
          · rcases Set.mem_iUnion₂.mp hd with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
          · rcases Set.mem_iUnion₂.mp hhi with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hHiAt_sub_T m hm⟩))
          · rcases Set.mem_iUnion₂.mp hfar.1 with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
        have hSph_disj_Kbl : Disjoint (Set.range (sph l).sphere.core) K_base_l := by
          rw [Set.disjoint_left]; rintro y hy ((((h0 | hret) | hd) | hhi) | hfar)
          · exact Set.disjoint_left.mp (hSph_disj_K0 l) hy h0
          · rcases Set.mem_iUnion₂.mp hret with ⟨m, hm, hym⟩
            exact Set.disjoint_left.mp (hSph_disj_T l m (Finset.ne_of_mem_erase hm)) hy (hRet_sub_T m hym)
          · rcases Set.mem_iUnion₂.mp hd with ⟨m, hm, hym⟩
            exact Set.disjoint_left.mp (hSph_disj_T l m (fun h => hl_not (h ▸ hm))) hy hym
          · rcases Set.mem_iUnion₂.mp hhi with ⟨m, hm, hym⟩
            exact Set.disjoint_left.mp (hSph_disj_T l m
              (fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s))) hy (hHiAt_sub_T m hym)
          · rcases Set.mem_iUnion₂.mp hfar.1 with ⟨m, hm, hym⟩
            exact Set.disjoint_left.mp (hSph_disj_T l m
              (fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s))) hy hym
        -- Inner induction over all punctures `j : Fin (S1.C l).g` at corner `l`:
        have hInner : ∀ j_done : Finset (Fin (S1.C l).g),
            ∃ g : Euc 2 → M,
              ContinuousOn g parabLens2D ∧
              (∀ p ∈ parabLensBdry2D, g p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
              Disjoint (g '' parabLens2D)
                (K_base_l ∪ S1.B.swarmRetainedBase S1.ρ l ∪
                  (⋃ j' ∈ j_done, (S1.t l).torusMap j' '' modelPuncturedTorus4D) ∪
                  (⋃ j' ∈ (Finset.univ \ j_done).filter (fun j' => S1.isParTorus l j'),
                    (S1.t l).torusMap j' '' sub24TrimHiNeckModel)) ∧
              (∀ p ∈ parabLens2D, dist (r p₀) (r (g p)) < (2 / 5 : ℝ) * R) := by
          intro j_done
          induction j_done using Finset.induction_on with
          | empty =>
            refine ⟨f, hf_c, hf_b, ?_, hf_s⟩
            rw [Set.disjoint_left]; rintro y hy (((hbl | hrl) | hjd) | hhi)
            · rcases hbl with (((h0 | hret) | hd) | hhi') | hfar
              · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inl h0)))
              · rcases Set.mem_iUnion₂.mp hret with ⟨m, hm, hym⟩
                exact Set.disjoint_left.mp hf_d hy
                  (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_of_mem_erase hm, hym⟩))))
              · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr hd))
              · rcases Set.mem_iUnion₂.mp hhi' with ⟨m, hm, hym⟩
                have hmsd := Finset.mem_sdiff.mp hm
                exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr
                  ⟨m, Finset.mem_sdiff.mpr ⟨hmsd.1, fun h => hmsd.2 (Finset.mem_insert_of_mem h)⟩, hym⟩))
              · rcases Set.mem_iUnion₂.mp hfar.1 with ⟨m, hm, hym⟩
                have hmsd := Finset.mem_sdiff.mp hm
                have hlt := hf_far m
                  (Finset.mem_sdiff.mpr ⟨hmsd.1, fun h => hmsd.2 (Finset.mem_insert_of_mem h)⟩) y ⟨hy, hym⟩
                exact absurd hlt (not_lt.mpr hfar.2)
            · exact Set.disjoint_left.mp hf_d hy
                (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hlL, hrl⟩))))
            · simp at hjd
            · rcases Set.mem_iUnion₂.mp hhi with ⟨j', hj', hyj⟩
              have hjP : S1.isParTorus l j' := (Finset.mem_filter.mp hj').2
              exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr
                ⟨l, Finset.mem_sdiff.mpr ⟨hlL, hl_not⟩,
                  Set.mem_iUnion₂.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ j', hjP⟩, hyj⟩⟩))
          | @insert j js hj_not ihj =>
            obtain ⟨g, hg_c, hg_b, hg_d, hg_s⟩ := ihj
            by_cases hp : S1.isParTorus l j
            · let K_ext : Set M :=
                K_base_l ∪
                  (⋃ j' ∈ js, (S1.t l).torusMap j' '' modelPuncturedTorus4D) ∪
                  (⋃ j' ∈ (Finset.univ \ insert j js).filter (fun j' => S1.isParTorus l j'),
                    (S1.t l).torusMap j' '' sub24TrimHiNeckModel)
              have hKext_cl : IsClosed K_ext :=
                (hKbl_cl.union (js.finite_toSet.isClosed_biUnion fun j' _ => hTor_cl l j')).union
                  ((Finset.finite_toSet _).isClosed_biUnion fun j' _ => hHi_cl l j')
              have hKext_sub_obs : K_ext ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
                rintro y ((hbl | hjs) | hhi)
                · exact hKbl_sub_big hbl
                · rcases Set.mem_iUnion₂.mp hjs with ⟨j', _, hj'⟩
                  exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hTor_sub_T l j' hj'⟩))
                · rcases Set.mem_iUnion₂.mp hhi with ⟨j', _, hj'⟩
                  exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hTor_sub_T l j' (hHi_sub_Tor l j' hj')⟩))
              have hG_ext : Sub24TrimConvexBaseGuard Qv hLift S1 l
                  (Set.range (sph l).sphere.core) (sph l).x_hit.1 K_ext := {
                D_body := (G_base l).D_body
                hDsmall := (G_base l).hDsmall
                S_w := (G_base l).S_w
                hSw_cpt := (G_base l).hSw_cpt
                hSw_conv := (G_base l).hSw_conv
                hSw_sub := (G_base l).hSw_sub
                hPunc_part := (G_base l).hPunc_part
                hPar_disj := (G_base l).hPar_disj
                hBex_miss_sph := (G_base l).hBex_miss_sph
                hx_notS := (G_base l).hx_notS
                hBase_avoid := fun u hu1 huret hunot v hK => by
                  let p0 : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v)
                  have hyT : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
                      (S1.T l).stage.toThickened.thickening :=
                    hRet_sub_T l ⟨handleToEuc4 p0, ⟨p0, fun m => (huret m).le, rfl⟩, rfl⟩
                  rcases hK with (hbl | hjs) | hhi
                  · rcases hbl with ((((hb | hloc) | hret) | hd) | hhi') | hfar
                    · exact (G_base l).hBase_avoid u hu1 huret hunot v
                        (hb.imp_right fun h => hKin_sub_out h)
                    · exact sub24Trim_base_open_disj_localFillUnion S1 hClear.2 l hu1 huret v hloc
                    · rcases Set.mem_iUnion₂.mp hret with ⟨m, hm, hym⟩
                      exact Set.disjoint_left.mp (S1.stage1_pw (Finset.ne_of_mem_erase hm))
                        (hRet_sub_T m hym) hyT
                    · rcases Set.mem_iUnion₂.mp hd with ⟨m, hm, hym⟩
                      have hne : m ≠ l := fun h => hl_not (h ▸ hm)
                      exact Set.disjoint_left.mp (S1.stage1_pw hne) hym hyT
                    · rcases Set.mem_iUnion₂.mp hhi' with ⟨m, hm, hym⟩
                      have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
                      exact Set.disjoint_left.mp (S1.stage1_pw hne) (hHiAt_sub_T m hym) hyT
                    · rcases Set.mem_iUnion₂.mp hfar.1 with ⟨m, hm, hym⟩
                      have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
                      exact Set.disjoint_left.mp (S1.stage1_pw hne) hym hyT
                  · rcases Set.mem_iUnion₂.mp hjs with ⟨j', _, hj'⟩
                    exact sub24Trim_base_open_disj_own_torus S1 l hu1 huret v j' hj'
                  · rcases Set.mem_iUnion₂.mp hhi with ⟨j', _, hj'⟩
                    exact sub24Trim_base_open_disj_own_torus S1 l hu1 huret v j' (hHi_sub_Tor l j' hj')
              }
              have hNeckDisj0 := cdx24P2_strictNeck_disj_baseObs_postGuard (K_par := ∅)
                hFull oc S1 hCar hCr hClear.1 l j hp (Set.disjoint_empty _)
              have hPrefix_ext : ∀ (θ φ : BoundaryS1) (v : ClosedD2),
                  (θ, φ) ∈ torusPunctured2D →
                  ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (9 / 32 : ℝ) ^ 2 →
                  (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ K_ext := by
                intro θ φ v hq hQle hK
                have hn516 : torusThickMap θ.1 φ.1 v.1 ∈ cdx24Neck516Domain :=
                  (cdx24P2_neck516_iff_angular θ φ v).2 ⟨hq, by linarith⟩
                have hyTor : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈
                    (S1.t l).torusMap j '' modelPuncturedTorus4D := ⟨_, hn516.1, rfl⟩
                have hyT : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈
                    (S1.T l).stage.toThickened.thickening := hTor_sub_T l j hyTor
                rcases hK with (hbl | hjs) | hhi
                · rcases hbl with ((((hb | hloc) | hret) | hd) | hhi') | hfar
                  · rcases hb with hb0 | hkin
                    · exact Set.disjoint_left.mp hNeckDisj0 ⟨_, hn516, rfl⟩ (Or.inl hb0)
                    · exact hLo_clear l j hp θ φ v hq hQle hkin
                  · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
                    rcases Set.mem_iUnion.mp hm with ⟨j', hj'⟩
                    cases hk : S1.kind m j' with
                    | parallelTorus => simp [hk] at hj'
                    | localFill =>
                      simp only [hk] at hj'
                      have hnp : ¬ S1.isParTorus m j' := by
                        simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
                      by_cases hml : m = l
                      · subst hml
                        exact Set.disjoint_left.mp (hClear.2.hLoc_disj_own_parTor m j' j hnp hp) hj' hyTor
                      · exact Set.disjoint_left.mp
                          (hClear.2.hLoc_disj_foreign_stage1 m j' l hnp (Ne.symm hml)) hj' hyT
                  · rcases Set.mem_iUnion₂.mp hret with ⟨m, hm, hym⟩
                    exact Set.disjoint_left.mp (S1.stage1_pw (Finset.ne_of_mem_erase hm))
                      (hRet_sub_T m hym) hyT
                  · rcases Set.mem_iUnion₂.mp hd with ⟨m, hm, hym⟩
                    have hne : m ≠ l := fun h => hl_not (h ▸ hm)
                    exact Set.disjoint_left.mp (S1.stage1_pw hne) hym hyT
                  · rcases Set.mem_iUnion₂.mp hhi' with ⟨m, hm, hym⟩
                    have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
                    exact Set.disjoint_left.mp (S1.stage1_pw hne) (hHiAt_sub_T m hym) hyT
                  · rcases Set.mem_iUnion₂.mp hfar.1 with ⟨m, hm, hym⟩
                    have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
                    exact Set.disjoint_left.mp (S1.stage1_pw hne) hym hyT
                · rcases Set.mem_iUnion₂.mp hjs with ⟨j', hj's, hj'⟩
                  have hne : j' ≠ j := fun h => hj_not (h ▸ hj's)
                  exact Set.disjoint_left.mp ((S1.t l).htor_pw hne) hj' hyTor
                · rcases Set.mem_iUnion₂.mp hhi with ⟨j', hj'F, hj'⟩
                  have hne : j' ≠ j := fun h =>
                    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj'F).1).2 (h ▸ Finset.mem_insert_self j js)
                  exact Set.disjoint_left.mp ((S1.t l).htor_pw hne) (hHi_sub_Tor l j' hj') hyTor
              have hSph_ext : Disjoint (Set.range (sph l).sphere.core) K_ext :=
                (hSph_disj_Kbl.union_right
                  (disjoint_iUnion₂_right.mpr fun j' _ => (sph l).clear_stage1Tor l j')).union_right
                  (disjoint_iUnion₂_right.mpr fun j' _ =>
                    ((sph l).clear_stage1Tor l j').mono_right (hHi_sub_Tor l j'))
              have hg_d0 : Disjoint (g '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l) := by
                rw [Set.disjoint_left]; rintro y hy (((hbl | hjs) | hhi) | hrl)
                · exact Set.disjoint_left.mp hg_d hy (Or.inl (Or.inl (Or.inl hbl)))
                · exact Set.disjoint_left.mp hg_d hy (Or.inl (Or.inr hjs))
                · rcases Set.mem_iUnion₂.mp hhi with ⟨j', hj'F, hj'⟩
                  have hj'sd := Finset.mem_sdiff.mp (Finset.mem_filter.mp hj'F).1
                  exact Set.disjoint_left.mp hg_d hy (Or.inr (Set.mem_iUnion₂.mpr
                    ⟨j', Finset.mem_filter.mpr
                      ⟨Finset.mem_sdiff.mpr ⟨hj'sd.1, fun h => hj'sd.2 (Finset.mem_insert_of_mem h)⟩,
                        (Finset.mem_filter.mp hj'F).2⟩, hj'⟩))
                · exact Set.disjoint_left.mp hg_d hy (Or.inl (Or.inl (Or.inr hrl)))
              have hContacts : ∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ, φ) ∈ torusPunctured2D →
                  (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ g '' parabLens2D →
                  ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < (9 / 32 : ℝ) ^ 2 := by
                intro θ φ v _ hmem
                by_contra hge; push Not at hge
                exact Set.disjoint_left.mp hg_d hmem (Or.inr (Set.mem_iUnion₂.mpr
                  ⟨j, Finset.mem_filter.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_not⟩, hp⟩,
                    ⟨_, sub24Trim_mem_hiNeckModel_of_ge hge, rfl⟩⟩))
              obtain ⟨g', hg'_c, hg'_b, hg'_d, hg'_s⟩ :=
                sub24Trim_convex_prefix_parTor_pushdown Qv hLift S1 l j hp (sph l)
                  (β := (9 / 32 : ℝ) ^ 2) (by norm_num) (by norm_num)
                  p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
                  hSh.1 hSh.2.2 hKext_cl hKext_sub_obs hG_ext hPrefix_ext hSph_ext
                  hg_c hg_b hg_d0 (by rintro _ ⟨p, hpL, rfl⟩; exact hg_s p hpL) hContacts
              refine ⟨g', hg'_c, hg'_b, ?_, fun p hpL => hg'_s ⟨p, hpL, rfl⟩⟩
              rw [Set.disjoint_left]; rintro y hy (((hbl | hrl) | hjd) | hhi)
              · exact Set.disjoint_left.mp hg'_d hy (Or.inl (Or.inl (Or.inl (Or.inl hbl))))
              · exact Set.disjoint_left.mp hg'_d hy (Or.inl (Or.inr hrl))
              · rcases Set.mem_iUnion₂.mp hjd with ⟨j', hj', hyj⟩
                rcases Finset.mem_insert.mp hj' with rfl | hj's
                · exact Set.disjoint_left.mp hg'_d hy (Or.inr hyj)
                · exact Set.disjoint_left.mp hg'_d hy
                    (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j', hj's, hyj⟩)))))
              · exact Set.disjoint_left.mp hg'_d hy (Or.inl (Or.inl (Or.inr hhi)))
            · refine ⟨g, hg_c, hg_b, ?_, hg_s⟩
              rw [Set.disjoint_left]; rintro y hy (((hbl | hrl) | hjd) | hhi)
              · exact Set.disjoint_left.mp hg_d hy (Or.inl (Or.inl (Or.inl hbl)))
              · exact Set.disjoint_left.mp hg_d hy (Or.inl (Or.inl (Or.inr hrl)))
              · rcases Set.mem_iUnion₂.mp hjd with ⟨j', hj', hyj⟩
                rcases Finset.mem_insert.mp hj' with rfl | hj's
                · have hloc_j : y ∈ s24cLocalFillUnion S1 := by
                    refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', ?_⟩⟩
                    cases hk : S1.kind l j' with
                    | parallelTorus => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hp
                    | localFill => exact cdx24_localFill_torus_sub_closedBall S1 l j' hp hyj
                  exact Set.disjoint_left.mp hg_d hy
                    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hloc_j))))))))
                · exact Set.disjoint_left.mp hg_d hy (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j', hj's, hyj⟩)))
              · rcases Set.mem_iUnion₂.mp hhi with ⟨j', hj'F, hj'⟩
                have hj'sd := Finset.mem_sdiff.mp (Finset.mem_filter.mp hj'F).1
                exact Set.disjoint_left.mp hg_d hy (Or.inr (Set.mem_iUnion₂.mpr
                  ⟨j', Finset.mem_filter.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨hj'sd.1, fun h => hj'sd.2 (Finset.mem_insert_of_mem h)⟩,
                      (Finset.mem_filter.mp hj'F).2⟩, hj'⟩))
        obtain ⟨g_fin, hgf_c, hgf_b, hgf_d, hgf_s⟩ := hInner Finset.univ
        refine ⟨g_fin, hgf_c, hgf_b, ?_, ?_, hgf_s⟩
        · rw [Set.disjoint_left]; rintro y hy (((h0 | hret) | hd) | hhi)
          · exact Set.disjoint_left.mp hgf_d hy
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0)))))))
          · rcases Set.mem_iUnion₂.mp hret with ⟨m, hm, hym⟩
            by_cases hml : m = l
            · subst hml; exact Set.disjoint_left.mp hgf_d hy (Or.inl (Or.inl (Or.inr hym)))
            · exact Set.disjoint_left.mp hgf_d hy (Or.inl (Or.inl (Or.inl
                (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_erase.mpr ⟨hml, hm⟩, hym⟩))))))))
          · rcases Set.mem_iUnion₂.mp hd with ⟨m, hm, hym⟩
            rcases Finset.mem_insert.mp hm with rfl | hms
            · rw [S1.stage1_thickening_eq m] at hym
              rcases hym with hr | ht
              · exact Set.disjoint_left.mp hgf_d hy (Or.inl (Or.inl (Or.inr hr)))
              · rcases Set.mem_iUnion.mp ht with ⟨j, hj⟩
                exact Set.disjoint_left.mp hgf_d hy
                  (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hj⟩)))
            · exact Set.disjoint_left.mp hgf_d hy (Or.inl (Or.inl (Or.inl
                (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩)))))))
          · exact Set.disjoint_left.mp hgf_d hy
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hhi)))))
        · intro m hm y ⟨hyg, hym⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hgf_d hyg
            (Or.inl (Or.inl (Or.inl (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨m, hm, hym⟩, hge⟩))))
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, _, hf₂_s⟩ := hInd L_fin (Finset.Subset.refl _)
  refine ⟨f₂, hf₂_c, hf₂_b, ?_, hf₂_s⟩
  rw [Set.disjoint_left]; rintro y ⟨p, hp, rfl⟩ ((hb | hT) | hloc)
  · exact Set.disjoint_left.mp hf₂_d ⟨p, hp, rfl⟩ (Or.inl (Or.inl (Or.inl (Or.inl hb))))
  · rcases Set.mem_iUnion.mp hT with ⟨m, hm⟩
    have hmL : m ∈ L_fin :=
      (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (2 / 5)).mem_toFinset.mpr
        ⟨f₂ p, Or.inl hm, (hf₂_s p hp).le⟩
    exact Set.disjoint_left.mp hf₂_d ⟨p, hp, rfl⟩ (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hmL, hm⟩)))
  · exact Set.disjoint_left.mp hf₂_d ⟨p, hp, rfl⟩ (Or.inl (Or.inl (Or.inl (Or.inr hloc))))

end Pass2BFullClear

#print axioms sub24Trim_base_open_disj_own_torus
#print axioms sub24Trim_base_open_disj_localFillUnion
#print axioms sub24Trim_pass2B_clear_all_necks_one

end Poincare4DModern.Core
