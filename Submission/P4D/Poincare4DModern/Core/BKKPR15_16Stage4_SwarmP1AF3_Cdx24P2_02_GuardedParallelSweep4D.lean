import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_01_GuardedObstacleSplit4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1800000 in
/-- Single actual-sweep parallel torus step follows from the geometric two-wall preclear. -/
theorem cdx24P2_guardedParStep_of_separated_guard
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    {K_par : Set M}
    (hPar_cl : IsClosed K_par)
    (hPar_sub : K_par ⊆ s24cParTorusShellUnion Qv)
    (hPar_ret : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) K_par)
    (hPar_tor : ∀ l j, S1.isParTorus l j →
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_par) :
    Cdx24ParTorSweepStepGuarded η_fill Qv hLift S1 sph K_par := by
  classical
  intro l j hpar p₀ ρ_c Φ_col hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell hS1_shell hSph_shell
    K_ext hK_cl hBase_sub hK_sub hK_sph hK_ret hK_tor f hf_cont hf_bdry hf_disj hf_shell
  have hClear := hClearV3.1.1
  obtain ⟨ownProbe, hS1_own⟩ := hClearV3.1.2.2.2
  have hCL := hClearV3.2
  obtain ⟨K_avoid, hKavoid_cl, hKavoid_tor, hKext_eq⟩ :=
    cdx24P2_exact_guarded_sweep_obstacle_split Qv hLift hFull hCr_sub S1 hClear hCL l j hpar
      hPar_cl (hPar_tor l j hpar) hK_cl hBase_sub hK_sub hK_ret hK_tor
  let K_pref := K_avoid ∪ S1.B.swarmRetainedBase S1.ρ l
  have hKpref_eq : K_ext ∪ S1.B.swarmRetainedBase S1.ρ l = K_pref ∪ v0AllCapBdy Qv := by
    rw [hKext_eq]
    ext y
    simp only [K_pref, Set.mem_union]
    tauto
  have hKpref_cl : IsClosed K_pref :=
    hKavoid_cl.union (s31c_retainedBase_isCompact Qv hLift S1 l).isClosed
  have hKext_sub_big : K_ext ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
    intro y hy
    rcases hK_sub hy with (hb | ht) | hl
    · exact Or.inl (Or.inl (hb.imp_right fun h => hPar_sub h))
    · exact Or.inl (Or.inr ht)
    · exact Or.inr hl
  have hRet_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
  have hTor_S1 : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆
      (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]
    exact fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  have hΦ_disj_S1 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (S1.T l).stage.toThickened.thickening :=
    hΦ_disj.mono_right (fun y hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩)))
  have hΦ_disj_pref : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (K_pref ∪ v0AllCapBdy Qv) :=
    hKpref_eq ▸ ((hΦ_disj.mono_right hKext_sub_big).union_right (hΦ_disj_S1.mono_right hRet_S1))
  have hKret_empty : K_ext ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
      s24cBaseObs Qv ∅ ∪ s24cLocalFillAt S1 l ∪
        ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j},
          (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D := by
    rintro y hy
    rcases hK_ret hy with ((hb | hp) | hLoc) | hPrev
    · exact Or.inl (Or.inl (Or.inl hb))
    · exact False.elim (Set.disjoint_left.mp (hPar_ret l) hy.2 hp)
    · exact Or.inl (Or.inr hLoc)
    · exact Or.inr hPrev
  have hKext_base := cdx24_round1_strict_base_avoid_noOwn Qv hLift outCaps probe
    hCar_sub hProbe_sub hCr_sub S1 hClear hCL l j hKret_empty
  cases hk : S1.kind l j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
    obtain ⟨α₁, α_s, ε_w, hα₁0, hα₁lt, hαs_lt, hεw0, _, hWallFree,
      fw, hfw_c, hfw_b, hfw_d, hfw_s, hfw_noWall⟩ :=
      cdx24_twoWallPreclear_uncond Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint S1 hClear.2.2.1
        hClearV3.1.2.1 l j m sgn α ρ hα hρ0 hρ hA hB hk
        (c := 2 / 5) (L := 1 / 12) (by norm_num) (by norm_num) (by norm_num)
        (s24c_r1SlabClear_lipschitz η_fill) hKpref_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
        hΦ_disj_pref (hΦ_disj_S1.mono_right hTor_S1) hΦ_shell hf_cont hf_bdry
        (hKpref_eq ▸ hf_disj) hf_shell
        (fun θ φ v hQ => by
          have hQ' : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by linarith
          have hmem : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈
              (S1.t l).torusMap j '' modelPuncturedTorus4D :=
            ⟨_, ⟨((θ, φ), v), ⟨hQ'.le, Set.mem_univ _⟩, rfl⟩, rfl⟩
          refine ⟨?_, hS1_shell (hTor_S1 hmem)⟩
          rintro (hK | hR)
          · exact Set.disjoint_left.mp hKavoid_tor hmem hK
          · exact cdx24_torus_strictQ_disj_retainedBase Qv hLift S1 l j hQ' v hR)
    have hfw_s' : fw '' parabLens2D ⊆
        {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
      rintro y ⟨p, hp, hEq⟩
      change dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)
      rw [← hEq]
      exact hfw_s p hp
    obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ :=
      cdx24_round1_torus_finish_after_walls Qv hLift ownProbe S1 hS1_own l j (sph l) p₀
        hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell hS1_shell hSph_shell
        hKavoid_cl hKext_eq hKavoid_tor hKext_sub_big hK_sph.symm hKext_base
        hα₁0 hα₁lt hαs_lt hεw0 hWallFree (fw := fw) hfw_c hfw_b (hKpref_eq.symm ▸ hfw_d)
        hfw_s' hfw_noWall
    exact ⟨f', hf'_c, hf'_b, hf'_d, fun p hp => hf'_s ⟨p, hp, rfl⟩⟩
end

#print axioms cdx24P2_guardedParStep_of_separated_guard
end Poincare4DModern.Core
