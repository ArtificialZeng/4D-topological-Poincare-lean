import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_02_SeamAndSweepObstacle4D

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

set_option maxHeartbeats 1600000 in
/-- Round-1 version of the straightened Stage-1 path-to-seam meridian construction.
The contraction sphere here is precisely the Round-1 sphere rather than a Stage-2 witness. -/
theorem cdx24_round1_str_torus_cap_path
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (sph_l : S24CRound1SphereOne Qv hLift S1 l ∅)
    (γ : C(unitInterval, BoundaryS1 × BoundaryS1))
    (hγ_mem : ∀ s : unitInterval, γ s ∈ torusPunctured2D)
    (hγ1 : γ 1 ∈ torusPuncturedBdry)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range sph_l.sphere.core) K_ext)
    (hSph_shell : Set.range sph_l.sphere.core ⊆ U_shell)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_ext →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hγ_avoid : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∉ K_ext) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  obtain ⟨Φ, ε_max, hεmax0, _, hΦ_snd, hΦ_out, hΦ_iff, _hBall_in, _hpres_A, hpres_lt1, hpres_ret,
    hΦ_Kret, _, _, _, _, _, _hImg_eq⟩ :=
    r2b_stage1_str_baseChart Qv hLift ownProbe S1 hS1_own l
  let z_s : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨γ 1, hγ1⟩
  let u_s : Euc 2 := (S1.C l).u j + (S1.δ l).1 j • z_s.1
  have hz1 : ‖z_s.1‖ = 1 := norm_eq_one_of_boundaryS1 z_s
  have hstrip_out_ball : ∀ t : ℝ, 0 ≤ t → t ≤ ownProbe.δ₀ l / 2 →
      u_s + t • z_s.1 ∉ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := fun t ht0 htt hb => by
    have hd : ‖(u_s + t • z_s.1) - (ownProbe.x₀ l).1‖ < 3 * ownProbe.δ₀ l := by
      simpa [Metric.mem_ball, dist_eq_norm] using hb
    have htri := norm_sub_norm_le ((ownProbe.x₀ l).1 - (S1.C l).u j) (((S1.δ l).1 j + t) • z_s.1)
    rw [show ((ownProbe.x₀ l).1 - (S1.C l).u j) - ((S1.δ l).1 j + t) • z_s.1 =
        (ownProbe.x₀ l).1 - (u_s + t • z_s.1) by dsimp only [u_s]; module,
        norm_sub_rev (ownProbe.x₀ l).1 (u_s + t • z_s.1),
        norm_smul, Real.norm_of_nonneg (by linarith [(S1.C l).size_pos (S1.δ l) j]),
        hz1, mul_one] at htri
    linarith [ownProbe.hx₀_punc l j, ((S1.δ l).2 j).2, ownProbe.hδ₀_pos l]
  have hus_lt1 : ‖u_s‖ < 1 := by
    have := norm_add_le ((S1.C l).u j) ((S1.δ l).1 j • z_s.1)
    rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, hz1, mul_one] at this
    linarith [(S1.C l).size_in (S1.δ l) j]
  have hus_other : ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u_s - (S1.C l).u m‖ := fun m hmj => by
    have hgap := (S1.C l).size_gap (S1.δ l) hmj
    have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((S1.δ l).1 j • z_s.1)
    rw [show ((S1.C l).u m - (S1.C l).u j) - (S1.δ l).1 j • z_s.1 = (S1.C l).u m - u_s by dsimp only [u_s]; abel,
        norm_sub_rev ((S1.C l).u m) u_s, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, hz1, mul_one] at htri; linarith
  let m_other : ℝ :=
    if h : (Finset.univ.filter (· ≠ j)).Nonempty then
      ((Finset.univ.filter (· ≠ j)).image fun m => ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m).min' (h.image _)
    else 1
  have hmo0 : 0 < m_other := by
    dsimp only [m_other]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨m, hmF, rfl⟩
      linarith [hus_other m (Finset.mem_filter.mp hmF).2]
    · exact zero_lt_one
  let t_cap : ℝ := min (ownProbe.δ₀ l / 2) (min ((1 - ‖u_s‖) / 2) (m_other / 2))
  have htcap0 : 0 < t_cap := lt_min (half_pos (ownProbe.hδ₀_pos l)) (lt_min (by linarith) (half_pos hmo0))
  have hsp_eq : ((S1.t l).seamParam j z_s).1 = γ 1 := congrArg Subtype.val (((S1.t l).seamParam j).apply_symm_apply _)
  obtain ⟨t₀, ε_s, ht₀0, ht₀_le, hεs0, hu₀_lt1, hu₀_ret, hBridge⟩ :=
    r2b_stage1_seam_strip_bridge Qv hLift S1 l j hγ1 hK_cl hU_open htcap0 (fun t ht0 htt v => by
      have hout := hstrip_out_ball t ht0 (htt.trans (min_le_left _ _))
      have hfix : Φ.toEquiv (euc2ProdToEuc4 (u_s + t • z_s.1, v.1)) = euc2ProdToEuc4 (u_s + t • z_s.1, v.1) :=
        hΦ_out _ _ fun h => hout h.1
      by_cases h0 : t = 0
      · subst h0; simp only [zero_smul, add_zero]
        have heq : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s, v.1)) =
            (S1.t l).torusMap j (torusThickMap (γ 1).1.1 (γ 1).2.1 v.1) := by
          rw [show (γ 1).1.1 = ((S1.t l).seamParam j z_s).1.1.1 from congrArg (fun p => p.1.1) hsp_eq.symm,
              show (γ 1).2.1 = ((S1.t l).seamParam j z_s).1.2.1 from congrArg (fun p => p.2.1) hsp_eq.symm]
          exact (S1.t l).hseam_glue j ⟨(⟨z_s.1, Metric.sphere_subset_closedBall z_s.2⟩, v), z_s.2⟩
        change (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s, v.1)) ∉ K_ext ∧
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s, v.1)) ∈ U_shell
        rw [heq]; refine ⟨hγ_avoid 1 v, hS1_shell ?_⟩
        rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, _, ⟨(γ 1, v), ⟨hγ_mem 1, trivial⟩, rfl⟩, rfl⟩)
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
        have hnt : ‖t • z_s.1‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht0, hz1, mul_one]
        have hlt1 : ‖u_s + t • z_s.1‖ < 1 := by
          linarith [norm_add_le u_s (t • z_s.1), htt.trans ((min_le_right _ _).trans (min_le_left _ _))]
        have hret : ∀ m, (S1.δ l).1 m < ‖u_s + t • z_s.1 - (S1.C l).u m‖ := fun m => by
          by_cases hmj : m = j
          · subst hmj; rw [show u_s + t • z_s.1 - (S1.C l).u m = ((S1.δ l).1 m + t) • z_s.1 by dsimp only [u_s]; module,
              norm_smul, Real.norm_of_nonneg (by linarith [(S1.C l).size_pos (S1.δ l) m]), hz1, mul_one]; linarith
          · have hne : (Finset.univ.filter (· ≠ j)).Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj⟩⟩
            have hle : m_other ≤ ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m := by
              dsimp only [m_other]; simp only [hne, ↓reduceDIte]
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun m => ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmj⟩))
            have htri := norm_sub_norm_le (u_s - (S1.C l).u m) (-(t • z_s.1))
            rw [sub_neg_eq_add, norm_neg, hnt, show u_s - (S1.C l).u m + t • z_s.1 = u_s + t • z_s.1 - (S1.C l).u m by abel] at htri
            linarith [htt.trans ((min_le_right _ _).trans (min_le_right _ _))]
        refine ⟨fun hK => ?_, hS1_shell ?_⟩
        · have hns := hBase_avoid_noOwn _ hlt1 hret v hK
          rw [← hfix] at hns
          have heq := (hΦ_iff _ v.1 hlt1.le (by linarith [mem_closedBall_zero_iff.mp v.2])).mp hns
          exact hout (heq ▸ Metric.mem_ball_self (by linarith [ownProbe.hδ₀_pos l]))
        · rw [S1.stage1_thickening_eq l]; left
          exact ⟨handleToEuc4 (⟨_, mem_closedBall_zero_iff.mpr hlt1.le⟩, v),
            ⟨(⟨_, mem_closedBall_zero_iff.mpr hlt1.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩)
  let u₀ := u_s + t₀ • z_s.1
  have hu₀_out : u₀ ∉ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) :=
    hstrip_out_ball t₀ ht₀0.le (ht₀_le.trans (min_le_left _ _))
  have hu₀_ne : u₀ ≠ (ownProbe.x₀ l).1 := fun he =>
    hu₀_out (he ▸ Metric.mem_ball_self (by linarith [ownProbe.hδ₀_pos l]))
  have hdecomp : ∀ z : Euc4, z = euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) := fun z => by
    ext i; fin_cases i <;> rfl
  have hf_snd : ∀ u v : Euc 2, euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := fun u v => by
    ext i; fin_cases i <;> rfl
  obtain ⟨ε_b, hεb0, hBaseCap⟩ := s24c_stage1_straightened_base_meridian_cap Qv hLift ownProbe S1 hS1_own l sph_l
    Φ ε_max hεmax0 hΦ_snd hΦ_out hΦ_iff hΦ_Kret hK_cl hU_open hSph_avoid hSph_shell
    (fun u hu hret hne v hK => by
      have hv1 := mem_closedBall_zero_iff.mp v.2
      have hΦ_eq : Φ.toEquiv (euc2ProdToEuc4 (u, v.1)) =
          euc2ProdToEuc4 (euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))), v.1) := by
        have h := hdecomp (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))); rwa [hΦ_snd, hf_snd] at h
      have hns : ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv) (euc2ProdToEuc4 (u, v.1)) ∈
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := by
        change (S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))) ∈ _ at hK ⊢
        rw [hΦ_eq] at hK ⊢
        exact hBase_avoid_noOwn _ ((hpres_lt1 u v.1 hv1).mp hu) ((hpres_ret u v.1 hv1).mp hret) v hK
      exact hne ((hΦ_iff u v.1 hu.le (by linarith)).mp hns))
    (by rw [S1.stage1_thickening_eq l] at hS1_shell; exact Set.subset_union_left.trans hS1_shell)
    hu₀_lt1 hu₀_ret hu₀_ne
  obtain ⟨ε_self, hεself0, _, hself⟩ := r2b_stage1_torus_normal_shell_avoids_self Qv hLift S1 l j
  let K_γ : Set Euc4 := (fun p : unitInterval × ClosedD2 => torusThickMap (γ p.1).1.1 (γ p.1).2.1 p.2.1) '' Set.univ
  have hKγ_cpt : IsCompact K_γ := isCompact_univ.image (s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
      (continuous_subtype_val.comp continuous_snd))))
  obtain ⟨r_γ, hrγ0, hrγ_sub⟩ := hKγ_cpt.exists_thickening_subset_open
    (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
      (hU_open.inter hK_cl.isOpen_compl))
    (by rintro _ ⟨⟨s, v⟩, _, rfl⟩
        have hmod : torusThickMap (γ s).1.1 (γ s).2.1 v.1 ∈ modelPuncturedTorus4D :=
          ⟨(γ s, v), ⟨hγ_mem s, trivial⟩, rfl⟩
        exact ⟨(S1.t l).htor_dom j hmod, hS1_shell (by
          rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, _, hmod, rfl⟩)),
          hγ_avoid s v⟩)
  refine ⟨min (min ε_s ε_b) (min ε_self r_γ), lt_min (lt_min hεs0 hεb0) (lt_min hεself0 hrγ0),
    fun ε hε0 hεle => ?_⟩
  obtain ⟨H_br, hHbr0, hHbr1, hHbr_d, hHbr_s⟩ := hBridge ε hε0 (hεle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨D_b, hDb_bdry, hDb_d, hDb_s⟩ := hBaseCap ε hε0 (hεle.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hε_self : ε ≤ ε_self := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_rγ : ε ≤ r_γ := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
  let H_path : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => (S1.t l).torusMap j (torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε) • p.2.1)),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         (((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
           (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (hself (γ p.1) (hγ_mem p.1) p.2 ε hε0 hε_self).1⟩
  obtain ⟨H_all, hHa0, hHa1, hHa_sub⟩ := r2b_homotopy_trans H_path H_br (fun w => (hHbr0 w).symm)
  let γ_in : C(BoundaryS1, M) := ⟨fun w => H_path (0, w),
    H_path.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨D_tor, hDt_b, hDt_s⟩ := swarm_glue_disc_and_boundary_homotopy D_b γ_in H_all
    (fun w => hHa0 w) (fun w => by
      rw [hHa1 w, hHbr1 w, hDb_bdry w]
      change (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u₀, (1 + ε) • w.1)) =
        (S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u₀, (1 + ε) • w.1)))
      rw [hΦ_out u₀ ((1 + ε) • w.1) fun h => hu₀_out h.1])
  have hp_ok : ∀ s w, H_path (s, w) ∈ U_shell ∧ H_path (s, w) ∉ K_ext := fun s w => by
    have hwn := norm_eq_one_of_boundaryS1 w
    have hth : torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1) ∈ Metric.thickening r_γ K_γ :=
      Metric.mem_thickening_iff.mpr ⟨torusThickMap (γ s).1.1 (γ s).2.1 w.1,
        ⟨(s, ⟨w.1, mem_closedBall_zero_iff.mpr hwn.le⟩), trivial, rfl⟩, by
          unfold torusThickMap
          refine (s24c_euc2Prod_dist_le _ _ _ _).trans_lt ?_
          have h0 : dist ((1 + (1 / 4 : ℝ) * ((1 + ε) • w.1) 0) • (γ s).1.1)
              ((1 + (1 / 4 : ℝ) * w.1 0) • (γ s).1.1) ≤ (1 / 4 : ℝ) * ε := by
            rw [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_one_of_boundaryS1, mul_one, Real.norm_eq_abs,
                show (1 + (1 / 4 : ℝ) * ((1 + ε) • w.1) 0) - (1 + (1 / 4 : ℝ) * w.1 0) = (1 / 4) * ε * w.1 0 by
                  simp [PiLp.smul_apply]; ring,
                abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 4) * ε)]
            have hw0 : |w.1 0| ≤ 1 := by simpa [Real.norm_eq_abs, hwn] using PiLp.norm_apply_le w.1 0
            nlinarith
          have h1 : dist ((1 + (1 / 4 : ℝ) * ((1 + ε) • w.1) 1) • (γ s).2.1)
              ((1 + (1 / 4 : ℝ) * w.1 1) • (γ s).2.1) ≤ (1 / 4 : ℝ) * ε := by
            rw [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_one_of_boundaryS1, mul_one, Real.norm_eq_abs,
                show (1 + (1 / 4 : ℝ) * ((1 + ε) • w.1) 1) - (1 + (1 / 4 : ℝ) * w.1 1) = (1 / 4) * ε * w.1 1 by
                  simp [PiLp.smul_apply]; ring,
                abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 4) * ε)]
            have hw1 : |w.1 1| ≤ 1 := by simpa [Real.norm_eq_abs, hwn] using PiLp.norm_apply_le w.1 1
            nlinarith
          linarith⟩
    exact (hrγ_sub hth).2
  refine ⟨D_tor, hDt_b, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
    rcases hDt_s w with ⟨w', hw'⟩ | ⟨p, hEq⟩
    · exact Set.disjoint_left.mp hDb_d ⟨w', hw'⟩ hK
    · rcases hHa_sub ⟨p, rfl⟩ with ⟨⟨s, z⟩, hE⟩ | ⟨q, hE⟩
      · rcases (hE.trans hEq) ▸ hK with hKe | hS1
        · exact (hp_ok s z).2 hKe
        · exact (hself (γ s) (hγ_mem s) z ε hε0 hε_self).2 hS1
      · exact Set.disjoint_left.mp hHbr_d ⟨q, hE.trans hEq⟩ hK
  · rintro _ ⟨w, rfl⟩
    rcases hDt_s w with ⟨w', hw'⟩ | ⟨p, hEq⟩
    · exact hDb_s ⟨w', hw'⟩
    · rcases hHa_sub ⟨p, rfl⟩ with ⟨⟨s, z⟩, hE⟩ | ⟨q, hE⟩
      · exact (hE.trans hEq) ▸ (hp_ok s z).1
      · exact hHbr_s ⟨q, hE.trans hEq⟩


end
#print axioms cdx24_round1_str_torus_cap_path
end Poincare4DModern.Core
