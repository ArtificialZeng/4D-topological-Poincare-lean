import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_83_ActualGuardMeridianCaps4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B4A_StraightenedStage1Caps4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical unitInterval
section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- Strict and parallel-seam fringe meridians using an arbitrary
compact selected guard and its actual safe paths; independent of the
legacy radial-box guard structure. -/
lemma cdx24P2_meridian_caps_on_Aext_selected_guard
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (sph_l : S24CRound1SphereOne Qv hLift S1 l ∅)
    (A_guard : Set (Euc 2)) (hGuardCpt : IsCompact A_guard) (hGuardNe : A_guard.Nonempty)
    (hGuardSph : Disjoint
      ((S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 ''
        (({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ∩ A_guard) ×ˢ
          Metric.closedBall (0 : Euc 2) 1))) (Set.range sph_l.sphere.core))
    (hPaths : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j, (S1.δ l).1 j < ‖u-(S1.C l).u j‖) → u ∉ A_guard →
      ∃ γ : C(unitInterval,Euc 2), γ 0 = u ∧ γ 1 = sph_l.x_hit.1 ∧
        ∀ t : unitInterval, ‖γ t‖ < 1 ∧
          (∀ j, (S1.δ l).1 j < ‖γ t-(S1.C l).u j‖) ∧ γ t ∉ A_guard)
    {K_cur U_shell : Set M} (hK_cl : IsClosed K_cur) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint K_cur (Set.range sph_l.sphere.core))
    (hSph_shell : Set.range sph_l.sphere.core ⊆ U_shell)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    {η_out r_nar_eff r_loc δ_seam δ_u ε : ℝ}
    (_hηout0 : 0 < η_out) (_hrnar0 : 0 < r_nar_eff) (hrloc0 : 0 < r_loc) (hδs0 : 0 < δ_seam)
    (_hδu0 : 0 < δ_u) (hε0 : 0 < ε)
    (h2δs_u : 2 * δ_seam ≤ δ_u) (h2δs_out : 2 * δ_seam < η_out) (h2δs_nar : 2 * δ_seam < r_nar_eff)
    (hδs_rad : ∀ j : Fin (S1.C l).g, 2 * δ_seam < (S1.δ l).1 j)
    (hδs_gap : ∀ j m : Fin (S1.C l).g, j ≠ m →
      2 * δ_seam < ‖(S1.C l).u j - (S1.C l).u m‖ - ((S1.δ l).1 j + (S1.δ l).1 m))
    (hF_lt1_notK : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖) →
      u ∉ A_guard →
      (∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j → (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉ K_cur)
    {A_ext_s : Set (Euc 2)} (hAext_cpt : IsCompact A_ext_s)
    (hAext_def : A_ext_s =
      {u : Euc 2 | ‖u‖ ≤ 1 - η_out ∧ r_nar_eff ≤ Metric.infDist u (A_guard) ∧
        (∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j → (S1.δ l).1 j + r_loc ≤ ‖u - (S1.C l).u j‖) ∧
        (∀ j : Fin (S1.C l).g, S1.isParTorus l j → (S1.δ l).1 j - δ_seam ≤ ‖u - (S1.C l).u j‖)})
    (hCth_ok : ∀ u ∈ Metric.cthickening δ_u A_ext_s, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε →
      euc2ProdToEuc4 (u, v) ∈ (S1.B.base l).UF (S1.ρ l) ∧
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) ∈ U_shell ∧
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) ∉ K_cur)
    (hSph_ring : ∀ u ∈ A_ext_s, ∀ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉ Set.range sph_l.sphere.core)
    (hDinj_inj : Set.InjOn ((S1.B.base l).F (S1.ρ l))
      (euc2ProdToEuc4 ''
        ((({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ∪ A_ext_s) ∪
          Metric.cthickening δ_u A_ext_s) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) :
    let A_ret : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
    ∀ x ∈ interior A_ext_s,
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) =
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (x, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer)
          (K_cur ∪ (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 '' ((A_ret ∪ A_ext_s) ×ˢ ClosedD2))) ∧
        Set.range D_mer ⊆ U_shell := by
  intro A_ret
  let F := (S1.B.base l).F (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let B_nar : Set (Euc 2) := A_guard
  have hBnar_cpt : IsCompact B_nar := hGuardCpt
  have hBnar_ne : B_nar.Nonempty := hGuardNe
  have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
  have hF_mem_S1 : ∀ u ∈ A_ret, ∀ v : Euc 2, ‖v‖ ≤ 1 →
      F (euc2ProdToEuc4 (u, v)) ∈ S1.B.swarmRetainedBase S1.ρ l := fun u hu v hv =>
    ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩),
      ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), hu.2, rfl⟩, rfl⟩
  let A_full : Set (Euc 2) := A_ret ∪ A_ext_s
  let K_ring : Set M := F '' (euc2ProdToEuc4 ''
    ({u ∈ A_ext_s | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j} ×ˢ
      Metric.closedBall (0 : Euc 2) 1))
  have hKring_cl : IsClosed K_ring := by
    have hU_cpt : IsCompact {u ∈ A_ext_s | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j} := by
      refine hAext_cpt.of_isClosed_subset (hAext_cpt.isClosed.inter ?_) fun _ h => h.1
      have hEq : {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j} =
          ⋃ j : Fin (S1.C l).g, {u : Euc 2 | ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j} := by ext u; simp
      change IsClosed {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j}
      rw [hEq]
      exact isClosed_iUnion_of_finite fun j => isClosed_le (continuous_id.sub continuous_const).norm continuous_const
    have h1 : IsCompact (euc2ProdToEuc4 '' ({u ∈ A_ext_s | ∃ j : Fin (S1.C l).g,
        ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j} ×ˢ Metric.closedBall (0 : Euc 2) 1)) :=
      (hU_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    refine (h1.image_of_continuousOn (hOK.2.1.continuousOn.mono ?_)).isClosed
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu, _⟩, hv⟩, rfl⟩
    exact (hCth_ok u (Metric.self_subset_cthickening A_ext_s hu) v (by linarith [mem_closedBall_zero_iff.mp hv])).1
  have hSph_disj_ring : Disjoint (Set.range sph_l.sphere.core) K_ring := by
    rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨⟨huE, j, hdj⟩, hv⟩, rfl⟩, rfl⟩
    exact hSph_ring u huE j hdj ⟨v, hv⟩ hy
  have hAfull_sub_S1ring : F '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2)) ⊆
      K_ring ∪ (S1.T l).stage.toThickened.thickening := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨huR | huE, hv⟩, rfl⟩, rfl⟩
    · exact Or.inr (hRet_sub_S1 (hF_mem_S1 u huR v (mem_closedBall_zero_iff.mp hv)))
    · by_cases hret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖
      · have hu1 : ‖u‖ ≤ 1 := by rw [hAext_def] at huE; linarith [huE.1]
        exact Or.inr (hRet_sub_S1 (hF_mem_S1 u ⟨hu1, hret⟩ v (mem_closedBall_zero_iff.mp hv)))
      · push Not at hret; rcases hret with ⟨j, hlt⟩
        exact Or.inl ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨⟨huE, j, hlt.le⟩, hv⟩, rfl⟩, rfl⟩
  have hBnar_miss_sph : Disjoint
      (F '' (euc2ProdToEuc4 '' ((A_ret ∩ B_nar) ×ˢ Metric.closedBall (0 : Euc 2) 1)))
      (Set.range sph_l.sphere.core) := hGuardSph
  have hCap_strict : ∀ u₀ : Euc 2, u₀ ∈ Metric.cthickening δ_u A_ext_s →
      ‖u₀‖ < 1 → u₀ ∉ B_nar →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u₀ - (S1.C l).u j‖) →
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = F (euc2ProdToEuc4 (u₀, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_cur ∪ F '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) ∧
        Set.range D_mer ⊆ U_shell := by
    intro u₀ hu₀C hu₀1 hu₀_notB hu₀_ret
    have hBase_avoid' : ∀ u : Euc 2, ‖u‖ < 1 →
        (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
        u ∉ B_nar → ∀ v : ClosedD2, F (euc2ProdToEuc4 (u, v.1)) ∉ K_cur ∪ K_ring := by
      intro u hu1 huret hunotB v hmem
      rcases hmem with hK | hR
      · exact hF_lt1_notK u hu1 (fun j => (huret j).le) hunotB (fun j _ => huret j) v hK
      · rcases hR with ⟨_, ⟨⟨u', v'⟩, ⟨⟨hu'E, j, hdj⟩, hv'⟩, rfl⟩, hEq⟩
        have hz_eq := hDinj_inj
          ⟨(u', v'), ⟨Or.inl (Or.inr hu'E), mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv'])⟩, rfl⟩
          ⟨(u, v.1), ⟨Or.inl (Or.inl ⟨hu1.le, fun j => (huret j).le⟩), mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp v.2])⟩, rfl⟩
          hEq
        have hu_eq : u' = u := by
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hz_eq
        rw [hu_eq] at hdj; linarith [huret j]
    obtain ⟨γ,hγ0,hγ1,hγ⟩ := hPaths u₀ hu₀1 hu₀_ret hu₀_notB
    have hSmall := sub24_stage1_base_meridian_cap_of_path Qv hLift S1 l sph_l
      hBnar_cpt.isClosed (hK_cl.union hKring_cl) hU_open
      (Disjoint.union_right hSph_avoid.symm hSph_disj_ring)
      hSph_shell hBnar_miss_sph hBase_avoid' (hRet_sub_S1.trans hS1_shell)
      γ hγ0 hγ1 hγ
    have hcap_res := r2b_lift_meridian_cap_radius
      (G_rad := fun s w => F (euc2ProdToEuc4 (u₀, min s (1 + ε) • w.1)))
      (K_bad := K_cur ∪ F '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) (U_shell := U_shell) ?_ hε0 ?_ ?_
    · rcases hcap_res with ⟨D, hDb, hDd, hDs⟩
      exact ⟨D, fun w => by simpa [min_self] using hDb w, hDd, hDs⟩
    · intro ε₁ ε₂ hε₁0 hε₁₂
      have ht_c : Continuous (fun p : unitInterval × BoundaryS1 =>
          min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε)) :=
        ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).min continuous_const)
      have harg : Continuous (fun p : unitInterval × BoundaryS1 =>
          euc2ProdToEuc4 (u₀, min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) • p.2.1)) :=
        euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk (ht_c.smul (continuous_subtype_val.comp continuous_snd)))
      exact hOK.2.1.continuousOn.comp_continuous harg fun p => by
        refine (hCth_ok u₀ hu₀C _ ?_).1
        have hpos_m : 0 ≤ min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) :=
          le_min (by nlinarith [p.1.2.1, p.1.2.2]) (by linarith)
        rw [norm_smul, norm_eq_one_of_boundaryS1 p.2, mul_one, Real.norm_of_nonneg hpos_m]
        exact (min_le_right _ _).trans (by linarith)
    · obtain ⟨ε₀, hε₀0, hD⟩ := hSmall
      refine ⟨min ε₀ ε, lt_min hε₀0 hε0, fun ε' hε'0 hε'le => ?_⟩
      obtain ⟨D, hDb, hDd, hDs⟩ := hD ε' hε'0 (hε'le.trans (min_le_left _ _))
      have hmin_eq : min (1 + ε') (1 + ε) = 1 + ε' := min_eq_left (by linarith [hε'le.trans (min_le_right _ _)])
      refine ⟨D, fun w => by simpa [hmin_eq, F] using hDb w, hDd.mono_right ?_, hDs⟩
      rintro y (hK | hAf)
      · exact Or.inl (Or.inl hK)
      · rcases hAfull_sub_S1ring hAf with hR | hS1
        · exact Or.inl (Or.inr hR)
        · exact Or.inr hS1
    · intro s hs1 hs_le w
      rw [min_eq_left hs_le]
      have hns : ‖s • w.1‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
      have hok := hCth_ok u₀ hu₀C (s • w.1) (by rw [hns]; linarith)
      refine ⟨?_, hok.2.1⟩
      rintro (hK | ⟨_, ⟨⟨u', v'⟩, ⟨hu'f, hv'⟩, rfl⟩, hEq⟩)
      · exact hok.2.2 hK
      · have hz_eq := hDinj_inj
          ⟨(u', v'), ⟨Or.inl hu'f, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv'])⟩, rfl⟩
          ⟨(u₀, s • w.1), ⟨Or.inr hu₀C, mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩
          hEq
        have hv_eq : v' = s • w.1 := by
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hz_eq
        have hv'1 := mem_closedBall_zero_iff.mp hv'
        rw [hv_eq, hns] at hv'1; linarith
  intro x hxInt
  have hxE : x ∈ A_ext_s := interior_subset hxInt
  have hxE' := hAext_def ▸ hxE
  by_cases hstrict : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖x - (S1.C l).u j‖
  · exact hCap_strict x (Metric.self_subset_cthickening A_ext_s hxE) (by linarith [hxE'.1])
      ((hBnar_cpt.isClosed.notMem_iff_infDist_pos hBnar_ne).mpr (by linarith [hxE'.2.1])) hstrict
  · push Not at hstrict
    rcases hstrict with ⟨j, hle⟩
    have hj_par : S1.isParTorus l j := by
      by_contra hnot; linarith [hxE'.2.2.1 j hnot]
    have hdx_lo : (S1.δ l).1 j - δ_seam ≤ ‖x - (S1.C l).u j‖ := hxE'.2.2.2 j hj_par
    have hdx_pos : 0 < ‖x - (S1.C l).u j‖ := by linarith [hδs_rad j]
    let x' : Euc 2 := (S1.C l).u j + (((S1.δ l).1 j + δ_seam) / ‖x - (S1.C l).u j‖) • (x - (S1.C l).u j)
    have hdx' : ‖x' - x‖ ≤ 2 * δ_seam := by
      have hcoef : (((S1.δ l).1 j + δ_seam) / ‖x - (S1.C l).u j‖) - 1 =
          (((S1.δ l).1 j + δ_seam) - ‖x - (S1.C l).u j‖) / ‖x - (S1.C l).u j‖ := by
        field_simp [hdx_pos.ne']
      have hsub : x' - x = ((((S1.δ l).1 j + δ_seam) - ‖x - (S1.C l).u j‖) / ‖x - (S1.C l).u j‖) • (x - (S1.C l).u j) := by
        rw [← hcoef]; dsimp only [x']; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hdx_pos.le),
        div_mul_cancel₀ _ hdx_pos.ne']
      linarith
    have hseg_cth : ∀ t : unitInterval, (1 - (t : ℝ)) • x + (t : ℝ) • x' ∈ Metric.cthickening δ_u A_ext_s := fun t => by
      refine Metric.mem_cthickening_iff.mpr ?_
      have hd : dist ((1 - (t : ℝ)) • x + (t : ℝ) • x') x ≤ δ_u := by
        rw [dist_eq_norm, show (1 - (t : ℝ)) • x + (t : ℝ) • x' - x = (t : ℝ) • (x' - x) by module,
          norm_smul, Real.norm_of_nonneg t.2.1]
        calc (t : ℝ) * ‖x' - x‖ ≤ 1 * (2 * δ_seam) := mul_le_mul t.2.2 hdx' (norm_nonneg _) zero_le_one
          _ ≤ δ_u := by linarith
      exact (Metric.infEDist_le_edist_of_mem hxE).trans (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hd)
    have hx'C : x' ∈ Metric.cthickening δ_u A_ext_s := by simpa using hseg_cth 1
    have hx'1 : ‖x'‖ < 1 := by have := norm_sub_norm_le x' x; linarith [hxE'.1]
    have hx'_notB : x' ∉ B_nar := by
      refine (hBnar_cpt.isClosed.notMem_iff_infDist_pos hBnar_ne).mpr ?_
      have hlip := Metric.infDist_le_infDist_add_dist (x := x) (y := x') (s := B_nar)
      rw [dist_comm, dist_eq_norm] at hlip; linarith [hxE'.2.1]
    have hx'_j : ‖x' - (S1.C l).u j‖ = (S1.δ l).1 j + δ_seam := by
      dsimp only [x']; rw [add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg (by linarith [(S1.C l).size_pos (S1.δ l) j]) hdx_pos.le),
        div_mul_cancel₀ _ hdx_pos.ne']
    have hx'_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖x' - (S1.C l).u m‖ := fun m => by
      by_cases hmj : m = j
      · rw [hmj, hx'_j]; linarith
      · have htri := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) ((S1.C l).u j - x')
        rw [show ((S1.C l).u j - (S1.C l).u m) - ((S1.C l).u j - x') = x' - (S1.C l).u m by abel,
          norm_sub_rev ((S1.C l).u j) x', hx'_j] at htri
        linarith [hδs_gap j m (Ne.symm hmj)]
    obtain ⟨D', hD'b, hD'd, hD's⟩ := hCap_strict x' hx'C hx'1 hx'_notB hx'_ret
    let H_slide : C(unitInterval × BoundaryS1, M) :=
      ⟨fun p => F (euc2ProdToEuc4 ((1 - (p.1 : ℝ)) • x + (p.1 : ℝ) • x', (1 + ε) • p.2.1)), by
        have hu_c : Continuous (fun p : unitInterval × BoundaryS1 => (1 - (p.1 : ℝ)) • x + (p.1 : ℝ) • x') :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
            ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
        have hv_c : Continuous (fun p : unitInterval × BoundaryS1 => (1 + ε) • p.2.1) :=
          (continuous_subtype_val.comp continuous_snd).const_smul (1 + ε)
        exact hOK.2.1.continuousOn.comp_continuous (euc2ProdToEuc4CLM.continuous.comp (hu_c.prodMk hv_c)) fun p =>
          (hCth_ok _ (hseg_cth p.1) ((1 + ε) • p.2.1) (by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 p.2, mul_one]; linarith)).1⟩
    let γ_x : C(BoundaryS1, M) :=
      ⟨fun z => F (euc2ProdToEuc4 (x, (1 + ε) • z.1)), by
        exact hOK.2.1.continuousOn.comp_continuous
          (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk (continuous_subtype_val.const_smul (1 + ε))))
          fun z => (hCth_ok x (Metric.self_subset_cthickening A_ext_s hxE) ((1 + ε) • z.1) (by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 z, mul_one]; linarith)).1⟩
    obtain ⟨D_mer, hDb, hDs⟩ := SwarmV5.swarm_glue_disc_and_boundary_homotopy D' γ_x H_slide
      (fun z => by change F (euc2ProdToEuc4 ((1 - (0 : ℝ)) • x + (0 : ℝ) • x', _)) = _; simp [γ_x])
      (fun z => by change F (euc2ProdToEuc4 ((1 - (1 : ℝ)) • x + (1 : ℝ) • x', _)) = _; simp [hD'b z])
    refine ⟨D_mer, hDb, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
      rcases hDs w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
      · exact Set.disjoint_left.mp hD'd ⟨w', hw'⟩ hK
      · rw [← hEq] at hK
        have hnv : ‖(1 + ε) • z.1‖ = 1 + ε := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 z, mul_one]
        have hok := hCth_ok ((1 - (t : ℝ)) • x + (t : ℝ) • x') (hseg_cth t) ((1 + ε) • z.1) (by rw [hnv]; linarith)
        rcases hK with hKe | ⟨_, ⟨⟨u', v'⟩, ⟨hu'f, hv'⟩, rfl⟩, hEq'⟩
        · exact hok.2.2 hKe
        · have hz_eq := hDinj_inj
            ⟨(u', v'), ⟨Or.inl hu'f, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv'])⟩, rfl⟩
            ⟨((1 - (t : ℝ)) • x + (t : ℝ) • x', (1 + ε) • z.1), ⟨Or.inr (hseg_cth t),
              mem_closedBall_zero_iff.mpr (by rw [hnv]; linarith)⟩, rfl⟩
            hEq'
          have hv_eq : v' = (1 + ε) • z.1 := by
            simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun q => (euc4ToEuc2Prod q).2) hz_eq
          have hv'1 := mem_closedBall_zero_iff.mp hv'
          rw [hv_eq, hnv] at hv'1; linarith
    · rintro _ ⟨w, rfl⟩
      rcases hDs w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
      · exact hD's ⟨w', hw'⟩
      · rw [← hEq]
        exact (hCth_ok ((1 - (t : ℝ)) • x + (t : ℝ) • x') (hseg_cth t) ((1 + ε) • z.1) (by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 z, mul_one]; linarith)).2.1

end
#print axioms cdx24P2_meridian_caps_on_Aext_selected_guard
end Poincare4DModern.Core
