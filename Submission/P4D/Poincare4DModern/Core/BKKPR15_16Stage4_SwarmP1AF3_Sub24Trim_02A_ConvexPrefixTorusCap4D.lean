import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06C1_ConvexDiscPathAndMeridianCap4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_21_PrefixContactMargins4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_56_ConvexGuardSafePaths4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Module 02A: Convex-Guarded Along-Path Torus Meridian Cap
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_02A_ConvexPrefixTorusCap4D`)

Eliminates the obstructed `hParRet : Disjoint (S1.B.swarmRetainedBase S1.ρ l) K_par` premise
(and removes all `ownProbe` / graph-shear `Φ` requirements!) from `Cdx24_03.cdx24_round1_str_torus_cap_path`
and `Cdx24P2_20.cdx24P2_guarded_prefixNeck_meridian`:

- `Sub24TrimConvexBaseGuard`: compact convex guard `S_w ⊆ closedBall 0 r_box` inside an embedded
  disc `D_body : EmbeddedDisc2D` (`r_box < r_ring < 1`) such that raw `(S1.B.base l).F (S1.ρ l)`
  avoids `K_ext` outside `D_body.φ '' S_w` and avoids `sph_l` over `D_body.φ '' S_w`.
- `sub24Trim_convex_torus_cap_path`: slides a meridian cap from any continuous path `γ` on
  `torusPunctured2D` ending on `torusPuncturedBdry` across the seam strip into the retained base
  using `Sub24_06C1.sub24_stage1_base_meridian_cap_avoid_convex` (zero `hParRet`, zero `Φ`!).
- `sub24Trim_convex_prefixNeck_meridian`: specializes to `Cdx24P2_19.cdx24P2_monotoneNeck_path`
  for any strict-neck chord parameter `1 / 4 ≤ ‖q‖ < 5 / 16` with `‖q‖ ^ 2 ≤ β`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical unitInterval

section ConvexTorusPathCap

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Convex-disc retained-base guard at corner `l`: allows `K_ext` to meet `retainedBase l` inside
`D_body.φ '' S_w` (e.g., `K_nar_in` / `K_nar_out` / `K_hi_all`!), requiring only that raw
`(S1.B.base l).F (S1.ρ l)` avoids `K_ext` outside `D_body.φ '' S_w` and misses `sph_l` over
`D_body.φ '' S_w`. -/
structure Sub24TrimConvexBaseGuard
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (sphCore : Set M) (x_hit : Euc 2)
    (K_ext : Set M) : Type where
  D_body : EmbeddedDisc2D
  hDsmall : D_body.openImg ⊆ Metric.ball (0 : Euc 2) (7 / 16)
  S_w : Set (Euc 2)
  hSw_cpt : IsCompact S_w
  hSw_conv : Convex ℝ S_w
  hSw_sub : S_w ⊆ Metric.closedBall (0 : Euc 2) (1 / 2)
  hPunc_part : ∀ j : Fin (S1.C l).g,
    Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ⊆ D_body.φ '' S_w ∨
    Disjoint (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j)) (D_body.φ '' S_w)
  hPar_disj : ∀ j : Fin (S1.C l).g, S1.isParTorus l j →
    Disjoint (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j)) (D_body.φ '' S_w)
  hBex_miss_sph : Disjoint
    ((S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 ''
      (({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ∩
        (D_body.φ '' S_w)) ×ˢ Metric.closedBall (0 : Euc 2) 1)))
    sphCore
  hBase_avoid : ∀ u : Euc 2, ‖u‖ < 1 →
    (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
    u ∉ D_body.φ '' S_w →
    ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉ K_ext
  hx_notS : x_hit ∉ D_body.φ '' S_w

/-- Monotonicity of `Sub24TrimConvexBaseGuard` under shrinking `K_ext' ⊆ K_ext`. -/
def Sub24TrimConvexBaseGuard.mono
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {l : Qv.Q.S.κ} {sphCore : Set M} {x_hit : Euc 2}
    {K_ext K_ext' : Set M}
    (G : Sub24TrimConvexBaseGuard Qv hLift S1 l sphCore x_hit K_ext)
    (hSub : K_ext' ⊆ K_ext) :
    Sub24TrimConvexBaseGuard Qv hLift S1 l sphCore x_hit K_ext' where
  D_body := G.D_body
  hDsmall := G.hDsmall
  S_w := G.S_w
  hSw_cpt := G.hSw_cpt
  hSw_conv := G.hSw_conv
  hSw_sub := G.hSw_sub
  hPunc_part := G.hPunc_part
  hPar_disj := G.hPar_disj
  hBex_miss_sph := G.hBex_miss_sph
  hBase_avoid := fun u hu hret hnot v hk => G.hBase_avoid u hu hret hnot v (hSub hk)
  hx_notS := G.hx_notS

/-- Partitioned convex-guard Stage-1 base meridian cap (handles arbitrary dummy punctures inside `S_w`). -/
lemma sub24Trim_stage1_base_meridian_cap_avoid_partitioned
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (sph_l : S24CRound1SphereOne Qv hLift S1 l ∅)
    (D_body : EmbeddedDisc2D) (hDsmall : D_body.openImg ⊆ Metric.ball (0 : Euc 2) (7 / 16))
    {S_w : Set (Euc 2)} (hSw_cpt : IsCompact S_w) (hSw_conv : Convex ℝ S_w)
    (hSw_sub : S_w ⊆ Metric.closedBall (0 : Euc 2) (1 / 2))
    (hPunc_part : ∀ j : Fin (S1.C l).g,
      Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ⊆ D_body.φ '' S_w ∨
      Disjoint (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j)) (D_body.φ '' S_w))
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range sph_l.sphere.core) K_ext)
    (hSph_shell : Set.range sph_l.sphere.core ⊆ U_shell)
    (hBex_miss_sph : Disjoint
      ((S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 ''
        (({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ∩
          (D_body.φ '' S_w)) ×ˢ Metric.closedBall (0 : Euc 2) 1)))
      (Set.range sph_l.sphere.core))
    (hBase_avoid : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      u ∉ D_body.φ '' S_w →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉ K_ext)
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell)
    (hx_notS : sph_l.x_hit.1 ∉ D_body.φ '' S_w)
    {u₀ : Euc 2} (hu₀_lt1 : ‖u₀‖ < 1)
    (hu₀_ret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u₀ - (S1.C l).u j‖)
    (hu₀_notS : u₀ ∉ D_body.φ '' S_w) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_base : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_base (boundaryS1ToD2 z) =
            (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u₀, (1 + ε) • z.1))) ∧
          Disjoint (Set.range D_base) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_base ⊆ U_shell := by
  have hBex_cl : IsClosed (D_body.φ '' S_w) :=
    (hSw_cpt.image_of_continuousOn (D_body.cd_φ.continuousOn.mono
      (hSw_sub.trans (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 2))))).isClosed
  obtain ⟨α, hα0, hα1, hα_good⟩ :=
    cdx24P2_path_avoiding_partitioned_guard D_body hDsmall hSw_cpt hSw_conv hSw_sub
      (S1.C l).u (S1.δ l).1 ((S1.C l).size_pos (S1.δ l)) ((S1.C l).size_in (S1.δ l))
      ((S1.C l).size_gap (S1.δ l)) hPunc_part hu₀_lt1 (mem_ball_zero_iff.mp sph_l.x_hit_open)
      hu₀_ret sph_l.x_hit_ret hu₀_notS hx_notS
  exact sub24_stage1_base_meridian_cap_of_path Qv hLift S1 l sph_l hBex_cl hK_cl hU_open
    hSph_avoid hSph_shell hBex_miss_sph hBase_avoid hRet_shell α hα0 hα1 hα_good

set_option maxHeartbeats 1600000 in
/-- **Convex-Guarded Along-Path Round-1 Torus Meridian Cap (`sub24Trim_convex_torus_cap_path`)**:
Constructs a meridian cap at `γ 0` avoiding `K_ext ∪ (S1.T l).stage.toThickened.thickening`
inside open `U_shell`, directly using `Sub24_06C1.sub24_stage1_base_meridian_cap_avoid_convex`
(NO `ownProbe`, NO graph shear `Φ`, NO `hParRet`!). -/
theorem sub24Trim_convex_torus_cap_path
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hPar : S1.isParTorus l j)
    (sph_l : S24CRound1SphereOne Qv hLift S1 l ∅)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (G : Sub24TrimConvexBaseGuard Qv hLift S1 l (Set.range sph_l.sphere.core) sph_l.x_hit.1 K_ext)
    (γ : C(unitInterval, BoundaryS1 × BoundaryS1))
    (hγ_mem : ∀ s : unitInterval, γ s ∈ torusPunctured2D)
    (hγ1 : γ 1 ∈ torusPuncturedBdry)
    (hSph_avoid : Disjoint (Set.range sph_l.sphere.core) K_ext)
    (hSph_shell : Set.range sph_l.sphere.core ⊆ U_shell)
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
  let z_s : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨γ 1, hγ1⟩
  let u_s : Euc 2 := (S1.C l).u j + (S1.δ l).1 j • z_s.1
  have hz1 : ‖z_s.1‖ = 1 := norm_eq_one_of_boundaryS1 z_s
  have hSw_img_cl : IsClosed (G.D_body.φ '' G.S_w) :=
    (G.hSw_cpt.image_of_continuousOn (G.D_body.cd_φ.continuousOn.mono
      (G.hSw_sub.trans (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 2))))).isClosed
  have hus_notS : u_s ∉ G.D_body.φ '' G.S_w := by
    intro hmem
    have hmem_ball : u_s ∈ Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖(S1.C l).u j + (S1.δ l).1 j • z_s.1 - (S1.C l).u j‖ ≤ (S1.δ l).1 j
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le,
        hz1, mul_one]
    exact Set.disjoint_left.mp (G.hPar_disj j hPar) hmem_ball hmem
  obtain ⟨r_sw, hrsw0, hrsw_sub⟩ :=
    Metric.isOpen_iff.mp hSw_img_cl.isOpen_compl u_s hus_notS
  have hus_lt1 : ‖u_s‖ < 1 := by
    have := norm_add_le ((S1.C l).u j) ((S1.δ l).1 j • z_s.1)
    rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, hz1, mul_one] at this
    linarith [(S1.C l).size_in (S1.δ l) j]
  have hus_other : ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u_s - (S1.C l).u m‖ := fun m hmj => by
    have hgap := (S1.C l).size_gap (S1.δ l) hmj
    have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((S1.δ l).1 j • z_s.1)
    rw [show ((S1.C l).u m - (S1.C l).u j) - (S1.δ l).1 j • z_s.1 = (S1.C l).u m - u_s by dsimp only [u_s]; abel,
        norm_sub_rev ((S1.C l).u m) u_s, norm_smul,
        Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, hz1, mul_one] at htri
    linarith
  let m_other : ℝ :=
    if h : (Finset.univ.filter (· ≠ j)).Nonempty then
      ((Finset.univ.filter (· ≠ j)).image fun m => ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m).min' (h.image _)
    else 1
  have hmo0 : 0 < m_other := by
    dsimp only [m_other]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨m, hmF, rfl⟩
      linarith [hus_other m (Finset.mem_filter.mp hmF).2]
    · exact zero_lt_one
  let t_cap : ℝ := min (r_sw / 2) (min ((1 - ‖u_s‖) / 2) (m_other / 2))
  have htcap0 : 0 < t_cap := lt_min (half_pos hrsw0) (lt_min (by linarith) (half_pos hmo0))
  have hstrip_notS : ∀ t : ℝ, 0 ≤ t → t ≤ t_cap → u_s + t • z_s.1 ∉ G.D_body.φ '' G.S_w := fun t ht0 htt => by
    apply hrsw_sub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht0, hz1, mul_one]
    linarith [htt.trans (min_le_left _ _)]
  have hsp_eq : ((S1.t l).seamParam j z_s).1 = γ 1 :=
    congrArg Subtype.val (((S1.t l).seamParam j).apply_symm_apply _)
  obtain ⟨t₀, ε_s, ht₀0, ht₀_le, hεs0, hu₀_lt1, hu₀_ret, hBridge⟩ :=
    r2b_stage1_seam_strip_bridge Qv hLift S1 l j hγ1 hK_cl hU_open htcap0 (fun t ht0 htt v => by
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
        rw [S1.stage1_thickening_eq l]
        exact Or.inr (Set.mem_iUnion.mpr ⟨j, _, ⟨(γ 1, v), ⟨hγ_mem 1, trivial⟩, rfl⟩, rfl⟩)
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
        have hnt : ‖t • z_s.1‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht0, hz1, mul_one]
        have hlt1 : ‖u_s + t • z_s.1‖ < 1 := by
          linarith [norm_add_le u_s (t • z_s.1), htt.trans ((min_le_right _ _).trans (min_le_left _ _))]
        have hret : ∀ m, (S1.δ l).1 m < ‖u_s + t • z_s.1 - (S1.C l).u m‖ := fun m => by
          by_cases hmj : m = j
          · subst hmj
            rw [show u_s + t • z_s.1 - (S1.C l).u m = ((S1.δ l).1 m + t) • z_s.1 by dsimp only [u_s]; module,
                norm_smul, Real.norm_of_nonneg (by linarith [(S1.C l).size_pos (S1.δ l) m]), hz1, mul_one]
            linarith
          · have hne : (Finset.univ.filter (· ≠ j)).Nonempty :=
              ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj⟩⟩
            have hle : m_other ≤ ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m := by
              dsimp only [m_other]; simp only [hne, ↓reduceDIte]
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun m => ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmj⟩))
            have htri := norm_sub_norm_le (u_s - (S1.C l).u m) (-(t • z_s.1))
            rw [sub_neg_eq_add, norm_neg, hnt,
                show u_s - (S1.C l).u m + t • z_s.1 = u_s + t • z_s.1 - (S1.C l).u m by abel] at htri
            linarith [htt.trans ((min_le_right _ _).trans (min_le_right _ _))]
        refine ⟨G.hBase_avoid _ hlt1 hret (hstrip_notS t ht0 htt) v, hS1_shell ?_⟩
        rw [S1.stage1_thickening_eq l]; left
        exact ⟨handleToEuc4 (⟨_, mem_closedBall_zero_iff.mpr hlt1.le⟩, v),
          ⟨(⟨_, mem_closedBall_zero_iff.mpr hlt1.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩)
  let u₀ := u_s + t₀ • z_s.1
  have hu₀_notS : u₀ ∉ G.D_body.φ '' G.S_w := hstrip_notS t₀ ht₀0.le ht₀_le
  have hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell := by
    rw [S1.stage1_thickening_eq l] at hS1_shell
    exact Set.subset_union_left.trans hS1_shell
  obtain ⟨ε_b, hεb0, hBaseCap⟩ := sub24Trim_stage1_base_meridian_cap_avoid_partitioned Qv hLift S1 l sph_l
    G.D_body G.hDsmall G.hSw_cpt G.hSw_conv G.hSw_sub G.hPunc_part
    hK_cl hU_open hSph_avoid hSph_shell G.hBex_miss_sph G.hBase_avoid hRet_shell G.hx_notS
    hu₀_lt1 hu₀_ret hu₀_notS
  obtain ⟨ε_self, hεself0, _, hself⟩ := r2b_stage1_torus_normal_shell_avoids_self Qv hLift S1 l j
  let K_γ : Set Euc4 :=
    (fun p : unitInterval × ClosedD2 => torusThickMap (γ p.1).1.1 (γ p.1).2.1 p.2.1) '' Set.univ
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
  obtain ⟨H_br, hHbr0, hHbr1, hHbr_d, hHbr_s⟩ :=
    hBridge ε hε0 (hεle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨D_b, hDb_bdry, hDb_d, hDb_s⟩ :=
    hBaseCap ε hε0 (hεle.trans ((min_le_left _ _).trans (min_le_right _ _)))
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
    (fun w => hHa0 w) (fun w => by rw [hHa1 w, hHbr1 w, hDb_bdry w])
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

/-- **Convex-Guarded Prefix-Neck Meridian Cap (`sub24Trim_convex_prefixNeck_meridian`)**:
Specializes `sub24Trim_convex_torus_cap_path` to `Cdx24P2_19.cdx24P2_monotoneNeck_path` for any
strict-neck chord parameter `1 / 4 ≤ ‖q‖ < 5 / 16` with `‖q‖ ^ 2 ≤ β` — ZERO `hParRet`! -/
theorem sub24Trim_convex_prefixNeck_meridian
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hPar : S1.isParTorus l j)
    (sph_l : S24CRound1SphereOne Qv hLift S1 l ∅)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (G : Sub24TrimConvexBaseGuard Qv hLift S1 l (Set.range sph_l.sphere.core) sph_l.x_hit.1 K_ext)
    {β : ℝ}
    (hPrefix_ext : ∀ (θ φ : BoundaryS1) (v : ClosedD2),
      (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ β →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ K_ext)
    (hSph_avoid : Disjoint (Set.range sph_l.sphere.core) K_ext)
    (hSph_shell : Set.range sph_l.sphere.core ⊆ U_shell)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (q : Euc 2) (hlo : 1 / 4 ≤ ‖q‖) (hhi : ‖q‖ < 5 / 16) (hqβ : ‖q‖ ^ 2 ≤ β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
      ∃ D : C(ClosedD2, M),
        (∀ w : BoundaryS1, D (boundaryS1ToD2 w) =
          (S1.t l).torusMap j (torusThickMap (chordS1 (q 0)) (chordS1 (q 1)) ((1 + e) • w.1))) ∧
        Disjoint (Set.range D) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
        Set.range D ⊆ U_shell := by
  obtain ⟨γ, hγ0θ, hγ0φ, hγ1, hγp, hγn⟩ := cdx24P2_monotoneNeck_path q hlo hhi
  obtain ⟨δ, hδ, hD⟩ := sub24Trim_convex_torus_cap_path Qv hLift S1 l j hPar sph_l hK_cl hU_open G
    γ hγp hγ1 hSph_avoid hSph_shell hS1_shell
    (fun s v => hPrefix_ext (γ s).1 (γ s).2 v (hγp s) ((hγn s v).2.trans hqβ))
  refine ⟨δ, hδ, fun e he0 he => ?_⟩
  obtain ⟨D, hb, hd, hs⟩ := hD e he0 he
  exact ⟨D, fun w => by rw [hb w, hγ0θ, hγ0φ], hd, hs⟩

end ConvexTorusPathCap

#print axioms sub24Trim_convex_torus_cap_path
#print axioms sub24Trim_convex_prefixNeck_meridian

end Poincare4DModern.Core
