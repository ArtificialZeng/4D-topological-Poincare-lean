import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06C1_ConvexDiscPathAndMeridianCap4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06C1_SmoothTransvAndBaseClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module 06C2: Narrow-Shell Pass 2A (Opaque-Puncture-Proof Retained-Base Clearer)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_06C2_NarrowShellPass2A_4D`)

Clears ALL Stage-1 retained bases `⋃ l, S1.B.swarmRetainedBase S1.ρ l` from the Pass-0 + Pass-1
output `f₁` (avoiding `s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪ s24cLocalFillUnion S1 ∪ ⋃ l, B_box l`
inside `< (3 / 10) * R`) inside `< (7 / 20) * R` (leaving a full `(1 / 20) * R` headroom for
Pass 2B's `< (2 / 5) * R` radial neck contraction!), while preserving **ALL of
`s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪ s24cLocalFillUnion S1`**:

1. **`sub24_path_avoiding_balls_and_disc` & `sub24_stage1_base_meridian_cap_avoid_disc`**:
   Opaque-puncture-proof path & Stage-1 meridian-cap builder avoiding any smooth embedded 2-disc
   `D_nar : EmbeddedDisc2D` (`⊆ OpenD2`) together with all puncture balls `closedBall u_j δ_j`
   under the exact dichotomy `closedBall u_j δ_j ⊆ D_nar.disc ∨ Disjoint D_nar.disc (closedBall u_j δ_j)`.
2. **`Sub24Pass2ANarrowGuardData` & `sub24_pass2A_shell_30_to_35`**: minimal geometric contract at
   Whitney label `l` (`D_nar : EmbeddedDisc2D`, closed Pass-0 box `B_box`, and outside-`D_nar`
   avoidance) plus tight `< (3 / 10) * R → < (7 / 20) * R` containment for `S1.T l`, `sph l`, and
   `cornerChart l`.
3. **`sub24_pass2A_base_step_narrowShell`**: single-label narrow-shell base clearer running
   `s32c_resmooth_transv_on_lens` + `s32c_single_chart_pushdown_with_u_guard` directly on
   `F := (S1.B.base l).F (S1.ρ l)` (NO graph shear `Φ` needed!) guarding `{‖u‖ = 1}`, `D_nar.disc`
   (already avoided via `B_box`), and `.localFill` seams.
4. **`sub24_pass2A_clear_all_retainedBases_narrowShell`** & **`sub24_pass2A_rawFamily_narrowShell`**:
   inducts over `done ⊆ L_fin`, keeping all not-yet-cleared `(G_all m).B_box` in `K_cur`,
   producing `f₂` inside `< (7 / 20) * R` ready for Pass 2B!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical unitInterval

/-! ## Section 1: Opaque-Puncture-Proof Path & Meridian-Cap Builder Avoiding an Embedded 2-Disc -/

section EmbeddedDiscPaths

/-- Join any two points `a, b ∈ OpenD2` outside `g` pairwise-disjoint closed puncture balls AND
outside a smooth embedded 2-disc `D_nar ⊆ OpenD2`, allowing opaque puncture balls to lie either
entirely inside `D_nar.disc` or disjoint from `D_nar.disc`! -/
theorem sub24_path_avoiding_balls_and_disc
    {g : ℕ} {c : Fin g → Euc 2} {ρ : Fin g → ℝ}
    (hρ0 : ∀ j, 0 < ρ j)
    (hin : ∀ j, ‖c j‖ + ρ j < 1)
    (hgap : ∀ ⦃i j : Fin g⦄, i ≠ j → ρ i + ρ j < ‖c i - c j‖)
    (D_nar : EmbeddedDisc2D)
    (hNar_sub : D_nar.disc ⊆ OpenD2)
    (hNar_dichot : ∀ j : Fin g,
      Metric.closedBall (c j) (ρ j) ⊆ D_nar.disc ∨
      Disjoint D_nar.disc (Metric.closedBall (c j) (ρ j)))
    {a b : Euc 2} (ha1 : ‖a‖ < 1) (hb1 : ‖b‖ < 1)
    (ha_out : ∀ j, ρ j < ‖a - c j‖) (hb_out : ∀ j, ρ j < ‖b - c j‖)
    (ha_notB : a ∉ D_nar.disc) (hb_notB : b ∉ D_nar.disc) :
    ∃ γ : C(unitInterval, Euc 2),
      γ 0 = a ∧ γ 1 = b ∧
      ∀ t : unitInterval, ‖γ t‖ < 1 ∧ (∀ j, ρ j < ‖γ t - c j‖) ∧ γ t ∉ D_nar.disc := by
  classical
  by_cases hab : a = b
  · subst hab
    exact ⟨ContinuousMap.const unitInterval a, rfl, rfl, fun _ => ⟨ha1, ha_out, ha_notB⟩⟩
  · let J_ext := {j : Fin g // Disjoint D_nar.disc (Metric.closedBall (c j) (ρ j))}
    let m : ℕ := Fintype.card J_ext
    let e : Fin m ≃ J_ext := (Fintype.equivFin J_ext).symm
    let D_all : Fin (m + 1) → EmbeddedDisc2D :=
      Fin.snoc (fun k => EmbeddedDisc2D.ofRoundBall (c (e k).1) (hρ0 (e k).1)) D_nar
    have hD_round : ∀ j : Fin g,
        (EmbeddedDisc2D.ofRoundBall (c j) (hρ0 j)).disc = Metric.closedBall (c j) (ρ j) := fun j => by
      ext y; constructor
      · rintro ⟨u, hu, rfl⟩
        change c j + ρ j • u ∈ Metric.closedBall (c j) (ρ j)
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hρ0 j).le]
        nlinarith [mem_closedBall_zero_iff.mp hu, hρ0 j]
      · intro hy
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        refine ⟨(ρ j)⁻¹ • (y - c j), ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ0 j).le),
            inv_mul_le_iff₀ (hρ0 j)]
          linarith
        · change c j + ρ j • ((ρ j)⁻¹ • (y - c j)) = y
          rw [smul_smul, mul_inv_cancel₀ (hρ0 j).ne', one_smul, add_sub_cancel]
    have hD_sub : ∀ r : Fin (m + 1), (D_all r).disc ⊆ OpenD2 := fun r =>
      Fin.lastCases
        (by simpa [D_all] using hNar_sub)
        (fun k => by
          simp only [D_all, Fin.snoc_castSucc, hD_round]
          intro y hy
          rw [mem_ball_zero_iff]
          have htri := norm_add_le (c (e k).1) (y - c (e k).1)
          rw [add_sub_cancel] at htri
          rw [Metric.mem_closedBall, dist_eq_norm] at hy
          linarith [hin (e k).1]) r
    have hD_pw : Pairwise fun r₁ r₂ : Fin (m + 1) => Disjoint (D_all r₁).disc (D_all r₂).disc := by
      intro r₁ r₂
      refine Fin.lastCases ?_ (fun k₁ => Fin.lastCases ?_ (fun k₂ => ?_) r₂) r₁
      · refine Fin.lastCases (fun h => False.elim (h rfl)) (fun k₂ _ => ?_) r₂
        simp only [D_all, Fin.snoc_last, Fin.snoc_castSucc, hD_round]
        exact (e k₂).2
      · intro _
        simp only [D_all, Fin.snoc_last, Fin.snoc_castSucc, hD_round]
        exact (e k₁).2.symm
      · intro hne
        simp only [D_all, Fin.snoc_castSucc, hD_round]
        rw [Set.disjoint_left]; intro y hy1 hy2
        rw [Metric.mem_closedBall, dist_eq_norm] at hy1 hy2
        have htri := norm_add_le (y - c (e k₂).1) (c (e k₁).1 - y)
        rw [show (y - c (e k₂).1) + (c (e k₁).1 - y) = c (e k₁).1 - c (e k₂).1 by abel,
          norm_sub_rev (c (e k₁).1) y] at htri
        have hne_j : (e k₁).1 ≠ (e k₂).1 := fun h =>
          hne (congrArg Fin.castSucc (e.injective (Subtype.ext h)))
        linarith [hgap hne_j]
    have hD_ab : ∀ r : Fin (m + 1), a ∉ (D_all r).disc ∧ b ∉ (D_all r).disc := fun r =>
      Fin.lastCases
        (by simpa [D_all] using ⟨ha_notB, hb_notB⟩)
        (fun k => by
          simp only [D_all, Fin.snoc_castSucc, hD_round, Metric.mem_closedBall, dist_eq_norm]
          exact ⟨not_le_of_gt (ha_out (e k).1), not_le_of_gt (hb_out (e k).1)⟩) r
    obtain ⟨Ψ, y_arc, δ, hδ0, hΨ_cd, _, _, hΨ_a, hΨ_b, hΨ_strip⟩ :=
      exists_arc_avoiding_disjoint_closedDiscs_openD2 a b hab
        (mem_ball_zero_iff.mpr ha1) (mem_ball_zero_iff.mpr hb1)
        Set.finite_empty (Set.notMem_empty a) (Set.notMem_empty b)
        D_all hD_sub hD_pw hD_ab (fun _ => Set.disjoint_empty _)
    let seg : unitInterval → Euc 2 := fun t =>
      WithLp.toLp 2 ![-(1 / 4 : ℝ) + (t : ℝ) / 2, y_arc]
    have hseg_cont : Continuous seg := by
      have h1 : Continuous (fun t : unitInterval => (![-(1 / 4 : ℝ) + (t : ℝ) / 2, y_arc] : Fin 2 → ℝ)) := by
        rw [continuous_pi_iff]; intro k; fin_cases k
        · exact continuous_const.add (continuous_subtype_val.div_const 2)
        · exact continuous_const
      exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp h1
    let γ : C(unitInterval, Euc 2) := ⟨fun t => Ψ (seg t), hΨ_cd.continuous.comp hseg_cont⟩
    refine ⟨γ, ?_, ?_, fun t => ?_⟩
    · change Ψ (seg 0) = a
      have h0 : seg 0 = WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc] := by
        ext k; fin_cases k <;> simp [seg]
      rw [h0, hΨ_a]
    · change Ψ (seg 1) = b
      have h1 : seg 1 = WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc] := by
        ext k; fin_cases k
        · change -(1 / 4 : ℝ) + (1 : ℝ) / 2 = 1 / 4; norm_num
        · rfl
      rw [h1, hΨ_b]
    · have hs0 : |(seg t) 0| ≤ 1 / 4 + δ := by
        change |-(1 / 4 : ℝ) + (t : ℝ) / 2| ≤ 1 / 4 + δ
        rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]
      have hs1 : |(seg t) 1 - y_arc| ≤ δ := by
        change |y_arc - y_arc| ≤ δ; rw [sub_self, abs_zero]; exact hδ0.le
      have hst := hΨ_strip (seg t) hs0 hs1
      have hnot_nar : γ t ∉ D_nar.disc := by
        have hnb := hst.2.2 (Fin.last m)
        simpa [D_all, γ] using hnb
      refine ⟨mem_ball_zero_iff.mp hst.1, fun j => ?_, hnot_nar⟩
      rcases hNar_dichot j with hsub | hdisj
      · have hnot_b : γ t ∉ Metric.closedBall (c j) (ρ j) := fun h => hnot_nar (hsub h)
        rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot_b
      · let k : Fin m := e.symm ⟨j, hdisj⟩
        have hnk := hst.2.2 (Fin.castSucc k)
        simp only [D_all, Fin.snoc_castSucc, hD_round, Metric.mem_closedBall, dist_eq_norm,
          not_le] at hnk
        have hek : (e k).1 = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hdisj⟩)
        simpa [hek, γ] using hnk

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Opaque-Puncture-Proof Stage-1 Meridian-Cap Builder Avoiding `D_nar : EmbeddedDisc2D`**:
Combines `sub24_path_avoiding_balls_and_disc` with `Sub24_06C1.sub24_stage1_base_meridian_cap_of_path`. -/
theorem sub24_stage1_base_meridian_cap_avoid_disc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (sph_l : S24CRound1SphereOne Qv hLift S1 l ∅)
    (D_nar : EmbeddedDisc2D)
    (hNar_sub : D_nar.disc ⊆ OpenD2)
    (hNar_dichot : ∀ j : Fin (S1.C l).g,
      Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ⊆ D_nar.disc ∨
      Disjoint D_nar.disc (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j)))
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range sph_l.sphere.core) K_ext)
    (hSph_shell : Set.range sph_l.sphere.core ⊆ U_shell)
    (hNar_miss_sph : Disjoint
      ((S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 ''
        (({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ∩ D_nar.disc) ×ˢ
          Metric.closedBall (0 : Euc 2) 1)))
      (Set.range sph_l.sphere.core))
    (hBase_avoid : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      u ∉ D_nar.disc →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉ K_ext)
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell)
    (hx_notB : sph_l.x_hit.1 ∉ D_nar.disc)
    {u₀ : Euc 2} (hu₀1 : ‖u₀‖ < 1)
    (hu₀_ret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u₀ - (S1.C l).u j‖)
    (hu₀_notB : u₀ ∉ D_nar.disc) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_base : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_base (boundaryS1ToD2 z) =
            (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u₀, (1 + ε) • z.1))) ∧
          Disjoint (Set.range D_base) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_base ⊆ U_shell := by
  have hNar_cl : IsClosed D_nar.disc :=
    ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
      (D_nar.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)))).isClosed
  obtain ⟨α, hα0, hα1, hα_ok⟩ :=
    sub24_path_avoiding_balls_and_disc
      (fun j => (S1.C l).size_pos (S1.δ l) j)
      (fun j => (S1.C l).size_in (S1.δ l) j)
      (fun i j hij => (S1.C l).size_gap (S1.δ l) hij)
      D_nar hNar_sub hNar_dichot
      hu₀1 (mem_ball_zero_iff.mp sph_l.x_hit_open) hu₀_ret sph_l.x_hit_ret hu₀_notB hx_notB
  exact sub24_stage1_base_meridian_cap_of_path Qv hLift S1 l sph_l hNar_cl
    hK_cl hU_open hSph_avoid hSph_shell hNar_miss_sph hBase_avoid hRet_shell α hα0 hα1 hα_ok

end EmbeddedDiscPaths

/-! ## Section 2: Narrow-Shell Guard Contract & `< 3/10 → < 7/20` Budget -/

section Pass2AContractAndBudget

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Minimal opaque-puncture-proof narrow-shell guard data at Whitney label `l` for Pass 2A. -/
structure Sub24Pass2ANarrowGuardData
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (c_out : ℝ)
    (l : Qv.Q.S.κ) (x_hit : Euc 2) (S_core : Set M) : Type where
  D_nar : EmbeddedDisc2D
  hNar_sub : D_nar.disc ⊆ OpenD2
  hNar_punc_dichot : ∀ j : Fin (S1.C l).g,
    Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ⊆ D_nar.disc ∨
    Disjoint D_nar.disc (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j))
  B_box : Set M
  hBbox_cl : IsClosed B_box
  r_nar : ℝ
  ε_box : ℝ
  hrnar0 : 0 < r_nar
  hεbox0 : 0 < ε_box
  hNar_in_box : ∀ u : Euc 2, Metric.infDist u D_nar.disc ≤ 2 * r_nar →
    ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_box →
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) ∈ B_box
  hBbox_disj_sph : Disjoint B_box S_core
  hOutside_Bnar_clear : ∀ u : Euc 2, ‖u‖ ≤ 1 →
    (∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖) →
    u ∉ D_nar.disc →
    ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC c_out) ∪
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l
  hx_not_Bnar : x_hit ∉ D_nar.disc

/-- Tight `< (3 / 10) * R → < (7 / 20) * R` shell containment for `S1.T l`, `sph l`, and `cornerChart l`. -/
lemma sub24_pass2A_shell_30_to_35
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (l : Qv.Q.S.κ) {p₀ y₁ : M}
    (hy₁ : y₁ ∈ S1.B.swarmRetainedBase S1.ρ l)
    (hy₁_sh : dist (r p₀) (r y₁) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} ∧
    Set.range (sph l).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} ∧
    (Qv.Q.cornerChart l).chart.imgBall ⊆
      {y : M | dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hRet_sub : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
  have hS1_sm : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S1.T l).stage.toThickened.thickening :=
    hasControlDiameter_mono_radius
      (fun t => (stage4CapSepRadius_le_target_A3 _ t).trans (stage4TargetRadius_lt_etaFill_A3 _ t).le)
      (S1.stage1_small_capSep l)
  have hSph_sm : HasControlDiameter r (chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega))
      (Set.range (sph l).sphere.core) :=
    (sph l).small.mono (sph l).sphere.range_core_subset
  have hR_le (x : M) (hx : dist (r p₀) (r x) < (32 / 100 : ℝ) * R) :
      extra05_r1SlabClearRadius η_fill (r x) ≤ (4 / 3 : ℝ) * R := by
    have hlip := s24c_r1SlabClear_lipschitz η_fill (r p₀) (r x)
    have h1 := (abs_le.mp hlip).1
    have h2 := (abs_le.mp hlip).2
    linarith
  have hT_32 : ∀ y ∈ (S1.T l).stage.toThickened.thickening, dist (r p₀) (r y) < (32 / 100 : ℝ) * R := fun y hy => by
    have hη₁ := hR_le y₁ (hy₁_sh.trans (by linarith))
    have hd : dist (r y₁) (r y) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
      have h := (hS1_sm y₁ (hRet_sub hy₁) y hy).trans_le (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
      rwa [s24c_r1PreSlab2_eq_div] at h
    have htri := dist_triangle (r p₀) (r y₁) (r y)
    linarith
  refine ⟨fun y hy => (hT_32 y hy).trans (by linarith), fun y hy => ?_, fun y hy => ?_⟩
  · have hHit_T : (sph l).sphere.core swarmContractionHitPole ∈ (S1.T l).stage.toThickened.thickening :=
      hRet_sub (sph l).hit_in_base
    have hHit_32 : dist (r p₀) (r ((sph l).sphere.core swarmContractionHitPole)) < (32 / 100 : ℝ) * R :=
      hT_32 _ hHit_T
    have hηh := hR_le _ hHit_32
    have hd : dist (r ((sph l).sphere.core swarmContractionHitPole)) (r y) <
        extra05_r1SlabClearRadius η_fill (r ((sph l).sphere.core swarmContractionHitPole)) / 96 := by
      have h := hSph_sm _ (Set.mem_range_self swarmContractionHitPole) y hy
      rwa [s24c_r1SphRadius_eq_div] at h
    have htri := dist_triangle (r p₀) (r ((sph l).sphere.core swarmContractionHitPole)) (r y)
    change dist (r p₀) (r y) < (7 / 20 : ℝ) * R
    linarith
  · obtain ⟨x_q, hxq_hit, _, _, _⟩ := Qv.Q.private_hit_room l
    obtain ⟨_, _, hq_eq, _⟩ := Qv.Q.body_transverse l
    have hq_ret : Qv.Q.q l ∈ S1.B.swarmRetainedBase S1.ρ l := by
      let p_q : StandardHandle := (x_q, ⟨0, mem_closedBall_self zero_le_one⟩)
      refine ⟨handleToEuc4 p_q, ⟨p_q, fun j => ?_, rfl⟩, ?_⟩
      · have hclr := (S1.C l).private_hit_clear x_q hxq_hit j
        have hle := ((S1.δ l).2 j).2
        linarith
      · exact (s32c_baseF_zero_eq_whitney_core Qv hLift S1 l x_q).trans hxq_hit
    have hq_img : Qv.Q.q l ∈ (Qv.Q.cornerChart l).chart.imgBall := by
      rw [hq_eq]
      refine (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
        ⟨DiffTop.cliffordParam 1 (0, 0), ?_, rfl⟩
      rw [mem_closedBall_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
      nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    have hq_32 : dist (r p₀) (r (Qv.Q.q l)) < (32 / 100 : ℝ) * R :=
      hT_32 (Qv.Q.q l) (hRet_sub hq_ret)
    have hηq := hR_le (Qv.Q.q l) hq_32
    have hd : dist (r (Qv.Q.q l)) (r y) < extra05_r1SlabClearRadius η_fill (r (Qv.Q.q l)) / 144 := by
      have h1 := (Qv.Q.cornerChart l).imgBall_small (Qv.Q.q l) hq_img y hy
      have h2 : stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) (r (Qv.Q.q l)) ≤
          stage4TwoRoundEta_v4 η_fill (r (Qv.Q.q l)) := by
        rw [stage4PieceRadius_eq_div_A3]
        have hdiv : _ / (7680 : ℝ) ≤ stage4TwoRoundEta_v4 η_fill (r (Qv.Q.q l)) / 7680 :=
          div_le_div_of_nonneg_right (stage4TargetRadius_lt_etaFill_A3 _ (r (Qv.Q.q l))).le (by norm_num)
        have hpos := (stage4TwoRoundEta_v4 η_fill).pos (r (Qv.Q.q l))
        linarith
      have h3 := (h1.trans_le h2).trans_le (sub24_twoRoundEta_le_preSlab2 η_fill (r (Qv.Q.q l)))
      rwa [s24c_r1PreSlab2_eq_div] at h3
    have htri := dist_triangle (r p₀) (r (Qv.Q.q l)) (r y)
    change dist (r p₀) (r y) < (7 / 20 : ℝ) * R
    linarith

end Pass2AContractAndBudget

/-! ## Section 2: Single-Label Narrow-Shell Retained-Base Clearer -/

section Pass2ASingleLabel

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma sub24_p2a_norm_euc2ProdToEuc4_le (a b : Euc 2) :
    ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4]; ring
  nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]

private lemma sub24_p2a_euc2ProdToEuc4_sub (a₁ b₁ a₂ b₂ : Euc 2) :
    euc2ProdToEuc4 (a₁, b₁) - euc2ProdToEuc4 (a₂, b₂) = euc2ProdToEuc4 (a₁ - a₂, b₁ - b₂) := by
  ext i; fin_cases i <;> rfl

private lemma sub24_p2a_radial_proj_unit_dist (v : Euc 2) (r_max : ℝ) (hr : 0 ≤ r_max) (hv : ‖v‖ ≤ 1 + r_max) :
    ∃ v' : Euc 2, ‖v'‖ ≤ 1 ∧ dist v v' ≤ r_max := by
  by_cases h1 : ‖v‖ ≤ 1
  · exact ⟨v, h1, by simpa using hr⟩
  · push Not at h1
    have hpos : 0 < ‖v‖ := by linarith
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    · rw [dist_eq_norm, show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
        Real.norm_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1.le),
        sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
      linarith

set_option maxHeartbeats 2400000 in
/-- **Single-Label Narrow-Shell Retained-Base Clearer (`sub24_pass2A_base_step_narrowShell`)**:
Clears `S1.B.swarmRetainedBase S1.ρ l` inside `< (7 / 20) * R` preserving `K_cur` (including
`s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪ s24cLocalFillUnion S1` and all remaining
foreign bases/Pass-0 boxes), starting from `f` already avoiding `K_cur ∪ G.B_box`, via guarded
transverse push-down directly on `F := (S1.B.base l).F (S1.ρ l)`. -/
theorem sub24_pass2A_base_step_narrowShell
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε_s1 Z_extra S1)
    (c_out : ℝ)
    (l : Qv.Q.S.κ) (sph_l : S24CRound1SphereOne Qv hLift S1 l ∅)
    (G : Sub24Pass2ANarrowGuardData Qv hLift S1 c_out l sph_l.x_hit.1 (Set.range sph_l.sphere.core))
    (hLoc_disj_ret : ∀ (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Disjoint
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j}))
        (S1.B.swarmRetainedBase S1.ρ l))
    (p₀ : M) {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    (hSph_shell : Set.range sph_l.sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    {K_cur : Set M}
    (hK_cl : IsClosed K_cur)
    (hBase_sub_K : s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪ s24cLocalFillUnion S1 ⊆ K_cur)
    (hΦ_disj_K : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (K_cur ∪ (S1.T l).stage.toThickened.thickening))
    (hSph_avoid : Disjoint K_cur (Set.range sph_l.sphere.core))
    (hK_inter_ret : K_cur ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
      s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪ s24cLocalFillAt S1 l)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj_K : Disjoint (f '' parabLens2D) (K_cur ∪ G.B_box))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f p)) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D) (K_cur ∪ S1.B.swarmRetainedBase S1.ρ l) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f' p)) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  classical
  let R_W := extra05_r1SlabClearRadius η_fill
  have hc : (0 : ℝ) < 7 / 20 := by norm_num
  have hL : (0 : ℝ) ≤ 1 / 12 := by norm_num
  have hcL : 2 * (7 / 20 : ℝ) + (7 / 20 : ℝ) * (1 / 12 : ℝ) ≤ 1 := by norm_num
  have hη_lip := s24c_r1SlabClear_lipschitz η_fill
  let U_shell : Set M := {y : M | dist (r p₀) (r y) < (7 / 20 : ℝ) * R_W (r p₀)}
  have hU_open : IsOpen U_shell :=
    isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hf_disj_Kcur : Disjoint (f '' parabLens2D) K_cur :=
    hf_disj_K.mono_right Set.subset_union_left
  have hf_disj_Bbox : Disjoint (f '' parabLens2D) G.B_box :=
    hf_disj_K.mono_right Set.subset_union_right
  -- Step 1: Collar & raw base chart `F := (S1.B.base l).F (S1.ρ l)` setup (NO graph shear!).
  let ρ' : ℝ := ρ_c / 2
  have hρ'0 : 0 < ρ' := half_pos hρc0
  have hρ'1 : ρ' < 1 / 4 := by dsimp only [ρ']; linarith
  have hcth_sub : Metric.cthickening ρ' parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.cthickening_subset_thickening' hρc0 (half_lt_self hρc0) parabLensBdry4D
  have hth'_sub : Metric.thickening ρ' parabLensBdry4D ⊆ Metric.cthickening ρ' parabLensBdry4D :=
    Metric.thickening_subset_cthickening ρ' parabLensBdry4D
  let K_col : Set M := Φ_col '' Metric.cthickening ρ' parabLensBdry4D
  have hKcol_cl : IsClosed K_col :=
    (isCompact_parabLensBdry4D.cthickening.image_of_continuousOn (hΦ_sm.continuousOn.mono hcth_sub)).isClosed
  have hKcol_disj_K : Disjoint K_col K_cur :=
    (hΦ_disj_K.mono_right Set.subset_union_left).mono_left (Set.image_mono hcth_sub)
  have hKcol_disj_S1 : Disjoint K_col (S1.T l).stage.toThickened.thickening :=
    (hΦ_disj_K.mono_right Set.subset_union_right).mono_left (Set.image_mono hcth_sub)
  have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
  let K_img : Set M := f '' parabLens2D
  have hKimg_cl : IsClosed K_img := (isCompact_parabLens2D.image_of_continuousOn hf_cont).isClosed
  have hS1_for : Disjoint (S1.B.swarmRetainedBase S1.ρ l) (sub24_foreignBodyNeckObs Qv l) :=
    probe.hForce_retBase S1 (fun m => (hClear.2.2.2.2.1 m).mono_right hProbe_sub) l
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
  have hAret_cpt : IsCompact A_ret := r2b_stage1_Aret_isCompact Qv hLift S1 l
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_handle : K_ret = handleToEuc4 ''
      {p : StandardHandle | ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, huret⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), huret, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hImg_eq : F '' K_ret = S1.B.swarmRetainedBase S1.ρ l := by rw [hKret_handle]; rfl
  have hKret_sub : K_ret ⊆ UF := by rw [hKret_handle]; exact hOK.2.2.2.1
  have hKret_inj : Set.InjOn F K_ret := by rw [hKret_handle]; exact hOK.2.2.2.2.1
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ :=
    r2b_injOn_open_nhds_of_compact hOK.1 hKret_cpt hKret_sub hOK.2.1 hOK.2.2.1 hKret_inj
  have hF_mem_S1 : ∀ u ∈ A_ret, ∀ v : Euc 2, ‖v‖ ≤ 1 →
      F (euc2ProdToEuc4 (u, v)) ∈ S1.B.swarmRetainedBase S1.ρ l := fun u hu v hv => by
    rw [← hImg_eq]
    exact ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, rfl⟩
  -- Compact margin `ε_col > 0` keeping `F '' (A_ret × closedBall 0 (1 + 2 * ε_col))` off `K_col` and inside `UF`!
  let W_col : Set (Euc 2 × Euc 2) := euc2ProdToEuc4 ⁻¹' (UF ∩ F ⁻¹' K_colᶜ)
  have hWcol_open : IsOpen W_col :=
    (hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1 hKcol_cl.isOpen_compl).preimage euc2ProdToEuc4CLM.continuous
  obtain ⟨η_col, hηcol0, hηcol_sub⟩ :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open hWcol_open
      (by rintro ⟨u, v⟩ ⟨hu, hv⟩
          exact ⟨hKret_sub ⟨(u, v), ⟨hu, hv⟩, rfl⟩,
            fun hC => Set.disjoint_left.mp hKcol_disj_S1 hC
              (hRet_sub_S1 (hF_mem_S1 u hu v (mem_closedBall_zero_iff.mp hv)))⟩)
  -- `K_cur` containment on `{‖u‖ = 1}` and `.localFill` seams `{‖u - u_j‖ = δ_j}`:
  have hF_outer_K : ∀ u ∈ A_ret, ‖u‖ = 1 → ∀ v : Euc 2, ‖v‖ ≤ 1 →
      F (euc2ProdToEuc4 (u, v)) ∈ K_cur := fun u _ hu1 v hv => by
    have h2 : (1 / 2 : ℝ) • u ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num
    let p_col : outerCollarAnnulus :=
      ⟨(⟨(1 / 2 : ℝ) • u, h2⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), by
        change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num⟩
    have hcol_eq : (Qv.Q.S.outerCollar l).collarMap p_col = F (euc2ProdToEuc4 (u, v)) := by
      rw [(S1.B.base l).closed_inward_match (S1.ρ l) (S1.B.a_room l).2 p_col (by
        change ‖(1 / 2 : ℝ) • u‖ ≤ 1 / 2
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num)]
      congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4, p_col, smul_smul]
    rw [← hcol_eq]
    refine hBase_sub_K (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      (Set.mem_iUnion.mpr ⟨l, p_col, ?_, rfl⟩)))))))
    change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num
  have hF_locSeam_K : ∀ u ∈ A_ret, ∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j →
      ‖u - (S1.C l).u j‖ = (S1.δ l).1 j → ∀ v : Euc 2, ‖v‖ ≤ 1 →
      F (euc2ProdToEuc4 (u, v)) ∈ K_cur := fun u huA j hnot hj v hv => by
    refine hBase_sub_K (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩))
    cases hk : S1.kind l j with
    | parallelTorus =>
      exact False.elim (hnot (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill =>
      exact ⟨euc2ProdToEuc4 (u, v),
        ⟨(⟨u, mem_closedBall_zero_iff.mpr huA.1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), hj.le, rfl⟩, rfl⟩
  -- Key interior avoidance outside `B_nar := G.D_nar.disc`!
  let B_nar : Set (Euc 2) := G.D_nar.disc
  have hBnar_cpt : IsCompact B_nar :=
    (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
      (G.D_nar.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)))
  have hBnar_ne : B_nar.Nonempty := ⟨G.D_nar.φ 0, 0, mem_closedBall_self zero_le_one, rfl⟩
  have hF_lt1_notK : ∀ u ∈ A_ret, ‖u‖ < 1 → u ∉ B_nar →
      (∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j → (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      ∀ v : ClosedD2, F (euc2ProdToEuc4 (u, v.1)) ∉ K_cur := by
    intro u hu hu1 hnotB hloc v hK
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v)
    have hy_ret : F (euc2ProdToEuc4 (u, v.1)) ∈ S1.B.swarmRetainedBase S1.ρ l :=
      ⟨handleToEuc4 p_u, ⟨p_u, hu.2, rfl⟩, rfl⟩
    rcases hK_inter_ret ⟨hK, hy_ret⟩ with (((((hW | hCol) | hCap) | hNS) | hCr) | hNar) | hLoc
    · exact absurd hW (Set.disjoint_left.mp hOK.2.2.2.2.2.1 hy_ret)
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml
        exact absurd hm (((S1.B.base m).collarOK (S1.ρ m).1 (S1.ρ m).2.1 (S1.ρ m).2.2).1 p_u hu1)
      · exact absurd (Set.image_subset_range _ _ hm)
          (((S1.B.base l).collarOK (S1.ρ l).1 (S1.ρ l).2.1 (S1.ρ l).2.2).2 m (Ne.symm hml) p_u)
    · rcases Set.mem_iUnion.mp hCap with ⟨m, hA | hB⟩
      · rcases hA with ⟨pa, hpa⟩
        have hmem : F (euc2ProdToEuc4 (u, v.1)) ∈ outCaps.toF3S2.clean.carrierUnion :=
          Set.mem_iUnion.mpr ⟨m, Or.inl ⟨pa.1, ((outCaps.toF3S2.clean.capA m).disc.agrees_boundary pa).trans hpa⟩⟩
        exact absurd (hCar_sub hmem) (Set.disjoint_left.mp (hClear.2.2.2.2.1 l) hy_ret)
      · rcases hB with ⟨pa, hpa⟩
        have hmem : F (euc2ProdToEuc4 (u, v.1)) ∈ outCaps.toF3S2.clean.carrierUnion :=
          Set.mem_iUnion.mpr ⟨m, Or.inr ⟨pa.1, ((outCaps.toF3S2.clean.capB m).disc.agrees_boundary pa).trans hpa⟩⟩
        exact absurd (hCar_sub hmem) (Set.disjoint_left.mp (hClear.2.2.2.2.1 l) hy_ret)
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml
        exact G.hOutside_Bnar_clear u hu.1 hu.2 hnotB v (Or.inr hm)
      · exact absurd
          (show F (euc2ProdToEuc4 (u, v.1)) ∈ sub24_foreignBodyNeckObs Qv l from
            Set.mem_iUnion.mpr ⟨⟨m, hml⟩, Or.inr hm⟩)
          (Set.disjoint_left.mp hS1_for hy_ret)
    · exact absurd (hCresc_sub hCr) (Set.disjoint_left.mp (hClear.2.2.2.2.1 l) hy_ret)
    · rcases Set.mem_iUnion.mp hNar with ⟨m, z, hz, hEq⟩
      by_cases hml : m = l
      · subst hml
        exact G.hOutside_Bnar_clear u hu.1 hu.2 hnotB v (Or.inl ⟨z, hz, hEq⟩)
      · exact absurd
          (show F (euc2ProdToEuc4 (u, v.1)) ∈ sub24_foreignBodyNeckObs Qv l from
            Set.mem_iUnion.mpr ⟨⟨m, hml⟩, Or.inl (s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, hEq⟩)⟩)
          (Set.disjoint_left.mp hS1_for hy_ret)
    · rcases Set.mem_iUnion.mp hLoc with ⟨j, hj⟩
      cases hk : S1.kind l j with
      | parallelTorus => simp [hk] at hj
      | localFill =>
        simp only [hk] at hj
        have hnot : ¬ S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
        rcases hj with ⟨_, ⟨q, hq, rfl⟩, hqEq⟩
        by_cases hlt : ‖(q.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j
        · exact absurd hy_ret (Set.disjoint_left.mp (hLoc_disj_ret j hnot)
            ⟨handleToEuc4 q, ⟨q, hlt, rfl⟩, hqEq⟩)
        · have heq_d : ‖(q.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j := le_antisymm hq (not_lt.mp hlt)
          have hq_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(q.1 : Euc 2) - (S1.C l).u m‖ := fun m => by
            by_cases hmj : m = j
            · rw [hmj, heq_d]
            · have htri := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) ((S1.C l).u j - q.1.1)
              rw [show ((S1.C l).u j - (S1.C l).u m) - ((S1.C l).u j - q.1.1) = q.1.1 - (S1.C l).u m by abel,
                norm_sub_rev ((S1.C l).u j) q.1.1, heq_d] at htri
              linarith [(S1.C l).size_gap (S1.δ l) (Ne.symm hmj)]
          have hz_eq := hOK.2.2.2.2.1 ⟨q, hq_ret, rfl⟩ ⟨p_u, hu.2, rfl⟩ hqEq
          have hu_eq : (q.1 : Euc 2) = u := by
            have := congrArg (fun z => (euc4ToEuc2Prod z).1) hz_eq
            simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p_u] using this
          rw [hu_eq] at heq_d; linarith [hloc j hnot]
  -- Puncture & `B_nar` geometric margins:
  let m_rad : ℝ :=
    if h : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty then
      (Finset.univ.image fun j => (S1.δ l).1 j).min' (h.image _)
    else 1
  have hmrad0 : 0 < m_rad := by
    dsimp only [m_rad]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
      exact (S1.C l).size_pos (S1.δ l) j
    · exact zero_lt_one
  have hmrad_le : ∀ j : Fin (S1.C l).g, m_rad ≤ (S1.δ l).1 j := fun j => by
    have hne : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty := ⟨j, Finset.mem_univ j⟩
    dsimp only [m_rad]; simp only [hne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let m_in : ℝ :=
    if h : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty then
      (Finset.univ.image fun j => 1 - (‖(S1.C l).u j‖ + (S1.δ l).1 j)).min' (h.image _)
    else 1
  have hmin0 : 0 < m_in := by
    dsimp only [m_in]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
      linarith [(S1.C l).size_in (S1.δ l) j]
    · exact zero_lt_one
  have hmin_le : ∀ j : Fin (S1.C l).g, m_in ≤ 1 - (‖(S1.C l).u j‖ + (S1.δ l).1 j) := fun j => by
    have hne : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty := ⟨j, Finset.mem_univ j⟩
    dsimp only [m_in]; simp only [hne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let m_gap : ℝ :=
    if h : (Finset.univ.offDiag : Finset (Fin (S1.C l).g × Fin (S1.C l).g)).Nonempty then
      (Finset.univ.offDiag.image fun q =>
        ‖(S1.C l).u q.1 - (S1.C l).u q.2‖ - ((S1.δ l).1 q.1 + (S1.δ l).1 q.2)).min' (h.image _)
    else 1
  have hmgap0 : 0 < m_gap := by
    dsimp only [m_gap]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨⟨j, m⟩, hjm, rfl⟩
      linarith [(S1.C l).size_gap (S1.δ l) (Finset.mem_offDiag.mp hjm).2.2]
    · exact zero_lt_one
  have hmgap_le : ∀ j m : Fin (S1.C l).g, j ≠ m →
      m_gap ≤ ‖(S1.C l).u j - (S1.C l).u m‖ - ((S1.δ l).1 j + (S1.δ l).1 m) := fun j m hjm => by
    have hmem : (j, m) ∈ (Finset.univ.offDiag : Finset (Fin (S1.C l).g × Fin (S1.C l).g)) :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ m, hjm⟩
    have hne : (Finset.univ.offDiag : Finset (Fin (S1.C l).g × Fin (S1.C l).g)).Nonempty := ⟨(j, m), hmem⟩
    dsimp only [m_gap]; simp only [hne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
  -- Positive margin separating `B_nar` from `{‖u‖ = 1}` and all exterior puncture balls `closedBall u_j δ_j`:
  let U_sep : Set (Euc 2) :=
    OpenD2 ∩ ⋂ j : {j : Fin (S1.C l).g // Disjoint B_nar (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j))},
      (Metric.closedBall ((S1.C l).u j.1) ((S1.δ l).1 j.1))ᶜ
  have hUsep_open : IsOpen U_sep :=
    Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun _ => Metric.isClosed_closedBall.isOpen_compl)
  have hBnar_in_Usep : B_nar ⊆ U_sep := fun u hu =>
    ⟨G.hNar_sub hu, Set.mem_iInter.mpr fun j hmem => Set.disjoint_left.mp j.2 hu hmem⟩
  obtain ⟨m_sep, hmsep0, hmsep_sub⟩ := hBnar_cpt.exists_thickening_subset_open hUsep_open hBnar_in_Usep
  -- Positive margin separating `sph_l.x_hit.1` from `{‖u‖ = 1}`, all puncture balls, and `B_nar`:
  have hxhit_lt1 : ‖sph_l.x_hit.1‖ < 1 := mem_ball_zero_iff.mp sph_l.x_hit_open
  have hxhit_dB : 0 < Metric.infDist sph_l.x_hit.1 B_nar :=
    (hBnar_cpt.isClosed.notMem_iff_infDist_pos hBnar_ne).mp G.hx_not_Bnar
  let m_xhit_punc : ℝ :=
    if h : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty then
      (Finset.univ.image fun j => ‖sph_l.x_hit.1 - (S1.C l).u j‖ - (S1.δ l).1 j).min' (h.image _)
    else 1
  have hmxhit0 : 0 < m_xhit_punc := by
    dsimp only [m_xhit_punc]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
      linarith [sph_l.x_hit_ret j]
    · exact zero_lt_one
  have hmxhit_le : ∀ j : Fin (S1.C l).g, m_xhit_punc ≤ ‖sph_l.x_hit.1 - (S1.C l).u j‖ - (S1.δ l).1 j := fun j => by
    have hne : (Finset.univ : Finset (Fin (S1.C l).g)).Nonempty := ⟨j, Finset.mem_univ j⟩
    dsimp only [m_xhit_punc]; simp only [hne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  -- Step 2: Guard `{‖u‖ = 1}`, `B_nar`, AND `.localFill` seams `{‖u - u_j‖ = δ_j}`!
  let S_bad0 : Set (Euc 2 × Euc 2) :=
    ({u ∈ A_ret | ‖u‖ = 1 ∨
      ∃ j : Fin (S1.C l).g, ¬ S1.isParTorus l j ∧ ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}) ×ˢ
      Metric.closedBall (0 : Euc 2) 1
  have hSbad0_cpt : IsCompact S_bad0 := by
    have hLoc_cl : IsClosed {u : Euc 2 | ∃ j : Fin (S1.C l).g, ¬ S1.isParTorus l j ∧ ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} := by
      have hEq : {u : Euc 2 | ∃ j : Fin (S1.C l).g, ¬ S1.isParTorus l j ∧ ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} =
          ⋃ j : Fin (S1.C l).g, if S1.isParTorus l j then ∅ else {u : Euc 2 | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} := by
        ext u; simp
      rw [hEq]
      exact isClosed_iUnion_of_finite fun j => by
        split_ifs
        · exact isClosed_empty
        · exact isClosed_eq (continuous_id.sub continuous_const).norm continuous_const
    refine (hAret_cpt.of_isClosed_subset (hAret_cpt.isClosed.inter
      ((isClosed_eq continuous_norm continuous_const).union hLoc_cl))
      fun u hu => hu.1).prod (isCompact_closedBall (0 : Euc 2) 1)
  let W_g : Set (Euc 2 × Euc 2) :=
    euc2ProdToEuc4 ⁻¹' (UF ∩ F ⁻¹' (K_img ∪ K_col)ᶜ)
  have hWg_open : IsOpen W_g :=
    (hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1 (hKimg_cl.union hKcol_cl).isOpen_compl).preimage
      euc2ProdToEuc4CLM.continuous
  have hSbad0_sub : S_bad0 ⊆ W_g := by
    rintro ⟨u, v⟩ ⟨⟨huA, hu1 | ⟨j, hnot, hj⟩⟩, hv⟩
    · have hv1 := mem_closedBall_zero_iff.mp hv
      refine ⟨hKret_sub ⟨(u, v), ⟨huA, hv⟩, rfl⟩, ?_⟩
      rintro (hi | hc)
      · exact Set.disjoint_left.mp hf_disj_Kcur hi (hF_outer_K u huA hu1 v hv1)
      · exact Set.disjoint_left.mp hKcol_disj_K hc (hF_outer_K u huA hu1 v hv1)
    · have hv1 := mem_closedBall_zero_iff.mp hv
      refine ⟨hKret_sub ⟨(u, v), ⟨huA, hv⟩, rfl⟩, ?_⟩
      rintro (hi | hc)
      · exact Set.disjoint_left.mp hf_disj_Kcur hi (hF_locSeam_K u huA j hnot hj v hv1)
      · exact Set.disjoint_left.mp hKcol_disj_K hc (hF_locSeam_K u huA j hnot hj v hv1)
  obtain ⟨η₀, hη₀0, hη₀_sub⟩ := hSbad0_cpt.exists_thickening_subset_open hWg_open hSbad0_sub
  let η_out : ℝ := min (min (η₀ / 4) (1 / 8)) (min (m_in / 8) ((1 - ‖sph_l.x_hit.1‖) / 4))
  have hηout0 : 0 < η_out :=
    lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by linarith))
  have hηout_le1 : 2 * η_out < η₀ := by
    have : η_out ≤ η₀ / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hηout_in : ∀ j : Fin (S1.C l).g, 2 * η_out < 1 - (‖(S1.C l).u j‖ + (S1.δ l).1 j) := fun j => by
    have : η_out ≤ m_in / 8 := (min_le_right _ _).trans (min_le_left _ _); linarith [hmin_le j, hmin0]
  have hηout_xhit : η_out ≤ (1 - ‖sph_l.x_hit.1‖) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let r_nar_eff : ℝ := min (min G.r_nar (m_sep / 4)) (Metric.infDist sph_l.x_hit.1 B_nar / 4)
  have hrnar0 : 0 < r_nar_eff := lt_min (lt_min G.hrnar0 (by positivity)) (by positivity)
  have hrnar_G : r_nar_eff ≤ G.r_nar := (min_le_left _ _).trans (min_le_left _ _)
  have hrnar_sep : 2 * r_nar_eff < m_sep := by
    have : r_nar_eff ≤ m_sep / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hrnar_xhit : r_nar_eff ≤ Metric.infDist sph_l.x_hit.1 B_nar / 4 := min_le_right _ _
  let r_loc : ℝ := min (min (η₀ / 4) (m_gap / 8)) (min (m_in / 8) (m_xhit_punc / 4))
  have hrloc0 : 0 < r_loc :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hrloc_le : 2 * r_loc < η₀ := by
    have : r_loc ≤ η₀ / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hrloc_gap : ∀ j m : Fin (S1.C l).g, j ≠ m →
      4 * r_loc < ‖(S1.C l).u j - (S1.C l).u m‖ - ((S1.δ l).1 j + (S1.δ l).1 m) := fun j m hjm => by
    have : r_loc ≤ m_gap / 8 := (min_le_left _ _).trans (min_le_right _ _); linarith [hmgap_le j m hjm, hmgap0]
  have hrloc_xhit : ∀ j : Fin (S1.C l).g, r_loc ≤ (‖sph_l.x_hit.1 - (S1.C l).u j‖ - (S1.δ l).1 j) / 4 := fun j => by
    have : r_loc ≤ m_xhit_punc / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hmxhit_le j]
  let ε_guard : ℝ := min (min (η₀ / 4) (η_col / 4)) (min G.ε_box (r_inj / 8))
  have hεg0 : 0 < ε_guard := lt_min (lt_min (by positivity) (by positivity)) (lt_min G.hεbox0 (by positivity))
  have hεg_le : 2 * ε_guard < η₀ := by
    have : ε_guard ≤ η₀ / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hεg_col : 2 * ε_guard < η_col := by
    have : ε_guard ≤ η_col / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hεg_box : ε_guard ≤ G.ε_box := (min_le_right _ _).trans (min_le_left _ _)
  let B_guard : Set (Euc 2) :=
    {u ∈ A_ret | 1 - 2 * η_out ≤ ‖u‖ ∨ Metric.infDist u B_nar ≤ 2 * r_nar_eff ∨
      ∃ j : Fin (S1.C l).g, ¬ S1.isParTorus l j ∧ ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j + 2 * r_loc}
  have hBg_cpt : IsCompact B_guard := by
    have hLoc_cl : IsClosed {u : Euc 2 | ∃ j : Fin (S1.C l).g, ¬ S1.isParTorus l j ∧
        ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j + 2 * r_loc} := by
      have hEq : {u : Euc 2 | ∃ j : Fin (S1.C l).g, ¬ S1.isParTorus l j ∧
          ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j + 2 * r_loc} =
          ⋃ j : Fin (S1.C l).g, if S1.isParTorus l j then ∅ else
            {u : Euc 2 | ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j + 2 * r_loc} := by ext u; simp
      rw [hEq]
      exact isClosed_iUnion_of_finite fun j => by
        split_ifs
        · exact isClosed_empty
        · exact isClosed_le (continuous_id.sub continuous_const).norm continuous_const
    exact hAret_cpt.of_isClosed_subset
      (hAret_cpt.isClosed.inter
        ((isClosed_le continuous_const continuous_norm).union
          ((isClosed_le (Metric.continuous_infDist_pt B_nar) continuous_const).union hLoc_cl)))
      fun _ h => h.1
  have hBg_in_Wg : ∀ u ∈ B_guard, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_guard → (u, v) ∈ W_g := by
    intro u ⟨huA, hcase⟩ v hv
    obtain ⟨v', hv'1, hdv⟩ := sub24_p2a_radial_proj_unit_dist v (2 * ε_guard) (by positivity) hv
    rcases hcase with hout | hnar | ⟨j, hnot, hloc⟩
    · refine hη₀_sub (Metric.mem_thickening_iff.mpr ?_)
      have hu_pos : 0 < ‖u‖ := by
        have : η_out ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _); linarith
      let u' : Euc 2 := ‖u‖⁻¹ • u
      have hu'1 : ‖u'‖ = 1 := by
        dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
      have hu'A : u' ∈ A_ret := by
        refine ⟨hu'1.le, fun j => ?_⟩
        have htri := norm_sub_norm_le u' ((S1.C l).u j)
        rw [hu'1] at htri; linarith [(S1.C l).size_in (S1.δ l) j]
      refine ⟨(u', v'), ⟨⟨hu'A, Or.inl hu'1⟩, mem_closedBall_zero_iff.mpr hv'1⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, lt_of_le_of_lt hdv hεg_le⟩
      rw [dist_eq_norm, show u - u' = -(‖u‖⁻¹ - 1) • u by dsimp only [u']; module, norm_smul, norm_neg,
        Real.norm_of_nonneg (by rw [sub_nonneg]; exact one_le_inv₀ hu_pos |>.mpr huA.1),
        sub_mul, one_mul, inv_mul_cancel₀ hu_pos.ne']
      linarith
    · have hcol_ok : (u, v) ∈ W_col := hηcol_sub (Metric.mem_thickening_iff.mpr
        ⟨(u, v'), ⟨huA, mem_closedBall_zero_iff.mpr hv'1⟩, by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact lt_of_le_of_lt hdv hεg_col⟩)
      refine ⟨hcol_ok.1, ?_⟩
      rintro (hi | hc)
      · have hbox : F (euc2ProdToEuc4 (u, v)) ∈ G.B_box :=
          G.hNar_in_box u (hnar.trans (by linarith)) v (by linarith)
        exact Set.disjoint_left.mp hf_disj_Bbox hi hbox
      · exact hcol_ok.2 hc
    · refine hη₀_sub (Metric.mem_thickening_iff.mpr ?_)
      have hdu_ge : (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖ := huA.2 j
      have hdu_pos : 0 < ‖u - (S1.C l).u j‖ := lt_of_lt_of_le ((S1.C l).size_pos (S1.δ l) j) hdu_ge
      let u' : Euc 2 := (S1.C l).u j + ((S1.δ l).1 j / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j)
      have hu'j : ‖u' - (S1.C l).u j‖ = (S1.δ l).1 j := by
        dsimp only [u']; rw [add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg ((S1.C l).size_pos (S1.δ l) j).le hdu_pos.le),
          div_mul_cancel₀ _ hdu_pos.ne']
      have hu'A : u' ∈ A_ret := by
        refine ⟨?_, fun m => ?_⟩
        · calc ‖u'‖ = ‖(S1.C l).u j + (u' - (S1.C l).u j)‖ := by abel_nf
            _ ≤ ‖(S1.C l).u j‖ + ‖u' - (S1.C l).u j‖ := norm_add_le _ _
            _ ≤ 1 := by rw [hu'j]; exact ((S1.C l).size_in (S1.δ l) j).le
        · by_cases hmj : m = j
          · rw [hmj, hu'j]
          · have htri := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) ((S1.C l).u j - u')
            rw [show ((S1.C l).u j - (S1.C l).u m) - ((S1.C l).u j - u') = u' - (S1.C l).u m by abel,
              norm_sub_rev ((S1.C l).u j) u', hu'j] at htri
            linarith [(S1.C l).size_gap (S1.δ l) (Ne.symm hmj)]
      have hduu' : dist u u' ≤ 2 * r_loc := by
        have hcoef : (1 : ℝ) - (S1.δ l).1 j / ‖u - (S1.C l).u j‖ =
            (‖u - (S1.C l).u j‖ - (S1.δ l).1 j) / ‖u - (S1.C l).u j‖ := by
          field_simp [hdu_pos.ne']
        have hsub : u - u' = ((‖u - (S1.C l).u j‖ - (S1.δ l).1 j) / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j) := by
          rw [← hcoef]; dsimp only [u']; module
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hdu_pos.le),
          div_mul_cancel₀ _ hdu_pos.ne']
        linarith
      refine ⟨(u', v'), ⟨⟨hu'A, Or.inr ⟨j, hnot, hu'j⟩⟩, mem_closedBall_zero_iff.mpr hv'1⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_le_of_lt hduu' hrloc_le, lt_of_le_of_lt hdv hεg_le⟩
  let K_guard : Set M := F '' (euc2ProdToEuc4 '' (B_guard ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_guard)))
  have hKguard_cl : IsClosed K_guard := by
    have h1 : IsCompact (euc2ProdToEuc4 '' (B_guard ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_guard))) :=
      (hBg_cpt.prod (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε_guard))).image euc2ProdToEuc4CLM.continuous
    refine (h1.image_of_continuousOn (hOK.2.1.continuousOn.mono ?_)).isClosed
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact (hBg_in_Wg u hu v (mem_closedBall_zero_iff.mp hv)).1
  have hKguard_disj_img : Disjoint K_img K_guard := by
    rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact (hBg_in_Wg u hu v (mem_closedBall_zero_iff.mp hv)).2 (Or.inl hy)
  have hKguard_disj_col : Disjoint K_col K_guard := by
    rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact (hBg_in_Wg u hu v (mem_closedBall_zero_iff.mp hv)).2 (Or.inr hy)
  -- Step 3: Compact trimmed base `A_trim` buffered away from `{‖u‖ = 1}`, `B_nar`, AND `.localFill` seams!
  let A_trim : Set (Euc 2) :=
    {u ∈ A_ret | ‖u‖ ≤ 1 - η_out / 2 ∧ r_nar_eff / 2 ≤ Metric.infDist u B_nar ∧
      ∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j → (S1.δ l).1 j + r_loc / 2 ≤ ‖u - (S1.C l).u j‖}
  have hAtrim_cpt : IsCompact A_trim := by
    have hLoc_cl : IsClosed {u : Euc 2 | ∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j →
        (S1.δ l).1 j + r_loc / 2 ≤ ‖u - (S1.C l).u j‖} := by
      have hEq : {u : Euc 2 | ∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j →
          (S1.δ l).1 j + r_loc / 2 ≤ ‖u - (S1.C l).u j‖} =
          ⋂ j : Fin (S1.C l).g, if S1.isParTorus l j then Set.univ else
            {u : Euc 2 | (S1.δ l).1 j + r_loc / 2 ≤ ‖u - (S1.C l).u j‖} := by ext u; simp
      rw [hEq]
      exact isClosed_iInter fun j => by
        split_ifs
        · exact isClosed_univ
        · exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    exact hAret_cpt.of_isClosed_subset
      (hAret_cpt.isClosed.inter
        ((isClosed_le continuous_norm continuous_const).inter
          ((isClosed_le continuous_const (Metric.continuous_infDist_pt B_nar)).inter hLoc_cl)))
      fun _ h => h.1
  let W_ok : Set (Euc 2 × Euc 2) :=
    euc2ProdToEuc4 ⁻¹' (UF ∩ F ⁻¹' (U_shell ∩ (K_cur ∪ K_col)ᶜ))
  have hWok_open : IsOpen W_ok :=
    (hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1
      (hU_open.inter (hK_cl.union hKcol_cl).isOpen_compl)).preimage euc2ProdToEuc4CLM.continuous
  have hAtrim_sub_Wok : A_trim ×ˢ Metric.closedBall (0 : Euc 2) 1 ⊆ W_ok := by
    rintro ⟨u, v⟩ ⟨⟨huA, hu_out, hu_nar, hu_loc⟩, hv⟩
    have hv1 := mem_closedBall_zero_iff.mp hv
    have hu1 : ‖u‖ < 1 := by linarith
    have hnotB : u ∉ B_nar :=
      (hBnar_cpt.isClosed.notMem_iff_infDist_pos hBnar_ne).mpr (by linarith)
    have hy_ret := hF_mem_S1 u huA v hv1
    refine ⟨hKret_sub ⟨(u, v), ⟨huA, hv⟩, rfl⟩, hS1_shell (hRet_sub_S1 hy_ret), ?_⟩
    rintro (hK | hC)
    · exact hF_lt1_notK u huA hu1 hnotB (fun j hnot => by linarith [hu_loc j hnot]) ⟨v, hv⟩ hK
    · exact Set.disjoint_left.mp hKcol_disj_S1 hC (hRet_sub_S1 hy_ret)
  obtain ⟨δ_ok, hδok0, hδok_sub⟩ :=
    (hAtrim_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open hWok_open hAtrim_sub_Wok
  -- Sphere-disjointness of the puncture seam rings `{‖u - u_j‖ = δ_j} × ClosedD2`:
  let S_ring0 : Set (Euc 2 × Euc 2) :=
    ({u ∈ A_ret | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}) ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hSring0_cpt : IsCompact S_ring0 := by
    refine (hAret_cpt.of_isClosed_subset (IsClosed.inter (s₂ := {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j})
      hAret_cpt.isClosed ?_) fun _ h => h.1).prod
      (isCompact_closedBall (0 : Euc 2) 1)
    have hEq : {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} =
        ⋃ j : Fin (S1.C l).g, {u : Euc 2 | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} := by ext u; simp
    change IsClosed {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}
    rw [hEq]
    exact isClosed_iUnion_of_finite fun j => isClosed_eq (continuous_id.sub continuous_const).norm continuous_const
  let W_sph : Set (Euc 2 × Euc 2) :=
    euc2ProdToEuc4 ⁻¹' (UF ∩ F ⁻¹' (Set.range sph_l.sphere.core)ᶜ)
  have hWsph_open : IsOpen W_sph :=
    (hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1
      (isCompact_range sph_l.sphere.core.continuous).isClosed.isOpen_compl).preimage
      euc2ProdToEuc4CLM.continuous
  have hSring0_sub_Wsph : S_ring0 ⊆ W_sph := by
    rintro ⟨u, v⟩ ⟨⟨huA, j, hdj⟩, hv⟩
    refine ⟨hKret_sub ⟨(u, v), ⟨huA, hv⟩, rfl⟩, ?_⟩
    change F (euc2ProdToEuc4 (u, v)) ∉ Set.range sph_l.sphere.core
    have hmem : F (euc2ProdToEuc4 (u, v)) ∈ F '' (handleToEuc4 ''
        {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) :=
      ⟨euc2ProdToEuc4 (u, v), ⟨(⟨u, mem_closedBall_zero_iff.mpr huA.1⟩, ⟨v, hv⟩), hdj, rfl⟩, rfl⟩
    rw [← (S1.t l).hbase_inter_torus j] at hmem
    intro hS
    exact Set.disjoint_left.mp (sph_l.clear_stage1Tor l j) hS hmem.2
  obtain ⟨δ_sph, hδsph0, hδsph_sub⟩ := hSring0_cpt.exists_thickening_subset_open hWsph_open hSring0_sub_Wsph
  let δ_good : ℝ := min
    (min (min (δ_ok / 4) (r_inj / 8)) (min (η_out / 4) (r_nar_eff / 4)))
    (min (min (m_rad / 4) (m_gap / 4)) (min (min (δ_sph / 4) ε_guard) (r_loc / 4)))
  have hδg0 : 0 < δ_good :=
    lt_min (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (lt_min (by positivity) hεg0) (by positivity)))
  have hδg_ok : δ_good ≤ δ_ok / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδg_inj : δ_good ≤ r_inj / 8 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδg_out : δ_good ≤ η_out / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδg_nar : δ_good ≤ r_nar_eff / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδg_rad : δ_good ≤ m_rad / 4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδg_gap : δ_good ≤ m_gap / 4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδg_sph : δ_good ≤ δ_sph / 4 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδg_epsg : δ_good ≤ ε_guard :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδg_rloc : δ_good ≤ r_loc / 4 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let δ_u : ℝ := δ_good / 4
  let ε : ℝ := δ_good / 4
  let δ_max : ℝ := δ_good / 16
  have hδu0 : 0 < δ_u := by positivity
  have hε0 : 0 < ε := by positivity
  have hδmax0 : 0 < δ_max := by positivity
  -- `A_ext d`: extends ONLY across `.parallelTorus` seams while staying clear of `{‖u‖ = 1}`, `B_nar`, and `.localFill`!
  let A_ext : ℝ → Set (Euc 2) := fun d =>
    {u : Euc 2 | ‖u‖ ≤ 1 - η_out ∧ r_nar_eff ≤ Metric.infDist u B_nar ∧
      (∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j → (S1.δ l).1 j + r_loc ≤ ‖u - (S1.C l).u j‖) ∧
      (∀ j : Fin (S1.C l).g, S1.isParTorus l j → (S1.δ l).1 j - d ≤ ‖u - (S1.C l).u j‖)}
  have hAext_cpt : ∀ d : ℝ, IsCompact (A_ext d) := fun d => by
    have hLoc_cl : IsClosed {u : Euc 2 | ∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j →
        (S1.δ l).1 j + r_loc ≤ ‖u - (S1.C l).u j‖} := by
      have hEq : {u : Euc 2 | ∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j →
          (S1.δ l).1 j + r_loc ≤ ‖u - (S1.C l).u j‖} =
          ⋂ j : Fin (S1.C l).g, if S1.isParTorus l j then Set.univ else
            {u : Euc 2 | (S1.δ l).1 j + r_loc ≤ ‖u - (S1.C l).u j‖} := by ext u; simp
      rw [hEq]
      exact isClosed_iInter fun j => by
        split_ifs
        · exact isClosed_univ
        · exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hPar_cl : IsClosed {u : Euc 2 | ∀ j : Fin (S1.C l).g, S1.isParTorus l j →
        (S1.δ l).1 j - d ≤ ‖u - (S1.C l).u j‖} := by
      have hEq : {u : Euc 2 | ∀ j : Fin (S1.C l).g, S1.isParTorus l j →
          (S1.δ l).1 j - d ≤ ‖u - (S1.C l).u j‖} =
          ⋂ j : Fin (S1.C l).g, if S1.isParTorus l j then
            {u : Euc 2 | (S1.δ l).1 j - d ≤ ‖u - (S1.C l).u j‖} else Set.univ := by ext u; simp
      rw [hEq]
      exact isClosed_iInter fun j => by
        split_ifs
        · exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm
        · exact isClosed_univ
    refine (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        ((isClosed_le continuous_const (Metric.continuous_infDist_pt B_nar)).inter
          (hLoc_cl.inter hPar_cl)))
      fun u hu => mem_closedBall_zero_iff.mpr (by linarith [hu.1])
  have hAext_ne : ∀ d : ℝ, 0 ≤ d → (A_ext d).Nonempty := fun d hd =>
    ⟨sph_l.x_hit.1, by linarith, by linarith,
      fun j _ => by linarith [hrloc_xhit j, sph_l.x_hit_ret j],
      fun j _ => by linarith [sph_l.x_hit_ret j]⟩
  have hAext_near_Atrim : ∀ d : ℝ, 0 ≤ d → d ≤ δ_good / 2 → ∀ w ∈ A_ext d,
      ∃ w' ∈ A_trim, dist w w' ≤ d := by
    intro d hd0 hd_le w hw
    by_cases hret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖w - (S1.C l).u j‖
    · exact ⟨w, ⟨⟨by linarith [hw.1], hret⟩, by linarith [hw.1], by linarith [hw.2.1],
        fun j hnot => by linarith [hw.2.2.1 j hnot]⟩, by simpa using hd0⟩
    · push Not at hret
      rcases hret with ⟨j, hlt⟩
      have hj_par : S1.isParTorus l j := by
        by_contra hnot; linarith [hw.2.2.1 j hnot]
      have hdw_lo : (S1.δ l).1 j - d ≤ ‖w - (S1.C l).u j‖ := hw.2.2.2 j hj_par
      have hdw_pos : 0 < ‖w - (S1.C l).u j‖ := by linarith [hmrad_le j]
      let t_sc : ℝ := (S1.δ l).1 j / ‖w - (S1.C l).u j‖
      let w' : Euc 2 := (S1.C l).u j + t_sc • (w - (S1.C l).u j)
      have hw'_dist : dist w w' ≤ d := by
        have hcoef : (1 : ℝ) - t_sc = -(((S1.δ l).1 j - ‖w - (S1.C l).u j‖) / ‖w - (S1.C l).u j‖) := by
          dsimp only [t_sc]; field_simp [hdw_pos.ne']; ring
        have hsub : w - w' = -(((S1.δ l).1 j - ‖w - (S1.C l).u j‖) / ‖w - (S1.C l).u j‖) • (w - (S1.C l).u j) := by
          rw [← hcoef]; dsimp only [w']; module
        rw [dist_eq_norm, hsub, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg (by linarith) hdw_pos.le),
          div_mul_cancel₀ _ hdw_pos.ne']
        linarith
      have hw'_j : ‖w' - (S1.C l).u j‖ = (S1.δ l).1 j := by
        dsimp only [w', t_sc]; rw [add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg ((S1.C l).size_pos (S1.δ l) j).le hdw_pos.le),
          div_mul_cancel₀ _ hdw_pos.ne']
      refine ⟨w', ⟨⟨?_, fun m => ?_⟩, ?_, ?_, fun m hnot => ?_⟩, hw'_dist⟩
      · have := norm_sub_norm_le w' w; rw [← dist_eq_norm, dist_comm] at this; linarith [hw.1]
      · by_cases hmj : m = j
        · rw [hmj, hw'_j]
        · have htri := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) ((S1.C l).u j - w')
          rw [show ((S1.C l).u j - (S1.C l).u m) - ((S1.C l).u j - w') = w' - (S1.C l).u m by abel,
            norm_sub_rev ((S1.C l).u j) w', hw'_j] at htri
          linarith [(S1.C l).size_gap (S1.δ l) (Ne.symm hmj)]
      · have := norm_sub_norm_le w' w; rw [← dist_eq_norm, dist_comm] at this; linarith [hw.1]
      · have hlip := Metric.infDist_le_infDist_add_dist (x := w) (y := w') (s := B_nar)
        linarith [hw.2.1]
      · have htri := norm_sub_norm_le (w - (S1.C l).u m) (w - w')
        rw [show (w - (S1.C l).u m) - (w - w') = w' - (S1.C l).u m by abel,
          ← dist_eq_norm w w'] at htri
        linarith [hw.2.2.1 m hnot]
  have hCth_sub_Wok : ∀ d : ℝ, 0 ≤ d → d ≤ δ_good / 2 →
      ∀ u ∈ Metric.cthickening δ_u (A_ext d), ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε → (u, v) ∈ W_ok := by
    intro d hd0 hd_le u hu v hv
    obtain ⟨w, hw, hduw⟩ := (hAext_cpt d).exists_infDist_eq_dist (hAext_ne d hd0) u
    have hduw_le : dist u w ≤ δ_u := by
      rw [← hduw]; exact ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp hu)
    obtain ⟨w', hw', hdww'⟩ := hAext_near_Atrim d hd0 hd_le w hw
    obtain ⟨v', hv'1, hdv⟩ := sub24_p2a_radial_proj_unit_dist v (2 * ε) (by positivity) hv
    refine hδok_sub (Metric.mem_thickening_iff.mpr ⟨(w', v'), ⟨hw', mem_closedBall_zero_iff.mpr hv'1⟩, ?_⟩)
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt ((dist_triangle u w w').trans (add_le_add hduw_le hdww')) (by dsimp only [δ_u]; linarith),
      lt_of_le_of_lt hdv (by dsimp only [ε]; linarith)⟩
  have hCth_sub_inj : ∀ d : ℝ, 0 ≤ d → d ≤ δ_good / 2 →
      euc2ProdToEuc4 '' (((A_ret ∪ A_ext d) ∪ Metric.cthickening δ_u (A_ext d)) ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ Metric.thickening r_inj K_ret := by
    intro d hd0 hd_le
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    obtain ⟨v', hv'1, hdv⟩ := sub24_p2a_radial_proj_unit_dist v (2 * ε) (by positivity) hv_le
    have hu_near : ∃ w' ∈ A_ret, dist u w' ≤ δ_u + d := by
      rcases hu with (huR | huE) | huC
      · exact ⟨u, huR, by rw [dist_self]; positivity⟩
      · obtain ⟨w', hw', hdw⟩ := hAext_near_Atrim d hd0 hd_le u huE
        exact ⟨w', hw'.1, hdw.trans (by linarith)⟩
      · obtain ⟨w, hw, hduw⟩ := (hAext_cpt d).exists_infDist_eq_dist (hAext_ne d hd0) u
        have hduw_le : dist u w ≤ δ_u := by
          rw [← hduw]; exact ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp huC)
        obtain ⟨w', hw', hdww'⟩ := hAext_near_Atrim d hd0 hd_le w hw
        exact ⟨w', hw'.1, (dist_triangle u w w').trans (add_le_add hduw_le hdww')⟩
    obtain ⟨w', hw'R, hduw'⟩ := hu_near
    refine Metric.mem_thickening_iff.mpr
      ⟨euc2ProdToEuc4 (w', v'), ⟨(w', v'), ⟨hw'R, mem_closedBall_zero_iff.mpr hv'1⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, sub24_p2a_euc2ProdToEuc4_sub]
    calc ‖euc2ProdToEuc4 (u - w', v - v')‖
        ≤ ‖u - w'‖ + ‖v - v'‖ := sub24_p2a_norm_euc2ProdToEuc4_le _ _
      _ = dist u w' + dist v v' := by rw [dist_eq_norm, dist_eq_norm]
      _ ≤ (δ_u + d) + 2 * ε := add_le_add hduw' hdv
      _ < r_inj := by dsimp only [δ_u, ε]; linarith
  -- Step 4: Smooth transversality re-smoothing on `A_ext (2 * δ_max)`!
  let g : Euc 2 → M := fun u => F (euc2ProdToEuc4 (u, 0))
  let U_g : Set (Euc 2) := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' UF
  have hUg_open : IsOpen U_g :=
    hOK.1.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hg_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U_g :=
    hOK.2.1.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
      fun _ hu => hu
  have hA2max_sub_Ug : A_ext (2 * δ_max) ⊆ U_g := fun u hu =>
    (hCth_sub_Wok (2 * δ_max) (by positivity) (by dsimp only [δ_max]; linarith) u
      (Metric.self_subset_cthickening (A_ext (2 * δ_max)) hu) 0 (by simp; positivity)).1
  obtain ⟨B_tr, surf_tr, hsurf_sm, hsurf_cov⟩ :=
    r2b_chart_local_transv_cover hUg_open (hAext_cpt (2 * δ_max)) hA2max_sub_Ug hg_cd
  let Q_core : Set M := g '' A_ext (2 * δ_max)
  have hQcore_cl : IsClosed Q_core :=
    ((hAext_cpt (2 * δ_max)).image_of_continuousOn (hg_cd.continuousOn.mono hA2max_sub_Ug)).isClosed
  have hΦ'_disj_Q : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D) Q_core := by
    rw [Set.disjoint_left]; rintro y hy ⟨u, hu, rfl⟩
    exact (hCth_sub_Wok (2 * δ_max) (by positivity) (by dsimp only [δ_max]; linarith) u
      (Metric.self_subset_cthickening (A_ext (2 * δ_max)) hu) 0 (by simp; positivity)).2.2
      (Or.inr (Set.image_mono hth'_sub hy))
  obtain ⟨f_sm, U_f, hUf_open, hLens_Uf, hf_cd, hf_sm_bdry, hf_sm_disj, hf_sm_shell, hf_sm_tr, -⟩ :=
    s32c_resmooth_transv_on_lens P.continuous_r hc hL hcL hη_lip (hK_cl.union hKguard_cl)
      hρ'0 hρ'1
      (hΦ_sm.mono (hth'_sub.trans hcth_sub))
      (hΦ_inj.mono (hth'_sub.trans hcth_sub))
      (fun z hz => hΦ_bij z (hcth_sub (hth'_sub hz)))
      (Disjoint.union_right (hKcol_disj_K.mono_left (Set.image_mono hth'_sub))
        (hKguard_disj_col.mono_left (Set.image_mono hth'_sub)))
      (fun y hy => hΦ_shell y (Set.image_mono (hth'_sub.trans hcth_sub) hy))
      hf_cont hf_bdry
      (Disjoint.union_right hf_disj_Kcur hKguard_disj_img)
      hf_shell
      zero_lt_one hQcore_cl hΦ'_disj_Q hsurf_sm
  -- Step 5: Finiteness of hits on `A_ext δ_max` → pick `δ_seam ∈ (0, δ_max)`!
  have hHit_away_guard : ∀ p ∈ parabLens2D, ∀ x ∈ A_ext (2 * δ_max), f_sm p = g x →
      ‖x‖ < 1 - η_out ∧ r_nar_eff < Metric.infDist x B_nar ∧
      ∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j → (S1.δ l).1 j + r_loc < ‖x - (S1.C l).u j‖ := by
    intro p hp x hx hfx
    refine ⟨lt_of_le_of_ne hx.1 fun hEq => ?_, lt_of_le_of_ne hx.2.1 fun hEq => ?_,
      fun j hnot => lt_of_le_of_ne (hx.2.2.1 j hnot) fun hEq => ?_⟩
    · have hxR : x ∈ A_ret := ⟨by linarith, fun j => by
        have htri := norm_sub_norm_le x ((S1.C l).u j)
        rw [hEq] at htri; linarith [hηout_in j]⟩
      exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
        (Or.inr ⟨euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨⟨hxR, Or.inl (by linarith)⟩,
          mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩, hfx.symm⟩)
    · have hx_th : x ∈ Metric.thickening m_sep B_nar :=
        (Metric.mem_thickening_iff_infDist_lt hBnar_ne).mpr (by linarith)
      have hx_sep := hmsep_sub hx_th
      have hx_notB : x ∉ B_nar :=
        (hBnar_cpt.isClosed.notMem_iff_infDist_pos hBnar_ne).mpr (by linarith)
      have hxR : x ∈ A_ret := ⟨(mem_ball_zero_iff.mp hx_sep.1).le, fun j => by
        have hnot_ball : x ∉ Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) := by
          rcases G.hNar_punc_dichot j with hsub | hdisj
          · exact fun h => hx_notB (hsub h)
          · exact Set.mem_iInter.mp hx_sep.2 ⟨j, hdisj⟩
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot_ball
        exact hnot_ball.le⟩
      exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
        (Or.inr ⟨euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨⟨hxR, Or.inr (Or.inl (by linarith))⟩,
          mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩, hfx.symm⟩)
    · have hxR : x ∈ A_ret := ⟨by linarith [hx.1], fun m => by
        by_cases hmj : m = j
        · rw [hmj, ← hEq]; linarith
        · have htri := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) ((S1.C l).u j - x)
          rw [show ((S1.C l).u j - (S1.C l).u m) - ((S1.C l).u j - x) = x - (S1.C l).u m by abel,
            norm_sub_rev ((S1.C l).u j) x, ← hEq] at htri
          linarith [hrloc_gap j m (Ne.symm hmj)]⟩
      exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
        (Or.inr ⟨euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨⟨hxR, Or.inr (Or.inr ⟨j, hnot, by linarith⟩)⟩,
          mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩, hfx.symm⟩)
  have hAext_int : ∀ (d : ℝ) (x : Euc 2), ‖x‖ < 1 - η_out → r_nar_eff < Metric.infDist x B_nar →
      (∀ j : Fin (S1.C l).g, ¬ S1.isParTorus l j → (S1.δ l).1 j + r_loc < ‖x - (S1.C l).u j‖) →
      (∀ j : Fin (S1.C l).g, S1.isParTorus l j → (S1.δ l).1 j - d < ‖x - (S1.C l).u j‖) →
      x ∈ interior (A_ext d) := by
    intro d x h1 h2 h3 h4
    let V : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ < 1 - η_out} ∩ {u : Euc 2 | r_nar_eff < Metric.infDist u B_nar} ∩
        (⋂ j : Fin (S1.C l).g, if S1.isParTorus l j then Set.univ else
          {u : Euc 2 | (S1.δ l).1 j + r_loc < ‖u - (S1.C l).u j‖}) ∩
        (⋂ j : Fin (S1.C l).g, if S1.isParTorus l j then
          {u : Euc 2 | (S1.δ l).1 j - d < ‖u - (S1.C l).u j‖} else Set.univ)
    have hV_open : IsOpen V :=
      (((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const (Metric.continuous_infDist_pt B_nar))).inter
        (isOpen_iInter_of_finite fun j => by
          split_ifs
          · exact isOpen_univ
          · exact isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)).inter
        (isOpen_iInter_of_finite fun j => by
          split_ifs
          · exact isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
          · exact isOpen_univ)
    have hV_sub : V ⊆ A_ext d := fun u ⟨⟨⟨hu1, hu2⟩, hu3⟩, hu4⟩ =>
      ⟨hu1.le, hu2.le,
        fun j hnot => by
          have h := Set.mem_iInter.mp hu3 j; simp only [hnot, ↓reduceIte] at h; exact h.le,
        fun j hpar => by
          have h := Set.mem_iInter.mp hu4 j; simp only [hpar, ↓reduceIte] at h; exact h.le⟩
    exact mem_interior.mpr ⟨V, hV_sub, hV_open,
      ⟨⟨⟨h1, h2⟩, Set.mem_iInter.mpr fun j => by
          by_cases hp : S1.isParTorus l j
          · simp only [hp, ↓reduceIte]; trivial
          · simp only [hp, ↓reduceIte]; exact h3 j hp⟩,
       Set.mem_iInter.mpr fun j => by
          by_cases hp : S1.isParTorus l j
          · simp only [hp, ↓reduceIte]; exact h4 j hp
          · simp only [hp, ↓reduceIte]; trivial⟩⟩
  let S_hit_max : Set (Euc 2) := {p ∈ parabLens2D | ∃ x ∈ A_ext δ_max, f_sm p = g x}
  have hShit_max_fin : S_hit_max.Finite := by
    have hK_cpt : IsCompact (g '' A_ext δ_max) :=
      (hAext_cpt δ_max).image_of_continuousOn (hg_cd.continuousOn.mono fun u hu => hA2max_sub_Ug
        ⟨hu.1, hu.2.1, hu.2.2.1, fun j hpar => by linarith [hu.2.2.2 j hpar]⟩)
    have hShit_cpt : IsCompact S_hit_max := by
      have hEq : S_hit_max = parabLens2D ∩ f_sm ⁻¹' (g '' A_ext δ_max) := by
        ext p; simp [S_hit_max, eq_comm]
      rw [hEq]
      exact isCompact_parabLens2D.of_isClosed_subset
        ((hf_cd.continuousOn.mono hLens_Uf).preimage_isClosed_of_isClosed
          isCompact_parabLens2D.isClosed hK_cpt.isClosed)
        (fun _ h => h.1)
    have h2_inj : Set.InjOn F (euc2ProdToEuc4 '' (A_ext (2 * δ_max) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
      hrinj.mono ((Set.image_mono (Set.prod_mono
        (fun u hu => Or.inl (Or.inr hu)) Set.Subset.rfl)).trans
        (hCth_sub_inj (2 * δ_max) (by positivity) (by dsimp only [δ_max]; linarith)))
    refine s32c_finite_of_compact_isolated hShit_cpt fun p hpS => ?_
    obtain ⟨hpL, x, hxM, hfx⟩ := hpS
    have hx2 : x ∈ A_ext (2 * δ_max) := ⟨hxM.1, hxM.2.1, hxM.2.2.1, fun j hp => by linarith [hxM.2.2.2 j hp]⟩
    have hx_o := hHit_away_guard p hpL x hx2 hfx
    have hxInt : x ∈ interior (A_ext (2 * δ_max)) :=
      hAext_int (2 * δ_max) x hx_o.1 hx_o.2.1 hx_o.2.2 fun j hp => by linarith [hxM.2.2.2 j hp]
    have hpInt : p ∈ parabLensInt2D := by
      by_contra hnotInt
      have hpB : p ∈ parabLensBdry2D := by
        refine ⟨hpL.1, ?_⟩
        by_contra hnot; push Not at hnot
        have h1 : |p 0| < 1 := lt_of_le_of_ne hpL.1 fun habs => by
          have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
          exact hnot.1 (le_antisymm (by linarith [hpL.2.2]) (by linarith [hpL.2.1]))
        exact hnotInt ⟨h1, lt_of_le_of_ne hpL.2.1 (Ne.symm hnot.1), lt_of_le_of_ne hpL.2.2 hnot.2⟩
      have hcol : f_sm p ∈ Φ_col '' Metric.thickening ρ' parabLensBdry4D := by
        rw [hf_sm_bdry p hpB]
        exact ⟨_, Metric.self_subset_thickening hρ'0 parabLensBdry4D ⟨by simp, by simp, hpB.1, hpB.2⟩, rfl⟩
      exact Set.disjoint_left.mp hΦ'_disj_Q hcol ⟨x, hx2, hfx.symm⟩
    obtain ⟨rU, hrU0, hrUsub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D p hpInt
    have htr : IsManifoldTransverseAt 4 g f_sm x p :=
      hsurf_cov f_sm p (hf_sm_tr p hpL ⟨x, hx2, hfx.symm⟩) x hx2
    obtain ⟨ρ, _, _, _, hρ0, _, _, _, _, _, _, huniq⟩ :=
      r2b_transverse_hit_to_meridian_circle hOK.1
        (hA2max_sub_Ug hx2) hOK.2.1 (hOK.2.2.1 _ (hA2max_sub_Ug hx2))
        hUf_open (hLens_Uf hpL) hf_cd hfx htr isOpen_interior hxInt (half_pos hrU0) zero_lt_one
        ((Metric.closedBall_subset_ball (half_lt_self hrU0)).trans
          (hrUsub.trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf)))
        (fun u hu v hv => (hCth_sub_Wok (2 * δ_max) (by positivity) (by dsimp only [δ_max]; linarith) u
          (Metric.self_subset_cthickening (A_ext (2 * δ_max)) (interior_subset hu)) v (by linarith)).1)
    refine ⟨ρ, hρ0, fun q ⟨hqB, hqS⟩ => ?_⟩
    by_contra hqp
    rcases hqS with ⟨_, x', hx'M, hfqx'⟩
    have hx'2 : x' ∈ A_ext (2 * δ_max) := ⟨hx'M.1, hx'M.2.1, hx'M.2.2.1, fun j hp => by linarith [hx'M.2.2.2 j hp]⟩
    obtain ⟨u, huInt, v, hv0, hv1, hfquv⟩ := huniq q (Metric.ball_subset_closedBall hqB) hqp
    have hEq_z : euc2ProdToEuc4 (x', 0) = euc2ProdToEuc4 (u, v) :=
      h2_inj ⟨(x', 0), ⟨hx'2, mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩
        ⟨(u, v), ⟨interior_subset huInt, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
        (hfqx'.symm.trans hfquv)
    have hv_zero : (0 : Euc 2) = v := by
      have := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq_z
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
    rw [← hv_zero, norm_zero] at hv0; exact lt_irrefl 0 hv0
  choose x_of hx_ofM hx_of_eq using fun p : S_hit_max => p.2.2
  let Bad_δ : Set ℝ :=
    ⋃ p : S_hit_max, ⋃ j : Fin (S1.C l).g, {(S1.δ l).1 j - ‖x_of p - (S1.C l).u j‖}
  have hBad_fin : Bad_δ.Finite := by
    let _ : Finite S_hit_max := hShit_max_fin.to_subtype
    exact Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_singleton _
  obtain ⟨δ_seam, ⟨hδs0, hδs_lt⟩, hδs_notBad⟩ := ((Set.Ioo_infinite hδmax0).sdiff hBad_fin).nonempty
  -- Step 6: Meridian caps `hCap_all` at every `x ∈ interior (A_ext δ_seam)` via `Sub24_06C1`!
  let A_full : Set (Euc 2) := A_ret ∪ A_ext δ_seam
  let K_ring : Set M := F '' (euc2ProdToEuc4 ''
    ({u ∈ A_ext δ_seam | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j} ×ˢ
      Metric.closedBall (0 : Euc 2) 1))
  have hKring_cl : IsClosed K_ring := by
    have hU_cpt : IsCompact {u ∈ A_ext δ_seam | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j} := by
      refine (hAext_cpt δ_seam).of_isClosed_subset (IsClosed.inter
        (s₂ := {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j}) (hAext_cpt δ_seam).isClosed ?_) fun _ h => h.1
      have hEq : {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j} =
          ⋃ j : Fin (S1.C l).g, {u : Euc 2 | ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j} := by ext u; simp
      change IsClosed {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j}
      rw [hEq]
      exact isClosed_iUnion_of_finite fun j => isClosed_le (continuous_id.sub continuous_const).norm continuous_const
    have h1 : IsCompact (euc2ProdToEuc4 '' ({u ∈ A_ext δ_seam | ∃ j : Fin (S1.C l).g,
        ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j} ×ˢ Metric.closedBall (0 : Euc 2) 1)) :=
      (hU_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    refine (h1.image_of_continuousOn (hOK.2.1.continuousOn.mono ?_)).isClosed
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu, _⟩, hv⟩, rfl⟩
    exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u
      (Metric.self_subset_cthickening (A_ext δ_seam) hu) v (by linarith [mem_closedBall_zero_iff.mp hv])).1
  have hSph_disj_ring : Disjoint (Set.range sph_l.sphere.core) K_ring := by
    rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨⟨huE, j, hdj⟩, hv⟩, rfl⟩, rfl⟩
    have hj_par : S1.isParTorus l j := by
      by_contra hnot; linarith [huE.2.2.1 j hnot]
    have hdw_lo : (S1.δ l).1 j - δ_seam ≤ ‖u - (S1.C l).u j‖ := huE.2.2.2 j hj_par
    have hdw_pos : 0 < ‖u - (S1.C l).u j‖ := by dsimp only [δ_max] at hδs_lt; linarith [hmrad_le j]
    let u' : Euc 2 := (S1.C l).u j + ((S1.δ l).1 j / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j)
    have hduu' : dist u u' ≤ δ_seam := by
      have hcoef : (1 : ℝ) - (S1.δ l).1 j / ‖u - (S1.C l).u j‖ =
          -(((S1.δ l).1 j - ‖u - (S1.C l).u j‖) / ‖u - (S1.C l).u j‖) := by
        field_simp [hdw_pos.ne']; ring
      have hsub : u - u' = -(((S1.δ l).1 j - ‖u - (S1.C l).u j‖) / ‖u - (S1.C l).u j‖) • (u - (S1.C l).u j) := by
        rw [← hcoef]; dsimp only [u']; module
      rw [dist_eq_norm, hsub, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg (by linarith) hdw_pos.le),
        div_mul_cancel₀ _ hdw_pos.ne']
      linarith
    have hu'j : ‖u' - (S1.C l).u j‖ = (S1.δ l).1 j := by
      dsimp only [u']; rw [add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg ((S1.C l).size_pos (S1.δ l) j).le hdw_pos.le),
        div_mul_cancel₀ _ hdw_pos.ne']
    have hu'A : u' ∈ A_ret := by
      refine ⟨?_, fun m => ?_⟩
      · have := norm_sub_norm_le u' u; rw [← dist_eq_norm, dist_comm] at this
        dsimp only [δ_max] at hδs_lt; linarith [huE.1]
      · by_cases hmj : m = j
        · rw [hmj, hu'j]
        · have htri := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) ((S1.C l).u j - u')
          rw [show ((S1.C l).u j - (S1.C l).u m) - ((S1.C l).u j - u') = u' - (S1.C l).u m by abel,
            norm_sub_rev ((S1.C l).u j) u', hu'j] at htri
          linarith [(S1.C l).size_gap (S1.δ l) (Ne.symm hmj)]
    have hmem_W : (u, v) ∈ W_sph := hδsph_sub (Metric.mem_thickening_iff.mpr
      ⟨(u', v), ⟨⟨hu'A, j, hu'j⟩, hv⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        dsimp only [δ_max] at hδs_lt; linarith⟩)
    exact hmem_W.2 hy
  have hDinj_inj : Set.InjOn F (euc2ProdToEuc4 ''
      ((A_full ∪ Metric.cthickening δ_u (A_ext δ_seam)) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
    hrinj.mono (hCth_sub_inj δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith))
  have hAfull_sub_S1ring : F '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2)) ⊆
      K_ring ∪ (S1.T l).stage.toThickened.thickening := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨huR | huE, hv⟩, rfl⟩, rfl⟩
    · exact Or.inr (hRet_sub_S1 (hF_mem_S1 u huR v (mem_closedBall_zero_iff.mp hv)))
    · by_cases hret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖
      · exact Or.inr (hRet_sub_S1 (hF_mem_S1 u ⟨by linarith [huE.1], hret⟩ v (mem_closedBall_zero_iff.mp hv)))
      · push Not at hret; rcases hret with ⟨j, hlt⟩
        exact Or.inl ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨⟨huE, j, hlt.le⟩, hv⟩, rfl⟩, rfl⟩
  have hBnar_miss_sph : Disjoint
      (F '' (euc2ProdToEuc4 '' ((A_ret ∩ B_nar) ×ˢ Metric.closedBall (0 : Euc 2) 1)))
      (Set.range sph_l.sphere.core) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨_, huB⟩, hv⟩, rfl⟩, rfl⟩ hS
    have hbox : F (euc2ProdToEuc4 (u, v)) ∈ G.B_box :=
      G.hNar_in_box u (by rw [Metric.infDist_zero_of_mem huB]; positivity [G.hrnar0]) v
        (by linarith [mem_closedBall_zero_iff.mp hv, G.hεbox0])
    exact Set.disjoint_left.mp G.hBbox_disj_sph hbox hS
  have hCap_strict : ∀ u₀ : Euc 2, u₀ ∈ Metric.cthickening δ_u (A_ext δ_seam) →
      ‖u₀‖ < 1 → u₀ ∉ B_nar →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u₀ - (S1.C l).u j‖) →
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = F (euc2ProdToEuc4 (u₀, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_cur ∪ F '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) ∧
        Set.range D_mer ⊆ U_shell := by
    intro u₀ hu₀C hu₀1 hu₀_notB hu₀_ret
    have hBase_avoid' : ∀ u : Euc 2, ‖u‖ < 1 →
        (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
        u ∉ B_nar → ∀ v : ClosedD2,
        F (euc2ProdToEuc4 (u, v.1)) ∉ K_cur ∪ K_ring := by
      intro u hu1 huret hunotB v hmem
      rcases hmem with hK | hR
      · exact hF_lt1_notK u ⟨hu1.le, fun j => (huret j).le⟩ hu1 hunotB (fun j _ => huret j) v hK
      · rcases hR with ⟨_, ⟨⟨u', v'⟩, ⟨⟨hu'E, j, hdj⟩, hv'⟩, rfl⟩, hEq⟩
        have hz_eq : euc2ProdToEuc4 (u', v') = euc2ProdToEuc4 (u, v.1) :=
          hDinj_inj ⟨(u', v'), ⟨Or.inl (Or.inr hu'E), mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv'])⟩, rfl⟩
            ⟨(u, v.1), ⟨Or.inl (Or.inl ⟨hu1.le, fun j => (huret j).le⟩), mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp v.2])⟩, rfl⟩
            hEq
        have hu_eq : u' = u := by
          have := congrArg (fun w => (euc4ToEuc2Prod w).1) hz_eq
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        rw [hu_eq] at hdj; linarith [huret j]
    have hSmall := sub24_stage1_base_meridian_cap_avoid_disc Qv hLift S1 l sph_l
      G.D_nar G.hNar_sub G.hNar_punc_dichot
      (hK_cl.union hKring_cl) hU_open (Disjoint.union_right hSph_avoid.symm hSph_disj_ring)
      hSph_shell hBnar_miss_sph hBase_avoid' (hRet_sub_S1.trans hS1_shell) G.hx_not_Bnar
      hu₀1 hu₀_ret hu₀_notB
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
      have hv_c : Continuous (fun p : unitInterval × BoundaryS1 =>
          min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) • p.2.1) :=
        ht_c.smul (continuous_subtype_val.comp continuous_snd)
      have harg : Continuous (fun p : unitInterval × BoundaryS1 =>
          euc2ProdToEuc4 (u₀, min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) • p.2.1)) :=
        euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk hv_c)
      exact hOK.2.1.continuousOn.comp_continuous harg fun p => by
        refine (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u₀ hu₀C _ ?_).1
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
      have hmin_eq : min s (1 + ε) = s := min_eq_left hs_le
      rw [hmin_eq]
      have hns : ‖s • w.1‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
      have hok := hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u₀ hu₀C
        (s • w.1) (by rw [hns]; linarith)
      refine ⟨?_, hok.2.1⟩
      rintro (hK | ⟨_, ⟨⟨u', v'⟩, ⟨hu'f, hv'⟩, rfl⟩, hEq⟩)
      · exact hok.2.2 (Or.inl hK)
      · have hz_eq : euc2ProdToEuc4 (u', v') = euc2ProdToEuc4 (u₀, s • w.1) :=
          hDinj_inj ⟨(u', v'), ⟨Or.inl hu'f, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv'])⟩, rfl⟩
            ⟨(u₀, s • w.1), ⟨Or.inr hu₀C, mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩
            hEq
        have hv_eq : v' = s • w.1 := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).2) hz_eq
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hv'1 := mem_closedBall_zero_iff.mp hv'
        rw [hv_eq, hns] at hv'1; linarith
  have hCap_all : ∀ x ∈ interior (A_ext δ_seam),
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = F (euc2ProdToEuc4 (x, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_cur ∪ F '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) ∧
        Set.range D_mer ⊆ U_shell := by
    intro x hxInt
    have hxE : x ∈ A_ext δ_seam := interior_subset hxInt
    by_cases hstrict : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖x - (S1.C l).u j‖
    · exact hCap_strict x (Metric.self_subset_cthickening (A_ext δ_seam) hxE) (by linarith [hxE.1])
        ((hBnar_cpt.isClosed.notMem_iff_infDist_pos hBnar_ne).mpr (by linarith [hxE.2.1])) hstrict
    · push Not at hstrict
      rcases hstrict with ⟨j, hle⟩
      have hj_par : S1.isParTorus l j := by
        by_contra hnot; linarith [hxE.2.2.1 j hnot]
      have hdx_lo : (S1.δ l).1 j - δ_seam ≤ ‖x - (S1.C l).u j‖ := hxE.2.2.2 j hj_par
      have hdx_pos : 0 < ‖x - (S1.C l).u j‖ := by dsimp only [δ_max] at hδs_lt; linarith [hmrad_le j]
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
      have hseg_cth : ∀ t : unitInterval, (1 - (t : ℝ)) • x + (t : ℝ) • x' ∈ Metric.cthickening δ_u (A_ext δ_seam) := fun t => by
        refine Metric.mem_cthickening_iff.mpr ?_
        have hd : dist ((1 - (t : ℝ)) • x + (t : ℝ) • x') x ≤ δ_u := by
          rw [dist_eq_norm, show (1 - (t : ℝ)) • x + (t : ℝ) • x' - x = (t : ℝ) • (x' - x) by module,
            norm_smul, Real.norm_of_nonneg t.2.1]
          calc (t : ℝ) * ‖x' - x‖ ≤ 1 * (2 * δ_seam) :=
                mul_le_mul t.2.2 hdx' (norm_nonneg _) zero_le_one
            _ ≤ δ_u := by dsimp only [δ_u, δ_max] at hδs_lt ⊢; linarith
        exact (Metric.infEDist_le_edist_of_mem hxE).trans (by
          rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hd)
      have hx'C : x' ∈ Metric.cthickening δ_u (A_ext δ_seam) := by simpa using hseg_cth 1
      have hx'1 : ‖x'‖ < 1 := by
        have := norm_sub_norm_le x' x; dsimp only [δ_max] at hδs_lt; linarith [hxE.1]
      have hx'_notB : x' ∉ B_nar := by
        refine (hBnar_cpt.isClosed.notMem_iff_infDist_pos hBnar_ne).mpr ?_
        have hlip := Metric.infDist_le_infDist_add_dist (x := x) (y := x') (s := B_nar)
        rw [dist_comm, dist_eq_norm] at hlip
        dsimp only [δ_max] at hδs_lt; linarith [hxE.2.1]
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
          dsimp only [δ_max] at hδs_lt; linarith [hmgap_le j m (Ne.symm hmj)]
      obtain ⟨D', hD'b, hD'd, hD's⟩ := hCap_strict x' hx'C hx'1 hx'_notB hx'_ret
      let H_slide : C(unitInterval × BoundaryS1, M) :=
        ⟨fun p => F (euc2ProdToEuc4 ((1 - (p.1 : ℝ)) • x + (p.1 : ℝ) • x', (1 + ε) • p.2.1)), by
          have ht1 : Continuous (fun p : unitInterval × BoundaryS1 => (1 - (p.1 : ℝ)) • x) :=
            (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const
          have ht2 : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ) • x') :=
            (continuous_subtype_val.comp continuous_fst).smul continuous_const
          have hu_c : Continuous (fun p : unitInterval × BoundaryS1 => (1 - (p.1 : ℝ)) • x + (p.1 : ℝ) • x') :=
            ht1.add ht2
          have hv_c : Continuous (fun p : unitInterval × BoundaryS1 => (1 + ε) • p.2.1) :=
            (continuous_subtype_val.comp continuous_snd).const_smul (1 + ε)
          have harg : Continuous (fun p : unitInterval × BoundaryS1 =>
              euc2ProdToEuc4 ((1 - (p.1 : ℝ)) • x + (p.1 : ℝ) • x', (1 + ε) • p.2.1)) :=
            euc2ProdToEuc4CLM.continuous.comp (hu_c.prodMk hv_c)
          exact hOK.2.1.continuousOn.comp_continuous harg fun p =>
            (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) _
              (hseg_cth p.1) ((1 + ε) • p.2.1) (by
                rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 p.2, mul_one]; linarith)).1⟩
      let γ_x : C(BoundaryS1, M) :=
        ⟨fun z => F (euc2ProdToEuc4 (x, (1 + ε) • z.1)), by
          have hv_c : Continuous (fun z : BoundaryS1 => (1 + ε) • z.1) :=
            continuous_subtype_val.const_smul (1 + ε)
          have harg : Continuous (fun z : BoundaryS1 => euc2ProdToEuc4 (x, (1 + ε) • z.1)) :=
            euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk hv_c)
          exact hOK.2.1.continuousOn.comp_continuous harg fun z =>
            (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) x
              (Metric.self_subset_cthickening (A_ext δ_seam) hxE) ((1 + ε) • z.1) (by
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
          have hok := hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith)
            ((1 - (t : ℝ)) • x + (t : ℝ) • x') (hseg_cth t) ((1 + ε) • z.1) (by rw [hnv]; linarith)
          rcases hK with hKe | ⟨_, ⟨⟨u', v'⟩, ⟨hu'f, hv'⟩, rfl⟩, hEq'⟩
          · exact hok.2.2 (Or.inl hKe)
          · have hz_eq : euc2ProdToEuc4 (u', v') = euc2ProdToEuc4 ((1 - (t : ℝ)) • x + (t : ℝ) • x', (1 + ε) • z.1) :=
              hDinj_inj ⟨(u', v'), ⟨Or.inl hu'f, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv'])⟩, rfl⟩
                ⟨((1 - (t : ℝ)) • x + (t : ℝ) • x', (1 + ε) • z.1), ⟨Or.inr (hseg_cth t),
                  mem_closedBall_zero_iff.mpr (by rw [hnv]; linarith)⟩, rfl⟩
                hEq'
            have hv_eq : v' = (1 + ε) • z.1 := by
              have := congrArg (fun q => (euc4ToEuc2Prod q).2) hz_eq
              simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
            have hv'1 := mem_closedBall_zero_iff.mp hv'
            rw [hv_eq, hnv] at hv'1; linarith
      · rintro _ ⟨w, rfl⟩
        rcases hDs w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
        · exact hD's ⟨w', hw'⟩
        · rw [← hEq]
          exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith)
            ((1 - (t : ℝ)) • x + (t : ℝ) • x') (hseg_cth t) ((1 + ε) • z.1) (by
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 z, mul_one]; linarith)).2.1
  -- Step 7: Call `s32c_single_chart_pushdown_with_u_guard`!
  obtain ⟨f', hf'_cont, hf'_bdry, hf'_disj, hf'_shell⟩ :=
    s32c_single_chart_pushdown_with_u_guard hOK.1 hOK.2.1 hOK.2.2.1
      (hAext_cpt δ_seam) (hAext_ne δ_seam hδs0.le) Set.subset_union_right
      (fun u ⟨huF, huNot⟩ => by
        rcases huF with huR | huE
        · refine ⟨huR, ?_⟩
          by_contra hnot; push Not at hnot
          exact huNot ⟨by linarith, by linarith,
            fun j hnotJ => by linarith [hnot.2.2 j hnotJ],
            fun j _ => by linarith [huR.2 j]⟩
        · exact (huNot huE).elim)
      hδu0 hε0
      (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
          exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u hu v
            (mem_closedBall_zero_iff.mp hv)).1)
      hDinj_inj hUf_open hLens_Uf hf_cd
      (K_avoid := K_cur) (U_shell := U_shell)
      (hf_sm_disj.mono_right Set.subset_union_left)
      (by rintro _ ⟨p, hp, rfl⟩; exact hf_sm_shell p hp)
      (by rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hK
          exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u hu v
            (mem_closedBall_zero_iff.mp hv)).2.2 (Or.inl hK))
      (by rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
          exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u hu v
            (mem_closedBall_zero_iff.mp hv)).2.1)
      (fun p hp u huB v hv hEq =>
        Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
          (Or.inr ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨huB,
            mem_closedBall_zero_iff.mpr (by dsimp only [ε] at hv; linarith)⟩, rfl⟩, hEq.symm⟩))
      (by rw [Set.disjoint_left]; rintro _ ⟨p, hpB, rfl⟩ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hEq⟩
          have hcol : f_sm p ∈ K_col := by
            rw [hf_sm_bdry p hpB]
            exact ⟨_, Metric.self_subset_cthickening parabLensBdry4D ⟨by simp, by simp, hpB.1, hpB.2⟩, rfl⟩
          rw [← hEq] at hcol
          exact (hCth_sub_Wok δ_seam hδs0.le (by dsimp only [δ_max] at hδs_lt; linarith) u hu v
            (mem_closedBall_zero_iff.mp hv)).2.2 (Or.inr hcol))
      (fun p hp x hxS hfx => by
        have hxM : x ∈ A_ext δ_max := ⟨hxS.1, hxS.2.1, hxS.2.2.1, fun j hpar => by linarith [hxS.2.2.2 j hpar]⟩
        have hx2 : x ∈ A_ext (2 * δ_max) := ⟨hxM.1, hxM.2.1, hxM.2.2.1, fun j hpar => by linarith [hxM.2.2.2 j hpar]⟩
        have hxo := hHit_away_guard p hp x hx2 hfx
        refine hAext_int δ_seam x hxo.1 hxo.2.1 hxo.2.2 fun j hpar => lt_of_le_of_ne (hxS.2.2.2 j hpar) fun hEq => ?_
        have hpS : p ∈ S_hit_max := ⟨hp, x, hxM, hfx⟩
        have hxeq : x = x_of ⟨p, hpS⟩ := by
          have hz := hrinj
            (hCth_sub_inj δ_max hδmax0.le (by dsimp only [δ_max]; linarith)
              ⟨(x, 0), ⟨Or.inl (Or.inr hxM), mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩)
            (hCth_sub_inj δ_max hδmax0.le (by dsimp only [δ_max]; linarith)
              ⟨(x_of ⟨p, hpS⟩, 0), ⟨Or.inl (Or.inr (hx_ofM ⟨p, hpS⟩)), mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩)
            (hfx.symm.trans (hx_of_eq ⟨p, hpS⟩))
          have := congrArg (fun w => (euc4ToEuc2Prod w).1) hz
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        apply hδs_notBad
        refine Set.mem_iUnion.mpr ⟨⟨p, hpS⟩, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
        rw [Set.mem_singleton_iff, ← hxeq]; linarith)
      (fun p hp x hxS hfx =>
        have hx2 : x ∈ A_ext (2 * δ_max) := ⟨hxS.1, hxS.2.1, hxS.2.2.1, fun j hpar => by linarith [hxS.2.2.2 j hpar]⟩
        hsurf_cov f_sm p (hf_sm_tr p hp ⟨x, hx2, hfx.symm⟩) x hx2)
      hCap_all
  refine ⟨f', hf'_cont, fun p hpB => (hf'_bdry p hpB).trans (hf_sm_bdry p hpB), ?_,
    fun p hp => hf'_shell ⟨p, hp, rfl⟩⟩
  refine hf'_disj.mono_right (Set.union_subset_union_right _ ?_)
  rw [← hImg_eq]
  exact Set.image_mono (Set.image_mono (Set.prod_mono Set.subset_union_left Set.Subset.rfl))

end Pass2ASingleLabel

/-! ## Section 4: Full Narrow-Shell Pass 2A Driver & Family Wrapper -/

section Pass2AFullDriver

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1800000 in
/-- **Full Narrow-Shell Pass 2A Driver (`sub24_pass2A_clear_all_retainedBases_narrowShell`)**:
Clears ALL Stage-1 retained bases `⋃ l, S1.B.swarmRetainedBase S1.ρ l` inside `< (7 / 20) * R`
from the Pass-0 + Pass-1 output `f₁` (avoiding `s24cBaseObs Qv K_nar ∪ s24cLocalFillUnion S1 ∪ ⋃ l, (G_all l).B_box`
inside `< (3 / 10) * R`), preserving `s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪ s24cLocalFillUnion S1`! -/
theorem sub24_pass2A_clear_all_retainedBases_narrowShell
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε_s1 Z_extra S1)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (c_out : ℝ)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (G_all : ∀ l : Qv.Q.S.κ, Sub24Pass2ANarrowGuardData Qv hLift S1 c_out l (sph l).x_hit.1 (Set.range (sph l).sphere.core))
    (hForBbox_disj_ret : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (G_all m).B_box (S1.B.swarmRetainedBase S1.ρ l))
    (hForBbox_disj_sph : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (G_all m).B_box (Set.range (sph l).sphere.core))
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f₁ : Euc 2 → M}
    (hf₁_cont : ContinuousOn f₁ parabLens2D)
    (hf₁_bdry : ∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₁_disj : Disjoint (f₁ '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪
        s24cLocalFillUnion S1 ∪
        ⋃ m : Qv.Q.S.κ, (G_all m).B_box))
    (hf₁_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f₁ p)) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₂ : Euc 2 → M,
      ContinuousOn f₂ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₂ '' parabLens2D)
        (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪
          s24cLocalFillUnion S1 ∪
          ⋃ l : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ l) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₂ p)) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  classical
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let K_nar : Set M := sub24NarrowClosedShellUnionC Qv c_out
  have hKnar_cl : IsClosed K_nar := sub24_narrowClosedShellUnionC_isClosed Qv c_out hFull.cornerChart_lf
  have hKnar_sub : K_nar ⊆ s24cParTorusShellUnion Qv := sub24_narrowClosedShellUnionC_sub_shell Qv c_out
  have hK0_cl : IsClosed (s24cBaseObs Qv K_nar ∪ s24cLocalFillUnion S1) :=
    (s24cBaseObs_isClosed Qv hLift hFull hKnar_cl).union (s24cLocalFillUnion_isClosed S1)
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (7 / 20)).toFinset
  let B_box_fin : Set M := ⋃ m ∈ L_fin, (G_all m).B_box
  have hBboxfin_cl : IsClosed B_box_fin :=
    L_fin.finite_toSet.isClosed_biUnion fun m _ => (G_all m).hBbox_cl
  -- Shrink `ρ_c` to `ρ_col` so `Φ_col '' thickening ρ_col parabLensBdry4D` avoids `B_box_fin` too!
  have hBdry4_disj : Disjoint (Φ_col '' parabLensBdry4D) B_box_fin := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hz0, hz3, hz1, hz2⟩, rfl⟩ hB
    let p : Euc 2 := WithLp.toLp 2 ![z 1, z 2]
    have hp : p ∈ parabLensBdry2D := ⟨hz1, hz2⟩
    have hzEq : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] = z := by
      ext k; fin_cases k
      · exact hz0.symm
      · rfl
      · rfl
      · exact hz3.symm
    have hfp : f₁ p = Φ_col z := (hf₁_bdry p hp).trans (congrArg Φ_col hzEq)
    rcases Set.mem_iUnion₂.mp hB with ⟨m, _, hm⟩
    exact Set.disjoint_left.mp hf₁_disj
      ⟨p, sub24_parabLensBdry2D_subset_parabLens2D hp, hfp⟩
      (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
  let W_col : Set Euc4 := Metric.thickening ρ_c parabLensBdry4D ∩ Φ_col ⁻¹' B_box_finᶜ
  have hWcol_open : IsOpen W_col :=
    hΦ_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hBboxfin_cl.isOpen_compl
  obtain ⟨ρ_a, hρa0, hρa_sub⟩ :=
    isCompact_parabLensBdry4D.exists_thickening_subset_open hWcol_open fun z hz =>
      ⟨Metric.self_subset_thickening hρc0 parabLensBdry4D hz,
        fun h => Set.disjoint_left.mp hBdry4_disj ⟨z, hz, rfl⟩ h⟩
  let ρ_col : ℝ := min ρ_a ρ_c
  have hρcol0 : 0 < ρ_col := lt_min hρa0 hρc0
  have hρcol1 : ρ_col < 1 / 4 := (min_le_right _ _).trans_lt hρc1
  have hTh_sub_c : Metric.thickening ρ_col parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.thickening_mono (min_le_right _ _) _
  have hTh_sub_a : Metric.thickening ρ_col parabLensBdry4D ⊆ Metric.thickening ρ_a parabLensBdry4D :=
    Metric.thickening_mono (min_le_left _ _) _
  have hΦ_disj_Bbox : Disjoint (Φ_col '' Metric.thickening ρ_col parabLensBdry4D) B_box_fin := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hB
    exact (hρa_sub (hTh_sub_a hz)).2 hB
  have hRet_cl (m : Qv.Q.S.κ) : IsClosed (S1.B.swarmRetainedBase S1.ρ m) := by
    have hA_cpt := r2b_stage1_Aret_isCompact Qv hLift S1 m
    have hEq : S1.B.swarmRetainedBase S1.ρ m =
        (S1.B.base m).F (S1.ρ m) '' (euc2ProdToEuc4 ''
          ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C m).g, (S1.δ m).1 j ≤ ‖u - (S1.C m).u j‖} ×ˢ
            Metric.closedBall (0 : Euc 2) 1)) := by
      ext y; constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨handleToEuc4 p, ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨u, v⟩, ⟨⟨hu1, huret⟩, hv⟩, rfl⟩, rfl⟩
        exact ⟨euc2ProdToEuc4 (u, v), ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), huret, rfl⟩, rfl⟩
    rw [hEq]
    exact (((hA_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).image
      (s24c_baseF_continuous S1 m)).isClosed
  have hRet_sub_T (m : Qv.Q.S.κ) : S1.B.swarmRetainedBase S1.ρ m ⊆ (S1.T m).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq m]; exact Set.subset_union_left
  have hSph_disj_K0 (l : Qv.Q.S.κ) :
      Disjoint (s24cBaseObs Qv K_nar ∪ s24cLocalFillUnion S1) (Set.range (sph l).sphere.core) := by
    rw [Set.disjoint_right]; rintro y hy (((hV | hCr) | hP) | hloc)
    · exact Set.disjoint_left.mp (sph l).clear_stage4Obs hy hV
    · rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph l).clear_crescent m) hy hm
    · rcases Set.mem_iUnion.mp (hKnar_sub hP) with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph l).clear_parTorusShell m) hy hm
    · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
      cases hk : S1.kind m j with
      | parallelTorus => simp [hk] at hj
      | localFill =>
        simp only [hk] at hj
        exact Set.disjoint_left.mp ((sph l).clear_allLocalFill m j
          (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk])) hy hj
  have hInd : ∀ done : Finset Qv.Q.S.κ, done ⊆ L_fin →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (s24cBaseObs Qv K_nar ∪ s24cLocalFillUnion S1 ∪
            (⋃ m ∈ done, S1.B.swarmRetainedBase S1.ρ m) ∪
            (⋃ m ∈ L_fin \ done, (G_all m).B_box)) ∧
        (∀ m ∈ L_fin \ done, ∀ y ∈ f '' parabLens2D ∩ S1.B.swarmRetainedBase S1.ρ m,
          dist (r p₀) (r y) < (3 / 10 : ℝ) * R) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (7 / 20 : ℝ) * R) := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₁, hf₁_cont, hf₁_bdry, ?_, fun m _ y hy => ?_, fun p hp => ?_⟩
      · rw [Set.disjoint_left]; rintro y hy (((hB | hL) | hD) | hC)
        · exact Set.disjoint_left.mp hf₁_disj hy (Or.inl (Or.inl hB))
        · exact Set.disjoint_left.mp hf₁_disj hy (Or.inl (Or.inr hL))
        · simp at hD
        · rcases Set.mem_iUnion₂.mp hC with ⟨m, _, hm⟩
          exact Set.disjoint_left.mp hf₁_disj hy (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
      · rcases hy.1 with ⟨p, hp, rfl⟩; exact hf₁_shell p hp
      · exact (hf₁_shell p hp).trans (by dsimp only [R]; linarith)
    | @insert l s hl_not ih =>
      intro hsub
      have hlL : l ∈ L_fin := hsub (Finset.mem_insert_self l s)
      have hsL : s ⊆ L_fin := fun m hm => hsub (Finset.mem_insert_of_mem hm)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_far, hf_s⟩ := ih hsL
      by_cases hAlready : Disjoint (f '' parabLens2D) (S1.B.swarmRetainedBase S1.ρ l)
      · refine ⟨f, hf_c, hf_b, ?_, fun m hm => hf_far m (by
            have := Finset.mem_sdiff.mp hm
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_s⟩
        rw [Set.disjoint_left]; rintro y hy (((hB | hL) | hD) | hC)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inl hB)))
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inr hL)))
        · rcases Set.mem_iUnion₂.mp hD with ⟨m, hm, hym⟩
          rcases Finset.mem_insert.mp hm with rfl | hms
          · exact Set.disjoint_left.mp hAlready hy hym
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩)))
        · rcases Set.mem_iUnion₂.mp hC with ⟨m, hm, hym⟩
          have hms := Finset.mem_sdiff.mp hm
          exact Set.disjoint_left.mp hf_d hy
            (Or.inr (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_sdiff.mpr ⟨hms.1, fun h => hms.2 (Finset.mem_insert_of_mem h)⟩, hym⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_R⟩ := Set.not_disjoint_iff.mp hAlready
        have hSh := sub24_pass2A_shell_30_to_35 Qv hLift S1 sph l hy₁_R
          (hf_far l (Finset.mem_sdiff.mpr ⟨hlL, hl_not⟩) y₁ ⟨hy₁_f, hy₁_R⟩)
        let K_far : Set M :=
          (⋃ m ∈ L_fin \ insert l s, S1.B.swarmRetainedBase S1.ρ m) ∩
            {y : M | (3 / 10 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_cur : Set M :=
          (s24cBaseObs Qv K_nar ∪ s24cLocalFillUnion S1) ∪
            (⋃ m ∈ s, S1.B.swarmRetainedBase S1.ρ m) ∪
            (⋃ m ∈ L_fin \ insert l s, (G_all m).B_box) ∪
            K_far
        have hKcur_cl : IsClosed K_cur :=
          ((hK0_cl.union (s.finite_toSet.isClosed_biUnion fun m _ => hRet_cl m)).union
            ((L_fin \ insert l s).finite_toSet.isClosed_biUnion fun m _ => (G_all m).hBbox_cl)).union
            (((L_fin \ insert l s).finite_toSet.isClosed_biUnion fun m _ => hRet_cl m).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
        have hΦ_disj_K : Disjoint (Φ_col '' Metric.thickening ρ_col parabLensBdry4D)
            (K_cur ∪ (S1.T l).stage.toThickened.thickening) := by
          rw [Set.disjoint_left]; rintro y hy (((((hB | hL) | hS) | hC) | hF) | hT)
          · have hB_full : y ∈ s24cBaseObs Qv (s24cParTorusShellUnion Qv) := by
              rcases hB with (h1 | h2) | h3
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr h2)
              · exact Or.inr (hKnar_sub h3)
            exact Set.disjoint_left.mp hΦ_disj (Set.image_mono hTh_sub_c hy) (Or.inl (Or.inl hB_full))
          · exact Set.disjoint_left.mp hΦ_disj (Set.image_mono hTh_sub_c hy) (Or.inr hL)
          · rcases Set.mem_iUnion₂.mp hS with ⟨m, _, hym⟩
            exact Set.disjoint_left.mp hΦ_disj (Set.image_mono hTh_sub_c hy)
              (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hRet_sub_T m hym⟩)))
          · rcases Set.mem_iUnion₂.mp hC with ⟨m, hm, hym⟩
            exact Set.disjoint_left.mp hΦ_disj_Bbox hy
              (Set.mem_iUnion₂.mpr ⟨m, (Finset.mem_sdiff.mp hm).1, hym⟩)
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨m, _, hym⟩
            exact Set.disjoint_left.mp hΦ_disj (Set.image_mono hTh_sub_c hy)
              (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hRet_sub_T m hym⟩)))
          · exact Set.disjoint_left.mp hΦ_disj (Set.image_mono hTh_sub_c hy)
              (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hT⟩)))
        have hKcur_sph : Disjoint K_cur (Set.range (sph l).sphere.core) := by
          rw [Set.disjoint_right]; rintro y hy ((((h0 | hS) | hC) | hF))
          · exact Set.disjoint_right.mp (hSph_disj_K0 l) hy h0
          · rcases Set.mem_iUnion₂.mp hS with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => hl_not (h ▸ hm)
            exact Set.disjoint_left.mp ((sph l).clear_foreignRetBase m hne.symm) hy hym
          · rcases Set.mem_iUnion₂.mp hC with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
            exact Set.disjoint_left.mp (hForBbox_disj_sph l m hne) hym hy
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
            exact Set.disjoint_left.mp ((sph l).clear_foreignRetBase m hne.symm) hy hym
        have hKcur_ret : K_cur ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
            s24cBaseObs Qv K_nar ∪ s24cLocalFillAt S1 l := by
          rintro y ⟨((((hB | hL) | hS) | hC) | hF), hyR⟩
          · exact Or.inl hB
          · rcases Set.mem_iUnion.mp hL with ⟨m, hm⟩
            by_cases hml : m = l
            · subst hml; exact Or.inr hm
            · rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
              cases hk : S1.kind m j with
              | parallelTorus => simp [hk] at hj
              | localFill =>
                simp only [hk] at hj
                have hnp : ¬ S1.isParTorus m j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
                exact False.elim (Set.disjoint_left.mp
                  (hCL.hLoc_disj_foreign_stage1 m j l hnp (Ne.symm hml)) hj (hRet_sub_T l hyR))
          · rcases Set.mem_iUnion₂.mp hS with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => hl_not (h ▸ hm)
            exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) (hRet_sub_T m hym) (hRet_sub_T l hyR))
          · rcases Set.mem_iUnion₂.mp hC with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
            exact False.elim (Set.disjoint_left.mp (hForBbox_disj_ret l m hne) hym hyR)
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
            exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) (hRet_sub_T m hym) (hRet_sub_T l hyR))
        have hf_disj_Kbox : Disjoint (f '' parabLens2D) (K_cur ∪ (G_all l).B_box) := by
          rw [Set.disjoint_left]; rintro y hy (((((hB | hL) | hS) | hC) | hF) | hBox)
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inl hB)))
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inr hL)))
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr hS))
          · rcases Set.mem_iUnion₂.mp hC with ⟨m, hm, hym⟩
            have hms := Finset.mem_sdiff.mp hm
            exact Set.disjoint_left.mp hf_d hy
              (Or.inr (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_sdiff.mpr ⟨hms.1, fun h => hms.2 (Finset.mem_insert_of_mem h)⟩, hym⟩))
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨m, hm, hym⟩
            have hms := Finset.mem_sdiff.mp hm
            have hlt := hf_far m (Finset.mem_sdiff.mpr ⟨hms.1, fun h => hms.2 (Finset.mem_insert_of_mem h)⟩)
              y ⟨hy, hym⟩
            have hge : (3 / 10 : ℝ) * R ≤ dist (r p₀) (r y) := hF.2
            linarith
          · exact Set.disjoint_left.mp hf_d hy
              (Or.inr (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_sdiff.mpr ⟨hlL, hl_not⟩, hBox⟩))
        obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ :=
          sub24_pass2A_base_step_narrowShell Qv hLift outCaps probe hCar_sub hProbe_sub hCresc_sub
            S1 hClear c_out l (sph l) (G_all l) (hCL.hLoc_disj_ret l) p₀
            hρcol0 hρcol1 (hΦ_sm.mono hTh_sub_c) (hΦ_inj.mono hTh_sub_c)
            (fun z hz => hΦ_bij z (hTh_sub_c hz))
            (fun y hy => hΦ_shell y (Set.image_mono hTh_sub_c hy))
            hSh.1 hSh.2.1 hKcur_cl
            (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
            hΦ_disj_K hKcur_sph hKcur_ret
            hf_c hf_b hf_disj_Kbox hf_s
        refine ⟨f', hf'_c, hf'_b, ?_, ?_, hf'_s⟩
        · rw [Set.disjoint_left]; rintro y hy (((hB | hL) | hD) | hC)
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hB)))))
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hL)))))
          · rcases Set.mem_iUnion₂.mp hD with ⟨m, hm, hym⟩
            rcases Finset.mem_insert.mp hm with rfl | hms
            · exact Set.disjoint_left.mp hf'_d hy (Or.inr hym)
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩)))))
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inr hC)))
        · intro m hm y ⟨hyf, hym⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hyf
            (Or.inl (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨m, hm, hym⟩, hge⟩))
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, _, hf₂_s⟩ := hInd L_fin (Finset.Subset.refl _)
  refine ⟨f₂, hf₂_c, hf₂_b, ?_, hf₂_s⟩
  rw [Set.disjoint_left]; rintro y hy ((hB | hL) | hR)
  · exact Set.disjoint_left.mp hf₂_d hy (Or.inl (Or.inl (Or.inl hB)))
  · exact Set.disjoint_left.mp hf₂_d hy (Or.inl (Or.inl (Or.inr hL)))
  · rcases Set.mem_iUnion.mp hR with ⟨l, hl⟩
    rcases hy with ⟨p, hp, rfl⟩
    have hlL : l ∈ L_fin :=
      (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (7 / 20)).mem_toFinset.mpr
        ⟨f₂ p, Or.inl (hRet_sub_T l hl), le_of_lt (hf₂_s p hp)⟩
    exact Set.disjoint_left.mp hf₂_d ⟨p, hp, rfl⟩
      (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hlL, hl⟩)))

/-- **Family Wrapper of Narrow-Shell Pass 2A (`sub24_pass2A_rawFamily_narrowShell`)**:
Takes Pass 0 + Pass 1's output `f₁` and clears ALL Stage-1 retained bases
`⋃ l, S1.B.swarmRetainedBase S1.ρ l` across every `i : B.Idx` inside `< (7 / 20) * R`,
preserving `s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪ s24cLocalFillUnion S1`! -/
theorem sub24_pass2A_rawFamily_narrowShell
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε_s1 Z_extra S1)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (c_out : ℝ)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (G_all : ∀ l : Qv.Q.S.κ, Sub24Pass2ANarrowGuardData Qv hLift S1 c_out l (sph l).x_hit.1 (Set.range (sph l).sphere.core))
    (hForBbox_disj_ret : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (G_all m).B_box (S1.B.swarmRetainedBase S1.ρ l))
    (hForBbox_disj_sph : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (G_all m).B_box (Set.range (sph l).sphere.core))
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (f₁ : B.Idx → Euc 2 → M)
    (hf₁_cont : ∀ i, ContinuousOn (f₁ i) parabLens2D)
    (hf₁_bdry : ∀ i p, p ∈ parabLensBdry2D →
      f₁ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₁_disj : ∀ i, Disjoint (f₁ i '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪
        s24cLocalFillUnion S1 ∪
        ⋃ m : Qv.Q.S.κ, (G_all m).B_box))
    (hf₁_shell : ∀ i p, p ∈ parabLens2D →
      dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁ i p)) <
        (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) :
    ∃ f₂ : B.Idx → Euc 2 → M,
      (∀ i, ContinuousOn (f₂ i) parabLens2D) ∧
      (∀ i p, p ∈ parabLensBdry2D →
        f₂ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      (∀ i, Disjoint (f₂ i '' parabLens2D)
        (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪
          s24cLocalFillUnion S1 ∪
          ⋃ l : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ l)) ∧
      (∀ i p, p ∈ parabLens2D →
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₂ i p)) <
          (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := by
  have hEach : ∀ i : B.Idx, ∃ f : Euc 2 → M,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D)
        (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪
          s24cLocalFillUnion S1 ∪
          ⋃ l : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ l) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := fun i => by
    have hth_sub : Metric.thickening (B.ρ_c i) parabLensBdry4D ⊆
        Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
      Metric.thickening_mono (B.hρc_lt_hi i).le _
    exact sub24_pass2A_clear_all_retainedBases_narrowShell Qv hLift hFull outCaps probe
      hCar_sub hProbe_sub hCresc_sub S1 hClear hCL c_out sph G_all
      hForBbox_disj_ret hForBbox_disj_sph
      (B.hρc0 i) ((B.hρc_lt_hi i).trans (B.hρhi_lt i))
      ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
      (fun z hz => B.hΦ_bij i z (hth_sub hz))
      ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
      (fun y hy => (B.hCol_shell i y (Set.image_mono hth_sub hy)).trans (by
        have hpos := (extra05_r1SlabClearRadius η_fill).pos
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))
        linarith))
      (hf₁_cont i) (hf₁_bdry i) (hf₁_disj i) (hf₁_shell i)
  choose f hf₁ hf₂ hf₃ hf₄ using hEach
  exact ⟨f, hf₁, hf₂, hf₃, hf₄⟩

end Pass2AFullDriver

#print axioms sub24_path_avoiding_balls_and_disc
#print axioms sub24_stage1_base_meridian_cap_avoid_disc
#print axioms sub24_pass2A_shell_30_to_35
#print axioms sub24_pass2A_base_step_narrowShell
#print axioms sub24_pass2A_clear_all_retainedBases_narrowShell
#print axioms sub24_pass2A_rawFamily_narrowShell

end Poincare4DModern.Core
