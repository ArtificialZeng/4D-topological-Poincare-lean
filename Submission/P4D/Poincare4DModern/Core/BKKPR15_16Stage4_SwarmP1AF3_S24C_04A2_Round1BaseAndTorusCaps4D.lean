import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_04A1_LocalFillAndChartHitCap4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06A0_TrimTorusAndSeamStrip4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step C — Module 04A2: Chart-Slide, Radial-Lift, Straightened-Base & Path-Driven Torus Meridian Caps
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_04A2_Round1BaseAndTorusCaps4D`)

Completes the Stage-1 meridian-cap toolkit for Frontier #3 `Sub2.4`, reusing compiled `S24C_04A1`,
`S2B_03B` (`S2BOwnBaseProbe.exists_straightened_baseChart`), `S32C_06A0`
(`s32c_seam_radial_strip_avoids_torus`, `s32c_torus_normal_shell_avoids_base`), and `R2B_03A`
(`r2b_seam_normal_taylor`):

1. **`s24c_chart_slide_meridian_cap`**: slides any chart meridian-cap family along a clean path `α`.
2. **`s24c_radial_lift_chart_cap`** & **`s24c_radial_lift_torus_cap`**: lifts meridian caps from
   `1 + ε₁` to any larger `1 + ε₂` across a clean radial annulus.
3. **`s24c_stage1_torus_meridian_cap_of_baseCap`**: builds a Stage-1 punctured-torus meridian cap
   along ANY clean path `γ` in `torusPunctured2D` to `torusPuncturedBdry`, requiring base clearance
   ONLY along the tiny radial exit strip `u_s + t • z_s` (`0 < t ≤ t₀`) plus a single base cap at
   `u_s + t₀ • z_s`!
4. **`s24c_straightened_baseChart_props`** & **`s24c_stage1_straightened_base_meridian_cap`**:
   100% unconditional Obstruction-14-free retained-base meridian caps for ANY `S24CRound1SphereOne`,
   allowing `K_ext` to contain `exactNeckAndSlab Qv l`, `v0AllCapBdy Qv`, `extra05E_crescentUnion Qv`,
   `s24cLocalFillUnion S1`, AND all foreign `S1.T m` (`m ≠ l`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace unitInterval Classical

section GenericSlideAndLift

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Slide a chart meridian-cap family from `α 1` back to `α 0` along any clean compact path
`α : C(unitInterval, Euc 2)` inside `A_ret` avoiding closed `K_avoid` inside open `U_shell`. -/
theorem s24c_chart_slide_meridian_cap
    {F : Euc4 → M} {UF : Set Euc4}
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    {A_ret : Set (Euc 2)} (hAret_cpt : IsCompact A_ret)
    (hKret_sub : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ UF)
    (hKret_inj : Set.InjOn F (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)))
    (α : C(unitInterval, Euc 2)) (hα_sub : ∀ t, α t ∈ A_ret)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hα_avoid : ∀ t (v : ClosedD2), F (euc2ProdToEuc4 (α t, v.1)) ∉ K_avoid)
    (hα_shell : ∀ t (v : ClosedD2), F (euc2ProdToEuc4 (α t, v.1)) ∈ U_shell)
    {ε₁ : ℝ} (hε₁0 : 0 < ε₁)
    (hCap₁ : ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
      ∃ D₁ : C(ClosedD2, M),
        (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = F (euc2ProdToEuc4 (α 1, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D₁)
          (K_avoid ∪ F '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1))) ∧
        Set.range D₁ ⊆ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D₀ : C(ClosedD2, M),
          (∀ z : BoundaryS1, D₀ (boundaryS1ToD2 z) = F (euc2ProdToEuc4 (α 0, (1 + ε) • z.1))) ∧
          Disjoint (Set.range D₀)
            (K_avoid ∪ F '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1))) ∧
          Set.range D₀ ⊆ U_shell := by
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ :=
    r2b_injOn_open_nhds_of_compact hUF_open hKret_cpt hKret_sub hF_cd hF_bij hKret_inj
  let K_α : Set Euc4 := euc2ProdToEuc4 '' (Set.range α ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKα_cpt : IsCompact K_α :=
    ((isCompact_range α.continuous).prod (isCompact_closedBall (0 : Euc 2) 1)).image
      euc2ProdToEuc4CLM.continuous
  let U_tube : Set Euc4 := Metric.thickening r_inj K_ret ∩ F ⁻¹' (U_shell ∩ K_avoidᶜ)
  have hUtube_open : IsOpen U_tube :=
    (hF_cd.continuousOn.mono hrinj_sub).isOpen_inter_preimage Metric.isOpen_thickening
      (hU_open.inter hK_cl.isOpen_compl)
  have hKα_sub : K_α ⊆ U_tube := by
    rintro _ ⟨⟨_, v⟩, ⟨⟨t, rfl⟩, hv⟩, rfl⟩
    exact ⟨Metric.self_subset_thickening hrinj0 K_ret ⟨(α t, v), ⟨hα_sub t, hv⟩, rfl⟩,
      hα_shell t ⟨v, hv⟩, hα_avoid t ⟨v, hv⟩⟩
  obtain ⟨r_t, hrt0, hrt_sub⟩ := hKα_cpt.exists_thickening_subset_open hUtube_open hKα_sub
  refine ⟨min ε₁ (r_t / 2), lt_min hε₁0 (half_pos hrt0), fun ε hε0 hε_le => ?_⟩
  obtain ⟨D₁, hD₁_bdy, hD₁_avoid, hD₁_shell⟩ := hCap₁ ε hε0 (hε_le.trans (min_le_left _ _))
  have hTube_pt : ∀ (t : unitInterval) (z : BoundaryS1),
      euc2ProdToEuc4 (α t, (1 + ε) • z.1) ∈ UF ∧
      F (euc2ProdToEuc4 (α t, (1 + ε) • z.1)) ∉ K_avoid ∪ F '' K_ret ∧
      F (euc2ProdToEuc4 (α t, (1 + ε) • z.1)) ∈ U_shell := fun t z => by
    have hth : euc2ProdToEuc4 (α t, (1 + ε) • z.1) ∈ Metric.thickening r_t K_α :=
      Metric.mem_thickening_iff.mpr
        ⟨euc2ProdToEuc4 (α t, z.1), ⟨(α t, z.1), ⟨⟨t, rfl⟩, sphere_subset_closedBall z.2⟩, rfl⟩,
         (s24c_euc2Prod_dist_le (α t) ((1 + ε) • z.1) (α t) z.1).trans_lt (by
           rw [dist_self, zero_add, dist_eq_norm, show (1 + ε) • z.1 - z.1 = ε • z.1 by module,
             norm_smul, Real.norm_of_nonneg hε0.le, norm_eq_one_of_boundaryS1 z, mul_one]
           exact lt_of_le_of_lt (hε_le.trans (min_le_right _ _)) (half_lt_self hrt0))⟩
    have hU := hrt_sub hth
    refine ⟨hrinj_sub hU.1, fun hK => hK.elim hU.2.2 fun ⟨z', hz'K, hEq⟩ => ?_, hU.2.1⟩
    have hEq_z := hrinj (Metric.self_subset_thickening hrinj0 K_ret hz'K) hU.1 hEq
    rcases hz'K with ⟨⟨_, v'⟩, ⟨_, hv'⟩, rfl⟩
    have hv_eq : v' = (1 + ε) • z.1 := by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun p => (euc4ToEuc2Prod p).2) hEq_z
    have hn : ‖(1 + ε) • z.1‖ ≤ 1 := hv_eq ▸ mem_closedBall_zero_iff.mp hv'
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 z, mul_one] at hn
    linarith
  let H_slide : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (α p.1, (1 + ε) • p.2.1)),
     hF_cd.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((α.continuous.comp continuous_fst).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (hTube_pt p.1 p.2).1⟩
  let γ₀ : C(BoundaryS1, M) :=
    ⟨fun z => F (euc2ProdToEuc4 (α 0, (1 + ε) • z.1)),
     H_slide.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨D₀, hD₀_bdy, hD₀_sub⟩ :=
    SwarmV5.swarm_glue_disc_and_boundary_homotopy D₁ γ₀ H_slide
      (fun _ => rfl) (fun z => (hD₁_bdy z).symm)
  refine ⟨D₀, hD₀_bdy, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hK
    rcases hD₀_sub w with hD | ⟨⟨t, z⟩, hEq⟩
    · exact Set.disjoint_left.mp hD₁_avoid hD hK
    · rw [← hEq] at hK; exact (hTube_pt t z).2.1 hK
  · rintro _ ⟨w, rfl⟩
    rcases hD₀_sub w with hD | ⟨⟨t, z⟩, hEq⟩
    · exact hD₁_shell hD
    · rw [← hEq]; exact (hTube_pt t z).2.2

/-- Radial annulus lift of a chart meridian cap from radius `1 + ε₁` to radius `1 + ε₂`. -/
lemma s24c_radial_lift_chart_cap
    {F : Euc4 → M} {UF : Set Euc4}
    (hF_cont : ContinuousOn F UF) {u₀ : Euc 2} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    {K_bad U_shell : Set M}
    (D₁ : C(ClosedD2, M))
    (hD₁_bdy : ∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = F (euc2ProdToEuc4 (u₀, (1 + ε₁) • z.1)))
    (hD₁_avoid : Disjoint (Set.range D₁) K_bad)
    (hD₁_shell : Set.range D₁ ⊆ U_shell)
    (hAnn : ∀ (s : ℝ) (z : BoundaryS1), 1 + ε₁ ≤ s → s ≤ 1 + ε₂ →
      euc2ProdToEuc4 (u₀, s • z.1) ∈ UF ∧
      F (euc2ProdToEuc4 (u₀, s • z.1)) ∉ K_bad ∧
      F (euc2ProdToEuc4 (u₀, s • z.1)) ∈ U_shell) :
    ∃ D₂ : C(ClosedD2, M),
      (∀ z : BoundaryS1, D₂ (boundaryS1ToD2 z) = F (euc2ProdToEuc4 (u₀, (1 + ε₂) • z.1))) ∧
      Disjoint (Set.range D₂) K_bad ∧
      Set.range D₂ ⊆ U_shell := by
  let rad : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * (1 + ε₂) + (t : ℝ) * (1 + ε₁)
  have hrad_b : ∀ t : unitInterval, 1 + ε₁ ≤ rad t ∧ rad t ≤ 1 + ε₂ := fun t => by
    dsimp only [rad]; constructor <;> nlinarith [t.2.1, t.2.2]
  let H : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (u₀, rad p.1 • p.2.1)),
     hF_cont.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk
         ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
           ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
           (continuous_subtype_val.comp continuous_snd))))
       fun p => (hAnn (rad p.1) p.2 (hrad_b p.1).1 (hrad_b p.1).2).1⟩
  let γ₂ : C(BoundaryS1, M) :=
    ⟨fun z => F (euc2ProdToEuc4 (u₀, (1 + ε₂) • z.1)),
     (H.continuous.comp (continuous_const.prodMk continuous_id)).congr fun z => by
       change F (euc2ProdToEuc4 (u₀, rad 0 • z.1)) = _; simp [rad]⟩
  obtain ⟨D₂, hD₂_bdy, hD₂_sub⟩ :=
    SwarmV5.swarm_glue_disc_and_boundary_homotopy D₁ γ₂ H
      (fun z => by change F (euc2ProdToEuc4 (u₀, rad 0 • z.1)) = F (euc2ProdToEuc4 (u₀, (1 + ε₂) • z.1)); simp [rad])
      (fun z => by change F (euc2ProdToEuc4 (u₀, rad 1 • z.1)) = _; rw [hD₁_bdy z]; simp [rad])
  refine ⟨D₂, hD₂_bdy, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hK
    rcases hD₂_sub w with hD | ⟨⟨t, z⟩, hEq⟩
    · exact Set.disjoint_left.mp hD₁_avoid hD hK
    · rw [← hEq] at hK; exact (hAnn (rad t) z (hrad_b t).1 (hrad_b t).2).2.1 hK
  · rintro _ ⟨w, rfl⟩
    rcases hD₂_sub w with hD | ⟨⟨t, z⟩, hEq⟩
    · exact hD₁_shell hD
    · rw [← hEq]; exact (hAnn (rad t) z (hrad_b t).1 (hrad_b t).2).2.2

/-- Radial annulus lift of a punctured-torus meridian cap from radius `1 + ε₁` to radius `1 + ε₂`. -/
lemma s24c_radial_lift_torus_cap
    {G : Euc4 → M} {UG : Set Euc4}
    (hG_cont : ContinuousOn G UG) {θ₀ φ₀ : BoundaryS1} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    {K_bad U_shell : Set M}
    (D₁ : C(ClosedD2, M))
    (hD₁_bdy : ∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) =
      G (torusThickMap θ₀.1 φ₀.1 ((1 + ε₁) • z.1)))
    (hD₁_avoid : Disjoint (Set.range D₁) K_bad)
    (hD₁_shell : Set.range D₁ ⊆ U_shell)
    (hAnn : ∀ (s : ℝ) (z : BoundaryS1), 1 + ε₁ ≤ s → s ≤ 1 + ε₂ →
      torusThickMap θ₀.1 φ₀.1 (s • z.1) ∈ UG ∧
      G (torusThickMap θ₀.1 φ₀.1 (s • z.1)) ∉ K_bad ∧
      G (torusThickMap θ₀.1 φ₀.1 (s • z.1)) ∈ U_shell) :
    ∃ D₂ : C(ClosedD2, M),
      (∀ z : BoundaryS1, D₂ (boundaryS1ToD2 z) = G (torusThickMap θ₀.1 φ₀.1 ((1 + ε₂) • z.1))) ∧
      Disjoint (Set.range D₂) K_bad ∧
      Set.range D₂ ⊆ U_shell := by
  let rad : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * (1 + ε₂) + (t : ℝ) * (1 + ε₁)
  have hrad_b : ∀ t : unitInterval, 1 + ε₁ ≤ rad t ∧ rad t ≤ 1 + ε₂ := fun t => by
    dsimp only [rad]; constructor <;> nlinarith [t.2.1, t.2.2]
  let H : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => G (torusThickMap θ₀.1 φ₀.1 (rad p.1 • p.2.1)),
     hG_cont.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((continuous_const (y := (θ₀.1, φ₀.1))).prodMk
           ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
             ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
             (continuous_subtype_val.comp continuous_snd))))
       fun p => (hAnn (rad p.1) p.2 (hrad_b p.1).1 (hrad_b p.1).2).1⟩
  let γ₂ : C(BoundaryS1, M) :=
    ⟨fun z => G (torusThickMap θ₀.1 φ₀.1 ((1 + ε₂) • z.1)),
     (H.continuous.comp (continuous_const.prodMk continuous_id)).congr fun z => by
       change G (torusThickMap θ₀.1 φ₀.1 (rad 0 • z.1)) = _; simp [rad]⟩
  obtain ⟨D₂, hD₂_bdy, hD₂_sub⟩ :=
    SwarmV5.swarm_glue_disc_and_boundary_homotopy D₁ γ₂ H
      (fun z => by change G (torusThickMap θ₀.1 φ₀.1 (rad 0 • z.1)) = G (torusThickMap θ₀.1 φ₀.1 ((1 + ε₂) • z.1)); simp [rad])
      (fun z => by change G (torusThickMap θ₀.1 φ₀.1 (rad 1 • z.1)) = _; rw [hD₁_bdy z]; simp [rad])
  refine ⟨D₂, hD₂_bdy, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hK
    rcases hD₂_sub w with hD | ⟨⟨t, z⟩, hEq⟩
    · exact Set.disjoint_left.mp hD₁_avoid hD hK
    · rw [← hEq] at hK; exact (hAnn (rad t) z (hrad_b t).1 (hrad_b t).2).2.1 hK
  · rintro _ ⟨w, rfl⟩
    rcases hD₂_sub w with hD | ⟨⟨t, z⟩, hEq⟩
    · exact hD₁_shell hD
    · rw [← hEq]; exact (hAnn (rad t) z (hrad_b t).1 (hrad_b t).2).2.2

end GenericSlideAndLift

section Round1Stage1Caps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma s24c_norm_euc2Prod_le (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have h := s24c_euc2Prod_dist_le u v 0 0
  simpa [dist_eq_norm, show euc2ProdToEuc4 (0, 0) = (0 : Euc4) by ext i; fin_cases i <;> rfl] using h

private lemma s24c_base_open_disj_torus
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    {u : Euc 2} (hu1 : ‖u‖ < 1) (huret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖)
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

set_option maxHeartbeats 2000000 in
/-- **Path-Driven Stage-1 Torus Meridian Cap from Any Local Base Cap (`s24c_stage1_torus_meridian_cap_of_baseCap`)**:
Given ANY clean path `γ` in `torusPunctured2D` to `γ 1 ∈ torusPuncturedBdry`, requires base
clearance ONLY along a small radial strip `u_s + t • z_s` (`0 < t ≤ t_cap`) plus a base meridian
cap at `u_s + t • z_s` — works simultaneously for `K_par = ∅` AND `K_par = s24cParTorusShellUnion Qv`! -/
theorem s24c_stage1_torus_meridian_cap_of_baseCap
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (γ : C(unitInterval, BoundaryS1 × BoundaryS1))
    (hγ_mem : ∀ s : unitInterval, γ s ∈ torusPunctured2D)
    (hγ1 : γ 1 ∈ torusPuncturedBdry)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hγ_avoid : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∉ K_ext)
    (hγ_shell : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∈ U_shell)
    (hBase_local :
      let z_s : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨γ 1, hγ1⟩
      let u_s : Euc 2 := (S1.C l).u j + (S1.δ l).1 j • z_s.1
      ∃ t_lim > 0, ∀ t : ℝ, 0 < t → t ≤ t_lim →
        (∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s + t • z_s.1, v.1)) ∉ K_ext ∧
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s + t • z_s.1, v.1)) ∈ U_shell) ∧
        ∃ ε_b > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε_b →
          ∃ D_b : C(ClosedD2, M),
            (∀ w : BoundaryS1, D_b (boundaryS1ToD2 w) =
              (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s + t • z_s.1, (1 + ε) • w.1))) ∧
            Disjoint (Set.range D_b) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
            Set.range D_b ⊆ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let G := (S1.t l).torusMap j
  let UG := (S1.t l).torusOpenDom j
  let θ_s : BoundaryS1 := (γ 1).1
  let φ_s : BoundaryS1 := (γ 1).2
  let z_s : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨(θ_s, φ_s), hγ1⟩
  let u_s : Euc 2 := (S1.C l).u j + (S1.δ l).1 j • z_s.1
  obtain ⟨t_lim, htlim0, hBlim⟩ := hBase_local
  have hu_seam_props : ∀ z : BoundaryS1,
      ‖(S1.C l).u j + (S1.δ l).1 j • z.1‖ < 1 ∧
      ∀ m : Fin (S1.C l).g, m ≠ j →
        (S1.δ l).1 m < ‖((S1.C l).u j + (S1.δ l).1 j • z.1) - (S1.C l).u m‖ := fun z => by
    constructor
    · calc ‖(S1.C l).u j + (S1.δ l).1 j • z.1‖
          ≤ ‖(S1.C l).u j‖ + ‖(S1.δ l).1 j • z.1‖ := norm_add_le _ _
        _ = ‖(S1.C l).u j‖ + (S1.δ l).1 j := by
            rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le,
              norm_eq_one_of_boundaryS1 z, mul_one]
        _ < 1 := (S1.C l).size_in (S1.δ l) j
    · intro m hmj
      have hd : ‖((S1.C l).u j + (S1.δ l).1 j • z.1) - (S1.C l).u j‖ = (S1.δ l).1 j := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le,
          norm_eq_one_of_boundaryS1 z, mul_one]
      have hgap := (S1.C l).size_gap (S1.δ l) hmj
      have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j)
        (((S1.C l).u j + (S1.δ l).1 j • z.1) - (S1.C l).u j)
      rw [show ((S1.C l).u m - (S1.C l).u j) - (((S1.C l).u j + (S1.δ l).1 j • z.1) - (S1.C l).u j) =
          (S1.C l).u m - ((S1.C l).u j + (S1.δ l).1 j • z.1) by abel,
        norm_sub_rev ((S1.C l).u m) ((S1.C l).u j + (S1.δ l).1 j • z.1), hd] at htri
      linarith
  have hu_s_lt1 : ‖u_s‖ < 1 := (hu_seam_props z_s).1
  have hu_s_other : ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u_s - (S1.C l).u m‖ :=
    (hu_seam_props z_s).2
  let m_other : ℝ :=
    if h : (Finset.univ.filter (· ≠ j) : Finset (Fin (S1.C l).g)).Nonempty then
      ((Finset.univ.filter (· ≠ j)).image fun m => ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m).min' (h.image _)
    else 1
  have hmo0 : 0 < m_other := by
    dsimp only [m_other]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨m, hmF, rfl⟩
      linarith [hu_s_other m (Finset.mem_filter.mp hmF).2]
    · exact zero_lt_one
  let t_max : ℝ := min t_lim (min ((1 - ‖u_s‖) / 2) (m_other / 2))
  have htmax0 : 0 < t_max := lt_min htlim0 (lt_min (by linarith) (half_pos hmo0))
  have hstrip_open : ∀ t : ℝ, 0 < t → t ≤ t_max →
      ‖u_s + t • z_s.1‖ < 1 ∧
      ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖(u_s + t • z_s.1) - (S1.C l).u m‖ := fun t ht0 htt => by
    have ht1 : t ≤ (1 - ‖u_s‖) / 2 := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht2 : t ≤ m_other / 2 := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hnz : ‖t • z_s.1‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le, norm_eq_one_of_boundaryS1 z_s, mul_one]
    refine ⟨by linarith [norm_add_le u_s (t • z_s.1)], fun m => ?_⟩
    by_cases hmj : m = j
    · subst hmj
      rw [show (u_s + t • z_s.1) - (S1.C l).u m = ((S1.δ l).1 m + t) • z_s.1 by dsimp only [u_s]; module,
        norm_smul, Real.norm_of_nonneg (by linarith [(S1.C l).size_pos (S1.δ l) m]),
        norm_eq_one_of_boundaryS1 z_s, mul_one]
      linarith
    · have hne : (Finset.univ.filter (· ≠ j) : Finset (Fin (S1.C l).g)).Nonempty :=
        ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmj⟩⟩
      have hm_le : m_other ≤ ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m := by
        dsimp only [m_other]; rw [dite_eq_left hne]
        exact Finset.min'_le _ _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmj⟩))
      have htri := norm_sub_norm_le (u_s - (S1.C l).u m) (-(t • z_s.1))
      rw [show (u_s - (S1.C l).u m) - -(t • z_s.1) = (u_s + t • z_s.1) - (S1.C l).u m by abel,
        norm_neg, hnz] at htri
      linarith
  have hseam_all : ∀ (z : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 →
      euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • z.1, v) ∈ UF ∧
      F (euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • z.1, v)) =
        G (torusThickMap ((S1.t l).seamParam j z).1.1.1 ((S1.t l).seamParam j z).1.2.1 v) := fun z v hv => by
    have hp := hu_seam_props z
    have huz_ret : ∀ m : Fin (S1.C l).g,
        (S1.δ l).1 m ≤ ‖((S1.C l).u j + (S1.δ l).1 j • z.1) - (S1.C l).u m‖ := fun m => by
      by_cases hmj : m = j
      · subst hmj
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le,
          norm_eq_one_of_boundaryS1 z, mul_one]
      · exact (hp.2 m hmj).le
    let p_att : attachingRegion :=
      ⟨(⟨z.1, sphere_subset_closedBall z.2⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), z.2⟩
    exact ⟨hOK.2.2.2.1 ⟨(⟨_, mem_closedBall_zero_iff.mpr hp.1.le⟩,
        ⟨v, mem_closedBall_zero_iff.mpr hv⟩), huz_ret, rfl⟩,
      (S1.t l).hseam_glue j p_att⟩
  have hbase_out : ∀ t : ℝ, 0 < t → t ≤ t_max → ∀ v : Euc 2, ‖v‖ < 1 →
      euc2ProdToEuc4 ((S1.C l).u j + ((S1.δ l).1 j + t) • z_s.1, v) ∈ UF ∧
      F (euc2ProdToEuc4 ((S1.C l).u j + ((S1.δ l).1 j + t) • z_s.1, v)) ∉
        G '' modelPuncturedTorus4D := fun t ht0 htt v hv => by
    rw [show (S1.C l).u j + ((S1.δ l).1 j + t) • z_s.1 = u_s + t • z_s.1 by dsimp only [u_s]; module]
    have ho := hstrip_open t ht0 htt
    exact ⟨hOK.2.2.2.1 ⟨(⟨_, mem_closedBall_zero_iff.mpr ho.1.le⟩,
        ⟨v, mem_closedBall_zero_iff.mpr hv.le⟩), fun m => (ho.2 m).le, rfl⟩,
      s24c_base_open_disj_torus S1 l ho.1 ho.2 ⟨v, mem_closedBall_zero_iff.mpr hv.le⟩ j⟩
  obtain ⟨t₀, ε_strip, ht₀0, ht₀_le, hεstrip0, hStrip_ntor⟩ :=
    s32c_seam_radial_strip_avoids_torus hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j)
      hOK.2.2.1 ((S1.t l).htor_bij j) ((S1.t l).htor_dom j) ((S1.t l).htor_inj j)
      ((S1.t l).seamParam j) ((S1.C l).size_pos (S1.δ l) j) hseam_all z_s htmax0 hbase_out
  obtain ⟨_, ε_in, hεin0, hDin⟩ := hBlim t₀ ht₀0 (ht₀_le.trans (min_le_left _ _))
  let A_closed : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖}
  have hAclosed_cpt : IsCompact A_closed :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      (by
        have hEq : A_closed = {u : Euc 2 | ‖u‖ ≤ 1} ∩
            ⋂ m : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖} := by
          ext u; simp [A_closed]
        rw [hEq]; exact (isClosed_le continuous_norm continuous_const).inter
          (isClosed_iInter fun m => isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
      fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2)
  have hKret_eq : K_ret = handleToEuc4 ''
      {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, huret⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), huret, rfl⟩
    · rintro ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, huret, rfl⟩
      exact ⟨(u, v), ⟨⟨mem_closedBall_zero_iff.mp hu, huret⟩, hv⟩, rfl⟩
  have hKret_cpt : IsCompact K_ret :=
    (hAclosed_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_F, hrF0, _, hrF_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hOK.1 hKret_cpt (hKret_eq ▸ hOK.2.2.2.1)
      hOK.2.1 hOK.2.2.1 (hKret_eq ▸ hOK.2.2.2.2.1)
  obtain ⟨r_G, hrG0, _, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t l).htor_open j) SwarmV5.swarm_isCompact_modelPuncturedTorus4D
      ((S1.t l).htor_dom j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
  let K_other : Set M := ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j},
    (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D
  have hKother_cl : IsClosed K_other :=
    isClosed_iUnion_of_finite fun j' =>
      (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t l).htor_cd j'.1).continuousOn.mono ((S1.t l).htor_dom j'.1))).isClosed
  have hsp_eq : ((S1.t l).seamParam j z_s).1 = (θ_s, φ_s) :=
    congrArg Subtype.val (((S1.t l).seamParam j).apply_symm_apply _)
  have hStrip_K : ∀ t ∈ Set.Icc (0 : ℝ) t₀, ∀ v : ClosedD2,
      F (euc2ProdToEuc4 (u_s + t • z_s.1, v.1)) ∈ U_shell ∧
      F (euc2ProdToEuc4 (u_s + t • z_s.1, v.1)) ∉ K_ext ∪ K_other := fun t ht v => by
    by_cases ht0 : t = 0
    · subst ht0; simp only [zero_smul, add_zero]
      have h1 := (hseam_all z_s v.1 (mem_closedBall_zero_iff.mp v.2)).2
      rw [show ((S1.t l).seamParam j z_s).1.1.1 = θ_s.1 from congrArg (fun p => p.1.1) hsp_eq,
          show ((S1.t l).seamParam j z_s).1.2.1 = φ_s.1 from congrArg (fun p => p.2.1) hsp_eq] at h1
      rw [h1]
      refine ⟨hγ_shell 1 v, fun hmem => hmem.elim (hγ_avoid 1 v) fun hO => ?_⟩
      rcases Set.mem_iUnion.mp hO with ⟨⟨j', hne⟩, hj'⟩
      exact Set.disjoint_left.mp ((S1.t l).htor_pw hne.symm)
        ⟨_, ⟨((θ_s, φ_s), v), ⟨hγ_mem 1, Set.mem_univ _⟩, rfl⟩, rfl⟩ hj'
    · have htpos := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ho := hstrip_open t htpos (ht.2.trans ht₀_le)
      have hbl := (hBlim t htpos ((ht.2.trans ht₀_le).trans (min_le_left _ _))).1 v
      refine ⟨hbl.2, fun hmem => hmem.elim hbl.1 fun hO => ?_⟩
      rcases Set.mem_iUnion.mp hO with ⟨⟨j', _⟩, hj'⟩
      exact s24c_base_open_disj_torus S1 l ho.1 ho.2 v j' hj'
  have hus_A : u_s ∈ A_closed := ⟨hu_s_lt1.le, fun m => by
    by_cases hmj : m = j
    · subst hmj; dsimp only [u_s]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le,
        norm_eq_one_of_boundaryS1 z_s, mul_one]
    · exact (hu_s_other m hmj).le⟩
  let S_strip : Set (Euc 2 × Euc 2) := ((fun t : ℝ => u_s + t • z_s.1) '' Set.Icc 0 t₀) ×ˢ ClosedD2
  have hSstrip_cpt : IsCompact S_strip :=
    (isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))).prod
      (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨δ_st, hδst0, hδst_sub⟩ := hSstrip_cpt.exists_thickening_subset_open
    ((hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1
      (hU_open.inter (hK_cl.union hKother_cl).isOpen_compl)).preimage euc2ProdToEuc4CLM.continuous)
    (by
      rintro ⟨u, v⟩ ⟨⟨t, ht, rfl⟩, hv⟩
      have hK := hStrip_K t ht ⟨v, hv⟩
      have hu_A : u_s + t • z_s.1 ∈ A_closed := by
        by_cases ht0 : t = 0
        · subst ht0; simpa using hus_A
        · have ho := hstrip_open t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (ht.2.trans ht₀_le)
          exact ⟨ho.1.le, fun m => (ho.2 m).le⟩
      exact ⟨(hKret_eq ▸ hOK.2.2.2.1) ⟨(u_s + t • z_s.1, v), ⟨hu_A, hv⟩, rfl⟩, hK.1, hK.2⟩)
  let K_γ : Set Euc4 :=
    (fun p : unitInterval × ClosedD2 => torusThickMap (γ p.1).1.1 (γ p.1).2.1 p.2.1) '' Set.univ
  have hKγ_cpt : IsCompact K_γ :=
    isCompact_univ.image (s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
        (continuous_subtype_val.comp continuous_snd))))
  let W_G_good : Set Euc4 :=
    Metric.thickening r_G modelPuncturedTorus4D ∩
      (UG ∩ G ⁻¹' (U_shell ∩ (K_ext ∪ K_other)ᶜ))
  obtain ⟨δ_γ, hδγ0, hδγ_sub⟩ := hKγ_cpt.exists_thickening_subset_open
    (Metric.isOpen_thickening.inter
      (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
        (hU_open.inter (hK_cl.union hKother_cl).isOpen_compl)))
    (by
      rintro _ ⟨⟨s, v⟩, _, rfl⟩
      have hmod : torusThickMap (γ s).1.1 (γ s).2.1 v.1 ∈ modelPuncturedTorus4D :=
        ⟨(γ s, v), ⟨hγ_mem s, Set.mem_univ _⟩, rfl⟩
      refine ⟨Metric.self_subset_thickening hrG0 _ hmod, (S1.t l).htor_dom j hmod,
        hγ_shell s v, fun hmem => hmem.elim (hγ_avoid s v) fun hO => ?_⟩
      rcases Set.mem_iUnion.mp hO with ⟨⟨j', hne⟩, hj'⟩
      exact Set.disjoint_left.mp ((S1.t l).htor_pw hne.symm) ⟨_, hmod, rfl⟩ hj')
  have hbase_inter_sub : (F '' K_ret) ∩ (G '' modelPuncturedTorus4D) ⊆
      F '' (euc2ProdToEuc4 '' ({u ∈ A_closed | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} ×ˢ ClosedD2)) := by
    rintro y ⟨hFmem, hGmem⟩
    have hinter : y ∈ F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) := by
      rw [← (S1.t l).hbase_inter_torus j]; exact ⟨hKret_eq ▸ hFmem, hGmem⟩
    rcases hinter with ⟨_, ⟨p, hpj, rfl⟩, rfl⟩
    have hpj' : ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j := hpj
    exact ⟨euc2ProdToEuc4 (p.1.1, p.2.1), ⟨(p.1.1, p.2.1), ⟨⟨⟨mem_closedBall_zero_iff.mp p.1.2, fun m => by
      by_cases hmj : m = j
      · subst hmj; exact hpj'.ge
      · have hgap := (S1.C l).size_gap (S1.δ l) hmj
        have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((p.1 : Euc 2) - (S1.C l).u j)
        rw [show ((S1.C l).u m - (S1.C l).u j) - ((p.1 : Euc 2) - (S1.C l).u j) =
          (S1.C l).u m - p.1 by abel, norm_sub_rev ((S1.C l).u m) p.1, hpj'] at htri; linarith⟩,
      hpj'⟩, p.2.2⟩, rfl⟩, rfl⟩
  have hstrip_rad_all : ∀ z : BoundaryS1, ∃ tm > 0, ∀ t : ℝ, 0 < t → t ≤ tm →
      (S1.C l).u j + ((S1.δ l).1 j + t) • z.1 ∈ A_closed := fun z => by
    let u_z := (S1.C l).u j + (S1.δ l).1 j • z.1
    have hp := hu_seam_props z
    let mz : ℝ :=
      if h : (Finset.univ.filter (· ≠ j) : Finset (Fin (S1.C l).g)).Nonempty then
        ((Finset.univ.filter (· ≠ j)).image fun m => ‖u_z - (S1.C l).u m‖ - (S1.δ l).1 m).min' (h.image _)
      else 1
    have hmz0 : 0 < mz := by
      dsimp only [mz]; split_ifs with h
      · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨m, hmF, rfl⟩
        linarith [hp.2 m (Finset.mem_filter.mp hmF).2]
      · exact zero_lt_one
    refine ⟨min ((1 - ‖u_z‖) / 2) (mz / 2), lt_min (by linarith [hp.1]) (half_pos hmz0), fun t ht0 htt => ?_⟩
    rw [show (S1.C l).u j + ((S1.δ l).1 j + t) • z.1 = u_z + t • z.1 by dsimp only [u_z]; module]
    have hnz : ‖t • z.1‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le, norm_eq_one_of_boundaryS1 z, mul_one]
    refine ⟨by linarith [norm_add_le u_z (t • z.1), htt.trans (min_le_left _ _)], fun m => ?_⟩
    by_cases hmj : m = j
    · subst hmj
      rw [show u_z + t • z.1 - (S1.C l).u m = ((S1.δ l).1 m + t) • z.1 by dsimp only [u_z]; module,
        norm_smul, Real.norm_of_nonneg (by linarith [(S1.C l).size_pos (S1.δ l) m]),
        norm_eq_one_of_boundaryS1 z, mul_one]; linarith
    · have hne : (Finset.univ.filter (· ≠ j) : Finset (Fin (S1.C l).g)).Nonempty :=
        ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmj⟩⟩
      have hm_le : mz ≤ ‖u_z - (S1.C l).u m‖ - (S1.δ l).1 m := by
        dsimp only [mz]; rw [dite_eq_left hne]
        exact Finset.min'_le _ _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmj⟩))
      have htri := norm_sub_norm_le (u_z - (S1.C l).u m) (-(t • z.1))
      rw [show (u_z - (S1.C l).u m) - -(t • z.1) = (u_z + t • z.1) - (S1.C l).u m by abel,
        norm_neg, hnz] at htri
      linarith [htt.trans (min_le_right _ _)]
  have hKret_sub_UF : euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2) ⊆ UF := by
    change K_ret ⊆ UF; rw [hKret_eq]; exact hOK.2.2.2.1
  have hKret_inj_F : Set.InjOn F (euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2)) := by
    change Set.InjOn F K_ret; rw [hKret_eq]; exact hOK.2.2.2.2.1
  obtain ⟨ε_nb, hεnb0, hTor_nbase⟩ :=
    s32c_torus_normal_shell_avoids_base hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j)
      hOK.2.2.1 ((S1.t l).htor_bij j) hAclosed_cpt hKret_sub_UF hKret_inj_F
      ((S1.t l).htor_dom j) ((S1.t l).htor_inj j) ((S1.t l).seamParam j) ((S1.C l).size_pos (S1.δ l) j)
      (fun u hu => hu.2 j)
      (fun z => ⟨(hu_seam_props z).1.le, fun m => by
        by_cases hmj : m = j
        · subst hmj
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le,
            norm_eq_one_of_boundaryS1 z, mul_one]
        · exact ((hu_seam_props z).2 m hmj).le⟩)
      (fun z v hv => (hseam_all z v hv).2) hbase_inter_sub hstrip_rad_all
  let η_ang : ℝ := min (1 / 4) (δ_γ / 16)
  have hF_inj_us : Set.InjOn F ((fun v : Euc 2 => euc2ProdToEuc4 (u_s, v)) '' Metric.closedBall (0 : Euc 2) 1) :=
    hKret_inj_F.mono (by rintro _ ⟨v, hv, rfl⟩; exact ⟨(u_s, v), ⟨hus_A, hv⟩, rfl⟩)
  obtain ⟨ε_tay, hεtay0, hTay⟩ :=
    r2b_seam_normal_taylor hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j)
      hOK.2.2.1 ((S1.t l).htor_bij j) hF_inj_us
      (fun v hv => by
        have h1 := hseam_all z_s v hv
        rw [show ((S1.t l).seamParam j z_s).1.1.1 = θ_s.1 from congrArg (fun p => p.1.1) hsp_eq,
            show ((S1.t l).seamParam j z_s).1.2.1 = φ_s.1 from congrArg (fun p => p.2.1) hsp_eq] at h1
        exact ⟨h1.1, (S1.t l).htor_dom j ⟨((θ_s, φ_s), ⟨v, mem_closedBall_zero_iff.mpr hv⟩),
          ⟨hγ_mem 1, Set.mem_univ _⟩, rfl⟩, h1.2⟩)
      (η_ang := η_ang) (lt_min (by norm_num) (by positivity))
  let ε₀ : ℝ := min (min (min ε_strip ε_in) (min ε_nb ε_tay))
    (min (min (r_F / 4) (δ_st / 2)) (min (δ_γ / 16) (1 / 4)))
  refine ⟨ε₀, lt_min (lt_min (lt_min hεstrip0 hεin0) (lt_min hεnb0 hεtay0))
    (lt_min (lt_min (by positivity) (half_pos hδst0)) (lt_min (by positivity) (by norm_num))),
    fun ε hε0 hε_le => ?_⟩
  have hε_strip : ε ≤ ε_strip := hε_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hε_in : ε ≤ ε_in := hε_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hε_nb : ε ≤ ε_nb := hε_le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hε_tay : ε ≤ ε_tay := hε_le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hε_rF : 3 * ε < r_F := by
    have : ε ≤ r_F / 4 := hε_le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)); linarith
  have hε_δst : ε < δ_st := by
    have : ε ≤ δ_st / 2 := hε_le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)); linarith
  have hε_δγ : ε ≤ δ_γ / 16 := hε_le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hε_qtr : ε ≤ 1 / 4 := hε_le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  obtain ⟨D_in, hDin_bdry, hDin_avoid, hDin_shell⟩ := hDin ε hε0 hε_in
  obtain ⟨H_seam, hHseam0, hHseam1, hHseam_prop⟩ := hTay ε hε0 hε_tay
  have hStrip_good : ∀ (t : unitInterval) (w : BoundaryS1),
      euc2ProdToEuc4 (u_s + ((t : ℝ) * t₀) • z_s.1, (1 + ε) • w.1) ∈ UF ∧
      F (euc2ProdToEuc4 (u_s + ((t : ℝ) * t₀) • z_s.1, (1 + ε) • w.1)) ∉
        K_ext ∪ (S1.T l).stage.toThickened.thickening ∧
      F (euc2ProdToEuc4 (u_s + ((t : ℝ) * t₀) • z_s.1, (1 + ε) • w.1)) ∈ U_shell := fun t w => by
    have ht_b : 0 ≤ (t : ℝ) * t₀ ∧ (t : ℝ) * t₀ ≤ t₀ :=
      ⟨mul_nonneg t.2.1 ht₀0.le, mul_le_of_le_one_left ht₀0.le t.2.2⟩
    have hw1 : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
    have hW_mem : (u_s + ((t : ℝ) * t₀) • z_s.1, (1 + ε) • w.1) ∈ Metric.thickening δ_st S_strip :=
      Metric.mem_thickening_iff.mpr
        ⟨(u_s + ((t : ℝ) * t₀) • z_s.1, w.1), ⟨⟨(t : ℝ) * t₀, ht_b, rfl⟩, mem_closedBall_zero_iff.mpr hw1.le⟩,
         by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm,
              show (1 + ε) • w.1 - w.1 = ε • w.1 by module,
              norm_smul, Real.norm_of_nonneg hε0.le, hw1, mul_one]; exact hε_δst⟩
    have hW := hδst_sub hW_mem
    refine ⟨hW.1, fun hmem => hmem.elim (fun h => hW.2.2 (Or.inl h)) fun hS1 => ?_, hW.2.1⟩
    rw [S1.stage1_thickening_eq l] at hS1
    rcases hS1 with ⟨_, ⟨⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩, hret₂, rfl⟩, hEq₂⟩ | htor
    · have hu_A : u_s + ((t : ℝ) * t₀) • z_s.1 ∈ A_closed := by
        by_cases h0 : (t : ℝ) * t₀ = 0
        · rw [h0, zero_smul, add_zero]; exact hus_A
        · have ho := hstrip_open _ (lt_of_le_of_ne ht_b.1 (Ne.symm h0)) (ht_b.2.trans ht₀_le)
          exact ⟨ho.1.le, fun m => (ho.2 m).le⟩
      have hm1 : euc2ProdToEuc4 (u_s + ((t : ℝ) * t₀) • z_s.1, (1 + ε) • w.1) ∈ Metric.thickening r_F K_ret :=
        Metric.mem_thickening_iff.mpr
          ⟨euc2ProdToEuc4 (u_s + ((t : ℝ) * t₀) • z_s.1, w.1),
           ⟨(_, w.1), ⟨hu_A, mem_closedBall_zero_iff.mpr hw1.le⟩, rfl⟩,
           (s24c_euc2Prod_dist_le _ _ _ _).trans_lt (by
             rw [dist_self, zero_add, dist_eq_norm, show (1 + ε) • w.1 - w.1 = ε • w.1 by module,
               norm_smul, Real.norm_of_nonneg hε0.le, hw1, mul_one]; linarith)⟩
      have hzinj := hrF_inj hm1
        (Metric.self_subset_thickening hrF0 _ ⟨(u₂, v₂), ⟨⟨mem_closedBall_zero_iff.mp hu₂, hret₂⟩, hv₂⟩, rfl⟩)
        hEq₂.symm
      have hv_eq : (1 + ε) • w.1 = v₂ := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using
          congrArg (fun q => (euc4ToEuc2Prod q).2) hzinj
      have hn1 : ‖(1 + ε) • w.1‖ = 1 + ε := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), hw1, mul_one]
      rw [hv_eq] at hn1; linarith [mem_closedBall_zero_iff.mp hv₂]
    · rcases Set.mem_iUnion.mp htor with ⟨j', hj'⟩
      by_cases hjj : j' = j
      · subst hjj; exact (hStrip_ntor _ ht_b.1 ht_b.2 ε hε0 hε_strip w).2 hj'
      · exact hW.2.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩))
  let H_strip : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • z_s.1, (1 + ε) • p.2.1)),
     hOK.2.1.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul
           continuous_const)).prodMk ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (hStrip_good p.1 p.2).1⟩
  have hPath_good : ∀ (s : unitInterval) (w : BoundaryS1),
      torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1) ∈ UG ∧
      G (torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1)) ∉
        K_ext ∪ (S1.T l).stage.toThickened.thickening ∧
      G (torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1)) ∈ U_shell := fun s w => by
    have hw1 : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
    have hW := hδγ_sub (Metric.mem_thickening_iff.mpr
      ⟨torusThickMap (γ s).1.1 (γ s).2.1 w.1,
       ⟨(s, ⟨w.1, mem_closedBall_zero_iff.mpr hw1.le⟩), Set.mem_univ _, rfl⟩, by
        rw [dist_eq_norm, show torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1) -
            torusThickMap (γ s).1.1 (γ s).2.1 w.1 =
            euc2ProdToEuc4 (((1 / 4 : ℝ) * (ε * w.1 0)) • (γ s).1.1,
              ((1 / 4 : ℝ) * (ε * w.1 1)) • (γ s).2.1) by
            ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4] <;> ring]
        have h0 : |w.1 0| ≤ 1 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w.1 (0 : Fin 2)).trans hw1.le
        have h1 : |w.1 1| ≤ 1 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w.1 (1 : Fin 2)).trans hw1.le
        have hn1 : ‖((1 / 4 : ℝ) * (ε * w.1 0)) • (γ s).1.1‖ ≤ ε / 4 := by
          rw [norm_smul, norm_eq_one_of_boundaryS1 (γ s).1, mul_one, Real.norm_eq_abs,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hε0]; nlinarith
        have hn2 : ‖((1 / 4 : ℝ) * (ε * w.1 1)) • (γ s).2.1‖ ≤ ε / 4 := by
          rw [norm_smul, norm_eq_one_of_boundaryS1 (γ s).2, mul_one, Real.norm_eq_abs,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hε0]; nlinarith
        linarith [s24c_norm_euc2Prod_le (((1 / 4 : ℝ) * (ε * w.1 0)) • (γ s).1.1)
          (((1 / 4 : ℝ) * (ε * w.1 1)) • (γ s).2.1)]⟩)
    refine ⟨hW.2.1, fun hmem => hmem.elim (fun h => hW.2.2.2 (Or.inl h)) fun hS1 => ?_, hW.2.2.1⟩
    rw [S1.stage1_thickening_eq l] at hS1
    rcases hS1 with hbase | htor
    · have hbase' : G (torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1)) ∈
          F '' (euc2ProdToEuc4 '' (A_closed ×ˢ ClosedD2)) := by
        change _ ∈ F '' K_ret; rw [hKret_eq]; exact hbase
      exact (hTor_nbase (γ s) (hγ_mem s) w ε hε0 hε_nb).2 hbase'
    · rcases Set.mem_iUnion.mp htor with ⟨j', hj'⟩
      by_cases hjj : j' = j
      · subst hjj
        rcases hj' with ⟨_, ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, ⟨hq₂, _⟩, rfl⟩, hEq⟩
        have hz_eq := hrG_inj hW.1 (Metric.self_subset_thickening hrG0 _
          ⟨((θ₂, φ₂), v₂), ⟨hq₂, Set.mem_univ _⟩, rfl⟩) hEq.symm
        have hv2_le := mem_closedBall_zero_iff.mp v₂.2
        have hU1 := r2bTorusUnpack_torusThickMap (θ := (γ s).1) (φ := (γ s).2) (v := (1 + ε) • w.1)
          (by have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (0 : Fin 2)).trans hw1.le
              have ha : |(1 + ε) * w.1 0| ≤ 1 + ε := by rw [abs_mul, abs_of_pos (by linarith)]; nlinarith
              change -4 < (1 + ε) * w.1 0; linarith [(abs_le.mp ha).1])
          (by have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (1 : Fin 2)).trans hw1.le
              have ha : |(1 + ε) * w.1 1| ≤ 1 + ε := by rw [abs_mul, abs_of_pos (by linarith)]; nlinarith
              change -4 < (1 + ε) * w.1 1; linarith [(abs_le.mp ha).1])
        have hU2 := r2bTorusUnpack_torusThickMap (θ := θ₂) (φ := φ₂)
          (by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂.1 (0 : Fin 2)).trans hv2_le)).1])
          (by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂.1 (1 : Fin 2)).trans hv2_le)).1])
        have hveq : (1 + ε) • w.1 = v₂.1 := by
          have := congrArg r2bTorusUnpackV hz_eq; rwa [hU1.2.1, hU2.2.1] at this
        have hn1 : ‖(1 + ε) • w.1‖ = 1 + ε := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), hw1, mul_one]
        rw [hveq] at hn1; linarith
      · exact hW.2.2.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩))
  let H_path : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => G (torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε) • p.2.1)),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
           (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε)))))
       fun p => (hPath_good p.1 p.2).1⟩
  have hSeam_good : ∀ (t : unitInterval) (w : BoundaryS1),
      H_seam (t, w) ∉ K_ext ∪ (S1.T l).stage.toThickened.thickening ∧ H_seam (t, w) ∈ U_shell := fun t w => by
    obtain ⟨⟨u', v', _, hEqF, hu'd, hv'lo, hv'hi⟩, ⟨zG, _, hzGdom, hEqG, hvglo, hvghi, hθd, hφd⟩⟩ :=
      hHseam_prop t w
    let vG := r2bTorusUnpackV zG
    have hvGpos : 0 < ‖vG‖ := by linarith
    let vG1 : Euc 2 := ‖vG‖⁻¹ • vG
    have hvG1_n : ‖vG1‖ = 1 := by
      dsimp only [vG1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvGpos.le), inv_mul_cancel₀ hvGpos.ne']
    have hWG_mem : zG ∈ Metric.thickening δ_γ K_γ := Metric.mem_thickening_iff.mpr
      ⟨torusThickMap θ_s.1 φ_s.1 vG1,
       ⟨(1, ⟨vG1, mem_closedBall_zero_iff.mpr hvG1_n.le⟩), Set.mem_univ _, rfl⟩, by
        rw [dist_eq_norm, ← r2bTorusUnpack_reconstruct hzGdom]
        have hvv1 : ‖vG - vG1‖ = ‖vG‖ - 1 := by
          rw [show vG - vG1 = (1 - ‖vG‖⁻¹) • vG by dsimp only [vG1]; module,
            norm_smul, Real.norm_of_nonneg (by rw [sub_nonneg, inv_le_one₀ hvGpos]; linarith),
            sub_mul, one_mul, inv_mul_cancel₀ hvGpos.ne']
        have hc0 : |1 + (1 / 4 : ℝ) * vG 0| ≤ 2 := by
          have h := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vG (0 : Fin 2)).trans hvghi.le)
          rw [abs_le]; constructor <;> linarith
        have hc1 : |1 + (1 / 4 : ℝ) * vG 1| ≤ 2 := by
          have h := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vG (1 : Fin 2)).trans hvghi.le)
          rw [abs_le]; constructor <;> linarith
        have hdv0 : |vG 0 - vG1 0| ≤ 2 * ε := by
          have h := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (vG - vG1) (0 : Fin 2)
          change |(vG - vG1) 0| ≤ 2 * ε; linarith
        have hdv1 : |vG 1 - vG1 1| ≤ 2 * ε := by
          have h := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (vG - vG1) (1 : Fin 2)
          change |(vG - vG1) 1| ≤ 2 * ε; linarith
        have hn1 : ‖(1 + (1 / 4 : ℝ) * vG 0) • r2bTorusUnpackTheta zG -
            (1 + (1 / 4 : ℝ) * vG1 0) • θ_s.1‖ ≤ 2 * η_ang + ε / 2 := by
          rw [show (1 + (1 / 4 : ℝ) * vG 0) • r2bTorusUnpackTheta zG - (1 + (1 / 4 : ℝ) * vG1 0) • θ_s.1 =
              (1 + (1 / 4 : ℝ) * vG 0) • (r2bTorusUnpackTheta zG - θ_s.1) +
                ((1 / 4 : ℝ) * (vG 0 - vG1 0)) • θ_s.1 by module]
          have htri := norm_add_le ((1 + (1 / 4 : ℝ) * vG 0) • (r2bTorusUnpackTheta zG - θ_s.1))
            (((1 / 4 : ℝ) * (vG 0 - vG1 0)) • θ_s.1)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_eq_one_of_boundaryS1 θ_s,
            mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at htri
          nlinarith [show ‖r2bTorusUnpackTheta zG - θ_s.1‖ < η_ang by simpa [dist_eq_norm] using hθd,
            norm_nonneg (r2bTorusUnpackTheta zG - θ_s.1)]
        have hn2 : ‖(1 + (1 / 4 : ℝ) * vG 1) • r2bTorusUnpackPhi zG -
            (1 + (1 / 4 : ℝ) * vG1 1) • φ_s.1‖ ≤ 2 * η_ang + ε / 2 := by
          rw [show (1 + (1 / 4 : ℝ) * vG 1) • r2bTorusUnpackPhi zG - (1 + (1 / 4 : ℝ) * vG1 1) • φ_s.1 =
              (1 + (1 / 4 : ℝ) * vG 1) • (r2bTorusUnpackPhi zG - φ_s.1) +
                ((1 / 4 : ℝ) * (vG 1 - vG1 1)) • φ_s.1 by module]
          have htri := norm_add_le ((1 + (1 / 4 : ℝ) * vG 1) • (r2bTorusUnpackPhi zG - φ_s.1))
            (((1 / 4 : ℝ) * (vG 1 - vG1 1)) • φ_s.1)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_eq_one_of_boundaryS1 φ_s,
            mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at htri
          nlinarith [show ‖r2bTorusUnpackPhi zG - φ_s.1‖ < η_ang by simpa [dist_eq_norm] using hφd,
            norm_nonneg (r2bTorusUnpackPhi zG - φ_s.1)]
        rw [show torusThickMap (r2bTorusUnpackTheta zG) (r2bTorusUnpackPhi zG) vG -
            torusThickMap θ_s.1 φ_s.1 vG1 =
            euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * vG 0) • r2bTorusUnpackTheta zG -
                (1 + (1 / 4 : ℝ) * vG1 0) • θ_s.1,
              (1 + (1 / 4 : ℝ) * vG 1) • r2bTorusUnpackPhi zG -
                (1 + (1 / 4 : ℝ) * vG1 1) • φ_s.1) by
            ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4]]
        linarith [s24c_norm_euc2Prod_le ((1 + (1 / 4 : ℝ) * vG 0) • r2bTorusUnpackTheta zG -
            (1 + (1 / 4 : ℝ) * vG1 0) • θ_s.1)
          ((1 + (1 / 4 : ℝ) * vG 1) • r2bTorusUnpackPhi zG -
            (1 + (1 / 4 : ℝ) * vG1 1) • φ_s.1),
          min_le_right (1 / 4 : ℝ) (δ_γ / 16)]⟩
    have hWG := hδγ_sub hWG_mem
    refine ⟨fun hmem => hmem.elim (fun h => hWG.2.2.2 (Or.inl (hEqG ▸ h))) fun hS1 => ?_,
      hEqG.symm ▸ hWG.2.2.1⟩
    rw [S1.stage1_thickening_eq l] at hS1
    rcases hS1 with ⟨_, ⟨⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩, hret₂, rfl⟩, hEq₂⟩ | htor
    · have hv'pos : 0 < ‖v'‖ := by linarith
      let v'1 : Euc 2 := ‖v'‖⁻¹ • v'
      have hv'1_n : ‖v'1‖ = 1 := by
        dsimp only [v'1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv'pos.le), inv_mul_cancel₀ hv'pos.ne']
      have hm1 : euc2ProdToEuc4 (u', v') ∈ Metric.thickening r_F K_ret :=
        Metric.mem_thickening_iff.mpr
          ⟨euc2ProdToEuc4 (u_s, v'1), ⟨(u_s, v'1), ⟨hus_A, mem_closedBall_zero_iff.mpr hv'1_n.le⟩, rfl⟩,
           (s24c_euc2Prod_dist_le u' v' u_s v'1).trans_lt (by
             have hnv : ‖v' - v'1‖ = ‖v'‖ - 1 := by
               rw [show v' - v'1 = (1 - ‖v'‖⁻¹) • v' by dsimp only [v'1]; module,
                 norm_smul, Real.norm_of_nonneg (by rw [sub_nonneg, inv_le_one₀ hv'pos]; linarith),
                 sub_mul, one_mul, inv_mul_cancel₀ hv'pos.ne']
             rw [dist_eq_norm, dist_eq_norm, hnv]; linarith)⟩
      have hzinj := hrF_inj hm1
        (Metric.self_subset_thickening hrF0 _ ⟨(u₂, v₂), ⟨⟨mem_closedBall_zero_iff.mp hu₂, hret₂⟩, hv₂⟩, rfl⟩)
        (hEqF.symm.trans hEq₂.symm)
      have hv_eq : v' = v₂ := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using
          congrArg (fun q => (euc4ToEuc2Prod q).2) hzinj
      rw [hv_eq] at hv'lo; linarith [mem_closedBall_zero_iff.mp hv₂]
    · rcases Set.mem_iUnion.mp htor with ⟨j', hj'⟩
      by_cases hjj : j' = j
      · subst hjj
        rcases hj' with ⟨_, ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, ⟨hq₂, _⟩, rfl⟩, hEq⟩
        have hz_eq := hrG_inj hWG.1 (Metric.self_subset_thickening hrG0 _
          ⟨((θ₂, φ₂), v₂), ⟨hq₂, Set.mem_univ _⟩, rfl⟩) (hEqG.symm.trans hEq.symm)
        have hv2_le := mem_closedBall_zero_iff.mp v₂.2
        have hU2 := r2bTorusUnpack_torusThickMap (θ := θ₂) (φ := φ₂)
          (by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂.1 (0 : Fin 2)).trans hv2_le)).1])
          (by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂.1 (1 : Fin 2)).trans hv2_le)).1])
        have hveq : r2bTorusUnpackV zG = v₂.1 := by
          have := congrArg r2bTorusUnpackV hz_eq; rwa [hU2.2.1] at this
        rw [hveq] at hvglo; linarith
      · exact hWG.2.2.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨j', hjj⟩, hEqG ▸ hj'⟩))
  obtain ⟨H₁₂, hH12_0, hH12_1, hH12_sub⟩ := r2b_homotopy_trans H_path H_seam fun w => (hHseam0 w).symm
  obtain ⟨H_tot, hHtot0, hHtot1, hHtot_sub⟩ := r2b_homotopy_trans H₁₂ H_strip fun w => by
    rw [hH12_1 w, hHseam1 w]
    change F (euc2ProdToEuc4 (u_s, (1 + ε) • w.1)) =
      F (euc2ProdToEuc4 (u_s + ((0 : ℝ) * t₀) • z_s.1, (1 + ε) • w.1)); simp
  let γ_in : C(BoundaryS1, M) :=
    ⟨fun w => G (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε) • w.1)),
     H_path.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨D_tor, hDtor_bdry, hDtor_sub⟩ :=
    SwarmV5.swarm_glue_disc_and_boundary_homotopy D_in γ_in H_tot
      (fun w => by rw [hHtot0 w, hH12_0 w]; rfl)
      (fun w => by
        rw [hHtot1 w, hDin_bdry w]
        change F (euc2ProdToEuc4 (u_s + ((1 : ℝ) * t₀) • z_s.1, (1 + ε) • w.1)) =
          F (euc2ProdToEuc4 (u_s + t₀ • z_s.1, (1 + ε) • w.1)); simp)
  refine ⟨D_tor, hDtor_bdry, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
    rcases hDtor_sub w with hD | hH
    · exact Set.disjoint_left.mp hDin_avoid hD hK
    · rcases hHtot_sub hH with h12 | ⟨⟨t, z⟩, hEq⟩
      · rcases hH12_sub h12 with ⟨⟨s, z⟩, hEq⟩ | ⟨⟨t, z⟩, hEq⟩
        · rw [← hEq] at hK; exact (hPath_good s z).2.1 hK
        · rw [← hEq] at hK; exact (hSeam_good t z).1 hK
      · rw [← hEq] at hK; exact (hStrip_good t z).2.1 hK
  · rintro _ ⟨w, rfl⟩
    rcases hDtor_sub w with hD | hH
    · exact hDin_shell hD
    · rcases hHtot_sub hH with h12 | ⟨⟨t, z⟩, hEq⟩
      · rcases hH12_sub h12 with ⟨⟨s, z⟩, hEq⟩ | ⟨⟨t, z⟩, hEq⟩
        · rw [← hEq]; exact (hPath_good s z).2.2
        · rw [← hEq]; exact (hSeam_good t z).2
      · rw [← hEq]; exact (hStrip_good t z).2.2

/-- Smooth chart properties of the `S2B_03B` straightened retained-base chart `F_str = F ∘ Φ.toEquiv`. -/
theorem s24c_straightened_baseChart_props
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (l : Qv.Q.S.κ) :
    let A_ret : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
    ∃ (Φ : SmoothEucDiffeo 4) (ε_max : ℝ),
      0 < ε_max ∧ ε_max ≤ 1 / 4 ∧
      (∀ z : Euc4, euc4SndCLM (Φ.toEquiv z) = euc4SndCLM z) ∧
      (∀ u v : Euc 2, ¬ (u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) ∧ ‖v‖ < 7 / 4) →
        Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) ∧
      (∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 + 2 * ε_max →
        ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u = (ownProbe.x₀ l).1)) ∧
      (∀ u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l),
        ‖u‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + ownProbe.δ₀ l < ‖u - (S1.C l).u j‖) ∧
      (Φ.toEquiv '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) =
        euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) ∧
      IsOpen (Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l)) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv) (Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l)) ∧
      (∀ z ∈ Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l),
        Function.Bijective (fderiv ℝ (chartAt Euc4
          ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv z)) ∘ ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv)) z)) ∧
      Set.InjOn ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv)
        (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) ∧
      ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv) ''
          (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) =
        S1.B.swarmRetainedBase S1.ρ l := by
  intro A_ret
  obtain ⟨Φ, ε_max, hε0, hεle, hΦ_snd, hΦ_out, hΦ_iff⟩ :=
    ownProbe.exists_straightened_baseChart S1 hS1_own l
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  have hBall_in : ∀ u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l),
      ‖u‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + ownProbe.δ₀ l < ‖u - (S1.C l).u j‖ := by
    intro u hu
    have hdu : ‖u - (ownProbe.x₀ l).1‖ < 3 * ownProbe.δ₀ l := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu
    constructor
    · have h1 := norm_add_le (u - (ownProbe.x₀ l).1) (ownProbe.x₀ l).1
      rw [sub_add_cancel] at h1
      linarith [ownProbe.hx₀_band l, ownProbe.hδ₀_pos l, (S1.B.a_room l).1, (S1.B.a_room l).2]
    · intro j
      have hle_rm : (S1.δ l).1 j ≤ (S1.C l).radiusMax j := ((S1.δ l).2 j).2
      have htri := norm_sub_norm_le ((ownProbe.x₀ l).1 - (S1.C l).u j) ((ownProbe.x₀ l).1 - u)
      rw [show ((ownProbe.x₀ l).1 - (S1.C l).u j) - ((ownProbe.x₀ l).1 - u) =
          u - (S1.C l).u j by abel, norm_sub_rev (ownProbe.x₀ l).1 u] at htri
      linarith [ownProbe.hx₀_punc l j]
  have hBall_pres : ∀ z : Euc4, ‖euc4SndCLM z‖ ≤ 1 →
      (euc4FstCLM (Φ.toEquiv z) ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) ↔
        euc4FstCLM z ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l)) := by
    intro z hv
    have hz_eq : z = euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    constructor
    · intro h'
      by_contra hnot
      have hfix : Φ.toEquiv z = z := by
        rw [hz_eq]; exact hΦ_out _ _ fun h => hnot h.1
      rw [hfix] at h'; exact hnot h'
    · intro h
      by_contra hnot'
      have hzw : Φ.toEquiv z = euc2ProdToEuc4 (euc4FstCLM (Φ.toEquiv z), euc4SndCLM z) := by
        ext i; fin_cases i
        · rfl
        · rfl
        · exact congrArg (fun v : Euc 2 => v 0) (hΦ_snd z)
        · exact congrArg (fun v : Euc 2 => v 1) (hΦ_snd z)
      have hfix : Φ.toEquiv (Φ.toEquiv z) = Φ.toEquiv z := by
        rw [hzw]; exact hΦ_out _ _ fun hm => hnot' hm.1
      exact hnot' (congrArg euc4FstCLM (Φ.toEquiv.injective hfix) ▸ h)
  have hKret_mem : ∀ z : Euc4, z ∈ euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) ↔
      euc4FstCLM z ∈ A_ret ∧ ‖euc4SndCLM z‖ ≤ 1 := fun z => by
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact ⟨by simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hu,
        by simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, mem_closedBall_zero_iff] using hv⟩
    · rintro ⟨hu, hv⟩
      exact ⟨(euc4FstCLM z, euc4SndCLM z), ⟨hu, mem_closedBall_zero_iff.mpr hv⟩,
        by ext i; fin_cases i <;> rfl⟩
  have hΦ_Kret_fwd : ∀ z, z ∈ euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) →
      Φ.toEquiv z ∈ euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) := by
    intro z hz; rw [hKret_mem] at hz ⊢; rw [hΦ_snd z]; refine ⟨?_, hz.2⟩
    by_cases hb : euc4FstCLM z ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l)
    · have hb' := (hBall_pres z hz.2).mpr hb
      have hi := hBall_in _ hb'
      exact ⟨hi.1.le, fun j => by linarith [hi.2 j, ownProbe.hδ₀_pos l]⟩
    · have hfix : Φ.toEquiv z = z := by
        rw [show z = euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) by ext i; fin_cases i <;> rfl]
        exact hΦ_out _ _ fun h => hb h.1
      rw [hfix]; exact hz.1
  have hΦ_Kret_eq : Φ.toEquiv '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) =
      euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact hΦ_Kret_fwd z hz
    · intro hw
      refine ⟨Φ.toEquiv.symm w, ?_, Φ.toEquiv.apply_symm_apply w⟩
      rw [hKret_mem] at hw ⊢
      have hsnd : euc4SndCLM (Φ.toEquiv.symm w) = euc4SndCLM w := by
        have := hΦ_snd (Φ.toEquiv.symm w)
        rw [Φ.toEquiv.apply_symm_apply] at this
        exact this.symm
      rw [hsnd]; refine ⟨?_, hw.2⟩
      by_cases hb : euc4FstCLM w ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l)
      · have hb' : euc4FstCLM (Φ.toEquiv.symm w) ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) :=
          (hBall_pres (Φ.toEquiv.symm w) (hsnd ▸ hw.2)).mp (by rwa [Φ.toEquiv.apply_symm_apply])
        have hi := hBall_in _ hb'
        exact ⟨hi.1.le, fun j => by linarith [hi.2 j, ownProbe.hδ₀_pos l]⟩
      · have hfix : Φ.toEquiv w = w := by
          rw [show w = euc2ProdToEuc4 (euc4FstCLM w, euc4SndCLM w) by ext i; fin_cases i <;> rfl]
          exact hΦ_out _ _ fun h => hb h.1
        have hsym : Φ.toEquiv.symm w = w := Φ.toEquiv.injective (by rw [Φ.toEquiv.apply_symm_apply, hfix])
        rw [hsym]; exact hw.1
  have hKret_handle : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) =
      handleToEuc4 '' {p : StandardHandle | ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, huret⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), huret, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hΦ_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ (Φ.toEquiv : Euc4 → Euc4) z) := fun z => by
    have hc := fderiv_comp z (Φ.contDiff_invFun.differentiable (by simp) (Φ.toEquiv z))
      (Φ.contDiff_toFun.differentiable (by simp) z)
    rw [show (Φ.toEquiv.symm : Euc4 → Euc4) ∘ Φ.toEquiv = id from funext Φ.toEquiv.symm_apply_apply,
      fderiv_id] at hc
    have hinj : Function.Injective (fderiv ℝ (Φ.toEquiv : Euc4 → Euc4) z) := fun v₁ v₂ h => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hc
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, h]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨Φ, ε_max, hε0, hεle, hΦ_snd, hΦ_out, hΦ_iff, hBall_in, hΦ_Kret_eq,
    hOK.1.preimage Φ.contDiff_toFun.continuous,
    hOK.2.1.comp Φ.contDiff_toFun.contMDiff.contMDiffOn (fun _ hz => hz),
    fun z hz => by
      have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv z)))
          (chartAt Euc4 ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv z))).source :=
        contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
      have hdF : DifferentiableAt ℝ
          (chartAt Euc4 ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv z)) ∘ (S1.B.base l).F (S1.ρ l))
          (Φ.toEquiv z) :=
        (contMDiffAt_iff_contDiffAt.mp
          ((he_on.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp
            (Φ.toEquiv z) (hOK.2.1.contMDiffAt (hOK.1.mem_nhds hz)))).differentiableAt (by simp)
      have hc := fderiv_comp z hdF (Φ.contDiff_toFun.differentiable (by simp) z)
      change Function.Bijective
        (fderiv ℝ ((chartAt Euc4 _ ∘ (S1.B.base l).F (S1.ρ l)) ∘ Φ.toEquiv) z)
      rw [hc]
      exact (hOK.2.2.1 (Φ.toEquiv z) hz).comp (hΦ_bij z),
    fun z₁ hz₁ z₂ hz₂ hEq => Φ.toEquiv.injective
      ((hKret_handle ▸ hOK.2.2.2.2.1) (hΦ_Kret_fwd z₁ hz₁) (hΦ_Kret_fwd z₂ hz₂) hEq),
    by rw [Set.image_comp, hΦ_Kret_eq, hKret_handle]; rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Unconditional Obstruction-14-Free Straightened Retained-Base Meridian Cap**:
Given ANY `S24CRound1SphereOne` and `S2BOwnBaseProbe`, constructs for ALL small `ε > 0` a meridian
cap around ANY `u₀ ∈ A_ret° \ {(ownProbe.x₀ l).1}` in the straightened chart `F_str = F ∘ Φ`,
allowing closed `K_ext` to contain `exactNeckAndSlab Qv l`, `v0AllCapBdy Qv`,
`extra05E_crescentUnion Qv`, `s24cLocalFillUnion S1`, AND all foreign `S1.T m` (`m ≠ l`)!
(When `u₀ ∉ ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l)`, `F_str (u₀, (1+ε)•z) = F (u₀, (1+ε)•z)`!) -/
theorem s24c_stage1_straightened_base_meridian_cap
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (l : Qv.Q.S.κ) (sph_l : S24CRound1SphereOne Qv hLift S1 l ∅)
    (Φ : SmoothEucDiffeo 4) (ε_max : ℝ) (hεmax0 : 0 < ε_max)
    (hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ.toEquiv z) = euc4SndCLM z)
    (hΦ_out : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) ∧ ‖v‖ < 7 / 4) →
      Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v))
    (hΦ_iff : ∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 + 2 * ε_max →
      ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u = (ownProbe.x₀ l).1))
    (hΦ_Kret : Φ.toEquiv '' (euc2ProdToEuc4 ''
        ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ×ˢ
          Metric.closedBall (0 : Euc 2) 1)) =
      euc2ProdToEuc4 ''
        ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ×ˢ
          Metric.closedBall (0 : Euc 2) 1))
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range sph_l.sphere.core) K_ext)
    (hSph_shell : Set.range sph_l.sphere.core ⊆ U_shell)
    (hBase_avoid : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      u ≠ (ownProbe.x₀ l).1 →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))) ∉ K_ext)
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell)
    {u₀ : Euc 2} (hu₀_lt1 : ‖u₀‖ < 1)
    (hu₀_ret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u₀ - (S1.C l).u j‖)
    (hu₀_ne : u₀ ≠ (ownProbe.x₀ l).1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_base : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_base (boundaryS1ToD2 z) =
            (S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u₀, (1 + ε) • z.1)))) ∧
          Disjoint (Set.range D_base) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_base ⊆ U_shell := by
  let F := (S1.B.base l).F (S1.ρ l)
  let F_str : Euc4 → M := F ∘ Φ.toEquiv
  let UF_str : Set Euc4 := Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
  have hAret_cl : IsClosed A_ret := by
    have hEq : A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} := by
      ext u; simp [A_ret]
    rw [hEq]; exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hAret_cpt : IsCompact A_ret :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAret_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_handle : K_ret = handleToEuc4 ''
      {p : StandardHandle | ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, huret⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), huret, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hFstr_ret : F_str '' K_ret = S1.B.swarmRetainedBase S1.ρ l := by
    change (F ∘ Φ.toEquiv) '' K_ret = _
    rw [Set.image_comp]
    have hΦK : Φ.toEquiv '' K_ret = K_ret := hΦ_Kret
    rw [hΦK, hKret_handle]; rfl
  have hKret_UF : K_ret ⊆ UF_str := fun z hz => by
    change Φ.toEquiv z ∈ (S1.B.base l).UF (S1.ρ l)
    have hΦz : Φ.toEquiv z ∈ K_ret := by
      have hΦK : Φ.toEquiv '' K_ret = K_ret := hΦ_Kret
      rw [← hΦK]; exact ⟨z, hz, rfl⟩
    rw [hKret_handle] at hΦz
    exact hOK.2.2.2.1 hΦz
  have hKret_inj : Set.InjOn F_str K_ret := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hΦK : Φ.toEquiv '' K_ret = K_ret := hΦ_Kret
    have h1 : Φ.toEquiv z₁ ∈ K_ret := by rw [← hΦK]; exact ⟨z₁, hz₁, rfl⟩
    have h2 : Φ.toEquiv z₂ ∈ K_ret := by rw [← hΦK]; exact ⟨z₂, hz₂, rfl⟩
    rw [hKret_handle] at h1 h2
    exact Φ.toEquiv.injective (hOK.2.2.2.2.1 h1 h2 hEq)
  have hUFstr_open : IsOpen UF_str := hOK.1.preimage Φ.contDiff_toFun.continuous
  have hFstr_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_str UF_str :=
    hOK.2.1.comp Φ.contDiff_toFun.contMDiff.contMDiffOn fun _ hz => hz
  have hΦ_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ (Φ.toEquiv : Euc4 → Euc4) z) := fun z => by
    have hc := fderiv_comp z (Φ.contDiff_invFun.differentiable (by simp) (Φ.toEquiv z))
      (Φ.contDiff_toFun.differentiable (by simp) z)
    rw [show (Φ.toEquiv.symm : Euc4 → Euc4) ∘ Φ.toEquiv = id from funext Φ.toEquiv.symm_apply_apply,
      fderiv_id] at hc
    have hinj : Function.Injective (fderiv ℝ (Φ.toEquiv : Euc4 → Euc4) z) := fun v₁ v₂ h => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hc
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2; rw [h1, h2, h]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hFstr_bij : ∀ z ∈ UF_str, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_str z) ∘ F_str) z) := by
    intro z hz
    have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (F (Φ.toEquiv z))) (chartAt Euc4 (F (Φ.toEquiv z))).source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
    have hdF : DifferentiableAt ℝ (chartAt Euc4 (F (Φ.toEquiv z)) ∘ F) (Φ.toEquiv z) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((he_on.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp
          (Φ.toEquiv z) (hOK.2.1.contMDiffAt (hOK.1.mem_nhds hz)))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F (Φ.toEquiv z)) ∘ F) ∘ Φ.toEquiv) z)
    rw [fderiv_comp z hdF (Φ.contDiff_toFun.differentiable (by simp) z)]
    exact (hOK.2.2.1 (Φ.toEquiv z) hz).comp (hΦ_bij z)
  -- Induced 2D diffeomorphism `φ₀ u := euc4FstCLM (Φ (u, 0))` on the zero section `v = 0`.
  let φ₀ : Euc 2 → Euc 2 := fun u => euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, 0)))
  let φ₀i : Euc 2 → Euc 2 := fun u => euc4FstCLM (Φ.toEquiv.symm (euc2ProdToEuc4 (u, 0)))
  have hΦ_z0 : ∀ u : Euc 2, Φ.toEquiv (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (φ₀ u, 0) := fun u => by
    have hs := hΦ_snd (euc2ProdToEuc4 (u, 0))
    have hs0 : euc4SndCLM (euc2ProdToEuc4 (u, 0)) = 0 :=
      congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
    rw [hs0] at hs
    ext i; fin_cases i
    · rfl
    · rfl
    · exact congrArg (fun v : Euc 2 => v 0) hs
    · exact congrArg (fun v : Euc 2 => v 1) hs
  have hΦi_z0 : ∀ u : Euc 2, Φ.toEquiv.symm (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (φ₀i u, 0) := fun u => by
    have hs := hΦ_snd (Φ.toEquiv.symm (euc2ProdToEuc4 (u, 0)))
    rw [Φ.toEquiv.apply_symm_apply] at hs
    have hs0 : euc4SndCLM (euc2ProdToEuc4 (u, 0)) = 0 :=
      congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
    rw [hs0] at hs
    ext i; fin_cases i
    · rfl
    · rfl
    · exact congrArg (fun v : Euc 2 => v 0) hs.symm
    · exact congrArg (fun v : Euc 2 => v 1) hs.symm
  have hφ₀_left : ∀ u, φ₀i (φ₀ u) = u := fun u => by
    dsimp only [φ₀i]; rw [← hΦ_z0 u, Φ.toEquiv.symm_apply_apply]
    exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
  have hφ₀_right : ∀ u, φ₀ (φ₀i u) = u := fun u => by
    dsimp only [φ₀]; rw [← hΦi_z0 u, Φ.toEquiv.apply_symm_apply]
    exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
  let x_hit_str : Euc 2 := φ₀i sph_l.x_hit.1
  have hHit_str_eq : F_str (euc2ProdToEuc4 (x_hit_str, 0)) = sph_l.sphere.core swarmContractionHitPole := by
    change F (Φ.toEquiv (euc2ProdToEuc4 (φ₀i sph_l.x_hit.1, 0))) = _
    rw [← hΦi_z0, Φ.toEquiv.apply_symm_apply]
    exact (s32c_baseF_zero_eq_whitney_core Qv hLift S1 l sph_l.x_hit).trans sph_l.hit_eq.symm
  have hBall_in : ∀ u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l),
      ‖u‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + ownProbe.δ₀ l < ‖u - (S1.C l).u j‖ := fun u hu => by
    have hdu : ‖u - (ownProbe.x₀ l).1‖ < 3 * ownProbe.δ₀ l := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    refine ⟨by have := norm_add_le (u - (ownProbe.x₀ l).1) (ownProbe.x₀ l).1; rw [sub_add_cancel] at this; linarith [ownProbe.hx₀_band l, ownProbe.hδ₀_pos l, (S1.B.a_room l).1, (S1.B.a_room l).2],
      fun j => by
        have hle_rm : (S1.δ l).1 j ≤ (S1.C l).radiusMax j := ((S1.δ l).2 j).2
        have htri := norm_sub_norm_le ((ownProbe.x₀ l).1 - (S1.C l).u j) ((ownProbe.x₀ l).1 - u)
        rw [show ((ownProbe.x₀ l).1 - (S1.C l).u j) - ((ownProbe.x₀ l).1 - u) =
            u - (S1.C l).u j by abel, norm_sub_rev (ownProbe.x₀ l).1 u] at htri
        linarith [ownProbe.hx₀_punc l j]⟩
  have hxstr_open : ‖x_hit_str‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖x_hit_str - (S1.C l).u j‖ := by
    by_cases hb : x_hit_str ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l)
    · have hi := hBall_in _ hb
      exact ⟨hi.1, fun j => by linarith [hi.2 j, ownProbe.hδ₀_pos l]⟩
    · have hfix : φ₀ x_hit_str = x_hit_str := by
        show euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (x_hit_str, 0))) = x_hit_str
        rw [hΦ_out x_hit_str 0 fun h => hb h.1]
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (x_hit_str, 0))).1 = x_hit_str
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hφ₀_right] at hfix; rw [← hfix]
      exact ⟨mem_ball_zero_iff.mp sph_l.x_hit_open, sph_l.x_hit_ret⟩
  have hxstr_ne : x_hit_str ≠ (ownProbe.x₀ l).1 := fun h => by
    have hNS : F_str (euc2ProdToEuc4 (x_hit_str, 0)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l :=
      (hΦ_iff x_hit_str 0 hxstr_open.1.le (by simp; linarith)).mpr h
    rw [hHit_str_eq] at hNS
    exact Set.disjoint_left.mp sph_l.clear_stage4Obs ⟨swarmContractionHitPole, rfl⟩
      (Or.inr (Set.mem_iUnion.mpr ⟨l, hNS⟩))
  -- Route a path `α` from `u₀` to `x_hit_str` avoiding all `g` puncture balls PLUS `closedBall (x₀ l) r_q`!
  let r_q : ℝ := min (ownProbe.δ₀ l) (min (‖u₀ - (ownProbe.x₀ l).1‖ / 2)
    (‖x_hit_str - (ownProbe.x₀ l).1‖ / 2))
  have hrq0 : 0 < r_q := lt_min (ownProbe.hδ₀_pos l)
    (lt_min (half_pos (norm_sub_pos_iff.mpr hu₀_ne)) (half_pos (norm_sub_pos_iff.mpr hxstr_ne)))
  let g := (S1.C l).g
  let c_ext : Fin (g + 1) → Euc 2 := Fin.snoc (S1.C l).u (ownProbe.x₀ l).1
  let d_ext : Fin (g + 1) → ℝ := Fin.snoc (S1.δ l).1 r_q
  obtain ⟨α, hα0, hα1, hα_open⟩ := s32c_puncturedDisk_path_avoiding_balls (c := c_ext) (ρ := d_ext)
    (fun i => Fin.lastCases (by simp [d_ext, hrq0]) (fun j => by simp [d_ext, (S1.C l).size_pos (S1.δ l) j]) i)
    (fun i => Fin.lastCases
      (by simp only [c_ext, d_ext, Fin.snoc_last]
          linarith [min_le_left (ownProbe.δ₀ l) (min (‖u₀ - (ownProbe.x₀ l).1‖ / 2) (‖x_hit_str - (ownProbe.x₀ l).1‖ / 2)),
            ownProbe.hx₀_band l, (S1.B.a_room l).1, (S1.B.a_room l).2, ownProbe.hδ₀_pos l])
      (fun j => by simp [c_ext, d_ext, (S1.C l).size_in (S1.δ l) j]) i)
    (fun i₁ i₂ => by
      refine Fin.lastCases ?_ (fun j₁ => Fin.lastCases ?_ (fun j₂ => ?_) i₂) i₁
      · refine Fin.lastCases (fun h => False.elim (h rfl)) (fun j₂ _ => ?_) i₂
        simp only [c_ext, d_ext, Fin.snoc_last, Fin.snoc_castSucc]
        have hle_rm : (S1.δ l).1 j₂ ≤ (S1.C l).radiusMax j₂ := ((S1.δ l).2 j₂).2
        linarith [min_le_left (ownProbe.δ₀ l) (min (‖u₀ - (ownProbe.x₀ l).1‖ / 2) (‖x_hit_str - (ownProbe.x₀ l).1‖ / 2)),
          ownProbe.hx₀_punc l j₂, ownProbe.hδ₀_pos l]
      · intro _
        simp only [c_ext, d_ext, Fin.snoc_last, Fin.snoc_castSucc]
        rw [norm_sub_rev]
        have hle_rm : (S1.δ l).1 j₁ ≤ (S1.C l).radiusMax j₁ := ((S1.δ l).2 j₁).2
        linarith [min_le_left (ownProbe.δ₀ l) (min (‖u₀ - (ownProbe.x₀ l).1‖ / 2) (‖x_hit_str - (ownProbe.x₀ l).1‖ / 2)),
          ownProbe.hx₀_punc l j₁, ownProbe.hδ₀_pos l]
      · intro h; simp only [c_ext, d_ext, Fin.snoc_castSucc]
        exact (S1.C l).size_gap (S1.δ l) fun hj => h (congrArg Fin.castSucc hj))
    hu₀_lt1 hxstr_open.1
    (fun i => Fin.lastCases
      (by simp only [c_ext, d_ext, Fin.snoc_last]
          have := (min_le_right (ownProbe.δ₀ l) _).trans
            (min_le_left (‖u₀ - (ownProbe.x₀ l).1‖ / 2) (‖x_hit_str - (ownProbe.x₀ l).1‖ / 2))
          linarith [norm_sub_pos_iff.mpr hu₀_ne])
      (fun j => by simp only [c_ext, d_ext, Fin.snoc_castSucc]; exact hu₀_ret j) i)
    (fun i => Fin.lastCases
      (by simp only [c_ext, d_ext, Fin.snoc_last]
          have := (min_le_right (ownProbe.δ₀ l) _).trans
            (min_le_right (‖u₀ - (ownProbe.x₀ l).1‖ / 2) (‖x_hit_str - (ownProbe.x₀ l).1‖ / 2))
          linarith [norm_sub_pos_iff.mpr hxstr_ne])
      (fun j => by simp only [c_ext, d_ext, Fin.snoc_castSucc]; exact hxstr_open.2 j) i)
  -- Trim `A_in ⊆ A_ret` separating `F_str '' (A_in × D²)` from `∂D²`, all seams `K_tor`, AND `{x₀ l}`!
  let K_tor : Set M := ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j =>
    (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  have hSph_cl : IsClosed (Set.range sph_l.sphere.core) :=
    (isCompact_range sph_l.sphere.core.continuous).isClosed
  have hSph_disj_Ktor : Disjoint (Set.range sph_l.sphere.core) K_tor :=
    disjoint_iUnion_right.mpr fun j => sph_l.clear_stage1Tor l j
  have hFstr_bdy_out : ∀ (u : Euc 2) (v : Euc 2), ‖u‖ = 1 → ‖v‖ ≤ 1 →
      F_str (euc2ProdToEuc4 (u, v)) ∉ Set.range sph_l.sphere.core := fun u v hu1 hv => by
    have hnotb : u ∉ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := fun hb =>
      (hBall_in u hb).1.ne hu1
    have hfix : F_str (euc2ProdToEuc4 (u, v)) = F (euc2ProdToEuc4 (u, v)) := by
      dsimp only [F_str, Function.comp_apply]; rw [hΦ_out u v fun h => hnotb h.1]
    rw [hfix]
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
      congr 1; ext i; fin_cases i <;>
        simp [euc2ProdToEuc4, p_col, smul_smul]
    rw [← hcol_eq]; exact fun hS => Set.disjoint_left.mp (sph_l.clear_outerCollar l) hS ⟨p_col, rfl⟩
  have hFstr_seam_out : ∀ (j : Fin (S1.C l).g) (u v : Euc 2), u ∈ A_ret →
      ‖u - (S1.C l).u j‖ = (S1.δ l).1 j → ‖v‖ ≤ 1 →
      F_str (euc2ProdToEuc4 (u, v)) ∈ K_tor := fun j u v hu hdj hv => by
    have hnotb : u ∉ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := fun hb => by
      linarith [(hBall_in u hb).2 j, ownProbe.hδ₀_pos l]
    have hfix : F_str (euc2ProdToEuc4 (u, v)) = F (euc2ProdToEuc4 (u, v)) := by
      dsimp only [F_str, Function.comp_apply]; rw [hΦ_out u v fun h => hnotb h.1]
    rw [hfix]; refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    have hmem : F (euc2ProdToEuc4 (u, v)) ∈ F '' (handleToEuc4 ''
        {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) :=
      ⟨euc2ProdToEuc4 (u, v), ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1⟩,
        ⟨v, mem_closedBall_zero_iff.mpr hv⟩), hdj, rfl⟩, rfl⟩
    rw [← (S1.t l).hbase_inter_torus j] at hmem; exact hmem.2
  have hFstr_x0_out : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      F_str (euc2ProdToEuc4 ((ownProbe.x₀ l).1, v)) ∉ Set.range sph_l.sphere.core := fun v hv hS =>
    Set.disjoint_left.mp sph_l.clear_stage4Obs hS
      (Or.inr (Set.mem_iUnion.mpr ⟨l, (hΦ_iff (ownProbe.x₀ l).1 v
        (mem_closedBall_zero_iff.mp (ownProbe.x₀ l).2) (by linarith)).mpr rfl⟩))
  -- Single compact bad locus `B_bad ⊆ A_ret` missed by `sph_l.sphere.core` and `range α`!
  let B_bad : Set (Euc 2) :=
    {u ∈ A_ret | ‖u‖ = 1 ∨ (∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j) ∨
      u = (ownProbe.x₀ l).1}
  have hBbad_cl : IsClosed B_bad := by
    have hEq : B_bad = A_ret ∩ ({u : Euc 2 | ‖u‖ = 1} ∪
        ((⋃ j : Fin (S1.C l).g, {u : Euc 2 | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}) ∪
          {(ownProbe.x₀ l).1})) := by
      ext u; simp [B_bad]; tauto
    rw [hEq]
    exact hAret_cl.inter ((isClosed_eq continuous_norm continuous_const).union
      ((isClosed_iUnion_of_finite fun j =>
        isClosed_eq (continuous_id.sub continuous_const).norm continuous_const).union isClosed_singleton))
  have hBbad_cpt : IsCompact B_bad := hAret_cpt.of_isClosed_subset hBbad_cl fun _ h => h.1
  let K_bad4 : Set Euc4 := euc2ProdToEuc4 '' (B_bad ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKbad4_cpt : IsCompact K_bad4 :=
    (hBbad_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_b, hrb0, hrb_sub⟩ := hKbad4_cpt.exists_thickening_subset_open
    (hFstr_cd.continuousOn.isOpen_inter_preimage hUFstr_open hSph_cl.isOpen_compl)
    (by
      rintro _ ⟨⟨u, v⟩, ⟨⟨huA, hbad⟩, hv⟩, rfl⟩
      refine ⟨hKret_UF ⟨(u, v), ⟨huA, hv⟩, rfl⟩, ?_⟩
      rcases hbad with h1 | ⟨j, hj⟩ | hx0
      · exact hFstr_bdy_out u v h1 (mem_closedBall_zero_iff.mp hv)
      · exact fun hS => Set.disjoint_left.mp hSph_disj_Ktor hS
          (hFstr_seam_out j u v huA hj (mem_closedBall_zero_iff.mp hv))
      · subst hx0; exact hFstr_x0_out v (mem_closedBall_zero_iff.mp hv))
  -- Choose positive margin `δ_s` smaller than `r_b / 2` and `dist (range α) B_bad / 2`!
  have hα_pos : ∀ t : unitInterval, ‖α t‖ < 1 ∧
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖α t - (S1.C l).u j‖) ∧
      α t ≠ (ownProbe.x₀ l).1 := fun t =>
    ⟨(hα_open t).1,
     fun j => by simpa [c_ext, d_ext] using (hα_open t).2 (Fin.castSucc j),
     fun h => by
       have hlt := (hα_open t).2 (Fin.last g)
       simp only [c_ext, d_ext, Fin.snoc_last, h, sub_self, norm_zero] at hlt; linarith⟩
  have hBbad_ne : B_bad.Nonempty :=
    ⟨(ownProbe.x₀ l).1,
     ⟨⟨(hBall_in _ (Metric.mem_ball_self (by linarith [ownProbe.hδ₀_pos l]))).1.le,
       fun j => by linarith [(hBall_in _ (Metric.mem_ball_self (by linarith [ownProbe.hδ₀_pos l]))).2 j,
         ownProbe.hδ₀_pos l]⟩, Or.inr (Or.inr rfl)⟩⟩
  have hα_not_bad : ∀ t : unitInterval, α t ∉ B_bad := fun t ⟨_, hbad⟩ => by
    rcases hbad with h1 | ⟨j, hj⟩ | hx0
    · exact (hα_pos t).1.ne h1
    · exact ((hα_pos t).2.1 j).ne' hj
    · exact (hα_pos t).2.2 hx0
  obtain ⟨t_m, _, ht_m⟩ := isCompact_univ.exists_isMinOn ⟨0, Set.mem_univ 0⟩
    ((Metric.continuous_infDist_pt B_bad).comp α.continuous).continuousOn
  have hdα0 : 0 < Metric.infDist (α t_m) B_bad :=
    (hBbad_cl.notMem_iff_infDist_pos hBbad_ne).mp (hα_not_bad t_m)
  let δ_s : ℝ := min (r_b / 2) (Metric.infDist (α t_m) B_bad / 2)
  have hδs0 : 0 < δ_s := lt_min (half_pos hrb0) (half_pos hdα0)
  let A_in : Set (Euc 2) := {u ∈ A_ret | δ_s ≤ Metric.infDist u B_bad}
  have hAin_cl : IsClosed A_in := hAret_cl.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt B_bad))
  have hAin_cpt : IsCompact A_in := hAret_cpt.of_isClosed_subset hAin_cl fun _ h => h.1
  have hAin_sub : A_in ⊆ A_ret := fun _ h => h.1
  have hAin_strict : ∀ u ∈ A_in, ‖u‖ < 1 ∧
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) ∧ u ≠ (ownProbe.x₀ l).1 := fun u hu => by
    have hnb : u ∉ B_bad := (hBbad_cl.notMem_iff_infDist_pos hBbad_ne).mpr (lt_of_lt_of_le hδs0 hu.2)
    refine ⟨lt_of_le_of_ne hu.1.1 fun h => hnb ⟨hu.1, Or.inl h⟩,
      fun j => lt_of_le_of_ne (hu.1.2 j) fun h => hnb ⟨hu.1, Or.inr (Or.inl ⟨j, h.symm⟩)⟩,
      fun h => hnb ⟨hu.1, Or.inr (Or.inr h)⟩⟩
  have hAin_int : ∀ u ∈ A_ret, δ_s < Metric.infDist u B_bad → u ∈ interior A_in := fun u huA hgt => by
    let U_in : Set (Euc 2) :=
      {w : Euc 2 | ‖w‖ < 1 ∧ (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖w - (S1.C l).u j‖) ∧
        δ_s < Metric.infDist w B_bad}
    have hUin_open : IsOpen U_in := by
      have hEq : U_in = {w : Euc 2 | ‖w‖ < 1} ∩
          ((⋂ j : Fin (S1.C l).g, {w : Euc 2 | (S1.δ l).1 j < ‖w - (S1.C l).u j‖}) ∩
            {w : Euc 2 | δ_s < Metric.infDist w B_bad}) := by
        ext w; simp [U_in]
      rw [hEq]
      exact (isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
          (isOpen_lt continuous_const (Metric.continuous_infDist_pt B_bad)))
    have hnb : u ∉ B_bad := (hBbad_cl.notMem_iff_infDist_pos hBbad_ne).mpr (hδs0.trans hgt)
    exact interior_maximal (s := A_in) (t := U_in)
      (fun w hw => ⟨⟨hw.1.le, fun j => (hw.2.1 j).le⟩, hw.2.2.le⟩) hUin_open
      ⟨lt_of_le_of_ne huA.1 fun h => hnb ⟨huA, Or.inl h⟩,
       fun j => lt_of_le_of_ne (huA.2 j) fun h => hnb ⟨huA, Or.inr (Or.inl ⟨j, h.symm⟩)⟩, hgt⟩
  have hAin_avoid : Disjoint (F_str '' (euc2ProdToEuc4 '' (A_in ×ˢ Metric.closedBall (0 : Euc 2) 1)))
      (K_ext ∪ K_tor) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ (hKe | hKt)
    · have hs := hAin_strict u hu; exact hBase_avoid u hs.1 hs.2.1 hs.2.2 ⟨v, hv⟩ hKe
    · rcases Set.mem_iUnion.mp hKt with ⟨j, hj⟩
      by_cases hb : u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l)
      · have hΦz : Φ.toEquiv (euc2ProdToEuc4 (u, v)) =
            euc2ProdToEuc4 (euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v))), v) := by
          have hs := hΦ_snd (euc2ProdToEuc4 (u, v))
          have hsv : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v :=
            congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u, v))
          rw [hsv] at hs
          ext i; fin_cases i
          · rfl
          · rfl
          · exact congrArg (fun w : Euc 2 => w 0) hs
          · exact congrArg (fun w : Euc 2 => w 1) hs
        have hb' : euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈
            Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := by
          by_contra hnot
          have hfix : Φ.toEquiv (Φ.toEquiv (euc2ProdToEuc4 (u, v))) = Φ.toEquiv (euc2ProdToEuc4 (u, v)) := by
            rw [hΦz]; exact hΦ_out _ _ fun h => hnot h.1
          have hfeq : euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v))) = u := by
            rw [Φ.toEquiv.injective hfix]
            exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, v))
          rw [hfeq] at hnot
          exact hnot hb
        have hi := hBall_in _ hb'
        change F (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈ _ at hj; rw [hΦz] at hj
        exact s24c_base_open_disj_torus S1 l hi.1 (fun m => by linarith [hi.2 m, ownProbe.hδ₀_pos l])
          ⟨v, hv⟩ j hj
      · have hfix : F_str (euc2ProdToEuc4 (u, v)) = F (euc2ProdToEuc4 (u, v)) := by
          dsimp only [F_str, Function.comp_apply]; rw [hΦ_out u v fun h => hb h.1]
        rw [hfix] at hj
        have hs := hAin_strict u hu
        exact s24c_base_open_disj_torus S1 l hs.1 hs.2.1 ⟨v, hv⟩ j hj
  have hSph_miss_rim : Disjoint (Set.range sph_l.sphere.core)
      (F_str '' (euc2ProdToEuc4 '' ((A_ret \ A_in) ×ˢ Metric.closedBall (0 : Euc 2) 1))) := by
    rw [Set.disjoint_left]; rintro _ hS ⟨_, ⟨⟨u, v⟩, ⟨⟨huA, hunot⟩, hv⟩, rfl⟩, hEq⟩
    have hlt : Metric.infDist u B_bad < δ_s := by
      by_contra hge; push Not at hge; exact hunot ⟨huA, hge⟩
    obtain ⟨ub, hub, hdu⟩ := hBbad_cpt.exists_infDist_eq_dist hBbad_ne u
    exact (hrb_sub (Metric.mem_thickening_iff.mpr
      ⟨euc2ProdToEuc4 (ub, v), ⟨(ub, v), ⟨hub, hv⟩, rfl⟩,
       (s24c_euc2Prod_dist_le u v ub v).trans_lt (by
        have hδrb : δ_s ≤ r_b / 2 := min_le_left _ _
        rw [dist_self, add_zero, ← hdu]; linarith)⟩)).2 (hEq ▸ hS)
  -- Transversality of `u ↦ F_str (u, 0)` with `sph_l.sphere` at `x_hit_str` via chain rule through `φ₀`.
  have hHit_tr_raw : IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney l))
      (sphereLocalCoreMap4D sph_l.sphere swarmContractionHitPole)
      sph_l.x_hit.1 (sphereLocalCoord4D swarmContractionHitPole) := by
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient ?_).mp sph_l.hit_transv
    rw [discCoreMap4D_eq_core _ sph_l.x_hit, ← sph_l.hit_eq]
    change sph_l.sphere.core swarmContractionHitPole =
      sph_l.sphere.extMap (sphereLocalParam4D _ (sphereLocalCoord4D _), 0)
    rw [sphereLocalParam4D_sphereLocalCoord4D]
    exact (sph_l.sphere.extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩).symm
  have hHit_tr_str : IsManifoldTransverseAt 4 (fun u : Euc 2 => F_str (euc2ProdToEuc4 (u, 0)))
      (sphereLocalCoreMap4D sph_l.sphere swarmContractionHitPole)
      x_hit_str (sphereLocalCoord4D swarmContractionHitPole) := fun hmeet => by
    have hφ₀_cd : ContDiff ℝ ∞ φ₀ :=
      euc4FstCLM.contDiff.comp (Φ.contDiff_toFun.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)))
    have hφ₀i_cd : ContDiff ℝ ∞ φ₀i :=
      euc4FstCLM.contDiff.comp (Φ.contDiff_invFun.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)))
    have hφ₀_surj : Function.Surjective (fderiv ℝ φ₀ x_hit_str) := by
      have hc := fderiv_comp (φ₀ x_hit_str)
        (hφ₀_cd.differentiable (by simp) (φ₀i (φ₀ x_hit_str)))
        (hφ₀i_cd.differentiable (by simp) (φ₀ x_hit_str))
      rw [show φ₀ ∘ φ₀i = id from funext hφ₀_right, fderiv_id, hφ₀_left] at hc
      exact fun y => ⟨fderiv ℝ φ₀i (φ₀ x_hit_str) y, by
        simpa [ContinuousLinearMap.comp_apply] using (congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L y) hc).symm⟩
    have hev : (fun u : Euc 2 => F_str (euc2ProdToEuc4 (u, 0))) =ᶠ[𝓝 x_hit_str]
        discCoreMap4D (Qv.Q.S.whitney l) ∘ φ₀ := by
      have hnb : ∀ᶠ u in 𝓝 x_hit_str, φ₀ u ∈ OpenD2 :=
        hφ₀_cd.continuous.continuousAt (Metric.isOpen_ball.mem_nhds (by
          rw [hφ₀_right]; exact sph_l.x_hit_open))
      filter_upwards [hnb] with u hu
      change F (Φ.toEquiv (euc2ProdToEuc4 (u, 0))) = discCoreMap4D (Qv.Q.S.whitney l) (φ₀ u)
      rw [hΦ_z0 u, discCoreMap4D_eq_core _ ⟨φ₀ u, Metric.ball_subset_closedBall hu⟩]
      exact s32c_baseF_zero_eq_whitney_core Qv hLift S1 l ⟨φ₀ u, Metric.ball_subset_closedBall hu⟩
    have hraw_eq : discCoreMap4D (Qv.Q.S.whitney l) sph_l.x_hit.1 =
        F_str (euc2ProdToEuc4 (x_hit_str, 0)) := by
      rw [discCoreMap4D_eq_core _ sph_l.x_hit, ← sph_l.hit_eq, hHit_str_eq]
    have hsp := hHit_tr_raw (hraw_eq.trans hmeet)
    have hW_diff : DifferentiableAt ℝ
        (chartAt Euc4 (F_str (euc2ProdToEuc4 (x_hit_str, 0))) ∘ discCoreMap4D (Qv.Q.S.whitney l))
        (φ₀ x_hit_str) := by
      have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (F_str (euc2ProdToEuc4 (x_hit_str, 0))))
          (chartAt Euc4 (F_str (euc2ProdToEuc4 (x_hit_str, 0)))).source :=
        contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
      have hW_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (Qv.Q.S.whitney l)) :=
        (Qv.Q.S.whitney l).contMDiff_extMap.comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      exact (contMDiffAt_iff_contDiffAt.mp
        ((he_on.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (by rw [hφ₀_right, hraw_eq]; exact mem_chart_source _ _))).comp _ hW_cd.contMDiffAt)).differentiableAt (by simp)
    have hrng : LinearMap.range
        (fderiv ℝ (chartAt Euc4 (F_str (euc2ProdToEuc4 (x_hit_str, 0))) ∘
          fun u : Euc 2 => F_str (euc2ProdToEuc4 (u, 0))) x_hit_str).toLinearMap =
      LinearMap.range
        (fderiv ℝ (chartAt Euc4 (F_str (euc2ProdToEuc4 (x_hit_str, 0))) ∘
          discCoreMap4D (Qv.Q.S.whitney l)) sph_l.x_hit.1).toLinearMap := by
      rw [(hev.fun_comp _).fderiv_eq]
      change LinearMap.range (fderiv ℝ ((chartAt Euc4 _ ∘ discCoreMap4D (Qv.Q.S.whitney l)) ∘ φ₀) x_hit_str).toLinearMap = _
      rw [fderiv_comp x_hit_str hW_diff (hφ₀_cd.differentiable (by simp) x_hit_str), hφ₀_right]
      ext v; constructor
      · rintro ⟨w, rfl⟩; exact ⟨fderiv ℝ φ₀ x_hit_str w, rfl⟩
      · rintro ⟨w, rfl⟩; obtain ⟨w', hw'⟩ := hφ₀_surj w; exact ⟨w', by rw [← hw']; rfl⟩
    change LinearMap.range _ ⊔ LinearMap.range _ = ⊤
    dsimp only
    rw [hrng, ← hraw_eq]; exact hsp
  have hHit_uniq : ∀ (y : SphereS2) (u : Euc 2), u ∈ A_ret →
      sph_l.sphere.core y = F_str (euc2ProdToEuc4 (u, 0)) → y = swarmContractionHitPole := by
    intro y u hu hEq
    have hΦu : Φ.toEquiv (euc2ProdToEuc4 (u, 0)) ∈ K_ret := by
      have hΦK : Φ.toEquiv '' K_ret = K_ret := hΦ_Kret
      rw [← hΦK]; exact ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, mem_closedBall_self zero_le_one⟩, rfl⟩, rfl⟩
    have hφu_1 : ‖φ₀ u‖ ≤ 1 := by
      rcases hΦu with ⟨⟨u', _⟩, ⟨hu', _⟩, hzu⟩
      have : φ₀ u = u' := by
        dsimp only [φ₀]; rw [← hzu]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _)
      exact this ▸ hu'.1
    refine sph_l.hit_unique y ⟨⟨φ₀ u, mem_closedBall_zero_iff.mpr hφu_1⟩, ?_⟩
    rw [hEq]; change (Qv.Q.S.whitney l).core _ = F (Φ.toEquiv (euc2ProdToEuc4 (u, 0)))
    rw [hΦ_z0 u]
    exact (s32c_baseF_zero_eq_whitney_core Qv hLift S1 l ⟨φ₀ u, mem_closedBall_zero_iff.mpr hφu_1⟩).symm
  obtain ⟨ε_hit, hεhit0, hDhit⟩ :=
    s24c_chart_hit_meridian_cap_trim hUFstr_open hFstr_cd hFstr_bij hAret_cpt hAin_cpt hAin_sub
      hKret_UF hKret_inj sph_l.sphere swarmContractionHitPole x_hit_str
      (hAin_int x_hit_str ⟨hxstr_open.1.le, fun j => (hxstr_open.2 j).le⟩ (by
        have hle : Metric.infDist (α t_m) B_bad ≤ Metric.infDist (α 1) B_bad := ht_m (Set.mem_univ (1 : unitInterval))
        rw [hα1] at hle
        have hδle : δ_s ≤ Metric.infDist (α t_m) B_bad / 2 := min_le_right _ _
        linarith))
      hHit_str_eq hHit_uniq hHit_tr_str (hK_cl.union hKtor_cl) hU_open
      (Disjoint.union_right hSph_avoid hSph_disj_Ktor) hSph_shell hAin_avoid
      (Set.Subset.trans (Set.image_mono (Set.image_mono (Set.prod_mono_left hAin_sub)))
        (hFstr_ret.symm ▸ hRet_shell))
      hSph_miss_rim
  have hα_in_Ain : ∀ t : unitInterval, α t ∈ A_in := fun t =>
    ⟨⟨(hα_pos t).1.le, fun j => ((hα_pos t).2.1 j).le⟩, by
      have hle : Metric.infDist (α t_m) B_bad ≤ Metric.infDist (α t) B_bad := ht_m (Set.mem_univ t)
      have hδle : δ_s ≤ Metric.infDist (α t_m) B_bad / 2 := min_le_right _ _
      linarith⟩
  obtain ⟨ε₀, hε₀0, hD₀⟩ :=
    s24c_chart_slide_meridian_cap hUFstr_open hFstr_cd hFstr_bij hAret_cpt hKret_UF hKret_inj
      α (fun t => hAin_sub (hα_in_Ain t)) (hK_cl.union hKtor_cl) hU_open
      (fun t v => Set.disjoint_left.mp hAin_avoid ⟨_, ⟨(α t, v.1), ⟨hα_in_Ain t, v.2⟩, rfl⟩, rfl⟩)
      (fun t v => hRet_shell (hFstr_ret ▸ ⟨_, ⟨(α t, v.1), ⟨hAin_sub (hα_in_Ain t), v.2⟩, rfl⟩, rfl⟩))
      hεhit0 (fun ε hε0 hεle => by
        obtain ⟨D, hb, hd, hs⟩ := hDhit ε hε0 hεle
        exact ⟨D, fun z => by rw [hb z, hα1], hd, hs⟩)
  refine ⟨ε₀, hε₀0, fun ε hε0 hεle => ?_⟩
  obtain ⟨D, hb, hd, hs⟩ := hD₀ ε hε0 hεle
  refine ⟨D, fun z => by rw [hb z, hα0]; rfl, ?_, hs⟩
  refine hd.mono_right ?_
  rintro x (hKe | hS1)
  · exact Or.inl (Or.inl hKe)
  · rw [S1.stage1_thickening_eq l] at hS1
    rcases hS1 with hRet | hKt
    · exact Or.inr (hFstr_ret.symm ▸ hRet)
    · exact Or.inl (Or.inr hKt)

end Round1Stage1Caps

#print axioms s24c_chart_slide_meridian_cap
#print axioms s24c_radial_lift_chart_cap
#print axioms s24c_radial_lift_torus_cap
#print axioms s24c_stage1_torus_meridian_cap_of_baseCap
#print axioms s24c_straightened_baseChart_props
#print axioms s24c_stage1_straightened_base_meridian_cap

end Poincare4DModern.Core
