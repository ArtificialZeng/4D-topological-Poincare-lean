import Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_SymPushOff4D
import Poincare4DModern.Core.OAI_SwarmSep_ExteriorCollar4D

/-!
# DirectSeal — Modular Multi-Stage Symmetric Contraction & Push-Off (`OAI_SwarmSep_DirectSeal_SymPushOff4D`)

Modular symmetric surface-stage contraction with simultaneous multi-cap / multi-stage push-off
(built directly on top of the verified `.olean` `OAI_SwarmSep_V2Assembly_SymPushOff4D`,
`SymPrep4D`, `LocalPert4D`, and `ExteriorCollar4D`), supporting BOTH:
1. **Simultaneous locally finite push-off** (BKKPR Exterior Lemma 17.4 across infinitely many
   intersecting gropes `OG.κ`, where each cap is pushed off finitely many stages simultaneously
   using `directSeal_glue_pushOff_balls`), and
2. **Sequential finite-shell two-stage push-off** (Freedman–Quinn §2.4.2 Round 0 / Round 1,
   preserving disjointness from fixed untouched sheets `F_fix` whose intersection with the
   contracting caps is finite).

## Exports
- `directSeal_compact_arc_tube_emb`: fixed-`r_thin` clean-collar open tube embedding around ANY
  compact `A ⊆ ClosedD2` avoiding self-intersections of `C`.
- `directSeal_thinNormal_disjoint_closed`: fixed-`r_thin` tube avoidance of any closed `Z : Set M`.
- `directSeal_thinNormal_disjoint_cap`: fixed-`r_thin` tube avoidance of another clean-collar `C₂.thinNormal`.
- `directSeal_glue_pushOff_balls`: locally thins `D` on pairwise-disjoint interior balls and glues
  per-ball `SmoothDiffeo4D M` push-offs fixing each outer annulus, achieving core & ball-frame
  avoidance of a closed target `Δ_all` while preserving disjointness from closed `Z_avoid`.
- `directSeal_singleHit_straighten_data`: straightens one simple transverse crossing `x₀` of
  `D.core` against `C_self.core` (`u₀`) inside a clean collar ball, returning `(r_max, δ_in, r_w, w_min, Φ_str)`
  ready for any thinning parameter `ρ_thin ∈ (0, min r_w (w_min / 2)]`.
- `directSeal_symContract_pushOff_of_transverse`: sharp symmetric contraction of a single stage `S`
  with simultaneous `V_room`-localized push-off of a finite family `E : ∀ l : Fin m, SmoothCap4D (b_E l)`
  avoiding both closed `Z_fix` (disjoint from `S ∪ C_A ∪ C_B`) and closed `F_fix` (disjoint from
  `S ∪ ⋃ E.core`, meeting `C_A, C_B` only finitely).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology Manifold ContDiff BigOperators

/-! ## Part 1 — Metric, Separation & Fixed-`r_thin` Clean-Collar Tube Helpers -/

section CleanCollarTubes

lemma directSeal_norm_sq_euc2Prod (u w : Euc2) :
    ‖euc2ProdToEuc4 (u, w)‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  ring

lemma directSeal_norm_fst_le (z : Euc4) : ‖(euc4ToEuc2Prod z).1‖ ≤ ‖z‖ := by
  have h4 := directSeal_norm_sq_euc2Prod (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
  rw [euc2ProdToEuc4_euc4ToEuc2Prod] at h4
  nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]

lemma directSeal_norm_euc2Prod_le (u w : Euc2) :
    ‖euc2ProdToEuc4 (u, w)‖ ≤ ‖u‖ + ‖w‖ := by
  have h4 := directSeal_norm_sq_euc2Prod u w
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, w)), norm_nonneg u, norm_nonneg w]

lemma directSeal_dist_euc2Prod_le (u₁ u₂ w₁ w₂ : Euc2) :
    dist (euc2ProdToEuc4 (u₁, w₁)) (euc2ProdToEuc4 (u₂, w₂)) ≤ ‖u₁ - u₂‖ + ‖w₁ - w₂‖ := by
  rw [dist_eq_norm]
  have hsub : euc2ProdToEuc4 (u₁, w₁) - euc2ProdToEuc4 (u₂, w₂) =
      euc2ProdToEuc4 (u₁ - u₂, w₁ - w₂) := by
    change euc2ProdToEuc4CLM (u₁, w₁) - euc2ProdToEuc4CLM (u₂, w₂) = euc2ProdToEuc4CLM (u₁ - u₂, w₁ - w₂)
    rw [← map_sub]; rfl
  rw [hsub]
  exact directSeal_norm_euc2Prod_le (u₁ - u₂) (w₁ - w₂)

lemma directSeal_compact_separated_open {M : Type} [MetricSpace M]
    {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ O₁ O₂ : Set M, IsOpen O₁ ∧ IsOpen O₂ ∧ K₁ ⊆ O₁ ∧ K₂ ⊆ O₂ ∧ Disjoint O₁ O₂ := by
  obtain ⟨η, hη0, hη⟩ := hK₁.exists_thickening_subset_open hK₂.isClosed.isOpen_compl hdisj.subset_compl_right
  refine ⟨Metric.thickening (η / 2) K₁, Metric.thickening (η / 2) K₂,
    Metric.isOpen_thickening, Metric.isOpen_thickening,
    Metric.self_subset_thickening (by positivity) K₁,
    Metric.self_subset_thickening (by positivity) K₂, ?_⟩
  rw [Set.disjoint_left]
  rintro x hx₁ hx₂
  rw [Metric.mem_thickening_iff] at hx₁ hx₂
  rcases hx₁ with ⟨a, ha, hxa⟩
  rcases hx₂ with ⟨b, hb, hxb⟩
  have hba : dist b a < η := by
    calc dist b a ≤ dist b x + dist x a := dist_triangle b x a
      _ = dist x b + dist x a := by rw [dist_comm]
      _ < η / 2 + η / 2 := add_lt_add hxb hxa
      _ = η := by ring
  exact hη (Metric.mem_thickening_iff.mpr ⟨a, ha, hba⟩) hb

private lemma directSeal_thinNormalMap_mem_thickening
    {A : Set Euc2} {r_mc r_thin ρ δ_u η : ℝ}
    (_hr_lt : r_mc < r_thin) (hr1 : r_thin < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hδ_le_r : δ_u ≤ r_thin - r_mc) (hδ_le_η : δ_u + ρ ≤ η)
    {u w : Euc2} (hu : u ∈ Metric.thickening δ_u A) (hw : ‖w‖ ≤ 1) :
    thinNormalMap4D ρ r_thin (euc2ProdToEuc4 (u, w)) ∈
      Metric.thickening η
        (euc2ProdToEuc4 '' ((A ×ˢ {(0 : Euc2)}) ∪ ((A ∩ {x : Euc2 | r_mc ≤ ‖x‖}) ×ˢ ClosedD2))) := by
  rw [Metric.mem_thickening_iff] at hu ⊢
  rcases hu with ⟨a, ha, hua⟩
  rw [dist_eq_norm] at hua
  by_cases hle : ‖u‖ ≤ r_thin
  · have hEq : thinNormalMap4D ρ r_thin (euc2ProdToEuc4 (u, w)) = euc2ProdToEuc4 (u, ρ • w) := by
      rw [thinNormalMap4D_eq_scaleV4D_of_le hr1 (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hle)]
      simp [scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨euc2ProdToEuc4 (a, 0), ⟨(a, 0), Or.inl ⟨ha, rfl⟩, rfl⟩, ?_⟩
    rw [hEq]
    have hd := directSeal_dist_euc2Prod_le u a (ρ • w) 0
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0] at hd
    have hρw : ρ * ‖w‖ ≤ ρ := by nlinarith
    linarith
  · push Not at hle
    have ha_mc : r_mc ≤ ‖a‖ := by
      have htr := norm_sub_norm_le u a
      linarith
    let s : ℝ := thinNormalScale ρ r_thin ‖u‖
    have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    have hsw : s • w ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith
    have hEq : thinNormalMap4D ρ r_thin (euc2ProdToEuc4 (u, w)) = euc2ProdToEuc4 (u, s • w) := by
      simp [thinNormalMap4D, s, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨euc2ProdToEuc4 (a, s • w), ⟨(a, s • w), Or.inr ⟨⟨ha, ha_mc⟩, hsw⟩, rfl⟩, ?_⟩
    rw [hEq]
    have hd := directSeal_dist_euc2Prod_le u a (s • w) (s • w)
    rw [sub_self, norm_zero, add_zero] at hd
    linarith

private lemma directSeal_cleanCollar_disj_pt
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {r_clean r_mc : ℝ} (hrc_lt : r_clean < r_mc)
    (hCol_inj : Set.InjOn C.disc.framing {p : StandardHandle | r_clean ≤ ‖(p.1 : Euc2)‖})
    (hCol_disj : Disjoint
      (C.disc.framing '' {p : StandardHandle | r_clean ≤ ‖(p.1 : Euc2)‖})
      (C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < r_clean}))
    {u₁ u₂ w₂ : Euc2} (hu₁ : u₁ ∈ ClosedD2) (hu₂ : u₂ ∈ ClosedD2)
    (hw₂ : w₂ ∈ ClosedD2) (hrmc : r_mc ≤ ‖u₂‖)
    (hEq : C.disc.extMap (euc2ProdToEuc4 (u₁, 0)) = C.disc.extMap (euc2ProdToEuc4 (u₂, w₂))) :
    u₁ = u₂ ∧ (0 : Euc2) = w₂ := by
  let p₁ : StandardHandle := (⟨u₁, hu₁⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  let p₂ : StandardHandle := (⟨u₂, hu₂⟩, ⟨w₂, hw₂⟩)
  have hfEq : C.disc.framing p₁ = C.disc.framing p₂ := by
    rw [← C.disc.extMap_eq p₁, ← C.disc.extMap_eq p₂]; exact hEq
  have hp2 : r_clean ≤ ‖(p₂.1 : Euc2)‖ := by change r_clean ≤ ‖u₂‖; linarith
  by_cases hp1 : r_clean ≤ ‖(p₁.1 : Euc2)‖
  · have hpeq := hCol_inj hp1 hp2 hfEq
    exact ⟨congrArg (fun p : StandardHandle => (p.1 : Euc2)) hpeq,
      congrArg (fun p : StandardHandle => (p.2 : Euc2)) hpeq⟩
  · push Not at hp1
    exact False.elim (Set.disjoint_left.mp hCol_disj ⟨p₂, hp2, hfEq.symm⟩ ⟨p₁, hp1, rfl⟩)

/-- **Fixed-`r_thin` Clean-Collar Open Tube Embedding (`directSeal_compact_arc_tube_emb`)**:
For any smooth cap `C` with an injective, interior-disjoint outer collar `{r_clean ≤ ‖u‖ ≤ 1}` and
any fixed `r_thin ∈ (r_clean, 1)` and compact `A ⊆ ClosedD2` avoiding self-double points of `C`,
yields `ρ_max ∈ (0, 1]` and an open `U_arc ⊇ A` such that for EVERY `ρ ∈ (0, ρ_max]`, the thinned
cap `C' := C.thinNormal hρ0 hρ1 hr0 hr1` has a smooth open diffeomorphism `(W_tube, C'.extMap, inv_tube)`
covering `(U_arc ∩ ClosedD2) × ClosedD2` with ZERO other-sheet collisions against `C'.disc.framing`. -/
theorem directSeal_compact_arc_tube_emb
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {r_clean r_thin : ℝ} (hr0 : 0 < r_clean) (hrc_lt : r_clean < r_thin) (hr1 : r_thin < 1)
    (hCol_inj : Set.InjOn C.disc.framing {p : StandardHandle | r_clean ≤ ‖(p.1 : Euc2)‖})
    (hCol_disj : Disjoint
      (C.disc.framing '' {p : StandardHandle | r_clean ≤ ‖(p.1 : Euc2)‖})
      (C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < r_clean}))
    {A : Set Euc2} (hA_cpt : IsCompact A) (hA_sub : A ⊆ ClosedD2)
    (hA_noself : ∀ u ∈ A, ∀ y ∈ ClosedD2, u ≠ y →
      C.disc.extMap (euc2ProdToEuc4 (u, 0)) ≠ C.disc.extMap (euc2ProdToEuc4 (y, 0))) :
    ∃ (ρ_max : ℝ) (U_arc : Set Euc2),
      0 < ρ_max ∧ ρ_max ≤ 1 ∧ IsOpen U_arc ∧ A ⊆ U_arc ∧
      ∀ {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_le : ρ ≤ ρ_max) (hρ1 : ρ ≤ 1),
        let C' : SmoothCap4D b := C.thinNormal hρ0 hρ1 (hr0.trans hrc_lt) hr1
        ∃ (W_tube : Set Euc4) (inv_tube : M → Euc4),
          IsOpen W_tube ∧ IsOpen (C'.disc.extMap '' W_tube) ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_tube (C'.disc.extMap '' W_tube) ∧
          (∀ z ∈ W_tube, inv_tube (C'.disc.extMap z) = z) ∧
          (∀ y ∈ C'.disc.extMap '' W_tube, C'.disc.extMap (inv_tube y) = y) ∧
          (∀ u ∈ U_arc, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 → euc2ProdToEuc4 (u, w) ∈ W_tube) ∧
          (∀ z ∈ W_tube, (euc4ToEuc2Prod z).1 ∈ U_arc → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → ∀ p : StandardHandle,
            C'.disc.extMap z = C'.disc.framing p → handleToEuc4 p = z) := by
  classical
  let r_mc : ℝ := (r_clean + r_thin) / 2
  have hmc_gt : r_clean < r_mc := by dsimp only [r_mc]; linarith
  have hmc_lt : r_mc < r_thin := by dsimp only [r_mc]; linarith
  have hcl_mc : IsClosed {x : Euc2 | r_mc ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  let K₁ : Set Euc4 :=
    euc2ProdToEuc4 '' ((A ×ˢ {(0 : Euc2)}) ∪ ((A ∩ {x : Euc2 | r_mc ≤ ‖x‖}) ×ˢ ClosedD2))
  have hK₁_cpt : IsCompact K₁ :=
    ((hA_cpt.prod isCompact_singleton).union
      ((hA_cpt.inter_right hcl_mc).prod (isCompact_closedBall _ _))).image
      euc2ProdToEuc4CLM.continuous
  have hK₁_sub_H : K₁ ⊆ handleToEuc4 '' Set.univ := by
    rintro _ ⟨⟨u, w⟩, hmem, rfl⟩
    rcases hmem with ⟨hu, rfl⟩ | ⟨⟨hu, _⟩, hw⟩
    · exact ⟨(⟨u, hA_sub hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
    · exact ⟨(⟨u, hA_sub hu⟩, ⟨w, hw⟩), trivial, rfl⟩
  have hK₁_inj : Set.InjOn C.disc.extMap K₁ := by
    rintro _ ⟨⟨u₁, w₁⟩, h1, rfl⟩ _ ⟨⟨u₂, w₂⟩, h2, rfl⟩ hEq
    rcases h1 with ⟨hu₁, hw₁⟩ | ⟨⟨hu₁, hrm₁⟩, hw₁⟩
    · dsimp only at hu₁ hw₁; rw [Set.mem_singleton_iff] at hw₁; subst hw₁
      rcases h2 with ⟨hu₂, hw₂⟩ | ⟨⟨hu₂, hrm₂⟩, hw₂⟩
      · dsimp only at hu₂ hw₂; rw [Set.mem_singleton_iff] at hw₂; subst hw₂
        by_cases hne : u₁ = u₂
        · rw [hne]
        · exact False.elim (hA_noself u₁ hu₁ u₂ (hA_sub hu₂) hne hEq)
      · dsimp only at hu₂ hrm₂ hw₂
        obtain ⟨hu, hw⟩ := directSeal_cleanCollar_disj_pt C hmc_gt hCol_inj hCol_disj
          (hA_sub hu₁) (hA_sub hu₂) hw₂ hrm₂ hEq
        rw [hu, hw]
    · dsimp only at hu₁ hrm₁ hw₁
      rcases h2 with ⟨hu₂, hw₂⟩ | ⟨⟨hu₂, hrm₂⟩, hw₂⟩
      · dsimp only at hu₂ hw₂; rw [Set.mem_singleton_iff] at hw₂; subst hw₂
        obtain ⟨hu, hw⟩ := directSeal_cleanCollar_disj_pt C hmc_gt hCol_inj hCol_disj
          (hA_sub hu₂) (hA_sub hu₁) hw₁ hrm₁ hEq.symm
        rw [hu, hw]
      · dsimp only at hu₂ hrm₂ hw₂
        let p₁ : StandardHandle := (⟨u₁, hA_sub hu₁⟩, ⟨w₁, hw₁⟩)
        let p₂ : StandardHandle := (⟨u₂, hA_sub hu₂⟩, ⟨w₂, hw₂⟩)
        have hfEq : C.disc.framing p₁ = C.disc.framing p₂ := by
          rw [← C.disc.extMap_eq p₁, ← C.disc.extMap_eq p₂]; exact hEq
        have hpeq := hCol_inj
          (show r_clean ≤ ‖(p₁.1 : Euc2)‖ by change r_clean ≤ ‖u₁‖; exact le_trans hmc_gt.le hrm₁)
          (show r_clean ≤ ‖(p₂.1 : Euc2)‖ by change r_clean ≤ ‖u₂‖; exact le_trans hmc_gt.le hrm₂) hfEq
        exact congrArg handleToEuc4 hpeq
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
  obtain ⟨W₀, inv₀, hW0_open, hK₁_W0, -, -, hFW0_open, hinv0_cd, hleft0, hright0⟩ :=
    exists_open_diffeo_of_compact_injOn hUbij_open hK₁_cpt (hK₁_sub_H.trans hUbij_sub)
      C.disc.contMDiff_extMap.contMDiffOn hUbij hK₁_inj
  obtain ⟨η_W, hηW_pos, hηW_sub⟩ := hK₁_cpt.exists_thickening_subset_open hW0_open hK₁_W0
  let δ_big : ℝ := min (η_W / 2) (r_thin - r_mc)
  have hδbig_pos : 0 < δ_big := lt_min (by positivity) (by linarith)
  let U_big : Set Euc2 := Metric.thickening δ_big A
  have hUbig_open : IsOpen U_big := Metric.isOpen_thickening
  have hA_Ubig : A ⊆ U_big := Metric.self_subset_thickening hδbig_pos A
  let K_out : Set Euc2 := ClosedD2 \ U_big
  have hKout_cpt : IsCompact K_out := (isCompact_closedBall _ _).diff hUbig_open
  let K₂ : Set Euc4 :=
    euc2ProdToEuc4 '' ((K_out ×ˢ {(0 : Euc2)}) ∪ ((K_out ∩ {x : Euc2 | r_mc ≤ ‖x‖}) ×ˢ ClosedD2))
  have hK₂_cpt : IsCompact K₂ :=
    ((hKout_cpt.prod isCompact_singleton).union
      ((hKout_cpt.inter_right hcl_mc).prod (isCompact_closedBall _ _))).image
      euc2ProdToEuc4CLM.continuous
  have hK₁_K₂_disj : Disjoint (C.disc.extMap '' K₁) (C.disc.extMap '' K₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨u₁, w₁⟩, h1, rfl⟩, rfl⟩ ⟨_, ⟨⟨u₂, w₂⟩, h2, rfl⟩, hEq⟩
    have hne : u₁ ≠ u₂ := by
      intro h; subst h
      have hu₁A : u₁ ∈ A := by rcases h1 with ⟨ha, _⟩ | ⟨⟨ha, _⟩, _⟩ <;> exact ha
      have hu₁not : u₁ ∉ U_big := by rcases h2 with ⟨hb, _⟩ | ⟨⟨hb, _⟩, _⟩ <;> exact hb.2
      exact hu₁not (hA_Ubig hu₁A)
    rcases h1 with ⟨hu₁, hw₁⟩ | ⟨⟨hu₁, hrm₁⟩, hw₁⟩
    · dsimp only at hu₁ hw₁; rw [Set.mem_singleton_iff] at hw₁; subst hw₁
      rcases h2 with ⟨hu₂, hw₂⟩ | ⟨⟨hu₂, hrm₂⟩, hw₂⟩
      · dsimp only at hu₂ hw₂; rw [Set.mem_singleton_iff] at hw₂; subst hw₂
        exact hA_noself u₁ hu₁ u₂ hu₂.1 hne hEq.symm
      · dsimp only at hu₂ hrm₂ hw₂
        exact hne (directSeal_cleanCollar_disj_pt C hmc_gt hCol_inj hCol_disj
          (hA_sub hu₁) hu₂.1 hw₂ hrm₂ hEq.symm).1
    · dsimp only at hu₁ hrm₁ hw₁
      rcases h2 with ⟨hu₂, hw₂⟩ | ⟨⟨hu₂, hrm₂⟩, hw₂⟩
      · dsimp only at hu₂ hw₂; rw [Set.mem_singleton_iff] at hw₂; subst hw₂
        exact hne (directSeal_cleanCollar_disj_pt C hmc_gt hCol_inj hCol_disj
          hu₂.1 (hA_sub hu₁) hw₁ hrm₁ hEq).1.symm
      · dsimp only at hu₂ hrm₂ hw₂
        let p₁ : StandardHandle := (⟨u₁, hA_sub hu₁⟩, ⟨w₁, hw₁⟩)
        let p₂ : StandardHandle := (⟨u₂, hu₂.1⟩, ⟨w₂, hw₂⟩)
        have hfEq : C.disc.framing p₁ = C.disc.framing p₂ := by
          rw [← C.disc.extMap_eq p₁, ← C.disc.extMap_eq p₂]; exact hEq.symm
        have hpeq := hCol_inj
          (show r_clean ≤ ‖(p₁.1 : Euc2)‖ by change r_clean ≤ ‖u₁‖; exact le_trans hmc_gt.le hrm₁)
          (show r_clean ≤ ‖(p₂.1 : Euc2)‖ by change r_clean ≤ ‖u₂‖; exact le_trans hmc_gt.le hrm₂) hfEq
        exact hne (congrArg (fun p : StandardHandle => (p.1 : Euc2)) hpeq)
  obtain ⟨O₁, O₂, hO₁_open, hO₂_open, hK₁_O₁, hK₂_O₂, hO_disj⟩ :=
    directSeal_compact_separated_open
      (hK₁_cpt.image C.disc.contMDiff_extMap.continuous)
      (hK₂_cpt.image C.disc.contMDiff_extMap.continuous) hK₁_K₂_disj
  obtain ⟨η₁, hη₁_pos, hη₁_sub⟩ := hK₁_cpt.exists_thickening_subset_open
    (hO₁_open.preimage C.disc.contMDiff_extMap.continuous) (image_subset_iff.mp hK₁_O₁)
  obtain ⟨η₂, hη₂_pos, hη₂_sub⟩ := hK₂_cpt.exists_thickening_subset_open
    (hO₂_open.preimage C.disc.contMDiff_extMap.continuous) (image_subset_iff.mp hK₂_O₂)
  let δ_arc : ℝ := min δ_big (η₁ / 2)
  have hδarc_pos : 0 < δ_arc := lt_min hδbig_pos (by positivity)
  let ρ_max : ℝ := min 1 (min (η_W / 2) (min (η₁ / 2) (η₂ / 2)))
  have hρmax_pos : 0 < ρ_max := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hρmax_le1 : ρ_max ≤ 1 := min_le_left _ _
  let U_arc : Set Euc2 := Metric.thickening δ_arc A
  refine ⟨ρ_max, U_arc, hρmax_pos, hρmax_le1, Metric.isOpen_thickening,
    Metric.self_subset_thickening hδarc_pos A, ?_⟩
  intro ρ hρ0 hρ_le hρ1
  have hrthin0 : 0 < r_thin := hr0.trans hrc_lt
  let T : Euc4 → Euc4 := thinNormalMap4D ρ r_thin
  let Tinv : Euc4 → Euc4 := thinNormalInv4D ρ r_thin
  have hT_cd : ContDiff ℝ ∞ T := contDiff_thinNormalMap4D hrthin0 hr1
  have hTinv_cd : ContDiff ℝ ∞ Tinv := contDiff_thinNormalInv4D hρ0 hρ1 hrthin0 hr1
  let W_tube : Set Euc4 := T ⁻¹' W₀
  let inv_tube : M → Euc4 := Tinv ∘ inv₀
  have hImg_eq : (C.thinNormal hρ0 hρ1 hrthin0 hr1).disc.extMap '' W_tube = C.disc.extMap '' W₀ := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨T z, hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨Tinv w, ?_, ?_⟩
      · change thinNormalMap4D ρ r_thin (thinNormalInv4D ρ r_thin w) ∈ W₀
        rwa [thinNormalMap4D_rightInv hρ0 hρ1]
      · change C.disc.extMap (thinNormalMap4D ρ r_thin (thinNormalInv4D ρ r_thin w)) = C.disc.extMap w
        rw [thinNormalMap4D_rightInv hρ0 hρ1]
  refine ⟨W_tube, inv_tube, hW0_open.preimage hT_cd.continuous, hImg_eq ▸ hFW0_open,
    hTinv_cd.contMDiff.comp_contMDiffOn (hImg_eq ▸ hinv0_cd), ?_, ?_, ?_, ?_⟩
  · intro z hz
    change thinNormalInv4D ρ r_thin (inv₀ (C.disc.extMap (thinNormalMap4D ρ r_thin z))) = z
    rw [hleft0 _ hz, thinNormalMap4D_leftInv hρ0 hρ1]
  · intro y hy
    rw [hImg_eq] at hy
    change C.disc.extMap (thinNormalMap4D ρ r_thin (thinNormalInv4D ρ r_thin (inv₀ y))) = y
    rw [thinNormalMap4D_rightInv hρ0 hρ1, hright0 _ hy]
  · intro u hu _ w hw
    have hu_big : u ∈ U_big := Metric.thickening_mono (min_le_left _ _) A hu
    refine hηW_sub (directSeal_thinNormalMap_mem_thickening hmc_lt hr1 hρ0 hρ1
      (min_le_right _ _) ?_ hu_big hw)
    have h1 : δ_big ≤ η_W / 2 := min_le_left _ _
    have h2 : ρ ≤ η_W / 2 := hρ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  · intro z hz hu_arc hu1 hw1 p hEq
    have hz_eq : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) :=
      (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    by_cases hp_big : (p.1 : Euc2) ∈ U_big
    · have hp_W : handleToEuc4 p ∈ W_tube := by
        refine hηW_sub (directSeal_thinNormalMap_mem_thickening hmc_lt hr1 hρ0 hρ1
          (min_le_right _ _) ?_ hp_big (mem_closedBall_zero_iff.mp p.2.2))
        have h1 : δ_big ≤ η_W / 2 := min_le_left _ _
        have h2 : ρ ≤ η_W / 2 := hρ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      have h1 : T (handleToEuc4 p) = T z := by
        have hf : C.disc.extMap (T (handleToEuc4 p)) = C.disc.extMap (T z) := by
          rw [← (C.thinNormal hρ0 hρ1 hrthin0 hr1).disc.extMap_eq p] at hEq; exact hEq.symm
        have := congrArg inv₀ hf
        rwa [hleft0 _ hp_W, hleft0 _ hz] at this
      have := congrArg (thinNormalInv4D ρ r_thin) h1
      dsimp only [T] at this
      rwa [thinNormalMap4D_leftInv hρ0 hρ1, thinNormalMap4D_leftInv hρ0 hρ1] at this
    · have hp_out : (p.1 : Euc2) ∈ K_out := ⟨p.1.2, hp_big⟩
      have hz_O₁ : C.disc.extMap (T z) ∈ O₁ := by
        refine hη₁_sub ?_
        rw [hz_eq]
        refine directSeal_thinNormalMap_mem_thickening hmc_lt hr1 hρ0 hρ1
          ((min_le_left _ _).trans (min_le_right _ _)) ?_ hu_arc hw1
        have h1 : δ_arc ≤ η₁ / 2 := min_le_right _ _
        have h2 : ρ ≤ η₁ / 2 := hρ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        linarith
      have hp_O₂ : C.disc.extMap (T (handleToEuc4 p)) ∈ O₂ := by
        refine hη₂_sub ?_
        refine directSeal_thinNormalMap_mem_thickening hmc_lt hr1 hρ0 hρ1
          (le_trans (min_le_left _ _) (le_of_eq rfl) : min (r_thin - r_mc) (η₂ / 2) ≤ r_thin - r_mc) ?_
          (Metric.self_subset_thickening (lt_min (by linarith) (by positivity)) K_out hp_out)
          (mem_closedBall_zero_iff.mp p.2.2)
        have h1 : min (r_thin - r_mc) (η₂ / 2) ≤ η₂ / 2 := min_le_right _ _
        have h2 : ρ ≤ η₂ / 2 := hρ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        linarith
      have hf : C.disc.extMap (T z) = C.disc.extMap (T (handleToEuc4 p)) := by
        rwa [← (C.thinNormal hρ0 hρ1 hrthin0 hr1).disc.extMap_eq p] at hEq
      exact False.elim (Set.disjoint_left.mp hO_disj hz_O₁ (hf ▸ hp_O₂))

/-- **Fixed-`r_thin` Tube Avoidance of a Closed Set (`directSeal_thinNormal_disjoint_closed`)**. -/
theorem directSeal_thinNormal_disjoint_closed
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {r_clean r_thin : ℝ} (hr0 : 0 < r_clean) (hrc_lt : r_clean < r_thin) (hr1 : r_thin < 1)
    {A : Set Euc2} (hA_cpt : IsCompact A)
    {Z : Set M} (hZ_closed : IsClosed Z)
    (hA_core : ∀ u ∈ A, C.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ Z)
    (hA_col : ∀ u ∈ A, r_clean ≤ ‖u‖ → ∀ w ∈ ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u, w)) ∉ Z) :
    ∃ (ρ_max : ℝ) (U_arc : Set Euc2),
      0 < ρ_max ∧ ρ_max ≤ 1 ∧ IsOpen U_arc ∧ A ⊆ U_arc ∧
      ∀ {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_le : ρ ≤ ρ_max) (hρ1 : ρ ≤ 1),
        ∀ u ∈ U_arc, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
          (C.thinNormal hρ0 hρ1 (hr0.trans hrc_lt) hr1).disc.extMap (euc2ProdToEuc4 (u, w)) ∉ Z := by
  let r_mc : ℝ := (r_clean + r_thin) / 2
  have hmc_gt : r_clean < r_mc := by dsimp only [r_mc]; linarith
  have hmc_lt : r_mc < r_thin := by dsimp only [r_mc]; linarith
  let K₁ : Set Euc4 :=
    euc2ProdToEuc4 '' ((A ×ˢ {(0 : Euc2)}) ∪
      ((A ∩ {x : Euc2 | r_mc ≤ ‖x‖}) ×ˢ ClosedD2))
  have hK₁_cpt : IsCompact K₁ :=
    ((hA_cpt.prod isCompact_singleton).union
      ((hA_cpt.inter_right (isClosed_le continuous_const continuous_norm)).prod
        (isCompact_closedBall _ _))).image euc2ProdToEuc4CLM.continuous
  have hK₁_sub : K₁ ⊆ C.disc.extMap ⁻¹' Zᶜ := by
    rintro _ ⟨⟨u, w⟩, hmem, rfl⟩
    rcases hmem with ⟨hu, hw⟩ | ⟨⟨hu, hrm⟩, hw⟩
    · dsimp only at hu hw; rw [Set.mem_singleton_iff] at hw; subst hw; exact hA_core u hu
    · dsimp only at hu hrm hw; exact hA_col u hu (le_trans hmc_gt.le hrm) w hw
  obtain ⟨η, hη0, hη_sub⟩ := hK₁_cpt.exists_thickening_subset_open
    (hZ_closed.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hK₁_sub
  let δ_u : ℝ := min (η / 2) (r_thin - r_mc)
  let ρ_max : ℝ := min 1 (η / 2)
  refine ⟨ρ_max, Metric.thickening δ_u A, lt_min one_pos (by positivity), min_le_left _ _,
    Metric.isOpen_thickening, Metric.self_subset_thickening (lt_min (by positivity) (by linarith)) A, ?_⟩
  intro ρ hρ0 hρ_le hρ1 u hu _ w hw
  refine hη_sub (directSeal_thinNormalMap_mem_thickening hmc_lt hr1 hρ0 hρ1
    (min_le_right _ _) ?_ hu hw)
  have h1 : δ_u ≤ η / 2 := min_le_left _ _
  have h2 : ρ ≤ η / 2 := hρ_le.trans (min_le_right _ _)
  linarith

/-- **Fixed-`r_thin` Mutual Tube Avoidance Between Two Clean-Collar Caps (`directSeal_thinNormal_disjoint_cap`)**. -/
theorem directSeal_thinNormal_disjoint_cap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    {rc₁ rt₁ rc₂ rt₂ : ℝ} (hrc₁ : 0 < rc₁) (hlt₁ : rc₁ < rt₁) (hrt₁ : rt₁ < 1)
    (hrc₂ : 0 < rc₂) (hlt₂ : rc₂ < rt₂) (hrt₂ : rt₂ < 1)
    {A : Set Euc2} (hA_cpt : IsCompact A)
    (h_cc : ∀ u ∈ A, ∀ y ∈ ClosedD2, C₁.disc.extMap (euc2ProdToEuc4 (u, 0)) ≠ C₂.disc.extMap (euc2ProdToEuc4 (y, 0)))
    (h_c_col : ∀ u ∈ A, ∀ y ∈ ClosedD2, rc₂ ≤ ‖y‖ → ∀ w₂ ∈ ClosedD2,
      C₁.disc.extMap (euc2ProdToEuc4 (u, 0)) ≠ C₂.disc.extMap (euc2ProdToEuc4 (y, w₂)))
    (h_col_c : ∀ u ∈ A, rc₁ ≤ ‖u‖ → ∀ w₁ ∈ ClosedD2, ∀ y ∈ ClosedD2,
      C₁.disc.extMap (euc2ProdToEuc4 (u, w₁)) ≠ C₂.disc.extMap (euc2ProdToEuc4 (y, 0)))
    (h_col_col : ∀ u ∈ A, rc₁ ≤ ‖u‖ → ∀ w₁ ∈ ClosedD2, ∀ y ∈ ClosedD2, rc₂ ≤ ‖y‖ → ∀ w₂ ∈ ClosedD2,
      C₁.disc.extMap (euc2ProdToEuc4 (u, w₁)) ≠ C₂.disc.extMap (euc2ProdToEuc4 (y, w₂))) :
    ∃ (ρ_max : ℝ) (U_arc : Set Euc2),
      0 < ρ_max ∧ ρ_max ≤ 1 ∧ IsOpen U_arc ∧ A ⊆ U_arc ∧
      ∀ {ρ₁ ρ₂ : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁le : ρ₁ ≤ ρ_max) (hρ₁1 : ρ₁ ≤ 1)
        (hρ₂0 : 0 < ρ₂) (hρ₂le : ρ₂ ≤ ρ_max) (hρ₂1 : ρ₂ ≤ 1),
        ∀ u ∈ U_arc, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
          (C₁.thinNormal hρ₁0 hρ₁1 (hrc₁.trans hlt₁) hrt₁).disc.extMap (euc2ProdToEuc4 (u, w)) ∉
            Set.range (C₂.thinNormal hρ₂0 hρ₂1 (hrc₂.trans hlt₂) hrt₂).disc.framing := by
  let rm₁ : ℝ := (rc₁ + rt₁) / 2
  let rm₂ : ℝ := (rc₂ + rt₂) / 2
  have hm₁_lt : rm₁ < rt₁ := by dsimp only [rm₁]; linarith
  have hm₂_lt : rm₂ < rt₂ := by dsimp only [rm₂]; linarith
  let Kset₁ : Set Euc4 := euc2ProdToEuc4 '' ((A ×ˢ {(0 : Euc2)}) ∪
    ((A ∩ {x : Euc2 | rm₁ ≤ ‖x‖}) ×ˢ ClosedD2))
  let Kset₂ : Set Euc4 := euc2ProdToEuc4 '' ((ClosedD2 ×ˢ {(0 : Euc2)}) ∪
    ((ClosedD2 ∩ {x : Euc2 | rm₂ ≤ ‖x‖}) ×ˢ ClosedD2))
  have hK₁_cpt : IsCompact Kset₁ :=
    ((hA_cpt.prod isCompact_singleton).union
      ((hA_cpt.inter_right (isClosed_le continuous_const continuous_norm)).prod
        (isCompact_closedBall _ _))).image euc2ProdToEuc4CLM.continuous
  have hK₂_cpt : IsCompact Kset₂ :=
    (((isCompact_closedBall _ _).prod isCompact_singleton).union
      (((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)).prod
        (isCompact_closedBall _ _))).image euc2ProdToEuc4CLM.continuous
  have hdisj : Disjoint (C₁.disc.extMap '' Kset₁) (C₂.disc.extMap '' Kset₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨u, w₁⟩, h1, rfl⟩, rfl⟩ ⟨_, ⟨⟨y, w₂⟩, h2, rfl⟩, hEq⟩
    rcases h1 with ⟨hu, hw₁⟩ | ⟨⟨hu, hru⟩, hw₁⟩ <;> rcases h2 with ⟨hy, hw₂⟩ | ⟨⟨hy, hry⟩, hw₂⟩
    · dsimp only at hu hw₁ hy hw₂; rw [Set.mem_singleton_iff] at hw₁ hw₂; subst hw₁ hw₂
      exact h_cc u hu y hy hEq.symm
    · dsimp only at hu hw₁ hy hry hw₂; rw [Set.mem_singleton_iff] at hw₁; subst hw₁
      have hry' : rm₂ ≤ ‖y‖ := hry
      exact h_c_col u hu y hy (by dsimp only [rm₂] at hry'; linarith) w₂ hw₂ hEq.symm
    · dsimp only at hu hru hw₁ hy hw₂; rw [Set.mem_singleton_iff] at hw₂; subst hw₂
      have hru' : rm₁ ≤ ‖u‖ := hru
      exact h_col_c u hu (by dsimp only [rm₁] at hru'; linarith) w₁ hw₁ y hy hEq.symm
    · dsimp only at hu hru hw₁ hy hry hw₂
      have hru' : rm₁ ≤ ‖u‖ := hru
      have hry' : rm₂ ≤ ‖y‖ := hry
      exact h_col_col u hu (by dsimp only [rm₁] at hru'; linarith) w₁ hw₁ y hy
        (by dsimp only [rm₂] at hry'; linarith) w₂ hw₂ hEq.symm
  obtain ⟨O₁, O₂, hO₁_open, hO₂_open, hKO₁, hKO₂, hO_disj⟩ :=
    directSeal_compact_separated_open
      (hK₁_cpt.image C₁.disc.contMDiff_extMap.continuous)
      (hK₂_cpt.image C₂.disc.contMDiff_extMap.continuous) hdisj
  obtain ⟨η₁, hη₁0, hη₁_sub⟩ := hK₁_cpt.exists_thickening_subset_open
    (hO₁_open.preimage C₁.disc.contMDiff_extMap.continuous) (image_subset_iff.mp hKO₁)
  obtain ⟨η₂, hη₂0, hη₂_sub⟩ := hK₂_cpt.exists_thickening_subset_open
    (hO₂_open.preimage C₂.disc.contMDiff_extMap.continuous) (image_subset_iff.mp hKO₂)
  let δ_u : ℝ := min (η₁ / 2) (rt₁ - rm₁)
  let ρ_max : ℝ := min 1 (min (η₁ / 2) (η₂ / 2))
  refine ⟨ρ_max, Metric.thickening δ_u A, lt_min one_pos (lt_min (by positivity) (by positivity)),
    min_le_left _ _, Metric.isOpen_thickening,
    Metric.self_subset_thickening (lt_min (by positivity) (by linarith)) A, ?_⟩
  intro ρ₁ ρ₂ hρ₁0 hρ₁le hρ₁1 hρ₂0 hρ₂le hρ₂1 u hu _ w hw ⟨p, hpEq⟩
  have hmem₁ : (C₁.thinNormal hρ₁0 hρ₁1 (hrc₁.trans hlt₁) hrt₁).disc.extMap (euc2ProdToEuc4 (u, w)) ∈ O₁ := by
    refine hη₁_sub (directSeal_thinNormalMap_mem_thickening hm₁_lt hrt₁ hρ₁0 hρ₁1 (min_le_right _ _) ?_ hu hw)
    have h1 : δ_u ≤ η₁ / 2 := min_le_left _ _
    have h2 : ρ₁ ≤ η₁ / 2 := hρ₁le.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hmem₂ : (C₂.thinNormal hρ₂0 hρ₂1 (hrc₂.trans hlt₂) hrt₂).disc.framing p ∈ O₂ := by
    rw [← (C₂.thinNormal hρ₂0 hρ₂1 (hrc₂.trans hlt₂) hrt₂).disc.extMap_eq p]
    refine hη₂_sub (directSeal_thinNormalMap_mem_thickening hm₂_lt hrt₂ hρ₂0 hρ₂1
      (min_le_left (rt₂ - rm₂) (η₂ / 2)) ?_
      (Metric.self_subset_thickening (lt_min (by linarith) (by positivity)) ClosedD2 p.1.2)
      (mem_closedBall_zero_iff.mp p.2.2))
    have h1 : min (rt₂ - rm₂) (η₂ / 2) ≤ η₂ / 2 := min_le_right _ _
    have h2 : ρ₂ ≤ η₂ / 2 := hρ₂le.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  exact Set.disjoint_left.mp hO_disj hmem₁ (hpEq ▸ hmem₂)

end CleanCollarTubes

/-! ## Part 2 — Per-Ball Local Thinning & Diffeomorphism Gluing -/

section BallGluing

/-- **Local Disjoint-Ball Push-Off Gluing (`directSeal_glue_pushOff_balls`)**:
Given `D : SmoothCap4D b`, pairwise-disjoint interior balls `ball (c i) (r i) ⊆ OpenD2`, and per-ball
global `SmoothDiffeo4D M` maps `Φ i` such that for each `i`:
- on the closed outer annulus `r i / 2 ≤ ‖u - c i‖ ≤ r i`, `D.core u` avoids a closed set `S_supp i`
  outside which `Φ i = id`,
- on the closed ball `‖u - c i‖ ≤ r i`, `Φ i (D.core u)` avoids a closed target `Δ_all` AND lies in
  an open safe room `V_safe i` (disjoint from `K ∪ Set.range b.map`),
thins `D` locally inside `⋃ i, ball (c i) (2 * r i)` (or directly on `ball (c i) (2 * r i)` with
`2 * r i` disjoint) and applies `SmoothCap4D.replaceOnDisjointBalls` to produce `D' : SmoothCap4D b`
equal to `D` outside `⋃ i, ball (c i) (2 * r i)` (in fact, mapping EVERY modified handle point
into `V_safe i ∪ D(ball (c i) (2*r i))`) and strictly avoiding `Δ_all` on `⋃ i, ball (c i) (r i) × D²`! -/
theorem directSeal_glue_pushOff_balls
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r i) (hc_in : ∀ i, ‖c i‖ + 2 * r i < 1)
    (hc_disj : Pairwise fun i j => 2 * r i + 2 * r j < ‖c i - c j‖)
    (Φ : Fin m → SmoothDiffeo4D M)
    (S_supp : Fin m → Set M) (hS_closed : ∀ i, IsClosed (S_supp i))
    (hΦ_fix : ∀ i (y : M), y ∉ S_supp i → Φ i y = y)
    (hCore_ann : ∀ i (u : Euc2), r i / 2 ≤ ‖u - c i‖ → ‖u - c i‖ ≤ 3 * r i / 2 →
      D.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ S_supp i)
    (Δ_all : Set M) (hΔ_closed : IsClosed Δ_all)
    (hCore_push_Δ : ∀ i (u : Euc2), ‖u - c i‖ ≤ r i →
      Φ i (D.disc.extMap (euc2ProdToEuc4 (u, 0))) ∉ Δ_all)
    (V_safe : Fin m → Set M) (hVs_open : ∀ i, IsOpen (V_safe i))
    (hVs_K : ∀ i, Disjoint (V_safe i) K)
    (hVs_bdy : ∀ i, Disjoint (V_safe i) (Set.range b.map))
    (hCore_push_V : ∀ i (u : Euc2), ‖u - c i‖ ≤ r i →
      Φ i (D.disc.extMap (euc2ProdToEuc4 (u, 0))) ∈ V_safe i) :
    ∃ D' : SmoothCap4D b,
      (∀ p : StandardHandle, (∀ i : Fin m, 2 * r i ≤ ‖(p.1 : Euc2) - c i‖) →
        D'.disc.framing p = D.disc.framing p) ∧
      (∀ p : StandardHandle, D'.disc.framing p ≠ D.disc.framing p →
        ∃ i : Fin m, ‖(p.1 : Euc2) - c i‖ < 2 * r i ∧
          (D'.disc.framing p ∈ V_safe i ∨
            D'.disc.framing p ∈ D.disc.framing '' {q : StandardHandle | ‖(q.1 : Euc2) - c i‖ < 2 * r i})) ∧
      (∀ i (p : StandardHandle), ‖(p.1 : Euc2) - c i‖ < r i →
        D'.disc.framing p ∉ Δ_all ∧ D'.disc.framing p ∈ V_safe i) ∧
      (∀ u : ClosedD2, (∀ i : Fin m, r i ≤ ‖(u : Euc2) - c i‖) →
        D'.disc.core u = D.disc.core u) := by
  classical
  -- Obtain uniform `ρ_thin ∈ (0, 1]` and `δ_ann > 0` for all `i : Fin m`.
  have hEach : ∀ i : Fin m, ∃ (ρ_i δ_i : ℝ), 0 < ρ_i ∧ ρ_i ≤ 1 ∧ 0 < δ_i ∧ δ_i ≤ r i / 2 ∧
      (∀ (u w : Euc2), r i / 2 ≤ ‖u - c i‖ → ‖u - c i‖ ≤ r i + δ_i → ‖w‖ ≤ 1 + δ_i →
        D.disc.extMap (euc2ProdToEuc4 (u, ρ_i • w)) ∉ S_supp i) ∧
      (∀ (u w : Euc2), ‖u - c i‖ ≤ r i → ‖w‖ ≤ 1 →
        Φ i (D.disc.extMap (euc2ProdToEuc4 (u, ρ_i • w))) ∉ Δ_all ∧
        Φ i (D.disc.extMap (euc2ProdToEuc4 (u, ρ_i • w))) ∈ V_safe i) := fun i => by
    let Ann : Set Euc2 := {u : Euc2 | r i / 2 ≤ ‖u - c i‖ ∧ ‖u - c i‖ ≤ 3 * r i / 2}
    have hAnn_cpt : IsCompact Ann :=
      (isCompact_closedBall (c i) (3 * r i / 2)).of_isClosed_subset
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
        (fun u hu => by rw [mem_closedBall, dist_eq_norm]; exact hu.2)
    let K_ann : Set Euc4 := euc2ProdToEuc4 '' (Ann ×ˢ {(0 : Euc2)})
    have hKann_cpt : IsCompact K_ann := (hAnn_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
    obtain ⟨η₁, hη₁0, hη₁⟩ := hKann_cpt.exists_thickening_subset_open
      ((hS_closed i).isOpen_compl.preimage D.disc.contMDiff_extMap.continuous)
      (by rintro _ ⟨⟨u, w⟩, ⟨hu, rfl⟩, rfl⟩; exact hCore_ann i u hu.1 hu.2)
    let Ball : Set Euc2 := Metric.closedBall (c i) (r i)
    let K_ball : Set Euc4 := euc2ProdToEuc4 '' (Ball ×ˢ {(0 : Euc2)})
    have hKball_cpt : IsCompact K_ball :=
      ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
    let O_safe : Set M := Δ_allᶜ ∩ V_safe i
    have hOsafe_open : IsOpen O_safe := hΔ_closed.isOpen_compl.inter (hVs_open i)
    obtain ⟨η₂, hη₂0, hη₂⟩ := hKball_cpt.exists_thickening_subset_open
      (hOsafe_open.preimage ((Φ i).continuous.comp D.disc.contMDiff_extMap.continuous))
      (by rintro _ ⟨⟨u, w⟩, ⟨hu, rfl⟩, rfl⟩
          rw [mem_closedBall, dist_eq_norm] at hu
          exact ⟨hCore_push_Δ i u hu, hCore_push_V i u hu⟩)
    let δ_i : ℝ := min (r i / 2) (1 / 2)
    let ρ_i : ℝ := min 1 (min (η₁ / 4) (η₂ / 2))
    refine ⟨ρ_i, δ_i, lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _,
      lt_min (by linarith [hr0 i]) (by norm_num), min_le_left _ _, ?_, ?_⟩
    · intro u w hu1 hu2 hw
      refine hη₁ (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0),
        ⟨(u, 0), ⟨⟨hu1, by linarith [min_le_left (r i / 2) (1 / 2)]⟩, rfl⟩, rfl⟩, ?_⟩)
      have hd := directSeal_dist_euc2Prod_le u u (ρ_i • w) 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (lt_min one_pos (lt_min (by positivity) (by positivity)))] at hd
      have hρle : ρ_i ≤ η₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hwle : ‖w‖ ≤ 3 / 2 := by linarith [min_le_right (r i / 2) (1 / 2)]
      nlinarith [norm_nonneg w]
    · intro u w hu hw
      refine hη₂ (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0),
        ⟨(u, 0), ⟨by rwa [mem_closedBall, dist_eq_norm], rfl⟩, rfl⟩, ?_⟩)
      have hd := directSeal_dist_euc2Prod_le u u (ρ_i • w) 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (lt_min one_pos (lt_min (by positivity) (by positivity)))] at hd
      have hρle : ρ_i ≤ η₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith [norm_nonneg w]
  by_cases hm : m = 0
  · subst hm
    exact ⟨D, fun _ _ => rfl, fun p hp => (hp rfl).elim, fun i => Fin.elim0 i, fun _ _ => rfl⟩
  have hne_fin : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  let _ : Nonempty (Fin m) := hne_fin
  choose ρ_f δ_f hρf0 hρf1 hδf0 hδf_le hAnn_f hBall_f using hEach
  let ρ : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ_f
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_f
  have hρ0 : 0 < ρ := (Finset.lt_inf'_iff _).mpr fun i _ => hρf0 i
  have hρ_le : ∀ i, ρ ≤ ρ_f i := fun i => Finset.inf'_le ρ_f (Finset.mem_univ i)
  have hρ1 : ρ ≤ 1 := (hρ_le (Classical.arbitrary _)).trans (hρf1 _)
  have hδ0 : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ => hδf0 i
  have hδ_le : ∀ i, δ ≤ δ_f i := fun i => Finset.inf'_le δ_f (Finset.mem_univ i)
  -- Thin `D` on the larger balls `ball (c i) (2 * r i)` so that `D_th.extMap z = D.extMap (scaleV4D ρ z)`
  -- holds on `closedBall (c i) (r i)` — wait, we also need `r i < ‖u - c i‖ < r i + δ`!
  -- Actually `v2AsmBallThinMap4D c (2 * r) ρ` scales by `s(u) ∈ [ρ, 1]`, wait on `r i < ‖u - c i‖ < r i + δ`
  -- we use `r_big i := 2 * r i` only if `r i + δ ≤ r_big i / 2`, so thin with `r_big i := 2 * r i` and
  -- replace on `r_rep i := r i`? Wait `r i / 2 < ‖u - c i‖ < r i + δ` exceeds `r i`!
  -- Simply observe: on `r i ≤ ‖u - c i‖ ≤ r i + δ`, we can require `δ < r i / 4` and thin on `ball (c i) (2 * r i)`
  -- Wait: if we shrink `r_big`? `r i + δ ≤ 2 * r i / 2` needs `r i` smaller, so simply use `scaleV4D` directly:
  -- on `ball (c i) (2 * r i)`, wait `v2AsmBallBump2D c (2 * r) u = 1` for `‖u - c‖ ≤ r`!
  -- Wait for `r < ‖u - c‖ < r + δ`, `v2AsmMultiBallScale c (2*r) ρ u` is continuous and equals `ρ` at `r`,
  -- so for small `δ_s > 0`, `s(u) ≤ ρ_f i` for `‖u - c i‖ ≤ r i + δ_s`!
  have hδs : ∀ i : Fin m, ∃ δ_s > 0, δ_s ≤ δ ∧
      ∀ u : Euc2, ‖u - c i‖ ≤ r i + δ_s →
        v2AsmMultiBallScale c (fun j => 2 * r j) (ρ / 2) u ≤ ρ_f i := fun i => by
    have hcont : Continuous (v2AsmMultiBallScale c (fun j => 2 * r j) (ρ / 2)) :=
      (contDiff_v2AsmMultiBallScale _ _ _).continuous
    let O_sc : Set Euc2 := {u | v2AsmMultiBallScale c (fun j => 2 * r j) (ρ / 2) u < ρ_f i}
    have hOsc_open : IsOpen O_sc := isOpen_lt hcont continuous_const
    have hcb_sub : Metric.closedBall (c i) (r i) ⊆ O_sc := fun u hu => by
      change v2AsmMultiBallScale c (fun j => 2 * r j) (ρ / 2) u < ρ_f i
      rw [v2AsmMultiBallScale_eq_rho (i₀ := i) (fun j => by linarith [hr0 j]) hc_disj
        (by rw [mem_closedBall, dist_eq_norm] at hu; linarith)]
      linarith [hρ_le i, hρ0]
    obtain ⟨ηs, hηs0, hηs⟩ := (isCompact_closedBall (c i) (r i)).exists_thickening_subset_open hOsc_open hcb_sub
    refine ⟨min (ηs / 2) δ, lt_min (by positivity) hδ0, min_le_right _ _, fun u hu => ?_⟩
    have hmem : u ∈ Metric.thickening ηs (Metric.closedBall (c i) (r i)) := by
      rw [Metric.mem_thickening_iff]
      by_cases hle : ‖u - c i‖ ≤ r i
      · exact ⟨u, by rwa [mem_closedBall, dist_eq_norm], by simp [hηs0]⟩
      · push Not at hle
        have hpos : 0 < ‖u - c i‖ := by linarith [hr0 i]
        let a : Euc2 := c i + (r i / ‖u - c i‖) • (u - c i)
        refine ⟨a, ?_, ?_⟩
        · rw [mem_closedBall, dist_eq_norm]
          have : a - c i = (r i / ‖u - c i‖) • (u - c i) := by dsimp only [a]; abel
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hr0 i) hpos),
            div_mul_cancel₀ _ hpos.ne']
        · rw [dist_eq_norm]
          have : u - a = (1 - r i / ‖u - c i‖) • (u - c i) := by
            dsimp only [a]; rw [sub_smul, one_smul]; abel
          rw [this, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ((div_le_one hpos).mpr hle.le)),
            sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
          linarith [min_le_left (ηs / 2) δ]
    exact (hηs hmem).le
  choose δs_f hδsf0 hδsf_le hSc_f using hδs
  let δs : ℝ := Finset.univ.inf' Finset.univ_nonempty δs_f
  have hδs0 : 0 < δs := (Finset.lt_inf'_iff _).mpr fun i _ => hδsf0 i
  have hδs_le : ∀ i, δs ≤ δs_f i := fun i => Finset.inf'_le δs_f (Finset.mem_univ i)
  have hρ2_0 : 0 < ρ / 2 := by positivity
  have hρ2_1 : ρ / 2 ≤ 1 := by linarith
  let D_th : SmoothCap4D b :=
    D.thinOnDisjointBalls c (fun j => 2 * r j) (fun j => by linarith [hr0 j]) hc_in hc_disj hρ2_0 hρ2_1
  have hc_in_r : ∀ i, ‖c i‖ + r i < 1 := fun i => by linarith [hc_in i, hr0 i]
  have hc_disj_r : Pairwise fun i j => r i + r j < ‖c i - c j‖ := fun i j hij => by
    linarith [hc_disj hij, hr0 i, hr0 j]
  obtain ⟨D', hD'_in, hD'_out, _⟩ := D_th.replaceOnDisjointBalls c r hr0 hc_in_r hc_disj_r Φ hδs0
    (fun i z hlo hhi hw => by
      apply hΦ_fix i
      let u := (euc4ToEuc2Prod z).1
      let w := (euc4ToEuc2Prod z).2
      let s := v2AsmMultiBallScale c (fun j => 2 * r j) (ρ / 2) u
      have hs0 : 0 ≤ s := le_trans hρ2_0.le
        (v2AsmMultiBallScale_bounds (fun j => by linarith [hr0 j]) hc_disj hρ2_1 u).1
      have hs_le : s ≤ ρ_f i := hSc_f i u (by linarith [hδs_le i])
      have hsw : s • w = ρ_f i • ((s / ρ_f i) • w) := by
        rw [smul_smul, mul_div_cancel₀ _ (hρf0 i).ne']
      change D.disc.extMap (euc2ProdToEuc4 (u, s • w)) ∉ S_supp i
      rw [hsw]
      refine hAnn_f i u ((s / ρ_f i) • w) hlo.le (by linarith [hδs_le i, hδsf_le i, hδ_le i]) ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs0 (hρf0 i).le)]
      have hdiv : s / ρ_f i ≤ 1 := (div_le_one (hρf0 i)).mpr hs_le
      nlinarith [norm_nonneg w, hδs_le i, hδsf_le i, hδ_le i])
    (fun i p hp => by
      have hV : Φ i (D_th.disc.framing p) ∈ V_safe i := by
        rw [← D_th.disc.extMap_eq p,
          D.thinOnDisjointBalls_ext_inside c (fun j => 2 * r j) _ hc_in hc_disj hρ2_0 hρ2_1
            (handleToEuc4 p) (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using by linarith : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - c i‖ ≤ 2 * r i / 2)]
        have hsw : (ρ / 2) • (p.2 : Euc2) = ρ_f i • (((ρ / 2) / ρ_f i) • (p.2 : Euc2)) := by
          rw [smul_smul, mul_div_cancel₀ _ (hρf0 i).ne']
        change Φ i (D.disc.extMap (euc2ProdToEuc4 (p.1.1, (ρ / 2) • p.2.1))) ∈ V_safe i
        rw [hsw]
        refine (hBall_f i p.1.1 (((ρ / 2) / ρ_f i) • (p.2 : Euc2)) hp.le ?_).2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ2_0 (hρf0 i))]
        have hdiv : (ρ / 2) / ρ_f i ≤ 1 := (div_le_one (hρf0 i)).mpr (by linarith [hρ_le i, hρ0])
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc2)]
      exact Set.disjoint_left.mp (hVs_K i) hV)
    (fun i p hp => by
      have hV : Φ i (D_th.disc.framing p) ∈ V_safe i := by
        rw [← D_th.disc.extMap_eq p,
          D.thinOnDisjointBalls_ext_inside c (fun j => 2 * r j) _ hc_in hc_disj hρ2_0 hρ2_1
            (handleToEuc4 p) (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using by linarith : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - c i‖ ≤ 2 * r i / 2)]
        have hsw : (ρ / 2) • (p.2 : Euc2) = ρ_f i • (((ρ / 2) / ρ_f i) • (p.2 : Euc2)) := by
          rw [smul_smul, mul_div_cancel₀ _ (hρf0 i).ne']
        change Φ i (D.disc.extMap (euc2ProdToEuc4 (p.1.1, (ρ / 2) • p.2.1))) ∈ V_safe i
        rw [hsw]
        refine (hBall_f i p.1.1 (((ρ / 2) / ρ_f i) • (p.2 : Euc2)) hp.le ?_).2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ2_0 (hρf0 i))]
        have hdiv : (ρ / 2) / ρ_f i ≤ 1 := (div_le_one (hρf0 i)).mpr (by linarith [hρ_le i, hρ0])
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc2)]
      exact Set.disjoint_left.mp (hVs_bdy i) hV)
  have hBall_both : ∀ i (p : StandardHandle), ‖(p.1 : Euc2) - c i‖ < r i →
      D'.disc.framing p ∉ Δ_all ∧ D'.disc.framing p ∈ V_safe i := fun i p hp => by
    rw [hD'_in i p hp, ← D_th.disc.extMap_eq p,
      D.thinOnDisjointBalls_ext_inside c (fun j => 2 * r j) _ hc_in hc_disj hρ2_0 hρ2_1
        (handleToEuc4 p) (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using by linarith : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - c i‖ ≤ 2 * r i / 2)]
    have hsw : (ρ / 2) • (p.2 : Euc2) = ρ_f i • (((ρ / 2) / ρ_f i) • (p.2 : Euc2)) := by
      rw [smul_smul, mul_div_cancel₀ _ (hρf0 i).ne']
    change Φ i (D.disc.extMap (euc2ProdToEuc4 (p.1.1, (ρ / 2) • p.2.1))) ∉ Δ_all ∧
      Φ i (D.disc.extMap (euc2ProdToEuc4 (p.1.1, (ρ / 2) • p.2.1))) ∈ V_safe i
    rw [hsw]
    refine hBall_f i p.1.1 (((ρ / 2) / ρ_f i) • (p.2 : Euc2)) hp.le ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ2_0 (hρf0 i))]
    have hdiv : (ρ / 2) / ρ_f i ≤ 1 := (div_le_one (hρf0 i)).mpr (by linarith [hρ_le i, hρ0])
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc2)]
  refine ⟨D', ?_, ?_, hBall_both, ?_⟩
  · intro p hout
    rw [hD'_out p (fun i => by linarith [hout i, hr0 i]),
      D.thinOnDisjointBalls_eq_outside c (fun j => 2 * r j) _ hc_in hc_disj hρ2_0 hρ2_1 p hout]
  · intro p hne
    by_contra hall; push Not at hall
    by_cases h2 : ∃ i, ‖(p.1 : Euc2) - c i‖ < 2 * r i
    · rcases h2 with ⟨i, hi⟩
      by_cases h1 : ‖(p.1 : Euc2) - c i‖ < r i
      · exact (hall i hi).1 (hBall_both i p h1).2
      · have hout_r : ∀ j, r j ≤ ‖(p.1 : Euc2) - c j‖ := fun j => by
          by_cases hji : j = i
          · subst hji; exact not_lt.mp h1
          · have hsep := hc_disj hji
            have htr : ‖c j - c i‖ ≤ ‖(p.1 : Euc2) - c j‖ + ‖(p.1 : Euc2) - c i‖ := by
              have : c j - c i = -((p.1 : Euc2) - c j) + ((p.1 : Euc2) - c i) := by abel
              rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
            linarith [hr0 j]
        apply (hall i hi).2
        rw [hD'_out p hout_r]
        let s := v2AsmMultiBallScale c (fun j => 2 * r j) (ρ / 2) p.1.1
        have hs0 : 0 ≤ s := le_trans hρ2_0.le
          (v2AsmMultiBallScale_bounds (fun j => by linarith [hr0 j]) hc_disj hρ2_1 _).1
        have hs1 : s ≤ 1 := (v2AsmMultiBallScale_bounds (fun j => by linarith [hr0 j]) hc_disj hρ2_1 _).2
        exact ⟨(p.1, ⟨s • p.2.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩), hi, rfl⟩
    · push Not at h2
      apply hne
      rw [hD'_out p (fun i => by linarith [h2 i, hr0 i]),
        D.thinOnDisjointBalls_eq_outside c (fun j => 2 * r j) _ hc_in hc_disj hρ2_0 hρ2_1 p h2]
  · intro u hout
    have hq : D'.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) =
        D_th.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) := hD'_out _ hout
    exact hq.trans (D.thinOnDisjointBalls_core c (fun j => 2 * r j) (fun j => by linarith [hr0 j]) hc_in hc_disj hρ2_0 hρ2_1 u)

end BallGluing

/-! ## Part 3 — Single Simple Transverse Crossing Straightening & Two-Stage Push-Off -/

section SingleHitStraighten

/-- **Single-Hit Fiber Straightening (`directSeal_singleHit_straighten_data`)**:
Given a simple transverse crossing `D.core x₀ = C_self.core u₀` (`‖u₀‖ < r_clean < r_thin < 1`,
`x₀ ∈ OpenD2`), an outer radius `r_ball > 0` on which `D.core` has NO other crossings with
`C_self.core` (and `‖x₀‖ + 2 * r_ball < 1`), and an open safe room `Ω_hit ∋ D.core x₀` avoiding
other sheets and `Z_avoid`, yields `(r_max, δ_in, r_w, w_min, W₀, inv₀, Φ_str)` such that for ANY
`ρ_thin ∈ (0, min r_w (w_min / 2)]` (with `C' := C_self.thinNormal ρ_thin r_thin`) and ANY
push-off diffeo `Φ_push` supported in `C'(U_supp × {‖w‖ < 7/8}) ∪ Shell` avoiding `Δ_set` on the
entire flat fiber `{C'(u₀, w) | ‖w‖ ≤ 1}`, the composition `Φ_str.trans Φ_push`:
1. fixes the outer annulus `r_ball / 2 ≤ ‖u - x₀‖ ≤ 3 * r_ball / 2` (for small `ρ_thin`), AND
2. maps EVERY `D.core u` (`‖u - x₀‖ ≤ r_ball`) strictly outside `Δ_set`! -/
theorem directSeal_singleHit_straighten_data
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (C : SmoothCap4D b₁) (D : SmoothCap4D b₂)
    {r_clean r_thin : ℝ} (hrc0 : 0 < r_clean) (hrc_lt : r_clean < r_thin) (hrt1 : r_thin < 1)
    (hCol_inj : Set.InjOn C.disc.framing {p : StandardHandle | r_clean ≤ ‖(p.1 : Euc2)‖})
    (hCol_disj : Disjoint
      (C.disc.framing '' {p : StandardHandle | r_clean ≤ ‖(p.1 : Euc2)‖})
      (C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < r_clean}))
    {u₀ x₀ : Euc2} (hu₀_lt : ‖u₀‖ < r_clean) (hx₀_lt : ‖x₀‖ < 1)
    (hHit : D.disc.extMap (euc2ProdToEuc4 (x₀, 0)) = C.disc.extMap (euc2ProdToEuc4 (u₀, 0)))
    (hTr : IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D C.disc) x₀ u₀)
    (hu₀_noself : ∀ y ∈ ClosedD2, y ≠ u₀ →
      C.disc.extMap (euc2ProdToEuc4 (u₀, 0)) ≠ C.disc.extMap (euc2ProdToEuc4 (y, 0)))
    {r_ball : ℝ} (hrb0 : 0 < r_ball) (hrb_in : ‖x₀‖ + 2 * r_ball < 1)
    (hOnly_hit : ∀ x ∈ Metric.closedBall x₀ (3 * r_ball / 2), x ≠ x₀ → ∀ y ∈ ClosedD2,
      D.disc.extMap (euc2ProdToEuc4 (x, 0)) ≠ C.disc.extMap (euc2ProdToEuc4 (y, 0)))
    (hD_col_disj : ∀ x ∈ Metric.closedBall x₀ (3 * r_ball / 2), ∀ p : StandardHandle,
      r_clean ≤ ‖(p.1 : Euc2)‖ → D.disc.extMap (euc2ProdToEuc4 (x, 0)) ≠ C.disc.framing p)
    {Ω_hit : Set M} (hΩ_open : IsOpen Ω_hit)
    (hHit_Ω : C.disc.extMap (euc2ProdToEuc4 (u₀, 0)) ∈ Ω_hit) :
    ∃ (r_max ρ_lim : ℝ) (Φ_str : SmoothDiffeo4D M),
      0 < r_max ∧ ‖u₀‖ + r_max < r_thin ∧ 0 < ρ_lim ∧ ρ_lim ≤ 1 ∧
      C.disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) r_max ⊆ Ω_hit ∧
      (∀ y ∉ C.disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) r_max, Φ_str y = y) ∧
      (∀ y ∈ C.disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) r_max,
        Φ_str y ∈ C.disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) r_max) ∧
      (∀ x : Euc2, r_ball / 2 ≤ ‖x - x₀‖ → ‖x - x₀‖ ≤ 3 * r_ball / 2 →
        D.disc.extMap (euc2ProdToEuc4 (x, 0)) ∉
          C.disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) r_max) ∧
      (∀ {ρ : ℝ} (hρ0 : 0 < ρ) (hρle : ρ ≤ ρ_lim) (hρ1 : ρ ≤ 1),
        let C' : SmoothCap4D b₁ := C.thinNormal hρ0 hρ1 (hrc0.trans hrc_lt) hrt1
        (∀ x : Euc2, r_ball / 2 ≤ ‖x - x₀‖ → ‖x - x₀‖ ≤ 3 * r_ball / 2 →
          D.disc.extMap (euc2ProdToEuc4 (x, 0)) ∉ Set.range C'.disc.framing) ∧
        (∀ x : Euc2, ‖x - x₀‖ ≤ r_ball →
          Φ_str (D.disc.extMap (euc2ProdToEuc4 (x, 0))) ∈ Set.range C'.disc.framing →
          ∃ w : Euc2, ‖w‖ ≤ 1 ∧
            Φ_str (D.disc.extMap (euc2ProdToEuc4 (x, 0))) = C'.disc.extMap (euc2ProdToEuc4 (u₀, w)))) := by
  classical
  have hu₀_D2 : u₀ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith)
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
  let z₀ : Euc4 := euc2ProdToEuc4 (u₀, 0)
  have hz₀_H : z₀ ∈ handleToEuc4 '' Set.univ :=
    ⟨(⟨u₀, hu₀_D2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
  obtain ⟨W₀, inv₀, hW0_open, hz₀_W0, -, -, hFW0_open, hinv0_cd, hleft0, hright0⟩ :=
    exists_open_diffeo_of_compact_injOn hUbij_open isCompact_singleton
      (singleton_subset_iff.mpr (hUbij_sub hz₀_H))
      C.disc.contMDiff_extMap.contMDiffOn hUbij (injOn_singleton _ _)
  let Ann_D : Set Euc2 := {x : Euc2 | r_ball / 2 ≤ ‖x - x₀‖ ∧ ‖x - x₀‖ ≤ 3 * r_ball / 2}
  have hAnnD_cpt : IsCompact Ann_D :=
    (isCompact_closedBall x₀ (3 * r_ball / 2)).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
      (fun x hx => by rw [mem_closedBall, dist_eq_norm]; exact hx.2)
  have hAnnD_img_cl : IsClosed (discCoreMap4D D.disc '' Ann_D) :=
    (hAnnD_cpt.image (D.disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))).isClosed
  have hz₀_not_ann : C.disc.extMap z₀ ∉ discCoreMap4D D.disc '' Ann_D := by
    rintro ⟨x, hx, hxEq⟩
    have hne : x ≠ x₀ := by
      intro h; subst h; have h1 : r_ball / 2 ≤ ‖x - x‖ := hx.1; rw [sub_self, norm_zero] at h1; linarith
    exact hOnly_hit x (by rw [mem_closedBall, dist_eq_norm]; exact hx.2) hne u₀ hu₀_D2 hxEq
  let W_ok : Set Euc4 := W₀ ∩ C.disc.extMap ⁻¹' (Ω_hit ∩ (discCoreMap4D D.disc '' Ann_D)ᶜ)
  have hWok_open : IsOpen W_ok := hW0_open.inter
    ((hΩ_open.inter hAnnD_img_cl.isOpen_compl).preimage C.disc.contMDiff_extMap.continuous)
  have hz₀_Wok : z₀ ∈ W_ok := ⟨singleton_subset_iff.mp hz₀_W0, hHit_Ω, hz₀_not_ann⟩
  obtain ⟨r_w0, hrw0_pos, hrw0_sub⟩ := Metric.isOpen_iff.mp hWok_open z₀ hz₀_Wok
  let r_max : ℝ := min (r_w0 / 2) ((r_clean - ‖u₀‖) / 2)
  have hrmax_pos : 0 < r_max := lt_min (by positivity) (by linarith)
  have hcb_Wok : Metric.closedBall z₀ r_max ⊆ W_ok :=
    (Metric.closedBall_subset_ball (by linarith [min_le_left (r_w0 / 2) ((r_clean - ‖u₀‖) / 2)])).trans hrw0_sub
  have hu₀_rmax_lt : ‖u₀‖ + r_max < r_clean := by
    linarith [min_le_right (r_w0 / 2) ((r_clean - ‖u₀‖) / 2)]
  -- Also separate `z₀` from the rest of `C`: `{u ∈ ClosedD2 | r_max ≤ ‖u - u₀‖}`!
  let K_far : Set Euc2 := ClosedD2 \ Metric.ball u₀ (r_max / 2)
  have hKfar_cpt : IsCompact K_far := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  let r_mc : ℝ := (r_clean + r_thin) / 2
  have hmc_lt : r_mc < r_thin := by dsimp only [r_mc]; linarith
  have hmc_gt : r_clean < r_mc := by dsimp only [r_mc]; linarith
  let K₂_C : Set Euc4 := euc2ProdToEuc4 ''
    ((K_far ×ˢ {(0 : Euc2)}) ∪ ((K_far ∩ {y : Euc2 | r_mc ≤ ‖y‖}) ×ˢ ClosedD2))
  have hK₂C_cpt : IsCompact K₂_C :=
    ((hKfar_cpt.prod isCompact_singleton).union
      ((hKfar_cpt.inter_right (isClosed_le continuous_const continuous_norm)).prod
        (isCompact_closedBall _ _))).image euc2ProdToEuc4CLM.continuous
  have hz₀_not_K₂ : C.disc.extMap z₀ ∉ C.disc.extMap '' K₂_C := by
    rintro ⟨_, ⟨⟨y, w⟩, hy, rfl⟩, hEq⟩
    have hne : y ≠ u₀ := by
      intro h
      have hnot : y ∉ Metric.ball u₀ (r_max / 2) := by
        rcases hy with ⟨h1, _⟩ | ⟨⟨h1, _⟩, _⟩ <;> exact h1.2
      rw [h] at hnot
      exact hnot (Metric.mem_ball_self (by positivity))
    rcases hy with ⟨hy, hw⟩ | ⟨⟨hy, hry⟩, hw⟩
    · dsimp only at hy hw; rw [Set.mem_singleton_iff] at hw; subst hw
      exact hu₀_noself y hy.1 hne hEq.symm
    · dsimp only at hy hry hw
      exact hne (directSeal_cleanCollar_disj_pt C hmc_gt hCol_inj hCol_disj hu₀_D2 hy.1 hw hry hEq.symm).1.symm
  obtain ⟨O_z, O_far, hOz_open, hOfar_open, hz_Oz, hK2_Ofar, hOz_disj⟩ :=
    directSeal_compact_separated_open isCompact_singleton
      (hK₂C_cpt.image C.disc.contMDiff_extMap.continuous)
      (by simpa [Set.disjoint_singleton_left] using hz₀_not_K₂)
  obtain ⟨r_z, hrz_pos, hrz_sub⟩ := Metric.isOpen_iff.mp
    (hOz_open.preimage C.disc.contMDiff_extMap.continuous) z₀ (by simpa using hz_Oz)
  let r_use : ℝ := min r_max (r_z / 2)
  have hruse_pos : 0 < r_use := lt_min hrmax_pos (by positivity)
  have hruse_le : r_use ≤ r_max := min_le_left _ _
  have hcb_Oz : C.disc.extMap '' Metric.closedBall z₀ r_use ⊆ O_z := by
    rintro _ ⟨z, hz, rfl⟩
    exact hrz_sub (Metric.closedBall_subset_ball (by linarith [min_le_right r_max (r_z / 2)]) hz)
  have hcb_W0 : Metric.closedBall z₀ r_use ⊆ W₀ :=
    ((Metric.closedBall_subset_closedBall hruse_le).trans hcb_Wok).trans inter_subset_left
  -- Straighten `D.core` inside `Metric.ball z₀ r_use`!
  have hα_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D.disc) Set.univ :=
    (D.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
  obtain ⟨δ_x, r_w, Φ_str, hδx0, hrw0, -, hΦ_fix, hΦ_snd, -, hΦ_str⟩ :=
    exists_local_fiber_straighten_diffeo hW0_open hFW0_open C.disc.contMDiff_extMap.contMDiffOn
      hinv0_cd hleft0 hright0 hruse_pos hcb_W0 isOpen_univ hα_cd (mem_univ x₀) hHit hTr
  -- Shrink `δ_in ∈ (0, min δ_x (r_ball / 2))` so `D.core (closedBall x₀ δ_in) ⊆ C(ball z₀ r_use)`.
  have hD_cont : Continuous (discCoreMap4D D.disc) :=
    D.disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hOpen_bu : IsOpen (C.disc.extMap '' Metric.ball z₀ r_use) := by
    have heq : C.disc.extMap '' Metric.ball z₀ r_use =
        (C.disc.extMap '' W₀) ∩ inv₀ ⁻¹' Metric.ball z₀ r_use := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        have hzW : z ∈ W₀ := hcb_W0 (Metric.ball_subset_closedBall hz)
        exact ⟨⟨z, hzW, rfl⟩, by rw [mem_preimage, hleft0 z hzW]; exact hz⟩
      · rintro ⟨hy, hinv⟩; exact ⟨inv₀ y, hinv, hright0 y hy⟩
    rw [heq]
    exact hinv0_cd.continuousOn.isOpen_inter_preimage hFW0_open Metric.isOpen_ball
  obtain ⟨δ_0, hδ0_pos, hδ0_sub⟩ := Metric.isOpen_iff.mp (hOpen_bu.preimage hD_cont) x₀
    ⟨z₀, Metric.mem_ball_self hruse_pos, hHit.symm⟩
  let δ_in : ℝ := min (δ_0 / 2) (min (δ_x / 2) (r_ball / 2))
  have hδin0 : 0 < δ_in := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  -- Middle annulus `Mid := {x | δ_in ≤ ‖x - x₀‖ ≤ 3 * r_ball / 2}` avoids `C.core` and `C.collar`!
  let Mid : Set Euc2 := {x : Euc2 | δ_in ≤ ‖x - x₀‖ ∧ ‖x - x₀‖ ≤ 3 * r_ball / 2}
  have hMid_cpt : IsCompact Mid :=
    (isCompact_closedBall x₀ (3 * r_ball / 2)).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
      (fun x hx => by rw [mem_closedBall, dist_eq_norm]; exact hx.2)
  have hMid_cl : IsClosed (discCoreMap4D D.disc '' Mid) := (hMid_cpt.image hD_cont).isClosed
  -- Lower bound `w_min` on `‖(inv₀ (D.core x)).2‖` for `x ∈ Mid` with `D.core x ∈ C(closedBall z₀ r_use)`!
  let Mid_in : Set Euc2 := Mid ∩ discCoreMap4D D.disc ⁻¹' (C.disc.extMap '' Metric.closedBall z₀ r_use)
  have hMidin_cpt : IsCompact Mid_in := hMid_cpt.of_isClosed_subset
    (hMid_cpt.isClosed.inter (((isCompact_closedBall z₀ r_use).image C.disc.contMDiff_extMap.continuous).isClosed.preimage hD_cont))
    inter_subset_left
  have hwmin_ex : ∃ w_min : ℝ, 0 < w_min ∧
      ∀ x ∈ Mid_in, w_min ≤ ‖(euc4ToEuc2Prod (inv₀ (discCoreMap4D D.disc x))).2‖ := by
    by_cases hne : Mid_in.Nonempty
    · have hcont_w : ContinuousOn (fun x => ‖(euc4ToEuc2Prod (inv₀ (discCoreMap4D D.disc x))).2‖) Mid_in :=
        (continuous_norm.comp euc4SndCLM.continuous).comp_continuousOn
          (hinv0_cd.continuousOn.comp hD_cont.continuousOn fun x hx => by
            rcases hx.2 with ⟨z, hz, hzEq⟩; exact ⟨z, hcb_W0 hz, hzEq⟩)
      obtain ⟨x_m, hxm_in, hxm_min⟩ := hMidin_cpt.exists_isMinOn hne hcont_w
      refine ⟨‖(euc4ToEuc2Prod (inv₀ (discCoreMap4D D.disc x_m))).2‖, ?_, fun x hx => hxm_min hx⟩
      rw [norm_pos_iff]
      intro hw0
      rcases hxm_in.2 with ⟨z, hz, hzEq⟩
      have hinv_eq : inv₀ (discCoreMap4D D.disc x_m) = z := by
        rw [← hzEq, hleft0 z (hcb_W0 hz)]
      rw [hinv_eq] at hw0
      have hu_lt : ‖(euc4ToEuc2Prod z).1‖ < r_clean := by
        have hd : ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ r_use := by
          have : ‖(euc4ToEuc2Prod (z - z₀)).1‖ ≤ ‖z - z₀‖ := directSeal_norm_fst_le (z - z₀)
          have hsub_eq : (euc4ToEuc2Prod (z - z₀)).1 = (euc4ToEuc2Prod z).1 - u₀ := by
            change euc4FstCLM (z - z₀) = euc4FstCLM z - u₀
            rw [map_sub]; simp [z₀, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hsub_eq] at this
          exact this.trans (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz)
        have htr := norm_sub_norm_le (euc4ToEuc2Prod z).1 u₀
        linarith
      have hzx : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) := by
        rw [← hw0, euc2ProdToEuc4_euc4ToEuc2Prod]
      have hne_x : x_m ≠ x₀ := by
        intro h; subst h; have h1 : δ_in ≤ ‖x_m - x_m‖ := hxm_in.1.1; rw [sub_self, norm_zero] at h1; linarith
      exact hOnly_hit x_m (by rw [mem_closedBall, dist_eq_norm]; exact hxm_in.1.2) hne_x
        (euc4ToEuc2Prod z).1 (mem_closedBall_zero_iff.mpr (by linarith)) (hzx ▸ hzEq.symm)
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun x hx => by rw [hne] at hx; exact hx.elim⟩
  obtain ⟨w_min, hwmin0, hwmin_le⟩ := hwmin_ex
  -- Thin `C` away from `Mid` AND `K_far` into `O_far`!
  obtain ⟨ρ_mid, _, hρmid0, _, _, hD2_Umid, hMid_av⟩ :=
    directSeal_thinNormal_disjoint_closed C hrc0 hrc_lt hrt1 (isCompact_closedBall (0 : Euc2) 1)
      hMid_cl
      (fun y hy ⟨x, hx, hxEq⟩ => by
        have hne : x ≠ x₀ := by
          intro h; subst h; have h1 : δ_in ≤ ‖x - x‖ := hx.1; rw [sub_self, norm_zero] at h1; linarith
        exact hOnly_hit x (by rw [mem_closedBall, dist_eq_norm]; exact hx.2) hne y hy hxEq)
      (fun y hy hry w hw ⟨x, hx, hxEq⟩ =>
        hD_col_disj x (by rw [mem_closedBall, dist_eq_norm]; exact hx.2) (⟨y, hy⟩, ⟨w, hw⟩) hry
          (by rw [← C.disc.extMap_eq]; exact hxEq))
  obtain ⟨η_far, hηfar0, hηfar_sub⟩ := hK₂C_cpt.exists_thickening_subset_open
    (hOfar_open.preimage C.disc.contMDiff_extMap.continuous) (image_subset_iff.mp hK2_Ofar)
  let ρ_lim : ℝ := min 1 (min (r_max / 4) (min r_w (min (w_min / 2) (min ρ_mid (η_far / 2)))))
  have hρlim0 : 0 < ρ_lim := lt_min one_pos (lt_min (by positivity)
    (lt_min hrw0 (lt_min (by positivity) (lt_min hρmid0 (by positivity)))))
  refine ⟨r_use, ρ_lim, Φ_str, hruse_pos, by linarith, hρlim0, min_le_left _ _,
    fun y ⟨z, hz, hzEq⟩ => hzEq ▸ (hcb_Wok (Metric.closedBall_subset_closedBall hruse_le hz)).2.1,
    fun y hy => hΦ_fix y (fun ⟨z, hz, hzEq⟩ => hy ⟨z, Metric.ball_subset_closedBall hz, hzEq⟩),
    fun y hy => by
      by_contra hnot
      have : Φ_str (Φ_str y) = Φ_str y := hΦ_fix (Φ_str y)
        (fun ⟨z, hz, hzEq⟩ => hnot ⟨z, Metric.ball_subset_closedBall hz, hzEq⟩)
      exact hnot ((Φ_str.injective this).symm ▸ hy),
    fun x hlo hhi ⟨z, hz, hzEq⟩ =>
      (hcb_Wok (Metric.closedBall_subset_closedBall hruse_le hz)).2.2 ⟨x, ⟨hlo, hhi⟩, hzEq.symm⟩, ?_⟩
  intro ρ hρ0 hρle hρ1
  have hρ_rmax : ρ ≤ r_max / 4 := hρle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_t1 := hρle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ_rw_le : ρ ≤ r_w := hρ_t1.trans (min_le_left _ _)
  have hρ_wmin_lt : ρ < w_min := by
    have : ρ ≤ w_min / 2 := hρ_t1.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hρ_mid_le : ρ ≤ ρ_mid := hρ_t1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_far_le : ρ ≤ η_far / 2 := hρ_t1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let C' : SmoothCap4D b₁ := C.thinNormal hρ0 hρ1 (hrc0.trans hrc_lt) hrt1
  have hMid_not_C' : ∀ x ∈ Mid, discCoreMap4D D.disc x ∉ Set.range C'.disc.framing := by
    rintro x hx ⟨p, hpEq⟩
    rw [← C'.disc.extMap_eq p] at hpEq
    exact hMid_av hρ0 hρ_mid_le hρ1 p.1.1 (hD2_Umid p.1.2)
      (mem_closedBall_zero_iff.mp p.1.2) p.2.1 (mem_closedBall_zero_iff.mp p.2.2)
      ⟨x, hx, hpEq.symm⟩
  constructor
  · intro x hlo hhi
    have hδin_le : δ_in ≤ r_ball / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact hMid_not_C' x ⟨by linarith, hhi⟩
  · intro x hx ⟨p, hpEq⟩
    have hp_near : C'.disc.framing p ∈ C.disc.extMap '' Metric.closedBall z₀ r_use →
        ‖(p.1 : Euc2)‖ < r_thin ∧
        euc2ProdToEuc4 (p.1.1, ρ • p.2.1) ∈ W₀ ∧
        C'.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1)) := by
      intro hmem
      have h1 : (p.1 : Euc2) ∈ Metric.ball u₀ (r_max / 2) := by
        by_contra hfar
        have hmem_far : C'.disc.framing p ∈ O_far := by
          rw [← C'.disc.extMap_eq p]
          refine hηfar_sub (directSeal_thinNormalMap_mem_thickening hmc_lt hrt1 hρ0 hρ1
            (min_le_left (r_thin - r_mc) (η_far / 2)) ?_
            (Metric.self_subset_thickening (lt_min (by linarith) (by positivity)) K_far ⟨p.1.2, hfar⟩)
            (mem_closedBall_zero_iff.mp p.2.2))
          linarith [min_le_right (r_thin - r_mc) (η_far / 2)]
        exact Set.disjoint_left.mp hOz_disj (hcb_Oz hmem) hmem_far
      have hd_u : ‖(p.1 : Euc2) - u₀‖ < r_max / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp h1
      have hplt : ‖(p.1 : Euc2)‖ < r_thin := by
        have htr := norm_sub_norm_le (p.1 : Euc2) u₀; linarith
      have hz_W : euc2ProdToEuc4 (p.1.1, ρ • p.2.1) ∈ W₀ := by
        refine (hcb_Wok ?_).1
        rw [Metric.mem_closedBall]
        have hd := directSeal_dist_euc2Prod_le p.1.1 u₀ (ρ • p.2.1) 0
        rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0] at hd
        have hpw : ρ * ‖(p.2 : Euc2)‖ ≤ ρ := by nlinarith [mem_closedBall_zero_iff.mp p.2.2]
        exact hd.trans (by linarith)
      refine ⟨hplt, hz_W, ?_⟩
      rw [C.thinNormal_framing_of_le hρ0 hρ1 (hrc0.trans hrc_lt) hrt1 p hplt.le]
      simp [scaleV4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    by_cases hxin : ‖x - x₀‖ < δ_in
    · have hDx_bu : discCoreMap4D D.disc x ∈ C.disc.extMap '' Metric.ball z₀ r_use :=
        hδ0_sub (by rw [mem_ball, dist_eq_norm]; linarith [min_le_left (δ_0 / 2) (min (δ_x / 2) (r_ball / 2))])
      have hΦx_cb : Φ_str (discCoreMap4D D.disc x) ∈ C.disc.extMap '' Metric.closedBall z₀ r_use := by
        by_contra hnot
        have hfix := hΦ_fix (Φ_str (discCoreMap4D D.disc x))
          (fun ⟨z, hz, hzEq⟩ => hnot ⟨z, Metric.ball_subset_closedBall hz, hzEq⟩)
        rcases hDx_bu with ⟨z, hz, hzEq⟩
        exact hnot ⟨z, Metric.ball_subset_closedBall hz, hzEq.trans (Φ_str.injective hfix).symm⟩
      obtain ⟨_, hz_W0, hpeqC⟩ := hp_near (hpEq.symm ▸ hΦx_cb)
      have hx_dx : x ∈ Metric.ball x₀ δ_x := by
        rw [mem_ball, dist_eq_norm]
        linarith [min_le_right (δ_0 / 2) (min (δ_x / 2) (r_ball / 2)), min_le_left (δ_x / 2) (r_ball / 2)]
      have hw_le : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, ρ • p.2.1))).2‖ ≤ r_w := by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      have hu_eq : p.1.1 = u₀ := by
        have := hΦ_str x hx_dx (euc2ProdToEuc4 (p.1.1, ρ • p.2.1)) hz_W0 (hpEq.symm.trans hpeqC) hw_le
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      refine ⟨p.2.1, mem_closedBall_zero_iff.mp p.2.2, ?_⟩
      change Φ_str (D.disc.extMap (euc2ProdToEuc4 (x, 0))) = C'.disc.extMap (euc2ProdToEuc4 (u₀, p.2.1))
      rw [← hpEq, ← C'.disc.extMap_eq p]; simp [handleToEuc4, hu_eq]
    · push Not at hxin
      have hxMid : x ∈ Mid := ⟨hxin, by linarith⟩
      by_cases hDx_cb : discCoreMap4D D.disc x ∈ C.disc.extMap '' Metric.closedBall z₀ r_use
      · rcases hDx_cb with ⟨z, hz, hzEq⟩
        obtain ⟨z', hz'W, hΦz, hzsnd⟩ := hΦ_snd z (hcb_W0 hz)
        have hwm : w_min ≤ ‖(euc4ToEuc2Prod z).2‖ := by
          have := hwmin_le x ⟨hxMid, ⟨z, hz, hzEq⟩⟩
          rwa [← hzEq, hleft0 z (hcb_W0 hz)] at this
        have hΦx_cb : Φ_str (discCoreMap4D D.disc x) ∈ C.disc.extMap '' Metric.closedBall z₀ r_use := by
          by_contra hnot
          have hfix := hΦ_fix (Φ_str (discCoreMap4D D.disc x))
            (fun ⟨w, hw, hwEq⟩ => hnot ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩)
          exact hnot ⟨z, hz, hzEq.trans (Φ_str.injective hfix).symm⟩
        obtain ⟨_, hz_W0, hpeqC⟩ := hp_near (hpEq.symm ▸ hΦx_cb)
        have hz'eq : z' = euc2ProdToEuc4 (p.1.1, ρ • p.2.1) := by
          have hCeq : C.disc.extMap z' = C.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1)) := by
            rw [← hΦz, hzEq]; exact hpEq.symm.trans hpeqC
          have := congrArg inv₀ hCeq
          rwa [hleft0 z' hz'W, hleft0 _ hz_W0] at this
        have hle : ‖(euc4ToEuc2Prod z).2‖ ≤ ρ := by
          rw [← hzsnd, hz'eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2]
        linarith
      · have hfix : Φ_str (D.disc.extMap (euc2ProdToEuc4 (x, 0))) = D.disc.extMap (euc2ProdToEuc4 (x, 0)) :=
          hΦ_fix _ (fun ⟨z, hz, hzEq⟩ => hDx_cb ⟨z, Metric.ball_subset_closedBall hz, hzEq⟩)
        rw [hfix] at hpEq
        exact False.elim (hMid_not_C' x hxMid ⟨p, hpEq⟩)

end SingleHitStraighten

/-! ## Part 4 — Pairwise-Disjoint Ball Picker & Combined Straighten-Then-Push Lemma -/

section CombinedPushOff

/-- Picks pairwise-disjoint interior balls `ball (c i) (2 * r i) ⊆ U_i i ∩ OpenD2` around finitely
many distinct points `c : Fin m → Euc2`. -/
lemma directSeal_pairwise_disjoint_balls {m : ℕ} (c : Fin m → Euc2)
    (hc_inj : Function.Injective c) (hc_open : ∀ i, ‖c i‖ < 1)
    (U_i : Fin m → Set Euc2) (hU_open : ∀ i, IsOpen (U_i i)) (hc_U : ∀ i, c i ∈ U_i i) :
    ∃ r : Fin m → ℝ,
      (∀ i, 0 < r i) ∧
      (∀ i, ‖c i‖ + 2 * r i < 1) ∧
      (Pairwise fun i j => 2 * r i + 2 * r j < ‖c i - c j‖) ∧
      (∀ i, Metric.closedBall (c i) (2 * r i) ⊆ U_i i) := by
  classical
  have hEach : ∀ i : Fin m, ∃ ri > 0, ‖c i‖ + 2 * ri < 1 ∧
      Metric.closedBall (c i) (2 * ri) ⊆ U_i i ∧
      ∀ j : Fin m, j ≠ i → 4 * ri < ‖c i - c j‖ := fun i => by
    obtain ⟨δu, hδu0, hδu⟩ := Metric.isOpen_iff.mp (hU_open i) (c i) (hc_U i)
    let O_sep : Set Euc2 := ⋂ j : Fin m, if j = i then Set.univ else ({c j}ᶜ : Set Euc2)
    have hOsep_open : IsOpen O_sep := isOpen_iInter_of_finite fun j => by
      split_ifs <;> [exact isOpen_univ; exact isClosed_singleton.isOpen_compl]
    have hci_sep : c i ∈ O_sep := mem_iInter.mpr fun j => by
      split_ifs with h
      · trivial
      · exact fun heq => h (hc_inj heq).symm
    obtain ⟨δs, hδs0, hδs⟩ := Metric.isOpen_iff.mp hOsep_open (c i) hci_sep
    let ri : ℝ := min ((1 - ‖c i‖) / 4) (min (δu / 4) (δs / 8))
    have hri0 : 0 < ri := lt_min (by linarith [hc_open i]) (lt_min (by positivity) (by positivity))
    refine ⟨ri, hri0, by linarith [min_le_left ((1 - ‖c i‖) / 4) (min (δu / 4) (δs / 8))],
      (Metric.closedBall_subset_ball (by
        have : ri ≤ δu / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith)).trans hδu,
      fun j hji => ?_⟩
    by_contra hle; push Not at hle
    have hlt : dist (c j) (c i) < δs := by
      rw [dist_eq_norm, norm_sub_rev]
      have : ri ≤ δs / 8 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hmem := mem_iInter.mp (hδs hlt) j
    rw [ite_eq_right_iff.mpr fun h => (hji h).elim] at hmem
    exact hmem rfl
  choose r hr0 hrin hrU hrsep using hEach
  refine ⟨r, hr0, hrin, fun i j hij => ?_, hrU⟩
  have h1 := hrsep i j hij.symm
  have h2 := hrsep j i hij
  rw [norm_sub_rev] at h2
  linarith

/-- **Combined Straighten-Then-Push Single-Ball Verification (`directSeal_combine_str_push_ball`)**:
Composes `Φ := Φ_str.trans Φ_push` for one simple transverse hit `D.core x₀ = C_self.core u₀`,
verifying ALL four hypotheses needed by `directSeal_glue_pushOff_balls` (`hΦ_fix`, `hCore_ann`,
`hCore_push_Δ`, `hCore_push_V`) against an arbitrary closed target `Δ_all` (even a union of
MULTIPLE stage contractions `⋃ s, range (Δ s).disc.framing` for simultaneous Exterior Lemma 17.4!). -/
lemma directSeal_combine_str_push_ball
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (C' : SmoothCap4D b₁) (D : SmoothCap4D b₂)
    {u₀ x₀ : Euc2} {r_ball : ℝ}
    {B_str : Set M} (hBstr_cl : IsClosed B_str)
    {Φ_str Φ_push : SmoothDiffeo4D M}
    (hStr_fix : ∀ y ∉ B_str, Φ_str y = y)
    (hStr_pres : ∀ y ∈ B_str, Φ_str y ∈ B_str)
    (hStr_fiber : ∀ x : Euc2, ‖x - x₀‖ ≤ r_ball →
      Φ_str (D.disc.extMap (euc2ProdToEuc4 (x, 0))) ∈ Set.range C'.disc.framing →
      ∃ w : Euc2, ‖w‖ ≤ 1 ∧
        Φ_str (D.disc.extMap (euc2ProdToEuc4 (x, 0))) = C'.disc.extMap (euc2ProdToEuc4 (u₀, w)))
    {Tube_supp Shell_supp : Set M}
    (hTube_sub_C' : Tube_supp ⊆ Set.range C'.disc.framing)
    (hPush_fix : ∀ y ∉ Tube_supp, y ∉ Shell_supp → Φ_push y = y)
    (hPush_pres : ∀ y, y ∈ Tube_supp ∨ y ∈ Shell_supp → Φ_push y ∈ Tube_supp ∨ Φ_push y ∈ Shell_supp)
    {Δ_all : Set M}
    (hPush_fiber : ∀ w : Euc2, ‖w‖ ≤ 1 → Φ_push (C'.disc.extMap (euc2ProdToEuc4 (u₀, w))) ∉ Δ_all)
    {Shell_cl : Set M} (hShell_cl : IsClosed Shell_cl) (hShell_sub_cl : Shell_supp ⊆ Shell_cl)
    (hBstr_disj_shell : Disjoint B_str Shell_supp)
    (hBstr_Δ_sub_C' : B_str ∩ Δ_all ⊆ Set.range C'.disc.framing)
    (hD_ball_disj_shell : ∀ x : Euc2, ‖x - x₀‖ ≤ 3 * r_ball / 2 →
      D.disc.extMap (euc2ProdToEuc4 (x, 0)) ∉ Shell_cl)
    (hD_ball_Δ_sub_C' : ∀ x : Euc2, ‖x - x₀‖ ≤ r_ball →
      D.disc.extMap (euc2ProdToEuc4 (x, 0)) ∈ Δ_all →
      D.disc.extMap (euc2ProdToEuc4 (x, 0)) ∈ Set.range C'.disc.framing)
    (hD_ann_not_Bstr : ∀ x : Euc2, r_ball / 2 ≤ ‖x - x₀‖ → ‖x - x₀‖ ≤ 3 * r_ball / 2 →
      D.disc.extMap (euc2ProdToEuc4 (x, 0)) ∉ B_str)
    (hD_ann_not_C' : ∀ x : Euc2, r_ball / 2 ≤ ‖x - x₀‖ → ‖x - x₀‖ ≤ 3 * r_ball / 2 →
      D.disc.extMap (euc2ProdToEuc4 (x, 0)) ∉ Set.range C'.disc.framing)
    {V_safe : Set M}
    (hBstr_V : B_str ⊆ V_safe) (hTube_V : Tube_supp ⊆ V_safe) (hShell_V : Shell_supp ⊆ V_safe)
    (hD_ball_V : ∀ x : Euc2, ‖x - x₀‖ ≤ r_ball → D.disc.extMap (euc2ProdToEuc4 (x, 0)) ∈ V_safe) :
    let Φ : SmoothDiffeo4D M := Φ_str.trans Φ_push
    let S_supp : Set M := B_str ∪ Set.range C'.disc.framing ∪ Shell_cl
    IsClosed S_supp ∧
    (∀ y ∉ S_supp, Φ y = y) ∧
    (∀ x : Euc2, r_ball / 2 ≤ ‖x - x₀‖ → ‖x - x₀‖ ≤ 3 * r_ball / 2 →
      D.disc.extMap (euc2ProdToEuc4 (x, 0)) ∉ S_supp) ∧
    (∀ x : Euc2, ‖x - x₀‖ ≤ r_ball →
      Φ (D.disc.extMap (euc2ProdToEuc4 (x, 0))) ∉ Δ_all) ∧
    (∀ x : Euc2, ‖x - x₀‖ ≤ r_ball →
      Φ (D.disc.extMap (euc2ProdToEuc4 (x, 0))) ∈ V_safe) := by
  let _ : CompactSpace StandardHandle := inferInstance
  have hC'_cl : IsClosed (Set.range C'.disc.framing) :=
    (isCompact_range C'.disc.framing.continuous).isClosed
  refine ⟨(hBstr_cl.union hC'_cl).union hShell_cl, ?_, ?_, ?_, ?_⟩
  · intro y hy
    change Φ_push (Φ_str y) = y
    have hyB : y ∉ B_str := fun h => hy (Or.inl (Or.inl h))
    have hyC : y ∉ Set.range C'.disc.framing := fun h => hy (Or.inl (Or.inr h))
    have hyS : y ∉ Shell_cl := fun h => hy (Or.inr h)
    rw [hStr_fix y hyB, hPush_fix y (fun h => hyC (hTube_sub_C' h)) (fun h => hyS (hShell_sub_cl h))]
  · rintro x hlo hhi ((hB | hC) | hS)
    · exact hD_ann_not_Bstr x hlo hhi hB
    · exact hD_ann_not_C' x hlo hhi hC
    · exact hD_ball_disj_shell x hhi hS
  · intro x hx
    change Φ_push (Φ_str (D.disc.extMap (euc2ProdToEuc4 (x, 0)))) ∉ Δ_all
    set y := Φ_str (D.disc.extMap (euc2ProdToEuc4 (x, 0)))
    by_cases hyC : y ∈ Set.range C'.disc.framing
    · obtain ⟨w, hw, hyeq⟩ := hStr_fiber x hx hyC
      dsimp only [y]; rw [hyeq]; exact hPush_fiber w hw
    · have hyT : y ∉ Tube_supp := fun h => hyC (hTube_sub_C' h)
      have hyS : y ∉ Shell_supp := by
        by_cases hB : D.disc.extMap (euc2ProdToEuc4 (x, 0)) ∈ B_str
        · exact Set.disjoint_left.mp hBstr_disj_shell (hStr_pres _ hB)
        · have hy_eq : y = D.disc.extMap (euc2ProdToEuc4 (x, 0)) := hStr_fix _ hB
          rw [hy_eq]; exact fun h => hD_ball_disj_shell x (by linarith [norm_nonneg (x - x₀)]) (hShell_sub_cl h)
      rw [hPush_fix y hyT hyS]
      intro hyΔ
      by_cases hB : D.disc.extMap (euc2ProdToEuc4 (x, 0)) ∈ B_str
      · exact hyC (hBstr_Δ_sub_C' ⟨hStr_pres _ hB, hyΔ⟩)
      · have hy_eq : y = D.disc.extMap (euc2ProdToEuc4 (x, 0)) := hStr_fix _ hB
        exact hyC (hy_eq ▸ hD_ball_Δ_sub_C' x hx (hy_eq ▸ hyΔ))
  · intro x hx
    change Φ_push (Φ_str (D.disc.extMap (euc2ProdToEuc4 (x, 0)))) ∈ V_safe
    set y := Φ_str (D.disc.extMap (euc2ProdToEuc4 (x, 0)))
    have hyV : y ∈ V_safe := by
      by_cases hB : D.disc.extMap (euc2ProdToEuc4 (x, 0)) ∈ B_str
      · exact hBstr_V (hStr_pres _ hB)
      · rw [show y = D.disc.extMap (euc2ProdToEuc4 (x, 0)) from hStr_fix _ hB]
        exact hD_ball_V x hx
    by_cases hTS : y ∈ Tube_supp ∨ y ∈ Shell_supp
    · rcases hPush_pres y hTS with hT' | hS'
      · exact hTube_V hT'
      · exact hShell_V hS'
    · push Not at hTS
      rw [hPush_fix y hTS.1 hTS.2]; exact hyV

lemma directSeal_pairwise_open_nhds_fintype {M ι : Type} [MetricSpace M] [Fintype ι] [DecidableEq ι]
    (K : ι → Set M) (hK_cpt : ∀ i, IsCompact (K i))
    (hK_pw : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ W : ι → Set M, (∀ i, IsOpen (W i)) ∧ (∀ i, K i ⊆ W i) ∧
      Pairwise fun i j => Disjoint (W i) (W j) := by
  classical
  have hPair : ∀ i j : ι, ∃ O₁ O₂ : Set M, IsOpen O₁ ∧ IsOpen O₂ ∧
      K i ⊆ O₁ ∧ (i ≠ j → K j ⊆ O₂ ∧ Disjoint O₁ O₂) := fun i j => by
    by_cases h : i = j
    · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, subset_univ _, fun hne => (hne h).elim⟩
    · obtain ⟨O₁, O₂, ho1, ho2, hk1, hk2, hd⟩ :=
        directSeal_compact_separated_open (hK_cpt i) (hK_cpt j) (hK_pw h)
      exact ⟨O₁, O₂, ho1, ho2, hk1, fun _ => ⟨hk2, hd⟩⟩
  choose O₁ O₂ ho1 ho2 hk1 hsep using hPair
  refine ⟨fun i => (⋂ j : ι, O₁ i j) ∩ (⋂ j : ι, if j = i then Set.univ else O₂ j i),
    fun i => (isOpen_iInter_of_finite fun j => ho1 i j).inter
      (isOpen_iInter_of_finite fun j => by split_ifs <;> [exact isOpen_univ; exact ho2 j i]),
    fun i => subset_inter (subset_iInter fun j => hk1 i j) (subset_iInter fun j => by
      split_ifs with h
      · exact subset_univ _
      · exact (hsep j i h).1),
    fun i j hij => Set.disjoint_left.mpr fun x hxi hxj => by
      have h1 : x ∈ O₁ i j := mem_iInter.mp hxi.1 j
      have h2 := mem_iInter.mp hxj.2 i
      rw [ite_eq_right_iff.mpr fun h => (hij h).elim] at h2
      exact Set.disjoint_left.mp (hsep i j hij).2 h1 h2⟩

/-- **Helper**: On a `SmoothModelSurfaceStage4D`, `basisA j` and `basisB j` are disjoint. -/
lemma directSeal_basisA_disj_basisB
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) :
    Disjoint (Set.range (S.toThickened.basisA j).map) (Set.range (S.toThickened.basisB j).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hqEq⟩
  have hp_mem : torusBasisAMap p ∈ modelPuncturedTorus4D := by
    have := (S.basisA_subset_bdry j ⟨p, rfl⟩).1
    rcases this with ⟨w, hw, hwEq⟩
    have h1 := S.basisA_eq j p
    have : torusBasisAMap p ∈ modelPuncturedTorus4D := by
      have hb := v2Asm_extBasis_collar_bounds false (Λ := 1 / 2) (by norm_num) le_rfl
        (u := p.1.1.1) (w := p.1.2.1) (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
        (by rw [mem_sphere_zero_iff_norm.mp p.2]) (mem_closedBall_zero_iff.mp p.1.2.2)
      -- Use `torusBasis_mem_and_not_bdry` directly!
      exact (torusBasis_mem_and_not_bdry.1 p).1
    exact this
  have hq_mem : torusBasisBMap q ∈ modelPuncturedTorus4D := (torusBasis_mem_and_not_bdry.2 q).1
  have hEqT : S.torusMap j (torusBasisAMap p) = S.torusMap j (torusBasisBMap q) := by
    rw [← S.basisA_eq j p, ← S.basisB_eq j q, hqEq]
  have hEqM := S.injOn_torus j hp_mem hq_mem hEqT
  have hA := v2Asm_extBasis_collar_bounds false (Λ := 1 / 2) (by norm_num) le_rfl
    (u := p.1.1.1) (w := p.1.2.1) (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
    (by rw [mem_sphere_zero_iff_norm.mp p.2]) (mem_closedBall_zero_iff.mp p.1.2.2)
  have hB := v2Asm_extBasis_collar_bounds true (Λ := 1 / 2) (by norm_num) le_rfl
    (u := q.1.1.1) (w := q.1.2.1) (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
    (by rw [mem_sphere_zero_iff_norm.mp q.2]) (mem_closedBall_zero_iff.mp q.1.2.2)
  have hA_eq : extBasisModel4D false (collarLinMap (1 / 2) (euc2ProdToEuc4 (p.1.1.1, p.1.2.1))) =
      torusBasisAMap p := by
    have hn : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    unfold extBasisModel4D collarLinMap torusBasisAMap
    simp [hn, euc4ToEuc2Prod_euc2ProdToEuc4]; congr 1 <;> ring_nf
  have hB_eq : extBasisModel4D true (collarLinMap (1 / 2) (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))) =
      torusBasisBMap q := by
    have hn : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    unfold extBasisModel4D collarLinMap torusBasisBMap
    simp [hn, euc4ToEuc2Prod_euc2ProdToEuc4]; congr 1 <;> ring_nf
  have hv := congrArg (fun z => (torusThickInvV z) 0) hEqM
  rw [← hA_eq, ← hB_eq, hA.2.2.2.1, hB.2.2.2.1] at hv
  have hnp : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hnq : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  simp only [hnp, hnq, sub_self, mul_zero, add_zero, one_smul, Bool.false_eq_true, ↓reduceIte,
    rotAngle2D, torusBaseE0, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
    sub_zero, mul_one, mul_neg] at hv
  have hcp : 0 < Real.cos ((p.1.2 : Euc2) 1 / 8) := Real.cos_pos_of_mem_Ioo <| by
    have h1 : |(p.1.2 : Euc2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
    constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, Real.pi_gt_d2]
  have hcq : 0 < Real.cos ((q.1.2 : Euc2) 1 / 8) := Real.cos_pos_of_mem_Ioo <| by
    have h1 : |(q.1.2 : Euc2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans
      (mem_closedBall_zero_iff.mp q.1.2.2)
    constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, Real.pi_gt_d2]
  linarith

/-- **Helper**: Standardizes exterior collars of ALL `2 * genus` handle caps `(j, side)` of `S`
simultaneously inside `V_use` while keeping outer collars pairwise disjoint and disjoint from
a closed obstacle `A_ext` (disjoint from every handle boundary). -/
lemma directSeal_standardize_stage_caps
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (C_cap : ∀ j : Fin S.toThickened.genus, ∀ s : Bool,
      SmoothCap4D (if s = true then S.toThickened.basisB j else S.toThickened.basisA j))
    (hC_disj : ∀ j s,
      Disjoint ((C_cap j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening)
    (V_use : Set M) (hV_open : IsOpen V_use) (hV_K : Disjoint V_use K)
    (hV_S : S.toThickened.thickening ⊆ V_use)
    (A_ext : Set M) (hA_closed : IsClosed A_ext)
    (hA_disj : ∀ j s, Disjoint A_ext
      (Set.range (if s = true then S.toThickened.basisB j else S.toThickened.basisA j).map)) :
    ∃ (C_std : ∀ j s, SmoothCap4D (if s = true then S.toThickened.basisB j else S.toThickened.basisA j))
      (δ Λ : Fin S.toThickened.genus → Bool → ℝ),
      (∀ j s, 0 < δ j s ∧ δ j s ≤ 1 / 8 ∧ 0 < Λ j s ∧ Λ j s ≤ 1 / 2) ∧
      (∀ j s (p : StandardHandle), ‖(p.1 : Euc2)‖ ≤ 1 - δ j s →
        (C_std j s).disc.framing p = (C_cap j s).disc.framing p) ∧
      (∀ j s (p : StandardHandle), 1 - δ j s / 4 ≤ ‖(p.1 : Euc2)‖ →
        (C_std j s).disc.framing p =
          S.torusMap j (extBasisModel4D s (collarLinMap (Λ j s) (handleToEuc4 p)))) ∧
      (∀ j s, Set.range (C_std j s).disc.framing ⊆ Set.range (C_cap j s).disc.framing ∪ V_use) ∧
      (∀ j s, Disjoint ((C_std j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening) ∧
      (∀ j s, Set.InjOn (C_std j s).disc.framing {p : StandardHandle | 1 - δ j s ≤ ‖(p.1 : Euc2)‖}) ∧
      (∀ j s, Disjoint
        ((C_std j s).disc.framing '' {p : StandardHandle | 1 - δ j s ≤ ‖(p.1 : Euc2)‖})
        ((C_std j s).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1 - δ j s})) ∧
      (∀ j s, Disjoint
        ((C_std j s).disc.framing '' {p : StandardHandle | 1 - δ j s ≤ ‖(p.1 : Euc2)‖}) A_ext) ∧
      (∀ j₁ s₁ j₂ s₂, (j₁, s₁) ≠ (j₂, s₂) →
        Disjoint
          ((C_std j₁ s₁).disc.framing '' {p : StandardHandle | 1 - δ j₁ s₁ ≤ ‖(p.1 : Euc2)‖})
          (Set.range (C_std j₂ s₂).disc.framing)) := by
  classical
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let _ : CompactSpace StandardHandle := inferInstance
  let bdy (idx : Fin S.toThickened.genus × Bool) : Set M :=
    Set.range (if idx.2 = true then S.toThickened.basisB idx.1 else S.toThickened.basisA idx.1).map
  have hbdy_cpt : ∀ idx, IsCompact (bdy idx) := fun ⟨j, s⟩ => by
    cases s
    · exact isCompact_range (S.toThickened.basisA j).isEmbedding.continuous
    · exact isCompact_range (S.toThickened.basisB j).isEmbedding.continuous
  have hbdy_pw : Pairwise (fun i₁ i₂ => Disjoint (bdy i₁) (bdy i₂)) := fun ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ hne => by
    by_cases hj : j₁ = j₂
    · subst hj
      have hs : s₁ ≠ s₂ := fun h => hne (by rw [h])
      cases s₁ <;> cases s₂
      · exact (hs rfl).elim
      · exact directSeal_basisA_disj_basisB S j₁
      · exact (directSeal_basisA_disj_basisB S j₁).symm
      · exact (hs rfl).elim
    · refine (S.torus_pw_disjoint hj).mono ?_ ?_
      · cases s₁
        · exact (S.basisA_subset_bdry j₁).trans sdiff_subset
        · exact (S.basisB_subset_bdry j₁).trans sdiff_subset
      · cases s₂
        · exact (S.basisA_subset_bdry j₂).trans sdiff_subset
        · exact (S.basisB_subset_bdry j₂).trans sdiff_subset
  obtain ⟨W_idx, hW_open, hW_sub, hW_pw⟩ := directSeal_pairwise_open_nhds_fintype bdy hbdy_cpt hbdy_pw
  have hEach : ∀ j s, ∃ (D_std : SmoothCap4D (if s = true then S.toThickened.basisB j else S.toThickened.basisA j))
      (δ Λ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 - δ → D_std.disc.framing p = (C_cap j s).disc.framing p) ∧
      (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
        D_std.disc.framing p = S.torusMap j (extBasisModel4D s (collarLinMap Λ (handleToEuc4 p)))) ∧
      Set.range D_std.disc.framing ⊆ Set.range (C_cap j s).disc.framing ∪ (W_idx (j, s) ∩ V_use) ∧
      D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖} ⊆ W_idx (j, s) ∧
      Disjoint (D_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S.toThickened.thickening ∧
      Set.InjOn D_std.disc.framing {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖} ∧
      Disjoint (D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖})
        (D_std.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1 - δ}) ∧
      Disjoint (D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖})
        (A_ext ∪ ⋃ (idx : Fin S.toThickened.genus × Bool) (_ : idx ≠ (j, s)),
          Set.range (C_cap idx.1 idx.2).disc.framing) := fun j s => by
    let V_c : Set M := W_idx (j, s) ∩ V_use
    let A_c : Set M := A_ext ∪ ⋃ (idx : Fin S.toThickened.genus × Bool) (_ : idx ≠ (j, s)),
      Set.range (C_cap idx.1 idx.2).disc.framing
    have hVc_open : IsOpen V_c := (hW_open (j, s)).inter hV_open
    have hVc_bdy : bdy (j, s) ⊆ V_c := subset_inter (hW_sub (j, s)) <| by
      cases s
      · exact (S.toThickened.basisA_subset j).trans hV_S
      · exact (S.toThickened.basisB_subset j).trans hV_S
    have hAc_cl : IsClosed A_c := hA_closed.union <| isClosed_iUnion_of_finite fun idx =>
      isClosed_iUnion_of_finite fun _ => (isCompact_range (C_cap idx.1 idx.2).disc.framing.continuous).isClosed
    have hAc_disj : Disjoint A_c (bdy (j, s)) := by
      refine disjoint_union_left.mpr ⟨hA_disj j s, disjoint_iUnion_left.mpr fun idx =>
        disjoint_iUnion_left.mpr fun hne => ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ hb
      by_cases hp : (p.1 : Euc2) ∈ OpenD2
      · have hSmem : (C_cap idx.1 idx.2).disc.framing p ∈ S.toThickened.thickening := by
          cases s
          · exact S.toThickened.basisA_subset j hb
          · exact S.toThickened.basisB_subset j hb
        exact Set.disjoint_left.mp (hC_disj idx.1 idx.2) ⟨p, hp, rfl⟩ hSmem
      · have h1 : ‖(p.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt fun hlt => hp (mem_ball_zero_iff.mpr hlt))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
        exact Set.disjoint_left.mp (hbdy_pw hne) ⟨q, ((C_cap idx.1 idx.2).disc.agrees_boundary q).symm⟩ hb
    obtain ⟨D_std, δ, Λ, hδ0, hδ8, hΛ0, hΛh, heq_in, heq_col, hrng, hopen, hdisj_A, hdisj_in, hinj, _⟩ :=
      exists_cap_standardized_extCollar_ST S j s (C_cap j s)
        (fun p => by cases s <;> [exact S.basisA_eq j p; exact S.basisB_eq j p])
        (hC_disj j s) V_c hVc_open hVc_bdy (hV_K.mono_left inter_subset_right)
        (A_c ∪ (W_idx (j, s))ᶜ) (hAc_cl.union (hW_open (j, s)).isClosed_compl)
        (disjoint_union_left.mpr ⟨hAc_disj, disjoint_compl_left.mono_right (hW_sub (j, s))⟩)
    have hdisj_in' : Disjoint (D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖})
        (D_std.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1 - δ}) := by
      refine hdisj_in.mono_right ?_
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, hp, (heq_in p (le_of_lt hp)).symm⟩
    have hopen_S : Disjoint (D_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening :=
      (disjoint_union_left.mpr ⟨hC_disj j s, disjoint_sdiff_left⟩).mono_left hopen
    have hcol_W : D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖} ⊆ W_idx (j, s) := by
      intro x hx
      by_contra hnot
      exact Set.disjoint_left.mp hdisj_A hx (Or.inr hnot)
    exact ⟨D_std, δ, Λ, hδ0, hδ8, hΛ0, hΛh, heq_in, heq_col, hrng, hcol_W, hopen_S, hinj,
      hdisj_in', hdisj_A.mono_right subset_union_left⟩
  choose C_std δ Λ hδ0 hδ8 hΛ0 hΛh heq_in heq_col hrng hcol_W hopen_S hinj hdisj_in hdisj_A using hEach
  refine ⟨C_std, δ, Λ, fun j s => ⟨hδ0 j s, hδ8 j s, hΛ0 j s, hΛh j s⟩,
    heq_in, heq_col, fun j s => (hrng j s).trans (union_subset_union_right _ inter_subset_right),
    hopen_S, hinj, hdisj_in, fun j s => (hdisj_A j s).mono_right subset_union_left, ?_⟩
  intro j₁ s₁ j₂ s₂ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
  rcases hrng j₂ s₂ hx₂ with hC₂ | hW₂
  · exact Set.disjoint_left.mp (hdisj_A j₁ s₁) hx₁
      (Or.inr (mem_iUnion₂.mpr ⟨(j₂, s₂), hne.symm, hC₂⟩))
  · exact Set.disjoint_left.mp (hW_pw hne) (hcol_W j₁ s₁ hx₁) hW₂.1

end CombinedPushOff

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.directSeal_compact_arc_tube_emb
#print axioms Poincare4DModern.Core.directSeal_thinNormal_disjoint_closed
#print axioms Poincare4DModern.Core.directSeal_thinNormal_disjoint_cap
#print axioms Poincare4DModern.Core.directSeal_glue_pushOff_balls
#print axioms Poincare4DModern.Core.directSeal_singleHit_straighten_data
#print axioms Poincare4DModern.Core.directSeal_combine_str_push_ball
#print axioms Poincare4DModern.Core.directSeal_standardize_stage_caps
