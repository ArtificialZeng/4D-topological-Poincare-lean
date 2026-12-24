import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_SignedPipe_Part1

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4A-2c2: Signed Clean Guiding-Arc Pipe Data (`OAI_SwarmP1BDirect_Step2_SignedPipe4D`)

Completes Steps 8–11 of `p1bStep2_exists_signed_clean_pipeData_along_arc` from `SignedPipe_Part1`,
returning ALL outputs of `swarmW12_exists_clean_pipeData_along_arc` PLUS the exact orientation-sign
identity:
`(if flip_b then (-1 : ℤ) else 1) = sign(F, D; x_start, y_D) * sign(F, ψ_g0; x_end, 0)`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section SignedCleanPipe

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma sp2_isCompact_rect2D (a b c : ℝ) :
    IsCompact {u : Euc 2 | u 0 ∈ Set.Icc a b ∧ |u 1| ≤ c} := by
  have hEq : {u : Euc 2 | u 0 ∈ Set.Icc a b ∧ |u 1| ≤ c} = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
      (Set.pi Set.univ fun i : Fin 2 => if i = 0 then Set.Icc a b else Set.Icc (-c) c) := by
    ext u; constructor
    · intro hu; refine ⟨fun i => u i, fun i _ => ?_, by ext i; rfl⟩
      fin_cases i <;> [simpa using hu.1; simpa [abs_le] using hu.2]
    · rintro ⟨f, hf, rfl⟩; exact ⟨by simpa using hf 0 trivial, by simpa [abs_le] using hf 1 trivial⟩
  rw [hEq]
  exact (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

set_option maxHeartbeats 4800000 in
/-- **Signed Clean Guiding-Arc `SmoothPipeTubingData` Builder**:
Identical to `swarmW12_exists_clean_pipeData_along_arc`, PLUS exports the exact orientation-sign
formula determining `flip_b` from `sign(F, D; x_start, y_D)` and `sign(F, ψ_g0; x_end, 0)`! -/
theorem p1bStep2_exists_signed_clean_pipeData_along_arc
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F b_D : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (D : CInfFramedDisc b_D)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {x_start x_end : Euc 2} (hx_start : x_start ∈ OpenD2) (hx_end : x_end ∈ OpenD2) (hx_ne : x_start ≠ x_end)
    {Z : Set (Euc 2)} (hZ_fin : Z.Finite) (hx_start_Z : x_start ∉ Z) (hx_end_Z : x_end ∉ Z)
    {y_D : Euc 2} (hy_D : y_D ∈ OpenD2)
    (hDF_eq : discCoreMap4D D y_D = discCoreMap4D F x_start)
    (hDF_transv : manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D F) y_D x_start ≠ 0)
    (u_g : SphereS2)
    (hgF_eq : g.core u_g = discCoreMap4D F x_end)
    (hgF_transv : manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g) x_end (sphereLocalCoord4D u_g) ≠ 0)
    (hF_arc_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z → discCoreMap4D F x₁ = discCoreMap4D F x₂ → x₁ = x₂)
    (hD_only : ∀ x : ClosedD2, D.core x ∈ discCoreMap4D F '' (OpenD2 \ Z) → x.1 = y_D)
    (hg_only : ∀ w : SphereS2, g.core w ∈ discCoreMap4D F '' (OpenD2 \ Z) → w = u_g)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid) (hC_disj : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) C_avoid)
    {r_tube_max ρ_cap : ℝ} (hr_tube_max : 0 < r_tube_max) (hρ_cap : 0 < ρ_cap) :
    ∃ (D_m : CInfFramedDisc b_D) (g_m : CInfFramedSphere M K) (T : SmoothPipeTubingData D_m g_m)
      (r_supp r_out : ℝ) (K_arc : Set (Euc 2)) (flip_b : Bool),
      T.x₀ = y_D ∧ T.ρ₀ < r_supp ∧ r_supp < ρ_cap ∧ T.u₀ = u_g ∧ T.latR = T.ρ₀ / 4 ∧
      T.η ≤ swarmW04CEtaTube ∧
      D_m.core = D.core ∧
      Set.range D_m.framing ⊆ Set.range D.framing ∧
      D_m.framing '' handleInterior ⊆ D.framing '' handleInterior ∧
      (∀ x w : Euc 2, r_supp ≤ ‖x - y_D‖ →
        D_m.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, swarmW07SqWide w))) ∧
      (∀ p : StandardHandle, r_supp ≤ ‖(p.1 : Euc 2) - y_D‖ → D_m.framing p = D.framing p) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_m.extMap (handleToEuc4 p)) ∘ D_m.extMap) (handleToEuc4 p))) ∧
      Set.range g_m.core = Set.range g.core ∧
      (∀ y : SphereS2, ∃ y' : SphereS2, (y' = u_g ↔ y = u_g) ∧ g_m.core y = g.core y') ∧
      Set.range g_m.framing ⊆ Set.range g.framing ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g_m.framing (y, v)) ∘ sphereLocalFramedMap4D g_m y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      IsCompact K_arc ∧ K_arc ⊆ OpenD2 \ Z ∧ x_start ∈ K_arc ∧ x_end ∈ K_arc ∧
      0 < r_out ∧ r_out ≤ min 1 r_tube_max ∧
      T.pipeChart.imgBall ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) ∧
      Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out))) C_avoid ∧
      ((∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁) →
        Set.range F.core ∩ T.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
          T.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2)) ∧
      (∀ y : SphereS2, g_m.core y = g.core (swarmW12SphereFlipHomeo u_g flip_b y)) ∧
      ((if flip_b then (-1 : ℤ) else 1) =
        manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D) x_start y_D *
          manifoldTransverseSign4D orient (discCoreMap4D F)
            (fun q => g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus q), 0)) x_end 0) ∧
      Set.InjOn
        (fun x : ClosedD2 =>
          T.pipeChart.scaledEmbed (modelFramedTube4D T.η
            (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x : Euc 2) - y_D), 0))))
        {x : ClosedD2 | 1 / 2 * T.ρ₀ ≤ ‖(x : Euc 2) - y_D‖ ∧ ‖(x : Euc 2) - y_D‖ < T.ρ₀} ∧
      (∀ x₁ x₂ : ClosedD2,
        1 / 2 * T.ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < T.ρ₀ →
        T.ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖ →
        T.pipeChart.scaledEmbed (modelFramedTube4D T.η
          (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x₁ : Euc 2) - y_D), 0))) ≠ D.core x₂) ∧
      (∀ x₁ x₂ : ClosedD2,
        1 / 2 * T.ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < T.ρ₀ →
        ‖(x₂ : Euc 2) - y_D‖ < 1 / 2 * T.ρ₀ →
        T.pipeChart.scaledEmbed (modelFramedTube4D T.η
          (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x₁ : Euc 2) - y_D), 0))) ≠
          g_m.core ⟨swarmW04CSpherePt T (x₂ : Euc 2),
            sphereReflectTo_mem_sphere T.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨S⟩ := p1bStep2_build_signedPipeSetup orient F hF_bij D hD_bij g hg_bij
    hx_start hx_end hx_ne hZ_fin hx_start_Z hx_end_Z hy_D hDF_eq hDF_transv u_g hgF_eq hgF_transv
    hF_arc_inj hr_tube_max hρ_cap
  let K_outer : Set (Euc 2) := S.Φ_fl '' {u : Euc 2 | u 0 ∈ Set.Icc (-S.δ_s_raw) (1 + S.δ_s_raw) ∧ |u 1| ≤ S.r_t_raw}
  let K_arc : Set (Euc 2) := S.Φ_fl '' {u : Euc 2 | u 0 ∈ Set.Icc (-S.δ_s) (1 + S.δ_s) ∧ |u 1| ≤ S.r_t}
  have hK_arc_cpt : IsCompact K_arc := (sp2_isCompact_rect2D _ _ _).image S.hΦfl_cd.continuous
  have hK_arc_sub_outer : K_arc ⊆ K_outer := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, ⟨⟨by linarith [hu.1.1, S.hδ_half, S.hδ_s], by linarith [hu.1.2, S.hδ_half, S.hδ_s]⟩,
      by linarith [hu.2, S.hr_half, S.hr_t]⟩, rfl⟩
  have hK_outer_sub : K_outer ⊆ OpenD2 \ Z := by rintro _ ⟨u, hu, rfl⟩; exact S.hΦfl_rect_raw u hu.1 hu.2
  have hK_arc_sub : K_arc ⊆ OpenD2 \ Z := hK_arc_sub_outer.trans hK_outer_sub
  have hΦfl_rect : ∀ u : Euc 2, u 0 ∈ Set.Icc (-S.δ_s) (1 + S.δ_s) → |u 1| ≤ S.r_t → S.Φ_fl u ∈ OpenD2 ∧ S.Φ_fl u ∉ Z :=
    fun u hu0 hu1 => S.hΦfl_rect_raw u ⟨by linarith [hu0.1, S.hδ_half, S.hδ_s], by linarith [hu0.2, S.hδ_half, S.hδ_s]⟩ (by linarith [hu1, S.hr_half, S.hr_t])
  -- Step 8: Separation radii + choose `ρ₀` and `η`
  obtain ⟨r_sep_C, hr_sep_C_pos, hr_sep_C_disj⟩ :=
    disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hC_cpt (hC_disj.mono_left (Set.image_mono hK_arc_sub))
  let U_outer_open : Set (Euc 2) := S.Φ_fl_inv ⁻¹' {u : Euc 2 | -S.δ_s_raw < u 0 ∧ u 0 < 1 + S.δ_s_raw ∧ |u 1| < S.r_t_raw}
  have hU_outer_open : IsOpen U_outer_open :=
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const))).preimage S.hΦfl_inv_cd.continuous
  have hK_arc_sub_Uouter : K_arc ⊆ U_outer_open := by
    rintro _ ⟨u, hu, rfl⟩
    show -S.δ_s_raw < (S.Φ_fl_inv (S.Φ_fl u)) 0 ∧ (S.Φ_fl_inv (S.Φ_fl u)) 0 < 1 + S.δ_s_raw ∧ |(S.Φ_fl_inv (S.Φ_fl u)) 1| < S.r_t_raw
    rw [S.hΦfl_linv]
    exact ⟨by linarith [hu.1.1, S.hδ_half, S.hδ_s], by linarith [hu.1.2, S.hδ_half, S.hδ_s], by linarith [hu.2, S.hr_half, S.hr_t]⟩
  have hUouter_sub_Kouter : U_outer_open ⊆ K_outer := fun x hx =>
    ⟨S.Φ_fl_inv x, ⟨⟨hx.1.le, hx.2.1.le⟩, hx.2.2.le⟩, S.hΦfl_rinv x⟩
  let S_F_far_all : Set M := F.core '' {x : ClosedD2 | x.1 ∉ U_outer_open}
  have hSF_all_cpt : IsCompact S_F_far_all :=
    ((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (hU_outer_open.isClosed_compl.preimage continuous_subtype_val) (Set.subset_univ _)).image F.core.continuous
  obtain ⟨r_sep_Fall, hr_sep_Fall_pos, hr_sep_Fall_disj⟩ :
      ∃ r_sep_Fall : ℝ, 0 < r_sep_Fall ∧
        ((∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁) →
          Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_sep_Fall))) S_F_far_all) := by
    by_cases hall : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁
    · have hdisj : Disjoint (discCoreMap4D F '' K_arc) S_F_far_all := by
        rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
        exact hx₂ ((hall x₁ (hK_arc_sub hx₁) x₂ hEq).symm ▸ hK_arc_sub_Uouter hx₁)
      obtain ⟨r, hr, hd⟩ := disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hSF_all_cpt hdisj
      exact ⟨r, hr, fun _ => hd⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (hall h)⟩
  let S_D_far : Set M := D.core '' {x : ClosedD2 | 2 * S.ρ_str ≤ ‖(x : Euc 2) - y_D‖}
  have hSD_cpt : IsCompact S_D_far :=
    ((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)) (Set.subset_univ _)).image D.core.continuous
  have hSD_disj : Disjoint (discCoreMap4D F '' K_arc) S_D_far := by
    rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hy := hD_only x₂ ⟨x₁, hK_arc_sub hx₁, hEq.symm⟩
    have h0 : ‖(x₂ : Euc 2) - y_D‖ = 0 := by rw [hy, sub_self, norm_zero]
    linarith [show 2 * S.ρ_str ≤ ‖(x₂ : Euc 2) - y_D‖ from hx₂, S.hρ_str_pos]
  obtain ⟨r_sep_D, hr_sep_D_pos, hr_sep_D_disj⟩ :=
    disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hSD_cpt hSD_disj
  set c_g_cut : ℝ := (1 - (min (1 / 2) S.ρ_str) ^ 2) / (1 + (min (1 / 2) S.ρ_str) ^ 2)
  let S_g_far : Set M := g.core '' {w : SphereS2 | (sphereReflectTo u_g w.1) 2 ≤ c_g_cut}
  have hSg_cpt : IsCompact S_g_far :=
    ((isCompact_univ : IsCompact (Set.univ : Set SphereS2)).of_isClosed_subset
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((contDiff_sphereReflectTo u_g).continuous.comp continuous_subtype_val)) continuous_const) (Set.subset_univ _)).image g.core.continuous
  have hSg_disj : Disjoint (discCoreMap4D F '' K_arc) S_g_far := by
    rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨w, hw, hEq⟩
    have hwu : w = u_g := hg_only w ⟨x₁, hK_arc_sub hx₁, hEq.symm⟩
    have h1 : (sphereReflectTo u_g w.1) 2 = 1 := by
      rw [hwu, ← sphereReflectTo_northPole u_g, sphereReflectTo_involutive]; rfl
    have hm_pos : 0 < min (1 / 2) S.ρ_str := lt_min (by norm_num) S.hρ_str_pos
    have hclt : c_g_cut < 1 := by dsimp only [c_g_cut]; rw [div_lt_one (by positivity)]; nlinarith
    linarith [show (sphereReflectTo u_g w.1) 2 ≤ c_g_cut from hw]
  obtain ⟨r_sep_g, hr_sep_g_pos, hr_sep_g_disj⟩ :=
    disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hSg_cpt hSg_disj
  have hC_pos : 0 < S.C_high := lt_of_lt_of_le S.hc_low_pos S.hc_le_C
  set r_sep_all : ℝ := min (min r_tube_max S.r_v0_raw) (min (min r_sep_C r_sep_Fall) (min r_sep_D r_sep_g))
  have hr_sep_all_pos : 0 < r_sep_all :=
    lt_min (lt_min hr_tube_max S.hr_v0_raw_pos) (lt_min (lt_min hr_sep_C_pos hr_sep_Fall_pos) (lt_min hr_sep_D_pos hr_sep_g_pos))
  set ρ₀ : ℝ := min (min (S.ρ_D / 2) (S.ρ_g / 2)) (min (min (1 / 2) S.ρ_str) (min (r_sep_all / (2 * S.C_high)) (min (1 / (2 * S.C_high)) (S.r_D / 2))))
  have hρ₀_pos : 0 < ρ₀ := lt_min (lt_min (half_pos S.hρD_pos) (half_pos S.hρg_pos))
    (lt_min (lt_min (by norm_num) S.hρ_str_pos) (lt_min (by positivity) (lt_min (by positivity) (half_pos S.hr_D_pos))))
  have hρ₀_le_D2 : ρ₀ ≤ S.ρ_D / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₀_le_g2 : ρ₀ ≤ S.ρ_g / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₀_le_half : ρ₀ ≤ 1 / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ₀_le_str : ρ₀ ≤ S.ρ_str := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ₀_le_sep : ρ₀ ≤ r_sep_all / (2 * S.C_high) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ₀_le_one : ρ₀ ≤ 1 / (2 * S.C_high) := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ₀_le_rD : ρ₀ ≤ S.r_D / 2 := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  set η : ℝ := min (min S.σ_D S.σ_g) (min swarmW04CEtaTube (min (S.δ_s / 16) (S.r_t / 16)))
  have hη_pos : 0 < η := lt_min (lt_min S.hσD_pos S.hσg_pos) (lt_min swarmW04C_etaTube_pos (lt_min (by linarith [S.hδ_s]) (by linarith [S.hr_t])))
  have hη_le_t : η ≤ swarmW04CEtaTube := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_s : η ≤ S.δ_s / 16 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη_le_rt : η ≤ S.r_t / 16 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨D_al, hDal_core, hDal_bij, hDal_out, hDal_in, hDal_rng, hDal_int⟩ := S.halign_D η hη_pos ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨g_al, hgal_core, hgal_bij, hgal_in, hgal_rng⟩ := S.halign_g η hη_pos ((min_le_left _ _).trans (min_le_right _ _))
  -- Step 9: Build `Φ_pipe` and `pipeChart : SmoothChart4D M K`
  let Ξ_str : Euc 2 × Euc 2 → M := fun q => F.extMap (euc2ProdToEuc4 (S.Φ_fl (S.S_str q).1, flipEuc2 S.flip_F (S.S_str q).2))
  let U_str : Set (Euc 2 × Euc 2) := {q | -S.δ_s / 2 < q.1 0 ∧ q.1 0 < 1 + S.δ_s / 2 ∧ |q.1 1| < S.r_t / 2 ∧ ‖q.2‖ < 2 * S.ρ_str}
  have hU_str_open : IsOpen U_str :=
    (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst)).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst).abs) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)))
  have hΞ_str_sm : ContMDiffOn (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ Ξ_str U_str :=
    (F.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp
      ((S.hΦfl_cd.comp contDiff_fst).prodMk ((flipEuc2_contDiff S.flip_F).comp contDiff_snd))).contMDiff).comp_contMDiffOn S.hS_cd.contMDiffOn
  let Φ_pipe : Euc4 → M := fun y => Ξ_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
  let U_pipe : Set Euc4 := {y : Euc4 | -(S.δ_s / 2) < y 0 ∧ y 0 < 1 + S.δ_s / 2 ∧ |y 1| < S.r_t / 2 ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2}
  have hpipe_to_str : ∀ y ∈ U_pipe, ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2) ∈ U_str := fun y hy =>
    ⟨by change -S.δ_s / 2 < y 0; linarith [hy.1], hy.2.1, hy.2.2.1,
     by rw [norm_smul, Real.norm_of_nonneg hρ₀_pos.le]; nlinarith [hy.2.2.2, hρ₀_le_str]⟩
  have hΦ_pipe_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_pipe U_pipe :=
    hΞ_str_sm.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      ((contDiff_snd.comp euc4ProdCLE.contDiff).const_smul ρ₀)).contMDiff.contMDiffOn hpipe_to_str
  have hΞ_str_inj : Set.InjOn Ξ_str U_str := fun q₁ hq₁ q₂ hq₂ hEq => by
    have hb1 := S.hS_in_box q₁ hq₁.1 hq₁.2.1 hq₁.2.2.1 hq₁.2.2.2
    have hb2 := S.hS_in_box q₂ hq₂.1 hq₂.2.1 hq₂.2.2.1 hq₂.2.2.2
    have h1 := congrArg (fun m => euc4ToEuc2Prod (S.e_box m)) hEq
    have he1 := S.heb_left (euc2ProdToEuc4 (S.S_str q₁)) hb1.1 hb1.2.1 hb1.2.2.1 (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hb1.2.2.2)
    have he2 := S.heb_left (euc2ProdToEuc4 (S.S_str q₂)) hb2.1 hb2.2.1 hb2.2.2.1 (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hb2.2.2.2)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4] at he1 he2
    dsimp only [Ξ_str] at h1; rw [he1, he2, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    exact S.hS_inj hq₁ hq₂ h1
  have hΦ_pipe_inj : Set.InjOn Φ_pipe U_pipe := fun y₁ hy₁ y₂ hy₂ hEq => by
    have hp := hΞ_str_inj (hpipe_to_str y₁ hy₁) (hpipe_to_str y₂ hy₂) hEq
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod y₁, ← euc2ProdToEuc4_euc4ToEuc2Prod y₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext (Prod.mk.inj hp).1 (smul_right_injective (Euc 2) hρ₀_pos.ne' (Prod.mk.inj hp).2))
  have hΦ_pipe_bij : ∀ y, -(S.δ_s / 2) < y 0 → y 0 < 1 + S.δ_s / 2 → |y 1| < S.r_t / 2 → ‖(euc4ToEuc2Prod y).2‖ < 3 / 2 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_pipe y) ∘ Φ_pipe) y) := fun y h1 h2 h3 h4 => by
    have hq := hpipe_to_str y ⟨h1, h2, h3, h4⟩
    have hb := S.hS_in_box _ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    set s := S.S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
    let p_sh : StandardHandle :=
      (⟨S.Φ_fl s.1, Metric.ball_subset_closedBall (hΦfl_rect s.1 ⟨hb.1.le, hb.2.1.le⟩ hb.2.2.1.le).1⟩,
       ⟨flipEuc2 S.flip_F s.2, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact (hb.2.2.2.trans S.hr_v0_lt1).le⟩)
    let L_scale : Euc4 →L[ℝ] (Euc 2 × Euc 2) :=
      ((ContinuousLinearMap.id ℝ (Euc 2)).prodMap (ρ₀ • ContinuousLinearMap.id ℝ (Euc 2))).comp (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2))
    let T_fl : Euc 2 × Euc 2 → Euc4 := fun q => euc2ProdToEuc4 (S.Φ_fl q.1, flipEuc2 S.flip_F q.2)
    have hLsc_bij : Function.Bijective L_scale :=
      (Function.bijective_id.prodMap ⟨fun _ _ h => smul_right_injective (Euc 2) hρ₀_pos.ne' h,
        fun w => ⟨ρ₀⁻¹ • w, by simp [smul_smul, mul_inv_cancel₀ hρ₀_pos.ne']⟩⟩).comp euc4ProdCLE.bijective
    have hTfl_hfd : HasFDerivAt T_fl ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
        ((fderiv ℝ S.Φ_fl s.1).prodMap (flipEuc2CLE S.flip_F : Euc 2 →L[ℝ] Euc 2))) s :=
      euc4ProdCLE.symm.hasFDerivAt.comp s (((S.hΦfl_cd.differentiable (by simp) _).hasFDerivAt.comp s hasFDerivAt_fst).prodMk
        ((flipEuc2CLE S.flip_F).hasFDerivAt.comp s hasFDerivAt_snd))
    let c := chartAt Euc4 (Φ_pipe y)
    have hval_s : F.extMap (T_fl s) = Φ_pipe y := rfl
    have hF_diff : DifferentiableAt ℝ (c ∘ F.extMap) (T_fl s) :=
      (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (hval_s ▸ mem_chart_source _ _))).comp (T_fl s) F.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hS_at : DifferentiableAt ℝ S.S_str (L_scale y) := (S.hS_cd.contDiffAt (hU_str_open.mem_nhds hq)).differentiableAt (by simp)
    have htot := ((hF_diff.hasFDerivAt.comp s hTfl_hfd).comp (L_scale y) hS_at.hasFDerivAt).comp y L_scale.hasFDerivAt
    change Function.Bijective (fderiv ℝ ((((c ∘ F.extMap) ∘ T_fl) ∘ S.S_str) ∘ L_scale) y)
    rw [htot.fderiv]
    have hF_bij_s : Function.Bijective (fderiv ℝ (c ∘ F.extMap) (T_fl s)) := hF_bij p_sh
    have hTfl_bij : Function.Bijective ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
        ((fderiv ℝ S.Φ_fl s.1).prodMap (flipEuc2CLE S.flip_F : Euc 2 →L[ℝ] Euc 2))) :=
      euc4ProdCLE.symm.bijective.comp ((S.hΦfl_bij s.1).prodMap (flipEuc2CLE S.flip_F).bijective)
    exact hF_bij_s.comp (hTfl_bij.comp ((S.hS_bij _ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2).comp hLsc_bij))
  have hΦ_pipe_avoid : ∀ y, -(S.δ_s / 2) < y 0 → y 0 < 1 + S.δ_s / 2 → |y 1| < S.r_t / 2 → ‖(euc4ToEuc2Prod y).2‖ < 3 / 2 →
      Φ_pipe y ∉ K := fun y h1 h2 h3 h4 => by
    have hq := hpipe_to_str y ⟨h1, h2, h3, h4⟩; have hb := S.hS_in_box _ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    set s := S.S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
    let p_sh : StandardHandle :=
      (⟨S.Φ_fl s.1, Metric.ball_subset_closedBall (hΦfl_rect s.1 ⟨hb.1.le, hb.2.1.le⟩ hb.2.2.1.le).1⟩,
       ⟨flipEuc2 S.flip_F s.2, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact (hb.2.2.2.trans S.hr_v0_lt1).le⟩)
    exact Set.disjoint_left.mp F.disjoint_K ⟨p_sh, (F.extMap_eq p_sh).symm⟩
  obtain ⟨pipeChart, hInv, hpc_ctr, hpc_sc, hpc_rad, hpc_tgt, hpc_img, hpc_inv, hpc_id⟩ :=
    swarmW07_pipeChart_of_openBox (a := S.δ_s / 2) (b := S.r_t / 2) (half_pos S.hδ_s) (half_pos S.hr_t)
      Φ_pipe hΦ_pipe_sm hΦ_pipe_inj hΦ_pipe_bij hΦ_pipe_avoid
  -- Step 10: Bounded-`w` matching and all-`w` promotion
  have hmatch_D_bd : ∀ x w : Euc 2, ‖x - y_D‖ < (6 / 5 : ℝ) * ρ₀ → ‖w‖ ^ 2 ≤ 2 →
      D_al.extMap (euc2ProdToEuc4 (x, w)) = pipeChart.scaledEmbed (euc2ProdToEuc4 (η • w, ρ₀⁻¹ • (x - y_D))) := fun x w hx hw => by
    rw [hDal_in x w (by linarith [S.hρD_pos]) hw]
    have hΦ_eq : Ξ_str (η • w, x - y_D) = Φ_pipe (euc2ProdToEuc4 (η • w, ρ₀⁻¹ • (x - y_D))) := by
      dsimp only [Φ_pipe]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
    change Ξ_str (η • w, x - y_D) = _; rw [hΦ_eq]; symm
    have hw_le32 : ‖w‖ ≤ 3 / 2 := by nlinarith [norm_nonneg w]
    have hw0 : |w 0| ≤ 3 / 2 := (Real.norm_eq_abs (w 0) ▸ (PiLp.norm_apply_le w (0 : Fin 2))).trans hw_le32
    have hw1 : |w 1| ≤ 3 / 2 := (Real.norm_eq_abs (w 1) ▸ (PiLp.norm_apply_le w (1 : Fin 2))).trans hw_le32
    have hηw0 : |η * w 0| ≤ S.δ_s / 4 := by rw [abs_mul, abs_of_pos hη_pos]; nlinarith [S.hδ_s]
    have hηw1 : |η * w 1| ≤ S.r_t / 4 := by rw [abs_mul, abs_of_pos hη_pos]; nlinarith [S.hr_t]
    refine hpc_id _ ?_ ?_ ?_ ?_
    · change -((S.δ_s / 2) / 2) ≤ (η • w) 0; simp only [PiLp.smul_apply, smul_eq_mul]; linarith [(abs_le.mp hηw0).1]
    · change (η • w) 0 ≤ 1 + (S.δ_s / 2) / 2; simp only [PiLp.smul_apply, smul_eq_mul]; linarith [(abs_le.mp hηw0).2]
    · change |(η • w) 1| ≤ (S.r_t / 2) / 2; simp only [PiLp.smul_apply, smul_eq_mul]; linarith
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos, inv_mul_eq_div, div_le_iff₀ hρ₀_pos]; linarith
  have hmatch_g_bd : ∀ q w' : Euc 2, ‖q‖ < (6 / 5 : ℝ) * ρ₀ → ‖w'‖ ^ 2 ≤ 2 →
      g_al.extMap (sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 S.flip_b q)), w') =
        pipeChart.scaledEmbed (euc2ProdToEuc4 (WithLp.toLp 2 ![1 + η * w' 0, S.ε_g * η * w' 1], ρ₀⁻¹ • q)) := fun q w' hq hw' => by
    rw [hgal_in q w' (by linarith [S.hρg_pos]) hw']
    have hΦ_eq : Ξ_str (WithLp.toLp 2 ![1 + η * w' 0, S.ε_g * η * w' 1], q) =
        Φ_pipe (euc2ProdToEuc4 (WithLp.toLp 2 ![1 + η * w' 0, S.ε_g * η * w' 1], ρ₀⁻¹ • q)) := by
      dsimp only [Φ_pipe]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
    change Ξ_str _ = _; rw [hΦ_eq]; symm
    have hw'_le32 : ‖w'‖ ≤ 3 / 2 := by nlinarith [norm_nonneg w']
    have hw0 : |w' 0| ≤ 3 / 2 := (Real.norm_eq_abs (w' 0) ▸ (PiLp.norm_apply_le w' (0 : Fin 2))).trans hw'_le32
    have hw1 : |w' 1| ≤ 3 / 2 := (Real.norm_eq_abs (w' 1) ▸ (PiLp.norm_apply_le w' (1 : Fin 2))).trans hw'_le32
    have hηw0 : |η * w' 0| ≤ S.δ_s / 4 := by rw [abs_mul, abs_of_pos hη_pos]; nlinarith [S.hδ_s]
    have hεabs : |S.ε_g| = 1 := by rcases S.hε_g with h1 | h1 <;> (rw [h1]; norm_num)
    have hηw1 : |S.ε_g * η * w' 1| ≤ S.r_t / 4 := by rw [abs_mul, abs_mul, hεabs, one_mul, abs_of_pos hη_pos]; nlinarith [S.hr_t]
    refine hpc_id _ ?_ ?_ ?_ ?_
    · change -((S.δ_s / 2) / 2) ≤ 1 + η * w' 0; linarith [(abs_le.mp hηw0).1]
    · change 1 + η * w' 0 ≤ 1 + (S.δ_s / 2) / 2; linarith [(abs_le.mp hηw0).2]
    · change |S.ε_g * η * w' 1| ≤ (S.r_t / 2) / 2; linarith
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos, inv_mul_eq_div, div_le_iff₀ hρ₀_pos]; linarith
  obtain ⟨D_m, hDm_fr, hDm_core, _, hDm_bij, hDm_match, hDm_out⟩ :=
    swarmW07_disc_match_all_w D_al hDal_bij pipeChart hpc_tgt hpc_ctr hpc_sc hρ₀_pos hmatch_D_bd
  obtain ⟨g_m, hgm_core_flip, hgm_core, hgm_rng, hgm_pt, hgm_bij, hgm_match, hgm_loc⟩ :=
    swarmW12_sphere_absorb_and_match_all_w g_al hgal_bij pipeChart hpc_tgt hpc_ctr hpc_sc
      u_g S.flip_b S.ε_g S.hε_g hρ₀_pos hρ₀_le_half hmatch_g_bd
  have hgm_flip_eq : ∀ y : SphereS2, g_m.core y = g.core (swarmW12SphereFlipHomeo u_g S.flip_b y) := fun y => by
    rw [hgm_core_flip y, hgal_core]; rfl
  -- Step 11: Assemble `SmoothPipeTubingData D_m g_m` and check all range/cleanliness bounds
  let T : SmoothPipeTubingData D_m g_m := {
    x₀ := y_D, ρ₀ := ρ₀, ρ₀_pos := hρ₀_pos,
    ball_in_open := fun x hx => S.h2rD_open (by rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.mp hx, S.hr_D_pos]),
    u₀ := u_g, latR := ρ₀ / 4, latR_pos := by positivity,
    η := η, η_pos := hη_pos, η_small := hη_le_t.trans (swarmW04C_etaTube_le.trans (by norm_num)),
    pipeChart := pipeChart, pipe_scale := by rw [hpc_sc, hpc_rad]; norm_num,
    match_disc := fun x w _ hhi => hDm_match x w hhi,
    match_dual := fun x w hlo hhi => hgm_match y_D x w hlo hhi,
    dual_loc_inj := hgm_loc }
  set r_out : ℝ := (3 / 2) * S.C_high * ρ₀
  have hr_out_pos : 0 < r_out := by positivity
  have hr_out_lt_sep : r_out < r_sep_all := by
    have h1 : ρ₀ * (2 * S.C_high) ≤ r_sep_all := (le_div_iff₀ (by positivity : 0 < 2 * S.C_high)).mp hρ₀_le_sep
    dsimp only [r_out]; nlinarith
  have hr_out_le : r_out ≤ min 1 r_tube_max := le_min
    (by have h1 : ρ₀ * (2 * S.C_high) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2 * S.C_high)).mp hρ₀_le_one; dsimp only [r_out]; nlinarith)
    (hr_out_lt_sep.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hUtube_sub : Φ_pipe '' U_pipe ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) := by
    rintro _ ⟨y, hy, rfl⟩
    have hq := hpipe_to_str y hy; have hb := S.hS_in_box _ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    have hann := S.hS_ann _ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    set s := S.S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
    refine ⟨euc2ProdToEuc4 (S.Φ_fl s.1, flipEuc2 S.flip_F s.2),
      ⟨(S.Φ_fl s.1, flipEuc2 S.flip_F s.2), ⟨⟨s.1, ⟨⟨hb.1.le, hb.2.1.le⟩, hb.2.2.1.le⟩, rfl⟩, ?_⟩, rfl⟩, rfl⟩
    rw [mem_ball_zero_iff, flipEuc2_norm]
    have hn : ‖ρ₀ • (euc4ToEuc2Prod y).2‖ < (3 / 2) * ρ₀ := by rw [norm_smul, Real.norm_of_nonneg hρ₀_pos.le]; nlinarith [hy.2.2.2]
    dsimp only [r_out]; nlinarith [hann.2]
  have htube_eq_Φ : ∀ u : Euc 2, 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ 1 →
      modelFramedTube4D η (euc2ProdToEuc4 (u, 0)) ∈ U_pipe ∧
      pipeChart.scaledEmbed (modelFramedTube4D η (euc2ProdToEuc4 (u, 0))) =
        Φ_pipe (modelFramedTube4D η (euc2ProdToEuc4 (u, 0))) := fun u hu1 hu2 => by
    set y := modelFramedTube4D η (euc2ProdToEuc4 (u, 0))
    have hm := modelFramedTube4D_mem_pipeBox (δ_s := S.δ_s / 4) (r_t := S.r_t / 4) hη_pos
      (hη_le_t.trans (swarmW04C_etaTube_le.trans (by norm_num))) (by linarith [S.hδ_s]) (by linarith [S.hr_t])
      hu1 hu2 (by simp : ‖(0 : Euc 2)‖ ^ 2 ≤ 2)
    have hy2_le : ‖(euc4ToEuc2Prod y).2‖ ≤ 5 / 4 := by
      have hvec : (euc4ToEuc2Prod y).2 = (tubeProfileR ‖u‖ / ‖u‖) • u := by simp [y, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hu_pos : 0 < ‖u‖ := by linarith
      have hR_pos : 0 < tubeProfileR ‖u‖ := by linarith [tubeProfileR_ge_half hu1 hu2]
      rw [hvec, norm_smul, Real.norm_of_nonneg (div_pos hR_pos hu_pos).le, div_mul_cancel₀ _ hu_pos.ne']
      linarith [tubeProfileR_le_one hu1 hu2]
    exact ⟨⟨by linarith [hm.1, S.hδ_s], by linarith [hm.2.1, S.hδ_s], by linarith [hm.2.2.1, S.hr_t], hm.2.2.2.2⟩,
      hpc_id y (by linarith [hm.1, S.hδ_s]) (by linarith [hm.2.1, S.hδ_s]) (by linarith [hm.2.2.1, S.hr_t]) hy2_le⟩
  refine ⟨D_m, g_m, T, 5 * S.ρ_D, r_out, K_arc, S.flip_b,
    rfl, by linarith [S.hρD_pos], by linarith [S.hρD_lt, S.hRD_le_cap], rfl, rfl, hη_le_t,
    hDm_core.trans hDal_core, by rw [hDm_fr]; exact hDal_rng, by rw [hDm_fr]; exact hDal_int,
    fun x w hx => by rw [hDm_out x w (by linarith [S.hρD_pos]), hDal_out x (swarmW07SqWide w) hx],
    fun p hp => by rw [hDm_fr, ← D_al.extMap_eq p, ← D.extMap_eq p]; exact hDal_out p.1.1 p.2.1 hp,
    hDm_bij, hgm_core.trans (congrArg (fun f : C(SphereS2, M) => Set.range f) hgal_core),
    fun y => by
      obtain ⟨y', v', hy', hv', hfr⟩ := hgm_pt y ⟨0, mem_closedBall_self zero_le_one⟩
      exact ⟨y', hy', by change g_m.framing (y, ⟨0, mem_closedBall_self zero_le_one⟩) = g.core y'; rw [hfr, hv' rfl]; exact congrArg (fun f : C(SphereS2, M) => f y') hgal_core⟩,
    hgm_rng.subset.trans hgal_rng, hgm_bij, hK_arc_cpt, hK_arc_sub,
    ⟨0, ⟨⟨by change -S.δ_s ≤ (0 : Euc 2) 0; simp; linarith [S.hδ_s], by change (0 : Euc 2) 0 ≤ 1 + S.δ_s; simp; linarith [S.hδ_s]⟩, by simp [S.hr_t.le]⟩, S.hΦfl_0⟩,
    ⟨WithLp.toLp 2 ![1, 0], ⟨⟨by change -S.δ_s ≤ 1; linarith [S.hδ_s], by change (1 : ℝ) ≤ 1 + S.δ_s; linarith [S.hδ_s]⟩, by change |(0 : ℝ)| ≤ S.r_t; simpa using S.hr_t.le⟩, S.hΦfl_1⟩,
    hr_out_pos, hr_out_le, hpc_img.trans hUtube_sub,
    hr_sep_C_disj.mono_left (Set.image_mono (Set.image_mono (Set.prod_mono_right
      (Metric.ball_subset_ball (hr_out_lt_sep.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))))))),
    ?_, hgm_flip_eq, S.flip_b_sign, ?_, ?_, ?_⟩
  · -- PlaneA isolation
    intro hall m ⟨⟨x₂, hx₂⟩, ⟨z, hz, hzm⟩⟩
    obtain ⟨hy_U, hsc_eq, hPA_iff⟩ := hpc_inv z; rw [hsc_eq] at hzm
    refine ⟨z, ⟨?_, hz⟩, hsc_eq.symm ▸ hzm⟩; rw [← hPA_iff]
    have hq := hpipe_to_str (hInv z) hy_U; have hb := S.hS_in_box _ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    have hann := S.hS_ann _ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    set s := S.S_str ((euc4ToEuc2Prod (hInv z)).1, ρ₀ • (euc4ToEuc2Prod (hInv z)).2)
    have h1_mem : (S.Φ_fl s.1, flipEuc2 S.flip_F s.2) ∈ K_outer ×ˢ Metric.ball (0 : Euc 2) S.r_v0_raw := by
      refine ⟨hK_arc_sub_outer ⟨s.1, ⟨⟨hb.1.le, hb.2.1.le⟩, hb.2.2.1.le⟩, rfl⟩, ?_⟩
      rw [mem_ball_zero_iff, flipEuc2_norm]
      have hn : ‖ρ₀ • (euc4ToEuc2Prod (hInv z)).2‖ < (3 / 2) * ρ₀ := by rw [norm_smul, Real.norm_of_nonneg hρ₀_pos.le]; nlinarith [hy_U.2.2.2]
      exact (show ‖s.2‖ < r_out by dsimp only [r_out]; nlinarith [hann.2]).trans (hr_out_lt_sep.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hx2_in : x₂.1 ∈ U_outer_open := by
      by_contra hnot
      have hm_tube := Set.image_mono (Set.image_mono (Set.prod_mono_right
        (Metric.ball_subset_ball (hr_out_lt_sep.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))))))
        (hUtube_sub ⟨hInv z, hy_U, hzm⟩)
      exact Set.disjoint_left.mp (hr_sep_Fall_disj hall) hm_tube ⟨x₂, hnot, hx₂⟩
    have hEq_F : F.extMap (euc2ProdToEuc4 (S.Φ_fl s.1, flipEuc2 S.flip_F s.2)) = F.extMap (euc2ProdToEuc4 (x₂.1, 0)) :=
      hzm.trans (hx₂.symm.trans (F.extMap_eq (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
    have hs2_zero : s.2 = 0 := by
      have hfl := (Prod.mk.inj (S.hr_v0_outer_inj h1_mem ⟨hUouter_sub_Kouter hx2_in, Metric.mem_ball_self S.hr_v0_raw_pos⟩ hEq_F)).2
      have := congrArg (flipEuc2 S.flip_F) hfl; rwa [flipEuc2_involutive, flipEuc2_zero] at this
    have hann1 : S.c_low * ‖ρ₀ • (euc4ToEuc2Prod (hInv z)).2‖ ≤ 0 := by simpa [hs2_zero] using hann.1
    have hv_zero : (euc4ToEuc2Prod (hInv z)).2 = 0 :=
      smul_right_injective (Euc 2) hρ₀_pos.ne' ((norm_eq_zero.mp (by nlinarith [hann1, S.hc_low_pos, norm_nonneg (ρ₀ • (euc4ToEuc2Prod (hInv z)).2)])).trans (smul_zero _).symm)
    exact ⟨by simpa [euc4ToEuc2Prod] using congrArg (fun v : Euc 2 => v 0) hv_zero,
           by simpa [euc4ToEuc2Prod] using congrArg (fun v : Euc 2 => v 1) hv_zero⟩
  · -- Tube core injectivity
    intro x₁ hx₁ x₂ hx₂ hEq
    set u₁ : Euc 2 := ρ₀⁻¹ • ((x₁ : Euc 2) - y_D); set u₂ : Euc 2 := ρ₀⁻¹ • ((x₂ : Euc 2) - y_D)
    have hu₁_norm : ‖u₁‖ = ‖(x₁ : Euc 2) - y_D‖ / ρ₀ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ₀_pos.le), inv_mul_eq_div]
    have hu₂_norm : ‖u₂‖ = ‖(x₂ : Euc 2) - y_D‖ / ρ₀ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ₀_pos.le), inv_mul_eq_div]
    have hu₁_Icc : ‖u₁‖ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by rw [hu₁_norm, le_div_iff₀ hρ₀_pos]; linarith [hx₁.1], by rw [hu₁_norm, div_le_one hρ₀_pos]; linarith [hx₁.2]⟩
    have hu₂_Icc : ‖u₂‖ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by rw [hu₂_norm, le_div_iff₀ hρ₀_pos]; linarith [hx₂.1], by rw [hu₂_norm, div_le_one hρ₀_pos]; linarith [hx₂.2]⟩
    obtain ⟨hy₁_U, hΦ₁⟩ := htube_eq_Φ u₁ hu₁_Icc.1 hu₁_Icc.2
    obtain ⟨hy₂_U, hΦ₂⟩ := htube_eq_Φ u₂ hu₂_Icc.1 hu₂_Icc.2
    change pipeChart.scaledEmbed (modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0))) = pipeChart.scaledEmbed (modelFramedTube4D η (euc2ProdToEuc4 (u₂, 0))) at hEq
    rw [hΦ₁, hΦ₂] at hEq
    have hmt_eq := hΦ_pipe_inj hy₁_U hy₂_U hEq
    have hS_eq : tubeProfileS ‖u₁‖ = tubeProfileS ‖u₂‖ := by simpa [modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1 0) hmt_eq
    have hvec_eq : (tubeProfileR ‖u₁‖ / ‖u₁‖) • u₁ = (tubeProfileR ‖u₂‖ / ‖u₂‖) • u₂ := by simpa [modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hmt_eq
    have hR1_pos : 0 < tubeProfileR ‖u₁‖ := by linarith [tubeProfileR_ge_half hu₁_Icc.1 hu₁_Icc.2]
    have hR2_pos : 0 < tubeProfileR ‖u₂‖ := by linarith [tubeProfileR_ge_half hu₂_Icc.1 hu₂_Icc.2]
    have hR_eq : tubeProfileR ‖u₁‖ = tubeProfileR ‖u₂‖ := by
      have hn := congrArg norm hvec_eq
      rw [norm_smul (tubeProfileR ‖u₁‖ / ‖u₁‖) u₁, norm_smul (tubeProfileR ‖u₂‖ / ‖u₂‖) u₂,
        Real.norm_of_nonneg (div_pos hR1_pos (by linarith [hu₁_Icc.1])).le,
        Real.norm_of_nonneg (div_pos hR2_pos (by linarith [hu₂_Icc.1])).le,
        div_mul_cancel₀ _ (by linarith [hu₁_Icc.1] : ‖u₁‖ ≠ 0), div_mul_cancel₀ _ (by linarith [hu₂_Icc.1] : ‖u₂‖ ≠ 0)] at hn; exact hn
    have hnorm_eq := tubeProfile_injOn hu₁_Icc hu₂_Icc (Prod.ext hS_eq hR_eq)
    rw [hR_eq, hnorm_eq] at hvec_eq
    exact Subtype.ext (sub_left_inj.mp (smul_right_injective (Euc 2) (inv_ne_zero hρ₀_pos.ne')
      (smul_right_injective (Euc 2) (div_pos hR2_pos (by linarith [hu₂_Icc.1])).ne' hvec_eq)))
  · -- Tube core disjoint from outer `D.core`
    intro x₁ x₂ hx₁_lo hx₁_hi hx₂_lo hEq
    set u₁ : Euc 2 := ρ₀⁻¹ • ((x₁ : Euc 2) - y_D)
    have hu₁_norm : ‖u₁‖ = ‖(x₁ : Euc 2) - y_D‖ / ρ₀ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ₀_pos.le), inv_mul_eq_div]
    have hu₁_Icc : ‖u₁‖ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by rw [hu₁_norm, le_div_iff₀ hρ₀_pos]; linarith, by rw [hu₁_norm, div_le_one hρ₀_pos]; linarith⟩
    obtain ⟨hy₁_U, hΦ₁⟩ := htube_eq_Φ u₁ hu₁_Icc.1 hu₁_Icc.2
    change pipeChart.scaledEmbed (modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0))) = D.core x₂ at hEq; rw [hΦ₁] at hEq
    by_cases hnear : ‖(x₂ : Euc 2) - y_D‖ < 2 * S.ρ_str
    · have hD2_eq : D.core x₂ = Ξ_str (0, (x₂ : Euc 2) - y_D) := by
        rw [← discCoreMap4D_eq_core D x₂]
        have h := (S.hΞ_str_0 ((x₂ : Euc 2) - y_D) (hnear.trans S.h2ρ_str_α)).symm
        rwa [add_sub_cancel] at h
      rw [hD2_eq] at hEq
      have hq₂_U : ((0 : Euc 2), (x₂ : Euc 2) - y_D) ∈ U_str :=
        ⟨by simp; linarith [S.hδ_s], by simp; linarith [S.hδ_s], by simp [S.hr_t], hnear⟩
      have hpair := hΞ_str_inj (hpipe_to_str _ hy₁_U) hq₂_U hEq
      have hS0 : tubeProfileS ‖u₁‖ = 0 := by simpa [modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun v : Euc 2 => v 0) (Prod.mk.inj hpair).1
      have hu₁_ge15 : 15 / 16 ≤ ‖u₁‖ := by
        by_contra hlt; push Not at hlt
        have h1 : Real.smoothTransition ((8 / 3 : ℝ) * (‖u₁‖ - 9 / 16)) < 1 := by
          by_cases h9 : ‖u₁‖ ≤ 9 / 16
          · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
          · push Not at h9
            have hst := strictMonoOn_of_deriv_pos (convex_Icc 0 1) (Real.smoothTransition.contDiff (n := 1)).continuous.continuousOn
              fun t ht => by rw [interior_Icc] at ht; exact deriv_smoothTransition_pos ht.1 ht.2
            have hlt' := hst ⟨by linarith, by linarith⟩ ⟨zero_le_one, le_rfl⟩ (by linarith : (8 / 3 : ℝ) * (‖u₁‖ - 9 / 16) < 1)
            rwa [Real.smoothTransition.one_of_one_le le_rfl] at hlt'
        unfold tubeProfileS at hS0; linarith
      have h2 := (Prod.mk.inj hpair).2
      simp only [modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, zero_mul, add_zero] at h2
      rw [tubeProfileR_on_right hu₁_ge15, div_self (by linarith [hu₁_Icc.1]), one_smul] at h2
      dsimp only [u₁] at h2; rw [smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul] at h2
      rw [h2] at hx₁_hi; linarith
    · push Not at hnear
      exact Set.disjoint_left.mp hr_sep_D_disj
        (Set.image_mono (Set.image_mono (Set.prod_mono_right (Metric.ball_subset_ball (hr_out_lt_sep.le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))))))
          (hUtube_sub ⟨modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0)), hy₁_U, hEq⟩)) ⟨x₂, hnear, rfl⟩
  · -- Tube core disjoint from inner dual cap
    intro x₁ x₂ hx₁_lo hx₁_hi hx₂_lt hEq
    set u₁ : Euc 2 := ρ₀⁻¹ • ((x₁ : Euc 2) - y_D)
    have hu₁_norm : ‖u₁‖ = ‖(x₁ : Euc 2) - y_D‖ / ρ₀ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ₀_pos.le), inv_mul_eq_div]
    have hu₁_Icc : ‖u₁‖ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by rw [hu₁_norm, le_div_iff₀ hρ₀_pos]; linarith, by rw [hu₁_norm, div_le_one hρ₀_pos]; linarith⟩
    obtain ⟨hy₁_U, hΦ₁⟩ := htube_eq_Φ u₁ hu₁_Icc.1 hu₁_Icc.2
    set v₂ : Euc 2 := flipEuc2 S.flip_b ((2 * (ρ₀ / 4))⁻¹ • (ρ₀⁻¹ • ((x₂ : Euc 2) - y_D)))
    let w₂ : SphereS2 := ⟨sphereReflectTo u_g (sphereS2HemisphereMinus v₂), sphereReflectTo_mem_sphere u_g (sphereS2HemisphereMinus_mem_sphere _)⟩
    have hgm_w2 : g_m.core ⟨swarmW04CSpherePt T (x₂ : Euc 2), sphereReflectTo_mem_sphere T.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩ = g.core w₂ := by
      rw [hgm_flip_eq]; congr 1; exact Subtype.ext (swarmW12SphereFlipCLM_minus u_g S.flip_b _)
    rw [hgm_w2] at hEq
    change pipeChart.scaledEmbed (modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0))) = g.core w₂ at hEq; rw [hΦ₁] at hEq
    have hv₂_lt : ‖v₂‖ < 1 / ρ₀ := by
      dsimp only [v₂]; rw [flipEuc2_norm, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), Real.norm_of_nonneg (inv_nonneg.mpr hρ₀_pos.le)]
      have h1 : (2 * (ρ₀ / 4))⁻¹ * (ρ₀⁻¹ * ‖(x₂ : Euc 2) - y_D‖) = 2 * ‖(x₂ : Euc 2) - y_D‖ / ρ₀ ^ 2 := by field_simp [hρ₀_pos.ne']; ring
      rw [h1, div_lt_div_iff₀ (by positivity) hρ₀_pos]; nlinarith
    have hw₂_z : (sphereReflectTo u_g w₂.1) 2 = (‖v₂‖ ^ 2 - 1) / (‖v₂‖ ^ 2 + 1) := by
      rw [show sphereReflectTo u_g w₂.1 = sphereS2HemisphereMinus v₂ from sphereReflectTo_involutive u_g _]
      have hv_sq : v₂ 0 ^ 2 + v₂ 1 ^ 2 = ‖v₂‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      change (v₂ 0 ^ 2 + v₂ 1 ^ 2 - 1) / stereoDenom v₂ = _; unfold stereoDenom; rw [add_assoc, hv_sq]; ring_nf
    by_cases hfar : (sphereReflectTo u_g w₂.1) 2 ≤ c_g_cut
    · exact Set.disjoint_left.mp hr_sep_g_disj
        (Set.image_mono (Set.image_mono (Set.prod_mono_right (Metric.ball_subset_ball (hr_out_lt_sep.le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))))))
          (hUtube_sub ⟨modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0)), hy₁_U, hEq⟩)) ⟨w₂, hfar, rfl⟩
    · push Not at hfar
      have hm_pos : 0 < min (1 / 2) S.ρ_str := lt_min (by norm_num) S.hρ_str_pos
      have hm_le_half : min (1 / 2) S.ρ_str ≤ 1 / 2 := min_le_left _ _
      have hcut_pos : 0 < c_g_cut := by dsimp only [c_g_cut]; rw [div_pos_iff_of_pos_right (by positivity)]; nlinarith
      have hv₂_gt1 : 1 < ‖v₂‖ := by
        rw [hw₂_z] at hfar
        have hgt0 : 0 < (‖v₂‖ ^ 2 - 1) / (‖v₂‖ ^ 2 + 1) := hcut_pos.trans hfar
        rw [div_pos_iff_of_pos_right (by positivity)] at hgt0; nlinarith [norm_nonneg v₂]
      set q : Euc 2 := flipEuc2 S.flip_b ((‖v₂‖ ^ 2)⁻¹ • v₂)
      have hq_norm : ‖q‖ = ‖v₂‖⁻¹ := by
        dsimp only [q]; rw [flipEuc2_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
        field_simp [(show 0 < ‖v₂‖ by linarith).ne']
      have hq_gt_ρ₀ : ρ₀ < ‖q‖ := by rw [hq_norm, ← one_div, lt_div_iff₀ (by linarith)]; linarith [(lt_div_iff₀ hρ₀_pos).mp hv₂_lt]
      have hq_lt_2str : ‖q‖ < 2 * S.ρ_str := by
        rw [hw₂_z] at hfar
        have h1 : (1 - (min (1 / 2) S.ρ_str) ^ 2) * (‖v₂‖ ^ 2 + 1) < (‖v₂‖ ^ 2 - 1) * (1 + (min (1 / 2) S.ρ_str) ^ 2) := by
          dsimp only [c_g_cut] at hfar; rwa [div_lt_div_iff₀ (by positivity) (by positivity)] at hfar
        have h2 : 1 < (min (1 / 2) S.ρ_str) ^ 2 * ‖v₂‖ ^ 2 := by nlinarith
        have h3 : 1 < min (1 / 2) S.ρ_str * ‖v₂‖ := by
          have hsq : (min (1 / 2) S.ρ_str * ‖v₂‖) ^ 2 = min (1 / 2) S.ρ_str ^ 2 * ‖v₂‖ ^ 2 := by ring
          nlinarith [mul_pos hm_pos (show 0 < ‖v₂‖ by linarith)]
        have h4 : ‖q‖ < min (1 / 2) S.ρ_str := by rw [hq_norm, inv_lt_iff_one_lt_mul₀ (by linarith)]; linarith
        linarith [min_le_right (1 / 2 : ℝ) S.ρ_str, S.hρ_str_pos]
      have hw₂_eq_plus : w₂.1 = sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 S.flip_b q)) := by
        change sphereReflectTo u_g (sphereS2HemisphereMinus v₂) = _; congr 1; dsimp only [q]; rw [flipEuc2_involutive]
        have h1 := sphereS2HemisphereMinus_eq_plus_inv false (latR := 1 / 2) (by norm_num)
          (norm_pos_iff.mp (by linarith : 0 < ‖v₂‖))
        simp only [flipEuc2, Bool.false_eq_true, ↓reduceIte] at h1
        rw [show (2 * (1 / 2 : ℝ))⁻¹ • v₂ = v₂ by norm_num,
          show (4 * (1 / 2 : ℝ)) • (((1 / (2 * ‖v₂‖ ^ 2)) : ℝ) • v₂) = (‖v₂‖ ^ 2)⁻¹ • v₂ by rw [smul_smul]; congr 1; field_simp [(show 0 < ‖v₂‖ by linarith).ne']; ring] at h1
        exact h1
      have hg_eq : g.core w₂ = Ξ_str (WithLp.toLp 2 ![1, 0], q) := by
        change g.framing (w₂, ⟨0, mem_closedBall_self zero_le_one⟩) = _
        rw [← g.extMap_eq w₂ ⟨0, mem_closedBall_self zero_le_one⟩, hw₂_eq_plus]
        exact (S.hΞ_str_1 q (hq_lt_2str.trans S.h2ρ_str_α)).symm
      rw [hg_eq] at hEq
      have hq₂_U : (WithLp.toLp 2 ![1, 0], q) ∈ U_str :=
        ⟨by change -S.δ_s / 2 < 1; linarith [S.hδ_s], by change (1 : ℝ) < 1 + S.δ_s / 2; linarith [S.hδ_s],
         by change |(0 : ℝ)| < S.r_t / 2; simpa using S.hr_t, hq_lt_2str⟩
      have hpair := hΞ_str_inj (hpipe_to_str _ hy₁_U) hq₂_U hEq
      have hS1 : tubeProfileS ‖u₁‖ = 1 := by simpa [modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun v : Euc 2 => v 0) (Prod.mk.inj hpair).1
      have hu₁_le9 : ‖u₁‖ ≤ 9 / 16 := by
        by_contra hgt; push Not at hgt
        have h1 : 0 < Real.smoothTransition ((8 / 3 : ℝ) * (‖u₁‖ - 9 / 16)) := Real.smoothTransition.pos_of_pos (by linarith)
        unfold tubeProfileS at hS1; linarith
      have h2 := (Prod.mk.inj hpair).2
      simp only [modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, zero_mul, add_zero] at h2
      have hR_le : tubeProfileR ‖u₁‖ ≤ 1 := tubeProfileR_le_one hu₁_Icc.1 hu₁_Icc.2
      have hR_pos : 0 < tubeProfileR ‖u₁‖ := by linarith [tubeProfileR_ge_half hu₁_Icc.1 hu₁_Icc.2]
      have hq_le : ‖q‖ ≤ ρ₀ := by
        rw [← h2, norm_smul ρ₀, norm_smul (tubeProfileR ‖u₁‖ / ‖u₁‖) u₁, Real.norm_of_nonneg hρ₀_pos.le,
          Real.norm_of_nonneg (div_pos hR_pos (by linarith [hu₁_Icc.1])).le, div_mul_cancel₀ _ (by linarith [hu₁_Icc.1] : ‖u₁‖ ≠ 0)]
        nlinarith
      linarith

end SignedCleanPipe

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_exists_signed_clean_pipeData_along_arc
