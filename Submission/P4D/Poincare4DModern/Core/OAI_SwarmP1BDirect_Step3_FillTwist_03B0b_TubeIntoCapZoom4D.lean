import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03B0a_PuncturedCapZoom4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Guiding-Arc Tubing into Punctured-Meridian Cap with Explicit Zoom
(`OAI_SwarmP1BDirect_Step3_FillTwist_03B0b_TubeIntoCapZoom4D`)

Thin surgical wrapper around `disc_tube_along_guiding_arc_into_cap_4d` calling
`p1bStep3_exists_punctured_merid_contr_cap_with_zoom` and exporting the explicit witness
`∃ (a_z : ℝ) (ha_z : 1 ≤ a_z), D_cz = (D_contr.flipU flip_b).radZoom ha_z`, enabling exact
sign-sum algebra for tubing when `D` intersects `D_contr` and `D_merid` transversely.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Topology Manifold ContDiff BigOperators

section GuidingArcTubeMainZoom

/-- Open-base variant of `align_disc_framing_locally`: preserves `{p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}`
(instead of only `handleInterior`), directly supplying `SmoothCap4D.open_disj_bdy` and open-base disjointness. -/
private lemma align_disc_framing_locally_openBase_zoom
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (x₀ : Euc 2) {R r_w : ℝ} (hR : 0 < R) (hr_w : 0 < r_w)
    (hball_open : Metric.ball x₀ R ⊆ OpenD2)
    (H : Euc 2 × Euc 2 → Euc 2 × Euc 2)
    (hH_cd : ContDiffOn ℝ ∞ H (Metric.ball x₀ (2 * R) ×ˢ Metric.ball 0 (2 * r_w)))
    (hH_core : ∀ x ∈ Metric.ball x₀ (2 * R), H (x, 0) = (x, 0))
    {a b_m c d : ℝ} (hdet : 0 < a * d - b_m * c)
    (hH_lin : ∀ v : Euc 2, fderiv ℝ (fun w : Euc 2 => (H (x₀, w)).2) 0 v =
      WithLp.toLp 2 ![a * v 0 + b_m * v 1, c * v 0 + d * v 1]) :
    ∃ (ρ_D σ_D : ℝ), 0 < ρ_D ∧ ρ_D < R / 6 ∧ 0 < σ_D ∧ σ_D ≤ 1 ∧ 2 * σ_D < r_w ∧
      ∀ η : ℝ, 0 < η → η ≤ σ_D →
        ∃ D_al : CInfFramedDisc b,
          D_al.core = D.core ∧
          (∀ p : StandardHandle, Function.Bijective
            (fderiv ℝ (chartAt Euc4 (D_al.extMap (handleToEuc4 p)) ∘ D_al.extMap) (handleToEuc4 p))) ∧
          (∀ x w : Euc 2, 5 * ρ_D ≤ ‖x - x₀‖ →
            D_al.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, w))) ∧
          (∀ x w : Euc 2, ‖x - x₀‖ ≤ ρ_D → ‖w‖ ^ 2 ≤ 2 →
            D_al.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (H (x, η • w)))) ∧
          Set.range D_al.framing ⊆ Set.range D.framing ∧
          D_al.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
            D.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  obtain ⟨ρ_D, σ_D, hρ_pos, hρ_lt, hσ_pos, hσ_le1, hσ_rw, hinterp⟩ :=
    exists_3ring_framing_interp x₀ hR hr_w H hH_cd hH_core
      (gl2PosPath a b_m c d)
      (gl2PosPath_contDiff a b_m c d)
      (gl2PosPath_linear a b_m c d)
      (fun t ht v => gl2PosPath_zero_of_nonpos a b_m c d ht v)
      (fun t ht v => by rw [gl2PosPath_one_of_one_le hdet ht v, hH_lin v])
      (gl2PosPath_bijective hdet)
  refine ⟨ρ_D, σ_D, hρ_pos, hρ_lt, hσ_pos, hσ_le1, hσ_rw, fun η hη_pos hη_le => ?_⟩
  obtain ⟨Φ, hΦ_cd, hΦ_core, hΦ_out, hΦ_in, hΦ_bd, hΦ_bij⟩ := hinterp η hη_pos hη_le
  let Ψ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ (euc4ToEuc2Prod z))
  have hΨ_cd : ContDiff ℝ ∞ Ψ := euc4ProdCLE.symm.contDiff.comp (hΦ_cd.comp euc4ProdCLE.contDiff)
  have hΨ_mem_SH : ∀ p : StandardHandle, ∃ q : StandardHandle,
      Ψ (handleToEuc4 p) = handleToEuc4 q ∧ ((p.1 : Euc2) ∈ OpenD2 → (q.1 : Euc2) ∈ OpenD2) := by
    intro p
    have hΦp : Ψ (handleToEuc4 p) = euc2ProdToEuc4 (Φ (p.1.1, p.2.1)) := by
      dsimp only [Ψ, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    by_cases h5 : 5 * ρ_D ≤ ‖p.1.1 - x₀‖
    · exact ⟨p, by rw [hΦp, hΦ_out p.1.1 p.2.1 h5]; rfl, id⟩
    · push Not at h5
      have hp2 : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      have hbd := hΦ_bd p.1.1 p.2.1 h5.le hp2
      have h1_open : (Φ (p.1.1, p.2.1)).1 ∈ OpenD2 :=
        hball_open (Metric.ball_subset_ball (by linarith) hbd.1)
      have h1_cl : (Φ (p.1.1, p.2.1)).1 ∈ ClosedD2 := Metric.ball_subset_closedBall h1_open
      have h2_cl : (Φ (p.1.1, p.2.1)).2 ∈ ClosedD2 :=
        mem_closedBall_zero_iff.mpr (hbd.2.trans (max_le (by norm_num) hp2))
      exact ⟨(⟨(Φ (p.1.1, p.2.1)).1, h1_cl⟩, ⟨(Φ (p.1.1, p.2.1)).2, h2_cl⟩), hΦp, fun _ => h1_open⟩
  let extM : Euc4 → M := D.extMap ∘ Ψ
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM := D.contMDiff_extMap.comp hΨ_cd.contMDiff
  have hext_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := by
    intro p
    obtain ⟨q, hq, _⟩ := hΨ_mem_SH p
    have hval : extM (handleToEuc4 p) = D.extMap (handleToEuc4 q) := by
      change D.extMap (Ψ (handleToEuc4 p)) = D.extMap (handleToEuc4 q); rw [hq]
    let c := chartAt Euc4 (extM (handleToEuc4 p))
    have hc_max : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hD_diff : DifferentiableAt ℝ (c ∘ D.extMap) (Ψ (handleToEuc4 p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _))).comp
          (Ψ (handleToEuc4 p)) D.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hchain : fderiv ℝ (c ∘ extM) (handleToEuc4 p) =
        (fderiv ℝ (c ∘ D.extMap) (Ψ (handleToEuc4 p))).comp (fderiv ℝ Ψ (handleToEuc4 p)) :=
      fderiv_comp (handleToEuc4 p) hD_diff (hΨ_cd.differentiable (by simp) _)
    rw [hchain]
    have h1_bij : Function.Bijective (fderiv ℝ (c ∘ D.extMap) (Ψ (handleToEuc4 p))) := by
      rw [hq]; simpa [c, hval] using hD_bij q
    have h2_bij : Function.Bijective (fderiv ℝ Ψ (handleToEuc4 p)) := by
      have hΨ_fd : fderiv ℝ Ψ (handleToEuc4 p) =
          (euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
            ((fderiv ℝ Φ (p.1.1, p.2.1)).comp (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2))) := by
        have h1 := ((euc4ProdCLE.symm.hasFDerivAt.comp (handleToEuc4 p)
          (((hΦ_cd.differentiable (by simp) _).hasFDerivAt).comp (handleToEuc4 p) euc4ProdCLE.hasFDerivAt))).fderiv
        have hpeq : euc4ProdCLE (handleToEuc4 p) = (p.1.1, p.2.1) := euc4ToEuc2Prod_euc2ProdToEuc4 _
        rw [hpeq] at h1; exact h1
      rw [hΨ_fd]
      exact euc4ProdCLE.symm.bijective.comp
        ((hΦ_bij p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).comp euc4ProdCLE.bijective)
    exact h1_bij.comp h2_bij
  have hrange_sub : Set.range (fun p : StandardHandle => extM (handleToEuc4 p)) ⊆ Set.range D.framing := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq, _⟩ := hΨ_mem_SH p
    exact ⟨q, by change D.framing q = D.extMap (Ψ (handleToEuc4 p)); rw [hq, D.extMap_eq q]⟩
  have hhandle_cont : Continuous handleToEuc4 :=
    continuous_euc2ProdToEuc4.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hhandle_inj : Function.Injective handleToEuc4 := fun p₁ p₂ hEq => by
    have h1 := congrArg euc4ToEuc2Prod hEq
    rw [handleToEuc4, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (Subtype.ext (congrArg Prod.snd h1))
  let D_al : CInfFramedDisc b :=
    { framing := ⟨fun p => extM (handleToEuc4 p), hext_sm.continuous.comp hhandle_cont⟩
      agrees_boundary := fun p => by
        have hx1 : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        have h5 : 5 * ρ_D ≤ ‖p.1.1.1 - x₀‖ := by
          by_contra hlt; push Not at hlt
          have hmem : p.1.1.1 ∈ OpenD2 := hball_open (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
          rw [OpenD2, mem_ball_zero_iff] at hmem; linarith
        change D.extMap (euc2ProdToEuc4 (Φ (euc4ToEuc2Prod (handleToEuc4 p.1)))) = b.map p
        rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hΦ_out p.1.1.1 p.1.2.1 h5]
        exact (D.extMap_eq p.1).trans (D.agrees_boundary p)
      disjoint_K := D.disjoint_K.mono_left hrange_sub
      locally_injective := fun p => by
        obtain ⟨U, hU, hU_inj⟩ := locally_inj_of_bijective_fderiv hext_sm.contMDiffAt (hext_bij p)
        refine ⟨handleToEuc4 ⁻¹' U, hhandle_cont.continuousAt.preimage_mem_nhds hU,
          fun p₁ hp₁ p₂ hp₂ hEq => hhandle_inj (hU_inj hp₁ hp₂ hEq)⟩
      extMap := extM
      contMDiff_extMap := hext_sm
      extMap_eq := fun _ => rfl }
  refine ⟨D_al, ?_, hext_bij, ?_, ?_, hrange_sub, ?_⟩
  · ext x
    change D.extMap (euc2ProdToEuc4 (Φ (euc4ToEuc2Prod (handleToEuc4 (x, ⟨0, _⟩))))) = D.core x
    rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hΦ_core x.1]
    exact D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  · intro x w hx
    change D.extMap (euc2ProdToEuc4 (Φ (euc4ToEuc2Prod (euc2ProdToEuc4 (x, w))))) = D.extMap (euc2ProdToEuc4 (x, w))
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦ_out x w hx]
  · intro x w hx hw
    change D.extMap (euc2ProdToEuc4 (Φ (euc4ToEuc2Prod (euc2ProdToEuc4 (x, w))))) = D.extMap (euc2ProdToEuc4 (H (x, η • w)))
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦ_in x w hx hw]
  · rintro _ ⟨p, hp_open, rfl⟩
    obtain ⟨q, hq, hq_open⟩ := hΨ_mem_SH p
    exact ⟨q, hq_open hp_open, by change D.framing q = D.extMap (Ψ (handleToEuc4 p)); rw [hq, D.extMap_eq q]⟩

set_option maxHeartbeats 2400000 in
/-- **Master Guiding-Arc Tubing into Punctured-Meridian + Contraction Cap (`disc_tube_along_guiding_arc_into_cap_4d`)**:
Pure `SmoothCap4D`-only counterpart of `disc_tube_along_guiding_arc_4d` (zero `CInfFramedSphere` / `π₂(M)`!).
Given a guiding disc `F`, a target cap `D : SmoothCap4D b_D` hitting `F` transversely at `(y_D, x_start)`,
and a meridian+contraction pair `(D_merid, D_contr : SmoothCap4D b_merid)` where `D_merid` is embedded and
hits `F` transversely at `(0, x_end)` and `D_contr` is transverse/finite/triple-free/balanced:
produces a regular tubed disc `D' : CInfFramedDisc b_D` together with exact 3-zone core formulas,
exact 5-ring Zone-3 decomposition, global tube disjointness, and the EXACT orientation-sign identity
`(if flip_b then -1 else 1) = manifoldTransverseSign4D orient F D x_start y_D * manifoldTransverseSign4D orient F D_merid x_end 0`! -/
theorem p1bStep3_disc_tube_along_guiding_arc_into_cap_with_zoom
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F b_D b_merid : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (D : SmoothCap4D b_D)
    (D_merid : SmoothCap4D b_merid) (hM_inj : Function.Injective D_merid.disc.framing)
    (D_contr : SmoothCap4D b_merid)
    (hC_disj_M : Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
    (hC_transv : ∀ x y : ClosedD2, x ≠ y → D_contr.disc.core x = D_contr.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_contr.disc) (discCoreMap4D D_contr.disc) x.1 y.1 ≠ 0)
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite)
    (hC_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_contr.disc.core x = D_contr.disc.core y → D_contr.disc.core x ≠ D_contr.disc.core z)
    (hC_bal : discSelfInterSignSum orient D_contr.disc = 0)
    {x_start x_end : Euc 2} (hx_start : x_start ∈ OpenD2) (hx_end : x_end ∈ OpenD2) (hx_ne : x_start ≠ x_end)
    {Z : Set (Euc 2)} (hZ_fin : Z.Finite) (hx_start_Z : x_start ∉ Z) (hx_end_Z : x_end ∉ Z)
    {y_D : Euc 2} (hy_D : y_D ∈ OpenD2)
    (hDF_eq : discCoreMap4D D.disc y_D = discCoreMap4D F x_start)
    (hDF_transv : manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D F) y_D x_start ≠ 0)
    (hMF_eq : discCoreMap4D D_merid.disc 0 = discCoreMap4D F x_end)
    (hMF_transv : manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D_merid.disc) x_end 0 ≠ 0)
    (hF_arc_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z → discCoreMap4D F x₁ = discCoreMap4D F x₂ → x₁ = x₂)
    (hF_no_self : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁)
    (hD_avoid_arc : ∀ x : ClosedD2, D.disc.core x ∈ discCoreMap4D F '' (OpenD2 \ Z) → x.1 = y_D)
    (hM_only : ∀ w : ClosedD2, D_merid.disc.core w ∈ discCoreMap4D F '' (OpenD2 \ Z) → w.1 = 0)
    (hM_col_avoid_arc : Disjoint (D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
      (discCoreMap4D F '' (OpenD2 \ Z)))
    (hC_avoid_arc : Disjoint (Set.range D_contr.disc.core) (discCoreMap4D F '' (OpenD2 \ Z)))
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bdy : Set.range b_merid.map ⊆ V_seam) (hVseam_K : Disjoint V_seam K)
    (hBdy_avoid_arc : Disjoint (Set.range b_merid.map) (discCoreMap4D F '' (OpenD2 \ Z)))
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) C_avoid)
    (hBdy_avoid_C : Disjoint (Set.range b_merid.map) C_avoid)
    {r_tube_max ρ_cap : ℝ} (hr_tube_max : 0 < r_tube_max) (hρ_cap : 0 < ρ_cap) :
    ∃ (D' : CInfFramedDisc b_D) (flip_b : Bool) (D_cz : SmoothCap4D (b_merid.flipU flip_b))
      (F_cap : Euc4 → M) (ρ₀ δ_s r_in r_out : ℝ) (K_arc : Set (Euc 2)) (U_tube V_s0 : Set M),
      0 < ρ₀ ∧ ρ₀ ≤ min ρ_cap (1 / 4) ∧ Metric.closedBall y_D ρ₀ ⊆ OpenD2 ∧
      0 < δ_s ∧ δ_s ≤ 1 / 8 ∧
      0 < r_in ∧ r_in < r_out ∧ r_out ≤ min 1 r_tube_max ∧
      IsCompact K_arc ∧ K_arc ⊆ OpenD2 \ Z ∧ x_start ∈ K_arc ∧ x_end ∈ K_arc ∧
      U_tube ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) ∧
      Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out))) C_avoid ∧
      IsOpen V_s0 ∧ V_s0 ⊆ V_seam ∧ Set.range b_merid.map ⊆ V_s0 ∧ Disjoint V_s0 C_avoid ∧ Disjoint U_tube V_s0 ∧
      ((if flip_b then (-1 : ℤ) else 1) =
        manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D.disc) x_start y_D *
          manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D_merid.disc) x_end 0) ∧
      (∃ (a_z : ℝ) (ha_z : 1 ≤ a_z), D_cz = (D_contr.flipU flip_b).radZoom ha_z) ∧
      Set.range D_cz.disc.framing = Set.range D_contr.disc.framing ∧
      Set.range D_cz.disc.core = Set.range D_contr.disc.core ∧
      (∀ x y : ClosedD2, x ≠ y → D_cz.disc.core x = D_cz.disc.core y →
        ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2 ∧
        manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc) (discCoreMap4D D_cz.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_cz.disc.core p.1 = D_cz.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_cz.disc.core x = D_cz.disc.core y → D_cz.disc.core x ≠ D_cz.disc.core z) ∧
      discSelfInterSignSum orient D_cz.disc = 0 ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ x : ClosedD2, ρ₀ ≤ ‖(x : Euc 2) - y_D‖ → D'.core x = D.disc.core x) ∧
      (∀ x : Euc 2, x ∈ OpenD2 → ρ₀ < ‖x - y_D‖ → discCoreMap4D D' =ᶠ[𝓝 x] discCoreMap4D D.disc) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀ →
        D'.core x = F_cap (euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D), 0))) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) →
        D'.core x = discCoreMap4D D_cz.disc (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D)))) ∧
      (∀ x : Euc 2, ‖x - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) →
        discCoreMap4D D' =ᶠ[𝓝 x] fun q => discCoreMap4D D_cz.disc (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q - y_D)))) ∧
      (∀ x : ClosedD2, (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) ≤ ‖(x : Euc 2) - y_D‖ → ‖(x : Euc 2) - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2 →
        D'.core x ∈ V_s0) ∧
      (∀ x : ClosedD2, 1 / 2 * ρ₀ ^ 2 ≤ ‖(x : Euc 2) - y_D‖ → ‖(x : Euc 2) - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2 →
        D'.core x ∈ D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) ∧
      (∀ x : ClosedD2, 5 / 8 * ρ₀ ^ 2 ≤ ‖(x : Euc 2) - y_D‖ → ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀ →
        D'.core x = discCoreMap4D D_merid.disc (flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D))))) ∧
      (∀ x : Euc 2, 5 / 8 * ρ₀ ^ 2 < ‖x - y_D‖ → ‖x - y_D‖ < 1 / 2 * ρ₀ →
        discCoreMap4D D' =ᶠ[𝓝 x] fun q =>
          discCoreMap4D D_merid.disc (flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (q - y_D))))) ∧
      Set.InjOn D'.core {x : ClosedD2 | 1 / 4 * ρ₀ ^ 2 ≤ ‖(x : Euc 2) - y_D‖ ∧ ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀} ∧
      Disjoint (D'.core '' {x : ClosedD2 | ‖(x : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2})
        (D'.core '' {x : ClosedD2 | 1 / 4 * ρ₀ ^ 2 ≤ ‖(x : Euc 2) - y_D‖ ∧ ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀}) ∧
      Set.InjOn D'.core {x : ClosedD2 | 1 / 2 * ρ₀ ≤ ‖(x : Euc 2) - y_D‖ ∧ ‖(x : Euc 2) - y_D‖ < ρ₀} ∧
      (∀ x : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(x : Euc 2) - y_D‖ → ‖(x : Euc 2) - y_D‖ < ρ₀ → D'.core x ∈ U_tube) ∧
      (∀ x₁ x₂ : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < ρ₀ →
        ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖ → D'.core x₁ ≠ D.disc.core x₂) ∧
      (∀ x₁ x₂ : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < ρ₀ →
        ‖(x₂ : Euc 2) - y_D‖ < 1 / 2 * ρ₀ → D'.core x₁ ≠ D'.core x₂) ∧
      (∀ x₁ x₂ : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < ρ₀ →
        D'.core x₁ ≠ F.core x₂) ∧
      Set.range D'.framing ⊆ Set.range D.disc.framing ∪ U_tube ∪ Set.range D_contr.disc.framing ∪
        Set.range D_merid.disc.framing ∪ V_s0 ∧
      D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ U_tube ∪ Set.range D_contr.disc.framing ∪
        Set.range D_merid.disc.framing ∪ V_s0 ∧
      (∃ R_col : ℝ, R_col < 1 ∧ ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc2)‖ →
        D'.framing p = D.disc.framing p) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace StandardHandle := inferInstance
  -- Step 1: Guiding arc `Φ_arc` on `F`
  obtain ⟨Φ_arc, Φ_arc_inv, δ_s_raw, r_t_raw, hδ_s_raw, hr_t_raw, hΦa_cd, hΦainv_cd, hΦa_linv, hΦa_rinv, hΦa_0, hΦa_1, hΦa_rect_raw⟩ :=
    exists_poly_guiding_arc_in_openD2 hx_start hx_end hx_ne hZ_fin hx_start_Z hx_end_Z
  set δ_arc : ℝ := δ_s_raw / 2
  set r_t : ℝ := r_t_raw / 2
  have hδ_arc : 0 < δ_arc := by positivity
  have hr_t : 0 < r_t := by positivity
  have hδ_half : δ_arc = δ_s_raw / 2 := rfl
  have hr_half : r_t = r_t_raw / 2 := rfl
  have hΦa_rect : ∀ u : Euc 2, u 0 ∈ Set.Icc (-δ_arc) (1 + δ_arc) → |u 1| ≤ r_t → Φ_arc u ∈ OpenD2 ∧ Φ_arc u ∉ Z :=
    fun u hu0 hu1 => hΦa_rect_raw u ⟨by linarith only [hu0.1, hδ_half, hδ_s_raw], by linarith only [hu0.2, hδ_half, hδ_s_raw]⟩ (by linarith only [hu1, hr_half, hr_t_raw])
  have hΦa_bij : ∀ u : Euc 2, Function.Bijective (fderiv ℝ Φ_arc u) := fun u => by
    have hcomp : Φ_arc_inv ∘ Φ_arc = id := funext hΦa_linv
    have hc := fderiv_comp u (hΦainv_cd.differentiable (by simp) _) (hΦa_cd.differentiable (by simp) _)
    rw [hcomp, fderiv_id] at hc
    have hinj : Function.Injective (fderiv ℝ Φ_arc u).toLinearMap := fun v₁ v₂ hv => by
      have h1 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₁) hc
      have h2 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₂) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      have hv' : fderiv ℝ Φ_arc u v₁ = fderiv ℝ Φ_arc u v₂ := hv
      rw [h1, h2, hv']
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  -- Step 2: Local chart `e_D` of `D.disc.extMap` around `(y_D, 0)`
  obtain ⟨r_D, e_D, hr_D_pos, hr_D_half, h2rD_open, heD_max, heD_tgt, heD_src, heD_inv⟩ :=
    disc_local_core_chart_4d D.disc D.bij_fderiv hy_D
  -- Step 3: Pick `flip_t : Bool` so `D_v (e_D (F.core (Φ_arc (flip_t v)))).2 |_0` has `det > 0`
  have h0_euc2 : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) = 0 := by ext i; fin_cases i <;> rfl
  have hΦa_0' : Φ_arc 0 = x_start := by rw [← h0_euc2]; exact hΦa_0
  have hF_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D F) :=
    F.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hD_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D.disc) :=
    D.disc.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hM_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_merid.disc) :=
    D_merid.disc.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hF_diff_at : ∀ x : Euc 2, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F x) ∘ discCoreMap4D F) x := fun x => by
    let c := chartAt Euc4 (discCoreMap4D F x)
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp x hF_core_sm.contMDiffAt)).differentiableAt (by simp)
  have hD_diff_at : ∀ x : Euc 2, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D.disc x) ∘ discCoreMap4D D.disc) x := fun x => by
    let c := chartAt Euc4 (discCoreMap4D D.disc x)
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp x hD_core_sm.contMDiffAt)).differentiableAt (by simp)
  have hM_diff_at : ∀ x : Euc 2, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_merid.disc x) ∘ discCoreMap4D D_merid.disc) x := fun x => by
    let c := chartAt Euc4 (discCoreMap4D D_merid.disc x)
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp x hM_core_sm.contMDiffAt)).differentiableAt (by simp)
  have hFD_tr_arc : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_arc) (discCoreMap4D D.disc) 0 y_D ≠ 0 := by
    have hcomp := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F) (β := discCoreMap4D D.disc)
      (h := Φ_arc) (x := 0) (y := y_D) (hΦa_0' ▸ hF_diff_at x_start) (hΦa_cd.differentiable (by simp) 0)
      (det_ne_zero_of_bijective_euc2 (hΦa_bij 0))
    rw [hcomp, hΦa_0', manifoldTransverseSign4D_swap orient hDF_eq]
    intro h0; apply hDF_transv
    rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · exact h2
  have hFa_mem_eD : discCoreMap4D F (Φ_arc 0) ∈ e_D.source := by
    rw [hΦa_0', ← hDF_eq, heD_src, heD_tgt]
    exact ⟨euc2ProdToEuc4 (y_D, 0), ⟨(y_D, 0), ⟨Metric.mem_ball_self hr_D_pos, Metric.mem_ball_self hr_D_pos⟩, rfl⟩, rfl⟩
  have hD_horiz_eD : ∀ᶠ a in 𝓝 y_D, e_D (discCoreMap4D D.disc a) = euc2ProdToEuc4 (a, 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_D_pos)] with a ha
    exact (heD_inv a 0 (by rwa [Metric.mem_ball, dist_eq_norm] at ha) (by simpa using hr_D_pos)).2
  have hFa_eD_cd : ContDiffAt ℝ ∞ (e_D ∘ (discCoreMap4D F ∘ Φ_arc)) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas heD_max).contMDiffAt (e_D.open_source.mem_nhds hFa_mem_eD)).comp 0
        (hF_core_sm.comp hΦa_cd.contMDiff).contMDiffAt
  have hL_D_bij : Function.Bijective (fderiv ℝ (fun v : Euc 2 => (euc4ToEuc2Prod (e_D (discCoreMap4D F (Φ_arc v)))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_D heD_max
      (by rw [hΦa_0']; exact hDF_eq.symm) hFa_mem_eD hD_horiz_eD hFa_eD_cd
      (hF_core_sm.continuous.comp hΦa_cd.continuous).continuousAt hD_core_sm.continuous.continuousAt hFD_tr_arc
  obtain ⟨flip_t, a_D, b_D, c_D, d_D, hdet_D, hLD_mat⟩ := exists_flip_pos_det_2d _ hL_D_bij
  let Φ_fl : Euc 2 → Euc 2 := Φ_arc ∘ flipEuc2 flip_t
  let Φ_fl_inv : Euc 2 → Euc 2 := flipEuc2 flip_t ∘ Φ_arc_inv
  have hΦfl_cd : ContDiff ℝ ∞ Φ_fl := hΦa_cd.comp (flipEuc2_contDiff flip_t)
  have hΦfl_linv : ∀ u, Φ_fl_inv (Φ_fl u) = u := fun u => by
    dsimp only [Φ_fl, Φ_fl_inv, Function.comp_apply]; rw [hΦa_linv, flipEuc2_involutive]
  have hΦfl_bij : ∀ u, Function.Bijective (fderiv ℝ Φ_fl u) := fun u => by
    have hc := fderiv_comp u (hΦa_cd.differentiable (by simp) _) ((flipEuc2_contDiff flip_t).differentiable (by simp) _)
    have hfl_fd : fderiv ℝ (flipEuc2 flip_t) u = (flipEuc2CLE flip_t : Euc 2 →L[ℝ] Euc 2) :=
      (flipEuc2CLE flip_t).hasFDerivAt.fderiv
    rw [hc, hfl_fd]
    exact (hΦa_bij _).comp (flipEuc2CLE flip_t).bijective
  have hΦfl_0 : Φ_fl 0 = x_start := by dsimp only [Φ_fl, Function.comp_apply]; rw [flipEuc2_zero, hΦa_0']
  have hΦfl_1 : Φ_fl (WithLp.toLp 2 ![1, 0]) = x_end := by
    dsimp only [Φ_fl, Function.comp_apply]; rw [flipEuc2_e0]; exact hΦa_1
  have hΦfl_rect : ∀ u : Euc 2, u 0 ∈ Set.Icc (-δ_arc) (1 + δ_arc) → |u 1| ≤ r_t → Φ_fl u ∈ OpenD2 ∧ Φ_fl u ∉ Z :=
    fun u hu0 hu1 => hΦa_rect (flipEuc2 flip_t u) (by rwa [flipEuc2_apply0]) (by rwa [flipEuc2_abs1])
  -- Step 4: Build `e_box_raw`, pick `flip_F` for `α₀`, build `e_box`, pick `flip_b` for `α₁`, and prove the EXACT `flip_b` sign identity!
  let R_arc : Set (Euc 2) := {u : Euc 2 | u 0 ∈ Set.Icc (-δ_arc) (1 + δ_arc) ∧ |u 1| ≤ r_t}
  have hR_arc_cpt : IsCompact R_arc := by
    have hEq : R_arc = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        (Set.pi Set.univ fun i : Fin 2 => if i = 0 then Set.Icc (-δ_arc) (1 + δ_arc) else Set.Icc (-r_t) r_t) := by
      ext u; constructor
      · intro hu; refine ⟨fun i => u i, fun i _ => ?_, by ext i; rfl⟩
        fin_cases i
        · simpa using hu.1
        · simpa [abs_le] using hu.2
      · rintro ⟨f, hf, rfl⟩; exact ⟨by simpa using hf 0 trivial, by simpa [abs_le] using hf 1 trivial⟩
    rw [hEq]
    refine (isCompact_univ_pi fun i => ?_).image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
    fin_cases i <;> exact isCompact_Icc
  let K_arc : Set (Euc 2) := Φ_fl '' R_arc
  let R_outer : Set (Euc 2) := {u : Euc 2 | u 0 ∈ Set.Icc (-δ_s_raw) (1 + δ_s_raw) ∧ |u 1| ≤ r_t_raw}
  have hR_outer_cpt : IsCompact R_outer := by
    have hEq : R_outer = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        (Set.pi Set.univ fun i : Fin 2 => if i = 0 then Set.Icc (-δ_s_raw) (1 + δ_s_raw) else Set.Icc (-r_t_raw) r_t_raw) := by
      ext u; constructor
      · intro hu; refine ⟨fun i => u i, fun i _ => ?_, by ext i; rfl⟩
        fin_cases i
        · simpa using hu.1
        · simpa [abs_le] using hu.2
      · rintro ⟨f, hf, rfl⟩; exact ⟨by simpa using hf 0 trivial, by simpa [abs_le] using hf 1 trivial⟩
    rw [hEq]
    refine (isCompact_univ_pi fun i => ?_).image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
    fin_cases i <;> exact isCompact_Icc
  let K_outer : Set (Euc 2) := Φ_fl '' R_outer
  have hK_outer_cpt : IsCompact K_outer := hR_outer_cpt.image hΦfl_cd.continuous
  have hK_outer_sub : K_outer ⊆ OpenD2 \ Z := by
    rintro _ ⟨u, hu, rfl⟩
    exact hΦa_rect_raw (flipEuc2 flip_t u) (by rw [flipEuc2_apply0]; exact hu.1) (by rw [flipEuc2_abs1]; exact hu.2)
  have hK_arc_cpt : IsCompact K_arc := hR_arc_cpt.image hΦfl_cd.continuous
  have hK_arc_sub_outer : K_arc ⊆ K_outer := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, ⟨⟨by linarith only [hu.1.1, hδ_half, hδ_s_raw], by linarith only [hu.1.2, hδ_half, hδ_s_raw]⟩, by linarith only [hu.2, hr_half, hr_t_raw]⟩, rfl⟩
  have hK_arc_sub : K_arc ⊆ OpenD2 \ Z := hK_arc_sub_outer.trans hK_outer_sub
  obtain ⟨r_v0_raw, hr_v0_raw_pos, hr_v0_raw_le_half, hr_v0_outer_inj_raw⟩ :=
    disc_extMap_injOn_compact_core_nbhd F hK_outer_cpt (fun x hx => (hK_outer_sub hx).1)
      (fun x₁ hx₁ x₂ hx₂ hEq => hF_arc_inj x₁ x₂ (hK_outer_sub hx₁) (hK_outer_sub hx₂) hEq)
  have hr_v0_outer_inj : Set.InjOn (fun p : Euc 2 × Euc 2 => F.extMap (euc2ProdToEuc4 p)) (K_outer ×ˢ Metric.ball (0 : Euc 2) r_v0_raw) :=
    fun p₁ hp₁ p₂ hp₂ hEq => by
      have h := hr_v0_outer_inj_raw p₁.1 hp₁.1 p₂.1 hp₂.1 p₁.2 p₂.2
        (mem_ball_zero_iff.mp hp₁.2) (mem_ball_zero_iff.mp hp₂.2) hEq
      exact Prod.ext h.1 h.2
  have hr_v0_inj : Set.InjOn (fun p : Euc 2 × Euc 2 => F.extMap (euc2ProdToEuc4 p)) (K_arc ×ˢ Metric.ball (0 : Euc 2) r_v0_raw) :=
    hr_v0_outer_inj.mono (Set.prod_mono_left hK_arc_sub_outer)
  set r_v0 : ℝ := min r_v0_raw r_tube_max
  have hr_v0_pos : 0 < r_v0 := lt_min hr_v0_raw_pos hr_tube_max
  have hr_v0_lt1 : r_v0 < 1 := lt_of_le_of_lt ((min_le_left _ _).trans hr_v0_raw_le_half) (by norm_num)
  let U_box_euc4 : Set Euc4 := {z : Euc4 | -δ_arc < z 0 ∧ z 0 < 1 + δ_arc ∧ |z 1| < r_t ∧ ‖(euc4ToEuc2Prod z).2‖ < r_v0}
  have hU_box_open : IsOpen U_box_euc4 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs) continuous_const).inter
      (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)))
  have hU_box_conv : Convex ℝ U_box_euc4 := fun z₁ hz₁ z₂ hz₂ a b ha hb hab => by
    have hcomb : ∀ u₁ u₂ c : ℝ, u₁ < c → u₂ < c → a * u₁ + b * u₂ < c := fun u₁ u₂ c h1 h2 => by
      have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · rw [← ha0, zero_add] at hab; rw [← ha0, zero_mul, zero_add, hab, one_mul]; exact h2
      · have h1' : 0 < a * (c - u₁) := mul_pos ha_pos (sub_pos.mpr h1)
        have h2' : 0 ≤ b * (c - u₂) := mul_nonneg hb (sub_nonneg.mpr h2.le)
        linarith
    have hcomb_gt : ∀ u₁ u₂ c : ℝ, c < u₁ → c < u₂ → c < a * u₁ + b * u₂ := fun u₁ u₂ c h1 h2 => by
      have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · rw [← ha0, zero_add] at hab; rw [← ha0, zero_mul, zero_add, hab, one_mul]; exact h2
      · have h1' : 0 < a * (u₁ - c) := mul_pos ha_pos (sub_pos.mpr h1)
        have h2' : 0 ≤ b * (u₂ - c) := mul_nonneg hb (sub_nonneg.mpr h2.le)
        linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · change -δ_arc < a * z₁ 0 + b * z₂ 0; exact hcomb_gt _ _ _ hz₁.1 hz₂.1
    · change a * z₁ 0 + b * z₂ 0 < 1 + δ_arc; exact hcomb _ _ _ hz₁.2.1 hz₂.2.1
    · change |a * z₁ 1 + b * z₂ 1| < r_t
      calc |a * z₁ 1 + b * z₂ 1| ≤ |a * z₁ 1| + |b * z₂ 1| := abs_add_le _ _
        _ = a * |z₁ 1| + b * |z₂ 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < r_t := hcomb _ _ _ hz₁.2.2.1 hz₂.2.2.1
    · change ‖euc4SndCLM (a • z₁ + b • z₂)‖ < r_v0
      rw [map_add, map_smul, map_smul]
      calc ‖a • euc4SndCLM z₁ + b • euc4SndCLM z₂‖
          ≤ ‖a • euc4SndCLM z₁‖ + ‖b • euc4SndCLM z₂‖ := norm_add_le _ _
        _ = a * ‖(euc4ToEuc2Prod z₁).2‖ + b * ‖(euc4ToEuc2Prod z₂).2‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]; rfl
        _ < r_v0 := hcomb _ _ _ hz₁.2.2.2 hz₂.2.2.2
  have hbuild_box : ∀ fb : Bool,
      let Ξ : Euc4 → M := fun z => F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 fb (euc4ToEuc2Prod z).2))
      ∃ e : OpenPartialHomeomorph M Euc4,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
        e.source = Ξ '' U_box_euc4 ∧ e.target = U_box_euc4 ∧
        (∀ z ∈ U_box_euc4, e.symm z = Ξ z) ∧ (∀ z ∈ U_box_euc4, e (Ξ z) = z) := by
    intro fb Ξ
    let T_box : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 fb (euc4ToEuc2Prod z).2)
    have hT_cd : ContDiff ℝ ∞ T_box :=
      euc4ProdCLE.symm.contDiff.comp
        ((hΦfl_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
          ((flipEuc2_contDiff fb).comp (contDiff_snd.comp euc4ProdCLE.contDiff)))
    have hΞ_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ξ := F.contMDiff_extMap.comp hT_cd.contMDiff
    have hΞ_inj : Set.InjOn Ξ U_box_euc4 := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have h1_mem : (Φ_fl (euc4ToEuc2Prod z₁).1, flipEuc2 fb (euc4ToEuc2Prod z₁).2) ∈ K_arc ×ˢ Metric.ball (0 : Euc 2) r_v0_raw :=
        ⟨⟨(euc4ToEuc2Prod z₁).1, ⟨⟨hz₁.1.le, hz₁.2.1.le⟩, hz₁.2.2.1.le⟩, rfl⟩,
          by rw [mem_ball_zero_iff, flipEuc2_norm]; exact hz₁.2.2.2.trans_le (min_le_left _ _)⟩
      have h2_mem : (Φ_fl (euc4ToEuc2Prod z₂).1, flipEuc2 fb (euc4ToEuc2Prod z₂).2) ∈ K_arc ×ˢ Metric.ball (0 : Euc 2) r_v0_raw :=
        ⟨⟨(euc4ToEuc2Prod z₂).1, ⟨⟨hz₂.1.le, hz₂.2.1.le⟩, hz₂.2.2.1.le⟩, rfl⟩,
          by rw [mem_ball_zero_iff, flipEuc2_norm]; exact hz₂.2.2.2.trans_le (min_le_left _ _)⟩
      have hp_eq := hr_v0_inj h1_mem h2_mem hEq
      have ha_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
        have := congrArg Φ_fl_inv (congrArg Prod.fst hp_eq); rwa [hΦfl_linv, hΦfl_linv] at this
      have hb_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
        have := congrArg (flipEuc2 fb) (congrArg Prod.snd hp_eq); rwa [flipEuc2_involutive, flipEuc2_involutive] at this
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext ha_eq hb_eq)
    have hΞ_bij : ∀ z ∈ U_box_euc4, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ξ z) ∘ Ξ) z) := by
      intro z hz
      have h1_open : Φ_fl (euc4ToEuc2Prod z).1 ∈ OpenD2 := (hΦfl_rect _ ⟨hz.1.le, hz.2.1.le⟩ hz.2.2.1.le).1
      have h2_cl : flipEuc2 fb (euc4ToEuc2Prod z).2 ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact (hz.2.2.2.trans hr_v0_lt1).le
      let q : StandardHandle := (⟨Φ_fl (euc4ToEuc2Prod z).1, Metric.ball_subset_closedBall h1_open⟩, ⟨flipEuc2 fb (euc4ToEuc2Prod z).2, h2_cl⟩)
      let c := chartAt Euc4 (Ξ z)
      have hF_diff : DifferentiableAt ℝ (c ∘ F.extMap) (T_box z) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (mem_chart_source _ _))).comp (T_box z) F.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hc_eq : c ∘ Ξ = (c ∘ F.extMap) ∘ T_box := rfl
      rw [hc_eq, fderiv_comp z hF_diff (hT_cd.differentiable (by simp) z)]
      have hT_hfd : HasFDerivAt T_box
          ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
            (((fderiv ℝ Φ_fl (euc4ToEuc2Prod z).1).prodMap (flipEuc2CLE fb : Euc 2 →L[ℝ] Euc 2)).comp
              (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))) z := by
        have hd1 := (hΦfl_cd.differentiable (by simp) _).hasFDerivAt.comp (euc4ToEuc2Prod z) hasFDerivAt_fst
        have hd2 := (flipEuc2CLE fb).hasFDerivAt.comp (euc4ToEuc2Prod z) hasFDerivAt_snd
        exact euc4ProdCLE.symm.hasFDerivAt.comp z ((hd1.prodMk hd2).comp z euc4ProdCLE.hasFDerivAt)
      have hT_bij : Function.Bijective (fderiv ℝ T_box z) := by
        rw [hT_hfd.fderiv]
        exact euc4ProdCLE.symm.bijective.comp (((hΦfl_bij _).prodMap (flipEuc2CLE fb).bijective).comp euc4ProdCLE.bijective)
      exact (hF_bij q).comp hT_bij
    exact openPartialHomeomorph_of_injOn_bijective_fderiv hU_box_open hΞ_sm.contMDiffOn hΞ_inj hΞ_bij
  obtain ⟨e_box_raw, hebr_max, hebr_src, hebr_tgt, hebr_symm, hebr_left⟩ := hbuild_box false
  have h0_in_box : (0 : Euc4) ∈ U_box_euc4 := by
    refine ⟨by change -δ_arc < 0; linarith, by change (0 : ℝ) < 1 + δ_arc; linarith, by change |(0 : ℝ)| < r_t; simpa, ?_⟩
    have h02 : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by ext i; fin_cases i <;> rfl
    rw [h02, norm_zero]; exact hr_v0_pos
  have h1_in_box : euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0) ∈ U_box_euc4 := by
    refine ⟨by change -δ_arc < 1; linarith, by change (1 : ℝ) < 1 + δ_arc; linarith, by change |(0 : ℝ)| < r_t; simpa, ?_⟩
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hr_v0_pos
  -- Transversality of `w ↦ D.disc.core (y_D + w)` with `F.core ∘ Φ_fl` in `e_box_raw`:
  have hDF_tr_fl : manifoldTransverseSign4D orient (fun w : Euc 2 => discCoreMap4D D.disc (y_D + w)) (discCoreMap4D F ∘ Φ_fl) 0 0 ≠ 0 := by
    have htr1 : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) (discCoreMap4D D.disc) 0 y_D ≠ 0 := by
      have hc := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F) (β := discCoreMap4D D.disc)
        (h := Φ_fl) (x := 0) (y := y_D) (hΦfl_0 ▸ hF_diff_at x_start) (hΦfl_cd.differentiable (by simp) 0)
        (det_ne_zero_of_bijective_euc2 (hΦfl_bij 0))
      rw [hc, hΦfl_0, manifoldTransverseSign4D_swap orient hDF_eq]
      intro h0; apply hDF_transv
      rcases mul_eq_zero.mp h0 with h1 | h2
      · split_ifs at h1; all_goals norm_num at h1
      · exact h2
    have hshift_fd : fderiv ℝ (fun w : Euc 2 => y_D + w) 0 = ContinuousLinearMap.id ℝ (Euc 2) := by
      simpa using ((hasFDerivAt_const (𝕜 := ℝ) y_D (0 : Euc 2)).fun_add (hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2))).fderiv
    have hshift_det : LinearMap.det (fderiv ℝ (fun w : Euc 2 => y_D + w) 0).toLinearMap ≠ 0 := by rw [hshift_fd]; simp
    have htr2 := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D D.disc) (β := discCoreMap4D F ∘ Φ_fl)
      (h := fun w => y_D + w) (x := 0) (y := 0) (by simpa using hD_diff_at y_D)
      ((differentiableAt_const y_D).fun_add differentiableAt_id) hshift_det
    change manifoldTransverseSign4D orient (discCoreMap4D D.disc ∘ fun w => y_D + w) (discCoreMap4D F ∘ Φ_fl) 0 0 ≠ 0
    rw [htr2, add_zero, manifoldTransverseSign4D_swap orient (by change discCoreMap4D F (Φ_fl 0) = discCoreMap4D D.disc y_D; rw [hΦfl_0]; exact hDF_eq.symm)]
    intro h0; apply htr1
    rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · exact h2
  have hD0_mem_ebr : discCoreMap4D D.disc (y_D + 0) ∈ e_box_raw.source := by
    rw [add_zero, hDF_eq, hebr_src]; refine ⟨0, h0_in_box, ?_⟩
    have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
    dsimp only [discCoreMap4D]; rw [h0p, hΦfl_0]; rfl
  have hF_horiz_ebr_all : ∀ a : Euc 2, -δ_arc < a 0 → a 0 < 1 + δ_arc → |a 1| < r_t →
      ∀ᶠ u in 𝓝 a, e_box_raw (discCoreMap4D F (Φ_fl u)) = euc2ProdToEuc4 (u, 0) := fun a ha0 ha1 ha2 => by
    have hO : IsOpen {u : Euc 2 | -δ_arc < u 0 ∧ u 0 < 1 + δ_arc ∧ |u 1| < r_t} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const))
    filter_upwards [hO.mem_nhds ⟨ha0, ha1, ha2⟩] with u hu
    have hmem : euc2ProdToEuc4 (u, 0) ∈ U_box_euc4 :=
      ⟨hu.1, hu.2.1, hu.2.2, by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hr_v0_pos⟩
    simpa [discCoreMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2] using hebr_left (euc2ProdToEuc4 (u, 0)) hmem
  have hF_horiz_ebr0 := hF_horiz_ebr_all 0 (by change -δ_arc < 0; linarith) (by change (0 : ℝ) < 1 + δ_arc; linarith) (by change |(0 : ℝ)| < r_t; simpa)
  have hF_horiz_ebr1 := hF_horiz_ebr_all (WithLp.toLp 2 ![1, 0]) (by change -δ_arc < 1; linarith) (by change (1 : ℝ) < 1 + δ_arc; linarith) (by change |(0 : ℝ)| < r_t; simpa)
  have hD0_ebr_cd : ContDiffAt ℝ ∞ (e_box_raw ∘ fun w : Euc 2 => discCoreMap4D D.disc (y_D + w)) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas hebr_max).contMDiffAt (e_box_raw.open_source.mem_nhds hD0_mem_ebr)).comp 0
        (hD_core_sm.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffAt
  have hL0_bij : Function.Bijective (fderiv ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D.disc (y_D + w)))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_box_raw hebr_max
      (by rw [add_zero, hΦfl_0]; exact hDF_eq) hD0_mem_ebr hF_horiz_ebr0 hD0_ebr_cd
      (hD_core_sm.continuous.comp (continuous_const.add continuous_id)).continuousAt
      (hF_core_sm.continuous.comp hΦfl_cd.continuous).continuousAt hDF_tr_fl
  obtain ⟨flip_F, a₀, b₀, c₀, d₀, hdet₀, hL0_mat⟩ := exists_flip_pos_det_2d_left _ hL0_bij
  -- Flipped pipe chart `Ξ₀_fl` & `e_box`:
  let Ξ₀_fl : Euc4 → M := fun z => F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 flip_F (euc4ToEuc2Prod z).2))
  obtain ⟨e_box, heb_max, heb_src, heb_tgt, heb_symm, heb_left⟩ := hbuild_box flip_F
  have heb_eq_raw : ∀ m ∈ e_box_raw.source,
      e_box m = euc2ProdToEuc4 ((euc4ToEuc2Prod (e_box_raw m)).1, flipEuc2 flip_F (euc4ToEuc2Prod (e_box_raw m)).2) := by
    intro m hm; rw [hebr_src] at hm; rcases hm with ⟨z, hz, rfl⟩; rw [hebr_left z hz]
    set z' := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, flipEuc2 flip_F (euc4ToEuc2Prod z).2)
    have hz'_in : z' ∈ U_box_euc4 := ⟨hz.1, hz.2.1, hz.2.2.1, by dsimp only [z']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_norm]; exact hz.2.2.2⟩
    have hΞ_eq : F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 false (euc4ToEuc2Prod z).2)) = Ξ₀_fl z' := by
      dsimp only [Ξ₀_fl, z']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_involutive]; rfl
    change e_box (F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 false (euc4ToEuc2Prod z).2))) = z'
    rw [hΞ_eq]; exact heb_left z' hz'_in
  -- Define `α₀`:
  let α₀ : Euc 2 → Euc 2 × Euc 2 := fun w => euc4ToEuc2Prod (e_box (discCoreMap4D D.disc (y_D + w)))
  have hα₀_0 : α₀ 0 = (0, 0) := by
    dsimp only [α₀]; rw [add_zero, hDF_eq]
    have h0eq : discCoreMap4D F x_start = Ξ₀_fl 0 := by
      dsimp only [Ξ₀_fl, discCoreMap4D]
      have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
      rw [h0p, hΦfl_0, flipEuc2_zero]
    rw [h0eq, heb_left 0 h0_in_box]; apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
  have hDα₀ : ∀ v : Euc 2, fderiv ℝ (fun w => (α₀ w).2) 0 v = WithLp.toLp 2 ![a₀ * v 0 + b₀ * v 1, c₀ * v 0 + d₀ * v 1] := by
    have hev : (fun w => (α₀ w).2) =ᶠ[𝓝 0] (flipEuc2CLE flip_F : Euc 2 → Euc 2) ∘
        (fun w => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D.disc (y_D + w)))).2) := by
      have hcont : ContinuousAt (fun w : Euc 2 => discCoreMap4D D.disc (y_D + w)) 0 :=
        (hD_core_sm.continuous.comp (continuous_const.add continuous_id)).continuousAt
      filter_upwards [hcont.eventually (e_box_raw.open_source.mem_nhds hD0_mem_ebr)] with w hw
      change (euc4ToEuc2Prod (e_box (discCoreMap4D D.disc (y_D + w)))).2 =
        flipEuc2 flip_F (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D.disc (y_D + w)))).2
      rw [heb_eq_raw _ hw, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hdiff : DifferentiableAt ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D.disc (y_D + w)))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hD0_ebr_cd).differentiableAt (by simp)
    rw [hev.fderiv_eq, fderiv_comp 0 (flipEuc2CLE flip_F).differentiableAt hdiff, (flipEuc2CLE flip_F).hasFDerivAt.fderiv]
    intro v; exact hL0_mat v
  -- At `s = 1` (on `D_merid`): pick `flip_b` so `α₁` has `det(D_q (α₁ q).2 |_0) > 0`!
  have hMF_tr_fl : manifoldTransverseSign4D orient (discCoreMap4D D_merid.disc) (discCoreMap4D F ∘ Φ_fl) 0 (WithLp.toLp 2 ![1, 0]) ≠ 0 := by
    have hEq1 : (discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]) = discCoreMap4D D_merid.disc 0 := by
      dsimp only [Function.comp_apply]; rw [hΦfl_1]; exact hMF_eq.symm
    rw [manifoldTransverseSign4D_swap orient hEq1]
    have hc := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F) (β := discCoreMap4D D_merid.disc)
      (h := Φ_fl) (x := WithLp.toLp 2 ![1, 0]) (y := 0) (hΦfl_1 ▸ hF_diff_at x_end) (hΦfl_cd.differentiable (by simp) _)
      (det_ne_zero_of_bijective_euc2 (hΦfl_bij _))
    rw [hc, hΦfl_1]
    intro h0; apply hMF_transv
    rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · exact h2
  have hM0_mem_eb : discCoreMap4D D_merid.disc 0 ∈ e_box.source := by
    rw [hMF_eq, heb_src]; refine ⟨euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0), h1_in_box, ?_⟩
    dsimp only [Ξ₀_fl, discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦfl_1, flipEuc2_zero]
  have hM0_mem_ebr : discCoreMap4D D_merid.disc 0 ∈ e_box_raw.source := by
    rw [hMF_eq, hebr_src]; refine ⟨euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0), h1_in_box, ?_⟩
    dsimp only [discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦfl_1, flipEuc2_zero]
  have hF_horiz_eb1 : ∀ᶠ a in 𝓝 (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2),
      e_box (discCoreMap4D F (Φ_fl a)) = euc2ProdToEuc4 (a, 0) := by
    have hO : IsOpen {a : Euc 2 | -δ_arc < a 0 ∧ a 0 < 1 + δ_arc ∧ |a 1| < r_t} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const))
    filter_upwards [hO.mem_nhds ⟨by change -δ_arc < 1; linarith, by change (1 : ℝ) < 1 + δ_arc; linarith, by change |(0 : ℝ)| < r_t; simpa⟩] with a ha
    have hmem : euc2ProdToEuc4 (a, 0) ∈ U_box_euc4 :=
      ⟨ha.1, ha.2.1, ha.2.2, by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hr_v0_pos⟩
    simpa [Ξ₀_fl, discCoreMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_zero] using heb_left (euc2ProdToEuc4 (a, 0)) hmem
  have hM0_eb_cd : ContDiffAt ℝ ∞ (e_box ∘ discCoreMap4D D_merid.disc) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas heb_max).contMDiffAt (e_box.open_source.mem_nhds hM0_mem_eb)).comp 0 hM_core_sm.contMDiffAt
  have hM0_ebr_cd : ContDiffAt ℝ ∞ (e_box_raw ∘ discCoreMap4D D_merid.disc) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas hebr_max).contMDiffAt (e_box_raw.open_source.mem_nhds hM0_mem_ebr)).comp 0 hM_core_sm.contMDiffAt
  have hL1_bij : Function.Bijective (fderiv ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box (discCoreMap4D D_merid.disc q))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_box heb_max
      (by dsimp only [Function.comp_apply]; rw [hΦfl_1]; exact hMF_eq) hM0_mem_eb hF_horiz_eb1 hM0_eb_cd
      hM_core_sm.continuous.continuousAt (hF_core_sm.continuous.comp hΦfl_cd.continuous).continuousAt hMF_tr_fl
  obtain ⟨flip_b, a₁, b₁, c₁, d₁, hdet₁, hL1_mat⟩ := exists_flip_pos_det_2d _ hL1_bij
  -- Prove the EXACT orientation-sign identity for `flip_b`:
  have hflip_b_sign : (if flip_b then (-1 : ℤ) else 1) =
      manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D.disc) x_start y_D *
        manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D_merid.disc) x_end 0 := by
    set L0_raw := fderiv ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D.disc (y_D + w)))).2) 0
    set L1_raw := fderiv ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D_merid.disc q))).2) 0
    have hL1_eb_eq : fderiv ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box (discCoreMap4D D_merid.disc q))).2) 0 =
        (flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).comp L1_raw := by
      have hev : (fun q => (euc4ToEuc2Prod (e_box (discCoreMap4D D_merid.disc q))).2) =ᶠ[𝓝 0]
          (flipEuc2CLE flip_F : Euc 2 → Euc 2) ∘ (fun q => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D_merid.disc q))).2) := by
        filter_upwards [hM_core_sm.continuous.continuousAt.eventually (e_box_raw.open_source.mem_nhds hM0_mem_ebr)] with q hq
        change (euc4ToEuc2Prod (e_box (discCoreMap4D D_merid.disc q))).2 =
          flipEuc2 flip_F (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D_merid.disc q))).2
        rw [heb_eq_raw _ hq, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hdiff : DifferentiableAt ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box_raw (discCoreMap4D D_merid.disc q))).2) 0 :=
        ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hM0_ebr_cd).differentiableAt (by simp)
      rw [hev.fderiv_eq, fderiv_comp 0 (flipEuc2CLE flip_F).differentiableAt hdiff, (flipEuc2CLE flip_F).hasFDerivAt.fderiv]
    have hdet_mat : ∀ (L : Euc 2 →L[ℝ] Euc 2) (a b c d : ℝ),
        (∀ v, L v = WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]) →
        LinearMap.det L.toLinearMap = a * d - b * c := fun L a b c d hL => by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      have he0 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 : Euc 2) = WithLp.toLp 2 ![(1 : ℝ), 0] := by ext i; fin_cases i <;> simp
      have he1 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), 1] := by ext i; fin_cases i <;> simp
      simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, he0, he1, hL,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add]
    have hdet_fl : ∀ fb : Bool, LinearMap.det (flipEuc2CLE fb : Euc 2 →L[ℝ] Euc 2).toLinearMap = if fb then -1 else 1 := fun fb => by
      rw [hdet_mat _ 1 0 0 (if fb then -1 else 1) (fun v => by cases fb <;> (ext i; fin_cases i <;> simp [flipEuc2CLE, flipEuc2]))]
      ring
    have hpos0 : 0 < (if flip_F then (-1 : ℝ) else 1) * LinearMap.det L0_raw.toLinearMap := by
      have h1 := hdet_mat ((flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).comp L0_raw) a₀ b₀ c₀ d₀ hL0_mat
      have hcomp0 : ((flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).comp L0_raw).toLinearMap =
          (flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).toLinearMap.comp L0_raw.toLinearMap := rfl
      rw [hcomp0, LinearMap.det_comp, hdet_fl] at h1; linarith
    have hpos1 : 0 < (if flip_F then (-1 : ℝ) else 1) * LinearMap.det L1_raw.toLinearMap * (if flip_b then (-1 : ℝ) else 1) := by
      have h1 := hdet_mat (((flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).comp L1_raw).comp (flipEuc2CLE flip_b : Euc 2 →L[ℝ] Euc 2)) a₁ b₁ c₁ d₁
        (fun v => by rw [← hL1_eb_eq]; exact hL1_mat v)
      have hcomp1 : (((flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).comp L1_raw).comp (flipEuc2CLE flip_b : Euc 2 →L[ℝ] Euc 2)).toLinearMap =
          ((flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2).toLinearMap.comp L1_raw.toLinearMap).comp (flipEuc2CLE flip_b : Euc 2 →L[ℝ] Euc 2).toLinearMap := rfl
      rw [hcomp1, LinearMap.det_comp, LinearMap.det_comp, hdet_fl, hdet_fl] at h1
      linarith
    have hdet0_ne : LinearMap.det L0_raw.toLinearMap ≠ 0 := by intro h; rw [h, mul_zero] at hpos0; exact lt_irrefl 0 hpos0
    have hdet1_ne : LinearMap.det L1_raw.toLinearMap ≠ 0 := by intro h; rw [h, mul_zero, zero_mul] at hpos1; exact lt_irrefl 0 hpos1
    -- Chart sign is constant on `e_box_raw.source` (convex image):
    have hebr_conn : IsPreconnected e_box_raw.source := by
      rw [hebr_src]
      have hcont : Continuous (fun z : Euc4 => F.extMap (euc2ProdToEuc4 (Φ_fl (euc4ToEuc2Prod z).1, flipEuc2 false (euc4ToEuc2Prod z).2))) :=
        F.contMDiff_extMap.continuous.comp (euc4ProdCLE.symm.continuous.comp
          ((hΦfl_cd.continuous.comp euc4FstCLM.continuous).prodMk ((flipEuc2_contDiff false).continuous.comp euc4SndCLM.continuous)))
      exact hU_box_conv.isPreconnected.image _ hcont.continuousOn
    have hcs_eq : orient.chartSign e_box_raw (discCoreMap4D F x_start) =
        orient.chartSign e_box_raw (discCoreMap4D F x_end) :=
      extSphere_chartSign_const_of_isPreconnected orient hebr_max hebr_conn subset_rfl
        (by rw [← hDF_eq]; simpa using hD0_mem_ebr) (by rw [← hMF_eq]; exact hM0_mem_ebr)
    have hcs_pm := orient.chartSign_eq_pm_one e_box_raw hebr_max (discCoreMap4D F x_start)
      (by rw [← hDF_eq]; simpa using hD0_mem_ebr)
    -- `det(fderiv ℝ Φ_fl 0)` and `det(fderiv ℝ Φ_fl !₂[1, 0])` have the same sign:
    have hΦfl_same_sign : (0 < LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap ↔
        0 < LinearMap.det (fderiv ℝ Φ_fl (WithLp.toLp 2 ![1, 0])).toLinearMap) := by
      let g : ℝ → ℝ := fun t => LinearMap.det (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0])).toLinearMap
      have hg_cont : Continuous g := by
        have hfd_cont : Continuous (fun t : ℝ => fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0])) :=
          (hΦfl_cd.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)
        have hdet_eq : g = fun t =>
            (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) 0) *
            (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) 1) -
            (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) 0) *
            (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) 1) := by
          funext t; dsimp only [g]
          rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
          have he0 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 : Euc 2) = WithLp.toLp 2 ![(1 : ℝ), 0] := by ext i; fin_cases i <;> simp
          have he1 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), 1] := by ext i; fin_cases i <;> simp
          simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, he0, he1,
            OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
        rw [hdet_eq]
        have hev : ∀ (v : Euc 2) (i : Fin 2), Continuous (fun t : ℝ => (fderiv ℝ Φ_fl (t • WithLp.toLp 2 ![1, 0]) v) i) := fun v i =>
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            ((ContinuousLinearMap.apply ℝ (Euc 2) v).continuous.comp hfd_cont)
        exact ((hev _ 0).mul (hev _ 1)).sub ((hev _ 0).mul (hev _ 1))
      have hg_ne : ∀ t : ℝ, g t ≠ 0 := fun t => det_ne_zero_of_bijective_euc2 (hΦfl_bij _)
      have hg0 : g 0 = LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap := by simp [g]
      have hg1 : g 1 = LinearMap.det (fderiv ℝ Φ_fl (WithLp.toLp 2 ![1, 0])).toLinearMap := by simp [g]
      rw [← hg0, ← hg1]
      constructor
      · intro h0; by_contra h1
        have h1' : g 1 < 0 := lt_of_le_of_ne (not_lt.mp h1) (hg_ne 1)
        obtain ⟨t, _, ht⟩ := intermediate_value_Icc' zero_le_one hg_cont.continuousOn ⟨h1'.le, h0.le⟩
        exact hg_ne t ht
      · intro h1; by_contra h0
        have h0' : g 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) (hg_ne 0)
        obtain ⟨t, _, ht⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨h0'.le, h1.le⟩
        exact hg_ne t ht
    -- Compute both transverse signs via `manifoldTransverseSign4D_horiz_eq_det_snd`:
    have hs0_chart := manifoldTransverseSign4D_horiz_eq_det_snd orient hebr_max
      (hF_core_sm.comp hΦfl_cd.contMDiff).contMDiffAt
      (hD_core_sm.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffAt
      (show (discCoreMap4D F ∘ Φ_fl) 0 = discCoreMap4D D.disc (y_D + 0) by dsimp only [Function.comp_apply]; rw [hΦfl_0, add_zero]; exact hDF_eq.symm)
      (by dsimp only [Function.comp_apply]; rw [hΦfl_0, ← hDF_eq]; simpa using hD0_mem_ebr)
      hF_horiz_ebr0
    have hs1_chart := manifoldTransverseSign4D_horiz_eq_det_snd orient hebr_max
      (hF_core_sm.comp hΦfl_cd.contMDiff).contMDiffAt
      hM_core_sm.contMDiffAt
      (show (discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]) = discCoreMap4D D_merid.disc 0 by dsimp only [Function.comp_apply]; rw [hΦfl_1]; exact hMF_eq.symm)
      (by dsimp only [Function.comp_apply]; rw [hΦfl_1, ← hMF_eq]; exact hM0_mem_ebr)
      hF_horiz_ebr1
    have hs0_lhs : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) (fun w => discCoreMap4D D.disc (y_D + w)) 0 0 =
        (if 0 < LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap then 1 else -1) *
          manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D.disc) x_start y_D := by
      have hshift_fd : fderiv ℝ (fun w : Euc 2 => y_D + w) 0 = ContinuousLinearMap.id ℝ (Euc 2) := by
        simpa using ((hasFDerivAt_const (𝕜 := ℝ) y_D (0 : Euc 2)).fun_add (hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2))).fderiv
      have hshift_det : LinearMap.det (fderiv ℝ (fun w : Euc 2 => y_D + w) 0).toLinearMap = 1 := by rw [hshift_fd]; simp
      have h1 := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D D.disc) (β := discCoreMap4D F ∘ Φ_fl)
        (h := fun w => y_D + w) (x := 0) (y := 0) (by simpa using hD_diff_at y_D)
        ((differentiableAt_const y_D).fun_add differentiableAt_id) (by rw [hshift_det]; norm_num)
      have h2 := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F) (β := discCoreMap4D D.disc)
        (h := Φ_fl) (x := 0) (y := y_D) (hΦfl_0 ▸ hF_diff_at x_start) (hΦfl_cd.differentiable (by simp) 0)
        (det_ne_zero_of_bijective_euc2 (hΦfl_bij 0))
      rw [manifoldTransverseSign4D_swap orient
        (α := fun w => discCoreMap4D D.disc (y_D + w)) (β := discCoreMap4D F ∘ Φ_fl) (x := 0) (y := 0)
        (by dsimp only [Function.comp_apply]; rw [hΦfl_0, add_zero]; exact hDF_eq)]
      change manifoldTransverseSign4D orient (discCoreMap4D D.disc ∘ fun w => y_D + w) (discCoreMap4D F ∘ Φ_fl) 0 0 = _
      rw [h1, hshift_det, add_zero, ite_eq_left zero_lt_one, one_mul,
        manifoldTransverseSign4D_swap orient
          (α := discCoreMap4D F ∘ Φ_fl) (β := discCoreMap4D D.disc) (x := 0) (y := y_D)
          (by dsimp only [Function.comp_apply]; rw [hΦfl_0]; exact hDF_eq.symm),
        h2, hΦfl_0]
    have hs1_lhs : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) (discCoreMap4D D_merid.disc) (WithLp.toLp 2 ![1, 0]) 0 =
        (if 0 < LinearMap.det (fderiv ℝ Φ_fl (WithLp.toLp 2 ![1, 0])).toLinearMap then 1 else -1) *
          manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D_merid.disc) x_end 0 := by
      have h2 := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F) (β := discCoreMap4D D_merid.disc)
        (h := Φ_fl) (x := WithLp.toLp 2 ![1, 0]) (y := 0) (hΦfl_1 ▸ hF_diff_at x_end) (hΦfl_cd.differentiable (by simp) _)
        (det_ne_zero_of_bijective_euc2 (hΦfl_bij _))
      rw [h2, hΦfl_1]
    change manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) (fun w => discCoreMap4D D.disc (y_D + w)) 0 0 = _ at hs0_chart
    rw [hs0_lhs] at hs0_chart
    rw [hs1_lhs] at hs1_chart
    have hΦ0_val : (discCoreMap4D F ∘ Φ_fl) 0 = discCoreMap4D F x_start := by dsimp only [Function.comp_apply]; rw [hΦfl_0]
    have hΦ1_val : (discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]) = discCoreMap4D F x_end := by dsimp only [Function.comp_apply]; rw [hΦfl_1]
    rw [hΦ0_val] at hs0_chart; rw [hΦ1_val, ← hcs_eq] at hs1_chart
    have hd0_sgn : (if 0 < LinearMap.det L0_raw.toLinearMap then (1 : ℤ) else
        if LinearMap.det L0_raw.toLinearMap < 0 then -1 else 0) = if flip_F then -1 else 1 := by
      cases flip_F <;> simp only [ite_true, ite_false, Bool.false_eq_true, one_mul, neg_one_mul] at hpos0 ⊢ <;>
        split_ifs <;> linarith
    have hd1_sgn : (if 0 < LinearMap.det L1_raw.toLinearMap then (1 : ℤ) else
        if LinearMap.det L1_raw.toLinearMap < 0 then -1 else 0) =
        (if flip_F then -1 else 1) * (if flip_b then -1 else 1) := by
      cases flip_F <;> cases flip_b <;>
        simp only [ite_true, ite_false, Bool.false_eq_true, one_mul, mul_one, neg_one_mul, mul_neg_one] at hpos1 ⊢ <;>
        split_ifs <;> linarith
    dsimp only [Function.comp_apply, id_eq] at hs0_chart hs1_chart
    change _ = orient.chartSign e_box_raw (discCoreMap4D F x_start) *
      (if 0 < LinearMap.det L0_raw.toLinearMap then 1 else if LinearMap.det L0_raw.toLinearMap < 0 then -1 else 0) at hs0_chart
    change _ = orient.chartSign e_box_raw (discCoreMap4D F x_start) *
      (if 0 < LinearMap.det L1_raw.toLinearMap then 1 else if LinearMap.det L1_raw.toLinearMap < 0 then -1 else 0) at hs1_chart
    rw [hd0_sgn] at hs0_chart; rw [hd1_sgn] at hs1_chart
    have hsf_eq : (if 0 < LinearMap.det (fderiv ℝ Φ_fl (WithLp.toLp 2 ![1, 0])).toLinearMap then (1 : ℤ) else -1) =
        (if 0 < LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap then (1 : ℤ) else -1) := by
      by_cases hφ : 0 < LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap
      · simp [hφ, hΦfl_same_sign.mp hφ]
      · simp [hφ, mt hΦfl_same_sign.mpr hφ]
    rw [hsf_eq] at hs1_chart
    have hprod := congrArg₂ (· * ·) hs0_chart hs1_chart
    cases flip_F <;> cases flip_b <;> rcases hcs_pm with hcs | hcs <;>
      by_cases hφ : 0 < LinearMap.det (fderiv ℝ Φ_fl 0).toLinearMap <;>
      simp only [hcs, hφ, ite_true, ite_false, Bool.false_eq_true, one_mul, mul_one, neg_one_mul, mul_neg_one] at hprod ⊢ <;>
      linarith
  -- Step 5: Define `M_fl := D_merid.flipU flip_b`, `C_fl := D_contr.flipU flip_b`, build `α₁`, and straighten!
  let M_fl : SmoothCap4D (b_merid.flipU flip_b) := D_merid.flipU flip_b
  let C_fl : SmoothCap4D (b_merid.flipU flip_b) := D_contr.flipU flip_b
  have hMfl_core : ∀ q : Euc 2, discCoreMap4D M_fl.disc q = discCoreMap4D D_merid.disc (flipEuc2 flip_b q) :=
    fun q => D_merid.flipU_core_eq flip_b q
  let α₁ : Euc 2 → Euc 2 × Euc 2 := fun q => euc4ToEuc2Prod (e_box (discCoreMap4D M_fl.disc q))
  have hα₁_0 : α₁ 0 = (WithLp.toLp 2 ![1, 0], 0) := by
    dsimp only [α₁]; rw [hMfl_core, flipEuc2_zero, hMF_eq]
    have h1eq : discCoreMap4D F x_end = Ξ₀_fl (euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0)) := by
      dsimp only [Ξ₀_fl, discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦfl_1, flipEuc2_zero]
    rw [h1eq, heb_left _ h1_in_box, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hDα₁ : ∀ v : Euc 2, fderiv ℝ (fun q => (α₁ q).2) 0 v = WithLp.toLp 2 ![a₁ * v 0 + b₁ * v 1, c₁ * v 0 + d₁ * v 1] := by
    have hdiff : DifferentiableAt ℝ (fun q : Euc 2 => (euc4ToEuc2Prod (e_box (discCoreMap4D D_merid.disc q))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hM0_eb_cd).differentiableAt (by simp)
    have hcomp : (fun q => (α₁ q).2) = (fun q => (euc4ToEuc2Prod (e_box (discCoreMap4D D_merid.disc q))).2) ∘ (flipEuc2CLE flip_b : Euc 2 → Euc 2) := by
      funext q; dsimp only [α₁, Function.comp_apply, flipEuc2CLE]; rw [hMfl_core]; rfl
    rw [hcomp, fderiv_comp 0 (by simpa [flipEuc2CLE, flipEuc2_zero] using hdiff) (flipEuc2CLE flip_b).differentiableAt,
      (flipEuc2CLE flip_b).hasFDerivAt.fderiv]
    intro v; simpa [flipEuc2CLE, flipEuc2_zero] using hL1_mat v
  have hα₀_open : IsOpen ((fun w : Euc 2 => discCoreMap4D D.disc (y_D + w)) ⁻¹' e_box.source) :=
    e_box.open_source.preimage (hD_core_sm.continuous.comp (continuous_const.add continuous_id))
  have hMfl_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D M_fl.disc) :=
    M_fl.disc.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hα₁_open : IsOpen (discCoreMap4D M_fl.disc ⁻¹' e_box.source) := e_box.open_source.preimage hMfl_core_sm.continuous
  have hD0_mem_eb : discCoreMap4D D.disc (y_D + 0) ∈ e_box.source := by
    rw [add_zero, hDF_eq, heb_src]; refine ⟨0, h0_in_box, ?_⟩
    dsimp only [Ξ₀_fl, discCoreMap4D]
    have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
    rw [h0p, hΦfl_0, flipEuc2_zero]
  obtain ⟨r_α, hr_α_pos, hr_α_sub⟩ := Metric.mem_nhds_iff.mp <|
    (hα₀_open.inter hα₁_open).mem_nhds ⟨hD0_mem_eb, by show discCoreMap4D M_fl.disc 0 ∈ e_box.source; rw [hMfl_core, flipEuc2_zero]; exact hM0_mem_eb⟩
  have hα₀_cd : ContDiffOn ℝ ∞ α₀ (Metric.ball 0 r_α) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heb_max).comp
        (hD_core_sm.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffOn (fun w hw => (hr_α_sub hw).1)
  have hα₁_cd : ContDiffOn ℝ ∞ α₁ (Metric.ball 0 r_α) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heb_max).comp hMfl_core_sm.contMDiffOn (fun q hq => (hr_α_sub hq).2)
  obtain ⟨P_b, hPb_cd, hPb_lin, hPb_zero, hPb_one, hPb_bij⟩ := extSphere_gl2PosPath_between hdet₀ hdet₁ hDα₀ hDα₁
  obtain ⟨ρ_str, c_low, C_high, S_str, hρ_str_pos, h2ρ_str_α, hc_low_pos, hc_le_C,
      hS_cd, hS_core, hS_0, hS_1, hS_in_box, hS_inj, hS_bij, hS_ann⟩ :=
    straighten_two_transverse_slices_4d hδ_arc hr_t hr_v0_pos hr_α_pos α₀ α₁ hα₀_cd hα₁_cd hα₀_0 hα₁_0
      P_b hPb_cd hPb_lin hPb_zero hPb_one hPb_bij
  let U_str : Set (Euc 2 × Euc 2) := {q | -δ_arc / 2 < q.1 0 ∧ q.1 0 < 1 + δ_arc / 2 ∧ |q.1 1| < r_t / 2 ∧ ‖q.2‖ < 2 * ρ_str}
  have hU_str_open : IsOpen U_str :=
    (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst)).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst).abs) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)))
  let Ξ_str : Euc 2 × Euc 2 → M := fun q => Ξ₀_fl (euc2ProdToEuc4 (S_str q))
  have hΞ_str_sm : ContMDiffOn (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ Ξ_str U_str := by
    have hΞ0_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ξ₀_fl :=
      F.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp
        ((hΦfl_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
          ((flipEuc2_contDiff flip_F).comp (contDiff_snd.comp euc4ProdCLE.contDiff)))).contMDiff
    exact hΞ0_sm.comp_contMDiffOn (euc4ProdCLE.symm.contDiff.comp_contDiffOn hS_cd).contMDiffOn
  have hΞ_str_core : ∀ a : Euc 2, Ξ_str (a, 0) = discCoreMap4D F (Φ_fl a) := fun a => by
    dsimp only [Ξ_str, Ξ₀_fl, discCoreMap4D]; rw [hS_core a, euc4ToEuc2Prod_euc2ProdToEuc4, flipEuc2_zero]
  have heb_symm' : ∀ z ∈ U_box_euc4, e_box.symm z = Ξ₀_fl z := heb_symm
  have hΞ_str_0 : ∀ b : Euc 2, ‖b‖ < r_α → Ξ_str (0, b) = discCoreMap4D D.disc (y_D + b) := fun b hb => by
    dsimp only [Ξ_str]; rw [hS_0 b]
    have hmem : discCoreMap4D D.disc (y_D + b) ∈ e_box.source := (hr_α_sub (mem_ball_zero_iff.mpr hb)).1
    have hmem_tgt : e_box (discCoreMap4D D.disc (y_D + b)) ∈ U_box_euc4 := heb_tgt ▸ e_box.map_source hmem
    dsimp only [α₀]; rw [euc2ProdToEuc4_euc4ToEuc2Prod, ← heb_symm' _ hmem_tgt, e_box.left_inv hmem]
  have hΞ_str_1 : ∀ b : Euc 2, ‖b‖ < r_α → Ξ_str (WithLp.toLp 2 ![1, 0], b) = discCoreMap4D M_fl.disc b := fun b hb => by
    dsimp only [Ξ_str]; rw [hS_1 b]
    have hmem : discCoreMap4D M_fl.disc b ∈ e_box.source := (hr_α_sub (mem_ball_zero_iff.mpr hb)).2
    have hmem_tgt : e_box (discCoreMap4D M_fl.disc b) ∈ U_box_euc4 := heb_tgt ▸ e_box.map_source hmem
    dsimp only [α₁]; rw [euc2ProdToEuc4_euc4ToEuc2Prod, ← heb_symm' _ hmem_tgt, e_box.left_inv hmem]
  -- Step 6: Align `D.disc` at `y_D` via `align_disc_framing_locally`
  let H_D : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun q => euc4ToEuc2Prod (e_D (Ξ_str (q.2, q.1 - y_D)))
  have hHD_open : IsOpen {q : Euc 2 × Euc 2 | (q.2, q.1 - y_D) ∈ U_str ∧ Ξ_str (q.2, q.1 - y_D) ∈ e_D.source} := by
    have hswap : Continuous (fun q : Euc 2 × Euc 2 => (q.2, q.1 - y_D)) :=
      continuous_snd.prodMk (continuous_fst.sub continuous_const)
    exact (hΞ_str_sm.continuousOn.comp hswap.continuousOn (fun _ h => h)).isOpen_inter_preimage
      (hU_str_open.preimage hswap) e_D.open_source
  have hHD_mem0 : (y_D, (0 : Euc 2)) ∈ {q : Euc 2 × Euc 2 | (q.2, q.1 - y_D) ∈ U_str ∧ Ξ_str (q.2, q.1 - y_D) ∈ e_D.source} := by
    refine ⟨⟨by change -δ_arc / 2 < 0; linarith, by change (0 : ℝ) < 1 + δ_arc / 2; linarith,
      by change |(0 : ℝ)| < r_t / 2; simpa, by rw [sub_self, norm_zero]; positivity⟩, ?_⟩
    rw [sub_self, hΞ_str_core 0, hΦfl_0, ← hDF_eq, heD_src, heD_tgt]
    exact ⟨euc2ProdToEuc4 (y_D, 0), ⟨(y_D, 0), ⟨Metric.mem_ball_self hr_D_pos, Metric.mem_ball_self hr_D_pos⟩, rfl⟩, rfl⟩
  obtain ⟨ε_HD, hε_HD_pos, hε_HD_sub⟩ := Metric.mem_nhds_iff.mp (hHD_open.mem_nhds hHD_mem0)
  set R_D : ℝ := min (min (r_D / 4) (ρ_str / 2)) (ε_HD / 4)
  have hR_D_pos : 0 < R_D := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hHD_ball_sub : Metric.ball y_D (2 * R_D) ×ˢ Metric.ball (0 : Euc 2) (2 * R_D) ⊆
      {q : Euc 2 × Euc 2 | (q.2, q.1 - y_D) ∈ U_str ∧ Ξ_str (q.2, q.1 - y_D) ∈ e_D.source} := fun q hq => by
    apply hε_HD_sub; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have h1 : dist q.1 y_D < 2 * R_D := Metric.mem_ball.mp hq.1
    have h2 : dist q.2 0 < 2 * R_D := Metric.mem_ball.mp hq.2
    have hR_ε : R_D ≤ ε_HD / 4 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  have hHD_cd : ContDiffOn ℝ ∞ H_D (Metric.ball y_D (2 * R_D) ×ˢ Metric.ball (0 : Euc 2) (2 * R_D)) := by
    have hswap_cd : ContDiff ℝ ∞ (fun q : Euc 2 × Euc 2 => (q.2, q.1 - y_D)) :=
      contDiff_snd.prodMk (contDiff_fst.sub contDiff_const)
    exact euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heD_max).comp
        (hΞ_str_sm.comp hswap_cd.contMDiff.contMDiffOn (fun q hq => (hHD_ball_sub hq).1))
        (fun q hq => (hHD_ball_sub hq).2)
  have hHD_core : ∀ x ∈ Metric.ball y_D (2 * R_D), H_D (x, 0) = (x, 0) := fun x hx => by
    have h1 : ‖x - y_D‖ < 2 * R_D := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    have hlt_α : ‖x - y_D‖ < r_α := by
      have hRD_le : R_D ≤ ρ_str / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith only [h1, hRD_le, h2ρ_str_α, hρ_str_pos]
    have hlt_rD : ‖x - y_D‖ < r_D := by
      have hRD_le : R_D ≤ r_D / 4 := (min_le_left _ _).trans (min_le_left _ _)
      linarith only [h1, hRD_le, hr_D_pos]
    dsimp only [H_D]; rw [hΞ_str_0 (x - y_D) hlt_α, add_sub_cancel]
    dsimp only [discCoreMap4D]
    rw [(heD_inv x 0 hlt_rD (by rw [norm_zero]; exact hr_D_pos)).2, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hHD_lin : ∀ v : Euc 2, fderiv ℝ (fun w : Euc 2 => (H_D (y_D, w)).2) 0 v =
      WithLp.toLp 2 ![a_D * v 0 + b_D * v 1, c_D * v 0 + d_D * v 1] := by
    have hEq_fn : (fun w : Euc 2 => (H_D (y_D, w)).2) =
        (fun w : Euc 2 => (euc4ToEuc2Prod (e_D (discCoreMap4D F (Φ_arc w)))).2) ∘ (flipEuc2CLE flip_t : Euc 2 → Euc 2) := by
      funext w; dsimp only [H_D, Function.comp_apply, flipEuc2CLE]; rw [sub_self, hΞ_str_core w]; rfl
    have hdiff : DifferentiableAt ℝ (fun w : Euc 2 => (euc4ToEuc2Prod (e_D (discCoreMap4D F (Φ_arc w)))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hFa_eD_cd).differentiableAt (by simp)
    rw [hEq_fn, fderiv_comp 0 (by simpa [flipEuc2CLE, flipEuc2_zero] using hdiff) (flipEuc2CLE flip_t).differentiableAt,
      (flipEuc2CLE flip_t).hasFDerivAt.fderiv]
    intro v; simpa [flipEuc2CLE, flipEuc2_zero] using hLD_mat v
  have hRD_open : Metric.ball y_D R_D ⊆ OpenD2 :=
    (Metric.ball_subset_ball (by have := min_le_left (r_D / 4) (ρ_str / 2); have := min_le_left (min (r_D / 4) (ρ_str / 2)) (ε_HD / 4); linarith)).trans h2rD_open
  obtain ⟨ρ_D, σ_D, hρD_pos, hρD_lt, hσD_pos, hσD_le1, hσD_rw, halign_D⟩ :=
    align_disc_framing_locally_openBase_zoom D.disc D.bij_fderiv y_D hR_D_pos hR_D_pos hRD_open H_D hHD_cd hHD_core hdet_D hHD_lin
  -- Step 7: Build local chart `e_M` of `M_fl.disc` at `0`, pick `flip_g` / `ε_g`, and align `M_fl.disc` via `align_disc_framing_locally`!
  obtain ⟨r_M, e_M, hr_M_pos, _hr_M_half, h2rM_open, heM_max, heM_tgt, heM_src, heM_inv⟩ :=
    disc_local_core_chart_4d M_fl.disc M_fl.bij_fderiv (Metric.mem_ball_self zero_lt_one)
  have hMF_tr_fl_b : manifoldTransverseSign4D orient (fun v : Euc 2 => discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))) (discCoreMap4D M_fl.disc) 0 0 ≠ 0 := by
    have h1 : manifoldTransverseSign4D orient (discCoreMap4D M_fl.disc) (discCoreMap4D F ∘ Φ_fl) 0 (WithLp.toLp 2 ![1, 0]) ≠ 0 := by
      have hcm : discCoreMap4D M_fl.disc = discCoreMap4D D_merid.disc ∘ (flipEuc2CLE flip_b : Euc 2 → Euc 2) := by
        funext q; exact hMfl_core q
      rw [hcm, manifoldTransverseSign4D_comp_diffeo_left orient
        (by simpa [flipEuc2CLE, flipEuc2_zero] using hM_diff_at 0)
        (flipEuc2CLE flip_b).differentiableAt
        (by rw [(flipEuc2CLE flip_b).hasFDerivAt.fderiv]; exact det_ne_zero_of_bijective_euc2 (flipEuc2CLE flip_b).bijective)]
      intro h0; apply hMF_tr_fl
      rcases mul_eq_zero.mp h0 with h1' | h2'
      · split_ifs at h1'; all_goals norm_num at h1'
      · simpa [flipEuc2CLE, flipEuc2_zero] using h2'
    have hEq1 : discCoreMap4D M_fl.disc 0 = (discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]) := by
      rw [hMfl_core, flipEuc2_zero]; dsimp only [Function.comp_apply]; rw [hΦfl_1]; exact hMF_eq
    have h2 : manifoldTransverseSign4D orient (discCoreMap4D F ∘ Φ_fl) (discCoreMap4D M_fl.disc) (WithLp.toLp 2 ![1, 0]) 0 ≠ 0 := by
      rw [manifoldTransverseSign4D_swap orient hEq1]; exact h1
    have hFfl_diff : DifferentiableAt ℝ (chartAt Euc4 ((discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0])) ∘ (discCoreMap4D F ∘ Φ_fl)) (WithLp.toLp 2 ![1, 0]) := by
      let c := chartAt Euc4 ((discCoreMap4D F ∘ Φ_fl) (WithLp.toLp 2 ![1, 0]))
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp _ (hF_core_sm.comp hΦfl_cd.contMDiff).contMDiffAt)).differentiableAt (by simp)
    have hsh_fd : fderiv ℝ (fun v : Euc 2 => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) 0 = ContinuousLinearMap.id ℝ (Euc 2) := by
      simpa using ((hasFDerivAt_const (𝕜 := ℝ) (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) (0 : Euc 2)).fun_add (hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2))).fderiv
    have hsh_det : LinearMap.det (fderiv ℝ (fun v : Euc 2 => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) 0).toLinearMap ≠ 0 := by rw [hsh_fd]; simp
    have hsh_diff : DifferentiableAt ℝ (fun v : Euc 2 => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) 0 :=
      (differentiableAt_const _).fun_add differentiableAt_id
    have htr_sh := manifoldTransverseSign4D_comp_diffeo_left orient (α := discCoreMap4D F ∘ Φ_fl) (β := discCoreMap4D M_fl.disc)
      (h := fun v => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) (x := 0) (y := 0) (by simpa using hFfl_diff) hsh_diff hsh_det
    change manifoldTransverseSign4D orient ((discCoreMap4D F ∘ Φ_fl) ∘ fun v => (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) + v) (discCoreMap4D M_fl.disc) 0 0 ≠ 0
    rw [htr_sh]
    intro h0; apply h2
    rcases mul_eq_zero.mp h0 with h1' | h2'
    · split_ifs at h1'; all_goals norm_num at h1'
    · simpa using h2'
  have hF1_mem_eM : discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + 0)) ∈ e_M.source := by
    rw [add_zero, hΦfl_1, ← hMF_eq, ← flipEuc2_zero flip_b, ← hMfl_core, heM_src, heM_tgt]
    exact ⟨euc2ProdToEuc4 (0, 0), ⟨(0, 0), ⟨Metric.mem_ball_self hr_M_pos, Metric.mem_ball_self hr_M_pos⟩, rfl⟩, rfl⟩
  have hM_horiz_eM : ∀ᶠ q in 𝓝 (0 : Euc 2), e_M (discCoreMap4D M_fl.disc q) = euc2ProdToEuc4 (q, 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_M_pos)] with q hq
    exact (heM_inv q 0 (by simpa [Metric.mem_ball, dist_eq_norm] using hq) (by simpa using hr_M_pos)).2
  have hF1_eM_cd : ContDiffAt ℝ ∞ (e_M ∘ fun v : Euc 2 => discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))) 0 :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas heM_max).contMDiffAt (e_M.open_source.mem_nhds hF1_mem_eM)).comp 0
        ((hF_core_sm.comp hΦfl_cd.contMDiff).comp (contDiff_const.add contDiff_id).contMDiff).contMDiffAt
  have hLM_bij : Function.Bijective (fderiv ℝ (fun v : Euc 2 => (euc4ToEuc2Prod (e_M (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))))).2) 0) :=
    transverse_chart_normal_fderiv_bijective orient e_M heM_max
      (by rw [add_zero, hΦfl_1, hMfl_core, flipEuc2_zero]; exact hMF_eq.symm)
      hF1_mem_eM hM_horiz_eM hF1_eM_cd
      ((hF_core_sm.continuous.comp hΦfl_cd.continuous).comp (continuous_const.add continuous_id)).continuousAt
      hMfl_core_sm.continuous.continuousAt hMF_tr_fl_b
  obtain ⟨flip_g, a_g, b_g, c_g, d_g, hdet_g, hLg_mat⟩ := exists_flip_pos_det_2d _ hLM_bij
  let ε_g : ℝ := if flip_g then -1 else 1
  have hε_g : ε_g = 1 ∨ ε_g = -1 := by cases flip_g <;> simp [ε_g]
  have h1_plus_fl : ∀ v : Euc 2, WithLp.toLp 2 ![1 + v 0, ε_g * v 1] = WithLp.toLp 2 ![1, 0] + flipEuc2 flip_g v := fun v => by
    cases flip_g <;> (ext i; fin_cases i <;> simp [ε_g, flipEuc2])
  let f_g : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => (WithLp.toLp 2 ![1 + p.2 0, ε_g * p.2 1], p.1)
  have hfg_cd : ContDiff ℝ ∞ f_g := by
    have heq : f_g = fun p => (WithLp.toLp 2 ![1, 0] + flipEuc2 flip_g p.2, p.1) := by funext p; dsimp only [f_g]; rw [h1_plus_fl]
    rw [heq]; exact (contDiff_const.add ((flipEuc2_contDiff flip_g).comp contDiff_snd)).prodMk contDiff_fst
  let H_M : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => euc4ToEuc2Prod (e_M (Ξ_str (f_g p)))
  have hHM_open : IsOpen {p : Euc 2 × Euc 2 | f_g p ∈ U_str ∧ Ξ_str (f_g p) ∈ e_M.source} :=
    (hΞ_str_sm.continuousOn.comp hfg_cd.continuous.continuousOn (fun _ h => h)).isOpen_inter_preimage
      (hU_str_open.preimage hfg_cd.continuous) e_M.open_source
  have hHM_mem0 : ((0 : Euc 2), (0 : Euc 2)) ∈ {p : Euc 2 × Euc 2 | f_g p ∈ U_str ∧ Ξ_str (f_g p) ∈ e_M.source} := by
    have h10 : f_g (0, 0) = (WithLp.toLp 2 ![1, 0], 0) := Prod.ext (by ext i; fin_cases i <;> simp [f_g]) rfl
    show f_g (0, 0) ∈ U_str ∧ Ξ_str (f_g (0, 0)) ∈ e_M.source
    rw [h10]
    refine ⟨⟨by change -δ_arc / 2 < 1; linarith only [hδ_arc], by change (1 : ℝ) < 1 + δ_arc / 2; linarith only [hδ_arc],
      by change |(0 : ℝ)| < r_t / 2; simpa using hr_t, by rw [norm_zero]; positivity⟩, ?_⟩
    rw [hΞ_str_core]; simpa [add_zero] using hF1_mem_eM
  obtain ⟨ε_HM, hε_HM_pos, hε_HM_sub⟩ := Metric.mem_nhds_iff.mp (hHM_open.mem_nhds hHM_mem0)
  set R_M : ℝ := min (min (r_M / 4) (ρ_str / 2)) (min (1 / 2) (ε_HM / 4))
  have hR_M_pos : 0 < R_M := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) (by positivity))
  have hR_M_le_half : R_M ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hHM_ball_sub : Metric.ball (0 : Euc 2) (2 * R_M) ×ˢ Metric.ball (0 : Euc 2) (2 * R_M) ⊆
      {p : Euc 2 × Euc 2 | f_g p ∈ U_str ∧ Ξ_str (f_g p) ∈ e_M.source} := fun p hp => by
    apply hε_HM_sub; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have h1 : dist p.1 0 < 2 * R_M := Metric.mem_ball.mp hp.1
    have h2 : dist p.2 0 < 2 * R_M := Metric.mem_ball.mp hp.2
    have hR_ε : R_M ≤ ε_HM / 4 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith only [h1, hR_ε, hε_HM_pos], by linarith only [h2, hR_ε, hε_HM_pos]⟩
  have hHM_cd : ContDiffOn ℝ ∞ H_M (Metric.ball (0 : Euc 2) (2 * R_M) ×ˢ Metric.ball (0 : Euc 2) (2 * R_M)) :=
    euc4ProdCLE.contDiff.comp_contDiffOn <| contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas heM_max).comp
        (hΞ_str_sm.comp hfg_cd.contMDiff.contMDiffOn (fun p hp => (hHM_ball_sub hp).1))
        (fun p hp => (hHM_ball_sub hp).2)
  have hHM_core : ∀ q ∈ Metric.ball (0 : Euc 2) (2 * R_M), H_M (q, 0) = (q, 0) := fun q hq => by
    have h1 : ‖q‖ < 2 * R_M := mem_ball_zero_iff.mp hq
    have hRM_str : R_M ≤ ρ_str / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hRM_rM : R_M ≤ r_M / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hlt_α : ‖q‖ < r_α := by linarith only [h1, hRM_str, h2ρ_str_α, hρ_str_pos]
    have hlt_rM : ‖q‖ < r_M := by linarith only [h1, hRM_rM, hr_M_pos]
    dsimp only [H_M, f_g]
    have h10 : (WithLp.toLp 2 ![1 + (0 : Euc 2) 0, ε_g * (0 : Euc 2) 1] : Euc 2) = WithLp.toLp 2 ![1, 0] := by
      ext i; fin_cases i <;> simp
    rw [h10, hΞ_str_1 q hlt_α]
    dsimp only [discCoreMap4D]
    rw [(heM_inv q 0 (by simpa using hlt_rM) (by rw [norm_zero]; exact hr_M_pos)).2, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hHM_lin : ∀ v : Euc 2, fderiv ℝ (fun w : Euc 2 => (H_M (0, w)).2) 0 v =
      WithLp.toLp 2 ![a_g * v 0 + b_g * v 1, c_g * v 0 + d_g * v 1] := by
    have hEq_fn : (fun w : Euc 2 => (H_M (0, w)).2) =
        (fun v : Euc 2 => (euc4ToEuc2Prod (e_M (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))))).2) ∘
          (flipEuc2CLE flip_g : Euc 2 → Euc 2) := by
      funext w
      change (euc4ToEuc2Prod (e_M (Ξ_str (WithLp.toLp 2 ![1 + w 0, ε_g * w 1], 0)))).2 =
        (euc4ToEuc2Prod (e_M (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + flipEuc2 flip_g w))))).2
      rw [h1_plus_fl, hΞ_str_core]
    have hdiff : DifferentiableAt ℝ (fun v : Euc 2 => (euc4ToEuc2Prod (e_M (discCoreMap4D F (Φ_fl (WithLp.toLp 2 ![1, 0] + v))))).2) 0 :=
      ((contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt.comp 0 hF1_eM_cd).differentiableAt (by simp)
    rw [hEq_fn, fderiv_comp 0 (by simpa [flipEuc2CLE, flipEuc2_zero] using hdiff) (flipEuc2CLE flip_g).differentiableAt,
      (flipEuc2CLE flip_g).hasFDerivAt.fderiv]
    intro v; simpa [flipEuc2CLE, flipEuc2_zero] using hLg_mat v
  have hRM_open : Metric.ball (0 : Euc 2) R_M ⊆ OpenD2 :=
    Metric.ball_subset_ball (by linarith only [hR_M_le_half])
  obtain ⟨ρ_M, σ_M, hρM_pos, hρM_lt, hσM_pos, hσM_le1, hσM_rw, halign_M⟩ :=
    align_disc_framing_locally_openBase_zoom M_fl.disc M_fl.bij_fderiv 0 hR_M_pos hR_M_pos hRM_open H_M hHM_cd hHM_core hdet_g hHM_lin
  -- Step 8: Compactness separation radii for `C_avoid`, `F`, `D`, `D_contr`, `D_merid` collar/far, and `V_s0`!
  obtain ⟨r_sep_C, hr_sep_C_pos, hr_sep_C_disj⟩ :=
    disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hC_cpt (hC_disj.mono_left (Set.image_mono hK_arc_sub))
  have hBdy_cpt : IsCompact (Set.range b_merid.map) := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      ((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
    exact isCompact_range b_merid.isEmbedding.continuous
  obtain ⟨V_s0, r_sep_V, hVs0_open, hVs0_sub, hBdy_Vs0, hr_sep_V_pos, hVs0_disj_C, hr_sep_V_disj⟩ :=
    extSphere_open_nbhd_disjoint_compact_tube F hBdy_cpt hVseam_open hVseam_bdy hC_cpt hBdy_avoid_C hK_arc_cpt
      (hBdy_avoid_arc.mono_right (Set.image_mono hK_arc_sub))
  let U_outer_open : Set (Euc 2) :=
    Φ_fl_inv ⁻¹' {u : Euc 2 | -δ_s_raw < u 0 ∧ u 0 < 1 + δ_s_raw ∧ |u 1| < r_t_raw}
  have hU_outer_open : IsOpen U_outer_open :=
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const))).preimage
      ((flipEuc2_contDiff flip_t).continuous.comp hΦainv_cd.continuous)
  have hK_arc_sub_Uouter : K_arc ⊆ U_outer_open := by
    rintro _ ⟨u, hu, rfl⟩
    show -δ_s_raw < (Φ_fl_inv (Φ_fl u)) 0 ∧ (Φ_fl_inv (Φ_fl u)) 0 < 1 + δ_s_raw ∧ |(Φ_fl_inv (Φ_fl u)) 1| < r_t_raw
    rw [hΦfl_linv]
    exact ⟨by linarith only [hu.1.1, hδ_half, hδ_s_raw], by linarith only [hu.1.2, hδ_half, hδ_s_raw], by linarith only [hu.2, hr_half, hr_t_raw]⟩
  have hUouter_sub_Kouter : U_outer_open ⊆ K_outer := fun x hx =>
    ⟨Φ_fl_inv x, ⟨⟨hx.1.le, hx.2.1.le⟩, hx.2.2.le⟩, by dsimp only [Φ_fl, Φ_fl_inv, Function.comp_apply]; rw [flipEuc2_involutive, hΦa_rinv]⟩
  let S_F_far : Set M := F.core '' {x : ClosedD2 | x.1 ∉ U_outer_open}
  have hSF_cpt : IsCompact S_F_far :=
    ((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (hU_outer_open.isClosed_compl.preimage continuous_subtype_val) (Set.subset_univ _)).image F.core.continuous
  have hSF_disj : Disjoint (discCoreMap4D F '' K_arc) S_F_far := by
    rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    exact hx₂ ((hF_no_self x₁ (hK_arc_sub hx₁) x₂ hEq).symm ▸ hK_arc_sub_Uouter hx₁)
  obtain ⟨r_sep_F, hr_sep_F_pos, hr_sep_F_disj⟩ :=
    disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hSF_cpt hSF_disj
  let S_D_far : Set M := D.disc.core '' {x : ClosedD2 | 2 * ρ_str ≤ ‖(x : Euc 2) - y_D‖}
  have hSD_cpt : IsCompact S_D_far :=
    ((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)) (Set.subset_univ _)).image D.disc.core.continuous
  have hSD_disj : Disjoint (discCoreMap4D F '' K_arc) S_D_far := by
    rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hy := hD_avoid_arc x₂ ⟨x₁, hK_arc_sub hx₁, hEq.symm⟩
    have h0 : ‖(x₂ : Euc 2) - y_D‖ = 0 := by rw [hy, sub_self, norm_zero]
    have hx2_ge : 2 * ρ_str ≤ ‖(x₂ : Euc 2) - y_D‖ := hx₂
    linarith only [hx2_ge, h0, hρ_str_pos]
  obtain ⟨r_sep_D, hr_sep_D_pos, hr_sep_D_disj⟩ :=
    disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hSD_cpt hSD_disj
  -- Disjointness from `D_contr` core, `D_merid` collar `{2/3 ≤ ‖p.1‖}`, and `M_fl` far core `{2 * ρ_str ≤ ‖q‖}`:
  let S_M_far : Set M := M_fl.disc.core '' {q : ClosedD2 | 2 * ρ_str ≤ ‖(q : Euc 2)‖}
  have hSM_cpt : IsCompact S_M_far :=
    ((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (isClosed_le continuous_const continuous_subtype_val.norm) (Set.subset_univ _)).image M_fl.disc.core.continuous
  have hSM_disj : Disjoint (discCoreMap4D F '' K_arc) S_M_far := by
    rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨q, hq, hEq⟩
    let q' : ClosedD2 := ⟨flipEuc2 flip_b q.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp q.2⟩
    have hEq' : D_merid.disc.core q' = discCoreMap4D F x₁ := by
      change D_merid.disc.framing (q', ⟨0, mem_closedBall_self zero_le_one⟩) = discCoreMap4D F x₁
      rw [← D_merid.disc.extMap_eq (q', ⟨0, mem_closedBall_self zero_le_one⟩)]
      change discCoreMap4D D_merid.disc (flipEuc2 flip_b q.1) = discCoreMap4D F x₁
      rw [← hMfl_core q.1]
      exact (M_fl.disc.extMap_eq (q, ⟨0, mem_closedBall_self zero_le_one⟩)).trans hEq
    have hq0 : flipEuc2 flip_b q.1 = 0 := hM_only q' ⟨x₁, hK_arc_sub hx₁, hEq'.symm⟩
    have hqn : ‖(q : Euc 2)‖ = 0 := by rw [← flipEuc2_norm flip_b q.1, hq0, norm_zero]
    have hq_ge : 2 * ρ_str ≤ ‖(q : Euc 2)‖ := hq
    linarith only [hq_ge, hqn, hρ_str_pos]
  let S_M_col : Set M := D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}
  have hSMcol_cpt : IsCompact S_M_col :=
    ((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
      (isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)))
      (Set.subset_univ _)).image D_merid.disc.framing.continuous
  have hSC_core_cpt : IsCompact (Set.range D_contr.disc.core) := isCompact_range D_contr.disc.core.continuous
  have hZ3far_cpt : IsCompact (S_M_far ∪ S_M_col ∪ Set.range D_contr.disc.core) :=
    (hSM_cpt.union hSMcol_cpt).union hSC_core_cpt
  have hZ3far_disj : Disjoint (discCoreMap4D F '' K_arc) (S_M_far ∪ S_M_col ∪ Set.range D_contr.disc.core) :=
    (hSM_disj.union_right (hM_col_avoid_arc.symm.mono_left (Set.image_mono hK_arc_sub))).union_right
      (hC_avoid_arc.symm.mono_left (Set.image_mono hK_arc_sub))
  obtain ⟨r_sep_Z3, hr_sep_Z3_pos, hr_sep_Z3_disj⟩ :=
    disc_extMap_disjoint_compact_of_core_disjoint F hK_arc_cpt hZ3far_cpt hZ3far_disj
  -- Step 9: Choose `ρ₀`, `η`, align BOTH `D.disc` (`η`) and `M_fl.disc` (`2 * η`), glue `(M_al, C_fl)` via `exists_punctured_merid_contr_cap_ST`, and tube via `bounded_smooth_tube_disc_into_cap`!
  obtain ⟨η_tube, hηt_pos, hηt_8, hηt_bij⟩ := exists_eta_modelFramedTube4D_bijective
  have hC_pos : 0 < C_high := lt_of_lt_of_le hc_low_pos hc_le_C
  set r_sep_all : ℝ := min (min r_tube_max r_v0_raw) (min (min r_sep_C r_sep_V) (min r_sep_F (min r_sep_D r_sep_Z3)))
  have hr_sep_all_pos : 0 < r_sep_all :=
    lt_min (lt_min hr_tube_max hr_v0_raw_pos) (lt_min (lt_min hr_sep_C_pos hr_sep_V_pos) (lt_min hr_sep_F_pos (lt_min hr_sep_D_pos hr_sep_Z3_pos)))
  set ρ₀ : ℝ := min (min ρ_D ρ_M) (min (min (min (1 / 4) ρ_str) ρ_cap) (min (r_sep_all / (2 * C_high)) (min (1 / (2 * C_high)) (r_D / 2))))
  have hρ₀_pos : 0 < ρ₀ := lt_min (lt_min hρD_pos hρM_pos)
    (lt_min (lt_min (lt_min (by norm_num) hρ_str_pos) hρ_cap) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hρ₀_le_D : ρ₀ ≤ ρ_D := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₀_le_M : ρ₀ ≤ ρ_M := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₀_le_qtr : ρ₀ ≤ 1 / 4 := (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ₀_le_str : ρ₀ ≤ ρ_str := (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ₀_le_cap : ρ₀ ≤ ρ_cap := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ₀_le_sep : ρ₀ ≤ r_sep_all / (2 * C_high) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ₀_le_one : ρ₀ ≤ 1 / (2 * C_high) := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ₀_le_rD : ρ₀ ≤ r_D / 2 := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  set η : ℝ := min (min σ_D (σ_M / 2)) (min η_tube (min (δ_arc / 8) (r_t / 8)))
  have hη_pos : 0 < η := lt_min (lt_min hσD_pos (half_pos hσM_pos)) (lt_min hηt_pos (lt_min (by positivity) (by positivity)))
  have hη_le_σD : η ≤ σ_D := (min_le_left _ _).trans (min_le_left _ _)
  have h2η_le_σM : 2 * η ≤ σ_M := by have h : η ≤ σ_M / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hη_le_t : η ≤ η_tube := (min_le_right _ _).trans (min_le_left _ _)
  have hη_8 : η ≤ 1 / 8 := hη_le_t.trans hηt_8
  have hη_s : 2 * η < δ_arc / 2 := by
    have hle : η ≤ δ_arc / 8 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith only [hle, hδ_arc]
  have hη_rt : 2 * η < r_t / 2 := by
    have hle : η ≤ r_t / 8 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith only [hle, hr_t]
  obtain ⟨D_al, hDal_core, hDal_bij, hDal_out, hDal_in, hDal_rng, hDal_int⟩ := halign_D η hη_pos hη_le_σD
  obtain ⟨M_al_disc, hMal_core, hMal_bij, hMal_out, hMal_in, hMal_rng, hMal_int⟩ :=
    halign_M (2 * η) (by positivity) h2η_le_σM
  let M_al : SmoothCap4D (b_merid.flipU flip_b) :=
    { disc := M_al_disc
      bij_fderiv := hMal_bij
      open_disj_bdy := M_fl.open_disj_bdy.mono_left hMal_int }
  have hMfl_inj : Function.Injective M_fl.disc.framing := by
    intro p₁ p₂ hEq
    let q₁ : StandardHandle := (⟨flipEuc2 flip_b p₁.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p₁.1.2⟩, p₁.2)
    let q₂ : StandardHandle := (⟨flipEuc2 flip_b p₂.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p₂.1.2⟩, p₂.2)
    have hH : ∀ p : StandardHandle, M_fl.disc.framing p = D_merid.disc.framing
        (⟨flipEuc2 flip_b p.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p.1.2⟩, p.2) := fun p => by
      change D_merid.disc.extMap (flipU4 flip_b (handleToEuc4 p)) = _
      rw [← D_merid.disc.extMap_eq]; simp [flipU4, handleToEuc4]
    have hq := hM_inj ((hH p₁).symm.trans (hEq.trans (hH p₂)))
    apply Prod.ext
    · apply Subtype.ext
      have := congrArg (fun x : StandardHandle => flipEuc2 flip_b x.1.1) hq
      simpa [flipEuc2_involutive] using this
    · exact (Prod.mk.inj hq).2
  have hMal_eq_Mfl : ∀ p : StandardHandle, (2 / 3 ≤ ‖(p.1 : Euc2)‖ ∨ (p.2 : Euc2) = 0) →
      M_al.disc.framing p = M_fl.disc.framing p := fun p hp => by
    rcases hp with hcol | hv0
    · rw [← M_al.disc.extMap_eq p, ← M_fl.disc.extMap_eq p]
      exact hMal_out p.1.1 p.2.1 (by rw [sub_zero]; linarith only [hcol, hρM_lt, hR_M_le_half])
    · have hp0 : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hv0)
      rw [hp0]; exact congrArg (fun f : C(ClosedD2, M) => f p.1) hMal_core
  have hMal_inj_col_core : ∀ p q : StandardHandle,
      (2 / 3 ≤ ‖(p.1 : Euc2)‖ ∨ (p.2 : Euc2) = 0) →
      (2 / 3 ≤ ‖(q.1 : Euc2)‖ ∨ (q.2 : Euc2) = 0) →
      M_al.disc.framing p = M_al.disc.framing q → p = q := fun p q hp hq hEq =>
    hMfl_inj ((hMal_eq_Mfl p hp).symm.trans (hEq.trans (hMal_eq_Mfl q hq)))
  have hCfl_disj_Mal : Disjoint (C_fl.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (M_al.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    have h1 : C_fl.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := D_contr.flipU_open_eq flip_b
    have h2 : M_fl.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := D_merid.flipU_open_eq flip_b
    exact (h1 ▸ h2 ▸ hC_disj_M).mono_right hMal_int
  have hCfl_tr : ∀ x y : ClosedD2, x ≠ y → C_fl.disc.core x = C_fl.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C_fl.disc) (discCoreMap4D C_fl.disc) x.1 y.1 ≠ 0 := fun x y hxy hEq => by
    let x' : ClosedD2 := ⟨flipEuc2 flip_b x.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp x.2⟩
    let y' : ClosedD2 := ⟨flipEuc2 flip_b y.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp y.2⟩
    have hEq' : D_contr.disc.core x' = D_contr.disc.core y' := by
      have hx := D_contr.flipU_core_eq flip_b x.1
      have hy := D_contr.flipU_core_eq flip_b y.1
      change D_contr.disc.framing (x', ⟨0, mem_closedBall_self zero_le_one⟩) =
        D_contr.disc.framing (y', ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [← D_contr.disc.extMap_eq (x', ⟨0, mem_closedBall_self zero_le_one⟩),
        ← D_contr.disc.extMap_eq (y', ⟨0, mem_closedBall_self zero_le_one⟩)]
      change discCoreMap4D D_contr.disc (flipEuc2 flip_b x.1) = discCoreMap4D D_contr.disc (flipEuc2 flip_b y.1)
      rw [← hx, ← hy]
      exact (C_fl.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        (hEq.trans (C_fl.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
    have hne' : x' ≠ y' := fun h => hxy (Subtype.ext (by
      have := congrArg (fun z : ClosedD2 => flipEuc2 flip_b z.1) h; simpa [x', y', flipEuc2_involutive] using this))
    rw [D_contr.flipU_sign_eq orient flip_b (by
      have h1 : discCoreMap4D D_contr.disc (flipEuc2 flip_b x.1) = D_contr.disc.core x' :=
        D_contr.disc.extMap_eq (x', ⟨0, mem_closedBall_self zero_le_one⟩)
      have h2 : discCoreMap4D D_contr.disc (flipEuc2 flip_b y.1) = D_contr.disc.core y' :=
        D_contr.disc.extMap_eq (y', ⟨0, mem_closedBall_self zero_le_one⟩)
      exact h1.trans (hEq'.trans h2.symm))]
    exact hC_transv x' y' hne' hEq'
  have hCfl_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_fl.disc.core p.1 = C_fl.disc.core p.2}.Finite := by
    let f : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p =>
      (⟨flipEuc2 flip_b p.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p.1.2⟩,
       ⟨flipEuc2 flip_b p.2.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p.2.2⟩)
    have hf_inv : ∀ p, f (f p) = p := fun p => Prod.ext (Subtype.ext (flipEuc2_involutive flip_b p.1.1)) (Subtype.ext (flipEuc2_involutive flip_b p.2.1))
    refine (hC_fin.preimage (f := f) (fun a _ b _ h => by have := congrArg f h; rwa [hf_inv, hf_inv] at this)).subset ?_
    rintro ⟨x, y⟩ ⟨hne, hEq⟩
    refine ⟨fun h => hne (Subtype.ext (by have := congrArg (fun z : ClosedD2 => flipEuc2 flip_b z.1) h; simpa [f, flipEuc2_involutive] using this)), ?_⟩
    change D_contr.disc.framing ((f (x, y)).1, ⟨0, mem_closedBall_self zero_le_one⟩) =
      D_contr.disc.framing ((f (x, y)).2, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [← D_contr.disc.extMap_eq ((f (x, y)).1, ⟨0, mem_closedBall_self zero_le_one⟩),
      ← D_contr.disc.extMap_eq ((f (x, y)).2, ⟨0, mem_closedBall_self zero_le_one⟩)]
    change discCoreMap4D D_contr.disc (flipEuc2 flip_b x.1) = discCoreMap4D D_contr.disc (flipEuc2 flip_b y.1)
    rw [← D_contr.flipU_core_eq flip_b x.1, ← D_contr.flipU_core_eq flip_b y.1]
    exact (C_fl.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
      (hEq.trans (C_fl.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
  have hCfl_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → C_fl.disc.core x = C_fl.disc.core y → C_fl.disc.core x ≠ C_fl.disc.core z := by
    intro x y z hxy hxz hyz hEq hEq2
    let lift : ClosedD2 → ClosedD2 := fun w => ⟨flipEuc2 flip_b w.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp w.2⟩
    have hcore_l : ∀ w : ClosedD2, C_fl.disc.core w = D_contr.disc.core (lift w) := fun w => by
      change C_fl.disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) =
        D_contr.disc.framing (lift w, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [← C_fl.disc.extMap_eq (w, ⟨0, mem_closedBall_self zero_le_one⟩),
        ← D_contr.disc.extMap_eq (lift w, ⟨0, mem_closedBall_self zero_le_one⟩)]
      exact D_contr.flipU_core_eq flip_b w.1
    have hinj : Function.Injective lift := fun a b h => Subtype.ext (by
      have := congrArg (fun w : ClosedD2 => flipEuc2 flip_b w.1) h; simpa [lift, flipEuc2_involutive] using this)
    rw [hcore_l x, hcore_l y] at hEq; rw [hcore_l x, hcore_l z] at hEq2
    exact hC_nt (lift x) (lift y) (lift z) (fun h => hxy (hinj h)) (fun h => hxz (hinj h)) (fun h => hyz (hinj h)) hEq hEq2
  have hC_ord_fin : (orderedDPSet4D (discCoreMap4D D_contr.disc)).Finite := by
    refine (hC_fin.image (fun p : ClosedD2 × ClosedD2 => ((p.1 : Euc2), (p.2 : Euc2)))).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), ?_⟩, rfl⟩
    change D_contr.disc.framing (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩) =
      D_contr.disc.framing (⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [← D_contr.disc.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
      ← D_contr.disc.extMap_eq (⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact hEq
  have hCfl_bal : discSelfInterSignSum orient C_fl.disc = 0 := by
    rw [D_contr.flipU_signSum orient flip_b hC_ord_fin, hC_bal]
  have hVs0_bdy_fl : Set.range (b_merid.flipU flip_b).map ⊆ V_s0 := by
    rw [FramedDiskBoundary.range_flipU]; exact hBdy_Vs0
  obtain ⟨δ_s, F_cap, D_cz, hδs0, hδs8, hCz_zoom, hCz_rng_fl, hCz_core_rng_fl, _hCz_col, hCz_dp, hCz_fin, hCz_nt, hCz_bal,
      hFcap_sm, hFcap_bij, hFcap_notK, hFcap_in, hFcap_out, hFcap_Vs, hFcap_col, hFcap_inj_core, hFcap_disj, hFcap_img⟩ :=
    p1bStep3_exists_punctured_merid_contr_cap_with_zoom orient M_al hMal_inj_col_core C_fl hCfl_disj_Mal
      hCfl_tr hCfl_fin hCfl_nt hCfl_bal hρ₀_pos hρ₀_le_qtr hε_g V_s0 hVs0_open hVs0_bdy_fl (hVseam_K.mono_left hVs0_sub)
  -- Define `Φ_pipe` and `U_pipe`, verify `hmatch_disc` and `hmatch_cap`, then invoke `bounded_smooth_tube_disc_into_cap`!
  let Φ_pipe : Euc4 → M := fun y => Ξ_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
  let U_pipe : Set Euc4 := {y : Euc4 | -(δ_arc / 2) < y 0 ∧ y 0 < 1 + δ_arc / 2 ∧ |y 1| < r_t / 2 ∧ ‖(euc4ToEuc2Prod y).2‖ < 3 / 2}
  have hpipe_to_str : ∀ y ∈ U_pipe, ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2) ∈ U_str := fun y hy => by
    refine ⟨by change -δ_arc / 2 < y 0; linarith only [hy.1], hy.2.1, hy.2.2.1, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith only [hy.2.2.2, hρ₀_le_str, hρ₀_pos]
  have hΦ_pipe_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_pipe U_pipe :=
    hΞ_str_sm.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk ((contDiff_snd.comp euc4ProdCLE.contDiff).const_smul ρ₀)).contMDiff.contMDiffOn hpipe_to_str
  have hΞ_str_inj : Set.InjOn Ξ_str U_str := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hs1 : euc2ProdToEuc4 (S_str q₁) ∈ U_box_euc4 := by
      have hb := hS_in_box q₁ hq₁; exact ⟨hb.1, hb.2.1, hb.2.2.1, by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hb.2.2.2⟩
    have hs2 : euc2ProdToEuc4 (S_str q₂) ∈ U_box_euc4 := by
      have hb := hS_in_box q₂ hq₂; exact ⟨hb.1, hb.2.1, hb.2.2.1, by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hb.2.2.2⟩
    have hS_eq : S_str q₁ = S_str q₂ := by
      have h1 := congrArg (fun m => euc4ToEuc2Prod (e_box m)) hEq
      change euc4ToEuc2Prod (e_box (Ξ₀_fl (euc2ProdToEuc4 (S_str q₁)))) =
        euc4ToEuc2Prod (e_box (Ξ₀_fl (euc2ProdToEuc4 (S_str q₂)))) at h1
      rw [heb_left _ hs1, heb_left _ hs2, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      exact h1
    exact hS_inj hq₁ hq₂ hS_eq
  have hΦ_pipe_inj : Set.InjOn Φ_pipe U_pipe := fun y₁ hy₁ y₂ hy₂ hEq => by
    have hp := hΞ_str_inj (hpipe_to_str y₁ hy₁) (hpipe_to_str y₂ hy₂) hEq
    have ha := (Prod.mk.inj hp).1
    have hb := smul_right_injective (Euc 2) hρ₀_pos.ne' (Prod.mk.inj hp).2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod y₁, ← euc2ProdToEuc4_euc4ToEuc2Prod y₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext ha hb)
  have hΦ_pipe_bij : ∀ y ∈ U_pipe, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_pipe y) ∘ Φ_pipe) y) := by
    intro y hy
    have hq := hpipe_to_str y hy
    have hb := hS_in_box _ hq
    set s := S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
    have h1_open : Φ_fl s.1 ∈ OpenD2 := (hΦfl_rect s.1 ⟨hb.1.le, hb.2.1.le⟩ hb.2.2.1.le).1
    have h2_cl : flipEuc2 flip_F s.2 ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact (hb.2.2.2.trans hr_v0_lt1).le
    let p_sh : StandardHandle := (⟨Φ_fl s.1, Metric.ball_subset_closedBall h1_open⟩, ⟨flipEuc2 flip_F s.2, h2_cl⟩)
    let L_scale : Euc4 →L[ℝ] (Euc 2 × Euc 2) :=
      ((ContinuousLinearMap.id ℝ (Euc 2)).prodMap (ρ₀ • ContinuousLinearMap.id ℝ (Euc 2))).comp (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2))
    let T_fl : Euc 2 × Euc 2 → Euc4 := fun q => euc2ProdToEuc4 (Φ_fl q.1, flipEuc2 flip_F q.2)
    have hLsc_bij : Function.Bijective L_scale :=
      (Function.bijective_id.prodMap ⟨fun v₁ v₂ h => smul_right_injective (Euc 2) hρ₀_pos.ne' h,
        fun w => ⟨ρ₀⁻¹ • w, by simp only [smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]⟩⟩).comp euc4ProdCLE.bijective
    have hTfl_hfd : HasFDerivAt T_fl
        ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
          ((fderiv ℝ Φ_fl s.1).prodMap (flipEuc2CLE flip_F : Euc 2 →L[ℝ] Euc 2))) s := by
      have hd1 := (hΦfl_cd.differentiable (by simp) _).hasFDerivAt.comp s hasFDerivAt_fst
      have hd2 := (flipEuc2CLE flip_F).hasFDerivAt.comp s hasFDerivAt_snd
      exact euc4ProdCLE.symm.hasFDerivAt.comp s (hd1.prodMk hd2)
    let c := chartAt Euc4 (Φ_pipe y)
    have hval_s : F.extMap (T_fl s) = Φ_pipe y := by dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl, T_fl, s]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hF_diff : DifferentiableAt ℝ (c ∘ F.extMap) (T_fl s) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (hval_s ▸ mem_chart_source _ _))).comp (T_fl s) F.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hS_at : DifferentiableAt ℝ S_str (L_scale y) := (hS_cd.contDiffAt (hU_str_open.mem_nhds hq)).differentiableAt (by simp)
    have hcomp_eq : c ∘ Φ_pipe = (((c ∘ F.extMap) ∘ T_fl) ∘ S_str) ∘ L_scale := by
      funext z; change c (Ξ_str ((euc4ToEuc2Prod z).1, ρ₀ • (euc4ToEuc2Prod z).2)) =
        c (F.extMap (T_fl (S_str ((euc4ToEuc2Prod z).1, ρ₀ • (euc4ToEuc2Prod z).2))))
      dsimp only [Ξ_str, Ξ₀_fl, T_fl]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have htot := ((hF_diff.hasFDerivAt.comp s hTfl_hfd).comp (L_scale y) hS_at.hasFDerivAt).comp y L_scale.hasFDerivAt
    rw [hcomp_eq, htot.fderiv]
    have hF_bij_s : Function.Bijective (fderiv ℝ (c ∘ F.extMap) (T_fl s)) := by
      have hTs_eq : T_fl s = handleToEuc4 p_sh := rfl
      have hc_eq : c = chartAt Euc4 (F.extMap (handleToEuc4 p_sh)) := by rw [← hTs_eq, hval_s]
      rw [hTs_eq, hc_eq]; exact hF_bij p_sh
    exact hF_bij_s.comp ((euc4ProdCLE.symm.bijective.comp ((hΦfl_bij s.1).prodMap (flipEuc2CLE flip_F).bijective)).comp ((hS_bij _ hq).comp hLsc_bij))
  have hΦ_pipe_avoid : ∀ y ∈ U_pipe, Φ_pipe y ∉ K := fun y hy => by
    have hb := hS_in_box _ (hpipe_to_str y hy)
    set s := S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)
    have h1_cl : Φ_fl s.1 ∈ ClosedD2 := Metric.ball_subset_closedBall (hΦfl_rect s.1 ⟨hb.1.le, hb.2.1.le⟩ hb.2.2.1.le).1
    have h2_cl : flipEuc2 flip_F s.2 ∈ ClosedD2 := by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact (hb.2.2.2.trans hr_v0_lt1).le
    let p_sh : StandardHandle := (⟨Φ_fl s.1, h1_cl⟩, ⟨flipEuc2 flip_F s.2, h2_cl⟩)
    exact Set.disjoint_left.mp F.disjoint_K ⟨p_sh, (F.extMap_eq p_sh).symm.trans (by
      dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl, p_sh, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4])⟩
  have hmatch_disc : ∀ x w : Euc 2, 15 / 16 * ρ₀ < ‖x - y_D‖ → ‖x - y_D‖ ≤ ρ₀ → ‖w‖ ^ 2 ≤ 2 →
      D_al.extMap (euc2ProdToEuc4 (x, w)) = Φ_pipe (euc2ProdToEuc4 (η • w, ρ₀⁻¹ • (x - y_D))) := fun x w _ hx hw => by
    rw [hDal_in x w (hx.trans hρ₀_le_D) hw]
    have hxw_in : (x, η • w) ∈ Metric.ball y_D (2 * R_D) ×ˢ Metric.ball (0 : Euc 2) (2 * R_D) := by
      refine ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith only [hx, hρ₀_le_D, hρD_lt, hR_D_pos], ?_⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
      have hw_lt2 : ‖w‖ < 2 := by nlinarith only [hw, norm_nonneg w]
      have h1 : η * ‖w‖ < σ_D * 2 := by nlinarith only [hη_le_σD, hw_lt2, hη_pos, norm_nonneg w]
      linarith only [h1, hσD_rw, hR_D_pos]
    have hsrc : Ξ_str (η • w, x - y_D) ∈ e_D.source := (hHD_ball_sub hxw_in).2
    have htgt : e_D (Ξ_str (η • w, x - y_D)) ∈ e_D.target := e_D.map_source hsrc
    rw [heD_tgt] at htgt; rcases htgt with ⟨⟨x', w'⟩, ⟨hx', hw'⟩, hEq⟩
    dsimp only [H_D]; rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hinv := (heD_inv x' w' (by rwa [Metric.mem_ball, dist_eq_norm] at hx') (mem_ball_zero_iff.mp hw')).1
    rw [← hinv, hEq, e_D.left_inv hsrc]
    dsimp only [Φ_pipe]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
  have hmatch_cap : ∀ x w : Euc 2, 1 / 2 * ρ₀ ≤ ‖x - y_D‖ → ‖x - y_D‖ < 9 / 16 * ρ₀ → ‖w‖ ^ 2 ≤ 2 →
      F_cap (euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • (x - y_D), (1 / 2 : ℝ) • w)) =
        Φ_pipe (euc2ProdToEuc4 (WithLp.toLp 2 ![1 - η * w 0, η * w 1],
          ((1 / (2 * ‖ρ₀⁻¹ • (x - y_D)‖ ^ 2)) : ℝ) • (ρ₀⁻¹ • (x - y_D)))) := fun x w hx_lo hx_hi hw => by
    set u : Euc 2 := ρ₀⁻¹ • (x - y_D)
    have hu_norm : ‖u‖ = ρ₀⁻¹ * ‖x - y_D‖ := by dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hu_lo : 1 / 2 ≤ ‖u‖ := by rw [hu_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx_lo]
    have hu_hi : ‖u‖ < 9 / 16 := by rw [hu_norm, inv_mul_eq_div, div_lt_iff₀ hρ₀_pos]; linarith only [hx_hi]
    have hu_pos : 0 < ‖u‖ := by linarith only [hu_lo]
    have hy_eq : (ρ₀ / 2)⁻¹ • (x - y_D) = (2 : ℝ) • u := by
      dsimp only [u]; rw [smul_smul]; congr 1; field_simp [hρ₀_pos.ne']
    have hy_norm : ‖(ρ₀ / 2)⁻¹ • (x - y_D)‖ = 2 * ‖u‖ := by
      rw [hy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hci_2u : circleInv2D ((2 : ℝ) • u) = ((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u := by
      unfold circleInv2D; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_smul]
      congr 1; field_simp [hu_pos.ne']
    have hw_half_lt1 : ‖(1 / 2 : ℝ) • w‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith only [hw, norm_nonneg w]
    rw [hFcap_out (euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • (x - y_D), (1 / 2 : ℝ) • w))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_norm]; linarith only [hu_lo, hρ₀_le_qtr])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_norm]; linarith only [hu_hi])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hw_half_lt1)]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_eq, hci_2u]
    set q : Euc 2 := ρ₀ • (((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u)
    set w' : Euc 2 := normalTubeSignCLE ε_g hε_g ((1 / 2 : ℝ) • w)
    have hq_norm : ‖q‖ ≤ ρ₀ := by
      dsimp only [q]; rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * ‖u‖ ^ 2))]
      have h1 : 1 / (2 * ‖u‖ ^ 2) * ‖u‖ ≤ 1 := by
        have : 1 / (2 * ‖u‖ ^ 2) * ‖u‖ = 1 / (2 * ‖u‖) := by field_simp [hu_pos.ne']
        rw [this, div_le_one (by linarith only [hu_pos])]; linarith only [hu_lo]
      nlinarith only [h1, hρ₀_pos]
    have hw'_sq : ‖w'‖ ^ 2 ≤ 2 := by
      dsimp only [w']; rw [normalTubeSignCLE_norm]; nlinarith only [hw_half_lt1, norm_nonneg ((1 / 2 : ℝ) • w)]
    change M_al_disc.extMap (euc2ProdToEuc4 (q, w')) = _
    rw [hMal_in q w' (by rw [sub_zero]; exact hq_norm.trans hρ₀_le_M) hw'_sq]
    have h2ηw' : (2 * η) • w' = η • normalTubeSignCLE ε_g hε_g w := by
      dsimp only [w']; rw [map_smul, smul_smul]; congr 1; ring
    have hqw_in : (q, (2 * η) • w') ∈ Metric.ball (0 : Euc 2) (2 * R_M) ×ˢ Metric.ball (0 : Euc 2) (2 * R_M) := by
      refine ⟨by rw [mem_ball_zero_iff]; linarith only [hq_norm, hρ₀_le_M, hρM_lt, hR_M_pos], ?_⟩
      rw [h2ηw', mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos, normalTubeSignCLE_norm]
      have hw_lt2 : ‖w‖ < 2 := by nlinarith only [hw, norm_nonneg w]
      have h1 : η * ‖w‖ < (σ_M / 2) * 2 := by nlinarith only [h2η_le_σM, hw_lt2, hη_pos, norm_nonneg w]
      linarith only [h1, hσM_rw, hR_M_pos]
    have hsrc : Ξ_str (f_g (q, (2 * η) • w')) ∈ e_M.source := (hHM_ball_sub hqw_in).2
    have htgt : e_M (Ξ_str (f_g (q, (2 * η) • w'))) ∈ e_M.target := e_M.map_source hsrc
    rw [heM_tgt] at htgt; rcases htgt with ⟨⟨q', v'⟩, ⟨hq', hv'⟩, hEq⟩
    dsimp only [H_M]; rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hinv := (heM_inv q' v' (by simpa [Metric.mem_ball, dist_eq_norm] using hq') (mem_ball_zero_iff.mp hv')).1
    rw [← hinv, hEq, e_M.left_inv hsrc]
    dsimp only [Φ_pipe, f_g]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h2ηw']
    congr 1; apply Prod.ext
    · ext i; fin_cases i
      · change 1 + η * (-(w 0)) = 1 - η * w 0; ring
      · change ε_g * (η * (ε_g * w 1)) = η * w 1
        rcases hε_g with hε | hε <;> rw [hε] <;> ring
    · rfl
  have hcl_open : Metric.closedBall y_D ρ₀ ⊆ OpenD2 := fun x hx =>
    h2rD_open (by rw [Metric.mem_ball]; have hle := Metric.mem_closedBall.mp hx; linarith only [hle, hρ₀_le_rD, hr_D_pos])
  obtain ⟨D', hD'_bij, hD'_out_fr, hD'_out, hD'_tube, hD'_in, hD'_rng, hD'_int⟩ :=
    bounded_smooth_tube_disc_into_cap D_al hDal_bij F_cap hFcap_sm hFcap_bij hFcap_notK
      y_D hρ₀_pos hcl_open hη_pos hη_8 hη_s hη_rt (hηt_bij η hη_pos hη_le_t)
      Φ_pipe hΦ_pipe_sm hΦ_pipe_bij hΦ_pipe_avoid hmatch_disc hmatch_cap
  -- Step 10: Verify tube bounds `r_in`, `r_out`, global disjointness, and Zone-3 local/global core properties!
  set r_in : ℝ := (c_low / 4) * ρ₀
  set r_out : ℝ := (3 / 2) * C_high * ρ₀
  have hr_in_pos : 0 < r_in := by positivity
  have hr_in_lt : r_in < r_out := by dsimp only [r_in, r_out]; nlinarith only [hc_le_C, hc_low_pos, hρ₀_pos]
  have hr_out_lt_sep : r_out < r_sep_all := by
    have h1 : 2 * C_high * ρ₀ ≤ r_sep_all := by
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * C_high)).mp hρ₀_le_sep; linarith only [h2]
    dsimp only [r_out]; nlinarith only [h1, hC_pos, hρ₀_pos]
  have hr_out_le : r_out ≤ min 1 r_tube_max := by
    refine le_min ?_ ?_
    · have h1 : 2 * C_high * ρ₀ ≤ 1 := by
        have h2 := (le_div_iff₀ (by positivity : 0 < 2 * C_high)).mp hρ₀_le_one; linarith only [h2]
      dsimp only [r_out]; nlinarith only [h1, hC_pos, hρ₀_pos]
    · exact hr_out_lt_sep.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hUtube_sub : Φ_pipe '' U_pipe ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) := by
    rintro _ ⟨y, hy, rfl⟩
    have hq := hpipe_to_str y hy
    have hb := hS_in_box _ hq
    have hann := hS_ann _ hq
    refine ⟨euc2ProdToEuc4 (Φ_fl (S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)).1,
        flipEuc2 flip_F (S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)).2),
      ⟨(Φ_fl (S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)).1,
        flipEuc2 flip_F (S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)).2),
        ⟨⟨(S_str _).1, ⟨⟨hb.1.le, hb.2.1.le⟩, hb.2.2.1.le⟩, rfl⟩, ?_⟩, rfl⟩, ?_⟩
    · rw [mem_ball_zero_iff, flipEuc2_norm]
      have hn : ‖ρ₀ • (euc4ToEuc2Prod y).2‖ < (3 / 2) * ρ₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith only [hy.2.2.2, hρ₀_pos]
      dsimp only [r_out]; nlinarith only [hann.2, hn, hC_pos]
    · dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have htube_shell : ∀ x : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(x : Euc 2) - y_D‖ → ‖(x : Euc 2) - y_D‖ < ρ₀ →
      ∃ x_F ∈ K_arc, ∃ b_F : Euc 2, r_in < ‖b_F‖ ∧ ‖b_F‖ < r_out ∧
        D'.core x = F.extMap (euc2ProdToEuc4 (x_F, b_F)) := by
    intro x hx_lo hx_hi; rw [hD'_tube x hx_lo hx_hi]
    set u : Euc 2 := ρ₀⁻¹ • ((x : Euc 2) - y_D)
    have hu_norm : ‖u‖ = ρ₀⁻¹ * ‖(x : Euc 2) - y_D‖ := by dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hu_Icc : ‖u‖ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by rw [hu_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx_lo],
       by rw [hu_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx_hi]⟩
    have hm := modelFramedTube4D_mem_pipeBox hη_pos hη_8 hη_s hη_rt hu_Icc.1 hu_Icc.2 (by simp : ‖(0 : Euc 2)‖ ^ 2 ≤ 2)
    set y := modelFramedTube4D η (euc2ProdToEuc4 (u, 0))
    have hy : y ∈ U_pipe := ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2⟩
    have hq := hpipe_to_str y hy; have hb := hS_in_box _ hq; have hann := hS_ann _ hq
    refine ⟨Φ_fl (S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)).1,
      ⟨(S_str _).1, ⟨⟨hb.1.le, hb.2.1.le⟩, hb.2.2.1.le⟩, rfl⟩,
      flipEuc2 flip_F (S_str ((euc4ToEuc2Prod y).1, ρ₀ • (euc4ToEuc2Prod y).2)).2, ?_, ?_, ?_⟩
    · rw [flipEuc2_norm]
      have hn : (1 / 4) * ρ₀ < ‖ρ₀ • (euc4ToEuc2Prod y).2‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith only [hm.2.2.2.1, hρ₀_pos]
      dsimp only [r_in]; nlinarith only [hann.1, hn, hc_low_pos]
    · rw [flipEuc2_norm]
      have hn : ‖ρ₀ • (euc4ToEuc2Prod y).2‖ < (3 / 2) * ρ₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith only [hm.2.2.2.2, hρ₀_pos]
      dsimp only [r_out]; nlinarith only [hann.2, hn, hC_pos]
    · dsimp only [Φ_pipe, Ξ_str, Ξ₀_fl]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Helper: norm rescaling `‖(ρ₀ / 2)⁻¹ • (x - y_D)‖ = 2 * ‖x - y_D‖ / ρ₀`:
  have hy_sc_norm : ∀ x : Euc 2, ‖(ρ₀ / 2)⁻¹ • (x - y_D)‖ = ‖x - y_D‖ / (ρ₀ / 2) := fun x => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ₀_pos), inv_mul_eq_div]
  have hFcap_img_sub : F_cap '' {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod y).2‖ ≤ 3 / 4} ⊆
      Set.range D_contr.disc.framing ∪ Set.range D_merid.disc.framing ∪ V_s0 := by
    refine hFcap_img.trans ?_
    have h1 : Set.range C_fl.disc.framing = Set.range D_contr.disc.framing := D_contr.flipU_range_eq flip_b
    have h2 : Set.range M_al.disc.framing ⊆ Set.range D_merid.disc.framing := hMal_rng.trans (D_merid.flipU_range_eq flip_b).subset
    rw [h1]; exact Set.union_subset_union_left _ (Set.union_subset_union_right _ h2)
  have hMcol_al_sub : M_al.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖} ⊆
      D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖} := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hMal_eq_Mfl p (Or.inl hp)]
    let q : StandardHandle := (⟨flipEuc2 flip_b p.1.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp p.1.2⟩, p.2)
    refine ⟨q, by change 2 / 3 ≤ ‖flipEuc2 flip_b p.1.1‖; rw [flipEuc2_norm]; exact hp, ?_⟩
    rw [← D_merid.disc.extMap_eq q]; change D_merid.disc.extMap (handleToEuc4 q) = D_merid.disc.extMap (flipU4 flip_b (handleToEuc4 p))
    simp [flipU4, handleToEuc4, q]
  have hDisj_C : Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out))) C_avoid :=
    hr_sep_C_disj.mono_left (Set.image_mono (Set.image_mono (Set.prod_mono_right (Metric.ball_subset_ball
      (hr_out_lt_sep.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))))))
  have hDisj_V : Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out))) V_s0 :=
    hr_sep_V_disj.mono_left (Set.image_mono (Set.image_mono (Set.prod_mono_right (Metric.ball_subset_ball
      (hr_out_lt_sep.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))))))
  -- Package ALL conclusions!
  refine ⟨D', flip_b, D_cz, F_cap, ρ₀, δ_s, r_in, r_out, K_arc, Φ_pipe '' U_pipe, V_s0,
    hρ₀_pos, le_min hρ₀_le_cap hρ₀_le_qtr, hcl_open, hδs0, hδs8, hr_in_pos, hr_in_lt, hr_out_le,
    hK_arc_cpt, hK_arc_sub,
    ⟨0, ⟨⟨by change -δ_arc ≤ (0 : Euc 2) 0; simp only [PiLp.zero_apply]; linarith only [hδ_arc],
          by change (0 : Euc 2) 0 ≤ 1 + δ_arc; simp only [PiLp.zero_apply]; linarith only [hδ_arc]⟩, by simp [hr_t.le]⟩, hΦfl_0⟩,
    ⟨WithLp.toLp 2 ![1, 0], ⟨⟨by change -δ_arc ≤ 1; linarith only [hδ_arc], by change (1 : ℝ) ≤ 1 + δ_arc; linarith only [hδ_arc]⟩,
      by change |(0 : ℝ)| ≤ r_t; simpa using hr_t.le⟩, hΦfl_1⟩,
    hUtube_sub, hDisj_C, hVs0_open, hVs0_sub, hBdy_Vs0, hVs0_disj_C, hDisj_V.mono_left hUtube_sub,
    hflip_b_sign,
    hCz_zoom,
    hCz_rng_fl.trans (D_contr.flipU_range_eq flip_b),
    hCz_core_rng_fl.trans (by
      ext m; constructor
      · rintro ⟨u, rfl⟩
        let u' : ClosedD2 := ⟨flipEuc2 flip_b u.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp u.2⟩
        refine ⟨u', ?_⟩
        change D_contr.disc.framing (u', ⟨0, mem_closedBall_self zero_le_one⟩) =
          C_fl.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← D_contr.disc.extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩),
          ← C_fl.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
        exact (D_contr.flipU_core_eq flip_b u.1).symm
      · rintro ⟨u, rfl⟩
        let u' : ClosedD2 := ⟨flipEuc2 flip_b u.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp u.2⟩
        refine ⟨u', ?_⟩
        change C_fl.disc.framing (u', ⟨0, mem_closedBall_self zero_le_one⟩) =
          D_contr.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← D_contr.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩),
          ← C_fl.disc.extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)]
        have h := D_contr.flipU_core_eq flip_b u'.1
        change discCoreMap4D (D_contr.flipU flip_b).disc u'.1 = discCoreMap4D D_contr.disc u.1
        simpa [u', flipEuc2_involutive] using h),
    hCz_dp, hCz_fin, hCz_nt, hCz_bal, hD'_bij,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Zone 1 exact core equality
    intro x hx; rw [hD'_out x hx, hDal_core]
  · -- Zone 1 `EventuallyEq` on `discCoreMap4D`
    intro x hx_open hx_gt
    have hO : IsOpen (OpenD2 ∩ {q : Euc 2 | ρ₀ < ‖q - y_D‖}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
    filter_upwards [hO.mem_nhds ⟨hx_open, hx_gt⟩] with q ⟨hq_open, hq_gt⟩
    let q_cl : ClosedD2 := ⟨q, Metric.ball_subset_closedBall hq_open⟩
    change D'.extMap (handleToEuc4 (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      D.disc.extMap (handleToEuc4 (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩))
    rw [D'.extMap_eq (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩),
      D.disc.extMap_eq (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩)]
    change D'.core q_cl = D.disc.core q_cl
    rw [hD'_out q_cl hq_gt.le, hDal_core]
  · -- Zone 3 `F_cap` formula
    exact hD'_in
  · -- Zone 3a exact `D_cz.disc.core`
    intro x hx
    have hx_lt : ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := by nlinarith only [hx, hδs0, hρ₀_pos, hρ₀_le_qtr]
    rw [hD'_in x hx_lt, hFcap_in _
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_iff₀ (half_pos hρ₀_pos)]; linarith only [hx])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_lt_one)]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, normalTubeSignCLE_zero]; rfl
  · -- Zone 3a `EventuallyEq` on `discCoreMap4D`
    intro x hx
    have hO : IsOpen {q : Euc 2 | ‖q - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2)} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    filter_upwards [hO.mem_nhds hx] with q hq
    have hq_lt : ‖q - y_D‖ < 1 / 2 * ρ₀ := by nlinarith only [hq, hδs0, hρ₀_pos, hρ₀_le_qtr]
    have hq_cl_mem : q ∈ ClosedD2 := Metric.ball_subset_closedBall (hcl_open (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hq_lt, hρ₀_pos]))
    let q_cl : ClosedD2 := ⟨q, hq_cl_mem⟩
    change D'.extMap (handleToEuc4 (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [D'.extMap_eq (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩)]
    change D'.core q_cl = discCoreMap4D D_cz.disc _
    rw [hD'_in q_cl hq_lt, hFcap_in _
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_iff₀ (half_pos hρ₀_pos)]; linarith only [hq])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_lt_one)]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, normalTubeSignCLE_zero]; rfl
  · -- Zone 3 seam `V_s0`
    intro x hlo hhi
    have hx_lt : ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := by nlinarith only [hhi, hρ₀_pos, hρ₀_le_qtr]
    rw [hD'_in x hx_lt]
    exact hFcap_Vs _
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [hlo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_iff₀ (half_pos hρ₀_pos)]; linarith only [hhi])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num)
  · -- Zone 3 outer-seam collar `D_merid '' {2/3 ≤ ‖p.1‖}`
    intro x hlo hhi
    have hx_lt : ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := by nlinarith only [hhi, hρ₀_pos, hρ₀_le_qtr]
    rw [hD'_in x hx_lt]
    exact hMcol_al_sub (hFcap_col _
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [hlo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_iff₀ (half_pos hρ₀_pos)]; linarith only [hhi])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num))
  · -- Zone 3b exact `D_merid` core
    intro x hlo hhi
    rw [hD'_in x hhi, hFcap_out _
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [hlo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_lt_iff₀ (half_pos hρ₀_pos)]; linarith only [hhi, hρ₀_pos])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_lt_one)]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, normalTubeSignCLE_zero]
    set q : Euc 2 := ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D))
    have hq_cl : q ∈ ClosedD2 := by
      have hy_pos : 0 < ‖(ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D)‖ := by
        rw [hy_sc_norm]; exact div_pos (by nlinarith only [hlo, hρ₀_pos]) (half_pos hρ₀_pos)
      rw [mem_closedBall_zero_iff]; dsimp only [q]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos, circleInv2D_norm (norm_pos_iff.mp hy_pos),
        hy_sc_norm, inv_div, ← mul_div_assoc]
      rw [div_le_one (by nlinarith only [hlo, hρ₀_pos])]; nlinarith only [hlo, hρ₀_pos]
    let q_c : ClosedD2 := ⟨q, hq_cl⟩
    change M_al.disc.extMap (handleToEuc4 (q_c, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [M_al.disc.extMap_eq]; change M_al.disc.core q_c = _
    rw [congrArg (fun f : C(ClosedD2, M) => f q_c) hMal_core]
    change M_fl.disc.framing (q_c, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← M_fl.disc.extMap_eq (q_c, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact hMfl_core q
  · -- Zone 3b `EventuallyEq` on `discCoreMap4D`
    intro x hlo hhi
    have hO : IsOpen {q : Euc 2 | 5 / 8 * ρ₀ ^ 2 < ‖q - y_D‖ ∧ ‖q - y_D‖ < 1 / 2 * ρ₀} :=
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
    filter_upwards [hO.mem_nhds ⟨hlo, hhi⟩] with q ⟨hq_lo, hq_hi⟩
    have hq_cl_mem : q ∈ ClosedD2 := Metric.ball_subset_closedBall (hcl_open (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hq_hi, hρ₀_pos]))
    let q_cl : ClosedD2 := ⟨q, hq_cl_mem⟩
    change D'.extMap (handleToEuc4 (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [D'.extMap_eq (q_cl, ⟨0, mem_closedBall_self zero_le_one⟩)]
    change D'.core q_cl = _
    rw [hD'_in q_cl hq_hi, hFcap_out _
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [hq_lo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_lt_iff₀ (half_pos hρ₀_pos)]; linarith only [hq_hi, hρ₀_pos])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_lt_one)]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, normalTubeSignCLE_zero]
    set u : Euc 2 := ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (q - y_D))
    have hu_cl : u ∈ ClosedD2 := by
      have hy_pos : 0 < ‖(ρ₀ / 2)⁻¹ • (q - y_D)‖ := by
        rw [hy_sc_norm]; exact div_pos (by nlinarith only [hq_lo, hρ₀_pos]) (half_pos hρ₀_pos)
      rw [mem_closedBall_zero_iff]; dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos, circleInv2D_norm (norm_pos_iff.mp hy_pos),
        hy_sc_norm, inv_div, ← mul_div_assoc]
      rw [div_le_one (by nlinarith only [hq_lo, hρ₀_pos])]; nlinarith only [hq_lo, hρ₀_pos]
    let u_c : ClosedD2 := ⟨u, hu_cl⟩
    change M_al.disc.extMap (handleToEuc4 (u_c, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [M_al.disc.extMap_eq]; change M_al.disc.core u_c = _
    rw [congrArg (fun f : C(ClosedD2, M) => f u_c) hMal_core]
    change M_fl.disc.framing (u_c, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← M_fl.disc.extMap_eq (u_c, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact hMfl_core u
  · -- Zone 3b `InjOn`
    intro x₁ hx₁ x₂ hx₂ hEq
    rw [hD'_in x₁ hx₁.2, hD'_in x₂ hx₂.2] at hEq
    have hu₁ : (ρ₀ / 2)⁻¹ • ((x₁ : Euc 2) - y_D) ∈ {u : Euc2 | (1 / 2 : ℝ) * ρ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
      ⟨by rw [hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [hx₁.1],
       by rw [hy_sc_norm, div_le_one (half_pos hρ₀_pos)]; linarith only [hx₁.2]⟩
    have hu₂ : (ρ₀ / 2)⁻¹ • ((x₂ : Euc 2) - y_D) ∈ {u : Euc2 | (1 / 2 : ℝ) * ρ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
      ⟨by rw [hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [hx₂.1],
       by rw [hy_sc_norm, div_le_one (half_pos hρ₀_pos)]; linarith only [hx₂.2]⟩
    have hEq_u := hFcap_inj_core hu₁ hu₂ hEq
    apply Subtype.ext
    exact sub_left_inj.mp (smul_right_injective (Euc 2) (inv_ne_zero (half_pos hρ₀_pos).ne') hEq_u)
  · -- Zone 3a disjoint from Zone 3b
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hx₁' : ‖(x₁ : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 := hx₁
    have hx₁_lt : ‖(x₁ : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := by nlinarith only [hx₁', hρ₀_pos, hρ₀_le_qtr]
    rw [hD'_in x₁ hx₁_lt] at hEq; rw [hD'_in x₂ hx₂.2] at hEq
    exact Set.disjoint_left.mp hFcap_disj
      ⟨euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • ((x₁ : Euc 2) - y_D), 0),
       ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_lt_iff₀ (half_pos hρ₀_pos)]; linarith only [hx₁'],
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩, rfl⟩
      ⟨euc2ProdToEuc4 ((ρ₀ / 2)⁻¹ • ((x₂ : Euc 2) - y_D), 0),
       ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [hx₂.1],
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_one (half_pos hρ₀_pos)]; linarith only [hx₂.2],
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩, hEq⟩
  · -- Zone 2 `InjOn`
    intro x₁ hx₁ x₂ hx₂ hEq
    rw [hD'_tube x₁ hx₁.1 hx₁.2, hD'_tube x₂ hx₂.1 hx₂.2] at hEq
    set u₁ : Euc 2 := ρ₀⁻¹ • ((x₁ : Euc 2) - y_D)
    set u₂ : Euc 2 := ρ₀⁻¹ • ((x₂ : Euc 2) - y_D)
    have hu₁_norm : ‖u₁‖ = ρ₀⁻¹ * ‖(x₁ : Euc 2) - y_D‖ := by dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hu₂_norm : ‖u₂‖ = ρ₀⁻¹ * ‖(x₂ : Euc 2) - y_D‖ := by dsimp only [u₂]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hu₁_Icc : ‖u₁‖ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by rw [hu₁_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx₁.1],
       by rw [hu₁_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx₁.2]⟩
    have hu₂_Icc : ‖u₂‖ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by rw [hu₂_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx₂.1],
       by rw [hu₂_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx₂.2]⟩
    have hm1 := modelFramedTube4D_mem_pipeBox hη_pos hη_8 hη_s hη_rt hu₁_Icc.1 hu₁_Icc.2 (by simp : ‖(0 : Euc 2)‖ ^ 2 ≤ 2)
    have hm2 := modelFramedTube4D_mem_pipeBox hη_pos hη_8 hη_s hη_rt hu₂_Icc.1 hu₂_Icc.2 (by simp : ‖(0 : Euc 2)‖ ^ 2 ≤ 2)
    have hmt_eq : modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0)) = modelFramedTube4D η (euc2ProdToEuc4 (u₂, 0)) :=
      hΦ_pipe_inj ⟨hm1.1, hm1.2.1, hm1.2.2.1, hm1.2.2.2.2⟩ ⟨hm2.1, hm2.2.1, hm2.2.2.1, hm2.2.2.2.2⟩ hEq
    have hS_eq : tubeProfileS ‖u₁‖ = tubeProfileS ‖u₂‖ := by
      simpa [modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1 0) hmt_eq
    have hvec_eq : (tubeProfileR ‖u₁‖ / ‖u₁‖) • u₁ = (tubeProfileR ‖u₂‖ / ‖u₂‖) • u₂ := by
      simpa [modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hmt_eq
    have hR1_pos : 0 < tubeProfileR ‖u₁‖ := by linarith only [tubeProfileR_ge_half hu₁_Icc.1 hu₁_Icc.2]
    have hR2_pos : 0 < tubeProfileR ‖u₂‖ := by linarith only [tubeProfileR_ge_half hu₂_Icc.1 hu₂_Icc.2]
    have hu1_pos : 0 < ‖u₁‖ := by linarith only [hu₁_Icc.1]
    have hu2_pos : 0 < ‖u₂‖ := by linarith only [hu₂_Icc.1]
    have hR_eq : tubeProfileR ‖u₁‖ = tubeProfileR ‖u₂‖ := by
      have hn := congrArg norm hvec_eq; simp only [norm_smul, Real.norm_eq_abs] at hn
      rw [abs_of_pos (div_pos hR1_pos hu1_pos), abs_of_pos (div_pos hR2_pos hu2_pos),
        div_mul_cancel₀ _ hu1_pos.ne', div_mul_cancel₀ _ hu2_pos.ne'] at hn; exact hn
    have hnorm_eq : ‖u₁‖ = ‖u₂‖ := tubeProfile_injOn hu₁_Icc hu₂_Icc (Prod.ext hS_eq hR_eq)
    have hu_eq : u₁ = u₂ := by
      rw [hR_eq, hnorm_eq] at hvec_eq; exact smul_right_injective (Euc 2) (div_pos hR2_pos hu2_pos).ne' hvec_eq
    exact Subtype.ext (sub_left_inj.mp (smul_right_injective (Euc 2) (inv_ne_zero hρ₀_pos.ne') hu_eq))
  · -- Zone 2 core in `U_tube`
    intro x hx1 hx2; rw [hD'_tube x hx1 hx2]
    set u : Euc 2 := ρ₀⁻¹ • ((x : Euc 2) - y_D)
    have hu_norm : ‖u‖ = ρ₀⁻¹ * ‖(x : Euc 2) - y_D‖ := by dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hm := modelFramedTube4D_mem_pipeBox hη_pos hη_8 hη_s hη_rt
      (by rw [hu_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx1])
      (by rw [hu_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx2])
      (by simp : ‖(0 : Euc 2)‖ ^ 2 ≤ 2)
    exact ⟨_, ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2⟩, rfl⟩
  · -- Zone 2 disjoint from Zone 1 (`D.disc.core x₂` for `ρ₀ ≤ ‖x₂ - y_D‖`)
    intro x₁ x₂ hx₁_lo hx₁_hi hx₂_lo hEq
    by_cases hnear : ‖(x₂ : Euc 2) - y_D‖ < 2 * ρ_str
    · rw [hD'_tube x₁ hx₁_lo hx₁_hi] at hEq
      set u₁ : Euc 2 := ρ₀⁻¹ • ((x₁ : Euc 2) - y_D)
      have hu₁_norm : ‖u₁‖ = ρ₀⁻¹ * ‖(x₁ : Euc 2) - y_D‖ := by dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
      have hu₁_Icc : ‖u₁‖ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
        ⟨by rw [hu₁_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx₁_lo],
         by rw [hu₁_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx₁_hi]⟩
      have hm1 := modelFramedTube4D_mem_pipeBox hη_pos hη_8 hη_s hη_rt hu₁_Icc.1 hu₁_Icc.2 (by simp : ‖(0 : Euc 2)‖ ^ 2 ≤ 2)
      set y₁ := modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0))
      have hq1_in : ((euc4ToEuc2Prod y₁).1, ρ₀ • (euc4ToEuc2Prod y₁).2) ∈ U_str :=
        hpipe_to_str y₁ ⟨hm1.1, hm1.2.1, hm1.2.2.1, hm1.2.2.2.2⟩
      have hq2_in : ((0 : Euc 2), (x₂ : Euc 2) - y_D) ∈ U_str :=
        ⟨by change -δ_arc / 2 < 0; linarith only [hδ_arc], by change (0 : ℝ) < 1 + δ_arc / 2; linarith only [hδ_arc],
         by change |(0 : ℝ)| < r_t / 2; simpa using hr_t, hnear⟩
      have hD2_eq : D.disc.core x₂ = Ξ_str (0, (x₂ : Euc 2) - y_D) := by
        rw [hΞ_str_0 _ (hnear.trans h2ρ_str_α), add_sub_cancel]
        exact (D.disc.extMap_eq (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      rw [hD2_eq] at hEq
      have hpair := hΞ_str_inj hq1_in hq2_in hEq
      have hS0 : tubeProfileS ‖u₁‖ = 0 := by
        simpa [y₁, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun v : Euc 2 => v 0) (Prod.mk.inj hpair).1
      have hu₁_ge15 : 15 / 16 ≤ ‖u₁‖ := by
        by_contra hlt; push Not at hlt
        have h1 : Real.smoothTransition ((8 / 3 : ℝ) * (‖u₁‖ - 9 / 16)) < 1 := by
          by_cases h9 : ‖u₁‖ ≤ 9 / 16
          · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h9])]; norm_num
          · push Not at h9
            have hst : StrictMonoOn Real.smoothTransition (Set.Icc 0 1) :=
              strictMonoOn_of_deriv_pos (convex_Icc 0 1) (Real.smoothTransition.contDiff (n := 1)).continuous.continuousOn fun t ht => by
                rw [interior_Icc] at ht; exact deriv_smoothTransition_pos ht.1 ht.2
            have hlt' := hst ⟨by linarith only [h9], by linarith only [hlt]⟩ ⟨zero_le_one, le_rfl⟩ (by linarith only [hlt] : (8 / 3 : ℝ) * (‖u₁‖ - 9 / 16) < 1)
            rwa [Real.smoothTransition.one_of_one_le le_rfl] at hlt'
        unfold tubeProfileS at hS0; linarith only [h1, hS0]
      have hR_eq : tubeProfileR ‖u₁‖ = ‖u₁‖ := tubeProfileR_on_right hu₁_ge15
      have hvec_eq : (x₁ : Euc 2) - y_D = (x₂ : Euc 2) - y_D := by
        have h2 := (Prod.mk.inj hpair).2
        simp only [y₁, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, zero_mul, add_zero] at h2
        rw [hR_eq, div_self (by linarith only [hu₁_Icc.1]), one_smul] at h2
        dsimp only [u₁] at h2; rwa [smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul] at h2
      rw [hvec_eq] at hx₁_hi; linarith only [hx₁_hi, hx₂_lo]
    · push Not at hnear
      obtain ⟨x_F, hx_F, b_F, _, hb_hi, hx1_eq⟩ := htube_shell x₁ hx₁_lo hx₁_hi
      rw [hx1_eq] at hEq
      have hr_le : r_out ≤ r_sep_D :=
        hr_out_lt_sep.le.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
      exact Set.disjoint_left.mp hr_sep_D_disj
        ⟨euc2ProdToEuc4 (x_F, b_F), ⟨(x_F, b_F), ⟨hx_F, mem_ball_zero_iff.mpr (hb_hi.trans_le hr_le)⟩, rfl⟩, rfl⟩
        ⟨x₂, hnear, hEq.symm⟩
  · -- Zone 2 disjoint from Zone 3 (`D'.core x₂` for `‖x₂ - y_D‖ < 1/2 * ρ₀`)
    intro x₁ x₂ hx₁_lo hx₁_hi hx₂_lt hEq
    have hr_Z3 : r_out ≤ r_sep_Z3 :=
      hr_out_lt_sep.le.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
    by_cases h3a : ‖(x₂ : Euc 2) - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2)
    · obtain ⟨x_F, hx_F, b_F, _, hb_hi, hx1_eq⟩ := htube_shell x₁ hx₁_lo hx₁_hi
      rw [hx1_eq, hD'_in x₂ hx₂_lt, hFcap_in _
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_iff₀ (half_pos hρ₀_pos)]; linarith only [h3a])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_lt_one)] at hEq
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, normalTubeSignCLE_zero] at hEq
      have hmem_C : D_cz.disc.extMap (euc2ProdToEuc4 (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x₂ : Euc 2) - y_D)), 0)) ∈ Set.range D_contr.disc.core := by
        have hnorm_u : ‖ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x₂ : Euc 2) - y_D))‖ ≤ 1 := by
          rw [norm_smul, hy_sc_norm, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos, inv_mul_eq_div, div_div,
            div_le_one (by positivity)]
          nlinarith only [h3a, hδs0, hρ₀_pos]
        let u_c : ClosedD2 := ⟨ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x₂ : Euc 2) - y_D)), mem_closedBall_zero_iff.mpr hnorm_u⟩
        have h1 : D_cz.disc.extMap (euc2ProdToEuc4 (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x₂ : Euc 2) - y_D)), 0)) = D_cz.disc.core u_c :=
          D_cz.disc.extMap_eq (u_c, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [h1]
        have hmem_fl : D_cz.disc.core u_c ∈ Set.range C_fl.disc.core := hCz_core_rng_fl ▸ ⟨u_c, rfl⟩
        rcases hmem_fl with ⟨w, hw⟩; rw [← hw]
        let w' : ClosedD2 := ⟨flipEuc2 flip_b w.1, by rw [mem_closedBall_zero_iff, flipEuc2_norm]; exact mem_closedBall_zero_iff.mp w.2⟩
        refine ⟨w', ?_⟩
        change D_contr.disc.framing (w', ⟨0, mem_closedBall_self zero_le_one⟩) =
          C_fl.disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← D_contr.disc.extMap_eq (w', ⟨0, mem_closedBall_self zero_le_one⟩),
          ← C_fl.disc.extMap_eq (w, ⟨0, mem_closedBall_self zero_le_one⟩)]
        exact (D_contr.flipU_core_eq flip_b w.1).symm
      exact Set.disjoint_left.mp hr_sep_Z3_disj
        ⟨euc2ProdToEuc4 (x_F, b_F), ⟨(x_F, b_F), ⟨hx_F, mem_ball_zero_iff.mpr (hb_hi.trans_le hr_Z3)⟩, rfl⟩, rfl⟩
        (Or.inr (hEq.symm ▸ hmem_C))
    · push Not at h3a
      by_cases h3s : ‖(x₂ : Euc 2) - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2
      · obtain ⟨x_F, hx_F, b_F, _, hb_hi, hx1_eq⟩ := htube_shell x₁ hx₁_lo hx₁_hi
        have hmem_V : D'.core x₂ ∈ V_s0 := by
          rw [hD'_in x₂ hx₂_lt]
          exact hFcap_Vs _
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [h3a])
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_iff₀ (half_pos hρ₀_pos)]; linarith only [h3s])
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num)
        exact Set.disjoint_left.mp hDisj_V
          ⟨euc2ProdToEuc4 (x_F, b_F), ⟨(x_F, b_F), ⟨hx_F, mem_ball_zero_iff.mpr hb_hi⟩, rfl⟩, rfl⟩
          (hx1_eq ▸ hEq ▸ hmem_V)
      · push Not at h3s
        by_cases h3c : ‖(x₂ : Euc 2) - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2
        · obtain ⟨x_F, hx_F, b_F, _, hb_hi, hx1_eq⟩ := htube_shell x₁ hx₁_lo hx₁_hi
          have hmem_col : D'.core x₂ ∈ S_M_col := by
            rw [hD'_in x₂ hx₂_lt]
            exact hMcol_al_sub (hFcap_col _
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [h3s])
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, div_le_iff₀ (half_pos hρ₀_pos)]; linarith only [h3c])
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num))
          exact Set.disjoint_left.mp hr_sep_Z3_disj
            ⟨euc2ProdToEuc4 (x_F, b_F), ⟨(x_F, b_F), ⟨hx_F, mem_ball_zero_iff.mpr (hb_hi.trans_le hr_Z3)⟩, rfl⟩, rfl⟩
            (Or.inl (Or.inr (hx1_eq ▸ hEq ▸ hmem_col)))
        · push Not at h3c
          -- Here `D'.core x₂ = M_fl.disc.core q` with `ρ₀ < ‖q‖ ≤ 4/5`!
          set y₂ : Euc 2 := (ρ₀ / 2)⁻¹ • ((x₂ : Euc 2) - y_D)
          have hy₂_pos : 0 < ‖y₂‖ := by dsimp only [y₂]; rw [hy_sc_norm]; exact div_pos (by nlinarith only [h3c, hρ₀_pos]) (half_pos hρ₀_pos)
          have hy₂_lt1 : ‖y₂‖ < 1 := by dsimp only [y₂]; rw [hy_sc_norm, div_lt_one (half_pos hρ₀_pos)]; linarith only [hx₂_lt]
          set q : Euc 2 := ρ₀ • circleInv2D y₂
          have hq_norm : ‖q‖ = ρ₀ / ‖y₂‖ := by
            dsimp only [q]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos, circleInv2D_norm (norm_pos_iff.mp hy₂_pos), ← div_eq_mul_inv]
          have hq_gt_ρ₀ : ρ₀ < ‖q‖ := by rw [hq_norm, lt_div_iff₀ hy₂_pos]; nlinarith only [hy₂_lt1, hρ₀_pos]
          have hq_le1 : ‖q‖ ≤ 1 := by
            rw [hq_norm, div_le_one hy₂_pos]; dsimp only [y₂]; rw [hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; nlinarith only [h3c, hρ₀_pos]
          let q_c : ClosedD2 := ⟨q, mem_closedBall_zero_iff.mpr hq_le1⟩
          have hD'2_eq : D'.core x₂ = M_fl.disc.core q_c := by
            rw [hD'_in x₂ hx₂_lt, hFcap_out _
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hy_sc_norm, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [h3c])
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hy₂_lt1])
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_lt_one)]
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, normalTubeSignCLE_zero]
            change M_al.disc.extMap (handleToEuc4 (q_c, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
            rw [M_al.disc.extMap_eq]; exact congrArg (fun f : C(ClosedD2, M) => f q_c) hMal_core
          rw [hD'2_eq] at hEq
          by_cases hfar : 2 * ρ_str ≤ ‖q‖
          · obtain ⟨x_F, hx_F, b_F, _, hb_hi, hx1_eq⟩ := htube_shell x₁ hx₁_lo hx₁_hi
            rw [hx1_eq] at hEq
            exact Set.disjoint_left.mp hr_sep_Z3_disj
              ⟨euc2ProdToEuc4 (x_F, b_F), ⟨(x_F, b_F), ⟨hx_F, mem_ball_zero_iff.mpr (hb_hi.trans_le hr_Z3)⟩, rfl⟩, rfl⟩
              (Or.inl (Or.inl ⟨q_c, hfar, hEq.symm⟩))
          · push Not at hfar
            rw [hD'_tube x₁ hx₁_lo hx₁_hi] at hEq
            set u₁ : Euc 2 := ρ₀⁻¹ • ((x₁ : Euc 2) - y_D)
            have hu₁_norm : ‖u₁‖ = ρ₀⁻¹ * ‖(x₁ : Euc 2) - y_D‖ := by dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
            have hu₁_Icc : ‖u₁‖ ∈ Set.Icc (1 / 2 : ℝ) 1 :=
              ⟨by rw [hu₁_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith only [hx₁_lo],
               by rw [hu₁_norm, inv_mul_eq_div, div_le_one hρ₀_pos]; linarith only [hx₁_hi]⟩
            have hm1 := modelFramedTube4D_mem_pipeBox hη_pos hη_8 hη_s hη_rt hu₁_Icc.1 hu₁_Icc.2 (by simp : ‖(0 : Euc 2)‖ ^ 2 ≤ 2)
            set y₁ := modelFramedTube4D η (euc2ProdToEuc4 (u₁, 0))
            have hq1_in : ((euc4ToEuc2Prod y₁).1, ρ₀ • (euc4ToEuc2Prod y₁).2) ∈ U_str :=
              hpipe_to_str y₁ ⟨hm1.1, hm1.2.1, hm1.2.2.1, hm1.2.2.2.2⟩
            have hq2_in : (WithLp.toLp 2 ![1, 0], q) ∈ U_str :=
              ⟨by change -δ_arc / 2 < 1; linarith only [hδ_arc], by change (1 : ℝ) < 1 + δ_arc / 2; linarith only [hδ_arc],
               by change |(0 : ℝ)| < r_t / 2; simpa using hr_t, hfar⟩
            have hM2_eq : M_fl.disc.core q_c = Ξ_str (WithLp.toLp 2 ![1, 0], q) := by
              rw [hΞ_str_1 q (hfar.trans h2ρ_str_α)]
              exact (M_fl.disc.extMap_eq (q_c, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
            rw [hM2_eq] at hEq
            have hpair := hΞ_str_inj hq1_in hq2_in hEq
            have hS1 : tubeProfileS ‖u₁‖ = 1 := by
              simpa [y₁, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun v : Euc 2 => v 0) (Prod.mk.inj hpair).1
            have hu₁_le9 : ‖u₁‖ ≤ 9 / 16 := by
              by_contra hgt; push Not at hgt
              have h1 : 0 < Real.smoothTransition ((8 / 3 : ℝ) * (‖u₁‖ - 9 / 16)) := by
                by_cases h15 : 15 / 16 ≤ ‖u₁‖
                · rw [Real.smoothTransition.one_of_one_le (by linarith only [h15])]; norm_num
                · push Not at h15
                  have hst : StrictMonoOn Real.smoothTransition (Set.Icc 0 1) :=
                    strictMonoOn_of_deriv_pos (convex_Icc 0 1) (Real.smoothTransition.contDiff (n := 1)).continuous.continuousOn fun t ht => by
                      rw [interior_Icc] at ht; exact deriv_smoothTransition_pos ht.1 ht.2
                  have hgt' := hst ⟨le_rfl, zero_le_one⟩ ⟨by linarith only [hgt], by linarith only [h15]⟩ (by linarith only [hgt] : (0 : ℝ) < (8 / 3 : ℝ) * (‖u₁‖ - 9 / 16))
                  rwa [Real.smoothTransition.zero_of_nonpos le_rfl] at hgt'
              unfold tubeProfileS at hS1; linarith only [h1, hS1]
            have hR_eq : tubeProfileR ‖u₁‖ = 1 / (2 * ‖u₁‖) := tubeProfileR_on_left hu₁_le9
            have hnorm_q : ‖q‖ = ρ₀ / (2 * ‖u₁‖) := by
              have h2 := congrArg norm (Prod.mk.inj hpair).2
              simp only [y₁, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, zero_mul, add_zero] at h2
              have hu1_pos : 0 < ‖u₁‖ := by linarith only [hu₁_Icc.1]
              rw [hR_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
                abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * ‖u₁‖) / ‖u₁‖), div_mul_cancel₀ _ hu1_pos.ne'] at h2
              rw [← h2]; ring
            have hle_ρ₀ : ρ₀ / (2 * ‖u₁‖) ≤ ρ₀ := by
              rw [div_le_iff₀ (by linarith only [hu₁_Icc.1])]; nlinarith only [hu₁_Icc.1, hρ₀_pos]
            linarith only [hq_gt_ρ₀, hnorm_q, hle_ρ₀]
  · -- Zone 2 disjoint from ALL `F.core x₂`
    intro x₁ x₂ hx₁_lo hx₁_hi hEq
    obtain ⟨x_F, hx_F, b_F, hb_lo, hb_hi, hx1_eq⟩ := htube_shell x₁ hx₁_lo hx₁_hi
    rw [hx1_eq] at hEq
    by_cases hx2_in : x₂.1 ∈ U_outer_open
    · have hr_le : r_out ≤ r_v0_raw := hr_out_lt_sep.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have h1_mem : (x_F, b_F) ∈ K_outer ×ˢ Metric.ball (0 : Euc 2) r_v0_raw :=
        ⟨hK_arc_sub_outer hx_F, mem_ball_zero_iff.mpr (hb_hi.trans_le hr_le)⟩
      have h2_mem : (x₂.1, (0 : Euc 2)) ∈ K_outer ×ˢ Metric.ball (0 : Euc 2) r_v0_raw :=
        ⟨hUouter_sub_Kouter hx2_in, Metric.mem_ball_self hr_v0_raw_pos⟩
      have hEq' : F.extMap (euc2ProdToEuc4 (x_F, b_F)) = F.extMap (euc2ProdToEuc4 (x₂.1, 0)) :=
        hEq.trans (F.extMap_eq (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      have hb0 : b_F = 0 := (Prod.mk.inj (hr_v0_outer_inj h1_mem h2_mem hEq')).2
      rw [hb0, norm_zero] at hb_lo; linarith only [hb_lo, hr_in_pos]
    · have hr_le : r_out ≤ r_sep_F :=
        hr_out_lt_sep.le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
      exact Set.disjoint_left.mp hr_sep_F_disj
        ⟨euc2ProdToEuc4 (x_F, b_F), ⟨(x_F, b_F), ⟨hx_F, mem_ball_zero_iff.mpr (hb_hi.trans_le hr_le)⟩, rfl⟩, rfl⟩
        ⟨x₂, hx2_in, hEq.symm⟩
  · -- Framing range containment
    refine hD'_rng.trans ?_
    rintro m ((h1 | h2) | h3)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (hDal_rng h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
    · rcases hFcap_img_sub h3 with (hC | hM) | hV
      · exact Or.inl (Or.inl (Or.inr hC))
      · exact Or.inl (Or.inr hM)
      · exact Or.inr hV
  · -- Interior framing containment
    refine hD'_int.trans ?_
    rintro m ((h1 | h2) | h3)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (hDal_int h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
    · rcases hFcap_img_sub h3 with (hC | hM) | hV
      · exact Or.inl (Or.inl (Or.inr hC))
      · exact Or.inl (Or.inr hM)
      · exact Or.inr hV
  · -- Exact outer collar preservation
    have hnorm5_lt1 : ‖y_D‖ + 5 * ρ_D < 1 := by
      let u_dir : Euc 2 := if y_D = 0 then WithLp.toLp 2 ![1, 0] else ‖y_D‖⁻¹ • y_D
      have hu_norm : ‖u_dir‖ = 1 := by
        by_cases hy0 : y_D = 0
        · simp [u_dir, hy0, EuclideanSpace.norm_eq]
        · simp [u_dir, hy0, norm_smul]
      have hpt_ball : y_D + (5 * ρ_D) • u_dir ∈ Metric.ball y_D R_D := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith only [hρD_pos]), hu_norm, mul_one]
        linarith only [hρD_lt, hR_D_pos]
      have hpt_lt1 : ‖y_D + (5 * ρ_D) • u_dir‖ < 1 := mem_ball_zero_iff.mp (hRD_open hpt_ball)
      have hpt_eq : ‖y_D + (5 * ρ_D) • u_dir‖ = ‖y_D‖ + 5 * ρ_D := by
        by_cases hy0 : y_D = 0
        · rw [hy0, zero_add, norm_zero, zero_add, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by linarith only [hρD_pos]), hu_norm, mul_one]
        · have hsm : y_D + (5 * ρ_D) • u_dir = (1 + 5 * ρ_D * ‖y_D‖⁻¹) • y_D := by
            simp only [u_dir, hy0, ite_false, smul_smul, add_smul, one_smul]
          rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          field_simp [norm_ne_zero_iff.mpr hy0]
      linarith only [hpt_lt1, hpt_eq]
    refine ⟨(1 + (‖y_D‖ + 5 * ρ_D)) / 2, by linarith only [hnorm5_lt1], fun p hp => ?_⟩
    have hdist5 : 5 * ρ_D ≤ ‖(p.1 : Euc 2) - y_D‖ := by
      have htri : ‖(p.1 : Euc 2)‖ - ‖y_D‖ ≤ ‖(p.1 : Euc 2) - y_D‖ := by
        have := norm_sub_norm_le (p.1 : Euc 2) y_D; linarith [le_abs_self (‖(p.1 : Euc 2)‖ - ‖y_D‖)]
      linarith only [htri, hp, hnorm5_lt1]
    rw [hD'_out_fr p (by linarith only [hdist5, hρ₀_le_D, hρD_pos])]
    rw [← D_al.extMap_eq p, ← D.disc.extMap_eq p]
    exact hDal_out p.1.1 p.2.1 hdist5


end GuidingArcTubeMainZoom

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_disc_tube_along_guiding_arc_into_cap_with_zoom
