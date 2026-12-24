import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_01A_DetourAndHorizSlice4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 3) — Part 1B: Stage-6 Mode-II Parallel-Subgrope Detour Cap
(`OAI_SwarmP1BDirect_Step3_UniDual_P181_01B_Stage6ModeIIDetour4D`)

Constructs the zero-obstruction Mode-II Stage-6 (`d = 0`) base case for literal BKKPR Prop. 18.1 Step 3:
1. **`p1bStep3_p181_grope2_parallelCap_to_polarSub`**: given a fixed height-2 capped grope
   `G_out : SmoothModelGrope4D b_orig 2` attached to an OAI Stage-6 `.second` outlet `g = r₆.outletCircle o`
   (where `k_p' = 0`!), contracts BOTH fixed parallel copies `G_par (±α_fix)` (`α_fix > 0`) ONCE inside
   `V_out \ grope2_horizSlice G_out` via `asymmetricContractAsymGropeA` (`Δ_par ±`, fixed `r_col < 1`),
   and for ANY sufficiently small `η_c, ρ_tor` splices `Δ_par sgn` smoothly onto the shifted polar
   boundary `(S₆_sh.toThickened.basisB j)` via a linear-in-`v`, strictly-nonzero-`w.im` collar!
2. **`P1BStep3P181CoreLiftSpec`**: core-avoiding polar lift spec with external compact cap carrier `E_ext`
   and avoided closed set `Z_avoid`, guaranteeing `Disjoint G.carrier Z_avoid` at `β = 0` AND
   `Disjoint (G.subGrope α ρ).1.carrier (Φ '' T.support)` for every nonzero shift `α ≠ 0`.
3. **`p1bStep3_p181_stage6_outerDetour_coreSpec`**: for ANY Stage-6 `r₆ : TowerStage .partiallyCapped`
   (both nonempty and empty `r₆.surface.sites.sites`), closed `Z_avoid` avoiding `Φ '' r₆.support`,
   and height-2 gropes `G_out o` on `r₆.Outlet`, produces a `U_box`-independent compact `E_ext`
   (inside `⋃ o, (V_out o ∪ (G_out o).openCapsCarrier)`, avoiding `Φ '' r₆.support ∪ Z_avoid ∪ ⋃ o, horizSlice (G_out o)`)
   and `P1BStep3P181CoreLiftSpec 0 (Tower.attach r₆ h₆) W U_box Φ (Z_avoid ∪ ⋃ o, horizSlice (G_out o)) E_ext`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Parallel Sub-Grope Contraction & Positive-`im` Transition Collar -/

section ParallelGropePolarSub

private lemma p181_complexTwoToEuc4_apply_coords (u : Euc2) (x y : ℝ) :
    complexTwoToEuc4CLE_A8 (euc2ToComplex_A9 u, toComplex x y) =
      euc2ProdToEuc4 (u, WithLp.toLp 2 ![x, y]) := by
  rw [complexTwoToEuc4CLE_A8_apply]
  congr 1
  apply Prod.ext
  · exact complexToEuc2CLE_A8.apply_symm_apply u
  · apply PiLp.ext; intro i; fin_cases i <;>
      simp [complexToEuc2CLE_A8, toComplex, mkEuc2]

private lemma p181_isCompact_modelPuncturedTorus4D : IsCompact modelPuncturedTorus4D := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
    ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  refine (hcl.isCompact.prod isCompact_univ).image ?_
  unfold torusThickMap
  exact contDiff_euc2ProdToEuc4.continuous.comp
    (((continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
      ((continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))

private lemma p181_openCapsCarrier_subset_capsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} :
    ∀ {d : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b d),
      SmoothModelGrope4D.openCapsCarrier G ⊆ SmoothModelGrope4D.capsCarrier G
  | 0, _, _C => image_subset_range _ _
  | _ + 1, _, G => union_subset_union
      (iUnion_mono fun j => p181_openCapsCarrier_subset_capsCarrier (G.childA j))
      (iUnion_mono fun j => p181_openCapsCarrier_subset_capsCarrier (G.childB j))

private lemma p181_sin_sgn_mul {sgn α : ℝ} (hsgn : |sgn| = 1) :
    Real.sin (sgn * α) = sgn * Real.sin α := by
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsgn with rfl | rfl <;> simp

private lemma p181_norm_toComplex_le (x y : ℝ) : ‖toComplex x y‖ ≤ |x| + |y| := by
  have hsq : ‖toComplex x y‖ ^ 2 ≤ (|x| + |y|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [toComplex_re, toComplex_im]
    nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]
  nlinarith [norm_nonneg (toComplex x y), abs_nonneg x, abs_nonneg y]

set_option maxHeartbeats 2400000 in
/-- **Parallel Sub-Grope Contraction & Polar-Sub Reparametrization (`p1bStep3_p181_grope2_parallelCap_to_polarSub`)**:
Contracts BOTH fixed parallel copies `(G_out.subGrope (±α_fix) ρ_fix).1` ONCE inside
`V_out \ grope2_horizSlice G_out` into fixed `Δ_par (±1)`, producing a compact core `K_ext_o`
(independent of `η_c`, `ρ_tor`, `TW`, `sgn`) and, for every small `η_c` and `ρ_tor`, a literal
`SmoothCap4D b_sub` matching the shifted polar boundary `(S₆_sh.toThickened.basisB j)` with
strictly nonzero `w.im` everywhere outside `K_ext_o`! -/
theorem p1bStep3_p181_grope2_parallelCap_to_polarSub
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (g : FramedCircle) {W V_col_target : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hgW : g.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hVcol_open : IsOpen V_col_target) (hg_Vcol : g.support ⊆ V_col_target)
    {Z_avoid : Set M} (hZ_cl : IsClosed Z_avoid) (hZ_disj_g : Disjoint Z_avoid (Φ '' g.support))
    {b_orig : FramedDiskBoundary M K} (G_out : SmoothModelGrope4D b_orig 2)
    (hCollar : (G_out.stage.baseMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (Φ ∘ g.chart))
    {V_out : Set M} (hVout_open : IsOpen V_out)
    (hVout_K : Disjoint V_out K)
    (hVout_Z : Disjoint V_out Z_avoid)
    (hVout_g : Disjoint V_out (Φ '' g.support))
    (hVout_body : SmoothModelGrope4D.bodyCarrier G_out \ Set.range b_orig.map ⊆ V_out)
    (hOpenCaps_disj : Disjoint (SmoothModelGrope4D.openCapsCarrier G_out) (Z_avoid ∪ Φ '' g.support))
    {ε_dom α₀ ρ₀ : ℝ} (hεdom0 : 0 < ε_dom)
    (hα₀0 : 0 < α₀) (hα₀200 : α₀ ≤ 1 / 200) (hρ₀0 : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ α₀ / 16) :
    ∃ (K_ext_o : Set M) (ε_col η_c_max : ℝ),
      IsCompact K_ext_o ∧
      K_ext_o ⊆ V_out ∪ SmoothModelGrope4D.openCapsCarrier G_out ∧
      Disjoint K_ext_o (Z_avoid ∪ Φ '' g.support ∪ p1bStep3_p181_grope2_horizSlice G_out) ∧
      0 < ε_col ∧ ε_col ≤ ε_dom ∧
      0 < η_c_max ∧ η_c_max ≤ 1 / 2 ∧
      ∀ {η_c : ℝ}, 0 < η_c → η_c < η_c_max →
        ∃ ρ_max : ℝ, 0 < ρ_max ∧
          ∀ (ρ_tor : ℝ), 0 < ρ_tor → ρ_tor < ρ_max →
            ∀ {b_sub : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
              (_hTW_cd : ContDiff ℝ ∞ TW)
              (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
              (_hTW_inj : Function.Injective TW)
              (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
              (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
              (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η_c / 2 → TW z = z)
              {sgn : ℝ} (_hsgn : |sgn| = 1),
              let v_sh : Euc2 → Euc2 := fun v => WithLp.toLp 2 ![ρ₀ * v 0, -8 * α₀ + ρ₀ * v 1]
              (∀ p : attachingRegion,
                b_sub.map p = Φ (g.chart (p1bStep3_polarCollarMap η_c ρ_tor (-sgn)
                  (TW (euc2ProdToEuc4 (p.1.1.1, v_sh p.1.2.1)))))) →
              ∃ CB : SmoothCap4D b_sub,
                ∀ p : StandardHandle,
                  (‖(p.1 : Euc2)‖ < 1 ∧ CB.disc.framing p ∈ K_ext_o) ∨
                  ∃ w : complexTwoSpace,
                    CB.disc.framing p = Φ (g.chart w) ∧
                    g.chart w ∈ W ∩ V_col_target ∧
                    |‖w.1‖ - 1| < 2 * ε_col ∧ ‖w.1‖ ≤ 1 ∧ ‖w.2‖ < 2 * ε_col ∧
                    w.2.im ≠ 0 ∧
                    Φ (g.chart w) ∉ Z_avoid ∪ p1bStep3_p181_grope2_horizSlice G_out ∧
                    (‖(p.1 : Euc2)‖ ≤ 1 - η_c / 8 → ‖w.1‖ ≤ 1 - η_c / 8) ∧
                    (1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
                      w = p1bStep3_polarCollarMap η_c ρ_tor (-sgn)
                        (TW (euc2ProdToEuc4 (p.1.1, v_sh p.2.1)))) := by
  classical
  -- Step 1: Collar neighborhood `V₀` of `attachingCircle` avoiding `Z_avoid` and far Stage-1/2 horizontal slice.
  obtain ⟨e_g, hg_src, hg_dif, hg_eq⟩ := g.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  obtain ⟨V_col, hVcol_nhds, hVcol_eq⟩ := Filter.eventually_iff_exists_mem.mp hCollar
  obtain ⟨V_col', hVcol'_open, hVcol'_sub, hVcol'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVcol_nhds
  have hVcol'_agree : ∀ w ∈ V_col', G_out.stage.baseMap (complexTwoToEuc4CLE_A8 w) = Φ (g.chart w) :=
    fun w hw => hVcol_eq w (hVcol'_mem hw)
  have hg_sub_b : Φ '' g.support ⊆ Set.range b_orig.map := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨hw1, hw2⟩ := attachingCircle_iff.mp hw
    let u : ClosedD2 := ⟨complexToEuc2CLE_A8 w.1,
      mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm]; exact hw1.le)⟩
    let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
      mem_sphere_zero_iff_norm.mpr (by simp [u, complexToEuc2CLE_A8_norm, hw1])⟩
    have hq_eq : complexTwoToEuc4CLE_A8 w = handleToEuc4 q.1 := by
      rw [complexTwoToEuc4CLE_A8_apply, hw2, map_zero]; rfl
    refine ⟨q, ?_⟩
    rw [← G_out.stage.agrees_b q, ← hq_eq, hVcol'_agree w (hVcol'_sub hw)]
  let K_far_horiz : Set M :=
    (⋃ j : Fin G_out.stage.toThickened.genus, G_out.stage.torusMap j '' modelPuncturedTorus4D) ∪
    (⋃ j : Fin G_out.stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G_out.childA j)) ∪
    (⋃ j : Fin G_out.stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G_out.childB j))
  have hKfar_cl : IsClosed K_far_horiz := by
    have hT_cpt : IsCompact (⋃ j : Fin G_out.stage.toThickened.genus,
        G_out.stage.torusMap j '' modelPuncturedTorus4D) :=
      isCompact_iUnion fun j => p181_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((G_out.stage.contMDiffOn_torusMap j).continuousOn.mono (G_out.stage.torus_subset_dom j))
    have hA_cpt : IsCompact (⋃ j : Fin G_out.stage.toThickened.genus,
        SmoothModelGrope4D.bodyCarrier (G_out.childA j)) :=
      isCompact_iUnion fun j => SmoothModelGrope4D.isCompact_bodyCarrier (G_out.childA j)
    have hB_cpt : IsCompact (⋃ j : Fin G_out.stage.toThickened.genus,
        SmoothModelGrope4D.bodyCarrier (G_out.childB j)) :=
      isCompact_iUnion fun j => SmoothModelGrope4D.isCompact_bodyCarrier (G_out.childB j)
    exact ((hT_cpt.union hA_cpt).union hB_cpt).isClosed
  have hKfar_disj_b : Disjoint K_far_horiz (Set.range b_orig.map) := by
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · exact disjoint_iUnion_left.mpr fun j => G_out.stage.torus_disjoint_bdry j
    · refine disjoint_iUnion_left.mpr fun j => Set.disjoint_left.mpr fun y hyA hyb => ?_
      have hy_bA : y ∈ Set.range (G_out.stage.toThickened.basisA j).map :=
        G_out.childA_inter_stage j ▸ ⟨hyA, G_out.stage.toThickened.bdry_subset hyb⟩
      exact Set.disjoint_left.mp (G_out.stage.torus_disjoint_bdry j)
        (G_out.stage.basisA_subset_bdry j hy_bA).1 hyb
    · refine disjoint_iUnion_left.mpr fun j => Set.disjoint_left.mpr fun y hyB hyb => ?_
      have hy_bB : y ∈ Set.range (G_out.stage.toThickened.basisB j).map :=
        G_out.childB_inter_stage j ▸ ⟨hyB, G_out.stage.toThickened.bdry_subset hyb⟩
      exact Set.disjoint_left.mp (G_out.stage.torus_disjoint_bdry j)
        (G_out.stage.basisB_subset_bdry j hy_bB).1 hyb
  let V_mid : Set complexTwoSpace := V_col' ∩ (e_g.source ∩ g.chart ⁻¹' (W ∩ V_col_target))
  have hVmid_open : IsOpen V_mid :=
    hVcol'_open.inter ((hg_eq ▸ e_g.continuousOn).isOpen_inter_preimage e_g.open_source (hWo.inter hVcol_open))
  have hVmid_sub : attachingCircle ⊆ V_mid := fun w hw =>
    ⟨hVcol'_sub hw, hg_src hw, hgW ⟨w, hw, rfl⟩, hg_Vcol ⟨w, hw, rfl⟩⟩
  have hΦg_cont : ContinuousOn (Φ ∘ g.chart) V_mid :=
    hΦ_cd.continuousOn.comp ((hg_eq ▸ e_g.continuousOn).mono fun _ h => h.2.1) fun _ h => h.2.2.1
  let V₀ : Set complexTwoSpace := V_mid ∩ (Φ ∘ g.chart) ⁻¹' (Z_avoid ∪ K_far_horiz)ᶜ
  have hV₀_open : IsOpen V₀ :=
    hΦg_cont.isOpen_inter_preimage hVmid_open (hZ_cl.union hKfar_cl).isOpen_compl
  have hV₀_sub : attachingCircle ⊆ V₀ := fun w hw => ⟨hVmid_sub hw, by
    rintro (hZ | hF)
    · exact Set.disjoint_left.mp hZ_disj_g hZ ⟨g.chart w, ⟨w, hw, rfl⟩, rfl⟩
    · exact Set.disjoint_left.mp hKfar_disj_b hF (hg_sub_b ⟨g.chart w, ⟨w, hw, rfl⟩, rfl⟩)⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hV₀_open hV₀_sub
  let ε_col : ℝ := min (ε₀ / 4) (min ε_dom (1 / 8))
  have hεcol_pos : 0 < ε_col := lt_min (by positivity) (lt_min hεdom0 (by norm_num))
  have hεcol_dom : ε_col ≤ ε_dom := (min_le_right _ _).trans (min_le_left _ _)
  have hεcol_8 : ε_col ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hball_V₀ : ∀ w : complexTwoSpace, |‖w.1‖ - 1| < 2 * ε_col → ‖w.2‖ < 2 * ε_col → w ∈ V₀ := by
    intro w h1 h2
    have hrad1 : ‖(radialDirection w.1).val‖ = 1 := unitSphere.unit _
    have hdist1 : dist w.1 (radialDirection w.1).val = |‖w.1‖ - 1| := by
      rw [dist_eq_norm]
      have hsc := scale_radialDirection w.1
      have hsub : w.1 - (radialDirection w.1).val = (‖w.1‖ - 1) • (radialDirection w.1).val := by
        rw [sub_smul, one_smul, hsc]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
    refine hε₀_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection w.1).val, 0),
      attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, hdist1, dist_zero_right]
    have hlt0 : 2 * ε_col < ε₀ := by have : ε_col ≤ ε₀ / 4 := min_le_left _ _; linarith
    exact max_lt (h1.trans hlt0) (h2.trans hlt0)
  have hV₀_im_avoid_horiz : ∀ w : complexTwoSpace,
      |‖w.1‖ - 1| < 2 * ε_col → ‖w.1‖ ≤ 1 → ‖w.2‖ < 2 * ε_col → w.2.im ≠ 0 →
      Φ (g.chart w) ∉ p1bStep3_p181_grope2_horizSlice G_out := by
    intro w h1 h1le h2 him hmem
    have hwV₀ := hball_V₀ w h1 h2
    rcases hmem with (hH1 | hHA) | hHB
    · rcases hH1 with ⟨_, ⟨p, ⟨hp_pb, hp_y⟩, rfl⟩, hEq⟩ | hHT
      · have hw1_ge : 1 / 2 ≤ ‖w.1‖ := by linarith [(abs_lt.mp h1).1]
        have hw2_le : ‖w.2‖ ≤ 1 := by linarith
        let pw : StandardHandle :=
          (⟨complexToEuc2CLE_A8 w.1, mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm]; exact h1le)⟩,
           ⟨complexToEuc2CLE_A8 w.2, mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm]; exact hw2_le)⟩)
        have hpw_pb : pw ∈ puncturedDiscBase G_out.stage.toThickened.genus G_out.stage.genus_pos :=
          p1bStep3_p181_norm_ge_half_in_puncturedDiscBase G_out.stage.genus_pos
            (by change (1 / 2 : ℝ) ≤ ‖complexToEuc2CLE_A8 w.1‖; rwa [complexToEuc2CLE_A8_norm])
        have hEq_b : G_out.stage.baseMap (handleToEuc4 p) = G_out.stage.baseMap (handleToEuc4 pw) := by
          rw [hEq, ← hVcol'_agree w hwV₀.1.1]; rfl
        have hpEq := isEmbedding_handleToEuc4.injective
          (G_out.stage.injOn_base ⟨p, hp_pb, rfl⟩ ⟨pw, hpw_pb, rfl⟩ hEq_b)
        have hy : (pw.2 : Euc2) 1 = 0 := by rw [← hpEq]; exact hp_y.1
        have him0 : w.2.im = 0 := by
          simpa [pw, complexToEuc2CLE_A8, mkEuc2] using hy
        exact him him0
      · rcases mem_iUnion.mp hHT with ⟨j, z, ⟨q, hq, v, -, rfl⟩, hEq⟩
        exact hwV₀.2 (Or.inr (Or.inl (Or.inl (mem_iUnion.mpr ⟨j, _, ⟨(q, v), ⟨hq, trivial⟩, rfl⟩, hEq⟩))))
    · rcases mem_iUnion.mp hHA with ⟨j, hj⟩
      exact hwV₀.2 (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨j,
        Or.inl (Or.inl (p1bStep3_p181_stageHorizSlice_subset_thickening (G_out.childA j).stage hj))⟩))))
    · rcases mem_iUnion.mp hHB with ⟨j, hj⟩
      exact hwV₀.2 (Or.inr (Or.inr (mem_iUnion.mpr ⟨j,
        Or.inl (Or.inl (p1bStep3_p181_stageHorizSlice_subset_thickening (G_out.childB j).stage hj))⟩)))
  -- Step 2: Fixed parallel shift `α_fix, ρ_fix` and contractions `Δ_par (±1)` ONCE before `η_c, ρ_tor`.
  let α_fix : ℝ := min (gropeShiftBound 2) (ε_col / 8)
  have hαf_pos : 0 < α_fix := lt_min (by unfold gropeShiftBound; positivity) (by positivity)
  have hαf_gb : α_fix ≤ gropeShiftBound 2 := min_le_left _ _
  have hαf_200 : α_fix ≤ 1 / 200 := hαf_gb.trans (by unfold gropeShiftBound; norm_num)
  have hαf_eps : α_fix ≤ ε_col / 8 := min_le_right _ _
  have hsin_f_pos : 0 < Real.sin α_fix :=
    Real.sin_pos_of_pos_of_lt_pi hαf_pos (by linarith [Real.two_le_pi])
  have hsin_f_le : Real.sin α_fix ≤ α_fix := Real.sin_le hαf_pos.le
  let ρ_fix : ℝ := Real.sin α_fix / 8
  have hρf_pos : 0 < ρ_fix := by positivity
  have hρf_32 : ρ_fix ≤ 1 / 32 := by dsimp [ρ_fix]; linarith
  let V_par : Set M := V_out ∩ (p1bStep3_p181_grope2_horizSlice G_out)ᶜ
  have hVpar_open : IsOpen V_par := hVout_open.inter (p1bStep3_p181_isCompact_grope2_horizSlice G_out).isClosed.isOpen_compl
  have hVpar_K : Disjoint V_par K := hVout_K.mono_left inter_subset_left
  have hContract_sign : ∀ (σ : ℝ) (hσ : |σ| = 1),
      have hαs : |σ * α_fix| ≤ gropeShiftBound 2 := by rw [abs_mul, hσ, one_mul, abs_of_pos hαf_pos]; exact hαf_gb
      have hαs16 : |σ * α_fix| ≤ 1 / 16 := (hαs.trans (gropeShiftBound_le_200 2)).trans (by norm_num)
      ∃ (Δ : SmoothCap4D (b_orig.subDisc hαs16 hρf_pos hρf_32)) (r_c : ℝ),
        r_c < 1 ∧
        (∀ p : StandardHandle, r_c ≤ ‖(p.1 : Euc2)‖ →
          Δ.disc.framing p = (G_out.subGrope hαs hρf_pos hρf_32).1.stage.baseMap (handleToEuc4 p)) ∧
        Δ.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          V_out ∪ SmoothModelGrope4D.openCapsCarrier G_out ∧
        Disjoint (Δ.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (p1bStep3_p181_grope2_horizSlice G_out) := by
    intro σ hσ
    have hαs : |σ * α_fix| ≤ gropeShiftBound 2 := by rw [abs_mul, hσ, one_mul, abs_of_pos hαf_pos]; exact hαf_gb
    have hαs0 : 0 < |σ * α_fix| := by rw [abs_mul, hσ, one_mul, abs_of_pos hαf_pos]; exact hαf_pos
    have hρs4 : ρ_fix ≤ |Real.sin (σ * α_fix)| / 4 := by
      rw [p181_sin_sgn_mul hσ, abs_mul, hσ, one_mul, abs_of_pos hsin_f_pos]; dsimp [ρ_fix]; linarith
    let G_par := (G_out.subGrope hαs hρf_pos hρf_32).1
    have hGpar_disj_h := p1bStep3_p181_grope2_subGrope_disjoint_horizSlice G_out hαs0 hαs hρf_pos hρs4
    have hGpar_sub_body : SmoothModelGrope4D.bodyCarrier G_par ⊆ SmoothModelGrope4D.bodyCarrier G_out :=
      (G_out.subGrope hαs hρf_pos hρf_32).2.1
    have hGpar_inter_b : SmoothModelGrope4D.bodyCarrier G_par ∩ Set.range b_orig.map =
        Set.range (b_orig.subDisc ((hαs.trans (gropeShiftBound_le_200 2)).trans (by norm_num)) hρf_pos hρf_32).map :=
      (G_out.subGrope hαs hρf_pos hρf_32).2.2.2.2
    have hVpar_A : (G_par.stage.toThickened.thickening \
          Set.range (b_orig.subDisc ((hαs.trans (gropeShiftBound_le_200 2)).trans (by norm_num)) hρf_pos hρf_32).map) ∪
        (⋃ j : Fin G_par.stage.toThickened.genus,
          SmoothModelGrope4D.bodyCarrier (G_par.childA j) \ Set.range (G_par.stage.toThickened.basisA j).map) ⊆
        V_par := by
      rintro y (⟨hy1, hynb⟩ | hyA)
      · have hyB : y ∈ SmoothModelGrope4D.bodyCarrier G_par := subset_union_left (subset_union_left hy1)
        refine ⟨hVout_body ⟨hGpar_sub_body hyB, fun hb => hynb (hGpar_inter_b ▸ ⟨hyB, hb⟩)⟩,
          Set.disjoint_left.mp hGpar_disj_h hyB⟩
      · rcases mem_iUnion.mp hyA with ⟨j, hyAj, hynA⟩
        have hyB : y ∈ SmoothModelGrope4D.bodyCarrier G_par :=
          subset_union_left (subset_union_right (mem_iUnion.mpr ⟨j, hyAj⟩))
        have hynb : y ∉ Set.range b_orig.map := fun hb => by
          have hy_th : y ∈ G_par.stage.toThickened.thickening :=
            G_par.stage.toThickened.bdry_subset (hGpar_inter_b ▸ ⟨hyB, hb⟩)
          exact hynA (G_par.childA_inter_stage j ▸ ⟨hyAj, hy_th⟩)
        exact ⟨hVout_body ⟨hGpar_sub_body hyB, hynb⟩, Set.disjoint_left.mp hGpar_disj_h hyB⟩
    obtain ⟨Δ, r_c, hrc_lt, hΔ_col, _, hΔ_open⟩ :=
      asymmetricContractAsymGropeA (a := 1) (b' := 1) G_par V_par hVpar_open hVpar_A hVpar_K
    have hOpen_sub : Δ.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        V_out ∪ SmoothModelGrope4D.openCapsCarrier G_out := by
      intro y hy
      rcases hΔ_open hy with (((hy1 | hyA) | hyO) | hyV)
      · exact Or.inl (hVpar_A (Or.inl hy1)).1
      · exact Or.inl (hVpar_A (Or.inr hyA)).1
      · rcases mem_iUnion.mp hyO with ⟨j, hj⟩
        exact Or.inr ((G_out.subGrope hαs hρf_pos hρf_32).2.2.2.1
          (Or.inl (mem_iUnion.mpr ⟨j, hj⟩)))
      · exact Or.inl hyV.1
    have hOpen_disj_h : Disjoint (Δ.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (p1bStep3_p181_grope2_horizSlice G_out) := by
      rw [Set.disjoint_left]; intro y hy hyH
      rcases hΔ_open hy with (((hy1 | hyA) | hyO) | hyV)
      · exact (hVpar_A (Or.inl hy1)).2 hyH
      · exact (hVpar_A (Or.inr hyA)).2 hyH
      · rcases mem_iUnion.mp hyO with ⟨j, hj⟩
        have hy_oc : y ∈ SmoothModelGrope4D.openCapsCarrier G_out :=
          (G_out.subGrope hαs hρf_pos hρf_32).2.2.2.1 (Or.inl (mem_iUnion.mpr ⟨j, hj⟩))
        have hdisj_oc : Disjoint (SmoothModelGrope4D.openCapsCarrier G_out) (SmoothModelGrope4D.bodyCarrier G_out) :=
          Disjoint.union_left (disjoint_iUnion_left.mpr fun l => G_out.child_openCaps_disj_body (Sum.inl l))
            (disjoint_iUnion_left.mpr fun l => G_out.child_openCaps_disj_body (Sum.inr l))
        exact Set.disjoint_left.mp hdisj_oc hy_oc (p1bStep3_p181_grope2_horizSlice_subset_bodyCarrier G_out hyH)
      · exact hyV.2 hyH
    exact ⟨Δ, r_c, hrc_lt, hΔ_col, hOpen_sub, hOpen_disj_h⟩
  obtain ⟨Δ_pos, rc_pos, hrcp_lt, hΔp_col, hΔp_open, hΔp_disj_h⟩ :=
    hContract_sign 1 (by norm_num)
  obtain ⟨Δ_neg, rc_neg, hrcn_lt, hΔn_col, hΔn_open, hΔn_disj_h⟩ :=
    hContract_sign (-1) (by norm_num)
  -- Step 3: Fixed transition radii `r_a < r_mid < r_a1 < r_b < 1` and compact core `K_ext_o`.
  let r_a : ℝ := max (max (3 / 4 : ℝ) (max rc_pos rc_neg)) (1 - ε_col / 4)
  have hra_34 : 3 / 4 ≤ r_a := (le_max_left _ _).trans (le_max_left _ _)
  have hra_p : rc_pos ≤ r_a := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hra_n : rc_neg ≤ r_a := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hra_eps : 1 - ε_col / 4 ≤ r_a := le_max_right _ _
  have hra_lt1 : r_a < 1 :=
    max_lt (max_lt (by norm_num) (max_lt hrcp_lt hrcn_lt)) (by linarith)
  let r_a1 : ℝ := (3 * r_a + 1) / 4
  let r_mid : ℝ := (r_a + r_a1) / 2
  let r_b : ℝ := (r_a + 1) / 2
  have hra_rmid : r_a < r_mid := by dsimp [r_mid, r_a1]; linarith
  have hrmid_ra1 : r_mid < r_a1 := by dsimp [r_mid, r_a1]; linarith
  have hra1_rb : r_a1 < r_b := by dsimp [r_a1, r_b]; linarith
  have hrb_lt1 : r_b < 1 := by dsimp [r_b]; linarith
  have hrmid_lt1 : r_mid < 1 := by linarith
  have hcl_mid : IsClosed {q : StandardHandle | ‖(q.1 : Euc2)‖ ≤ r_mid} :=
    isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K_ext_o : Set M :=
    Δ_pos.disc.framing '' {q : StandardHandle | ‖(q.1 : Euc2)‖ ≤ r_mid} ∪
    Δ_neg.disc.framing '' {q : StandardHandle | ‖(q.1 : Euc2)‖ ≤ r_mid}
  have hKext_cpt : IsCompact K_ext_o :=
    (hcl_mid.isCompact.image Δ_pos.disc.framing.continuous).union
      (hcl_mid.isCompact.image Δ_neg.disc.framing.continuous)
  have hKmid_open_p : Δ_pos.disc.framing '' {q : StandardHandle | ‖(q.1 : Euc2)‖ ≤ r_mid} ⊆
      Δ_pos.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} :=
    image_mono fun q hq => mem_ball_zero_iff.mpr (lt_of_le_of_lt hq hrmid_lt1)
  have hKmid_open_n : Δ_neg.disc.framing '' {q : StandardHandle | ‖(q.1 : Euc2)‖ ≤ r_mid} ⊆
      Δ_neg.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} :=
    image_mono fun q hq => mem_ball_zero_iff.mpr (lt_of_le_of_lt hq hrmid_lt1)
  have hKext_sub : K_ext_o ⊆ V_out ∪ SmoothModelGrope4D.openCapsCarrier G_out :=
    union_subset (hKmid_open_p.trans hΔp_open) (hKmid_open_n.trans hΔn_open)
  have hKext_disj : Disjoint K_ext_o (Z_avoid ∪ Φ '' g.support ∪ p1bStep3_p181_grope2_horizSlice G_out) := by
    refine Disjoint.union_right ?_ (Disjoint.union_left (hΔp_disj_h.mono_left hKmid_open_p)
      (hΔn_disj_h.mono_left hKmid_open_n))
    exact (Disjoint.union_left (Disjoint.union_right hVout_Z hVout_g) hOpenCaps_disj).mono_left hKext_sub
  -- Separate `K_ext_o` from `attachingCircle` in `V₀`:
  have hO_Kext_open : IsOpen (V₀ ∩ (Φ ∘ g.chart) ⁻¹' K_ext_oᶜ) :=
    (hΦg_cont.mono inter_subset_left).isOpen_inter_preimage hV₀_open hKext_cpt.isClosed.isOpen_compl
  have hO_Kext_sub : attachingCircle ⊆ V₀ ∩ (Φ ∘ g.chart) ⁻¹' K_ext_oᶜ := fun w hw =>
    ⟨hV₀_sub hw, Set.disjoint_right.mp (hKext_disj.mono_right (subset_union_right.trans subset_union_left))
      ⟨g.chart w, ⟨w, hw, rfl⟩, rfl⟩⟩
  obtain ⟨ε₁, hε₁_pos, hε₁_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hO_Kext_open hO_Kext_sub
  let η_c_max : ℝ := min (1 / 2 : ℝ) (min (1 - r_b) (ε_col / 2))
  have hηcmax_pos : 0 < η_c_max := lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  refine ⟨K_ext_o, ε_col, η_c_max, hKext_cpt, hKext_sub, hKext_disj, hεcol_pos, hεcol_dom,
    hηcmax_pos, min_le_left _ _, fun {η_c} hηc0 hηc_lt => ?_⟩
  have hηc1 : η_c < 1 / 2 := lt_of_lt_of_le hηc_lt (min_le_left _ _)
  have hrb_lt_eta : r_b < 1 - η_c / 2 := by
    have h1 : η_c < 1 - r_b := lt_of_lt_of_le hηc_lt ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  let r_b_mid : ℝ := (r_b + (1 - η_c / 2)) / 2
  have hrb_rbmid : r_b < r_b_mid := by dsimp [r_b_mid]; linarith
  have hrbmid_eta : r_b_mid < 1 - η_c / 2 := by dsimp [r_b_mid]; linarith
  obtain ⟨C_η, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hηc0
  let ρ_max : ℝ := min (1 / (4 * C_η)) (min ((1 - r_b) / 4) (min (ε_col / 8) (min (ε₁ / 8) (1 / 8))))
  have hρmax_pos : 0 < ρ_max :=
    lt_min (by positivity) (lt_min (by linarith) (lt_min (by positivity) (lt_min (by positivity) (by norm_num))))
  refine ⟨ρ_max, hρmax_pos, fun ρ_tor hρt0 hρt_lt {b_sub TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρC : ρ_tor * C_η ≤ 1 / 4 := by
    have h1 : ρ_tor ≤ 1 / (4 * C_η) := (hρt_lt.trans_le (min_le_left _ _)).le
    have h2 := mul_le_mul_of_nonneg_right h1 hC_pos.le
    have h3 : 1 / (4 * C_η) * C_η = 1 / 4 := by field_simp [hC_pos.ne']
    linarith
  have hρ_rb : ρ_tor < (1 - r_b) / 4 := hρt_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_ec : ρ_tor < ε_col / 8 := hρt_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_e1 : ρ_tor < ε₁ / 8 :=
    hρt_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ_8 : ρ_tor < 1 / 8 :=
    hρt_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hρ_rad : ρ_tor < (1 - η_c / 2) / 2 := by linarith
  obtain ⟨hUpol_o, hpol_cd, hpol_bij, hpol_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hηc0 (by linarith) hρt0 (by rwa [abs_neg]) hC_pos hC_bd hρC hρ_rad
  -- Select the matching pre-contracted parallel cap `Δ` (for `sgn = 1` or `sgn = -1`):
  have hsgn_cases : sgn = 1 ∨ sgn = -1 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hsgn
  have hαs_gb : |sgn * α_fix| ≤ gropeShiftBound 2 := by rw [abs_mul, hsgn, one_mul, abs_of_pos hαf_pos]; exact hαf_gb
  have hαs16 : |sgn * α_fix| ≤ 1 / 16 := (hαs_gb.trans (gropeShiftBound_le_200 2)).trans (by norm_num)
  have hΔ_ex : ∃ Δ : SmoothCap4D (b_orig.subDisc hαs16 hρf_pos hρf_32),
      (∀ p : StandardHandle, r_a ≤ ‖(p.1 : Euc2)‖ →
        Δ.disc.framing p = (G_out.subGrope hαs_gb hρf_pos hρf_32).1.stage.baseMap (handleToEuc4 p)) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ r_mid → Δ.disc.framing p ∈ K_ext_o) := by
    rcases hsgn_cases with rfl | rfl
    · exact ⟨Δ_pos, fun p hp => hΔp_col p (hra_p.trans hp),
        fun p hp => Or.inl ⟨p, hp, rfl⟩⟩
    · exact ⟨Δ_neg, fun p hp => hΔn_col p (hra_n.trans hp),
        fun p hp => Or.inr ⟨p, hp, rfl⟩⟩
  obtain ⟨Δ, hΔ_col, hΔ_Kext⟩ := hΔ_ex
  -- Define `v_sh`, `L_in`, `H_col_lin`, `H_col_pol`, `H_col`:
  let v_sh : Euc2 → Euc2 := fun v => WithLp.toLp 2 ![ρ₀ * v 0, -8 * α₀ + ρ₀ * v 1]
  have hvsh_cd : ContDiff ℝ ∞ v_sh := by
    have hpi : ContDiff ℝ ∞ (fun v : Euc2 => fun i : Fin 2 => ![ρ₀ * v 0, -8 * α₀ + ρ₀ * v 1] i) := by
      refine contDiff_pi.mpr fun i => ?_; fin_cases i
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  have hvsh_inj : Function.Injective v_sh := fun v₁ v₂ hEq => by
    have h0 : ρ₀ * v₁ 0 = ρ₀ * v₂ 0 := by
      simpa [v_sh, Matrix.cons_val_zero] using congrArg (fun w : Euc2 => w 0) hEq
    have h1 : -8 * α₀ + ρ₀ * v₁ 1 = -8 * α₀ + ρ₀ * v₂ 1 := by
      simpa [v_sh, Matrix.cons_val_one] using congrArg (fun w : Euc2 => w 1) hEq
    ext i; fin_cases i
    · exact mul_left_cancel₀ hρ₀0.ne' h0
    · exact mul_left_cancel₀ hρ₀0.ne' (add_left_cancel h1)
  let Vsh4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, v_sh (euc4ToEuc2Prod z).2)
  have hVsh4_cd : ContDiff ℝ ∞ Vsh4 :=
    contDiff_euc2ProdToEuc4.comp (euc4FstCLM.contDiff.prodMk (hvsh_cd.comp euc4SndCLM.contDiff))
  have hVsh4_inj : Function.Injective Vsh4 := fun z₁ z₂ hEq => by
    have h1 : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      simpa [Vsh4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
    have h2 : v_sh (euc4ToEuc2Prod z₁).2 = v_sh (euc4ToEuc2Prod z₂).2 := by
      simpa [Vsh4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext h1 (hvsh_inj h2)]
  have hVsh4_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ Vsh4 z) := fun z => by
    let Vinv : Euc4 → Euc4 := fun w => euc2ProdToEuc4 ((euc4ToEuc2Prod w).1,
      WithLp.toLp 2 ![ρ₀⁻¹ * (euc4ToEuc2Prod w).2 0, ρ₀⁻¹ * ((euc4ToEuc2Prod w).2 1 + 8 * α₀)])
    have hVinv_cd : ContDiff ℝ ∞ Vinv := by
      have hpi : ContDiff ℝ ∞ (fun w : Euc4 => fun i : Fin 2 =>
          ![ρ₀⁻¹ * (euc4ToEuc2Prod w).2 0, ρ₀⁻¹ * ((euc4ToEuc2Prod w).2 1 + 8 * α₀)] i) := by
        refine contDiff_pi.mpr fun i => ?_; fin_cases i
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff)
        · exact contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).add contDiff_const)
      exact contDiff_euc2ProdToEuc4.comp (euc4FstCLM.contDiff.prodMk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi))
    have hcomp : Vinv ∘ Vsh4 = id := by
      funext w; dsimp only [Function.comp_apply, id_eq, Vinv, Vsh4, v_sh]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : (WithLp.toLp 2 ![ρ₀⁻¹ * (ρ₀ * (euc4ToEuc2Prod w).2 0),
          ρ₀⁻¹ * (-8 * α₀ + ρ₀ * (euc4ToEuc2Prod w).2 1 + 8 * α₀)] : Euc2) = (euc4ToEuc2Prod w).2 := by
        ext i; fin_cases i <;> simp [hρ₀0.ne']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h2, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hfd := fderiv_comp z (hVinv_cd.differentiable (by simp) (Vsh4 z)) (hVsh4_cd.differentiable (by simp) z)
    rw [hcomp, fderiv_id] at hfd
    have hinj : Function.Injective (fderiv ℝ Vsh4 z) := fun x y hxy => by
      have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
      have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
      calc x = (fderiv ℝ Vinv (Vsh4 z)) ((fderiv ℝ Vsh4 z) x) := by simpa using hx
        _ = (fderiv ℝ Vinv (Vsh4 z)) ((fderiv ℝ Vsh4 z) y) := by rw [hxy]
        _ = y := by simpa using hy.symm
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hvsh_norm_le : ∀ v : Euc2, ‖v‖ < 5 / 4 → ‖v_sh v‖ < 1 := by
    intro v hv
    have hv0 : |v 0| ≤ 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv.le)
    have hv1 : |v 1| ≤ 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv.le)
    have hsq : ‖v_sh v‖ ^ 2 < 1 := by
      rw [euc2_norm_sq_expand]
      simp only [v_sh, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hx : |ρ₀ * v 0| ≤ 1 / 100 := by
        rw [abs_mul, abs_of_pos hρ₀0]; nlinarith only [hρ₀0, hρ₀_le, hα₀200, hv0]
      have hy : |-8 * α₀ + ρ₀ * v 1| ≤ 1 / 10 := by
        rw [abs_le]; constructor <;>
          nlinarith only [hρ₀0, hρ₀_le, hα₀0, hα₀200, (abs_le.mp hv1).1, (abs_le.mp hv1).2]
      have hx2 : (ρ₀ * v 0) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith only [hx, abs_nonneg (ρ₀ * v 0)]
      have hy2 : (-8 * α₀ + ρ₀ * v 1) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith only [hy, abs_nonneg (-8 * α₀ + ρ₀ * v 1)]
      nlinarith only [hx2, hy2]
    nlinarith only [hsq, norm_nonneg (v_sh v)]
  -- Transition linear coefficients `a_tr(r)`, `c_tr(r)`:
  let a_tr : ℝ → ℝ := fun r =>
    let t := p1bStep3_p181_s01 r_a1 r_b r
    (1 - t) * (ρ_fix / 4) + t * (ρ_tor * ρ₀ / 8)
  let c_tr : ℝ → ℝ := fun r =>
    let t := p1bStep3_p181_s01 r_a1 r_b r
    (1 - t) * Real.sin α_fix + t * (ρ_tor * α₀)
  have ha_tr_pos : ∀ r : ℝ, 0 < a_tr r := fun r => by
    have ht := p1bStep3_p181_s01_mem_Icc r_a1 r_b r
    dsimp only [a_tr]
    have h1 : 0 < ρ_fix / 4 := by positivity
    have h2 : 0 < ρ_tor * ρ₀ / 8 := by positivity
    by_cases h0 : p1bStep3_p181_s01 r_a1 r_b r = 0
    · rw [h0]; linarith only [h1]
    · nlinarith only [ht.1, ht.2, h1, h2, lt_of_le_of_ne ht.1 (Ne.symm h0)]
  have hc_sub_a : ∀ r : ℝ, 0 < c_tr r - (5 / 4 : ℝ) * a_tr r := fun r => by
    have ht := p1bStep3_p181_s01_mem_Icc r_a1 r_b r
    dsimp only [a_tr, c_tr, ρ_fix]
    have h1 : 0 < Real.sin α_fix - (5 / 4 : ℝ) * (Real.sin α_fix / 8 / 4) := by linarith only [hsin_f_pos]
    have h2 : 0 < ρ_tor * α₀ - (5 / 4 : ℝ) * (ρ_tor * ρ₀ / 8) := by nlinarith only [hρt0, hρ₀0, hρ₀_le, hα₀0]
    have hlin : (1 - p1bStep3_p181_s01 r_a1 r_b r) * Real.sin α_fix +
        p1bStep3_p181_s01 r_a1 r_b r * (ρ_tor * α₀) -
        (5 / 4 : ℝ) * ((1 - p1bStep3_p181_s01 r_a1 r_b r) * (Real.sin α_fix / 8 / 4) +
          p1bStep3_p181_s01 r_a1 r_b r * (ρ_tor * ρ₀ / 8)) =
        (1 - p1bStep3_p181_s01 r_a1 r_b r) * (Real.sin α_fix - (5 / 4 : ℝ) * (Real.sin α_fix / 8 / 4)) +
        p1bStep3_p181_s01 r_a1 r_b r * (ρ_tor * α₀ - (5 / 4 : ℝ) * (ρ_tor * ρ₀ / 8)) := by ring
    rw [hlin]
    by_cases h0 : p1bStep3_p181_s01 r_a1 r_b r = 0
    · rw [h0]; linarith only [h1]
    · nlinarith only [ht.1, ht.2, h1, h2, lt_of_le_of_ne ht.1 (Ne.symm h0)]
  let H_lin : Euc4 → complexTwoSpace := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    (euc2ToComplex_A9 u, toComplex (a_tr ‖u‖ * v 0) (sgn * c_tr ‖u‖ + (-sgn) * a_tr ‖u‖ * v 1))
  let H_pol : Euc4 → complexTwoSpace := fun z =>
    p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW (Vsh4 z))
  let H_col : Euc4 → complexTwoSpace := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ < r_b_mid then H_lin z else H_pol z
  have hH_overlap : ∀ z : Euc4, r_b < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 - η_c / 2 →
      H_lin z = H_pol z := fun z hlo hhi => by
    set u := (euc4ToEuc2Prod z).1
    set v := (euc4ToEuc2Prod z).2
    have ht1 : p1bStep3_p181_s01 r_a1 r_b ‖u‖ = 1 := p1bStep3_p181_s01_one hra1_rb hlo.le
    have ha1 : a_tr ‖u‖ = ρ_tor * ρ₀ / 8 := by simp [a_tr, ht1]
    have hc1 : c_tr ‖u‖ = ρ_tor * α₀ := by simp [c_tr, ht1]
    have htw_id : TW (Vsh4 z) = Vsh4 z := hTW_id _ (by simpa [Vsh4, u] using hhi.le)
    have hpol_eq : H_pol z = p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (Vsh4 z) := by
      dsimp only [H_pol]; rw [htw_id]
    dsimp only [u] at ha1 hc1
    rw [hpol_eq, p1bStep3_polarCollarMap_eq_inner (by simpa [Vsh4, u] using hhi.le)]
    dsimp only [H_lin, Vsh4, v_sh]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, ha1, hc1]
    exact Prod.ext rfl (Complex.ext (by simp [toComplex]; ring) (by simp [toComplex]; ring))
  have hH_ev_lin : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 - η_c / 2 → H_col =ᶠ[𝓝 z] H_lin := fun z hz => by
    have hO : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 - η_c / 2} :=
      isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const
    filter_upwards [hO.mem_nhds hz] with w hw
    dsimp only [H_col]; split_ifs with h
    · rfl
    · exact (hH_overlap w (by linarith) hw).symm
  have hH_ev_pol : ∀ z : Euc4, r_b < ‖(euc4ToEuc2Prod z).1‖ → H_col =ᶠ[𝓝 z] H_pol := fun z hz => by
    have hO : IsOpen {w : Euc4 | r_b < ‖(euc4ToEuc2Prod w).1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
    filter_upwards [hO.mem_nhds hz] with w hw
    dsimp only [H_col]; split_ifs with h
    · exact hH_overlap w hw (by linarith)
    · rfl
  have hHlin_reg : ∀ z : Euc4, 0 < ‖(euc4ToEuc2Prod z).1‖ →
      ContDiffAt ℝ ∞ H_lin z ∧ Function.Bijective (fderiv ℝ H_lin z) := by
    intro z hz
    have hu_at : ∀ w : Euc4, 0 < ‖(euc4ToEuc2Prod w).1‖ →
        ContDiffAt ℝ ∞ (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) w := fun w hw =>
      (contDiffAt_norm (𝕜 := ℝ) (norm_pos_iff.mp hw)).comp w euc4FstCLM.contDiff.contDiffAt
    have ha_at : ∀ w : Euc4, 0 < ‖(euc4ToEuc2Prod w).1‖ → ContDiffAt ℝ ∞ (fun x : Euc4 => a_tr ‖(euc4ToEuc2Prod x).1‖) w := fun w hw =>
      (((contDiff_const.sub (p1bStep3_p181_s01_contDiff r_a1 r_b)).mul contDiff_const).add
        ((p1bStep3_p181_s01_contDiff r_a1 r_b).mul contDiff_const)).contDiffAt.comp w (hu_at w hw)
    have hc_at : ∀ w : Euc4, 0 < ‖(euc4ToEuc2Prod w).1‖ → ContDiffAt ℝ ∞ (fun x : Euc4 => c_tr ‖(euc4ToEuc2Prod x).1‖) w := fun w hw =>
      (((contDiff_const.sub (p1bStep3_p181_s01_contDiff r_a1 r_b)).mul contDiff_const).add
        ((p1bStep3_p181_s01_contDiff r_a1 r_b).mul contDiff_const)).contDiffAt.comp w (hu_at w hw)
    have htoC_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => toComplex p.1 p.2) :=
      Complex.equivRealProdCLM.symm.contDiff
    have hcd : ContDiffAt ℝ ∞ H_lin z := by
      refine (euc2ToComplex_A9.contDiff.contDiffAt.comp z euc4FstCLM.contDiff.contDiffAt).prodMk ?_
      refine htoC_cd.contDiffAt.comp z (ContDiffAt.prodMk ?_ ?_)
      · exact (ha_at z hz).mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z euc4SndCLM.contDiff.contDiffAt)
      · exact (contDiffAt_const.mul (hc_at z hz)).add
          ((contDiffAt_const.mul (ha_at z hz)).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z euc4SndCLM.contDiff.contDiffAt))
    let H_lin_inv : complexTwoSpace → Euc4 := fun w =>
      let u := complexToEuc2CLE_A8 w.1
      euc2ProdToEuc4 (u, WithLp.toLp 2 ![(a_tr ‖u‖)⁻¹ * w.2.re, (-sgn) * (a_tr ‖u‖)⁻¹ * (w.2.im - sgn * c_tr ‖u‖)])
    have hHz_u : ‖complexToEuc2CLE_A8 (H_lin z).1‖ = ‖(euc4ToEuc2Prod z).1‖ := by
      simp [H_lin, complexToEuc2CLE_A8_norm]
    have hinv_cd : ContDiffAt ℝ ∞ H_lin_inv (H_lin z) := by
      have hu1_pos : 0 < ‖complexToEuc2CLE_A8 (H_lin z).1‖ := by rw [hHz_u]; exact hz
      have hnu : ContDiffAt ℝ ∞ (fun w : complexTwoSpace => ‖complexToEuc2CLE_A8 w.1‖) (H_lin z) :=
        (contDiffAt_norm (𝕜 := ℝ) (norm_pos_iff.mp hu1_pos)).comp (H_lin z)
          (complexToEuc2CLE_A8.contDiff.contDiffAt.comp (H_lin z) contDiffAt_fst)
      have ha_w : ContDiffAt ℝ ∞ (fun w : complexTwoSpace => a_tr ‖complexToEuc2CLE_A8 w.1‖) (H_lin z) :=
        (((contDiff_const.sub (p1bStep3_p181_s01_contDiff r_a1 r_b)).mul contDiff_const).add
          ((p1bStep3_p181_s01_contDiff r_a1 r_b).mul contDiff_const)).contDiffAt.comp (H_lin z) hnu
      have hc_w : ContDiffAt ℝ ∞ (fun w : complexTwoSpace => c_tr ‖complexToEuc2CLE_A8 w.1‖) (H_lin z) :=
        (((contDiff_const.sub (p1bStep3_p181_s01_contDiff r_a1 r_b)).mul contDiff_const).add
          ((p1bStep3_p181_s01_contDiff r_a1 r_b).mul contDiff_const)).contDiffAt.comp (H_lin z) hnu
      have hpi : ContDiffAt ℝ ∞ (fun w : complexTwoSpace => fun i : Fin 2 =>
          ![(a_tr ‖complexToEuc2CLE_A8 w.1‖)⁻¹ * w.2.re,
            (-sgn) * (a_tr ‖complexToEuc2CLE_A8 w.1‖)⁻¹ * (w.2.im - sgn * c_tr ‖complexToEuc2CLE_A8 w.1‖)] i) (H_lin z) := by
        refine contDiffAt_pi.mpr fun i => ?_; fin_cases i
        · exact (ha_w.inv (ha_tr_pos _).ne').mul (Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd)
        · exact (contDiffAt_const.mul (ha_w.inv (ha_tr_pos _).ne')).mul
            ((Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_snd).sub (contDiffAt_const.mul hc_w))
      exact contDiff_euc2ProdToEuc4.contDiffAt.comp (H_lin z)
        ((complexToEuc2CLE_A8.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ hpi))
    have hGF : H_lin_inv ∘ H_lin = id := by
      funext w; dsimp only [Function.comp_apply, id_eq, H_lin_inv, H_lin]
      have hcu : complexToEuc2CLE_A8 (euc2ToComplex_A9 (euc4ToEuc2Prod w).1) = (euc4ToEuc2Prod w).1 :=
        complexToEuc2CLE_A8.apply_symm_apply _
      rw [hcu]
      have hs2 : sgn * sgn = 1 := by rcases hsgn_cases with rfl | rfl <;> norm_num
      have ha_ne : a_tr ‖(euc4ToEuc2Prod w).1‖ ≠ 0 := (ha_tr_pos _).ne'
      have hv_eq : (WithLp.toLp 2 ![(a_tr ‖(euc4ToEuc2Prod w).1‖)⁻¹ * (toComplex (a_tr ‖(euc4ToEuc2Prod w).1‖ * (euc4ToEuc2Prod w).2 0)
            (sgn * c_tr ‖(euc4ToEuc2Prod w).1‖ + (-sgn) * a_tr ‖(euc4ToEuc2Prod w).1‖ * (euc4ToEuc2Prod w).2 1)).re,
          (-sgn) * (a_tr ‖(euc4ToEuc2Prod w).1‖)⁻¹ * ((toComplex (a_tr ‖(euc4ToEuc2Prod w).1‖ * (euc4ToEuc2Prod w).2 0)
            (sgn * c_tr ‖(euc4ToEuc2Prod w).1‖ + (-sgn) * a_tr ‖(euc4ToEuc2Prod w).1‖ * (euc4ToEuc2Prod w).2 1)).im -
            sgn * c_tr ‖(euc4ToEuc2Prod w).1‖)] : Euc2) = (euc4ToEuc2Prod w).2 := by
        ext i; fin_cases i
        · simp [toComplex]; field_simp [ha_ne]
        · simp only [toComplex_im, add_sub_cancel_left]
          calc (-sgn) * (a_tr ‖(euc4ToEuc2Prod w).1‖)⁻¹ * (-sgn * a_tr ‖(euc4ToEuc2Prod w).1‖ * (euc4ToEuc2Prod w).2 1)
              = (sgn * sgn) * ((a_tr ‖(euc4ToEuc2Prod w).1‖)⁻¹ * a_tr ‖(euc4ToEuc2Prod w).1‖) * (euc4ToEuc2Prod w).2 1 := by ring
            _ = (euc4ToEuc2Prod w).2 1 := by rw [hs2, inv_mul_cancel₀ ha_ne, one_mul, one_mul]
      rw [hv_eq, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hfd := fderiv_comp z (hinv_cd.differentiableAt (by simp)) (hcd.differentiableAt (by simp))
    rw [hGF, fderiv_id] at hfd
    have hinj : Function.Injective (fderiv ℝ H_lin z) := fun x y hxy => by
      have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
      have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
      calc x = (fderiv ℝ H_lin_inv (H_lin z)) ((fderiv ℝ H_lin z) x) := by simpa using hx
        _ = (fderiv ℝ H_lin_inv (H_lin z)) ((fderiv ℝ H_lin z) y) := by rw [hxy]
        _ = y := by simpa using hy.symm
    exact ⟨hcd, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [Complex.finrank_real_complex])).mp hinj⟩
  have hHpol_reg : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ < 5 / 4 →
      ContDiffAt ℝ ∞ H_pol z ∧ Function.Bijective (fderiv ℝ H_pol z) := fun z hz => by
    have hv1 : |(euc4ToEuc2Prod (TW (Vsh4 z))).2 1| < 3 / 2 := by
      rw [hTW_snd]; simp only [Vsh4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact lt_trans ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v_sh (euc4ToEuc2Prod z).2) 1).trans_lt
        (hvsh_norm_le _ hz)) (by norm_num)
    have hp_at : ContDiffAt ℝ ∞ (p1bStep3_polarCollarMap η_c ρ_tor (-sgn)) (TW (Vsh4 z)) :=
      (hpol_cd _ hv1).contDiffAt (hUpol_o.mem_nhds hv1)
    have htv_cd : ContDiff ℝ ∞ (TW ∘ Vsh4) := hTW_cd.comp hVsh4_cd
    have hcd : ContDiffAt ℝ ∞ H_pol z := by
      change ContDiffAt ℝ ∞ (p1bStep3_polarCollarMap η_c ρ_tor (-sgn) ∘ (TW ∘ Vsh4)) z
      exact hp_at.comp z htv_cd.contDiffAt
    have hbij : Function.Bijective (fderiv ℝ H_pol z) := by
      change Function.Bijective (fderiv ℝ (p1bStep3_polarCollarMap η_c ρ_tor (-sgn) ∘ (TW ∘ Vsh4)) z)
      rw [fderiv_comp z (hp_at.differentiableAt (by simp)) (htv_cd.differentiable (by simp) z),
        fderiv_comp z (hTW_cd.differentiable (by simp) (Vsh4 z)) (hVsh4_cd.differentiable (by simp) z)]
      exact (hpol_bij _ hv1).comp ((hTW_bij (Vsh4 z)).comp (hVsh4_bij z))
    exact ⟨hcd, hbij⟩
  have hHcol_reg : ∀ z : Euc4, r_a < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).2‖ < 5 / 4 →
      ContDiffAt ℝ ∞ H_col z ∧ Function.Bijective (fderiv ℝ H_col z) := fun z hu hv => by
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 1 - η_c / 2
    · have hev := hH_ev_lin z hlt
      obtain ⟨hcd, hbij⟩ := hHlin_reg z (by linarith)
      exact ⟨hcd.congr_of_eventuallyEq hev, by rw [hev.fderiv_eq]; exact hbij⟩
    · have hev := hH_ev_pol z (by linarith)
      obtain ⟨hcd, hbij⟩ := hHpol_reg z hv
      exact ⟨hcd.congr_of_eventuallyEq hev, by rw [hev.fderiv_eq]; exact hbij⟩
  -- Check `H_col` bounds on `StandardHandle` for `r_a < ‖u‖`:
  have hHcol_handle : ∀ p : StandardHandle, r_a < ‖(p.1 : Euc2)‖ →
      let w := H_col (handleToEuc4 p)
      |‖w.1‖ - 1| < 2 * ε_col ∧ ‖w.1‖ ≤ 1 ∧ ‖w.2‖ < 2 * ε_col ∧ w.2.im ≠ 0 ∧
      (‖(p.1 : Euc2)‖ ≤ 1 - η_c / 8 → ‖w.1‖ ≤ 1 - η_c / 8) ∧
      (1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ → w = H_pol (handleToEuc4 p)) := by
    intro p hp
    have hp1_le : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hp2_le : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    by_cases hlt : ‖(p.1 : Euc2)‖ < r_b_mid
    · have hw_eq : H_col (handleToEuc4 p) = H_lin (handleToEuc4 p) := by
        dsimp only [H_col]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, if_pos hlt]
      dsimp only; rw [hw_eq]
      have hw1_norm : ‖(H_lin (handleToEuc4 p)).1‖ = ‖(p.1 : Euc2)‖ := by
        simp [H_lin, handleToEuc4]
      have ha_le : a_tr ‖(p.1 : Euc2)‖ ≤ ε_col / 8 := by
        have ht := p1bStep3_p181_s01_mem_Icc r_a1 r_b ‖(p.1 : Euc2)‖
        have h1 : ρ_fix / 4 ≤ ε_col / 8 := by dsimp [ρ_fix]; linarith only [hsin_f_le, hαf_eps, hεcol_pos]
        have h2 : ρ_tor * ρ₀ / 8 ≤ ε_col / 8 := by nlinarith only [hρt0, hρ_ec, hρ₀0, hρ₀_le, hα₀200]
        dsimp only [a_tr]; nlinarith only [ht.1, ht.2, h1, h2]
      have hc_le : c_tr ‖(p.1 : Euc2)‖ ≤ ε_col / 4 := by
        have ht := p1bStep3_p181_s01_mem_Icc r_a1 r_b ‖(p.1 : Euc2)‖
        have h1 : Real.sin α_fix ≤ ε_col / 4 := by linarith only [hsin_f_le, hαf_eps, hεcol_pos]
        have h2 : ρ_tor * α₀ ≤ ε_col / 4 := by nlinarith only [hρt0, hρ_ec, hα₀0, hα₀200]
        dsimp only [c_tr]; nlinarith only [ht.1, ht.2, h1, h2]
      have hv0 : |p.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans hp2_le
      have hv1 : |p.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans hp2_le
      have hw2_lt : ‖(H_lin (handleToEuc4 p)).2‖ < 2 * ε_col := by
        dsimp only [H_lin]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        refine lt_of_le_of_lt (p181_norm_toComplex_le _ _) ?_
        have hre : |a_tr ‖(p.1 : Euc2)‖ * p.2.1 0| ≤ ε_col / 8 := by
          rw [abs_mul, abs_of_pos (ha_tr_pos _)]; nlinarith only [ha_tr_pos ‖(p.1 : Euc2)‖, ha_le, hv0]
        have him : |sgn * c_tr ‖(p.1 : Euc2)‖ + (-sgn) * a_tr ‖(p.1 : Euc2)‖ * p.2.1 1| ≤ ε_col / 2 := by
          have hc_pos : 0 < c_tr ‖(p.1 : Euc2)‖ := by linarith [hc_sub_a ‖(p.1 : Euc2)‖, ha_tr_pos ‖(p.1 : Euc2)‖]
          calc |sgn * c_tr ‖(p.1 : Euc2)‖ + (-sgn) * a_tr ‖(p.1 : Euc2)‖ * p.2.1 1|
              ≤ |sgn * c_tr ‖(p.1 : Euc2)‖| + |(-sgn) * a_tr ‖(p.1 : Euc2)‖ * p.2.1 1| := abs_add_le _ _
            _ ≤ c_tr ‖(p.1 : Euc2)‖ + a_tr ‖(p.1 : Euc2)‖ := by
                rw [abs_mul, hsgn, one_mul, abs_of_pos hc_pos, abs_mul, abs_mul, abs_neg, hsgn, one_mul,
                  abs_of_pos (ha_tr_pos _)]
                nlinarith only [ha_tr_pos ‖(p.1 : Euc2)‖, hv1]
            _ ≤ ε_col / 2 := by linarith only [ha_le, hc_le, hεcol_pos]
        linarith only [hre, him, hεcol_pos]
      have him_ne : (H_lin (handleToEuc4 p)).2.im ≠ 0 := by
        dsimp only [H_lin]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, toComplex_im]
        have hsgn_ne : sgn ≠ 0 := by intro h0; rw [h0, abs_zero] at hsgn; norm_num at hsgn
        have hfac : sgn * c_tr ‖(p.1 : Euc2)‖ + (-sgn) * a_tr ‖(p.1 : Euc2)‖ * p.2.1 1 =
            sgn * (c_tr ‖(p.1 : Euc2)‖ - a_tr ‖(p.1 : Euc2)‖ * p.2.1 1) := by ring
        rw [hfac]
        refine mul_ne_zero hsgn_ne ?_
        have hgt := hc_sub_a ‖(p.1 : Euc2)‖
        have hmul : a_tr ‖(p.1 : Euc2)‖ * p.2.1 1 ≤ a_tr ‖(p.1 : Euc2)‖ := by
          nlinarith only [ha_tr_pos ‖(p.1 : Euc2)‖, (abs_le.mp hv1).2]
        linarith only [hgt, hmul, ha_tr_pos ‖(p.1 : Euc2)‖]
      refine ⟨by rw [hw1_norm, abs_of_nonpos (by linarith)]; linarith, by rw [hw1_norm]; exact hp1_le,
        hw2_lt, him_ne, fun hle => by rw [hw1_norm]; exact hle, fun hge => by linarith⟩
    · push Not at hlt
      have hw_eq : H_col (handleToEuc4 p) = H_pol (handleToEuc4 p) := by
        dsimp only [H_col]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, if_neg (not_lt.mpr hlt)]
      dsimp only; rw [hw_eq]
      have hvsh_le : ‖v_sh p.2.1‖ ≤ 1 := (hvsh_norm_le p.2.1 (by linarith)).le
      have hbd := p1bStep3_polarCollarMap_handle_bounds hηc0 (by linarith) hρt0 (by rwa [abs_neg]) hρ_rad
        (u := (euc4ToEuc2Prod (TW (Vsh4 (handleToEuc4 p)))).1)
        (v := (euc4ToEuc2Prod (TW (Vsh4 (handleToEuc4 p)))).2)
        (by rw [hTW_norm]; simpa [Vsh4, handleToEuc4] using hp1_le)
        (by rw [hTW_snd]; simpa [Vsh4, handleToEuc4] using hvsh_le)
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
      have hw1_le_p : ‖(H_pol (handleToEuc4 p)).1‖ ≤ ‖(p.1 : Euc2)‖ := by
        have h1 := hbd.1; rw [hTW_norm] at h1; simpa [H_pol, Vsh4, handleToEuc4] using h1
      have hw1_ge : 1 - ε_col / 2 < ‖(H_pol (handleToEuc4 p)).1‖ := by
        by_cases hin : ‖(euc4ToEuc2Prod (TW (Vsh4 (handleToEuc4 p)))).1‖ ≤ 1 - η_c / 2
        · have h1 := hTW_norm (Vsh4 (handleToEuc4 p))
          dsimp only [H_pol]; rw [p1bStep3_polarCollarMap_eq_inner hin]
          rw [LinearIsometryEquiv.norm_map, h1]; simp only [Vsh4, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
        · push Not at hin
          dsimp only [H_pol]; rw [p1bStep3_polarCollarMap_eq_outer hin]
          set ut := (euc4ToEuc2Prod (TW (Vsh4 (handleToEuc4 p)))).1
          set vt := (euc4ToEuc2Prod (TW (Vsh4 (handleToEuc4 p)))).2
          have hch := p1bStep3_collarChi_mem_Icc η_c ‖ut‖
          have hcos := Real.cos_le_one (vt 1 / 8)
          have hmul : p1bStep3_collarChi η_c ‖ut‖ * Real.cos (vt 1 / 8) ≤ 1 := by
            nlinarith only [hch.1, hch.2, hcos]
          have hpos : 0 < ‖ut‖ - ρ_tor * p1bStep3_collarChi η_c ‖ut‖ * Real.cos (vt 1 / 8) := by
            nlinarith only [hin, hηc_lt, hρt0, hρ_rad, hmul]
          dsimp only [p1bStep3_radNorm2D]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos.le (by linarith)),
            LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
          have hut_eq : ‖ut‖ = ‖(p.1 : Euc2)‖ := by
            dsimp [ut]; rw [hTW_norm]; simp [Vsh4, handleToEuc4]
          have hmul2 : ρ_tor * p1bStep3_collarChi η_c ‖ut‖ * Real.cos (vt 1 / 8) ≤ ρ_tor := by
            nlinarith only [hρt0, hmul]
          linarith only [hra_eps, hra_rmid, hrmid_ra1, hra1_rb, hrb_rbmid, hlt, hut_eq, hρ_ec, hmul2, hεcol_pos]
      have hv1_ne : (euc4ToEuc2Prod (TW (Vsh4 (handleToEuc4 p)))).2 1 ≠ 0 := by
        rw [hTW_snd]; simp only [Vsh4, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v_sh, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hv1 : |p.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans hp2_le
        intro hEq
        nlinarith only [hEq, hα₀0, hρ₀0, hρ₀_le, (abs_le.mp hv1).1, (abs_le.mp hv1).2]
      have hv1_bd : |(euc4ToEuc2Prod (TW (Vsh4 (handleToEuc4 p)))).2 1| ≤ 1 := by
        rw [hTW_snd]; simp only [Vsh4, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v_sh p.2.1) 1).trans hvsh_le
      refine ⟨by rw [abs_of_nonpos (by linarith)]; linarith, hw1_le_p.trans hp1_le,
        lt_of_le_of_lt hbd.2.1 (by linarith),
        fplus_polarCollarMap_im_ne_zero hρt0 (by rwa [abs_neg]) hv1_bd hv1_ne,
        fun hle => hw1_le_p.trans hle, fun _ => rfl⟩
  -- Define `L_in`, `F_in`, `F_out`, `F_raw`, and open domain `U_dom`:
  let s_v_CLM : Euc2 →L[ℝ] Euc2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | ⟨1, _⟩ => (-sgn) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hsv_apply : ∀ v : Euc2, s_v_CLM v = WithLp.toLp 2 ![v 0, (-sgn) * v 1] := fun v => by
    ext i; fin_cases i <;> simp [s_v_CLM]
  have hsv_norm : ∀ v : Euc2, ‖s_v_CLM v‖ = ‖v‖ := fun v => by
    have hsq : ‖s_v_CLM v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [hsv_apply, euc2_norm_sq_expand, euc2_norm_sq_expand]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs2 : (-sgn) ^ 2 = 1 := by rcases hsgn_cases with rfl | rfl <;> norm_num
      linear_combination (v 1) ^ 2 * hs2
    nlinarith [norm_nonneg (s_v_CLM v), norm_nonneg v]
  let L_in : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (((1 / 4 : ℝ) • s_v_CLM).comp euc4SndCLM))
  have hLin_bij : Function.Bijective L_in := by
    have hinj : Function.Injective L_in := fun x y hxy => by
      have h1 : (euc4ToEuc2Prod x).1 = (euc4ToEuc2Prod y).1 := by
        simpa [L_in, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using
          congrArg (fun w => (euc4ToEuc2Prod w).1) hxy
      have h2 : (1 / 4 : ℝ) • s_v_CLM (euc4ToEuc2Prod x).2 = (1 / 4 : ℝ) • s_v_CLM (euc4ToEuc2Prod y).2 := by
        simpa [L_in, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using
          congrArg (fun w => (euc4ToEuc2Prod w).2) hxy
      have h3 : s_v_CLM (euc4ToEuc2Prod x).2 = s_v_CLM (euc4ToEuc2Prod y).2 :=
        smul_right_injective Euc2 (by norm_num : (1 / 4 : ℝ) ≠ 0) h2
      have h4 : (euc4ToEuc2Prod x).2 = (euc4ToEuc2Prod y).2 := by
        have hdiff : s_v_CLM ((euc4ToEuc2Prod x).2 - (euc4ToEuc2Prod y).2) = 0 := by rw [map_sub, h3, sub_self]
        have hn := hsv_norm ((euc4ToEuc2Prod x).2 - (euc4ToEuc2Prod y).2)
        rw [hdiff, norm_zero] at hn
        exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y, Prod.ext h1 h4]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let F_in : Euc4 → M := Δ.disc.extMap ∘ L_in
  let F_out : Euc4 → M := fun z => Φ (g.chart (H_col z))
  let F_raw : Euc4 → M := fun z => if ‖(euc4ToEuc2Prod z).1‖ < r_mid then F_in z else F_out z
  have hFin_Fout_overlap : ∀ z : Euc4, r_a < ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ < r_a1 → ‖(euc4ToEuc2Prod z).2‖ < 5 / 4 → F_in z = F_out z := by
    intro z hlo hhi hv
    set u := (euc4ToEuc2Prod z).1
    set v := (euc4ToEuc2Prod z).2
    have hu_lt1 : ‖u‖ < 1 := by linarith
    have hv_q_le : ‖(1 / 4 : ℝ) • s_v_CLM v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hsv_norm]; linarith
    let q : StandardHandle :=
      (⟨u, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨(1 / 4 : ℝ) • s_v_CLM v, mem_closedBall_zero_iff.mpr hv_q_le⟩)
    have hLz : L_in z = handleToEuc4 q := rfl
    have hFin_eq : F_in z = Δ.disc.framing q := by
      change Δ.disc.extMap (L_in z) = _; rw [hLz]; exact Δ.disc.extMap_eq q
    rw [hFin_eq, hΔ_col q (by change r_a ≤ ‖u‖; exact hlo.le)]
    have hSub_eq : (G_out.subGrope hαs_gb hρf_pos hρf_32).1.stage.baseMap (handleToEuc4 q) =
        G_out.stage.baseMap (euc2ProdToEuc4 (u, normalStripBlendMap (sgn * α_fix) ρ_fix u ((1 / 4 : ℝ) • s_v_CLM v))) := rfl
    rw [hSub_eq, normalStripBlendMap_eq_affine (by linarith)]
    have hH_eq : H_col z = H_lin z := by dsimp only [H_col]; rw [if_pos (by linarith)]
    have ht0 : p1bStep3_p181_s01 r_a1 r_b ‖u‖ = 0 := p1bStep3_p181_s01_zero hra1_rb hhi.le
    have ha0 : a_tr ‖u‖ = ρ_fix / 4 := by simp [a_tr, ht0]
    have hc0 : c_tr ‖u‖ = Real.sin α_fix := by simp [c_tr, ht0]
    have hHlin_eq : H_lin z = (euc2ToComplex_A9 u,
        toComplex ((ρ_fix / 4) * v 0) (sgn * Real.sin α_fix + (-sgn) * (ρ_fix / 4) * v 1)) := by
      simp [H_lin, u, v, ha0, hc0]
    have hHlin_V₀ : H_lin z ∈ V₀ := by
      refine hball_V₀ _ ?_ ?_
      · rw [hHlin_eq, LinearIsometryEquiv.norm_map, abs_of_nonpos (by linarith)]; linarith
      · rw [hHlin_eq]
        refine lt_of_le_of_lt (p181_norm_toComplex_le _ _) ?_
        have hv0 : |v 0| ≤ 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv.le
        have hv1 : |v 1| ≤ 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv.le
        have h1 : |(ρ_fix / 4) * v 0| ≤ ε_col / 8 := by
          rw [abs_mul, abs_of_pos (by positivity)]; dsimp [ρ_fix]; nlinarith only [hsin_f_pos, hsin_f_le, hαf_eps, hv0]
        have h2 : |sgn * Real.sin α_fix + (-sgn) * (ρ_fix / 4) * v 1| ≤ ε_col / 2 := by
          calc |sgn * Real.sin α_fix + (-sgn) * (ρ_fix / 4) * v 1|
              ≤ |sgn * Real.sin α_fix| + |(-sgn) * (ρ_fix / 4) * v 1| := abs_add_le _ _
            _ ≤ Real.sin α_fix + (ρ_fix / 4) * (5 / 4) := by
                rw [abs_mul, hsgn, one_mul, abs_of_pos hsin_f_pos, abs_mul, abs_mul, abs_neg, hsgn, one_mul,
                  abs_of_pos (by positivity : 0 < ρ_fix / 4)]
                nlinarith only [hρf_pos, hv1]
            _ ≤ ε_col / 2 := by dsimp [ρ_fix]; linarith only [hsin_f_pos, hsin_f_le, hαf_eps]
        linarith
    dsimp only [F_out]; rw [hH_eq, ← hVcol'_agree (H_lin z) hHlin_V₀.1.1, hHlin_eq, p181_complexTwoToEuc4_apply_coords]
    congr 1; apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    ext i; fin_cases i
    · simp [hsv_apply]; ring
    · simp [hsv_apply, p181_sin_sgn_mul hsgn]; ring
  let V_box : Set complexTwoSpace := {w : complexTwoSpace | |‖w.1‖ - 1| < 2 * ε_col ∧ ‖w.2‖ < 2 * ε_col}
  have hVbox_o : IsOpen V_box :=
    (isOpen_lt (continuous_abs.comp ((continuous_norm.comp continuous_fst).sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hHcol_cont_on : ContinuousOn H_col {z : Euc4 | r_a < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4} :=
    fun z hz => (hHcol_reg z hz.1 hz.2).1.continuousAt.continuousWithinAt
  have hO_out_open : IsOpen ({z : Euc4 | r_a < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4} ∩ H_col ⁻¹' V_box) :=
    hHcol_cont_on.isOpen_inter_preimage
      ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)) hVbox_o
  let U_dom : Set Euc4 :=
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < r_a1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4} ∪
    ({z : Euc4 | r_a < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4} ∩ H_col ⁻¹' V_box)
  have hUdom_open : IsOpen U_dom :=
    ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
      (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)).union hO_out_open
  have hH_sub_U : handleToEuc4 '' (univ : Set StandardHandle) ⊆ U_dom := by
    rintro _ ⟨p, -, rfl⟩
    have hv : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 5 / 4 := by
      simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by norm_num)
    by_cases hlt : ‖(p.1 : Euc2)‖ < r_a1
    · exact Or.inl ⟨by simpa [handleToEuc4] using hlt, hv⟩
    · push Not at hlt
      have hp_ra : r_a < ‖(p.1 : Euc2)‖ := by linarith
      have hhb := hHcol_handle p hp_ra
      exact Or.inr ⟨⟨by simpa [handleToEuc4] using hp_ra, hv⟩, hhb.1, hhb.2.2.1⟩
  have hFraw_ev_in : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < r_a1 → ‖(euc4ToEuc2Prod z).2‖ < 5 / 4 →
      F_raw =ᶠ[𝓝 z] F_in := fun z hu hv => by
    have hO : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r_a1 ∧ ‖(euc4ToEuc2Prod w).2‖ < 5 / 4} :=
      (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
    filter_upwards [hO.mem_nhds ⟨hu, hv⟩] with w hw
    dsimp only [F_raw]; split_ifs with h
    · rfl
    · exact (hFin_Fout_overlap w (by linarith) hw.1 hw.2).symm
  have hFraw_ev_out : ∀ z : Euc4, r_a < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).2‖ < 5 / 4 →
      F_raw =ᶠ[𝓝 z] F_out := fun z hu hv => by
    have hO : IsOpen {w : Euc4 | r_a < ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < 5 / 4} :=
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
    filter_upwards [hO.mem_nhds ⟨hu, hv⟩] with w hw
    dsimp only [F_raw]; split_ifs with h
    · exact hFin_Fout_overlap w hw.1 (by linarith) hw.2
    · rfl
  have hFraw_reg : ∀ z ∈ U_dom,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_raw z ∧
      (∀ p : StandardHandle, z = handleToEuc4 p →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (F_raw z) ∘ F_raw) z)) := by
    intro z hz
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < r_mid
    · have hv : ‖(euc4ToEuc2Prod z).2‖ < 5 / 4 := by rcases hz with h | h; exact h.2; exact h.1.2
      have hev := hFraw_ev_in z (by linarith) hv
      have hFin_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in z :=
        (Δ.disc.contMDiff_extMap (L_in z)).comp z L_in.contDiff.contDiffAt.contMDiffAt
      refine ⟨hFin_at.congr_of_eventuallyEq hev, fun p hpz => ?_⟩
      subst hpz
      let q_p : StandardHandle := (p.1, ⟨(1 / 4 : ℝ) • s_v_CLM p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), hsv_norm]
        linarith only [mem_closedBall_zero_iff.mp p.2.2])⟩)
      have hLp : L_in (handleToEuc4 p) = handleToEuc4 q_p := rfl
      have hev_ch : (chartAt Euc4 (F_raw (handleToEuc4 p)) ∘ F_raw) =ᶠ[𝓝 (handleToEuc4 p)]
          ((chartAt Euc4 (Δ.disc.extMap (handleToEuc4 q_p)) ∘ Δ.disc.extMap) ∘ L_in) := by
        rw [hev.self_of_nhds]; exact hev.fun_comp (chartAt Euc4 _)
      rw [hev_ch.fderiv_eq]
      have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (Δ.disc.extMap (handleToEuc4 q_p))) (Δ.disc.extMap (handleToEuc4 q_p)) :=
        (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
      have hd1 : DifferentiableAt ℝ (chartAt Euc4 (Δ.disc.extMap (handleToEuc4 q_p)) ∘ Δ.disc.extMap)
          (L_in (handleToEuc4 p)) :=
        ((hch_at.comp (handleToEuc4 q_p) (Δ.disc.contMDiff_extMap (handleToEuc4 q_p))).mdifferentiableAt (by simp)).differentiableAt
      rw [fderiv_comp (handleToEuc4 p) (by rwa [hLp]) L_in.differentiableAt, hLp, L_in.fderiv]
      exact (Δ.bij_fderiv q_p).comp hLin_bij
    · push Not at hlt
      have hz_out : r_a < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4 ∧ H_col z ∈ V_box := by
        rcases hz with h1 | ⟨h1, h2⟩
        · have hv := h1.2
          have hH_eq : H_col z = H_lin z := by dsimp only [H_col]; rw [if_pos (by linarith only [h1.1, hra1_rb, hrb_rbmid])]
          refine ⟨by linarith only [hlt, hra_rmid], hv, ?_⟩
          rw [hH_eq]
          have hht0 : p1bStep3_p181_s01 r_a1 r_b ‖(euc4ToEuc2Prod z).1‖ = 0 :=
            p1bStep3_p181_s01_zero hra1_rb h1.1.le
          have ha0 : a_tr ‖(euc4ToEuc2Prod z).1‖ = ρ_fix / 4 := by simp [a_tr, hht0]
          have hc0 : c_tr ‖(euc4ToEuc2Prod z).1‖ = Real.sin α_fix := by simp [c_tr, hht0]
          refine ⟨by simp only [H_lin, LinearIsometryEquiv.norm_map]; rw [abs_of_nonpos (by linarith only [h1.1, hra1_rb, hrb_lt1])]; linarith only [hlt, hra_rmid, hra_eps, hεcol_pos], ?_⟩
          dsimp only [H_lin]; rw [ha0, hc0]
          refine lt_of_le_of_lt (p181_norm_toComplex_le _ _) ?_
          have hv0 : |(euc4ToEuc2Prod z).2 0| ≤ 5 / 4 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0).trans hv.le
          have hv1 : |(euc4ToEuc2Prod z).2 1| ≤ 5 / 4 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans hv.le
          have h1' : |(ρ_fix / 4) * (euc4ToEuc2Prod z).2 0| ≤ ε_col / 8 := by
            rw [abs_mul, abs_of_pos (by positivity)]; dsimp [ρ_fix]; nlinarith only [hsin_f_pos, hsin_f_le, hαf_eps, hv0]
          have h2' : |sgn * Real.sin α_fix + (-sgn) * (ρ_fix / 4) * (euc4ToEuc2Prod z).2 1| ≤ ε_col / 2 := by
            calc _ ≤ |sgn * Real.sin α_fix| + |(-sgn) * (ρ_fix / 4) * (euc4ToEuc2Prod z).2 1| := abs_add_le _ _
              _ ≤ Real.sin α_fix + (ρ_fix / 4) * (5 / 4) := by
                  rw [abs_mul, hsgn, one_mul, abs_of_pos hsin_f_pos, abs_mul, abs_mul, abs_neg, hsgn, one_mul,
                    abs_of_pos (by positivity : 0 < ρ_fix / 4)]; nlinarith only [hρf_pos, hv1]
              _ ≤ ε_col / 2 := by dsimp [ρ_fix]; linarith only [hsin_f_pos, hsin_f_le, hαf_eps]
          linarith
        · exact ⟨h1.1, h1.2, h2⟩
      have hev := hFraw_ev_out z hz_out.1 hz_out.2.1
      have hwV₀ := hball_V₀ (H_col z) hz_out.2.2.1 hz_out.2.2.2
      obtain ⟨hHcd, hHbij⟩ := hHcol_reg z hz_out.1 hz_out.2.1
      have hg_ld : LocalDiffeoAt g.chart (H_col z) := by
        rw [← hg_eq]; exact hg_dif.localDiffeoAt _ hwV₀.1.2.1
      obtain ⟨hgcd, hgbij⟩ := localDiffeoAt_euc_contDiffAt_and_bij_A9 hg_ld
      have hcomp_cd : ContDiffAt ℝ ∞ (g.chart ∘ H_col) z := hgcd.comp z hHcd
      have hcomp_bij : Function.Bijective (fderiv ℝ (g.chart ∘ H_col) z) := by
        rw [fderiv_comp z (hgcd.differentiableAt (by simp)) (hHcd.differentiableAt (by simp))]
        exact hgbij.comp hHbij
      obtain ⟨hFo_cd, hFo_bij⟩ := p1bStep3_contMDiff_comp_chart hWo hΦ_cd hΦ_bij hcomp_cd hcomp_bij hwV₀.1.2.2.1
      refine ⟨hFo_cd.congr_of_eventuallyEq hev, fun _ _ => ?_⟩
      have hev_ch : (chartAt Euc4 (F_raw z) ∘ F_raw) =ᶠ[𝓝 z] (chartAt Euc4 (F_out z) ∘ F_out) := by
        rw [hev.self_of_nhds]; exact hev.fun_comp (chartAt Euc4 _)
      rw [hev_ch.fderiv_eq]; exact hFo_bij
  -- Extend `F_raw` globally to `extM : Euc4 → M`:
  obtain ⟨extM, hext_cd, hext_ev, hfr_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hUdom_open hH_sub_U
      (fun z hz => (hFraw_reg z hz).1.contMDiffWithinAt)
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_raw (handleToEuc4 p)) ∘ F_raw) := by
      rw [hfr_eq p]
      exact (hext_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩).fun_comp (chartAt Euc4 _)
    rw [hev.fderiv_eq]
    exact (hFraw_reg _ (hH_sub_U ⟨p, mem_univ _, rfl⟩)).2 p rfl
  have hE_loc_inj : ∀ p : StandardHandle,
      ∃ V ∈ 𝓝 p, InjOn (fun q : StandardHandle => extM (handleToEuc4 q)) V := fun p => by
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (extM z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ extM) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hext_cd.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ extM) z₀)
      (LinearMap.ker_eq_bot.mpr (hE_bij p).1) (LinearMap.range_eq_top.mpr (hE_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ extM) (L : Euc4 →L[ℝ] Euc4) z₀ := hcd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ extM)
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  have hBdy_O1 : ∀ q : attachingRegion, H_pol (handleToEuc4 q.1) ∈ V₀ ∩ (Φ ∘ g.chart) ⁻¹' K_ext_oᶜ := fun q => by
    have hvsh_le : ‖v_sh q.1.2.1‖ ≤ 1 := (hvsh_norm_le q.1.2.1 (by linarith [mem_closedBall_zero_iff.mp q.1.2.2])).le
    have hu1 : ‖(euc4ToEuc2Prod (TW (Vsh4 (handleToEuc4 q.1)))).1‖ = 1 := by
      rw [hTW_norm]; simpa [Vsh4, handleToEuc4] using mem_sphere_zero_iff_norm.mp q.2
    have hbd := p1bStep3_polarCollarMap_handle_bounds hηc0 (by linarith) hρt0 (by rwa [abs_neg]) hρ_rad
      (u := (euc4ToEuc2Prod (TW (Vsh4 (handleToEuc4 q.1)))).1)
      (v := (euc4ToEuc2Prod (TW (Vsh4 (handleToEuc4 q.1)))).2)
      (by linarith) (by rw [hTW_snd]; simpa [Vsh4, handleToEuc4] using hvsh_le)
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
    have h1 : |‖(H_pol (handleToEuc4 q.1)).1‖ - 1| ≤ ρ_tor := hbd.2.2 hu1
    have h2 : ‖(H_pol (handleToEuc4 q.1)).2‖ ≤ 2 * ρ_tor := hbd.2.1
    have hrad1 : ‖(radialDirection (H_pol (handleToEuc4 q.1)).1).val‖ = 1 := unitSphere.unit _
    have hdist1 : dist (H_pol (handleToEuc4 q.1)).1 (radialDirection (H_pol (handleToEuc4 q.1)).1).val =
        |‖(H_pol (handleToEuc4 q.1)).1‖ - 1| := by
      rw [dist_eq_norm]
      have hsc := scale_radialDirection (H_pol (handleToEuc4 q.1)).1
      have hsub : (H_pol (handleToEuc4 q.1)).1 - (radialDirection (H_pol (handleToEuc4 q.1)).1).val =
          (‖(H_pol (handleToEuc4 q.1)).1‖ - 1) • (radialDirection (H_pol (handleToEuc4 q.1)).1).val := by
        rw [sub_smul, one_smul, hsc]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
    refine hε₁_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection (H_pol (handleToEuc4 q.1)).1).val, 0),
      attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, hdist1, dist_zero_right]
    exact max_lt (by linarith) (by linarith)
  let disc : CInfFramedDisc b_sub :=
    { framing := ⟨fun p => extM (handleToEuc4 p), hext_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun q => by
        change extM (handleToEuc4 q.1) = b_sub.map q
        rw [hfr_eq q.1, hb_eq q]
        have hq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        dsimp only [F_raw, F_out, H_col]
        rw [if_neg (by simpa [handleToEuc4, hq1] using not_lt.mpr hrmid_lt1.le),
          if_neg (by simpa [handleToEuc4, hq1] using not_lt.mpr (show r_b_mid ≤ 1 by linarith))]
        rfl
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
        change extM (handleToEuc4 p) ∈ K at hK
        rw [hfr_eq p] at hK
        by_cases hlt : ‖(p.1 : Euc2)‖ < r_mid
        · have h1 : F_raw (handleToEuc4 p) = F_in (handleToEuc4 p) := by
            dsimp only [F_raw]; rw [if_pos (by simpa [handleToEuc4] using hlt)]
          rw [h1] at hK
          let q_p : StandardHandle := (p.1, ⟨(1 / 4 : ℝ) • s_v_CLM p.2.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), hsv_norm]
            linarith only [mem_closedBall_zero_iff.mp p.2.2])⟩)
          exact Set.disjoint_left.mp Δ.disc.disjoint_K ⟨q_p, (Δ.disc.extMap_eq q_p).symm⟩ hK
        · push Not at hlt
          have h1 : F_raw (handleToEuc4 p) = F_out (handleToEuc4 p) := by
            dsimp only [F_raw]; rw [if_neg (by simpa [handleToEuc4] using not_lt.mpr hlt)]
          rw [h1] at hK
          have hhb := hHcol_handle p (by linarith)
          exact Set.disjoint_left.mp hW_K ⟨_, (hball_V₀ _ hhb.1 hhb.2.2.1).1.2.2.1, rfl⟩ hK
      locally_injective := hE_loc_inj
      extMap := extM
      contMDiff_extMap := hext_cd
      extMap_eq := fun _ => rfl }
  let CB : SmoothCap4D b_sub :=
    { disc := disc
      bij_fderiv := hE_bij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
        replace hEq := hEq.symm
        change extM (handleToEuc4 p) = b_sub.map q at hEq
        rw [hfr_eq p, hb_eq q] at hEq
        by_cases hlt : ‖(p.1 : Euc2)‖ < r_mid
        · have h1 : F_raw (handleToEuc4 p) = F_in (handleToEuc4 p) := by
            dsimp only [F_raw]; rw [if_pos (by simpa [handleToEuc4] using hlt)]
          rw [h1] at hEq
          let q_p : StandardHandle := (p.1, ⟨(1 / 4 : ℝ) • s_v_CLM p.2.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), hsv_norm]
            linarith only [mem_closedBall_zero_iff.mp p.2.2])⟩)
          have hmemK : F_in (handleToEuc4 p) ∈ K_ext_o := by
            change Δ.disc.extMap (handleToEuc4 q_p) ∈ K_ext_o
            rw [Δ.disc.extMap_eq q_p]; exact hΔ_Kext q_p hlt.le
          exact (hBdy_O1 q).2 (show Φ (g.chart (H_pol (handleToEuc4 q.1))) ∈ K_ext_o from hEq ▸ hmemK)
        · push Not at hlt
          have h1 : F_raw (handleToEuc4 p) = F_out (handleToEuc4 p) := by
            dsimp only [F_raw]; rw [if_neg (by simpa [handleToEuc4] using not_lt.mpr hlt)]
          rw [h1] at hEq
          have hhp := hHcol_handle p (by linarith)
          have hw_p := hball_V₀ _ hhp.1 hhp.2.2.1
          have hw_q := (hBdy_O1 q).1
          have hΦe := hΦ_inj hw_p.1.2.2.1 hw_q.1.2.2.1 hEq
          have hge := e_g.injOn hw_p.1.2.1 hw_q.1.2.1 (by rw [congrFun hg_eq, congrFun hg_eq]; exact hΦe)
          by_cases hprb : ‖(p.1 : Euc2)‖ < r_b_mid
          · have hpl : H_col (handleToEuc4 p) = H_lin (handleToEuc4 p) := by
              dsimp only [H_col]; rw [if_pos (by simpa [handleToEuc4] using hprb)]
            rw [hpl] at hge
            have hn_l : ‖(H_lin (handleToEuc4 p)).1‖ = ‖(p.1 : Euc2)‖ := by simp [H_lin, handleToEuc4]
            have hq1 : ‖(euc4ToEuc2Prod (TW (Vsh4 (handleToEuc4 q.1)))).1‖ = 1 := by
              rw [hTW_norm]; simpa [Vsh4, handleToEuc4] using mem_sphere_zero_iff_norm.mp q.2
            have hbd_q := p1bStep3_polarCollarMap_handle_bounds hηc0 (by linarith) hρt0 (by rwa [abs_neg]) hρ_rad
              (u := (euc4ToEuc2Prod (TW (Vsh4 (handleToEuc4 q.1)))).1)
              (v := (euc4ToEuc2Prod (TW (Vsh4 (handleToEuc4 q.1)))).2)
              (by linarith) (by rw [hTW_snd]; simpa [Vsh4, handleToEuc4] using
                (hvsh_norm_le q.1.2.1 (by linarith [mem_closedBall_zero_iff.mp q.1.2.2])).le)
            rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd_q
            have hq_norm_ge : 1 - ρ_tor ≤ ‖(H_pol (handleToEuc4 q.1)).1‖ := by
              have h1' := (abs_le.mp (hbd_q.2.2 hq1)).1; linarith
            have hn_eq : ‖(p.1 : Euc2)‖ = ‖(H_pol (handleToEuc4 q.1)).1‖ := by
              rw [← hn_l, congrArg (fun w : complexTwoSpace => ‖w.1‖) hge]
            have hrbmid_lt : r_b_mid < 1 - ρ_tor := by dsimp [r_b_mid]; linarith
            linarith
          · push Not at hprb
            have hpp : H_col (handleToEuc4 p) = H_pol (handleToEuc4 p) := by
              dsimp only [H_col]; rw [if_neg (by simpa [handleToEuc4] using not_lt.mpr hprb)]
            rw [hpp] at hge
            have hle_tv : ∀ x : StandardHandle,
                ‖(euc4ToEuc2Prod (TW (Vsh4 (handleToEuc4 x)))).1‖ ≤ 1 ∧
                |(euc4ToEuc2Prod (TW (Vsh4 (handleToEuc4 x)))).2 1| ≤ 3 / 2 := fun x =>
              ⟨by rw [hTW_norm]; simpa [Vsh4, handleToEuc4] using mem_closedBall_zero_iff.mp x.1.2,
               by rw [hTW_snd]; simp only [Vsh4, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
                  have h1' := hvsh_norm_le x.2.1 (lt_of_le_of_lt (mem_closedBall_zero_iff.mp x.2.2) (by norm_num))
                  exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v_sh x.2.1) 1).trans h1'.le).trans (by norm_num)⟩
            have h4 := isEmbedding_handleToEuc4.injective
              (hVsh4_inj (hTW_inj (hpol_inj (hle_tv p).2 (hle_tv q.1).2 hge)))
            have hlt1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
            rw [h4, mem_sphere_zero_iff_norm.mp q.2] at hlt1
            exact lt_irrefl 1 hlt1 }
  refine ⟨CB, fun p => ?_⟩
  dsimp only [CB, disc, ContinuousMap.coe_mk]
  rw [hfr_eq p]
  by_cases hlt : ‖(p.1 : Euc2)‖ < r_mid
  · left
    have h1 : F_raw (handleToEuc4 p) = F_in (handleToEuc4 p) := by
      dsimp only [F_raw]; rw [if_pos (by simpa [handleToEuc4] using hlt)]
    rw [h1]
    let q_p : StandardHandle := (p.1, ⟨(1 / 4 : ℝ) • s_v_CLM p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hsv_norm]
      linarith only [mem_closedBall_zero_iff.mp p.2.2])⟩)
    exact ⟨lt_trans hlt hrmid_lt1, by
      change Δ.disc.extMap (handleToEuc4 q_p) ∈ K_ext_o
      rw [Δ.disc.extMap_eq q_p]; exact hΔ_Kext q_p hlt.le⟩
  · push Not at hlt
    right
    have h1 : F_raw (handleToEuc4 p) = F_out (handleToEuc4 p) := by
      dsimp only [F_raw]; rw [if_neg (by simpa [handleToEuc4] using not_lt.mpr hlt)]
    rw [h1]
    have hhp := hHcol_handle p (by linarith)
    have hwV₀ := hball_V₀ _ hhp.1 hhp.2.2.1
    refine ⟨H_col (handleToEuc4 p), rfl, hwV₀.1.2.2, hhp.1, hhp.2.1, hhp.2.2.1, hhp.2.2.2.1, ?_,
      hhp.2.2.2.2.1, hhp.2.2.2.2.2⟩
    rintro (hZ | hH)
    · exact hwV₀.2 (Or.inl hZ)
    · exact hV₀_im_avoid_horiz _ hhp.1 hhp.2.1 hhp.2.2.1 hhp.2.2.2.1 hH

end ParallelGropePolarSub

/-! ## Section 2 — `P1BStep3P181CoreLiftSpec` & Stage-6 Mode-II Outer Detour Spec (`d = 0`) -/

section Stage6ModeIIDetour

/-- **Core-Avoiding Polar Lift Spec with Compact External Cap Carrier (`P1BStep3P181CoreLiftSpec`)**:
Unifies `P1BStep3PolarLiftSpec` (`LiftTowerToGrope4D`) and `FPlusPolarLiftCoreSpec` (`FPlus_01A`):
- `bodyCarrier G ⊆ Φ '' W` (body never leaves the OAI chart `Φ '' W`),
- `Disjoint G.carrier Z_avoid` (even at `β = 0`),
- `capsCarrier G` and `openCapsCarrier G` stay in `Φ '' K_body ∪ K_ext ∪ collar` (`K_ext ⊆ E_ext` compact),
- Every nonzero shift `(G.subGrope α ρ).1.carrier` (`0 < |α| ≤ gropeShiftBound d`, `0 < ρ ≤ |Real.sin α| / 4`)
  is 100% disjoint from `Φ '' T.support` (including ALL Stage-6 surfaces and arbitrarily twisted `.first` caps)! -/
def P1BStep3P181CoreLiftSpec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (d : ℕ) (T : Tower) (W U_box : Set complexTwoSpace)
    (Φ : complexTwoSpace → M) (Z_avoid E_ext : Set M) : Prop :=
  ∃ η_max : ℝ, 0 < η_max ∧ η_max ≤ 1 / 2 ∧
    ∀ {η : ℝ}, 0 < η → η < η_max →
      ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace) (K_ext : Set M),
        0 < ρ_max ∧
        IsCompact K_body ∧ K_body ⊆ U_box ∧
        IsCompact K_ext ∧ K_ext ⊆ E_ext ∧
        ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
          ∀ {b : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
            (_hTW_cd : ContDiff ℝ ∞ TW)
            (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
            (_hTW_inj : Function.Injective TW)
            (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
            (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
            (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
            {sgn : ℝ} (_hsgn : |sgn| = 1),
            (∀ p : attachingRegion,
              b.map p = Φ (T.attachingBoundary.chart
                (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
            ∃ G : SmoothModelGrope4D b d,
              SmoothModelGrope4D.bodyCarrier G ⊆ Φ '' W ∧
              Disjoint (SmoothModelGrope4D.carrier G) Z_avoid ∧
              (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.capsCarrier G,
                y ∈ Φ '' K_body ∪ K_ext ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.openCapsCarrier G,
                y ∈ Φ '' K_body ∪ K_ext ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ {α ρ : ℝ} (hα0 : 0 < |α|) (hα : |α| ≤ gropeShiftBound d)
                (hρs0 : 0 < ρ) (hρs : ρ ≤ |Real.sin α| / 4),
                have hρ32 : ρ ≤ 1 / 32 :=
                  fplus_rho_le_32 ((hα.trans (gropeShiftBound_le_200 d)).trans (by norm_num)) hρs
                Disjoint (G.subGrope hα hρs0 hρ32).1.carrier (Φ '' T.support))

set_option maxHeartbeats 2800000 in
/-- **Stage-6 Mode-II Outer Detour Spec (`p1bStep3_p181_stage6_outerDetour_coreSpec`, `d = 0`)**:
For ANY Stage-6 `r₆ : TowerStage .partiallyCapped` (empty OR nonempty `sites.sites`), `h₆` with
`(h₆ o).support ⊆ r₆.support`, closed `Z_avoid` avoiding `Φ '' r₆.support`, and height-2 gropes
`G_out o` attached to `r₆.outletCircle o` with open body rooms `V_out o`, produces a SINGLE
`U_box`-independent compact `E_ext ⊆ ⋃ o, (V_out o ∪ (G_out o).openCapsCarrier)` and
`P1BStep3P181CoreLiftSpec 0 (Tower.attach r₆ h₆) W U_box Φ (Z_avoid ∪ ⋃ o, grope2_horizSlice (G_out o)) E_ext`
for EVERY open `U_box ⊆ W` containing `r₆.interiorSupport` and disjoint from `r₆.surface.attachingBoundary.support`! -/
theorem p1bStep3_p181_stage6_outerDetour_coreSpec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    (hh₆_sub : ∀ o : r₆.Outlet, (h₆ o).support ⊆ r₆.support)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W) (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support)
    {Z_avoid : Set M} (hZ_cl : IsClosed Z_avoid)
    (hZ_disj_r6 : Disjoint Z_avoid (Φ '' r₆.support))
    {b_out : r₆.Outlet → FramedDiskBoundary M K}
    (G_out : ∀ o : r₆.Outlet, SmoothModelGrope4D (b_out o) 2)
    (hOut_collar : ∀ o : r₆.Outlet,
      ((G_out o).stage.baseMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (Φ ∘ (r₆.outletCircle o).chart))
    (V_out : r₆.Outlet → Set M)
    (hVout_open : ∀ o, IsOpen (V_out o))
    (hVout_K : ∀ o, Disjoint (V_out o) K)
    (hVout_Z : ∀ o, Disjoint (V_out o) Z_avoid)
    (hVout_r6 : ∀ o, Disjoint (V_out o) (Φ '' r₆.support))
    (hVout_body : ∀ o, SmoothModelGrope4D.bodyCarrier (G_out o) \ Set.range (b_out o).map ⊆ V_out o)
    (hOpenCaps_disj : ∀ o, Disjoint (SmoothModelGrope4D.openCapsCarrier (G_out o)) (Z_avoid ∪ Φ '' r₆.support))
    (hGout_pw : Pairwise fun o₁ o₂ : r₆.Outlet =>
      Disjoint (V_out o₁ ∪ SmoothModelGrope4D.carrier (G_out o₁))
        (V_out o₂ ∪ SmoothModelGrope4D.carrier (G_out o₂))) :
    let Z_full : Set M := Z_avoid ∪ ⋃ o : r₆.Outlet, p1bStep3_p181_grope2_horizSlice (G_out o)
    P1BStep3P181CoreLiftSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ Z_full
      (⋃ o : r₆.Outlet, (V_out o ∪ SmoothModelGrope4D.openCapsCarrier (G_out o))) := by
  classical
  intro Z_full
  have hT_supp_eq : (Tower.attach r₆ h₆).support = r₆.support :=
    Subset.antisymm (union_subset Subset.rfl (iUnion_subset hh₆_sub)) subset_union_left
  let _instO : Fintype r₆.Outlet := Fintype.ofFinite r₆.Outlet
  have hZfull_cl : IsClosed Z_full :=
    hZ_cl.union (isCompact_iUnion fun o => p1bStep3_p181_isCompact_grope2_horizSlice (G_out o)).isClosed
  have hOut_supp_sub : ∀ o : r₆.Outlet, (r₆.outletCircle o).support ⊆ r₆.surface.image := fun o =>
    (r₆.surface.outgoingBoundary_subset_interior o.1).trans sdiff_subset
  have hOut_supp_int : ∀ o : r₆.Outlet, (r₆.outletCircle o).support ⊆ r₆.interiorSupport := fun o =>
    (r₆.surface.outgoingBoundary_subset_interior o.1).trans (fun _ h => Or.inl h)
  -- Every `horizSlice (G_out o)` meets `Φ '' r₆.support` ONLY inside `Φ '' (r₆.outletCircle o).support`!
  have hHoriz_inter_r6 : ∀ o : r₆.Outlet, ∀ y ∈ p1bStep3_p181_grope2_horizSlice (G_out o),
      y ∈ Φ '' r₆.support → y ∈ Φ '' (r₆.outletCircle o).support := fun o y hyH hyR => by
    by_cases hyb : y ∈ Set.range (b_out o).map
    · obtain ⟨q, hq0, hqEq⟩ := p1bStep3_p181_grope2_horizSlice_inter_bdy_zero (G_out o) hyH hyb
      let z_c : ℂ := complexToEuc2CLE_A8.symm q.1.1.1
      have hzc_att : (z_c, (0 : ℂ)) ∈ attachingCircle :=
        attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_sphere_zero_iff_norm.mp q.2, rfl⟩
      have hcol := (hOut_collar o).self_of_nhdsSet hzc_att
      have h4 : complexTwoToEuc4CLE_A8 (z_c, 0) = handleToEuc4 q.1 := by
        rw [complexTwoToEuc4CLE_A8_apply, map_zero]
        change euc2ProdToEuc4 (complexToEuc2CLE_A8 (complexToEuc2CLE_A8.symm q.1.1.1), 0) = euc2ProdToEuc4 (q.1.1.1, q.1.2.1)
        rw [complexToEuc2CLE_A8.apply_symm_apply, hq0]
      change (G_out o).stage.baseMap (complexTwoToEuc4CLE_A8 (z_c, 0)) = Φ ((r₆.outletCircle o).chart (z_c, 0)) at hcol
      rw [h4, (G_out o).stage.agrees_b q, hqEq] at hcol
      exact ⟨(r₆.outletCircle o).chart (z_c, 0), ⟨(z_c, 0), hzc_att, rfl⟩, hcol.symm⟩
    · exfalso
      exact Set.disjoint_left.mp (hVout_r6 o)
        (hVout_body o ⟨p1bStep3_p181_grope2_horizSlice_subset_bodyCarrier (G_out o) hyH, hyb⟩) hyR
  -- Hence `Z_full` is 100% disjoint from `Φ '' r₆.surface.attachingBoundary.support`!
  have hZfull_disj_bdy : Disjoint Z_full (Φ '' r₆.surface.attachingBoundary.support) := by
    rw [Set.disjoint_left]; intro y hyZ hyB
    have hyR : y ∈ Φ '' r₆.support :=
      image_mono (r₆.surface.attachingBoundary_subset_image.trans subset_union_left) hyB
    rcases hyZ with hZa | hyH
    · exact Set.disjoint_left.mp hZ_disj_r6 hZa hyR
    · rcases mem_iUnion.mp hyH with ⟨o, ho⟩
      have hyO := hHoriz_inter_r6 o y ho hyR
      rcases hyO with ⟨x₁, hx₁, hx₁Eq⟩
      rcases hyB with ⟨x₂, hx₂, hx₂Eq⟩
      have hxEq := hΦ_inj (hr₆_W (subset_union_left (hOut_supp_sub o hx₁)))
        (hr₆_W (subset_union_left (r₆.surface.attachingBoundary_subset_image hx₂))) (hx₁Eq.trans hx₂Eq.symm)
      exact (r₆.surface.outgoingBoundary_subset_interior o.1 (hxEq ▸ hx₁)).2 hx₂
  -- Also `Z_full` meets `Φ '' r₆.surface.image` ONLY inside `⋃ o, Φ '' (r₆.outletCircle o).support`,
  -- AND EVERY point of `Z_full` near `r₆.surface.image` has `w.im = 0` in `e_r`!
  obtain ⟨e_r, U_surf, ρ_tube, V_supp, _, _, he_eq, hU_open, hU_sub, hρtube_pos, htube_sub,
    hVsupp_open, hSurf_Vsupp, hVsupp_half, hVsupp_im0⟩ :=
    p1bStep3_p181_stage6_realNormal_nbhd_full r₆ hWo hr₆_W
  -- Separate `r₆.surface.attachingBoundary.support` from `Φ ⁻¹' Z_full` and from all `.first` caps `r₆.cap p`:
  let g_att := r₆.surface.attachingBoundary
  obtain ⟨e_g, hg_src, _, hg_eq⟩ := g_att.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  have hCaps_cl : IsClosed (⋃ p ∈ r₆.surface.sites.sites, (r₆.cap p).image) := by
    let _instS : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
    have hEq : (⋃ p ∈ r₆.surface.sites.sites, (r₆.cap p).image) =
        ⋃ p : r₆.surface.sites.sites, (r₆.cap p.1).image := by ext x; simp
    rw [hEq]
    exact (isCompact_iUnion fun p : r₆.surface.sites.sites => (r₆.cap p.1).isCompact_image).isClosed
  have hCaps_disj_bdy : Disjoint (⋃ p ∈ r₆.surface.sites.sites, (r₆.cap p).image) g_att.support := by
    rw [Set.disjoint_left]; intro x hx hxB
    rcases mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
    by_cases hx_int : x ∈ (r₆.cap p).interiorImage
    · exact Set.disjoint_left.mp (r₆.disjointFromSurface rfl p hp)
        (r₆.surface.attachingBoundary_subset_image hxB) hx_int
    · have hx_cb : x ∈ (r₆.cap p).attachingBoundary.support := by
        by_contra hnb; exact hx_int ⟨hxp, hnb⟩
      have hgerm : SameBoundaryGerm (r₆.cap p).attachingBoundary.chart
          (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).chart := r₆.boundaryMatches rfl ⟨p, hp⟩
      rw [hgerm.framedCircle_image_eq] at hx_cb
      exact (r₆.surface.outgoingBoundary_subset_interior (⟨p, hp⟩, .first) hx_cb).2 hxB
  have hVg_open : IsOpen ((e_g.source ∩ g_att.chart ⁻¹' (W ∩ (⋃ p ∈ r₆.surface.sites.sites, (r₆.cap p).image)ᶜ)) ∩
      (Φ ∘ g_att.chart) ⁻¹' Z_fullᶜ) := by
    have h1 : IsOpen (e_g.source ∩ g_att.chart ⁻¹' (W ∩ (⋃ p ∈ r₆.surface.sites.sites, (r₆.cap p).image)ᶜ)) :=
      (hg_eq ▸ e_g.continuousOn).isOpen_inter_preimage e_g.open_source (hWo.inter hCaps_cl.isOpen_compl)
    have hcont : ContinuousOn (Φ ∘ g_att.chart)
        (e_g.source ∩ g_att.chart ⁻¹' (W ∩ (⋃ p ∈ r₆.surface.sites.sites, (r₆.cap p).image)ᶜ)) :=
      hΦ_cd.continuousOn.comp ((hg_eq ▸ e_g.continuousOn).mono inter_subset_left) (fun _ h => h.2.1)
    exact hcont.isOpen_inter_preimage h1 hZfull_cl.isOpen_compl
  have hVg_sub : attachingCircle ⊆
      (e_g.source ∩ g_att.chart ⁻¹' (W ∩ (⋃ p ∈ r₆.surface.sites.sites, (r₆.cap p).image)ᶜ)) ∩
      (Φ ∘ g_att.chart) ⁻¹' Z_fullᶜ := fun w hw =>
    ⟨⟨hg_src hw, hr₆_W (subset_union_left (r₆.surface.attachingBoundary_subset_image ⟨w, hw, rfl⟩)),
      Set.disjoint_right.mp hCaps_disj_bdy ⟨w, hw, rfl⟩⟩,
     Set.disjoint_right.mp hZfull_disj_bdy ⟨g_att.chart w, ⟨w, hw, rfl⟩, rfl⟩⟩
  obtain ⟨ε_bdy, hεbdy_pos, hεbdy_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVg_open hVg_sub
  -- Split into genus `0` (`sites = ∅`) vs genus `≥ 1` (`sites.Nonempty`):
  by_cases hne : r₆.surface.sites.sites.Nonempty
  · -- Nonempty sites: Mode-II contraction along `.second` using `G_out o`!
    obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r₆.surface.sites
    obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
    obtain ⟨ρ_w, hρw_pos, hρw_mem⟩ := p1bStep3_polarCollar_mem_open_of_support_sub hWo
      (r₆.surface.attachingBoundary_subset_image.trans (subset_union_left.trans hr₆_W))
    refine ⟨min η₀ (2 * ε_bdy), lt_min hη₀_pos (by positivity), (min_le_left _ _).trans hη₀_half.le,
      fun {η} hη0 hη_lt => ?_⟩
    have hη_η0 : η < η₀ := lt_of_lt_of_le hη_lt (min_le_left _ _)
    have hη1 : η < 1 / 2 := lt_trans hη_η0 hη₀_half
    have hη_ebdy : η < 2 * ε_bdy := lt_of_lt_of_le hη_lt (min_le_right _ _)
    have hη_sites : ∀ p ∈ r₆.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
      fun p hp => by linarith [hη₀_sites p hp]
    -- Compactly contained `O_v ⊆ U_box` covering inner core of `r₆.surface` (including ALL `r₆.outletCircle o`!):
    obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
      p1bStep3_oai_surface_innerCore_compact r₆.surface hη0 hη1 hη_sites
    let K_s0 : Set complexTwoSpace := r₆.surface.chart '' ((r₆.surface.sites.planeInclusion ''
          (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
          ({(0 : ℂ)} : Set ℂ))
    have hKs0_cpt : IsCompact K_s0 :=
      (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
        (r₆.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
    have hKs0_sub_U : K_s0 ⊆ U_box := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact hUbox_sub (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩, Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)
    have hOut_sub_Ks0 : ∀ o : r₆.Outlet, (r₆.outletCircle o).support ⊆ K_s0 := fun o => by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨hw1, hw2⟩ := attachingCircle_iff.mp hw
      rw [TowerStage.outletCircle, r₆.surface.outgoingBoundary_eq, r₆.freeFactorUntwisted o.1 o.2]
      simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]
      let θw : unitCircle := ⟨w.1, mem_sphere_zero_iff_norm.mpr hw1⟩
      have hrad : radialDirection w.1 = θw := by
        apply Subtype.ext; have hsc := scale_radialDirection w.1; rw [hw1, one_smul] at hsc; exact hsc
      refine ⟨(r₆.surface.sites.torusInclusion o.1.1 (o.1.2.coordinateCircle θw), 0),
        ⟨Or.inr (mem_iUnion₂.mpr ⟨o.1.1.1, o.1.1.2, o.1.2.coordinateCircle θw,
          axes_subset_puncturedTorus (coordinateCircle_axes o.1.2 θw), rfl⟩), rfl⟩, ?_⟩
      congr 1; apply Prod.ext
      · simp [TorusFactor.outletCoordinates, TorusFactor.coordinateCircle, hrad, hw2]
      · simp only [TorusFactor.outletCoordinates, hw1, sub_self, hw2, Complex.zero_im, Prod.map_apply, id_eq]
        cases o.1.2 <;> simp only [TorusFactor.signedDistance, neg_zero, toComplex] <;>
          exact (show Complex.equivRealProdCLM.symm (0 : ℝ × ℝ) = 0 from map_zero _).symm
    obtain ⟨O_v, hOv_o, hKs0_Ov, hOv_cl_cpt, hOv_cl_sub⟩ :=
      p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_sub_U
    have hOv_W : O_v ⊆ W := subset_closure.trans (hOv_cl_sub.trans hUbox_W)
    have hVOv_open : IsOpen (e_g.source ∩ g_att.chart ⁻¹' (W ∩ (closure O_v)ᶜ)) :=
      (hg_eq ▸ e_g.continuousOn).isOpen_inter_preimage e_g.open_source
        (hWo.inter isClosed_closure.isOpen_compl)
    have hVOv_sub : attachingCircle ⊆ e_g.source ∩ g_att.chart ⁻¹' (W ∩ (closure O_v)ᶜ) := fun w hw =>
      ⟨hg_src hw, hr₆_W (subset_union_left (r₆.surface.attachingBoundary_subset_image ⟨w, hw, rfl⟩)),
       fun hcl => Set.disjoint_left.mp hUbox_disj_bdy (hOv_cl_sub hcl) ⟨w, hw, rfl⟩⟩
    obtain ⟨ε_Ov, hεOv_pos, hεOv_thick⟩ :=
      isCompact_attachingCircle.exists_thickening_subset_open hVOv_open hVOv_sub
    obtain ⟨ρ_V, hρV_pos, hρV_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (subset_union_left.trans hr₆_W)
        hKs_cpt hKs_sub (hOv_o.inter hVsupp_open) fun x hx => ⟨hKs0_Ov hx, hSurf_Vsupp (by
          rcases hx with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0; exact ⟨s, hKs_sub hs, rfl⟩)⟩
    obtain ⟨ρ_supp, hρsupp_pos, hρsupp_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (subset_union_left.trans hr₆_W)
        r₆.surface.sites.isCompact_surface Subset.rfl hVsupp_open (by
          rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0; exact hSurf_Vsupp ⟨s, hs, rfl⟩)
    -- Fixed shift constants `α₀ = 1/400`, `ρ₀ = Real.sin α₀ / 16`:
    let α₀ : ℝ := 1 / 400
    have hα₀0 : 0 < α₀ := by norm_num
    have hα₀200 : α₀ ≤ 1 / 200 := by norm_num
    have hsin_α₀_pos : 0 < Real.sin α₀ :=
      Real.sin_pos_of_pos_of_lt_pi hα₀0 (lt_of_le_of_lt hα₀200 (by linarith only [Real.two_le_pi]))
    let ρ₀ : ℝ := Real.sin α₀ / 16
    have hρ₀0 : 0 < ρ₀ := by positivity
    have hρ₀_sin : ρ₀ ≤ Real.sin α₀ / 8 := by dsimp only [ρ₀]; linarith only [hsin_α₀_pos]
    have hρ₀_le : ρ₀ ≤ α₀ / 16 := div_le_div_of_nonneg_right (Real.sin_le hα₀0.le) (by norm_num)
    -- Build parallel sub-grope polar-sub adapters for EVERY `o : r₆.Outlet`!
    let ε_dom : ℝ := min (δ_pt / 4) (ρ_tube / 8)
    have hεdom0 : 0 < ε_dom := lt_min (by positivity) (by positivity)
    have hPar_ex : ∀ o : r₆.Outlet,
        ∃ (K_o : Set M) (ε_o η_max_o : ℝ),
          IsCompact K_o ∧
          K_o ⊆ V_out o ∪ SmoothModelGrope4D.openCapsCarrier (G_out o) ∧
          Disjoint K_o (Z_full ∪ Φ '' r₆.support) ∧
          0 < ε_o ∧ ε_o ≤ ε_dom ∧ 0 < η_max_o ∧ η_max_o ≤ 1 / 2 ∧
          ∀ {η_c : ℝ}, 0 < η_c → η_c < η_max_o →
            ∃ ρ_o : ℝ, 0 < ρ_o ∧
              ∀ (ρ_tor : ℝ), 0 < ρ_tor → ρ_tor < ρ_o →
                ∀ {b_sub : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
                  (_hTW_cd : ContDiff ℝ ∞ TW)
                  (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
                  (_hTW_inj : Function.Injective TW)
                  (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
                  (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
                  (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η_c / 2 → TW z = z)
                  {sgn : ℝ} (_hsgn : |sgn| = 1),
                  let v_sh : Euc2 → Euc2 := fun v => WithLp.toLp 2 ![ρ₀ * v 0, -8 * α₀ + ρ₀ * v 1]
                  (∀ p : attachingRegion,
                    b_sub.map p = Φ ((r₆.outletCircle o).chart (p1bStep3_polarCollarMap η_c ρ_tor (-sgn)
                      (TW (euc2ProdToEuc4 (p.1.1.1, v_sh p.1.2.1)))))) →
                  ∃ CB : SmoothCap4D b_sub,
                    ∀ p : StandardHandle,
                      (‖(p.1 : Euc2)‖ < 1 ∧ CB.disc.framing p ∈ K_o) ∨
                      ∃ w : complexTwoSpace,
                        CB.disc.framing p = Φ ((r₆.outletCircle o).chart w) ∧
                        (r₆.outletCircle o).chart w ∈ W ∩ (O_v ∩ V_supp) ∧
                        |‖w.1‖ - 1| < 2 * ε_o ∧ ‖w.1‖ ≤ 1 ∧ ‖w.2‖ < 2 * ε_o ∧
                        w.2.im ≠ 0 ∧
                        Φ ((r₆.outletCircle o).chart w) ∉ Z_full ∧
                        (‖(p.1 : Euc2)‖ ≤ 1 - η_c / 8 → ‖w.1‖ ≤ 1 - η_c / 8) ∧
                        (1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
                          w = p1bStep3_polarCollarMap η_c ρ_tor (-sgn)
                            (TW (euc2ProdToEuc4 (p.1.1, v_sh p.2.1)))) := fun o => by
      let Z_other : Set M := Z_avoid ∪ ⋃ o' : {o' : r₆.Outlet // o' ≠ o}, p1bStep3_p181_grope2_horizSlice (G_out o'.1)
      have hZoth_cl : IsClosed Z_other :=
        hZ_cl.union (isCompact_iUnion fun o' : {o' : r₆.Outlet // o' ≠ o} =>
          p1bStep3_p181_isCompact_grope2_horizSlice (G_out o'.1)).isClosed
      have hZoth_disj_g : Disjoint Z_other (Φ '' (r₆.outletCircle o).support) := by
        refine Disjoint.union_left (hZ_disj_r6.mono_right (image_mono ((hOut_supp_sub o).trans subset_union_left)))
          (disjoint_iUnion_left.mpr fun ⟨o', hne'⟩ => ?_)
        rw [Set.disjoint_left]; intro y hyH hyG
        have hyO' := hHoriz_inter_r6 o' y hyH (image_mono ((hOut_supp_sub o).trans subset_union_left) hyG)
        have hSub1 : p1bStep3_p181_grope2_horizSlice (G_out o') ⊆ V_out o' ∪ SmoothModelGrope4D.carrier (G_out o') :=
          (p1bStep3_p181_grope2_horizSlice_subset_bodyCarrier (G_out o')).trans
            (subset_union_left.trans subset_union_right)
        have hSub2 : Φ '' (r₆.outletCircle o).support ⊆ V_out o ∪ SmoothModelGrope4D.carrier (G_out o) := by
          rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          obtain ⟨hw1, hw2⟩ := attachingCircle_iff.mp hw
          let u : ClosedD2 := ⟨complexToEuc2CLE_A8 w.1,
            mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm]; exact hw1.le)⟩
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_sphere_zero_iff_norm.mpr (by simp [u, complexToEuc2CLE_A8_norm, hw1])⟩
          have h4 : complexTwoToEuc4CLE_A8 w = handleToEuc4 q.1 := by
            rw [complexTwoToEuc4CLE_A8_apply, hw2, map_zero]; rfl
          have hcol := (hOut_collar o).self_of_nhdsSet hw
          change (G_out o).stage.baseMap (complexTwoToEuc4CLE_A8 w) = Φ ((r₆.outletCircle o).chart w) at hcol
          rw [h4, (G_out o).stage.agrees_b q] at hcol
          exact Or.inr (Or.inl (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_out o) ⟨q, hcol⟩))
        exact Set.disjoint_left.mp (hGout_pw hne') (hSub1 hyH) (hSub2 hyG)
      have hVout_Zoth : Disjoint (V_out o) Z_other :=
        Disjoint.union_right (hVout_Z o) (disjoint_iUnion_right.mpr fun ⟨o', hne'⟩ =>
          (hGout_pw hne'.symm).mono subset_union_left
            ((p1bStep3_p181_grope2_horizSlice_subset_bodyCarrier (G_out o')).trans
              (subset_union_left.trans subset_union_right)))
      have hOpenCaps_Zoth : Disjoint (SmoothModelGrope4D.openCapsCarrier (G_out o))
          (Z_other ∪ Φ '' (r₆.outletCircle o).support) := by
        refine Disjoint.union_right (Disjoint.union_right
          ((hOpenCaps_disj o).mono_right subset_union_left)
          (disjoint_iUnion_right.mpr fun ⟨o', hne'⟩ =>
            (hGout_pw hne'.symm).mono
              ((p181_openCapsCarrier_subset_capsCarrier (G_out o)).trans
                (subset_union_right.trans subset_union_right))
              ((p1bStep3_p181_grope2_horizSlice_subset_bodyCarrier (G_out o')).trans
                (subset_union_left.trans subset_union_right))))
          ((hOpenCaps_disj o).mono_right (subset_union_right.trans' (image_mono ((hOut_supp_sub o).trans subset_union_left))))
      obtain ⟨K_o, ε_o, η_max_o, hKo_cpt, hKo_sub, hKo_disj, hεo_pos, hεo_dom, hηmo_pos, hηmo_half, hBuild⟩ :=
        p1bStep3_p181_grope2_parallelCap_to_polarSub (r₆.outletCircle o) hWo hΦ_cd hΦ_bij hΦ_inj
          ((hOut_supp_sub o).trans (subset_union_left.trans hr₆_W)) hW_K
          (hOv_o.inter hVsupp_open) (fun x hx => ⟨hKs0_Ov (hOut_sub_Ks0 o hx), hSurf_Vsupp (hOut_supp_sub o hx)⟩)
          hZoth_cl hZoth_disj_g (G_out o) (hOut_collar o) (hVout_open o) (hVout_K o)
          hVout_Zoth ((hVout_r6 o).mono_right (image_mono ((hOut_supp_sub o).trans subset_union_left)))
          (hVout_body o) hOpenCaps_Zoth hεdom0 hα₀0 hα₀200 hρ₀0 hρ₀_le
      have hZfull_eq : Z_full = Z_other ∪ p1bStep3_p181_grope2_horizSlice (G_out o) := by
        ext y; constructor
        · rintro (hZ | hyH)
          · exact Or.inl (Or.inl hZ)
          · rcases mem_iUnion.mp hyH with ⟨o', ho'⟩
            by_cases heq : o' = o
            · subst heq; exact Or.inr ho'
            · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨o', heq⟩, ho'⟩))
        · rintro ((hZ | hyH) | ho)
          · exact Or.inl hZ
          · rcases mem_iUnion.mp hyH with ⟨⟨o', _⟩, ho'⟩; exact Or.inr (mem_iUnion.mpr ⟨o', ho'⟩)
          · exact Or.inr (mem_iUnion.mpr ⟨o, ho⟩)
      have hKo_disj_full : Disjoint K_o (Z_full ∪ Φ '' r₆.support) := by
        rw [hZfull_eq]
        refine Disjoint.union_right
          (Disjoint.union_right (hKo_disj.mono_right (subset_union_left.trans subset_union_left))
            (hKo_disj.mono_right subset_union_right)) ?_
        exact (Disjoint.union_left (hVout_r6 o) ((hOpenCaps_disj o).mono_right subset_union_right)).mono_left hKo_sub
      refine ⟨K_o, ε_o, η_max_o, hKo_cpt, hKo_sub, hKo_disj_full, hεo_pos, hεo_dom, hηmo_pos, hηmo_half,
        fun {η_c} hηc0 hηc_lt => ?_⟩
      obtain ⟨ρ_o, hρo_pos, hCB⟩ := hBuild hηc0 hηc_lt
      refine ⟨ρ_o, hρo_pos, fun ρ_tor hρt0 hρt_lt {b_sub TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
      obtain ⟨CB, hCB_prop⟩ := hCB ρ_tor hρt0 hρt_lt hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
      refine ⟨CB, fun p => ?_⟩
      rcases hCB_prop p with hK | ⟨w, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9⟩
      · exact Or.inl hK
      · refine Or.inr ⟨w, hw1, hw2, hw3, hw4, hw5, hw6, ?_, hw8, hw9⟩
        rw [hZfull_eq]; exact hw7
    choose K_o ε_o η_max_o hKo_cpt hKo_sub hKo_disj hεo_pos hεo_dom hηmo_pos _ hPar using hPar_ex
    -- Separate `K_ext := ⋃ o, K_o o` from `r₆.surface.image`:
    let K_ext : Set M := ⋃ o : r₆.Outlet, K_o o
    have hKext_cpt : IsCompact K_ext := isCompact_iUnion hKo_cpt
    have hKext_sub : K_ext ⊆ ⋃ o : r₆.Outlet, (V_out o ∪ SmoothModelGrope4D.openCapsCarrier (G_out o)) :=
      iUnion_mono hKo_sub
    have hKext_disj_surf : Disjoint K_ext (Φ '' r₆.surface.image) :=
      disjoint_iUnion_left.mpr fun o => (hKo_disj o).mono_right (subset_union_right.trans' (image_mono subset_union_left))
    have hO_Kext_o : IsOpen (W ∩ Φ ⁻¹' K_extᶜ) :=
      hΦ_cd.continuousOn.isOpen_inter_preimage hWo hKext_cpt.isClosed.isOpen_compl
    have hO_Kext_sub : r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W ∩ Φ ⁻¹' K_extᶜ := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
      exact ⟨hr₆_W (subset_union_left ⟨s, hs, rfl⟩), Set.disjoint_right.mp hKext_disj_surf ⟨_, ⟨s, hs, rfl⟩, rfl⟩⟩
    obtain ⟨ρ_sep, hρsep_pos, hρsep_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (subset_union_left.trans hr₆_W)
        r₆.surface.sites.isCompact_surface Subset.rfl hO_Kext_o hO_Kext_sub
    -- Separate `Z_full` from `r₆.surface` off `⋃ o, Φ '' (r₆.outletCircle o).support` and near `o` inside `V_col`:
    -- Even better: show `Z_full ∩ (Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall 0 (2 * ρ_z))))`
    -- has `w.im = 0` in `e_r`!
    have hZfull_real_ex : ∃ ρ_z : ℝ, 0 < ρ_z ∧ 2 * ρ_z < ρ_tube ∧
        ∀ (s : r₆.surface.sites.ambientSurface) (w : ℂ),
          s ∈ r₆.surface.sites.surface → ‖w‖ ≤ 2 * ρ_z → w.im ≠ 0 →
          Φ (r₆.surface.chart (s, w)) ∉ Z_full := by
      -- For each `o`, near `(r₆.outletCircle o).support`, `hOut_collar o` gives a collar neighborhood `V_o`
      -- where `horizSlice (G_out o)` has `w.im = 0` in `e_r`!
      have hPer_o : ∀ o : r₆.Outlet, ∃ ρ_ho : ℝ, 0 < ρ_ho ∧ 2 * ρ_ho < ρ_tube ∧
          ∀ (s : r₆.surface.sites.ambientSurface) (w : ℂ),
            s ∈ r₆.surface.sites.surface → ‖w‖ ≤ 2 * ρ_ho → w.im ≠ 0 →
            Φ (r₆.surface.chart (s, w)) ∉ p1bStep3_p181_grope2_horizSlice (G_out o) := fun o => by
        let g := r₆.outletCircle o
        obtain ⟨e_go, hgo_src, _, hgo_eq⟩ := g.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
        obtain ⟨Vc, hVc_nhd, hVc_eq⟩ := Filter.eventually_iff_exists_mem.mp (hOut_collar o)
        obtain ⟨Vc', hVc'_o, hVc'_sub, hVc'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVc_nhd
        have hOutChart : g.chart = r₆.surface.chart ∘ r₆.surface.sites.outletChart o.1.1.1 o.1.2 1 := by
          dsimp only [g]; rw [TowerStage.outletCircle, r₆.surface.outgoingBoundary_eq, r₆.freeFactorUntwisted o.1 o.2]
        let K_far_o : Set M :=
          (⋃ j : Fin (G_out o).stage.toThickened.genus, (G_out o).stage.torusMap j '' modelPuncturedTorus4D) ∪
          (⋃ j : Fin (G_out o).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier ((G_out o).childA j)) ∪
          (⋃ j : Fin (G_out o).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier ((G_out o).childB j))
        have hKfo_cpt : IsCompact K_far_o := by
          have hT := isCompact_iUnion fun j : Fin (G_out o).stage.toThickened.genus =>
            p181_isCompact_modelPuncturedTorus4D.image_of_continuousOn
              (((G_out o).stage.contMDiffOn_torusMap j).continuousOn.mono ((G_out o).stage.torus_subset_dom j))
          have hA := isCompact_iUnion fun j : Fin (G_out o).stage.toThickened.genus =>
            SmoothModelGrope4D.isCompact_bodyCarrier ((G_out o).childA j)
          have hB := isCompact_iUnion fun j : Fin (G_out o).stage.toThickened.genus =>
            SmoothModelGrope4D.isCompact_bodyCarrier ((G_out o).childB j)
          exact (hT.union hA).union hB
        have hKfo_disj_r6 : Disjoint K_far_o (Φ '' r₆.support) := by
          rw [Set.disjoint_left]; intro y hyF hyR
          have hyB : y ∈ SmoothModelGrope4D.bodyCarrier (G_out o) := by
            rcases hyF with (hT | hA) | hB
            · rcases mem_iUnion.mp hT with ⟨j, hj⟩
              exact Or.inl (Or.inl (by rw [(G_out o).stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)))
            · exact Or.inl (Or.inr hA)
            · exact Or.inr hB
          have hynb : y ∉ Set.range (b_out o).map := by
            intro hb
            rcases hyF with (hT | hA) | hB
            · rcases mem_iUnion.mp hT with ⟨j, hj⟩
              exact Set.disjoint_left.mp ((G_out o).stage.torus_disjoint_bdry j) hj hb
            · rcases mem_iUnion.mp hA with ⟨j, hj⟩
              have h1 : y ∈ Set.range ((G_out o).stage.toThickened.basisA j).map :=
                (G_out o).childA_inter_stage j ▸ ⟨hj, (G_out o).stage.toThickened.bdry_subset hb⟩
              exact Set.disjoint_left.mp ((G_out o).stage.torus_disjoint_bdry j)
                ((G_out o).stage.basisA_subset_bdry j h1).1 hb
            · rcases mem_iUnion.mp hB with ⟨j, hj⟩
              have h1 : y ∈ Set.range ((G_out o).stage.toThickened.basisB j).map :=
                (G_out o).childB_inter_stage j ▸ ⟨hj, (G_out o).stage.toThickened.bdry_subset hb⟩
              exact Set.disjoint_left.mp ((G_out o).stage.torus_disjoint_bdry j)
                ((G_out o).stage.basisB_subset_bdry j h1).1 hb
          exact Set.disjoint_left.mp (hVout_r6 o) (hVout_body o ⟨hyB, hynb⟩) hyR
        -- Base inner part `{‖u‖ ≤ 1 - δ_o}` of `horizSlice (G_out o)` is ALSO compact and disjoint from `Φ '' r₆.support`!
        let Vc_int : Set complexTwoSpace := Vc' ∩ (e_go.source ∩ g.chart ⁻¹' W)
        have hVci_o : IsOpen Vc_int :=
          hVc'_o.inter ((hgo_eq ▸ e_go.continuousOn).isOpen_inter_preimage e_go.open_source hWo)
        have hVci_sub : attachingCircle ⊆ Vc_int := fun w hw =>
          ⟨hVc'_sub hw, hgo_src hw, hr₆_W (subset_union_left (hOut_supp_sub o ⟨w, hw, rfl⟩))⟩
        obtain ⟨δ_o, hδo_pos, hδo_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVci_o hVci_sub
        let δ' : ℝ := min (δ_o / 4) (min (1 / 8) (min (δ_pt / 4) (ρ_tube / 8)))
        have hδ'_pos : 0 < δ' := lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
        let K_in_base : Set M := (G_out o).stage.baseMap '' (handleToEuc4 '' {p : StandardHandle |
            p ∈ puncturedDiscBase (G_out o).stage.toThickened.genus (G_out o).stage.genus_pos ∧
            (p.2 : Euc2) 1 = 0 ∧ (3 / 4 < ‖(p.1 : Euc2)‖ → (p.2 : Euc2) 0 = 0) ∧
            ‖(p.1 : Euc2)‖ ≤ 1 - δ'})
        have hKib_cpt : IsCompact K_in_base := by
          have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
          have hcl1 : IsClosed (puncturedDiscBase (G_out o).stage.toThickened.genus (G_out o).stage.genus_pos) :=
            isClosed_puncturedDiscBase (G_out o).stage.toThickened.genus (G_out o).stage.genus_pos
          have hcl2 : IsClosed {p : StandardHandle | (p.2 : Euc2) 1 = 0} :=
            isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
              (continuous_subtype_val.comp continuous_snd)) continuous_const
          have hcl3 : IsClosed {p : StandardHandle | 3 / 4 < ‖(p.1 : Euc2)‖ → (p.2 : Euc2) 0 = 0} := by
            have hEq : {p : StandardHandle | 3 / 4 < ‖(p.1 : Euc2)‖ → (p.2 : Euc2) 0 = 0} =
                ({p : StandardHandle | 3 / 4 < ‖(p.1 : Euc2)‖} ∩ {p : StandardHandle | (p.2 : Euc2) 0 ≠ 0})ᶜ := by
              ext p; simp only [mem_compl_iff, mem_inter_iff, mem_ofPred_eq, not_and, not_not]
            rw [hEq]
            exact ((isOpen_lt continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).inter
              (isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
                (continuous_subtype_val.comp continuous_snd)))).isClosed_compl
          have hcl4 : IsClosed {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ'} :=
            isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
          exact ((hcl1.inter (hcl2.inter (hcl3.inter hcl4))).isCompact.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
            ((G_out o).stage.contMDiffOn_baseMap.continuousOn.mono fun _ ⟨p, hp, hEq⟩ =>
              (G_out o).stage.base_subset_dom ⟨p, hp.1, hEq⟩)
        have hKib_disj_r6 : Disjoint K_in_base (Φ '' r₆.support) := by
          rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, ⟨hp_pb, _, _, hp_le⟩, rfl⟩, rfl⟩ hyR
          have hynb : (G_out o).stage.baseMap (handleToEuc4 p) ∉ Set.range (b_out o).map := by
            rintro ⟨q, hEq⟩
            have hq_pb := p1bStep3_p181_norm_ge_half_in_puncturedDiscBase (G_out o).stage.genus_pos
              (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
            have hpq := isEmbedding_handleToEuc4.injective
              ((G_out o).stage.injOn_base ⟨p, hp_pb, rfl⟩ ⟨q.1, hq_pb, rfl⟩ (hEq.symm.trans ((G_out o).stage.agrees_b q).symm))
            rw [hpq, mem_sphere_zero_iff_norm.mp q.2] at hp_le; linarith
          exact Set.disjoint_left.mp (hVout_r6 o)
            (hVout_body o ⟨Or.inl (Or.inl (by rw [(G_out o).stage.thickening_eq]; exact Or.inl ⟨_, ⟨p, hp_pb, rfl⟩, rfl⟩)), hynb⟩) hyR
        have hO_cl : IsOpen (W ∩ Φ ⁻¹' (K_far_o ∪ K_in_base)ᶜ) :=
          hΦ_cd.continuousOn.isOpen_inter_preimage hWo (hKfo_cpt.union hKib_cpt).isClosed.isOpen_compl
        have hO_sub : r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
            W ∩ Φ ⁻¹' (K_far_o ∪ K_in_base)ᶜ := by
          rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
          exact ⟨hr₆_W (subset_union_left ⟨s, hs, rfl⟩),
            Set.disjoint_right.mp (Disjoint.union_left hKfo_disj_r6 hKib_disj_r6)
              ⟨_, subset_union_left ⟨s, hs, rfl⟩, rfl⟩⟩
        obtain ⟨ρ_ho0, hρho0_pos, hρho0_sub⟩ :=
          p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (subset_union_left.trans hr₆_W)
            r₆.surface.sites.isCompact_surface Subset.rfl hO_cl hO_sub
        refine ⟨min ρ_ho0 (ρ_tube / 4), lt_min hρho0_pos (by positivity),
          by have := min_le_right ρ_ho0 (ρ_tube / 4); linarith, fun s w hs hw_le hw_im hmem => ?_⟩
        have hnot_far : Φ (r₆.surface.chart (s, w)) ∉ K_far_o ∪ K_in_base :=
          (hρho0_sub ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (hw_le.trans (by linarith [min_le_left ρ_ho0 (ρ_tube / 4)]))⟩, rfl⟩).2
        have hsw_src := htube_sub (a := (s, w)) ⟨hU_sub hs, mem_ball_zero_iff.mpr (by
          have hmin := min_le_right ρ_ho0 (ρ_tube / 4); linarith)⟩
        rcases hmem with ((hBase | hTor) | hA) | hB
        · rcases hBase with ⟨_, ⟨p, ⟨hp_pb, hp_y, hp_out⟩, rfl⟩, hEq⟩
          by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ'
          · exact hnot_far (Or.inr ⟨_, ⟨p, ⟨hp_pb, hp_y, hp_out, hle⟩, rfl⟩, hEq⟩)
          · push Not at hle
            have hp_gt34 : 3 / 4 < ‖(p.1 : Euc2)‖ := by have : δ' ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _); linarith
            have hp_v0 : p.2.1 = 0 := by ext i; fin_cases i; exact hp_out hp_gt34; exact hp_y
            let z_p : ℂ := complexToEuc2CLE_A8.symm p.1.1
            have hzp_norm : ‖z_p‖ = ‖(p.1 : Euc2)‖ := complexToEuc2CLE_A8_symm_norm p.1.1
            have hzp_le1 : ‖z_p‖ ≤ 1 := hzp_norm.symm ▸ mem_closedBall_zero_iff.mp p.1.2
            have hzp_th : (z_p, (0 : ℂ)) ∈ Metric.thickening δ_o attachingCircle := by
              have hrad1 : ‖(radialDirection z_p).val‖ = 1 := unitSphere.unit _
              refine Metric.mem_thickening_iff.mpr ⟨((radialDirection z_p).val, 0),
                attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
              have hsc := scale_radialDirection z_p
              have hsub : z_p - (radialDirection z_p).val = (‖z_p‖ - 1) • (radialDirection z_p).val := by
                rw [sub_smul, one_smul, hsc]
              rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
              have : δ' ≤ δ_o / 4 := min_le_left _ _
              linarith
            have hzp_Vci := hδo_thick hzp_th
            have h4 : complexTwoToEuc4CLE_A8 (z_p, 0) = handleToEuc4 p := by
              rw [complexTwoToEuc4CLE_A8_apply, map_zero]
              change euc2ProdToEuc4 (complexToEuc2CLE_A8 (complexToEuc2CLE_A8.symm p.1.1), 0) = euc2ProdToEuc4 (p.1.1, p.2.1)
              rw [complexToEuc2CLE_A8.apply_symm_apply, hp_v0]
            have hcol := hVc_eq (z_p, 0) (hVc'_mem hzp_Vci.1)
            change (G_out o).stage.baseMap (complexTwoToEuc4CLE_A8 (z_p, 0)) = Φ (g.chart (z_p, 0)) at hcol
            rw [h4, hEq] at hcol
            simp only [hOutChart, Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq] at hcol
            have hpt_m : (o.1.2.outletCoordinates (z_p, 0)).1 ∈ puncturedTorus :=
              hδpt o.1.2 (radialDirection z_p) 0 (by simpa using hδpt_pos)
            have hnorm_o : ‖(o.1.2.outletCoordinates (z_p, 0)).2‖ < ρ_tube := by
              have h1 : ‖toComplex (o.1.2.signedDistance (1 - ‖z_p‖)) 0‖ = 1 - ‖z_p‖ :=
                fplus_signedDistance_norm hzp_le1
              change ‖toComplex (o.1.2.signedDistance (1 - ‖z_p‖)) 0‖ < ρ_tube
              rw [h1]
              have : δ' ≤ ρ_tube / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
              linarith
            have ho_src := htube_sub (a := (r₆.surface.sites.torusInclusion o.1.1.1 (o.1.2.outletCoordinates (z_p, 0)).1,
              (o.1.2.outletCoordinates (z_p, 0)).2))
              ⟨hU_sub (r₆.surface.sites.torus_mem_surface o.1.1.2 _ hpt_m), mem_ball_zero_iff.mpr hnorm_o⟩
            have hcEq := hΦ_inj hsw_src.2 ho_src.2 hcol
            have hpEq := e_r.injOn hsw_src.1 ho_src.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hcEq)
            have him_eq := congrArg (fun x : r₆.surface.sites.ambientSurface × ℂ => x.2.im) hpEq
            exact hw_im (by simpa [TorusFactor.outletCoordinates] using him_eq)
        · rcases mem_iUnion.mp hTor with ⟨j, z, ⟨q, hq, v, -, rfl⟩, hEq⟩
          exact hnot_far (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨j, _, ⟨(q, v), ⟨hq, trivial⟩, rfl⟩, hEq⟩))))
        · rcases mem_iUnion.mp hA with ⟨j, hj⟩
          exact hnot_far (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j,
            Or.inl (Or.inl (p1bStep3_p181_stageHorizSlice_subset_thickening ((G_out o).childA j).stage hj))⟩))))
        · rcases mem_iUnion.mp hB with ⟨j, hj⟩
          exact hnot_far (Or.inl (Or.inr (mem_iUnion.mpr ⟨j,
            Or.inl (Or.inl (p1bStep3_p181_stageHorizSlice_subset_thickening ((G_out o).childB j).stage hj))⟩)))
      choose ρ_ho hρho_pos hρho_tube hρho using hPer_o
      -- Separate `Z_avoid` from `r₆.surface.image`:
      have hOZ_open : IsOpen (W ∩ Φ ⁻¹' Z_avoidᶜ) :=
        hΦ_cd.continuousOn.isOpen_inter_preimage hWo hZ_cl.isOpen_compl
      have hOZ_sub : r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W ∩ Φ ⁻¹' Z_avoidᶜ := by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        exact ⟨hr₆_W (subset_union_left ⟨s, hs, rfl⟩),
          Set.disjoint_right.mp hZ_disj_r6 ⟨_, subset_union_left ⟨s, hs, rfl⟩, rfl⟩⟩
      obtain ⟨ρ_za, hρza_pos, hρza_sub⟩ :=
        p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (subset_union_left.trans hr₆_W)
          r₆.surface.sites.isCompact_surface Subset.rfl hOZ_open hOZ_sub
      let sZ : Finset ℝ := insert (min ρ_za (ρ_tube / 4)) (Finset.univ.image ρ_ho)
      let ρ_z : ℝ := sZ.min' (Finset.insert_nonempty _ _)
      have hρz_pos : 0 < ρ_z := by
        dsimp only [ρ_z]; rw [Finset.lt_min'_iff]; intro x hx
        simp only [sZ, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
        rcases hx with rfl | ⟨o, rfl⟩
        · exact lt_min hρza_pos (by positivity)
        · exact hρho_pos o
      have hρz_tube : 2 * ρ_z < ρ_tube := by
        have h1 : ρ_z ≤ min ρ_za (ρ_tube / 4) := Finset.min'_le sZ _ (by simp [sZ])
        have h2 := min_le_right ρ_za (ρ_tube / 4); linarith
      refine ⟨ρ_z, hρz_pos, hρz_tube, fun s w hs hw_le hw_im hmem => ?_⟩
      rcases hmem with hZa | hHy
      · have h1 : ρ_z ≤ ρ_za := (Finset.min'_le sZ (min ρ_za (ρ_tube / 4)) (by simp [sZ])).trans (min_le_left _ _)
        exact (hρza_sub ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩).2 hZa
      · rcases mem_iUnion.mp hHy with ⟨o, ho⟩
        have h1 : ρ_z ≤ ρ_ho o := Finset.min'_le sZ _ (by
          simp only [sZ, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]; exact Or.inr ⟨o, rfl⟩)
        exact hρho o s w hs (by linarith) hw_im ho
    obtain ⟨ρ_z, hρz_pos, _, hZfull_real⟩ := hZfull_real_ex
    -- Choose uniform `η_c` and `ρ_max`:
    obtain ⟨ρ_surf, ρ_tube_s, hρsurf_pos, hρtubes_pos, hSurf⟩ :=
      p1bStep3_oaiStage_to_smoothModelSurface r₆.surface hne hWo hΦ_cd hΦ_bij hΦ_inj
        (subset_union_left.trans hr₆_W) hW_K hη0 hη1 hη_sites
    let S_ηc : Finset ℝ := insert (1 / 4 : ℝ) (insert (ρ_tube / 2) (insert (ρ_tube_s / 2) (insert (4 * ρ_V)
      (Finset.univ.image fun o : r₆.Outlet => η_max_o o / 2))))
    let η_c : ℝ := S_ηc.min' (Finset.insert_nonempty _ _)
    have hηc0 : 0 < η_c := by
      dsimp only [η_c]; rw [Finset.lt_min'_iff]; intro x hx
      simp only [S_ηc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | rfl | rfl | rfl | ⟨o, rfl⟩
      · norm_num
      · positivity
      · positivity
      · positivity
      · linarith [hηmo_pos o]
    have hηc1 : η_c < 1 / 2 :=
      lt_of_le_of_lt (Finset.min'_le S_ηc (1 / 4 : ℝ) (by simp [S_ηc])) (by norm_num)
    have hηc_tube : η_c ≤ ρ_tube / 2 := Finset.min'_le S_ηc _ (by simp [S_ηc])
    have hηc_tubes : η_c ≤ ρ_tube_s / 2 := Finset.min'_le S_ηc _ (by simp [S_ηc])
    have hηc_V : η_c ≤ 4 * ρ_V := Finset.min'_le S_ηc _ (by simp [S_ηc])
    have hηc_lt_o : ∀ o : r₆.Outlet, η_c < η_max_o o := fun o => by
      have h1 : η_c ≤ η_max_o o / 2 := Finset.min'_le S_ηc _ (by
        simp only [S_ηc, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩))))
      linarith [hηmo_pos o]
    choose ρ_o hρo_pos hCB_o using fun o : r₆.Outlet => hPar o hηc0 (hηc_lt_o o)
    let R_all : Finset ℝ :=
      insert ρ_surf (insert ρ_w (insert ρ_V (insert ρ_supp (insert ρ_sep (insert ρ_z
        (insert (4 * δ_pt) (insert (ρ_tube / 4) (insert (ρ_tube_s / 4)
          (insert (η / 4) (insert (η_c / 16) (insert (ε_bdy / 8) (insert (ε_Ov / 8)
            (insert (4 * (1 - η_c / 8)) (insert (1 / (2 * Real.pi))
              (Finset.univ.image fun o : r₆.Outlet => 8 * ρ_o o)))))))))))))))
    let ρ_max : ℝ := R_all.min' (Finset.insert_nonempty _ _)
    have hρmax_pos : 0 < ρ_max := by
      dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
      simp only [R_all, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨o, rfl⟩
      · exact hρsurf_pos
      · exact hρw_pos
      · exact hρV_pos
      · exact hρsupp_pos
      · exact hρsep_pos
      · exact hρz_pos
      · positivity
      · positivity
      · positivity
      · positivity
      · positivity
      · positivity
      · positivity
      · linarith
      · positivity
      · linarith [hρo_pos o]
    refine ⟨ρ_max, closure O_v, K_ext, hρmax_pos, hOv_cl_cpt, hOv_cl_sub, hKext_cpt, hKext_sub,
      fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
    have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_wlt : ρ_base < ρ_w := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_Vlt : ρ_base < ρ_V := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_supplt : ρ_base < ρ_supp := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_seplt : ρ_base < ρ_sep := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_zlt : ρ_base < ρ_z := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_pt : ρ_base < 4 * δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_t4 : ρ_base < ρ_tube / 4 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_ts4 : ρ_base < ρ_tube_s / 4 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_eta4 : ρ_base < η / 4 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_etac16 : ρ_base < η_c / 16 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_ebdy : ρ_base < ε_bdy / 8 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_Ov : ρ_base < ε_Ov / 8 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_radc : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_o_lt : ∀ o : r₆.Outlet, ρ_base / 8 < ρ_o o := fun o => by
      have h1 : ρ_base < 8 * ρ_o o := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
        simp only [R_all, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩))))))))))))))))
      linarith
    obtain ⟨e, S₆, hG, hS₆_W, hS₆_tube, hS₆_twoZone, hS₆_torSub, hS₆_torNorm, hS₆_basis, hS₆_torus,
      ⟨η_col, hηcol0, _hηcol_le, hS₆_col⟩, hS₆_base⟩ :=
      hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
    have hα₀abs : |α₀| ≤ 1 / 200 := by rwa [abs_of_pos hα₀0]
    have hα₀16 : |α₀| ≤ 1 / 16 := hα₀abs.trans (by norm_num)
    have hρ₀32 : ρ₀ ≤ 1 / 32 := hρ₀_le.trans (by dsimp only [α₀]; norm_num)
    let S₆_sh := S₆.subStage hα₀abs hρ₀0 hρ₀32
    have hlam_le1 : 2 * Real.pi * (ρ_base / 8) ≤ 1 := by
      have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      have h2 : 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) = 1 / 8 := by field_simp [Real.pi_ne_zero]
      linarith
    -- `S₆_sh.toThickened.thickening` avoids `Φ '' r₆.support` AND `Z_full`!
    have hS6sh_disj_r6 : Disjoint S₆_sh.toThickened.thickening (Φ '' r₆.support) := by
      have hdisj_z := p1bStep3_p181_oaiStage_subStage_disj_zeroIm r₆.surface hΦ_inj he_eq hU_sub htube_sub
        hη0 hη1 hρ0 hsgn (by linarith) (by linarith) hTW_norm hTW_snd hTW_id hη_sites hlam_le1
        e S₆ hG hS₆_torus hS₆_base (by rw [abs_of_pos hα₀0]; exact hα₀0) hα₀abs hρ₀0
        (by rw [abs_of_pos hsin_α₀_pos]; linarith)
      rw [Set.disjoint_left]; rintro y hyS ⟨x, hxR, rfl⟩
      have hy_t := hS₆_tube (S₆.subStage_thickening_subset hα₀abs hρ₀0 hρ₀32 hyS)
      rcases hy_t with ⟨x', ⟨⟨s', w'⟩, ⟨hs', hw'⟩, rfl⟩, hΦEq⟩
      have hx'_W : r₆.surface.chart (s', w') ∈ W :=
        (htube_sub ⟨hU_sub hs', mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw') (by linarith))⟩).2
      have hxEq : x = r₆.surface.chart (s', w') := hΦ_inj (hr₆_W hxR) hx'_W hΦEq.symm
      have hx'_V : r₆.surface.chart (s', w') ∈ V_supp :=
        hρsupp_sub ⟨(s', w'), ⟨hs', closedBall_subset_closedBall (by linarith) hw'⟩, rfl⟩
      have him0 : (e_r.symm (r₆.surface.chart (s', w'))).2.im = 0 := hVsupp_im0 _ hx'_V (hxEq ▸ hxR)
      have hsrc : (s', w') ∈ e_r.source :=
        (htube_sub ⟨hU_sub hs', mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw') (by linarith))⟩).1
      have hw'im : w'.im = 0 := by rw [← congrFun he_eq, e_r.left_inv hsrc] at him0; exact him0
      exact Set.disjoint_left.mp hdisj_z hyS ⟨r₆.surface.chart (s', w'),
        ⟨(s', w'), ⟨hU_sub hs', lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw') (by linarith), hw'im⟩, rfl⟩, hΦEq⟩
    have hS6sh_disj_Z : Disjoint S₆_sh.toThickened.thickening Z_full := by
      have hdisj_z := p1bStep3_p181_oaiStage_subStage_disj_zeroIm r₆.surface hΦ_inj he_eq hU_sub htube_sub
        hη0 hη1 hρ0 hsgn (by linarith) (by linarith) hTW_norm hTW_snd hTW_id hη_sites hlam_le1
        e S₆ hG hS₆_torus hS₆_base (by rw [abs_of_pos hα₀0]; exact hα₀0) hα₀abs hρ₀0
        (by rw [abs_of_pos hsin_α₀_pos]; linarith)
      rw [Set.disjoint_left]; intro y hyS hyZ
      rcases hS₆_tube (S₆.subStage_thickening_subset hα₀abs hρ₀0 hρ₀32 hyS) with ⟨_, ⟨⟨s', w'⟩, ⟨hs', hw'⟩, rfl⟩, rfl⟩
      have hw'_le : ‖w'‖ ≤ 2 * ρ_z := (mem_closedBall_zero_iff.mp hw').trans (by linarith)
      by_cases hw_im : w'.im = 0
      · exact Set.disjoint_left.mp hdisj_z hyS ⟨r₆.surface.chart (s', w'),
          ⟨(s', w'), ⟨hU_sub hs', lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw') (by linarith), hw_im⟩, rfl⟩, rfl⟩
      · exact hZfull_real s' w' hs' hw'_le hw_im hyZ
    -- Build `CB j : SmoothCap4D (S₆_sh.toThickened.basisB j)` for every `j`:
    let ρ_tor : ℝ := ρ_base / 8
    let lam_tor : ℝ := 2 * Real.pi * ρ_tor
    have hρtor0 : 0 < ρ_tor := by positivity
    have hlam0 : 0 < lam_tor := by positivity
    obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam_le1
    let TW_next : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
    obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
      p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
    let _instS : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
    let outOf : Fin S₆.toThickened.genus → r₆.Outlet := fun j => ⟨(e (j.cast hG), .second), Or.inr rfl⟩
    have hOutChart_eq : ∀ j : Fin S₆.toThickened.genus,
        (r₆.outletCircle (outOf j)).chart =
          r₆.surface.chart ∘ r₆.surface.sites.outletChart (e (j.cast hG)).1 .second 1 := fun j => by
      rw [TowerStage.outletCircle, r₆.surface.outgoingBoundary_eq, r₆.freeFactorUntwisted _ (outOf j).2]
    have hCB_ex : ∀ j : Fin S₆.toThickened.genus, ∃ CB : SmoothCap4D (S₆_sh.toThickened.basisB j),
        Set.range CB.disc.framing ⊆ K_ext ∪ Φ '' O_v ∧
        Disjoint (Set.range CB.disc.framing) (Φ '' r₆.support ∪ Z_full) ∧
        Disjoint (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S₆_sh.toThickened.thickening := by
      intro j
      have h8α_le1 : |8 * α₀| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα₀0]; norm_num [α₀]
      have hb_match : ∀ p : attachingRegion,
          (S₆_sh.toThickened.basisB j).map p =
            Φ ((r₆.outletCircle (outOf j)).chart (p1bStep3_polarCollarMap η_c ρ_tor (-sgn)
              (TW_next (euc2ProdToEuc4 (p.1.1.1, WithLp.toLp 2 ![ρ₀ * p.1.2.1 0, -8 * α₀ + ρ₀ * p.1.2.1 1]))))) := fun p => by
        have hαB_eq : Real.sin (-Real.arcsin (8 * α₀)) = -8 * α₀ := by
          rw [Real.sin_neg, Real.sin_arcsin (abs_le.mp h8α_le1).1 (abs_le.mp h8α_le1).2]; ring
        let q_sh : attachingRegion :=
          subDiscAttachingCoord (by rw [abs_neg]; exact (abs_arcsin_eight_mul_le hα₀abs).1) hρ₀0 hρ₀32 p
        have hsub : (S₆_sh.toThickened.basisB j).map p = (S₆.toThickened.basisB j).map q_sh := rfl
        rw [hsub]
        have h1 := (hS₆_basis (j.cast hG) η_c hηc0 q_sh).2
        have hcast : (j.cast hG).cast hG.symm = j := Fin.ext rfl
        rw [hcast] at h1; rw [h1, hOutChart_eq j, Function.comp_apply]
        have hqsh_eq : euc2ProdToEuc4 (p.1.1.1, WithLp.toLp 2 ![ρ₀ * p.1.2.1 0, -8 * α₀ + ρ₀ * p.1.2.1 1]) =
            handleToEuc4 q_sh.1 := by
          apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
          ext i; fin_cases i
          · simp [q_sh, subDiscAttachingCoord]
          · simp [q_sh, subDiscAttachingCoord, hαB_eq]
        rw [hqsh_eq]
        dsimp only [TW_next, lam_tor, ρ_tor]
        rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) q_sh]
      obtain ⟨CB, hCB_prop⟩ := hCB_o (outOf j) ρ_tor hρtor0 (hρ_o_lt (outOf j))
        hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn hb_match
      refine ⟨CB, ?_, ?_, ?_⟩
      · rintro _ ⟨p, rfl⟩
        rcases hCB_prop p with ⟨_, hKo⟩ | ⟨w, hw1, hw2, _, _, _, _, _, _, _⟩
        · exact Or.inl (mem_iUnion.mpr ⟨outOf j, hKo⟩)
        · exact Or.inr ⟨_, hw2.2.1, hw1.symm⟩
      · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hbad
        rcases hCB_prop p with ⟨_, hKo⟩ | ⟨w, hw1, hw2, h1, h1le, h2, him, hnZ, _, _⟩
        · rcases hbad with hR | hZ
          · exact Set.disjoint_left.mp (hKo_disj (outOf j)) hKo (Or.inr hR)
          · exact Set.disjoint_left.mp (hKo_disj (outOf j)) hKo (Or.inl hZ)
        · rw [hw1] at hbad
          rcases hbad with ⟨x, hxR, hxEq⟩ | hZ
          · have hch_eq : x = (r₆.outletCircle (outOf j)).chart w := hΦ_inj (hr₆_W hxR) hw2.1 hxEq
            have him0 : (e_r.symm ((r₆.outletCircle (outOf j)).chart w)).2.im = 0 :=
              hVsupp_im0 _ hw2.2.2 (hch_eq ▸ hxR)
            simp only [hOutChart_eq j, Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq] at him0
            have hpt_m : (TorusFactor.second.outletCoordinates w).1 ∈ puncturedTorus :=
              hδpt .second (radialDirection w.1) w.2.re
                (lt_of_le_of_lt (Complex.abs_re_le_norm w.2)
                  (lt_of_lt_of_le h2 (by have := (hεo_dom (outOf j)).trans (min_le_left _ _); linarith)))
            have hnorm_o : ‖(TorusFactor.second.outletCoordinates w).2‖ < ρ_tube := by
              have hle_c := p181_norm_toComplex_le (TorusFactor.second.signedDistance (1 - ‖w.1‖)) w.2.im
              have hre : |TorusFactor.second.signedDistance (1 - ‖w.1‖)| < 2 * ε_o (outOf j) := by
                simp only [TorusFactor.signedDistance, abs_neg]
                rw [abs_of_nonneg (by linarith)]; linarith [(abs_lt.mp h1).1]
              have him_lt : |w.2.im| < 2 * ε_o (outOf j) :=
                lt_of_le_of_lt (Complex.abs_im_le_norm w.2) h2
              have hdom := (hεo_dom (outOf j)).trans (min_le_right _ _)
              exact lt_of_le_of_lt hle_c (by linarith)
            have hsrc := (htube_sub (a := (r₆.surface.sites.torusInclusion (e (j.cast hG)).1 (TorusFactor.second.outletCoordinates w).1,
              (TorusFactor.second.outletCoordinates w).2))
              ⟨hU_sub (r₆.surface.sites.torus_mem_surface (e (j.cast hG)).2 _ hpt_m),
                mem_ball_zero_iff.mpr hnorm_o⟩).1
            change (e_r.symm (r₆.surface.chart (r₆.surface.sites.torusInclusion (e (j.cast hG)).1
              (TorusFactor.second.outletCoordinates w).1, (TorusFactor.second.outletCoordinates w).2))).2.im = 0 at him0
            rw [← congrFun he_eq, e_r.left_inv hsrc] at him0
            exact him (by simpa [TorusFactor.outletCoordinates] using him0)
          · exact hnZ hZ
      · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hSmem
        have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        rcases hCB_prop p with ⟨_, hKo⟩ | ⟨w, hw1, hw2, h1, h1le, h2, _, _, hle_in, hge_out⟩
        · rcases hS₆_tube (S₆.subStage_thickening_subset hα₀abs hρ₀0 hρ₀32 hSmem) with ⟨_, ⟨⟨s', w'⟩, ⟨hs', hw'⟩, rfl⟩, hEq⟩
          have hmem_s : Φ (r₆.surface.chart (s', w')) ∉ K_ext :=
            (hρsep_sub ⟨(s', w'), ⟨hs', closedBall_subset_closedBall (by linarith) hw'⟩, rfl⟩).2
          exact hmem_s (hEq ▸ mem_iUnion.mpr ⟨outOf j, hKo⟩)
        · by_cases hle8 : ‖(p.1 : Euc2)‖ ≤ 1 - η_c / 8
          · have hw1_le : ‖w.1‖ ≤ 1 - η_c / 8 := hle_in hle8
            have hpt_m : (TorusFactor.second.outletCoordinates w).1 ∈ puncturedTorus :=
              hδpt .second (radialDirection w.1) w.2.re
                (lt_of_le_of_lt (Complex.abs_re_le_norm w.2)
                  (lt_of_lt_of_le h2 (by have := (hεo_dom (outOf j)).trans (min_le_left _ _); linarith)))
            have hnorm_lt : ‖(TorusFactor.second.outletCoordinates w).2‖ < ρ_tube := by
              have hle_c := p181_norm_toComplex_le (TorusFactor.second.signedDistance (1 - ‖w.1‖)) w.2.im
              have hre : |TorusFactor.second.signedDistance (1 - ‖w.1‖)| < 2 * ε_o (outOf j) := by
                simp only [TorusFactor.signedDistance, abs_neg]
                rw [abs_of_nonneg (by linarith)]; linarith [(abs_lt.mp h1).1]
              have him_lt : |w.2.im| < 2 * ε_o (outOf j) := lt_of_le_of_lt (Complex.abs_im_le_norm w.2) h2
              have hdom := (hεo_dom (outOf j)).trans (min_le_right _ _)
              exact lt_of_le_of_lt hle_c (by linarith)
            have hnorm_ge : η_c / 8 ≤ ‖(TorusFactor.second.outletCoordinates w).2‖ := by
              have h1' := Complex.abs_re_le_norm (TorusFactor.second.outletCoordinates w).2
              have hre : |(TorusFactor.second.outletCoordinates w).2.re| = 1 - ‖w.1‖ := by
                simp only [TorusFactor.outletCoordinates, toComplex_re, TorusFactor.signedDistance, abs_neg]
                exact abs_of_nonneg (by linarith only [h1le])
              rw [hre] at h1'; linarith only [hw1_le, h1']
            rcases hS₆_tube (S₆.subStage_thickening_subset hα₀abs hρ₀0 hρ₀32 hSmem) with ⟨_, ⟨⟨s', w'⟩, ⟨hs', hw'⟩, rfl⟩, hEq⟩
            have ho_src := htube_sub (a := (r₆.surface.sites.torusInclusion (e (j.cast hG)).1 (TorusFactor.second.outletCoordinates w).1,
              (TorusFactor.second.outletCoordinates w).2))
              ⟨hU_sub (r₆.surface.sites.torus_mem_surface (e (j.cast hG)).2 _ hpt_m), mem_ball_zero_iff.mpr hnorm_lt⟩
            have hs'_src := htube_sub (a := (s', w'))
              ⟨hU_sub hs', mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw') (by linarith))⟩
            simp only [hw1, hOutChart_eq j, Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq] at hEq
            have hcEq := hΦ_inj hs'_src.2 ho_src.2 hEq
            have hpEq := e_r.injOn hs'_src.1 ho_src.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hcEq)
            have hwEq : w' = (TorusFactor.second.outletCoordinates w).2 := congrArg Prod.snd hpEq
            have hw'_le : ‖w'‖ ≤ 2 * ρ_base := mem_closedBall_zero_iff.mp hw'
            rw [hwEq] at hw'_le; linarith
          · push Not at hle8
            have hw_pol := hge_out hle8.le
            let v_sh_p : Euc2 := WithLp.toLp 2 ![ρ₀ * p.2.1 0, -8 * α₀ + ρ₀ * p.2.1 1]
            set z_p := TW_next (euc2ProdToEuc4 (p.1.1, v_sh_p))
            set u_t := (euc4ToEuc2Prod z_p).1
            set v_t := (euc4ToEuc2Prod z_p).2
            have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hle8.le
            have hu_lt : ‖u_t‖ < 1 := by rw [hTWn_norm]; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hplt
            have hp2_le : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
            have hv0 : |v_t 0| ≤ 3 / 2 := by
              dsimp only [v_t, z_p]; rw [hTWn_snd, euc4ToEuc2Prod_euc2ProdToEuc4]
              simp only [v_sh_p, Matrix.cons_val_zero]
              have h1' : |p.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans hp2_le
              rw [abs_mul, abs_of_pos hρ₀0]; nlinarith only [hρ₀0, hρ₀_le, hα₀200, h1']
            have hv1 : |v_t 1| ≤ 3 / 2 := by
              dsimp only [v_t, z_p]; rw [hTWn_snd, euc4ToEuc2Prod_euc2ProdToEuc4]
              simp only [v_sh_p, Matrix.cons_val_one, Matrix.cons_val_zero]
              have h1' : |p.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans hp2_le
              have hpr1 : -ρ₀ ≤ ρ₀ * p.2.1 1 := by nlinarith only [hρ₀0, (abs_le.mp h1').1]
              have hpr2 : ρ₀ * p.2.1 1 ≤ ρ₀ := by nlinarith only [hρ₀0, (abs_le.mp h1').2]
              rw [abs_le]; constructor <;> linarith only [hα₀0, hα₀200, hρ₀0, hρ₀_le, hpr1, hpr2]
            have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp [ρ_tor]; linarith
            have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor0 (by rwa [abs_neg])
              hρtor_rad hu_lo hu_lt.le hv0 hv1 .second
            have hexit := p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor0 (by rwa [abs_neg])
              hρtor_rad hu_lo hu_lt hv1 .second
            have hweq' : w = p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (euc2ProdToEuc4 (u_t, v_t)) := by
              rw [hw_pol]
              have hz_eq : TW_next (euc2ProdToEuc4 (p.1.1, v_sh_p)) = euc2ProdToEuc4 (u_t, v_t) :=
                (euc2ProdToEuc4_euc4ToEuc2Prod z_p).symm
              exact congrArg (p1bStep3_polarCollarMap η_c ρ_tor (-sgn)) hz_eq
            simp only [hw1, hweq', hOutChart_eq j, Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq] at hSmem
            have hSmem0 := S₆.subStage_thickening_subset hα₀abs hρ₀0 hρ₀32 hSmem
            have hle_tor := hS₆_torNorm (j.cast hG) (TorusFactor.second.outletCoordinates _).1
              (TorusFactor.second.outletCoordinates _).2
              (hδpt .second _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith)))
              hSmem0 (by have h1' := hout.2.2.1; dsimp only [ρ_tor] at h1'; linarith only [hu_lo, h1', hηc_tubes, hρ_ts4, hρ0])
            dsimp only [ρ_tor] at hle_tor hexit; linarith only [hle_tor, hexit]
    choose C_B hCB_rng hCB_disj hCB_disj_S6sh using hCB_ex
    -- Contract `S₆_sh` along `.second` inside `V_amb_sh := (Φ '' O_v) ∩ (Φ '' r₆.support)ᶜ ∩ Z_fullᶜ`!
    have hVamb_o : IsOpen ((Φ '' O_v) ∩ ((Φ '' r₆.support)ᶜ ∩ Z_fullᶜ)) :=
      (p1bStep3_open_image_of_contMDiff_bij hWo hΦ_cd hΦ_bij hOv_o hOv_W).inter
        ((r₆.compact_support.image_of_continuousOn (hΦ_cd.continuousOn.mono hr₆_W)).isClosed.isOpen_compl.inter
          hZfull_cl.isOpen_compl)
    have hVamb_K : Disjoint ((Φ '' O_v) ∩ ((Φ '' r₆.support)ᶜ ∩ Z_fullᶜ)) K :=
      hW_K.mono_left (inter_subset_left.trans (image_mono hOv_W))
    have hVamb_tor : ∀ j : Fin S₆_sh.toThickened.genus,
        S₆_sh.torusMap j '' modelPuncturedTorus4D ⊆ (Φ '' O_v) ∩ ((Φ '' r₆.support)ᶜ ∩ Z_fullᶜ) := fun j y hy => by
      have hy_th : y ∈ S₆_sh.toThickened.thickening := by
        rw [S₆_sh.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩)
      have hy_tor0 : y ∈ S₆.torusMap j '' modelPuncturedTorus4D := by
        rcases hy with ⟨z, hz, rfl⟩
        exact ⟨_, torusStripMap_maps_modelPuncturedTorus4D hα₀16 hρ₀0 hρ₀32 ⟨z, hz, rfl⟩, rfl⟩
      rcases hS₆_torSub j hy_tor0 with ⟨x, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
      have hwV : w ∈ closedBall (0 : ℂ) (2 * ρ_V) := closedBall_subset_closedBall (by linarith) hw
      exact ⟨⟨_, (hρV_sub ⟨(s, w), ⟨Or.inr hs, hwV⟩, rfl⟩).1, rfl⟩,
        Set.disjoint_left.mp hS6sh_disj_r6 hy_th, Set.disjoint_left.mp hS6sh_disj_Z hy_th⟩
    obtain ⟨C_sh, r_col_sh, hrcol_lt, hCsh_col, hCsh_rng, hCsh_open⟩ :=
      asymmetricContractSurfaceStageB S₆_sh C_B hCB_disj_S6sh _ hVamb_o hVamb_tor hVamb_K
    -- Verify `C_sh` avoids `Φ '' r₆.support ∪ Z_full` and `range b.map`:
    have hCsh_disj_r6Z : Disjoint (Set.range C_sh.disc.framing) (Φ '' r₆.support ∪ Z_full) := by
      rw [Set.disjoint_left]; intro y hy
      rcases hCsh_rng hy with (hTh | hCB) | hV
      · rintro (hR | hZ)
        · exact Set.disjoint_left.mp hS6sh_disj_r6 hTh hR
        · exact Set.disjoint_left.mp hS6sh_disj_Z hTh hZ
      · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
        exact Set.disjoint_left.mp (hCB_disj j) hj
      · rintro (hR | hZ); exact hV.2.1 hR; exact hV.2.2 hZ
    have hCsh_open_b : Disjoint (C_sh.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
      rw [Set.disjoint_left]; rintro y hy ⟨q, hq⟩
      have hCsh_sub : C_sh.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          (S₆_sh.toThickened.thickening \ Set.range (b.subDisc hα₀16 hρ₀0 hρ₀32).map) ∪ K_ext ∪ Φ '' O_v := fun z hz => by
        rcases hCsh_open hz with (h1 | hCB) | hV
        · exact Or.inl (Or.inl h1)
        · rcases mem_iUnion.mp hCB with ⟨j, p, _, rfl⟩
          rcases hCB_rng j (mem_range_self p) with hK | hO
          · exact Or.inl (Or.inr hK)
          · exact Or.inr hO
        · exact Or.inr hV.1
      have hq_b : b.map q = S₆.baseMap (handleToEuc4 q.1) := (S₆.agrees_b q).symm
      rcases hCsh_sub hy with (⟨hTh, hnb⟩ | hK) | ⟨x, hxO, hxEq⟩
      · have hy_S6_sub : y ∈ S₆_sh.toThickened.thickening ∩ Set.range b.map := ⟨hTh, ⟨q, hq⟩⟩
        rw [S₆.subStage_inter_bdry hα₀abs hρ₀0 hρ₀32] at hy_S6_sub
        exact hnb hy_S6_sub
      · have hq_in : b.map q ∈ Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) :=
          hS₆_tube (S₆.toThickened.bdry_subset ⟨q, rfl⟩)
        rcases hq_in with ⟨_, ⟨⟨s', w'⟩, ⟨hs', hw'⟩, rfl⟩, hEq⟩
        exact (hρsep_sub ⟨(s', w'), ⟨hs', closedBall_subset_closedBall (by linarith) hw'⟩, rfl⟩).2
          (hEq ▸ hq ▸ hK)
      · set ztw := TW (handleToEuc4 q.1)
        set pc := p1bStep3_polarCollarMap η ρ_base sgn ztw
        have hρ_rad_b : ρ_base < (1 - η / 2) / 2 := by linarith
        have hq1_norm : ‖(euc4ToEuc2Prod ztw).1‖ = 1 := by
          dsimp [ztw]; rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          exact mem_sphere_zero_iff_norm.mp q.2
        have hq2_le : ‖(euc4ToEuc2Prod ztw).2‖ ≤ 1 := by
          dsimp [ztw]; rw [hTW_snd, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          exact mem_closedBall_zero_iff.mp q.1.2.2
        have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad_b
          (u := (euc4ToEuc2Prod ztw).1) (v := (euc4ToEuc2Prod ztw).2) hq1_norm.le hq2_le
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
        have hrad1 : ‖(radialDirection pc.1).val‖ = 1 := unitSphere.unit _
        have hdist1 : dist pc.1 (radialDirection pc.1).val = |‖pc.1‖ - 1| := by
          rw [dist_eq_norm]
          have hsub : pc.1 - (radialDirection pc.1).val = (‖pc.1‖ - 1) • (radialDirection pc.1).val := by
            rw [sub_smul, one_smul, scale_radialDirection]
          rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
        have hpc_th : pc ∈ Metric.thickening ε_Ov attachingCircle := by
          refine Metric.mem_thickening_iff.mpr ⟨((radialDirection pc.1).val, 0),
            attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩
          rw [Prod.dist_eq, hdist1, dist_zero_right]
          exact max_lt (lt_of_le_of_lt (hbd.2.2 hq1_norm) (by linarith)) (lt_of_le_of_lt hbd.2.1 (by linarith))
        have hpc_Ov := hεOv_thick hpc_th
        have hEq_b : Φ x = Φ (g_att.chart pc) := hxEq.trans (hq.symm.trans (hb_eq q))
        have hx_eq : x = g_att.chart pc := hΦ_inj (hOv_W hxO) hpc_Ov.2.1 hEq_b
        exact hpc_Ov.2.2 (hx_eq ▸ subset_closure hxO)
    -- Outer-collar properties on `1 - η / 8 ≤ ‖q.1‖`:
    have hCol_props : ∀ q : StandardHandle, 1 - η / 8 ≤ ‖(q.1 : Euc2)‖ →
        let pc := p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 q))
        g_att.chart pc ∈ W ∧ Φ (g_att.chart pc) ∉ Z_full ∧
        (q.2.1 ≠ 0 → Φ (g_att.chart pc) ∉ Φ '' r₆.support) := by
      intro q hge
      set ztw := TW (handleToEuc4 q)
      set pc := p1bStep3_polarCollarMap η ρ_base sgn ztw
      have hv_eq : (euc4ToEuc2Prod ztw).2 = q.2.1 := by
        dsimp [ztw]; rw [hTW_snd, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hv_le : ‖(euc4ToEuc2Prod ztw).2‖ ≤ 1 := by rw [hv_eq]; exact mem_closedBall_zero_iff.mp q.2.2
      have hpc2_le : ‖pc.2‖ ≤ 2 * ρ_base := fplus_polarCollarMap_snd_norm_le hρ0 hsgn hv_le
      set ut := (euc4ToEuc2Prod ztw).1
      have hut_lo : 1 - η / 8 ≤ ‖ut‖ := by
        dsimp [ut, ztw]; rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hge
      have hut_le : ‖ut‖ ≤ 1 := by
        dsimp [ut, ztw]; rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact mem_closedBall_zero_iff.mp q.1.2
      have hgt : 1 - η / 2 < ‖ut‖ := by linarith
      have hpc1_eq : pc.1 = ((‖ut‖ - ρ_base * Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8)) / ‖ut‖) •
          euc2ToComplex_A9 ut := by
        change (p1bStep3_polarCollarMap η ρ_base sgn ztw).1 = _
        rw [p1bStep3_polarCollarMap_eq_outer hgt]
        simp [p1bStep3_radNorm2D, p1bStep3_collarChi_one hη0 hut_lo, ut]
      have hcos_pos : 0 ≤ Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod ztw).2 1 / 8)
        have hv1 : |(euc4ToEuc2Prod ztw).2 1| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod ztw).2 (1 : Fin 2)).trans hv_le
        have h2 : ((euc4ToEuc2Prod ztw).2 1) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith only [hv1, abs_nonneg ((euc4ToEuc2Prod ztw).2 1)]
        nlinarith only [h1, h2]
      have hcos_le : Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8) ≤ 1 := Real.cos_le_one _
      let udir : ℂ := (‖ut‖⁻¹ : ℝ) • euc2ToComplex_A9 ut
      have hudir1 : ‖udir‖ = 1 := by
        dsimp only [udir]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith only [hut_lo, hη1])),
          LinearIsometryEquiv.norm_map, inv_mul_cancel₀ (by linarith only [hut_lo, hη1])]
      have hpc_th : pc ∈ Metric.thickening ε_bdy attachingCircle := by
        refine Metric.mem_thickening_iff.mpr ⟨(udir, 0), attachingCircle_iff.mpr ⟨hudir1, rfl⟩, ?_⟩
        rw [Prod.dist_eq, max_lt_iff]
        constructor
        · rw [dist_eq_norm, hpc1_eq]
          have hsub : ((‖ut‖ - ρ_base * Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8)) / ‖ut‖) • euc2ToComplex_A9 ut -
              udir = ((‖ut‖ - ρ_base * Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8) - 1) / ‖ut‖) • euc2ToComplex_A9 ut := by
            dsimp only [udir]; rw [← sub_smul]; congr 1; ring
          have hρcos_nn : 0 ≤ ρ_base * Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8) := mul_nonneg hρ0.le hcos_pos
          have hρcos_le : ρ_base * Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8) ≤ ρ_base := by nlinarith only [hρ0, hcos_le]
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith only [hut_lo, hη1] : 0 < ‖ut‖),
            LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith only [hut_lo, hη1] : ‖ut‖ ≠ 0),
            abs_of_nonpos (by linarith only [hut_le, hρcos_nn])]
          linarith only [hut_lo, hη_ebdy, hρ_ebdy, hρcos_le, hεbdy_pos]
        · rw [dist_zero_right]; linarith only [hpc2_le, hρ_ebdy, hεbdy_pos]
      have hpc_vg := hεbdy_thick hpc_th
      refine ⟨hpc_vg.1.2.1, hpc_vg.2, fun hq_ne ⟨x, hxR, hEq⟩ => ?_⟩
      have hx_eq : x = g_att.chart pc := hΦ_inj (hr₆_W hxR) hpc_vg.1.2.1 hEq
      rw [hx_eq] at hxR
      rcases hxR with hx_surf | hx_cap
      · -- `g_att.chart pc ∈ r₆.surface.image` forces `pc.2 = 0`, contradicting `q.2.1 ≠ 0`!
        have hρcos_nn : 0 ≤ ρ_base * Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8) := mul_nonneg hρ0.le hcos_pos
        have hρcos_le : ρ_base * Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8) ≤ ρ_base := by nlinarith only [hρ0, hcos_le]
        have hpc1_norm : ‖pc.1‖ = ‖ut‖ - ρ_base * Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8) := by
          rw [hpc1_eq, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith only [hut_lo, hη1, hρ_eta4, hρcos_le]) (by linarith only [hut_lo, hη1])),
            LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith only [hut_lo, hη1])]
        have hpc1_pd : pc.1 ∈ r₆.surface.sites.puncturedDisk := by
          refine ⟨mem_closedUnitDisk_iff.mpr (by linarith only [hpc1_norm, hut_le, hρcos_nn]), fun hmem => ?_⟩
          rcases mem_iUnion₂.mp hmem with ⟨p_s, hp_s, hpin⟩
          rw [ScaledDisk.mem_image_iff, mem_ball_zero_iff] at hpin
          have hinv : p_s.inverse.parametrize pc.1 = (p_s.radius⁻¹ : ℝ) • (pc.1 - p_s.center) := by
            change (-p_s.radius⁻¹) • p_s.center + p_s.radius⁻¹ • pc.1 = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p_s.radius_pos.le)] at hpin
          have hdist : ‖pc.1 - p_s.center‖ < p_s.radius := by
            have := mul_lt_mul_of_pos_left hpin p_s.radius_pos
            rwa [← mul_assoc, mul_inv_cancel₀ p_s.radius_pos.ne', one_mul, mul_one] at this
          have htri : ‖pc.1‖ ≤ ‖pc.1 - p_s.center‖ + ‖p_s.center‖ := by
            have := norm_add_le (pc.1 - p_s.center) p_s.center; simpa using this
          linarith [hη_sites p_s hp_s, p_s.radius_pos]
        rcases hx_surf with ⟨s, hs, hsEq⟩
        have hsrc1 := htube_sub (a := (s, 0)) ⟨hU_sub hs, mem_ball_self hρtube_pos⟩
        have hsrc2 := htube_sub (a := (r₆.surface.sites.planeInclusion pc.1, pc.2))
          ⟨hU_sub (r₆.surface.sites.plane_mem_surface hpc1_pd), mem_ball_zero_iff.mpr (by linarith)⟩
        have hpEq := e_r.injOn hsrc1.1 hsrc2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hsEq)
        have hpc2_0 : pc.2 = 0 := (congrArg Prod.snd hpEq).symm
        exact fplus_polarCollarMap_snd_ne_zero hρ0 hsgn hv_le (hv_eq ▸ hq_ne) hpc2_0
      · rcases hx_cap with ⟨_, p_s, hp_s, hpin⟩
        exact hpc_vg.1.2.2 (mem_iUnion₂.mpr ⟨p_s, hp_s, hpin.1⟩)
    -- Glue `C_sh` into `S₆` via `p1bStep3_p181_glue_detourCap`!
    let r_lo : ℝ := max (max (3 / 4 : ℝ) r_col_sh) (max (1 - η / 8) (1 - η_col))
    have hrlo_34 : 3 / 4 ≤ r_lo := (le_max_left _ _).trans (le_max_left _ _)
    have hrlo_col : r_col_sh ≤ r_lo := (le_max_right _ _).trans (le_max_left _ _)
    have hrlo_eta : 1 - η / 8 ≤ r_lo := (le_max_left _ _).trans (le_max_right _ _)
    have hrlo_etacol : 1 - η_col ≤ r_lo := (le_max_right _ _).trans (le_max_right _ _)
    have hrlo_lt : r_lo < 1 := max_lt (max_lt (by norm_num) hrcol_lt) (max_lt (by linarith) (by linarith))
    obtain ⟨C_out, hCout_rng, hCout_open, hCout_sub⟩ :=
      p1bStep3_p181_glue_detourCap S₆ hα₀0 hα₀200 hρ₀0 hρ₀_sin hα₀abs hα₀16 hρ₀32 C_sh
        hrcol_lt hCsh_col hrlo_col hrlo_34 hrlo_lt hCsh_open_b
    have hCsh_zones : ∀ y ∈ Set.range C_sh.disc.framing,
        y ∈ Φ '' closure O_v ∪ K_ext ∨
        ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ (g_att.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))) := by
      intro y hy
      rcases hCsh_rng hy with (hTh | hCB) | hV
      · rcases hS₆_twoZone y (S₆.subStage_thickening_subset hα₀abs hρ₀0 hρ₀32 hTh) with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩ | hcol
        · exact Or.inl (Or.inl ⟨_, subset_closure (hρV_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩).1, rfl⟩)
        · exact Or.inr hcol
      · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
        rcases hCB_rng j hj with hK | ⟨x, hx, rfl⟩
        · exact Or.inl (Or.inr hK)
        · exact Or.inl (Or.inl ⟨x, subset_closure hx, rfl⟩)
      · rcases hV.1 with ⟨x, hx, rfl⟩
        exact Or.inl (Or.inl ⟨x, subset_closure hx, rfl⟩)
    refine ⟨C_out, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩
      rw [hb_eq q]
      exact ⟨_, (hCol_props q.1 (by rw [mem_sphere_zero_iff_norm.mp q.2]; linarith)).1, rfl⟩
    · rw [Set.disjoint_left]; intro y hyG hyZ
      have hyC : y ∈ Set.range C_out.disc.framing := by
        rcases hyG with ⟨q, rfl⟩ | hyC
        · exact ⟨q.1, C_out.disc.agrees_boundary q⟩
        · exact hyC
      rcases hyC with ⟨p, rfl⟩
      rcases hCout_rng p with hIn | ⟨q, hq_lo, _, hqEq⟩
      · exact Set.disjoint_left.mp hCsh_disj_r6Z hIn (Or.inr hyZ)
      · rw [hqEq, hS₆_col q (hrlo_etacol.trans hq_lo)] at hyZ
        exact (hCol_props q (hrlo_eta.trans hq_lo)).2.1 hyZ
    · rintro _ ⟨q, rfl⟩
      exact Or.inr ⟨q.1, by rw [mem_sphere_zero_iff_norm.mp q.2]; linarith, hb_eq q⟩
    · rintro _ ⟨p, rfl⟩
      rcases hCout_rng p with hIn | ⟨q, hq_lo, _, hqEq⟩
      · exact hCsh_zones _ hIn
      · exact Or.inr ⟨q, hrlo_eta.trans hq_lo, hqEq.trans (hS₆_col q (hrlo_etacol.trans hq_lo))⟩
    · rintro _ ⟨p, hp, rfl⟩
      rcases hCout_open p (mem_ball_zero_iff.mp hp) with hIn | ⟨q, hq_lo, hq_lt1, hqEq⟩
      · rcases hCsh_zones _ (image_subset_range _ _ hIn) with hK | ⟨q, hq_ge, hqEq⟩
        · exact Or.inl hK
        · refine Or.inr ⟨q, hq_ge, ?_, hqEq⟩
          by_contra hge1
          have hq1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp hge1)
          have hmem_b : C_out.disc.framing p ∈ Set.range b.map :=
            ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩, (hb_eq ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩).trans hqEq.symm⟩
          exact Set.disjoint_left.mp hCsh_open_b hIn hmem_b
      · exact Or.inr ⟨q, hrlo_eta.trans hq_lo, hq_lt1, hqEq.trans (hS₆_col q (hrlo_etacol.trans hq_lo))⟩
    · intro α ρ_s hα0 hα hρs0 hρs
      have hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
      have hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
      rw [hT_supp_eq, Set.disjoint_left]
      intro y hyG hyR
      have hyC : y ∈ Set.range (C_out.subCap hα16 hρs0 hρ32).disc.framing := by
        rcases hyG with ⟨q, rfl⟩ | hyC
        · exact ⟨q.1, (C_out.subCap hα16 hρs0 hρ32).disc.agrees_boundary q⟩
        · exact hyC
      rcases hCout_sub hα0 hα16 hρs0 hρs y hyC with hIn | ⟨q, hq_lo, hq_vne, hqEq⟩
      · exact Set.disjoint_left.mp hCsh_disj_r6Z hIn (Or.inl hyR)
      · rw [hqEq, hS₆_col q (hrlo_etacol.trans hq_lo)] at hyR
        exact (hCol_props q (hrlo_eta.trans hq_lo)).2.2 hq_vne hyR
  · -- Empty sites (`r₆.surface.sites.sites = ∅`): use `p1bStep3_p181_noSites_cap_lift` directly!
    have hempty : r₆.surface.sites.sites = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hR6_eq_surf : r₆.support = r₆.surface.image := by
      apply Subset.antisymm _ subset_union_left
      rintro x (hx | ⟨_, p, hp, _⟩)
      · exact hx
      · rw [hempty] at hp; exact hp.elim
    have hZfull_eq_Za : Z_full = Z_avoid := by
      apply Subset.antisymm _ subset_union_left
      rintro y (hZa | hyH)
      · exact hZa
      · rcases mem_iUnion.mp hyH with ⟨o, _⟩
        exact ((r₆.surface.no_ports hempty).false o.1).elim
    refine ⟨min (1 / 4 : ℝ) (2 * ε_bdy), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans (by norm_num), fun {η} hη0 hη_lt => ?_⟩
    have hη1 : η < 1 / 2 := lt_of_lt_of_le (lt_of_lt_of_le hη_lt (min_le_left _ _)) (by norm_num)
    have hη_ebdy : η < 2 * ε_bdy := lt_of_lt_of_le hη_lt (min_le_right _ _)
    have hns := surface_of_no_sites hempty
    let K_s0 : Set complexTwoSpace :=
      r₆.surface.chart '' ((r₆.surface.sites.planeInclusion '' closedBall (0 : ℂ) (1 - η / 8)) ×ˢ ({(0 : ℂ)} : Set ℂ))
    have hKs_sub : r₆.surface.sites.planeInclusion '' closedBall (0 : ℂ) (1 - η / 8) ⊆ r₆.surface.sites.surface := by
      rintro _ ⟨z, hz, rfl⟩
      have hz_cl : z ∈ closedUnitDisk := mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith))
      exact r₆.surface.sites.plane_mem_surface (hns.2.1.symm ▸ hz_cl)
    have hKs_cpt : IsCompact (r₆.surface.sites.planeInclusion '' closedBall (0 : ℂ) (1 - η / 8)) :=
      (isCompact_closedBall (0 : ℂ) (1 - η / 8)).image_of_continuousOn
        (r₆.surface.sites.diffeoOn_planeInclusion.cont.mono fun z hz =>
          r₆.surface.sites.puncturedDisk_subset_chart
            (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith))))
    have hKs0_cpt : IsCompact K_s0 :=
      (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
        (r₆.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
    have hKs0_sub_U : K_s0 ⊆ U_box := by
      rintro _ ⟨⟨_, w⟩, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      refine hUbox_sub (Or.inl ⟨⟨_, hKs_sub ⟨z, hz, rfl⟩, rfl⟩, ?_⟩)
      rintro ⟨w₁, hw₁, hEq⟩
      obtain ⟨hw₁_1, hw₁_2⟩ := attachingCircle_iff.mp hw₁
      have hz_s : r₆.surface.sites.planeInclusion z ∈ r₆.surface.sites.surface := hKs_sub ⟨z, hz, rfl⟩
      have hw_s : r₆.surface.sites.planeInclusion w₁.1 ∈ r₆.surface.sites.surface :=
        r₆.surface.sites.plane_mem_surface (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr hw₁_1.le)
      have hsrc1 := htube_sub (a := (r₆.surface.sites.planeInclusion w₁.1, 0)) ⟨hU_sub hw_s, mem_ball_self hρtube_pos⟩
      have hsrc2 := htube_sub (a := (r₆.surface.sites.planeInclusion z, 0)) ⟨hU_sub hz_s, mem_ball_self hρtube_pos⟩
      have hEq' : r₆.surface.chart (r₆.surface.sites.planeInclusion w₁.1, 0) =
          r₆.surface.chart (r₆.surface.sites.planeInclusion z, 0) := by
        rw [FramedSurface.attachingBoundary_eq, HandleSites.thickenedBase] at hEq
        simpa [Prod.map, hw₁_2] using hEq
      have hpEq := e_r.injOn hsrc1.1 hsrc2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hEq')
      have hzEq := r₆.surface.sites.diffeoOn_planeInclusion.injOn
        (r₆.surface.sites.puncturedDisk_subset_chart (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr hw₁_1.le))
        (r₆.surface.sites.puncturedDisk_subset_chart
          (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith))))
        (congrArg Prod.fst hpEq)
      have hz_le : ‖z‖ ≤ 1 - η / 8 := mem_closedBall_zero_iff.mp hz
      rw [← hzEq, hw₁_1] at hz_le; linarith
    obtain ⟨O_v, hOv_o, hKs0_Ov, hOv_cl_cpt, hOv_cl_sub⟩ :=
      p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_sub_U
    obtain ⟨ρ_V, hρV_pos, hρV_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (subset_union_left.trans hr₆_W)
        hKs_cpt hKs_sub hOv_o hKs0_Ov
    have hOZ_open : IsOpen (W ∩ Φ ⁻¹' Z_fullᶜ) :=
      hΦ_cd.continuousOn.isOpen_inter_preimage hWo hZfull_cl.isOpen_compl
    have hOZ_sub : r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W ∩ Φ ⁻¹' Z_fullᶜ := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
      refine ⟨hr₆_W (subset_union_left ⟨s, hs, rfl⟩), ?_⟩
      rw [hZfull_eq_Za]
      exact Set.disjoint_right.mp hZ_disj_r6 ⟨_, subset_union_left ⟨s, hs, rfl⟩, rfl⟩
    obtain ⟨ρ_za, hρza_pos, hρza_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (subset_union_left.trans hr₆_W)
        r₆.surface.sites.isCompact_surface Subset.rfl hOZ_open hOZ_sub
    obtain ⟨ρ_cap, _, hρcap_pos, _, _, hCap⟩ :=
      p1bStep3_p181_noSites_cap_lift r₆.surface hempty hWo hΦ_cd hΦ_bij hΦ_inj
        (subset_union_left.trans hr₆_W) hW_K hη0 hη1
    let ρ_max : ℝ := min ρ_cap (min ρ_V (min ρ_za (min (ε_bdy / 8) (η / 4))))
    have hρmax_pos : 0 < ρ_max :=
      lt_min hρcap_pos (lt_min hρV_pos (lt_min hρza_pos (lt_min (by positivity) (by positivity))))
    refine ⟨ρ_max, closure O_v, ∅, hρmax_pos, hOv_cl_cpt, hOv_cl_sub, isCompact_empty, empty_subset _,
      fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
    have hρ_cap : ρ_base < ρ_cap := lt_of_lt_of_le hρ_lt (min_le_left _ _)
    have hρ_V : ρ_base < ρ_V := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _))
    have hρ_za : ρ_base < ρ_za := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hρ_eta4 : ρ_base < η / 4 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    obtain ⟨C, _, hC_W, hC_tube, hC_eq, hC_sub⟩ :=
      hCap ρ_base hρ0 hρ_cap hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
    have hC_zone : ∀ p : StandardHandle,
        C.disc.framing p ∈ Φ '' closure O_v ∪ (∅ : Set M) ∨
        (1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          C.disc.framing p = Φ (g_att.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) := fun p => by
      by_cases hge : 1 - η / 8 ≤ ‖(p.1 : Euc2)‖
      · exact Or.inr ⟨hge, hC_eq p⟩
      · push Not at hge
        left; left
        rw [hC_eq p]
        set pc := p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))
        have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn (by linarith)
          (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
          (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
          (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
        have hpc1_le : ‖pc.1‖ ≤ 1 - η / 8 := by
          have h1 := hbd.1; rw [hTW_norm] at h1
          exact (show ‖pc.1‖ ≤ ‖(p.1 : Euc2)‖ by simpa [pc, handleToEuc4] using h1).trans hge.le
        exact ⟨_, subset_closure (hρV_sub ⟨(r₆.surface.sites.planeInclusion pc.1, pc.2),
          ⟨⟨pc.1, mem_closedBall_zero_iff.mpr hpc1_le, rfl⟩, mem_closedBall_zero_iff.mpr (hbd.2.1.trans (by linarith))⟩, rfl⟩), rfl⟩
    refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩; rw [← C.disc.agrees_boundary q]; exact hC_W ⟨q.1, rfl⟩
    · rw [Set.disjoint_left]; intro y hyG hyZ
      have hyC : y ∈ Set.range C.disc.framing := by
        rcases hyG with ⟨q, rfl⟩ | hyC
        · exact ⟨q.1, C.disc.agrees_boundary q⟩
        · exact hyC
      rcases hC_tube hyC with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
      exact (hρza_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩).2 hyZ
    · rintro _ ⟨q, rfl⟩
      exact Or.inr ⟨q.1, by rw [mem_sphere_zero_iff_norm.mp q.2]; linarith, hb_eq q⟩
    · rintro _ ⟨p, rfl⟩
      rcases hC_zone p with hK | ⟨hge, hEq⟩
      · exact Or.inl hK
      · exact Or.inr ⟨p, hge, hEq⟩
    · rintro _ ⟨p, hp, rfl⟩
      rcases hC_zone p with hK | ⟨hge, hEq⟩
      · exact Or.inl hK
      · exact Or.inr ⟨p, hge, mem_ball_zero_iff.mp hp, hEq⟩
    · intro α ρ_s hα0 hα hρs0 hρs
      have hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
      have hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
      rw [hT_supp_eq, hR6_eq_surf, Set.disjoint_left]
      intro y hyG hyS
      have hyC : y ∈ Set.range (C.subCap hα16 hρs0 hρ32).disc.framing := by
        rcases hyG with ⟨q, rfl⟩ | hyC
        · exact ⟨q.1, (C.subCap hα16 hρs0 hρ32).disc.agrees_boundary q⟩
        · exact hyC
      exact Set.disjoint_left.mp (hC_sub hα0 hα16 hρs0 hρs) hyC hyS

end Stage6ModeIIDetour

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181_grope2_parallelCap_to_polarSub
#print axioms Poincare4DModern.Core.p1bStep3_p181_stage6_outerDetour_coreSpec
