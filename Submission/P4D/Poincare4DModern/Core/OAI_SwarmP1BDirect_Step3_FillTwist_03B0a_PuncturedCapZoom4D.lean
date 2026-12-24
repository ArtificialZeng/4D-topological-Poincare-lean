import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorSphere4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Punctured-Meridian + Contraction Cap Gluing with Explicit Zoom
(`OAI_SwarmP1BDirect_Step3_FillTwist_03B0a_PuncturedCapZoom4D`)

Thin surgical wrapper around `exists_punctured_merid_contr_cap_ST` exporting the explicit
zoom witness `∃ (a_z : ℝ) (ha_z : 1 ≤ a_z), D_cz = D_contr.radZoom ha_z`, needed to track
exact cross-intersections `D ∩ D_contr` inside Zone 3a without any collar-gap ambiguity.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Topology Manifold ContDiff BigOperators

section PuncturedMeridContrCapZoom

set_option maxHeartbeats 1600000 in
/-- **Punctured-Meridian + Contraction Cap Gluing (`exists_punctured_merid_contr_cap_ST`)**:
Given:
- `D_merid : SmoothCap4D b_merid` (globally injective on `StandardHandle`),
- `D_contr : SmoothCap4D b_merid` (open interior disjoint from `D_merid`'s open interior,
  transverse, finite, triple-free, balanced `discSelfInterSignSum orient D_contr.disc = 0`),
- `ρ₀ ∈ (0, 1/4]` and `ε_g ∈ {1, -1}`,
- an open seam room `V_seam ⊇ range b_merid.map` disjoint from `K` and from a compact set `A_seam`,

glues `D_contr` (radially zoomed to be collar-injective on `{1/2 ≤ ‖z‖ ≤ 1}`) onto the circle-inverted
punctured meridian `D_merid \ B(0, ρ₀)` along `‖z‖ = 1` via `glueSmooth4DAlongSeamWithInner_injOn`,
then rescales `u = ρ₀ • z` to produce `F_cap : Euc4 → M` on the open cylinder
`U_cap = {y | ‖y.1‖ < 9/8 ∧ ‖y.2‖ < 1}` with exact outer match on `{3/2 * ρ₀ ≤ ‖u‖ < 9/8}`
(matching `D_merid` inverted across `∂B(0, ρ₀)`), exact inner match on `{‖u‖ ≤ (1 - δ_s) * ρ₀}`,
seam collar injectivity, and exact zero-sum self-intersections strictly inside `{‖u‖ < (1/2) * ρ₀}`! -/
theorem p1bStep3_exists_punctured_merid_contr_cap_with_zoom
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_merid : FramedDiskBoundary M K}
    (D_merid : SmoothCap4D b_merid)
    (hM_inj_col_core : ∀ p q : StandardHandle,
      (2 / 3 ≤ ‖(p.1 : Euc2)‖ ∨ (p.2 : Euc2) = 0) →
      (2 / 3 ≤ ‖(q.1 : Euc2)‖ ∨ (q.2 : Euc2) = 0) →
      D_merid.disc.framing p = D_merid.disc.framing q → p = q)
    (D_contr : SmoothCap4D b_merid)
    (hC_disj_M : Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
    (hC_transv : ∀ x y : ClosedD2, x ≠ y → D_contr.disc.core x = D_contr.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_contr.disc) (discCoreMap4D D_contr.disc) x.1 y.1 ≠ 0)
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite)
    (hC_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_contr.disc.core x = D_contr.disc.core y → D_contr.disc.core x ≠ D_contr.disc.core z)
    (hC_bal : discSelfInterSignSum orient D_contr.disc = 0)
    {ρ₀ ε_g : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1 / 4) (hε_g : ε_g = 1 ∨ ε_g = -1)
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bdy : Set.range b_merid.map ⊆ V_seam) (hVseam_K : Disjoint V_seam K) :
    ∃ (δ_s : ℝ) (F_cap : Euc4 → M) (D_cz : SmoothCap4D b_merid),
      0 < δ_s ∧ δ_s ≤ 1 / 8 ∧
      (∃ (a_z : ℝ) (ha_z : 1 ≤ a_z), D_cz = D_contr.radZoom ha_z) ∧
      Set.range D_cz.disc.framing = Set.range D_contr.disc.framing ∧
      Set.range D_cz.disc.core = Set.range D_contr.disc.core ∧
      (∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ → D_cz.disc.framing p = D_cz.disc.framing q → p = q) ∧
      (∀ x y : ClosedD2, x ≠ y → D_cz.disc.core x = D_cz.disc.core y →
        ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2 ∧
        manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc) (discCoreMap4D D_cz.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_cz.disc.core p.1 = D_cz.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_cz.disc.core x = D_cz.disc.core y → D_cz.disc.core x ≠ D_cz.disc.core z) ∧
      discSelfInterSignSum orient D_cz.disc = 0 ∧
      let U_cap : Set Euc4 := {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ < 9 / 8 ∧ ‖(euc4ToEuc2Prod y).2‖ < 1}
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_cap U_cap ∧
      (∀ y ∈ U_cap, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_cap y) ∘ F_cap) y)) ∧
      (∀ y ∈ U_cap, ‖(euc4ToEuc2Prod y).1‖ ≤ 1 → F_cap y ∉ K) ∧
      (∀ y : Euc4, ‖(euc4ToEuc2Prod y).1‖ ≤ (1 - δ_s) * ρ₀ → ‖(euc4ToEuc2Prod y).2‖ < 1 →
        F_cap y = D_cz.disc.extMap (euc2ProdToEuc4 (ρ₀⁻¹ • (euc4ToEuc2Prod y).1,
          normalTubeSignCLE ε_g hε_g (euc4ToEuc2Prod y).2))) ∧
      (∀ y : Euc4, (5 / 4 : ℝ) * ρ₀ ≤ ‖(euc4ToEuc2Prod y).1‖ → ‖(euc4ToEuc2Prod y).1‖ < 9 / 8 →
        ‖(euc4ToEuc2Prod y).2‖ < 1 →
        F_cap y = D_merid.disc.extMap (euc2ProdToEuc4 (ρ₀ • circleInv2D (euc4ToEuc2Prod y).1,
          normalTubeSignCLE ε_g hε_g (euc4ToEuc2Prod y).2))) ∧
      (∀ y : Euc4, (1 - δ_s) * ρ₀ ≤ ‖(euc4ToEuc2Prod y).1‖ → ‖(euc4ToEuc2Prod y).1‖ ≤ ρ₀ →
        ‖(euc4ToEuc2Prod y).2‖ ≤ 3 / 4 → F_cap y ∈ V_seam) ∧
      (∀ y : Euc4, ρ₀ ≤ ‖(euc4ToEuc2Prod y).1‖ → ‖(euc4ToEuc2Prod y).1‖ ≤ (5 / 4 : ℝ) * ρ₀ →
        ‖(euc4ToEuc2Prod y).2‖ ≤ 3 / 4 →
        F_cap y ∈ D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) ∧
      Set.InjOn (fun u : Euc2 => F_cap (euc2ProdToEuc4 (u, 0)))
        {u : Euc2 | (1 / 2 : ℝ) * ρ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ∧
      Disjoint
        (F_cap '' {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ < (1 / 2 : ℝ) * ρ₀ ∧ ‖(euc4ToEuc2Prod y).2‖ ≤ 3 / 4})
        (F_cap '' {y : Euc4 | (1 / 2 : ℝ) * ρ₀ ≤ ‖(euc4ToEuc2Prod y).1‖ ∧
          ‖(euc4ToEuc2Prod y).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod y).2‖ ≤ 3 / 4}) ∧
      (F_cap '' {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod y).2‖ ≤ 3 / 4} ⊆
        Set.range D_contr.disc.framing ∪ Set.range D_merid.disc.framing ∪ V_seam) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  -- Step 1: Radially zoom `D_contr` so it is collar-injective on `{1/2 ≤ ‖z‖ ≤ 1}`!
  obtain ⟨a_z, ha_z, hCz_col, hCz_tr, hCz_fin, hCz_nt⟩ :=
    D_contr.exists_collar_inj_half orient hC_transv hC_fin hC_nt
  let D_cz : SmoothCap4D b_merid := D_contr.radZoom ha_z
  have hCz_rng : Set.range D_cz.disc.framing = Set.range D_contr.disc.framing :=
    D_contr.radZoom_range_eq ha_z
  have hCz_open : D_cz.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    D_contr.radZoom_open_eq ha_z
  have hCz_core_rng : Set.range D_cz.disc.core = Set.range D_contr.disc.core := by
    ext y; constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨radZoom2D a_z u.1, mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha_z u.1).mpr
        (mem_closedBall_zero_iff.mp u.2))⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      have hlt_a : (a_z - 1) * ‖(u : Euc2)‖ ^ 2 < a_z := by
        have h1 : ‖(u : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
        have hsq : ‖(u : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u : Euc2)]
        nlinarith [ha_z, mul_nonneg (sub_nonneg.mpr ha_z) (sub_nonneg.mpr hsq)]
      refine ⟨⟨radZoomInv2D a_z u.1, mem_closedBall_zero_iff.mpr ?_⟩, ?_⟩
      · rw [← radZoom2D_norm_le_one_iff ha_z, radZoom2D_rightInv ha_z hlt_a]
        exact mem_closedBall_zero_iff.mp u.2
      · change D_cz.disc.framing (⟨radZoomInv2D a_z u.1, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = D_contr.disc.core u
        rw [← D_cz.disc.extMap_eq (⟨radZoomInv2D a_z u.1, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩)]
        change D_contr.disc.extMap (euc2ProdToEuc4 (radZoom2D a_z (euc4ToEuc2Prod (euc2ProdToEuc4 (radZoomInv2D a_z u.1, 0))).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 (radZoomInv2D a_z u.1, 0))).2)) = D_contr.disc.core u
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, radZoom2D_rightInv ha_z hlt_a]
        dsimp only
        exact D_contr.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hCz_dp_lt : ∀ x y : ClosedD2, x ≠ y → D_cz.disc.core x = D_cz.disc.core y →
      ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2 := fun x y hxy hEq => by
    constructor
    · by_contra hge
      have := hCz_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) (y, ⟨0, mem_closedBall_self zero_le_one⟩)
        (not_lt.mp hge) hEq
      exact hxy (Prod.mk.inj this).1
    · by_contra hge
      have := hCz_col (y, ⟨0, mem_closedBall_self zero_le_one⟩) (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        (not_lt.mp hge) hEq.symm
      exact hxy (Prod.mk.inj this).1.symm
  have hC_ord_fin : (orderedDPSet4D (discCoreMap4D D_contr.disc)).Finite := by
    refine (hC_fin.image (fun p : ClosedD2 × ClosedD2 => ((p.1 : Euc2), (p.2 : Euc2)))).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), ?_⟩, rfl⟩
    change D_contr.disc.framing (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩) =
      D_contr.disc.framing (⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [← D_contr.disc.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
      ← D_contr.disc.extMap_eq (⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact hEq
  have hCz_bal : discSelfInterSignSum orient D_cz.disc = 0 := by
    rw [D_contr.radZoom_signSum orient ha_z hC_ord_fin, hC_bal]
  -- Step 2: Shrink `V_seam` to `V_s ⊆ V_seam` disjoint from BOTH `D_cz`'s inner half `{‖u‖ ≤ 1/2}`
  -- AND `D_merid`'s inner disk `{‖u‖ ≤ 4/5}`!
  let K_cz_in : Set M := D_cz.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 / 2}
  have hKcz_cpt : IsCompact K_cz_in :=
    (isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact.image
      D_cz.disc.framing.continuous
  let K_M_in : Set M := D_merid.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 4 / 5}
  have hKM_cpt : IsCompact K_M_in :=
    (isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact.image
      D_merid.disc.framing.continuous
  let V_s : Set M := (V_seam ∩ K_cz_inᶜ) ∩ K_M_inᶜ
  have hVs_open : IsOpen V_s := (hVseam_open.inter hKcz_cpt.isClosed.isOpen_compl).inter hKM_cpt.isClosed.isOpen_compl
  have hVs_bdy : Set.range b_merid.map ⊆ V_s := fun y hy => by
    refine ⟨⟨hVseam_bdy hy, ?_⟩, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' : ‖(p.1 : Euc2)‖ ≤ 1 / 2 := hp
      exact Set.disjoint_left.mp D_cz.open_disj_bdy ⟨p, mem_ball_zero_iff.mpr (by linarith), rfl⟩ hy
    · rintro ⟨p, hp, rfl⟩
      have hp' : ‖(p.1 : Euc2)‖ ≤ 4 / 5 := hp
      exact Set.disjoint_left.mp D_merid.open_disj_bdy ⟨p, mem_ball_zero_iff.mpr (by linarith), rfl⟩ hy
  -- Step 3: Define `F_in` (`D_cz`) and `F_out` (`D_merid ∘ circleInv2D`) on `z`-coordinates (seam at `‖z‖ = 1`)!
  let T_sig : Euc4 ≃L[ℝ] Euc4 :=
    euc4ProdCLE.trans (((ContinuousLinearEquiv.refl ℝ Euc2).prodCongr (normalTubeSignCLE ε_g hε_g)).trans euc4ProdCLE.symm)
  let F_in : Euc4 → M := D_cz.disc.extMap ∘ T_sig
  let inv4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (circleInv2D (euc4ToEuc2Prod z).1, normalTubeSignCLE ε_g hε_g (euc4ToEuc2Prod z).2)
  let F_out : Euc4 → M := D_merid.disc.extMap ∘ inv4
  obtain ⟨U_cz_bij, hUcz_open, hUcz_sub, hUcz_bij⟩ := D_cz.exists_open_bij_nhds
  obtain ⟨U_M_bij, hUM_open, hUM_sub, hUM_bij⟩ := D_merid.exists_open_bij_nhds
  let Uin : Set Euc4 := T_sig ⁻¹' U_cz_bij
  have hUin_open : IsOpen Uin := hUcz_open.preimage T_sig.continuous
  let Uout : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ inv4 ⁻¹' U_M_bij
  have hinv4_cd : ContDiffOn ℝ ∞ inv4 {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((contDiffOn_circleInv2D.comp euc4FstCLM.contDiff.contDiffOn (fun _ hz => hz)).prodMk
        ((normalTubeSignCLE ε_g hε_g).contDiff.comp euc4SndCLM.contDiff).contDiffOn)
  have hUout_open : IsOpen Uout :=
    hinv4_cd.continuousOn.isOpen_inter_preimage (isOpen_ne.preimage euc4FstCLM.continuous) hUM_open
  have hFin_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in Uin :=
    (D_cz.disc.contMDiff_extMap.comp T_sig.contDiff.contMDiff).contMDiffOn
  have hFin_bij : ∀ z ∈ Uin, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in z) ∘ F_in) z) := fun z hz => by
    let e := chartAt Euc4 (F_in z)
    have hD_cd : ContDiffAt ℝ ∞ (e ∘ D_cz.disc.extMap) (T_sig z) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (T_sig z) D_cz.disc.contMDiff_extMap.contMDiffAt)
    have hD_diff : DifferentiableAt ℝ (e ∘ D_cz.disc.extMap) (T_sig z) := hD_cd.differentiableAt (by simp)
    have hc : e ∘ F_in = (e ∘ D_cz.disc.extMap) ∘ T_sig := rfl
    rw [hc, fderiv_comp z hD_diff T_sig.differentiableAt, T_sig.hasFDerivAt.fderiv]
    exact (hUcz_bij (T_sig z) hz).comp T_sig.bijective
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out Uout :=
    D_merid.disc.contMDiff_extMap.comp_contMDiffOn (hinv4_cd.mono inter_subset_left).contMDiffOn
  have hinv4_bij : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ≠ 0 → Function.Bijective (fderiv ℝ inv4 z) := fun z hz => by
    have hO : IsOpen {x : Euc2 | x ≠ 0} := isOpen_ne
    have hci : DifferentiableAt ℝ circleInv2D (euc4ToEuc2Prod z).1 :=
      (contDiffOn_circleInv2D.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hfst : HasFDerivAt (fun x : Euc4 => (euc4ToEuc2Prod x).1) euc4FstCLM z := euc4FstCLM.hasFDerivAt
    have hsnd : HasFDerivAt (fun x : Euc4 => (euc4ToEuc2Prod x).2) euc4SndCLM z := euc4SndCLM.hasFDerivAt
    have hd1 : HasFDerivAt (circleInv2D ∘ fun x : Euc4 => (euc4ToEuc2Prod x).1)
        ((fderiv ℝ circleInv2D (euc4ToEuc2Prod z).1).comp euc4FstCLM) z :=
      hci.hasFDerivAt.comp z hfst
    have hd2 : HasFDerivAt ((normalTubeSignCLE ε_g hε_g : Euc2 → Euc2) ∘ fun x : Euc4 => (euc4ToEuc2Prod x).2)
        ((normalTubeSignCLE ε_g hε_g : Euc2 →L[ℝ] Euc2).comp euc4SndCLM) z :=
      (normalTubeSignCLE ε_g hε_g).hasFDerivAt.comp z hsnd
    have hfd : HasFDerivAt inv4
        (euc2ProdToEuc4CLM.comp (((fderiv ℝ circleInv2D (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod
          ((normalTubeSignCLE ε_g hε_g : Euc2 →L[ℝ] Euc2).comp euc4SndCLM))) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z (hd1.prodMk hd2)
    rw [hfd.fderiv]
    have hprod_eq : ((fderiv ℝ circleInv2D (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod
        ((normalTubeSignCLE ε_g hε_g : Euc2 →L[ℝ] Euc2).comp euc4SndCLM) =
      ((fderiv ℝ circleInv2D (euc4ToEuc2Prod z).1).prodMap (normalTubeSignCLE ε_g hε_g : Euc2 →L[ℝ] Euc2)).comp
        (euc4ProdCLE : Euc4 →L[ℝ] (Euc2 × Euc2)) := by
      ext x <;> rfl
    rw [hprod_eq]
    exact euc4ProdCLE.symm.bijective.comp
      (((bijective_fderiv_circleInv2D hz).prodMap (normalTubeSignCLE ε_g hε_g).bijective).comp euc4ProdCLE.bijective)
  have hFout_bij : ∀ z ∈ Uout, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    let e := chartAt Euc4 (F_out z)
    have hD_cd : ContDiffAt ℝ ∞ (e ∘ D_merid.disc.extMap) (inv4 z) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 (F_out z)))).comp (inv4 z) D_merid.disc.contMDiff_extMap.contMDiffAt)
    have hD_diff : DifferentiableAt ℝ (e ∘ D_merid.disc.extMap) (inv4 z) := hD_cd.differentiableAt (by simp)
    have hi_diff : DifferentiableAt ℝ inv4 z :=
      (hinv4_cd.contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz.1)).differentiableAt (by simp)
    have hc : e ∘ F_out = (e ∘ D_merid.disc.extMap) ∘ inv4 := rfl
    rw [hc, fderiv_comp z hD_diff hi_diff]
    exact (hUM_bij (inv4 z) hz.2).comp (hinv4_bij z hz.1)
  -- Step 4: Verify hypotheses of `glueSmooth4DAlongSeamWithInner_injOn` at `‖z.1‖ = 1` with `ε₀ = 1/2`, `ρ = 1`!
  let K_in : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKin_cpt : IsCompact K_in := by
    have hcl : IsClosed K_in :=
      (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    refine Metric.isCompact_of_isClosed_isBounded hcl
      ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2)).subset fun z hz => ?_)
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4ToEuc2Prod]; ring
    nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]
  have hTsig_mem_handle : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      ∃ p : StandardHandle, T_sig z = handleToEuc4 p ∧ (p.1 : Euc2) = (euc4ToEuc2Prod z).1 := fun z h1 h2 =>
    ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1⟩,
      ⟨normalTubeSignCLE ε_g hε_g (euc4ToEuc2Prod z).2, by rw [mem_closedBall_zero_iff, normalTubeSignCLE_norm]; exact h2⟩),
     rfl, rfl⟩
  have hinv4_mem_handle : ∀ z : Euc4, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      ∃ p : StandardHandle, inv4 z = handleToEuc4 p ∧ (p.1 : Euc2) = circleInv2D (euc4ToEuc2Prod z).1 ∧
        (p.2 : Euc2) = normalTubeSignCLE ε_g hε_g (euc4ToEuc2Prod z).2 := fun z h1 h2 => by
    have hne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_pos_iff.mp (by linarith)
    refine ⟨(⟨circleInv2D (euc4ToEuc2Prod z).1, by
        rw [mem_closedBall_zero_iff, circleInv2D_norm hne, inv_le_one₀ (by linarith)]; exact h1⟩,
      ⟨normalTubeSignCLE ε_g hε_g (euc4ToEuc2Prod z).2, by rw [mem_closedBall_zero_iff, normalTubeSignCLE_norm]; exact h2⟩),
      rfl, rfl, rfl⟩
  have hKin_sub : K_in ⊆ Uin := fun z hz => by
    obtain ⟨p, hp, _⟩ := hTsig_mem_handle z hz.2.1 hz.2.2
    show T_sig z ∈ U_cz_bij; rw [hp]; exact hUcz_sub ⟨p, trivial, rfl⟩
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 1 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ Uout := fun z hz => by
    have hne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_pos_iff.mp (by linarith [hz.1])
    obtain ⟨p, hp, _, _⟩ := hinv4_mem_handle z hz.1 hz.2.2
    exact ⟨hne, by show inv4 z ∈ U_M_bij; rw [hp]; exact hUM_sub ⟨p, trivial, rfl⟩⟩
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 1 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    obtain ⟨p₁, hp₁, h1, _⟩ := hinv4_mem_handle z₁ hz₁.1 hz₁.2.2
    obtain ⟨p₂, hp₂, h2, _⟩ := hinv4_mem_handle z₂ hz₂.1 hz₂.2.2
    have hne1 : (euc4ToEuc2Prod z₁).1 ≠ 0 := norm_pos_iff.mp (by linarith [hz₁.1])
    have hne2 : (euc4ToEuc2Prod z₂).1 ≠ 0 := norm_pos_iff.mp (by linarith [hz₂.1])
    have hp1_ge : 2 / 3 ≤ ‖(p₁.1 : Euc2)‖ := by
      rw [h1, circleInv2D_norm hne1, show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
      exact (inv_le_inv₀ (by norm_num) (by linarith [hz₁.1])).mpr (by linarith [hz₁.2.1])
    have hp2_ge : 2 / 3 ≤ ‖(p₂.1 : Euc2)‖ := by
      rw [h2, circleInv2D_norm hne2, show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
      exact (inv_le_inv₀ (by norm_num) (by linarith [hz₂.1])).mpr (by linarith [hz₂.2.1])
    have hfEq : D_merid.disc.framing p₁ = D_merid.disc.framing p₂ := by
      rw [← D_merid.disc.extMap_eq p₁, ← D_merid.disc.extMap_eq p₂, ← hp₁, ← hp₂]; exact hEq
    have hpEq := hM_inj_col_core p₁ p₂ (Or.inl hp1_ge) (Or.inl hp2_ge) hfEq
    have hinvEq : inv4 z₁ = inv4 z₂ := by rw [hp₁, hp₂, hpEq]
    have hu_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      have := congrArg (fun w => circleInv2D (euc4ToEuc2Prod w).1) hinvEq
      simpa [inv4, circleInv2D_invol hne1, circleInv2D_invol hne2] using this
    have hv_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      have := congrArg (fun w => (euc4ToEuc2Prod w).2) hinvEq
      simpa [inv4] using (normalTubeSignCLE ε_g hε_g).injective this
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hv_eq)
  have hFin_inj : Set.InjOn F_in K_in := by
    intro z₁ hz₁ z₂ hz₂ hEq
    obtain ⟨p₁, hp₁, h1⟩ := hTsig_mem_handle z₁ hz₁.2.1 hz₁.2.2
    obtain ⟨p₂, hp₂, h2⟩ := hTsig_mem_handle z₂ hz₂.2.1 hz₂.2.2
    have hfEq : D_cz.disc.framing p₁ = D_cz.disc.framing p₂ := by
      rw [← D_cz.disc.extMap_eq p₁, ← D_cz.disc.extMap_eq p₂, ← hp₁, ← hp₂]; exact hEq
    have hpEq := hCz_col p₁ p₂ (by rw [h1]; exact hz₁.1) hfEq
    exact T_sig.injective (by rw [hp₁, hp₂, hpEq])
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → F_in z = F_out z := fun z h1 h2 => by
    obtain ⟨p, hp, h1p⟩ := hTsig_mem_handle z h1.le h2
    have hinv_eq : inv4 z = handleToEuc4 p := by
      rw [← hp]; dsimp only [inv4, T_sig]; rw [circleInv2D_eq_self_of_norm_one h1]; rfl
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr (by rw [h1p]; exact h1)⟩
    change D_cz.disc.extMap (T_sig z) = D_merid.disc.extMap (inv4 z)
    rw [hp, hinv_eq, D_cz.disc.extMap_eq p, D_merid.disc.extMap_eq p]
    exact (D_cz.disc.agrees_boundary q).trans (D_merid.disc.agrees_boundary q).symm
  have hDisj_gl : Disjoint (F_in '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 1 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, ⟨hz₁, hlt₁⟩, rfl⟩ ⟨z₂, hz₂, hEq⟩
    obtain ⟨p₁, hp₁, h1p⟩ := hTsig_mem_handle z₁ hz₁.2.1 hz₁.2.2
    obtain ⟨p₂, hp₂, h2p, _⟩ := hinv4_mem_handle z₂ hz₂.1 hz₂.2.2
    have h1_open : (p₁.1 : Euc2) ∈ OpenD2 := by rw [OpenD2, mem_ball_zero_iff, h1p]; exact hlt₁
    have hfEq : D_cz.disc.framing p₁ = D_merid.disc.framing p₂ := by
      rw [← D_cz.disc.extMap_eq p₁, ← D_merid.disc.extMap_eq p₂, ← hp₁, ← hp₂]; exact hEq.symm
    by_cases h2lt : ‖(p₂.1 : Euc2)‖ < 1
    · have hmem1 : D_cz.disc.framing p₁ ∈ D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
        rw [← hCz_open]; exact ⟨p₁, h1_open, rfl⟩
      exact Set.disjoint_left.mp hC_disj_M hmem1 ⟨p₂, mem_ball_zero_iff.mpr h2lt, hfEq.symm⟩
    · have h2eq : ‖(p₂.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p₂.1.2) (not_lt.mp h2lt)
      let q₂ : attachingRegion := ⟨p₂, mem_sphere_zero_iff_norm.mpr h2eq⟩
      rw [D_merid.disc.agrees_boundary q₂] at hfEq
      exact Set.disjoint_left.mp D_cz.open_disj_bdy ⟨p₁, h1_open, rfl⟩ ⟨q₂, hfEq.symm⟩
  have hSeam_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_s := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    obtain ⟨p, hp, h1p, _⟩ := hinv4_mem_handle z h1.ge h2
    have hnorm1 : ‖(p.1 : Euc2)‖ = 1 := by
      rw [h1p, circleInv2D_eq_self_of_norm_one h1, h1]
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hnorm1⟩
    apply hVs_bdy
    refine ⟨q, ?_⟩
    change b_merid.map q = D_merid.disc.extMap (inv4 z)
    rw [hp, D_merid.disc.extMap_eq p, D_merid.disc.agrees_boundary q]
  obtain ⟨δ_s, W_g, F_glue, hδs0, hδs8, hWg_open, hWg_in, hWg_cov, hFg_cd, hFg_bij,
      hFg_in, hFg_out, hFg_Vs, hFg_out_img, hFg_inj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 2) (ε₀ := 1 / 2) (ρ := 1)
      le_rfl (by norm_num) le_rfl zero_lt_one le_rfl
      hUout_open hUin_open hVs_open hKin_cpt hKin_sub
      (fun _ hz => hz.2.1) (fun _ hz => hz.2.2) (fun _ hz => hz) hOut_sub
      hFout_cd hFout_bij hFout_inj hFin_cd hFin_bij hFin_inj hAgree hDisj_gl hSeam_V
  -- Step 5: Patch `F_in` (`‖z‖ < 1 - δ_s`), `F_glue` (`1/2 < ‖z‖ < 3/2`), and `F_out` (`5/4 < ‖z‖`)
  -- into `F_z`, then rescale `F_cap y := F_z (ρ₀⁻¹ • y.1, y.2)`!
  let F_z : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ_s then F_in z
    else if ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 then F_glue z
    else F_out z
  let F_cap : Euc4 → M := fun y => F_z (euc2ProdToEuc4 (ρ₀⁻¹ • (euc4ToEuc2Prod y).1, (euc4ToEuc2Prod y).2))
  let U_cap : Set Euc4 := {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ < 9 / 8 ∧ ‖(euc4ToEuc2Prod y).2‖ < 1}
  let L_sc : Euc2 ≃L[ℝ] Euc2 :=
    { toFun := fun u => ρ₀⁻¹ • u
      invFun := fun u => ρ₀ • u
      left_inv := fun u => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
      right_inv := fun u => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hρ₀_pos.ne', one_smul]
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun c x => smul_comm _ c x
      continuous_toFun := continuous_const_smul _
      continuous_invFun := continuous_const_smul _ }
  let L_res4 : Euc4 ≃L[ℝ] Euc4 :=
    euc4ProdCLE.trans ((L_sc.prodCongr (ContinuousLinearEquiv.refl ℝ Euc2)).trans euc4ProdCLE.symm)
  have hFcap_eq : F_cap = F_z ∘ L_res4 := rfl
  have hLres4_eq : ∀ y : Euc4, L_res4 y = euc2ProdToEuc4 (ρ₀⁻¹ • (euc4ToEuc2Prod y).1, (euc4ToEuc2Prod y).2) :=
    fun _ => rfl
  have hnorm_res : ∀ y : Euc4, ‖(euc4ToEuc2Prod (L_res4 y)).1‖ = ‖(euc4ToEuc2Prod y).1‖ / ρ₀ := fun y => by
    rw [hLres4_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos, inv_mul_eq_div]
  have hsnd_res : ∀ y : Euc4, (euc4ToEuc2Prod (L_res4 y)).2 = (euc4ToEuc2Prod y).2 := fun y => by
    rw [hLres4_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Local `EventuallyEq` of `F_z` on the 3 overlapping zones `{‖z.1‖ < 1 - δ_s}`, `{1/2 < ‖z.1‖ < 3/2}`, `{5/4 < ‖z.1‖}`!
  have hFz_ev_in : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 - δ_s → F_z =ᶠ[𝓝 z] F_in := fun z hz => by
    filter_upwards [(isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).mem_nhds hz] with q hq
    have hq' : ‖(euc4ToEuc2Prod q).1‖ < 1 - δ_s := hq
    dsimp only [F_z]; rw [ite_eq_left (le_of_lt hq')]
  have hFz_ev_gl : ∀ z : Euc4, 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 →
      z ∈ W_g → F_z =ᶠ[𝓝 z] F_glue := fun z h1 h2 hW => by
    have hO : IsOpen (W_g ∩ {q : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < 3 / 2}) :=
      hWg_open.inter ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const))
    filter_upwards [hO.mem_nhds ⟨hW, h1, h2⟩] with q hq
    dsimp only [F_z]
    by_cases hle : ‖(euc4ToEuc2Prod q).1‖ ≤ 1 - δ_s
    · rw [ite_eq_left hle, hFg_in q hq.1 hle]
    · push Not at hle
      rw [ite_eq_right (not_le.mpr hle)]
      by_cases hlt : ‖(euc4ToEuc2Prod q).1‖ < 5 / 4
      · rw [ite_eq_left hlt]
      · push Not at hlt
        rw [ite_eq_right (not_lt.mpr hlt), hFg_out q hq.1 (by linarith)]
  have hFz_ev_out : ∀ z : Euc4, 5 / 4 < ‖(euc4ToEuc2Prod z).1‖ → F_z =ᶠ[𝓝 z] F_out := fun z hz => by
    filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds hz] with q hq
    have hq' : 5 / 4 < ‖(euc4ToEuc2Prod q).1‖ := hq
    dsimp only [F_z]
    rw [ite_eq_right (by linarith : ¬ ‖(euc4ToEuc2Prod q).1‖ ≤ 1 - δ_s),
      ite_eq_right (by linarith : ¬ ‖(euc4ToEuc2Prod q).1‖ < 5 / 4)]
  -- Check `L_res4 y` lies in the appropriate open domain for every `y ∈ U_cap`:
  have hFz_sm_bij : ∀ y ∈ U_cap,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_z (L_res4 y) ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_z (L_res4 y)) ∘ F_z) (L_res4 y)) := by
    intro y hy
    set z := L_res4 y
    have hv : ‖(euc4ToEuc2Prod z).2‖ < 1 := by rw [hsnd_res]; exact hy.2
    by_cases h1 : ‖(euc4ToEuc2Prod z).1‖ < 1 - δ_s
    · have hz_in : z ∈ Uin := by
        obtain ⟨p, hp, _⟩ := hTsig_mem_handle z (by linarith) hv.le
        show T_sig z ∈ U_cz_bij; rw [hp]; exact hUcz_sub ⟨p, trivial, rfl⟩
      have hev := hFz_ev_in z h1
      refine ⟨(hFin_cd.contMDiffAt (hUin_open.mem_nhds hz_in)).congr_of_eventuallyEq hev, ?_⟩
      have hfz : F_z z = F_in z := hev.self_of_nhds
      rw [hfz, (hev.fun_comp (chartAt Euc4 (F_in z))).fderiv_eq]
      exact hFin_bij z hz_in
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod z).1‖ < 3 / 2
      · have hz_W : z ∈ W_g := by
          by_cases hle1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
          · exact hWg_cov (Or.inl ⟨by linarith, hle1, hv.le⟩)
          · push Not at hle1
            exact hWg_cov (Or.inr ⟨hle1.le, by linarith, hv.le⟩)
        have hev := hFz_ev_gl z (by linarith) h2 hz_W
        refine ⟨(hFg_cd.contMDiffAt (hWg_open.mem_nhds hz_W)).congr_of_eventuallyEq hev, ?_⟩
        have hfz : F_z z = F_glue z := hev.self_of_nhds
        rw [hfz, (hev.fun_comp (chartAt Euc4 (F_glue z))).fderiv_eq]
        exact hFg_bij z hz_W
      · push Not at h2
        have hz_out : z ∈ Uout := by
          have hne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_pos_iff.mp (by linarith)
          obtain ⟨p, hp, _, _⟩ := hinv4_mem_handle z (by linarith) hv.le
          exact ⟨hne, by show inv4 z ∈ U_M_bij; rw [hp]; exact hUM_sub ⟨p, trivial, rfl⟩⟩
        have hev := hFz_ev_out z (by linarith)
        refine ⟨(hFout_cd.contMDiffAt (hUout_open.mem_nhds hz_out)).congr_of_eventuallyEq hev, ?_⟩
        have hfz : F_z z = F_out z := hev.self_of_nhds
        rw [hfz, (hev.fun_comp (chartAt Euc4 (F_out z))).fderiv_eq]
        exact hFout_bij z hz_out
  -- Auxiliary helper for `F_z` on `{1/2 ≤ ‖z.1‖ ≤ 1/ρ₀, ‖z.2‖ ≤ 3/4}`:
  have hFz_ge1_mem : ∀ z : Euc4, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ ρ₀⁻¹ →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_z z ∈ D_merid.disc.framing '' {p : StandardHandle | ρ₀ ≤ ‖(p.1 : Euc2)‖} := by
    intro z h1 hhi hv
    have hFout_mem : ∀ w : Euc4, 1 ≤ ‖(euc4ToEuc2Prod w).1‖ → ‖(euc4ToEuc2Prod w).1‖ ≤ ρ₀⁻¹ →
        ‖(euc4ToEuc2Prod w).2‖ ≤ 1 →
        F_out w ∈ D_merid.disc.framing '' {p : StandardHandle | ρ₀ ≤ ‖(p.1 : Euc2)‖} := fun w hw1 hwhi hwv => by
      obtain ⟨p, hp, hp1, _⟩ := hinv4_mem_handle w hw1 hwv
      refine ⟨p, ?_, by change D_merid.disc.framing p = D_merid.disc.extMap (inv4 w); rw [hp, D_merid.disc.extMap_eq]⟩
      have hne : (euc4ToEuc2Prod w).1 ≠ 0 := norm_pos_iff.mp (by linarith)
      change ρ₀ ≤ ‖(p.1 : Euc2)‖
      rw [hp1, circleInv2D_norm hne]
      have := (inv_le_inv₀ (inv_pos.mpr hρ₀_pos) (by linarith : 0 < ‖(euc4ToEuc2Prod w).1‖)).mpr hwhi
      simpa using this
    dsimp only [F_z]
    rw [ite_eq_right (by linarith : ¬ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ_s)]
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 5 / 4
    · rw [ite_eq_left hlt]
      rcases hFg_out_img z h1 (by linarith) hv with ⟨w, ⟨hw1, hw2, hw3⟩, hEq⟩
      rw [← hEq]
      have h32 : (3 / 2 : ℝ) ≤ ρ₀⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hρ₀_pos]; linarith
      exact hFout_mem w hw1 (by linarith) hw3
    · rw [ite_eq_right hlt]; exact hFout_mem z h1 hhi hv
  -- Check `F_z` avoids `K` on `{‖z.1‖ ≤ ρ₀⁻¹, ‖z.2‖ < 1}`:
  have hFz_notK : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ ρ₀⁻¹ → ‖(euc4ToEuc2Prod z).2‖ < 1 → F_z z ∉ K := by
    intro z hz1 hv
    by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ_s
    · have : F_z z = F_in z := by dsimp only [F_z]; rw [ite_eq_left hle]
      rw [this]
      obtain ⟨p, hp, _⟩ := hTsig_mem_handle z (by linarith) hv.le
      change D_cz.disc.extMap (T_sig z) ∉ K; rw [hp, D_cz.disc.extMap_eq]
      exact Set.disjoint_left.mp D_cz.disc.disjoint_K ⟨p, rfl⟩
    · push Not at hle
      by_cases hle1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
      · have : F_z z = F_glue z := by dsimp only [F_z]; rw [ite_eq_right (not_le.mpr hle), ite_eq_left (by linarith)]
        rw [this]
        exact Set.disjoint_left.mp hVseam_K (hFg_Vs z hle.le hle1 hv.le).1.1
      · push Not at hle1
        rcases hFz_ge1_mem z hle1.le hz1 hv.le with ⟨p, _, hp⟩
        rw [← hp]; exact Set.disjoint_left.mp D_merid.disc.disjoint_K ⟨p, rfl⟩
  -- Core injectivity of `F_z` on `{1/2 ≤ ‖z.1‖ ≤ ρ₀⁻¹, z.2 = 0}`:
  have hFz_inj_ann : Set.InjOn F_z {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ ρ₀⁻¹ ∧ (euc4ToEuc2Prod z).2 = 0} := by
    have hEq_glue : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → F_z z = F_glue z := fun z h1 h2 hv => by
      have hzW : z ∈ W_g := by
        by_cases hle1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
        · exact hWg_cov (Or.inl ⟨h1, hle1, hv⟩)
        · exact hWg_cov (Or.inr ⟨(not_le.mp hle1).le, by linarith, hv⟩)
      dsimp only [F_z]
      by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ_s
      · rw [ite_eq_left hle, hFg_in z hzW hle]
      · rw [ite_eq_right hle]
        by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 5 / 4
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right hlt, hFg_out z hzW (by linarith [not_lt.mp hlt])]
    have hFout_inj_all : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 ∧
        (‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∨ (euc4ToEuc2Prod z).2 = 0)} := by
      intro z₁ hz₁ z₂ hz₂ hEq
      obtain ⟨p₁, hp₁, h1p, h1v⟩ := hinv4_mem_handle z₁ hz₁.1 hz₁.2.1
      obtain ⟨p₂, hp₂, h2p, h2v⟩ := hinv4_mem_handle z₂ hz₂.1 hz₂.2.1
      have hne1 : (euc4ToEuc2Prod z₁).1 ≠ 0 := norm_pos_iff.mp (by linarith [hz₁.1])
      have hne2 : (euc4ToEuc2Prod z₂).1 ≠ 0 := norm_pos_iff.mp (by linarith [hz₂.1])
      have hcond1 : 2 / 3 ≤ ‖(p₁.1 : Euc2)‖ ∨ (p₁.2 : Euc2) = 0 := by
        rcases hz₁.2.2 with hle | hv0
        · left; rw [h1p, circleInv2D_norm hne1, show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
          exact (inv_le_inv₀ (by norm_num) (by linarith [hz₁.1])).mpr hle
        · right; rw [h1v, hv0, normalTubeSignCLE_zero]
      have hcond2 : 2 / 3 ≤ ‖(p₂.1 : Euc2)‖ ∨ (p₂.2 : Euc2) = 0 := by
        rcases hz₂.2.2 with hle | hv0
        · left; rw [h2p, circleInv2D_norm hne2, show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
          exact (inv_le_inv₀ (by norm_num) (by linarith [hz₂.1])).mpr hle
        · right; rw [h2v, hv0, normalTubeSignCLE_zero]
      have hpEq := hM_inj_col_core p₁ p₂ hcond1 hcond2 (show D_merid.disc.framing p₁ = D_merid.disc.framing p₂ by
        rw [← D_merid.disc.extMap_eq p₁, ← D_merid.disc.extMap_eq p₂, ← hp₁, ← hp₂]; exact hEq)
      have hinvEq : inv4 z₁ = inv4 z₂ := by rw [hp₁, hp₂, hpEq]
      have hu_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
        have := congrArg (fun w => circleInv2D (euc4ToEuc2Prod w).1) hinvEq
        simpa [inv4, circleInv2D_invol hne1, circleInv2D_invol hne2] using this
      have hv_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
        have := congrArg (fun w => (euc4ToEuc2Prod w).2) hinvEq
        simpa [inv4] using (normalTubeSignCLE ε_g hε_g).injective this
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hv_eq)
    -- Disjointness between `{1/2 ≤ ‖z.1‖ ≤ 5/4, z.2 = 0}` and `{5/4 < ‖z.1‖, z.2 = 0}`!
    have hcross_ne : ∀ z₁ z₂ : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z₁).1‖ → ‖(euc4ToEuc2Prod z₁).1‖ ≤ 5 / 4 →
        (euc4ToEuc2Prod z₁).2 = 0 → 5 / 4 < ‖(euc4ToEuc2Prod z₂).1‖ → (euc4ToEuc2Prod z₂).2 = 0 →
        F_z z₁ ≠ F_z z₂ := by
      intro z₁ z₂ h1lo h1hi hv10 h2lo hv20 hEq
      have hv1 : ‖(euc4ToEuc2Prod z₁).2‖ ≤ 1 := by rw [hv10, norm_zero]; norm_num
      have hv2 : ‖(euc4ToEuc2Prod z₂).2‖ ≤ 1 := by rw [hv20, norm_zero]; norm_num
      have h2eq : F_z z₂ = F_out z₂ := by
        dsimp only [F_z]; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
      rw [h2eq] at hEq
      by_cases h1le1 : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 1
      · by_cases h1in : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 1 - δ_s
        · have h1eq : F_z z₁ = F_in z₁ := by dsimp only [F_z]; rw [ite_eq_left h1in]
          rw [h1eq] at hEq
          obtain ⟨p₁, hp₁, h1p⟩ := hTsig_mem_handle z₁ (by linarith) hv1
          obtain ⟨p₂, hp₂, h2p, _⟩ := hinv4_mem_handle z₂ (by linarith) hv2
          have h1open : (p₁.1 : Euc2) ∈ OpenD2 := by rw [OpenD2, mem_ball_zero_iff, h1p]; linarith
          have h2open : (p₂.1 : Euc2) ∈ OpenD2 := by
            rw [OpenD2, mem_ball_zero_iff, h2p, circleInv2D_norm (norm_pos_iff.mp (by linarith))]
            rw [inv_lt_one₀ (by linarith)]; linarith
          have hfEq : D_cz.disc.framing p₁ = D_merid.disc.framing p₂ := by
            rw [← D_cz.disc.extMap_eq p₁, ← D_merid.disc.extMap_eq p₂, ← hp₁, ← hp₂]; exact hEq
          exact Set.disjoint_left.mp hC_disj_M (hCz_open ▸ ⟨p₁, h1open, rfl⟩) ⟨p₂, h2open, hfEq.symm⟩
        · push Not at h1in
          have h1eq : F_z z₁ = F_glue z₁ := by
            dsimp only [F_z]; rw [ite_eq_right (not_le.mpr h1in), ite_eq_left (by linarith)]
          rw [h1eq] at hEq
          have hnotM : F_glue z₁ ∉ K_M_in := (hFg_Vs z₁ h1in.le h1le1 hv1).2
          rw [hEq] at hnotM
          obtain ⟨p₂, hp₂, h2p, _⟩ := hinv4_mem_handle z₂ (by linarith) hv2
          apply hnotM
          refine ⟨p₂, ?_, by change D_merid.disc.framing p₂ = D_merid.disc.extMap (inv4 z₂); rw [hp₂, D_merid.disc.extMap_eq]⟩
          change ‖(p₂.1 : Euc2)‖ ≤ 4 / 5
          rw [h2p, circleInv2D_norm (norm_pos_iff.mp (by linarith))]
          have : ‖(euc4ToEuc2Prod z₂).1‖⁻¹ < (5 / 4 : ℝ)⁻¹ :=
            inv_strictAnti₀ (by norm_num) h2lo
          linarith
      · push Not at h1le1
        rw [hEq_glue z₁ h1lo (by linarith) hv1] at hEq
        rcases hFg_out_img z₁ h1le1.le (by linarith) hv1 with ⟨w, ⟨hw1, hw2, hw3⟩, hGw⟩
        rw [← hGw] at hEq
        have hwz := hFout_inj_all ⟨hw1, hw3, Or.inl (by linarith)⟩ ⟨by linarith, hv2, Or.inr hv20⟩ hEq
        have hlt32 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 3 / 2 := by rw [← hwz]; linarith
        have hEq2 : F_z z₁ = F_z z₂ := by rw [hEq_glue z₁ h1lo (by linarith) hv1, ← hGw, hEq, h2eq]
        rw [hEq_glue z₁ h1lo (by linarith) hv1, hEq_glue z₂ (by linarith) hlt32 hv2] at hEq2
        have hz12 := hFg_inj (Or.inr ⟨h1le1.le, by linarith, hv1⟩) (Or.inr ⟨by linarith, by linarith, hv2⟩) hEq2
        rw [hz12] at h1hi; linarith
    intro z₁ hz₁ z₂ hz₂ hEq
    have hv1 : ‖(euc4ToEuc2Prod z₁).2‖ ≤ 1 := by rw [hz₁.2.2, norm_zero]; norm_num
    have hv2 : ‖(euc4ToEuc2Prod z₂).2‖ ≤ 1 := by rw [hz₂.2.2, norm_zero]; norm_num
    by_cases h1 : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 5 / 4
    · by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 5 / 4
      · rw [hEq_glue z₁ hz₁.1 (by linarith) hv1, hEq_glue z₂ hz₂.1 (by linarith) hv2] at hEq
        refine hFg_inj ?_ ?_ hEq
        · by_cases hle : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 1
          · exact Or.inl ⟨hz₁.1, hle, hv1⟩
          · exact Or.inr ⟨(not_le.mp hle).le, by linarith, hv1⟩
        · by_cases hle : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1
          · exact Or.inl ⟨hz₂.1, hle, hv2⟩
          · exact Or.inr ⟨(not_le.mp hle).le, by linarith, hv2⟩
      · exact absurd hEq (hcross_ne z₁ z₂ hz₁.1 h1 hz₁.2.2 (not_le.mp h2) hz₂.2.2)
    · by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 5 / 4
      · exact absurd hEq.symm (hcross_ne z₂ z₁ hz₂.1 h2 hz₂.2.2 (not_le.mp h1) hz₁.2.2)
      · have he1 : F_z z₁ = F_out z₁ := by
          dsimp only [F_z]; rw [ite_eq_right (by linarith [not_le.mp h1]), ite_eq_right (by linarith [not_le.mp h1])]
        have he2 : F_z z₂ = F_out z₂ := by
          dsimp only [F_z]; rw [ite_eq_right (by linarith [not_le.mp h2]), ite_eq_right (by linarith [not_le.mp h2])]
        rw [he1, he2] at hEq
        exact hFout_inj_all ⟨by linarith [not_le.mp h1], hv1, Or.inr hz₁.2.2⟩
          ⟨by linarith [not_le.mp h2], hv2, Or.inr hz₂.2.2⟩ hEq
  -- Disjointness between `{‖z.1‖ < 1/2}` and `{1/2 ≤ ‖z.1‖ ≤ ρ₀⁻¹}`:
  have hFz_disj_in_ann : Disjoint
      (F_z '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
      (F_z '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ ρ₀⁻¹ ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, ⟨h1lt, hv1⟩, rfl⟩ ⟨z₂, ⟨h2lo, h2hi, hv2⟩, hEq⟩
    have h1eq : F_z z₁ = F_in z₁ := by dsimp only [F_z]; rw [ite_eq_left (by linarith)]
    rw [h1eq] at hEq
    obtain ⟨p₁, hp₁, h1p⟩ := hTsig_mem_handle z₁ (by linarith) hv1
    have h1memK : F_in z₁ ∈ K_cz_in :=
      ⟨p₁, by change ‖(p₁.1 : Euc2)‖ ≤ 1 / 2; rw [h1p]; exact h1lt.le,
       by change D_cz.disc.framing p₁ = D_cz.disc.extMap (T_sig z₁); rw [hp₁, D_cz.disc.extMap_eq]⟩
    by_cases h2in : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - δ_s
    · have h2eq : F_z z₂ = F_in z₂ := by dsimp only [F_z]; rw [ite_eq_left h2in]
      rw [h2eq] at hEq
      obtain ⟨p₂, hp₂, h2p⟩ := hTsig_mem_handle z₂ (by linarith) hv2
      have hfEq : D_cz.disc.framing p₂ = D_cz.disc.framing p₁ := by
        rw [← D_cz.disc.extMap_eq p₂, ← D_cz.disc.extMap_eq p₁, ← hp₂, ← hp₁]; exact hEq
      have hpEq := hCz_col p₂ p₁ (by rw [h2p]; exact h2lo) hfEq
      have hnormEq : ‖(p₂.1 : Euc2)‖ = ‖(p₁.1 : Euc2)‖ := congrArg (fun p : StandardHandle => ‖(p.1 : Euc2)‖) hpEq
      rw [h2p, h1p] at hnormEq; linarith
    · push Not at h2in
      by_cases h2le1 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1
      · have h2eq : F_z z₂ = F_glue z₂ := by dsimp only [F_z]; rw [ite_eq_right (not_le.mpr h2in), ite_eq_left (by linarith)]
        rw [h2eq] at hEq
        exact (hFg_Vs z₂ h2in.le h2le1 hv2).1.2 (hEq ▸ h1memK)
      · push Not at h2le1
        rcases hFz_ge1_mem z₂ h2le1.le h2hi hv2 with ⟨p₂, _, hp₂⟩
        have h1open : (p₁.1 : Euc2) ∈ OpenD2 := by rw [OpenD2, mem_ball_zero_iff, h1p]; linarith
        have hfEq : D_cz.disc.framing p₁ = D_merid.disc.framing p₂ := by
          rw [← D_cz.disc.extMap_eq p₁, ← hp₁]; exact hEq.symm.trans hp₂.symm
        by_cases h2lt1 : ‖(p₂.1 : Euc2)‖ < 1
        · exact Set.disjoint_left.mp hC_disj_M (hCz_open ▸ ⟨p₁, h1open, rfl⟩) ⟨p₂, mem_ball_zero_iff.mpr h2lt1, hfEq.symm⟩
        · have h2eq1 : ‖(p₂.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p₂.1.2) (not_lt.mp h2lt1)
          let q₂ : attachingRegion := ⟨p₂, mem_sphere_zero_iff_norm.mpr h2eq1⟩
          rw [D_merid.disc.agrees_boundary q₂] at hfEq
          exact Set.disjoint_left.mp D_cz.open_disj_bdy ⟨p₁, h1open, rfl⟩ ⟨q₂, hfEq.symm⟩
  -- Helper identity for `circleInv2D (ρ₀⁻¹ • u) = ρ₀ • circleInv2D u`:
  have hinv_sc : ∀ u : Euc2, u ≠ 0 → circleInv2D (ρ₀⁻¹ • u) = ρ₀ • circleInv2D u := fun u hu => by
    unfold circleInv2D
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos, mul_pow, inv_pow,
      mul_inv, inv_inv, smul_smul, smul_smul]
    congr 1
    field_simp [hρ₀_pos.ne', (norm_pos_iff.mpr hu).ne']
  -- Package all conclusions!
  refine ⟨δ_s, F_cap, D_cz, hδs0, hδs8, ⟨a_z, ha_z, rfl⟩, hCz_rng, hCz_core_rng, hCz_col,
    fun x y hxy hEq => ⟨(hCz_dp_lt x y hxy hEq).1, (hCz_dp_lt x y hxy hEq).2, hCz_tr x y hxy hEq⟩,
    hCz_fin, hCz_nt, hCz_bal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ((hFz_sm_bij y hy).1.comp y L_res4.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt
  · intro y hy
    let e := chartAt Euc4 (F_cap y)
    have hFz_diff : DifferentiableAt ℝ (e ∘ F_z) (L_res4 y) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (L_res4 y) (hFz_sm_bij y hy).1)).differentiableAt (by simp)
    have hc : e ∘ F_cap = (e ∘ F_z) ∘ L_res4 := rfl
    rw [hc, fderiv_comp y hFz_diff L_res4.differentiableAt, L_res4.hasFDerivAt.fderiv]
    exact (hFz_sm_bij y hy).2.comp L_res4.bijective
  · intro y hy hy1
    apply hFz_notK (L_res4 y)
    · rw [hnorm_res, div_le_iff₀ hρ₀_pos, inv_mul_cancel₀ hρ₀_pos.ne']; exact hy1
    · rw [hsnd_res]; exact hy.2
  · intro y hy1 _hy2
    change F_z (L_res4 y) = _
    have hle : ‖(euc4ToEuc2Prod (L_res4 y)).1‖ ≤ 1 - δ_s := by
      rw [hnorm_res, div_le_iff₀ hρ₀_pos]; exact hy1
    dsimp only [F_z]; rw [ite_eq_left hle]
    dsimp only [F_in, T_sig]; rw [hLres4_eq]
    change D_cz.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
      normalTubeSignCLE ε_g hε_g (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2)) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · intro y hy1 _hy2 _hy3
    change F_z (L_res4 y) = _
    have hge : 5 / 4 ≤ ‖(euc4ToEuc2Prod (L_res4 y)).1‖ := by
      rw [hnorm_res, le_div_iff₀ hρ₀_pos]; exact hy1
    have hne : (euc4ToEuc2Prod y).1 ≠ 0 := norm_pos_iff.mp (by nlinarith)
    dsimp only [F_z]
    rw [ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hge)]
    dsimp only [F_out, inv4, Function.comp_apply]; rw [hLres4_eq, euc4ToEuc2Prod_euc2ProdToEuc4, hinv_sc _ hne]
  · intro y hlo hhi hv
    change F_z (L_res4 y) ∈ V_seam
    have h1 : 1 - δ_s ≤ ‖(euc4ToEuc2Prod (L_res4 y)).1‖ := by rw [hnorm_res, le_div_iff₀ hρ₀_pos]; exact hlo
    have h2 : ‖(euc4ToEuc2Prod (L_res4 y)).1‖ ≤ 1 := by rw [hnorm_res, div_le_one hρ₀_pos]; exact hhi
    have hv' : ‖(euc4ToEuc2Prod (L_res4 y)).2‖ ≤ 1 := by rw [hsnd_res]; linarith
    have hzW : L_res4 y ∈ W_g := hWg_cov (Or.inl ⟨by linarith, h2, hv'⟩)
    have hEq_gl : F_z (L_res4 y) = F_glue (L_res4 y) := by
      dsimp only [F_z]
      by_cases hle : ‖(euc4ToEuc2Prod (L_res4 y)).1‖ ≤ 1 - δ_s
      · rw [ite_eq_left hle, hFg_in _ hzW hle]
      · rw [ite_eq_right hle, ite_eq_left (by linarith)]
    rw [hEq_gl]
    exact (hFg_Vs _ h1 h2 hv').1.1
  · intro y hlo hhi hv
    change F_z (L_res4 y) ∈ _
    have h1 : 1 ≤ ‖(euc4ToEuc2Prod (L_res4 y)).1‖ := by rw [hnorm_res, one_le_div hρ₀_pos]; exact hlo
    have h2 : ‖(euc4ToEuc2Prod (L_res4 y)).1‖ ≤ 5 / 4 := by rw [hnorm_res, div_le_iff₀ hρ₀_pos]; exact hhi
    have hv' : ‖(euc4ToEuc2Prod (L_res4 y)).2‖ ≤ 1 := by rw [hsnd_res]; linarith
    dsimp only [F_z]
    rw [ite_eq_right (by linarith : ¬ ‖(euc4ToEuc2Prod (L_res4 y)).1‖ ≤ 1 - δ_s)]
    by_cases hlt : ‖(euc4ToEuc2Prod (L_res4 y)).1‖ < 5 / 4
    · rw [ite_eq_left hlt]
      rcases hFg_out_img (L_res4 y) h1 (by linarith) hv' with ⟨w, ⟨hw1, hw2, hw3⟩, hEq⟩
      rw [← hEq]
      obtain ⟨p, hp, hp1, _⟩ := hinv4_mem_handle w hw1 hw3
      refine ⟨p, ?_, by change D_merid.disc.framing p = D_merid.disc.extMap (inv4 w); rw [hp, D_merid.disc.extMap_eq]⟩
      change 2 / 3 ≤ ‖(p.1 : Euc2)‖
      rw [hp1, circleInv2D_norm (norm_pos_iff.mp (by linarith)), show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
      exact (inv_le_inv₀ (by norm_num) (by linarith)).mpr (by linarith)
    · rw [ite_eq_right hlt]
      obtain ⟨p, hp, hp1, _⟩ := hinv4_mem_handle (L_res4 y) h1 hv'
      refine ⟨p, ?_, by change D_merid.disc.framing p = D_merid.disc.extMap (inv4 (L_res4 y)); rw [hp, D_merid.disc.extMap_eq]⟩
      change 2 / 3 ≤ ‖(p.1 : Euc2)‖
      rw [hp1, circleInv2D_norm (norm_pos_iff.mp (by linarith)), show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
      exact (inv_le_inv₀ (by norm_num) (by linarith)).mpr (by linarith)
  · intro u₁ hu₁ u₂ hu₂ hEq
    set y₁ := euc2ProdToEuc4 (u₁, 0)
    set y₂ := euc2ProdToEuc4 (u₂, 0)
    have hz₁ : L_res4 y₁ ∈ {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ ρ₀⁻¹ ∧ (euc4ToEuc2Prod z).2 = 0} :=
      ⟨by rw [hnorm_res]; dsimp only [y₁]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, le_div_iff₀ hρ₀_pos]; exact hu₁.1,
       by rw [hnorm_res]; dsimp only [y₁]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, div_le_iff₀ hρ₀_pos, inv_mul_cancel₀ hρ₀_pos.ne']; exact hu₁.2,
       by rw [hsnd_res]; dsimp only [y₁]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
    have hz₂ : L_res4 y₂ ∈ {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ ρ₀⁻¹ ∧ (euc4ToEuc2Prod z).2 = 0} :=
      ⟨by rw [hnorm_res]; dsimp only [y₂]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, le_div_iff₀ hρ₀_pos]; exact hu₂.1,
       by rw [hnorm_res]; dsimp only [y₂]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, div_le_iff₀ hρ₀_pos, inv_mul_cancel₀ hρ₀_pos.ne']; exact hu₂.2,
       by rw [hsnd_res]; dsimp only [y₂]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
    have hyEq := L_res4.injective (hFz_inj_ann hz₁ hz₂ hEq)
    have := congrArg (fun w => (euc4ToEuc2Prod w).1) hyEq
    simpa [y₁, y₂, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  · rw [Set.disjoint_left]
    rintro _ ⟨y₁, ⟨h1lt, hv1⟩, rfl⟩ ⟨y₂, ⟨h2lo, h2hi, hv2⟩, hEq⟩
    exact Set.disjoint_left.mp hFz_disj_in_ann
      ⟨L_res4 y₁, ⟨by rw [hnorm_res, div_lt_iff₀ hρ₀_pos]; exact h1lt, by rw [hsnd_res]; linarith⟩, rfl⟩
      ⟨L_res4 y₂, ⟨by rw [hnorm_res, le_div_iff₀ hρ₀_pos]; exact h2lo,
        by rw [hnorm_res, div_le_iff₀ hρ₀_pos, inv_mul_cancel₀ hρ₀_pos.ne']; exact h2hi,
        by rw [hsnd_res]; linarith⟩, hEq⟩
  · rintro _ ⟨y, ⟨hy1, hyv⟩, rfl⟩
    change F_z (L_res4 y) ∈ _
    by_cases hle : ‖(euc4ToEuc2Prod (L_res4 y)).1‖ ≤ 1 - δ_s
    · left; left
      rw [show F_z (L_res4 y) = F_in (L_res4 y) by dsimp only [F_z]; rw [ite_eq_left hle]]
      obtain ⟨p, hp, _⟩ := hTsig_mem_handle (L_res4 y) (by linarith) (by rw [hsnd_res]; linarith)
      rw [← hCz_rng]; exact ⟨p, by change D_cz.disc.framing p = D_cz.disc.extMap (T_sig (L_res4 y)); rw [hp, D_cz.disc.extMap_eq]⟩
    · push Not at hle
      by_cases hle1 : ‖(euc4ToEuc2Prod (L_res4 y)).1‖ ≤ 1
      · right
        rw [show F_z (L_res4 y) = F_glue (L_res4 y) by dsimp only [F_z]; rw [ite_eq_right (not_le.mpr hle), ite_eq_left (by linarith)]]
        exact (hFg_Vs _ hle.le hle1 (by rw [hsnd_res]; linarith)).1.1
      · push Not at hle1
        left; right
        rcases hFz_ge1_mem (L_res4 y) hle1.le
          (by rw [hnorm_res, div_le_iff₀ hρ₀_pos, inv_mul_cancel₀ hρ₀_pos.ne']; exact hy1)
          (by rw [hsnd_res]; linarith) with ⟨p, _, hp⟩
        exact ⟨p, hp⟩


end PuncturedMeridContrCapZoom

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_exists_punctured_merid_contr_cap_with_zoom
