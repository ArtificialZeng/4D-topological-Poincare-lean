import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_02A_InductiveModeIILift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_02B1_CollarRestoreAndPushContract4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_02B_DualFactoryHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 3) — Part 2B2: Handle Dual Factory & Multi-Slot Packet
(`OAI_SwarmP1BDirect_Step3_UniDual_P181_02B2_HandleDualFactory4D`)

Implements the complete per-handle BKKPR Proposition 18.1 Half-2 dual-sphere factory & `F₇⁺`
contraction inside a private open handle room `Ω_pkg`:
1. **`p1bStep3_p181_grope2_shrinkBdyNormal`**: shrinks ONLY the outer normal fiber of a
   `P1BStep3OutletHeight2Grope` into any open neighborhood `U_att ⊇ Φ '' g.support` via an
   explicit global `C^∞` block-lower-triangular diffeomorphism `Ψ(u, v) = (u, (1 - χ(‖u‖))•v + χ(‖u‖)•φ(v))`
   that is the identity on `{‖u‖ ≤ 1/2}` (leaving all tori, children, and leaf caps untouched!)
   and on `{‖v‖ < a_φ}` (preserving the exact `𝓝ˢ attachingCircle` collar germ!).
2. **`P1BStep3P181HandleDualEnv` & `P1BStep3P181HandleSlot`**: clean encapsulated structures for a
   Stage-2 handle `(T6, dec, i₁, i₂)` inside `Ω_pkg`, with `.closedCarrier`, `.zCenter`,
   `.shrinkIntoBall` (in-place normal thinning into any round planar guard ball `ball zCenter r_z`),
   and `.split` (on-demand Lemma 18.2 splitting into `N` balanced `P1BStep3SurfaceDualSpheres`).
3. **`p1bStep3_p181_build_handle_Fplus_and_slots`**: given `T6`, `dec`, `hColL`, `(i₁, i₂)`,
   height-2 `(+)`-side gropes `G_out` on `i₂d = dualStage2Outlet dec i₂`, open `Ω_pkg` avoiding
   `OG.obstacleWExt` and closed `Z_bad`, and any slot count `M_slots : ℕ`:
   - shrinks each `G_out t`'s boundary normal fiber into `Ω_pkg \ (Z_bad ∪ K_other_h2 t ∪ r₂ ∪ r₃)`,
   - lifts `dec.h₂ i₁ i₂d` via `p1bStep3_p181_lift_h2_modeII_extCollar` (`02A`),
   - builds `S₂'`, `S_B`, and `(T_ext, D_ext)` via `p1bStep3A_exterior_TMinus_coreAvoid` (`RouteB_03B`),
   - splits `T_ext` into `M_slots` strictly pairwise-disjoint height-2 slots `(slots q)` while
     pushing ALL Stage-8 leaf caps of `G_out` off `⋃ q, (slots q).closedCarrier` and contracting
     `G_out → F_cap` (`2 → 1 → 0_bal`) with exact outer collar germ and `F_cap.core '' OpenD2`
     disjoint from `T6.baseCarrier ∪ Z_bad`!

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

/-! ## Section 1 — Outer-Collar Normal Shrinking for `P1BStep3OutletHeight2Grope` -/

section ShrinkBdyNormal

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma p181_open_image_of_bij_fderiv {U V : Set Euc4} {F : Euc4 → M}
    (_hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hF : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) :
    IsOpen (F '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hzV, rfl⟩
  obtain ⟨W, _, _, hzW, hWV, _, hFW_o, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hV isCompact_singleton (singleton_subset_iff.mpr hzV)
      (hF.mono hVU) (fun x hx => hbij x (hVU hx)) (injOn_singleton F z)
  exact Filter.mem_of_superset (hFW_o.mem_nhds (mem_image_of_mem F (hzW rfl))) (image_mono hWV)

set_option maxHeartbeats 1600000 in
/-- Shrinks ONLY the outer normal fiber of `G : P1BStep3OutletHeight2Grope` near `{‖u‖ = 1}`
so that `Set.range G'.b.map ⊆ U_att` for any open `U_att ⊇ Φ '' g.support`, while leaving
`{‖u‖ ≤ 1/2}` (hence all tori, children, and leaf caps!) AND `{‖v‖ < a_φ}` (hence the exact
`𝓝ˢ attachingCircle` collar germ!) pointwise identical! -/
theorem p1bStep3_p181_grope2_shrinkBdyNormal
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {g : FramedCircle} {Φ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g Φ)
    {U_att : Set M} (hUatt_o : IsOpen U_att) (hUatt_g : Φ '' g.support ⊆ U_att) :
    ∃ G' : P1BStep3OutletHeight2Grope orient K_obs g Φ,
      Set.range G'.b.map ⊆ U_att ∧
      G'.grope.bodyCarrier ⊆ G.grope.bodyCarrier ∧
      G'.grope.capsCarrier = G.grope.capsCarrier ∧
      G'.grope.openCapsCarrier = G.grope.openCapsCarrier ∧
      G'.grope.carrier ⊆ G.grope.carrier ∧
      G'.grope.carrier \ Set.range G'.b.map ⊆ G.grope.carrier \ Set.range G.b.map ∧
      (∀ t : GropeLeafCapIndex G'.grope, ∃ s : GropeLeafCapIndex G.grope,
        (gropeLeafCap G'.grope t).disc.framing = (gropeLeafCap G.grope s).disc.framing) := by
  classical
  -- Step 1: Choose `δ ∈ (0, 1]` such that `G.grope.stage.baseMap '' ({‖u‖ = 1} × closedBall 0 δ) ⊆ U_att`!
  have hS1_sub : ∀ u : BoundaryS1,
      G.grope.stage.baseMap (euc2ProdToEuc4 (u.1, 0)) ∈ U_att := fun u => by
    let w : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
    have hw_ac : w ∈ attachingCircle := attachingCircle_iff.mpr
      ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_sphere_zero_iff_norm.mp u.2, rfl⟩
    have hEq := Filter.EventuallyEq.self_of_nhdsSet G.collar hw_ac
    have h4 : complexTwoToEuc4CLE_A8 w = euc2ProdToEuc4 (u.1, 0) := by
      simp [w, complexTwoToEuc4CLE_A8_apply]
    change Φ (g.chart w) = G.grope.stage.baseMap (complexTwoToEuc4CLE_A8 w) at hEq
    rw [← h4, ← hEq]
    exact hUatt_g ⟨g.chart w, ⟨w, hw_ac, rfl⟩, rfl⟩
  let S1_E4 : Set Euc4 :=
    (fun u : BoundaryS1 => euc2ProdToEuc4 (u.1, 0)) '' univ
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have hS1_cpt : IsCompact S1_E4 :=
    isCompact_univ.image (contDiff_euc2ProdToEuc4.continuous.comp (continuous_subtype_val.prodMk continuous_const))
  have hS1_dom : S1_E4 ⊆ G.grope.stage.baseOpenDom := by
    rintro _ ⟨u, -, rfl⟩
    let p : StandardHandle := (⟨u.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp u.2).le⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
    exact G.grope.stage.base_subset_dom ⟨p, fun j => by
      by_contra hlt; push Not at hlt
      have h1 := punctureBall_norm_lt_quarter G.grope.stage.genus_pos j hlt.le
      rw [mem_sphere_zero_iff_norm.mp u.2] at h1; linarith, rfl⟩
  have hUpre_o : IsOpen (G.grope.stage.baseOpenDom ∩ G.grope.stage.baseMap ⁻¹' U_att) :=
    G.grope.stage.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage
      G.grope.stage.isOpen_baseOpenDom hUatt_o
  have hS1_pre : S1_E4 ⊆ G.grope.stage.baseOpenDom ∩ G.grope.stage.baseMap ⁻¹' U_att := by
    rintro _ ⟨u, -, rfl⟩; exact ⟨hS1_dom ⟨u, trivial, rfl⟩, hS1_sub u⟩
  obtain ⟨r_att, hratt0, hratt_sub⟩ := hS1_cpt.exists_thickening_subset_open hUpre_o hS1_pre
  let δ : ℝ := min 1 (r_att / 2)
  have hδ0 : 0 < δ := lt_min zero_lt_one (half_pos hratt0)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_lt : δ < r_att := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hratt0)
  -- Step 2: Explicit 1D smooth contraction `ψ : ℝ → ℝ` + radial blend `χ(‖u‖)`!
  let a : ℝ := δ / 8; let b_r : ℝ := δ / 4; let lam : ℝ := δ / 4
  have ha0 : 0 < a := by positivity
  have hb2_sub : 0 < b_r ^ 2 - a ^ 2 := by dsimp [a, b_r]; nlinarith
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith
  let η : ℝ → ℝ := fun t => 1 - (1 - lam) * Real.smoothTransition ((t ^ 2 - a ^ 2) / (b_r ^ 2 - a ^ 2))
  have hη_cd : ContDiff ℝ ∞ η :=
    contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const _)))
  have hη_cont : Continuous η := hη_cd.continuous
  have hη_bnd (t : ℝ) : lam ≤ η t ∧ η t ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg ((t ^ 2 - a ^ 2) / (b_r ^ 2 - a ^ 2))
    have h1 := Real.smoothTransition.le_one ((t ^ 2 - a ^ 2) / (b_r ^ 2 - a ^ 2))
    dsimp only [η]; constructor <;> nlinarith
  have hη_one {t : ℝ} (ht : |t| ≤ a) : η t = 1 := by
    simp [η, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by nlinarith [sq_abs t, abs_nonneg t] : t ^ 2 ≤ a ^ 2)) hb2_sub.le)]
  have hη_lam {t : ℝ} (ht : b_r ≤ |t|) : η t = lam := by
    simp [η, Real.smoothTransition.one_of_one_le ((one_le_div hb2_sub).mpr
      (by nlinarith [sq_abs t] : b_r ^ 2 - a ^ 2 ≤ t ^ 2 - a ^ 2))]
  have hη_even (t : ℝ) : η (-t) = η t := by simp [η]
  let ψ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, η t
  have hψ_deriv (x : ℝ) : HasDerivAt ψ (η x) x :=
    intervalIntegral.integral_hasDerivAt_right (hη_cont.intervalIntegrable 0 x)
      (hη_cont.stronglyMeasurableAtFilter _ _) hη_cont.continuousAt
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    contDiff_infty_iff_deriv.mpr ⟨fun x => (hψ_deriv x).differentiableAt,
      by rw [show deriv ψ = η from funext fun x => (hψ_deriv x).deriv]; exact hη_cd⟩
  have hψ_odd (x : ℝ) : ψ (-x) = -ψ x := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) η
    simp only [neg_zero, hη_even] at h
    change ∫ t in (0 : ℝ)..(-x), η t = -(∫ t in (0 : ℝ)..x, η t)
    rw [intervalIntegral.integral_symm, h]
  have hψ_id {x : ℝ} (hx : |x| ≤ a) : ψ x = x := by
    have hcon : EqOn η (fun _ => (1 : ℝ)) (uIcc 0 x) := fun t ht => hη_one <| by
      rcases le_total 0 x with h0 | h0
      · rw [uIcc_of_le h0] at ht; rw [abs_of_nonneg ht.1]; exact ht.2.trans ((le_abs_self x).trans hx)
      · rw [uIcc_of_ge h0] at ht; rw [abs_of_nonpos ht.2]; linarith [neg_le_abs x, ht.1]
    rw [show ψ x = ∫ t in (0 : ℝ)..x, (1 : ℝ) from intervalIntegral.integral_congr hcon]; simp
  have hψ_nn {y : ℝ} (hy : 0 ≤ y) : 0 ≤ ψ y ∧ ψ y ≤ y :=
    ⟨by simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hy intervalIntegrable_const
          (hη_cont.intervalIntegrable 0 y) fun t _ => hlam0.le.trans (hη_bnd t).1,
     by simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hy
          (hη_cont.intervalIntegrable 0 y) intervalIntegrable_const fun t _ => (hη_bnd t).2⟩
  have hψ_le_abs (x : ℝ) : |ψ x| ≤ |x| := by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg (hψ_nn h0).1, abs_of_nonneg h0]; exact (hψ_nn h0).2
    · rw [show x = -(-x) by ring, hψ_odd, abs_neg, abs_neg]
      have h := hψ_nn (by linarith : 0 ≤ -x)
      rw [abs_of_nonneg h.1, abs_of_nonneg (by linarith)]; exact h.2
  have hψ_le_half {x : ℝ} (hx : |x| ≤ 1) : |ψ x| ≤ δ / 2 := by
    suffices hpos : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ψ y ≤ δ / 2 by
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg (hψ_nn h0).1]; exact hpos x h0 (abs_of_nonneg h0 ▸ hx)
      · rw [show x = -(-x) by ring, hψ_odd, abs_neg, abs_of_nonneg (hψ_nn (by linarith)).1]
        exact hpos (-x) (by linarith) (by rwa [abs_of_nonpos h0] at hx)
    intro y hy0 hy1
    by_cases hyb : y ≤ b_r
    · exact (hψ_nn hy0).2.trans (hyb.trans (by dsimp [b_r]; linarith))
    · push Not at hyb
      have hsplit : ψ y = ψ b_r + ∫ t in b_r..y, η t := by
        dsimp only [ψ]; exact (intervalIntegral.integral_add_adjacent_intervals
          (hη_cont.intervalIntegrable 0 b_r) (hη_cont.intervalIntegrable b_r y)).symm
      have hcon : EqOn η (fun _ => lam) (uIcc b_r y) := fun t ht => by
        rw [uIcc_of_le hyb.le] at ht
        exact hη_lam (by rw [abs_of_nonneg (by dsimp [b_r] at *; linarith [ht.1, hδ0])]; exact ht.1)
      rw [hsplit, intervalIntegral.integral_congr hcon, intervalIntegral.integral_const, smul_eq_mul]
      have h1 := (hψ_nn (by positivity : (0 : ℝ) ≤ b_r)).2
      dsimp only [b_r, lam] at *; nlinarith
  let χ : Euc2 → ℝ := fun u =>
    Real.smoothTransition ((‖u‖ ^ 2 - (1 / 2 : ℝ) ^ 2) / ((3 / 4 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2))
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have hχ_bnd (u : Euc2) : 0 ≤ χ u ∧ χ u ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ_zero {u : Euc2} (hu : ‖u‖ ≤ 1 / 2) : χ u = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by nlinarith [norm_nonneg u])) (by norm_num))
  have hχ_one {u : Euc2} (hu : 3 / 4 ≤ ‖u‖) : χ u = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < (3 / 4) ^ 2 - (1 / 2) ^ 2)).mpr
      (by nlinarith [norm_nonneg u]))
  -- Block-lower-triangular global diffeomorphism `Ψ : Euc4 → Euc4`!
  let g_v : Euc2 → Euc2 → Euc2 := fun u v =>
    WithLp.toLp 2 ![(1 - χ u) * v 0 + χ u * ψ (v 0), (1 - χ u) * v 1 + χ u * ψ (v 1)]
  let Ψ : Euc4 → Euc4 := fun z =>
    let p := euc4ToEuc2Prod z
    euc2ProdToEuc4 (p.1, g_v p.1 p.2)
  have hΨ_cd : ContDiff ℝ ∞ Ψ := by
    have hp1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) := contDiff_fst.comp contDiff_euc4ToEuc2Prod
    have hp2 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) := contDiff_snd.comp contDiff_euc4ToEuc2Prod
    have hχp : ContDiff ℝ ∞ (fun z : Euc4 => χ (euc4ToEuc2Prod z).1) := hχ_cd.comp hp1
    have hv0 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp2
    have hv1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp2
    have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 =>
        ![(1 - χ (euc4ToEuc2Prod z).1) * (euc4ToEuc2Prod z).2 0 + χ (euc4ToEuc2Prod z).1 * ψ ((euc4ToEuc2Prod z).2 0),
          (1 - χ (euc4ToEuc2Prod z).1) * (euc4ToEuc2Prod z).2 1 + χ (euc4ToEuc2Prod z).1 * ψ ((euc4ToEuc2Prod z).2 1)] i) := by
      refine contDiff_pi.mpr fun i => ?_; fin_cases i
      · exact ((contDiff_const.sub hχp).mul hv0).add (hχp.mul (hψ_cd.comp hv0))
      · exact ((contDiff_const.sub hχp).mul hv1).add (hχp.mul (hψ_cd.comp hv1))
    exact contDiff_euc2ProdToEuc4.comp (hp1.prodMk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi))
  have hΨ_fst (z : Euc4) : (euc4ToEuc2Prod (Ψ z)).1 = (euc4ToEuc2Prod z).1 := by
    simp [Ψ, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hgv_norm_le (u v : Euc2) : ‖g_v u v‖ ≤ ‖v‖ := by
    have hsq : ‖g_v u v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
      simp only [g_v, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : |(1 - χ u) * v 0 + χ u * ψ (v 0)| ≤ |v 0| := by
        calc |(1 - χ u) * v 0 + χ u * ψ (v 0)|
            ≤ |(1 - χ u) * v 0| + |χ u * ψ (v 0)| := abs_add_le _ _
          _ = (1 - χ u) * |v 0| + χ u * |ψ (v 0)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [(hχ_bnd u).2]), abs_of_nonneg (hχ_bnd u).1]
          _ ≤ (1 - χ u) * |v 0| + χ u * |v 0| := by nlinarith [hψ_le_abs (v 0), (hχ_bnd u).1]
          _ = |v 0| := by ring
      have h1 : |(1 - χ u) * v 1 + χ u * ψ (v 1)| ≤ |v 1| := by
        calc |(1 - χ u) * v 1 + χ u * ψ (v 1)|
            ≤ |(1 - χ u) * v 1| + |χ u * ψ (v 1)| := abs_add_le _ _
          _ = (1 - χ u) * |v 1| + χ u * |ψ (v 1)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [(hχ_bnd u).2]), abs_of_nonneg (hχ_bnd u).1]
          _ ≤ (1 - χ u) * |v 1| + χ u * |v 1| := by nlinarith [hψ_le_abs (v 1), (hχ_bnd u).1]
          _ = |v 1| := by ring
      have hs0 : ((1 - χ u) * v 0 + χ u * ψ (v 0)) ^ 2 ≤ (v 0) ^ 2 := by
        rw [← sq_abs, ← sq_abs (v 0)]; nlinarith [abs_nonneg ((1 - χ u) * v 0 + χ u * ψ (v 0))]
      have hs1 : ((1 - χ u) * v 1 + χ u * ψ (v 1)) ^ 2 ≤ (v 1) ^ 2 := by
        rw [← sq_abs, ← sq_abs (v 1)]; nlinarith [abs_nonneg ((1 - χ u) * v 1 + χ u * ψ (v 1))]
      linarith
    nlinarith [norm_nonneg (g_v u v), norm_nonneg v]
  have hgv_id_u {u : Euc2} (hu : ‖u‖ ≤ 1 / 2) (v : Euc2) : g_v u v = v := by
    ext i; fin_cases i <;> simp [g_v, hχ_zero hu]
  have hgv_id_v (u : Euc2) {v : Euc2} (hv : ‖v‖ < a) : g_v u v = v := by
    have hv0 : |v 0| ≤ a := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv.le
    have hv1 : |v 1| ≤ a := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv.le
    ext i; fin_cases i <;> simp [g_v, hψ_id hv0, hψ_id hv1] <;> ring
  have hgv_zero (u : Euc2) : g_v u 0 = 0 := hgv_id_v u (by rw [norm_zero]; exact ha0)
  have hgv_bdy {u v : Euc2} (hu : 3 / 4 ≤ ‖u‖) (hv : ‖v‖ ≤ 1) : ‖g_v u v‖ ≤ δ := by
    have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
    have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
    have hsq : ‖g_v u v‖ ^ 2 ≤ δ ^ 2 := by
      rw [euc2_norm_sq_expand]
      simp only [g_v, hχ_one hu, sub_self, zero_mul, one_mul, zero_add,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 := hψ_le_half hv0; have h1 := hψ_le_half hv1
      rw [← sq_abs (ψ (v 0)), ← sq_abs (ψ (v 1))]
      nlinarith [abs_nonneg (ψ (v 0)), abs_nonneg (ψ (v 1))]
    nlinarith [norm_nonneg (g_v u v)]
  have hΨ_inj : Function.Injective Ψ := by
    intro z₁ z₂ hEq
    have hu : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      rw [← hΨ_fst z₁, ← hΨ_fst z₂, hEq]
    have hv : g_v (euc4ToEuc2Prod z₁).1 (euc4ToEuc2Prod z₁).2 = g_v (euc4ToEuc2Prod z₁).1 (euc4ToEuc2Prod z₂).2 := by
      have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
      simpa [Ψ, euc4ToEuc2Prod_euc2ProdToEuc4, hu] using h2
    set c := χ (euc4ToEuc2Prod z₁).1
    have hMono : StrictMono (fun x : ℝ => (1 - c) * x + c * ψ x) := by
      apply strictMono_of_deriv_pos fun x => ?_
      have hd : HasDerivAt (fun t : ℝ => (1 - c) * t + c * ψ t) ((1 - c) * 1 + c * η x) x :=
        ((hasDerivAt_id x).const_mul (1 - c)).add ((hψ_deriv x).const_mul c)
      rw [hd.deriv]
      nlinarith [(hχ_bnd (euc4ToEuc2Prod z₁).1).1, (hχ_bnd (euc4ToEuc2Prod z₁).1).2, (hη_bnd x).1, hlam0]
    have hv_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      ext i; fin_cases i
      · exact hMono.injective (by simpa [g_v, c] using congrArg (fun v : Euc2 => v 0) hv)
      · exact hMono.injective (by simpa [g_v, c] using congrArg (fun v : Euc2 => v 1) hv)
    have hprod_eq : euc4ToEuc2Prod z₁ = euc4ToEuc2Prod z₂ := Prod.ext hu hv_eq
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, hprod_eq]
  have hΨ_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ Ψ z) := by
    intro z
    suffices hinj : Function.Injective (fderiv ℝ Ψ z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    intro w₁ w₂ hEq
    have hdiff : (fderiv ℝ Ψ z) (w₁ - w₂) = 0 := by rw [map_sub, hEq, sub_self]
    set d := w₁ - w₂
    -- First `u`-component: `(euc4ToEuc2Prod ∘ Ψ) = (id, g_v)` so `d.1 = 0`!
    have hd1 : (euc4ToEuc2Prod d).1 = 0 := by
      have hcomp : (euc4FstCLM : Euc4 → Euc2) ∘ Ψ = euc4FstCLM := funext hΨ_fst
      have h1 := congrArg (fun f => fderiv ℝ f z d) hcomp
      rw [fderiv_comp z euc4FstCLM.differentiableAt (hΨ_cd.differentiable (by simp) z),
        euc4FstCLM.fderiv, euc4FstCLM.fderiv] at h1
      simp only [ContinuousLinearMap.comp_apply, hdiff, map_zero] at h1
      exact h1.symm
    -- Restrict along the vertical curve `t ↦ z + t • d` (`u`-component is constant `(euc4ToEuc2Prod z).1`!):
    let γ : ℝ → Euc4 := fun t => z + t • d
    have hγ_der : HasDerivAt γ d (0 : ℝ) := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
    have hγ0 : γ 0 = z := by simp [γ]
    have hγ_u : ∀ t : ℝ, (euc4ToEuc2Prod (γ t)).1 = (euc4ToEuc2Prod z).1 := fun t => by
      have hlin := euc4FstCLM.map_add z (t • d)
      have hsm := euc4FstCLM.map_smul t d
      change euc4FstCLM (z + t • d) = euc4FstCLM z
      rw [hlin, hsm, show euc4FstCLM d = 0 from hd1, smul_zero, add_zero]
    have hγ_v : ∀ t : ℝ, (euc4ToEuc2Prod (γ t)).2 = (euc4ToEuc2Prod z).2 + t • (euc4ToEuc2Prod d).2 := fun t => by
      change euc4SndCLM (z + t • d) = euc4SndCLM z + t • euc4SndCLM d
      rw [euc4SndCLM.map_add, euc4SndCLM.map_smul]
    have hder0 : HasDerivAt (Ψ ∘ γ) 0 (0 : ℝ) := by
      have h1 := (hγ0 ▸ (hΨ_cd.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_der
      simpa [hγ0, hdiff] using h1
    have hd2 : (euc4ToEuc2Prod d).2 = 0 := by
      set u0 := (euc4ToEuc2Prod z).1
      set v0 := (euc4ToEuc2Prod z).2
      set dv := (euc4ToEuc2Prod d).2
      ext i
      let hproj_clm : Euc4 →L[ℝ] ℝ :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).comp euc4SndCLM
      have hproj : HasFDerivAt (fun t : ℝ => (euc4ToEuc2Prod (Ψ (γ t))).2 i) (0 : ℝ →L[ℝ] ℝ) (0 : ℝ) := by
        have hL := hproj_clm.hasFDerivAt.comp (0 : ℝ) hder0.hasFDerivAt
        convert hL using 1
        · funext t; rfl
        · ext; simp
      have hfun : (fun t : ℝ => (euc4ToEuc2Prod (Ψ (γ t))).2 i) =
          fun t : ℝ => (1 - χ u0) * (v0 i + t * dv i) + χ u0 * ψ (v0 i + t * dv i) := by
        funext t
        fin_cases i <;> simp [Ψ, g_v, hγ_u t, hγ_v t, u0, v0, dv]
      rw [hfun] at hproj
      have hlin : HasDerivAt (fun t : ℝ => v0 i + t * dv i) (dv i) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dv i)).const_add (v0 i)
      have hcalc : HasDerivAt (fun t : ℝ => (1 - χ u0) * (v0 i + t * dv i) + χ u0 * ψ (v0 i + t * dv i))
          (((1 - χ u0) + χ u0 * η (v0 i)) * dv i) (0 : ℝ) := by
        have h1 := hlin.const_mul (1 - χ u0)
        have h2 := ((by simpa using hψ_deriv (v0 i + 0 * dv i) : HasDerivAt ψ (η (v0 i)) (v0 i + 0 * dv i)).comp (0 : ℝ) hlin).const_mul (χ u0)
        exact (h1.add h2).congr_deriv (by ring)
      have heq0 : ((1 - χ u0) + χ u0 * η (v0 i)) * dv i = 0 := by
        have hclm := hcalc.hasFDerivAt.unique hproj
        simpa using congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hclm
      have hpos : 0 < (1 - χ u0) + χ u0 * η (v0 i) := by
        nlinarith [(hχ_bnd u0).1, (hχ_bnd u0).2, (hη_bnd (v0 i)).1, hlam0]
      exact (mul_eq_zero.mp heq0).resolve_left hpos.ne'
    have hd0 : d = 0 := by
      have h0 : euc4ToEuc2Prod d = (0, 0) := Prod.ext hd1 hd2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod d, h0]; exact map_zero euc2ProdToEuc4CLM
    exact sub_eq_zero.mp hd0
  -- Step 3: Pull back `G.grope.stage` by `Ψ` while leaving all tori, children, and leaf caps untouched!
  let S := G.grope.stage
  let Ψ_h : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨g_v p.1.1 p.2.1, mem_closedBall_zero_iff.mpr ((hgv_norm_le p.1.1 p.2.1).trans (mem_closedBall_zero_iff.mp p.2.2))⟩)
  have hΨ_handle (p : StandardHandle) : Ψ (handleToEuc4 p) = handleToEuc4 (Ψ_h p) := by
    simp [Ψ, Ψ_h, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hΨ_h_cont : Continuous Ψ_h := by
    have h2 : Continuous (fun p : StandardHandle => g_v p.1.1 p.2.1) := by
      have h := (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).comp (hΨ_cd.continuous.comp isEmbedding_handleToEuc4.continuous)
      convert h using 1
      funext p; simp [Ψ, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact continuous_fst.prodMk (h2.subtype_mk _)
  have hΨ_h_inj : Function.Injective Ψ_h := fun p₁ p₂ h =>
    isEmbedding_handleToEuc4.injective (hΨ_inj (by rw [hΨ_handle, hΨ_handle, h]))
  have hΨ_h_pb : ∀ {p : StandardHandle}, p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos →
      Ψ_h p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun hp j => hp j
  let attMap : attachingRegion → attachingRegion := fun q => ⟨Ψ_h q.1, q.2⟩
  have hatt_emb : Topology.IsEmbedding attMap := by
    have : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
    exact ((Continuous.subtype_mk (hΨ_h_cont.comp continuous_subtype_val) _).isClosedEmbedding
      (fun _ _ h => Subtype.ext (hΨ_h_inj (congrArg Subtype.val h)))).isEmbedding
  let b' : FramedDiskBoundary M K_obs :=
    { map := G.b.map ∘ attMap
      isEmbedding := G.b.isEmbedding.comp hatt_emb
      disjoint_obstacle := G.b.disjoint_obstacle.mono_left (by rintro _ ⟨q, rfl⟩; exact ⟨attMap q, rfl⟩) }
  have hb'_sub_Uatt : Set.range b'.map ⊆ U_att := by
    rintro _ ⟨q, rfl⟩
    change G.b.map (attMap q) ∈ U_att
    rw [← S.agrees_b (attMap q)]
    refine (hratt_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (q.1.1.1, 0),
      ⟨⟨q.1.1.1, q.2⟩, trivial, rfl⟩, ?_⟩)).2
    rw [dist_eq_norm]
    change ‖euc2ProdToEuc4 (q.1.1.1, g_v q.1.1.1 q.1.2.1) - euc2ProdToEuc4 (q.1.1.1, 0)‖ < r_att
    have h1 := norm_euc2ProdToEuc4_sub_le q.1.1.1 (g_v q.1.1.1 q.1.2.1) q.1.1.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at h1
    have hq1 : 3 / 4 ≤ ‖(q.1.1 : Euc2)‖ := by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num
    exact lt_of_le_of_lt (h1.trans (hgv_bdy hq1 (mem_closedBall_zero_iff.mp q.1.2.2))) hδ_lt
  let baseM' : Euc4 → M := S.baseMap ∘ Ψ
  let baseDom' : Set Euc4 := Ψ ⁻¹' S.baseOpenDom
  have hbaseDom'_o : IsOpen baseDom' := S.isOpen_baseOpenDom.preimage hΨ_cd.continuous
  have hbaseM'_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ baseM' baseDom' :=
    S.contMDiffOn_baseMap.comp hΨ_cd.contMDiff.contMDiffOn (fun _ hx => hx)
  have hbaseM'_bij : ∀ x ∈ baseDom', Function.Bijective (fderiv ℝ (chartAt Euc4 (baseM' x) ∘ baseM') x) := by
    intro x hx
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (S.baseMap (Ψ x)) ∘ S.baseMap) (Ψ x) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp _
        (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hx))
    have hdiff : DifferentiableAt ℝ (chartAt Euc4 (S.baseMap (Ψ x)) ∘ S.baseMap) (Ψ x) :=
      (contMDiffAt_iff_contDiffAt.mp hch).differentiableAt (by simp)
    have hcomp : (chartAt Euc4 (baseM' x) ∘ baseM') = (chartAt Euc4 (S.baseMap (Ψ x)) ∘ S.baseMap) ∘ Ψ := rfl
    rw [hcomp, fderiv_comp x hdiff (hΨ_cd.differentiable (by simp) x)]
    exact (S.bij_fderiv_baseMap (Ψ x) hx).comp (hΨ_bij x)
  have hbase_sub_dom' : handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos ⊆ baseDom' := by
    rintro _ ⟨p, hp, rfl⟩; change Ψ (handleToEuc4 p) ∈ S.baseOpenDom
    rw [hΨ_handle p]; exact S.base_subset_dom ⟨Ψ_h p, hΨ_h_pb hp, rfl⟩
  have hinj_base' : Set.InjOn baseM' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    change S.baseMap (Ψ (handleToEuc4 p₁)) = S.baseMap (Ψ (handleToEuc4 p₂)) at hEq
    rw [hΨ_handle p₁, hΨ_handle p₂] at hEq
    have h1 := S.injOn_base ⟨Ψ_h p₁, hΨ_h_pb hp₁, rfl⟩ ⟨Ψ_h p₂, hΨ_h_pb hp₂, rfl⟩ hEq
    exact congrArg handleToEuc4 (hΨ_h_inj (isEmbedding_handleToEuc4.injective h1))
  let thick' : Set M :=
    baseM' '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ∪
      ⋃ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D
  have hthick'_sub : thick' ⊆ S.toThickened.thickening := by
    rw [S.thickening_eq]; refine union_subset_union ?_ Subset.rfl
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨handleToEuc4 (Ψ_h p), ⟨Ψ_h p, hΨ_h_pb hp, rfl⟩, (congrArg S.baseMap (hΨ_handle p)).symm⟩
  have hthick'_cpt : IsCompact thick' := by
    have h1 : IsCompact (baseM' '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) :=
      ((isCompact_puncturedDiscBase S.toThickened.genus S.genus_pos).image
        isEmbedding_handleToEuc4.continuous).image_of_continuousOn
          (hbaseM'_cd.continuousOn.mono hbase_sub_dom')
    have h2 : IsCompact (⋃ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D) := by
      have hMod_cpt : IsCompact modelPuncturedTorus4D := by
        have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
        have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
        have htp_cpt : IsCompact torusPunctured2D :=
          (isClosed_le continuous_const
            ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
             (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
        have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
            torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
          unfold torusThickMap
          exact contDiff_euc2ProdToEuc4.continuous.comp
            (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
              (continuous_subtype_val.comp continuous_snd)))).smul
                (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
             ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
              (continuous_subtype_val.comp continuous_snd)))).smul
                (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
        exact (htp_cpt.prod isCompact_univ).image hcont
      exact isCompact_iUnion fun j => hMod_cpt.image_of_continuousOn
        ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))
    exact h1.union h2
  have hΨ_id_half : ∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 / 2 → Ψ_h p = p := fun p hp =>
    Prod.ext rfl (Subtype.ext (hgv_id_u hp p.2.1))
  have hΨ_seam : ∀ (j : Fin S.toThickened.genus) (p : StandardHandle),
      p ∈ punctureSeam S.toThickened.genus j → Ψ_h p = p := fun j p hp =>
    hΨ_id_half p ((punctureBall_norm_lt_quarter S.genus_pos j hp.le).le.trans (by norm_num))
  have hbase_inter_torus' : ∀ j : Fin S.toThickened.genus,
      (baseM' '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
        (S.torusMap j '' modelPuncturedTorus4D) =
        baseM' '' (handleToEuc4 '' punctureSeam S.toThickened.genus j) := fun j => by
    apply Subset.antisymm
    · rintro _ ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, hyT⟩
      have hmem : S.baseMap (handleToEuc4 (Ψ_h p)) ∈
          (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
            (S.torusMap j '' modelPuncturedTorus4D) :=
        ⟨⟨handleToEuc4 (Ψ_h p), ⟨Ψ_h p, hΨ_h_pb hp, rfl⟩, rfl⟩, by simpa [baseM', hΨ_handle] using hyT⟩
      rw [S.base_inter_torus j] at hmem
      rcases hmem with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
      have hqp : q = Ψ_h p := isEmbedding_handleToEuc4.injective (S.injOn_base
        ⟨q, punctureSeam_subset_puncturedDiscBase S.genus_pos j hq, rfl⟩ ⟨Ψ_h p, hΨ_h_pb hp, rfl⟩ hEq)
      have hp_seam : p ∈ punctureSeam S.toThickened.genus j := by
        rw [hqp] at hq; exact hq
      exact ⟨handleToEuc4 p, ⟨p, hp_seam, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨⟨handleToEuc4 p, ⟨p, punctureSeam_subset_puncturedDiscBase S.genus_pos j hp, rfl⟩, rfl⟩, ?_⟩
      change S.baseMap (Ψ (handleToEuc4 p)) ∈ _
      rw [hΨ_handle p, hΨ_seam j p hp]
      have h1 : S.baseMap (handleToEuc4 p) ∈ S.baseMap '' (handleToEuc4 '' punctureSeam S.toThickened.genus j) :=
        ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
      rw [← S.base_inter_torus j] at h1; exact h1.2
  let intSet' : Set M :=
    baseM' '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j : Fin S.toThickened.genus,
        punctureRadius S.toThickened.genus < ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖})) ∪
    (⋃ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4DInt) ∪
    (⋃ j : Fin S.toThickened.genus, baseM' '' (handleToEuc4 ''
      (punctureSeam S.toThickened.genus j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2})))
  have hint'_sub_int : intSet' ⊆ S.toThickened.intSet := by
    rw [S.intSet_eq]; rintro y ((h1 | h2) | h3)
    · rcases h1 with ⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hpj⟩, rfl⟩, rfl⟩
      left; left; refine ⟨handleToEuc4 (Ψ_h p), ⟨Ψ_h p, ⟨⟨hp1, ?_⟩, hpj⟩, rfl⟩, by simp [baseM', hΨ_handle]⟩
      have hv_lt : ‖g_v p.1.1 p.2.1‖ < 1 := lt_of_le_of_lt (hgv_norm_le p.1.1 p.2.1) (mem_ball_zero_iff.mp hp2)
      exact mem_ball_zero_iff.mpr hv_lt
    · exact Or.inl (Or.inr h2)
    · right; rcases mem_iUnion.mp h3 with ⟨j, _, ⟨p, ⟨hps, hp2⟩, rfl⟩, rfl⟩
      exact mem_iUnion.mpr ⟨j, handleToEuc4 p, ⟨p, ⟨hps, hp2⟩, rfl⟩, by simp [baseM', hΨ_handle, hΨ_seam j p hps]⟩
  have hint'_open : IsOpen intSet' := by
    let K_out : Set M := S.baseMap '' (handleToEuc4 ''
      (puncturedDiscBase S.toThickened.genus S.genus_pos ∩ {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖}))
    have hKout_cl : IsClosed K_out :=
      (((isCompact_puncturedDiscBase S.toThickened.genus S.genus_pos).inter_right
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm)).image
        isEmbedding_handleToEuc4.continuous).image_of_continuousOn
          (S.contMDiffOn_baseMap.continuousOn.mono ((image_mono inter_subset_left).trans S.base_subset_dom)) |>.isClosed
    let U_out4 : Set Euc4 :=
      {z : Euc4 | 1 / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
    have hUout4_o : IsOpen U_out4 :=
      (isOpen_lt continuous_const (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm).inter
        ((isOpen_lt (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const).inter
          (isOpen_lt (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const))
    have hUout4_sub : U_out4 ⊆ baseDom' := fun z ⟨h1, h2, h3⟩ => by
      let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h2.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h3.le⟩)
      have hz_eq : z = handleToEuc4 p := (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
      rw [hz_eq]; exact hbase_sub_dom' ⟨p, fun j => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter S.genus_pos j hlt.le
        dsimp [p] at this; linarith, rfl⟩
    have hEq_int : intSet' = (S.toThickened.intSet \ K_out) ∪ (baseM' '' U_out4) := by
      ext y; constructor
      · rintro ((⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hpj⟩, rfl⟩, rfl⟩ | hT) | hSeam)
        · by_cases hlt : ‖(p.1 : Euc2)‖ < 1 / 2
          · left; refine ⟨hint'_sub_int (Or.inl (Or.inl ⟨handleToEuc4 p, ⟨p, ⟨⟨hp1, hp2⟩, hpj⟩, rfl⟩, rfl⟩)), ?_⟩
            rintro ⟨_, ⟨q, ⟨hq_pb, hq_ge⟩, rfl⟩, hEq⟩
            change S.baseMap (handleToEuc4 q) = S.baseMap (Ψ (handleToEuc4 p)) at hEq
            rw [hΨ_handle p, hΨ_id_half p hlt.le] at hEq
            have hqp := isEmbedding_handleToEuc4.injective
              (S.injOn_base ⟨q, hq_pb, rfl⟩ ⟨p, fun j => (hpj j).le, rfl⟩ hEq)
            have hq_ge' : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc2)‖ := hq_ge
            have : ‖(q.1 : Euc2)‖ = ‖(p.1 : Euc2)‖ := congrArg (fun x : StandardHandle => ‖(x.1 : Euc2)‖) hqp
            linarith
          · right; refine ⟨handleToEuc4 p, ?_, rfl⟩
            show 1 / 4 < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ∧
              ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < 1 ∧ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 1
            simpa [handleToEuc4] using ⟨by linarith, mem_ball_zero_iff.mp hp1, mem_ball_zero_iff.mp hp2⟩
        · left; refine ⟨hint'_sub_int (Or.inl (Or.inr hT)), ?_⟩
          rintro ⟨_, ⟨q, ⟨hq_pb, hq_ge⟩, rfl⟩, hEq⟩
          rcases mem_iUnion.mp hT with ⟨j, z, hz_int, hz_eq⟩
          have hz_tor : z ∈ modelPuncturedTorus4D := by
            rcases hz_int with ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩
            exact ⟨(a, b), ⟨show (1 / 16 : ℝ) ≤ ‖a.1.1 - torusBaseE0‖ ^ 2 + ‖a.2.1 - torusBaseE0‖ ^ 2 from le_of_lt ha, trivial⟩, rfl⟩
          have hmem : S.baseMap (handleToEuc4 q) ∈
              (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
                (S.torusMap j '' modelPuncturedTorus4D) :=
            ⟨⟨handleToEuc4 q, ⟨q, hq_pb, rfl⟩, rfl⟩, ⟨z, hz_tor, hz_eq.trans hEq.symm⟩⟩
          rw [S.base_inter_torus j] at hmem
          rcases hmem with ⟨_, ⟨r, hr, rfl⟩, hEq2⟩
          have hrq := isEmbedding_handleToEuc4.injective
            (S.injOn_base ⟨r, punctureSeam_subset_puncturedDiscBase S.genus_pos j hr, rfl⟩ ⟨q, hq_pb, rfl⟩ hEq2)
          have hlt := punctureBall_norm_lt_quarter S.genus_pos j hr.le
          have hq_ge' : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc2)‖ := hq_ge
          rw [hrq] at hlt; linarith
        · left; refine ⟨hint'_sub_int (Or.inr hSeam), ?_⟩
          rintro ⟨_, ⟨q, ⟨hq_pb, hq_ge⟩, rfl⟩, hEq⟩
          rcases mem_iUnion.mp hSeam with ⟨j, _, ⟨p, ⟨hps, _⟩, rfl⟩, hEq2⟩
          change S.baseMap (Ψ (handleToEuc4 p)) = _ at hEq2
          rw [hΨ_handle p, hΨ_seam j p hps] at hEq2
          have hqp := isEmbedding_handleToEuc4.injective
            (S.injOn_base ⟨q, hq_pb, rfl⟩ ⟨p, punctureSeam_subset_puncturedDiscBase S.genus_pos j hps, rfl⟩ (hEq.trans hEq2.symm))
          have hlt := punctureBall_norm_lt_quarter S.genus_pos j hps.le
          have hq_ge' : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc2)‖ := hq_ge
          rw [← hqp] at hlt; linarith
      · rintro (⟨hyI, hynK⟩ | ⟨z, ⟨h1, h2, h3⟩, rfl⟩)
        · rw [S.intSet_eq] at hyI
          rcases hyI with (⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hpj⟩, rfl⟩, rfl⟩ | hT) | hSeam
          · have hplt : ‖(p.1 : Euc2)‖ < 1 / 2 := by
              by_contra hge; push Not at hge
              exact hynK ⟨handleToEuc4 p, ⟨p, ⟨fun j => (hpj j).le, hge⟩, rfl⟩, rfl⟩
            left; left; refine ⟨handleToEuc4 p, ⟨p, ⟨⟨hp1, hp2⟩, hpj⟩, rfl⟩, ?_⟩
            change S.baseMap (Ψ (handleToEuc4 p)) = _; rw [hΨ_handle p, hΨ_id_half p hplt.le]
          · exact Or.inl (Or.inr hT)
          · right; rcases mem_iUnion.mp hSeam with ⟨j, _, ⟨p, ⟨hps, hp2⟩, rfl⟩, rfl⟩
            refine mem_iUnion.mpr ⟨j, handleToEuc4 p, ⟨p, ⟨hps, hp2⟩, rfl⟩, ?_⟩
            change S.baseMap (Ψ (handleToEuc4 p)) = _; rw [hΨ_handle p, hΨ_seam j p hps]
        · let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h2.le⟩,
            ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h3.le⟩)
          have hz_eq : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
          left; left; refine ⟨handleToEuc4 p, ⟨p, ⟨⟨mem_ball_zero_iff.mpr h2, mem_ball_zero_iff.mpr h3⟩, fun j => ?_⟩, rfl⟩, by rw [hz_eq]⟩
          by_contra hle; push Not at hle
          have := punctureBall_norm_lt_quarter S.genus_pos j hle
          dsimp [p] at this; linarith
    rw [hEq_int]
    exact (S.toThickened.isOpen_intSet.sdiff hKout_cl).union
      (p181_open_image_of_bij_fderiv hbaseDom'_o hUout4_o hUout4_sub hbaseM'_cd hbaseM'_bij)
  have hcore_eq' : S.toThickened.coreSurface =
      baseM' '' (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩ {p : StandardHandle | (p.2 : Euc2) = 0})) ∪
      ⋃ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorusCore := by
    rw [S.coreSurface_eq]; congr 1; ext y
    simp only [mem_image, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨p, ⟨hp, hp0⟩, rfl⟩, rfl⟩
      refine ⟨handleToEuc4 p, ⟨p, ⟨hp, hp0⟩, rfl⟩, ?_⟩
      change S.baseMap (Ψ (handleToEuc4 p)) = _; rw [hΨ_handle p]
      congr 1; exact congrArg handleToEuc4 (Prod.ext rfl (Subtype.ext (by simp [Ψ_h, hp0, hgv_zero])))
    · rintro ⟨_, ⟨p, ⟨hp, hp0⟩, rfl⟩, rfl⟩
      refine ⟨handleToEuc4 p, ⟨p, ⟨hp, hp0⟩, rfl⟩, ?_⟩
      change _ = S.baseMap (Ψ (handleToEuc4 p)); rw [hΨ_handle p]
      congr 1; exact congrArg handleToEuc4 (Prod.ext rfl (Subtype.ext (by simp [Ψ_h, hp0, hgv_zero])))
  let T' : ThickenedSurface4D b' :=
    { genus := S.toThickened.genus
      thickening := thick'
      isCompact_thickening := hthick'_cpt
      disjoint_K := S.toThickened.disjoint_K.mono_left hthick'_sub
      bdry_subset := by
        rintro _ ⟨q, rfl⟩; left
        refine ⟨handleToEuc4 q.1, ⟨q.1, fun j => ?_, rfl⟩, ?_⟩
        · by_contra hlt; push Not at hlt
          have h1 := punctureBall_norm_lt_quarter S.genus_pos j hlt.le
          rw [mem_sphere_zero_iff_norm.mp q.2] at h1; linarith
        · change S.baseMap (Ψ (handleToEuc4 q.1)) = G.b.map (attMap q)
          rw [hΨ_handle q.1, S.agrees_b (attMap q)]
      intSet := intSet'
      isOpen_intSet := hint'_open
      intSet_subset := by
        rintro y ((⟨_, ⟨p, ⟨⟨_, _⟩, hpj⟩, rfl⟩, rfl⟩ | hT) | hSeam)
        · exact Or.inl ⟨handleToEuc4 p, ⟨p, fun j => (hpj j).le, rfl⟩, rfl⟩
        · right; rcases mem_iUnion.mp hT with ⟨j, z, ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩, rfl⟩
          exact mem_iUnion.mpr ⟨j, _, ⟨(a, b), ⟨show (1 / 16 : ℝ) ≤ ‖a.1.1 - torusBaseE0‖ ^ 2 + ‖a.2.1 - torusBaseE0‖ ^ 2 from le_of_lt ha, trivial⟩, rfl⟩, rfl⟩
        · left; rcases mem_iUnion.mp hSeam with ⟨j, _, ⟨p, ⟨hps, _⟩, rfl⟩, rfl⟩
          exact ⟨handleToEuc4 p, ⟨p, punctureSeam_subset_puncturedDiscBase S.genus_pos j hps, rfl⟩, rfl⟩
      coreSurface := S.toThickened.coreSurface
      isCompact_coreSurface := S.toThickened.isCompact_coreSurface
      coreSurface_subset := by
        rw [hcore_eq']
        refine union_subset_union (image_mono (image_mono inter_subset_left))
          (iUnion_mono fun j => image_mono (by
            rintro _ ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩))
      isSmooth2DTrace_core := S.toThickened.isSmooth2DTrace_core
      core_bdry_subset := by
        rintro _ ⟨z, -, rfl⟩
        have hq : attMap ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩ =
            ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩ :=
          Subtype.ext (Prod.ext rfl (Subtype.ext (hgv_zero _)))
        change G.b.map (attMap _) ∈ S.toThickened.coreSurface
        rw [hq]; exact S.toThickened.core_bdry_subset ⟨z, trivial, rfl⟩
      basisA := S.toThickened.basisA
      basisB := S.toThickened.basisB
      basisA_subset := fun j => (S.basisA_subset_bdry j).trans (sdiff_subset.trans
        ((subset_iUnion (fun i => S.torusMap i '' modelPuncturedTorus4D) j).trans subset_union_right))
      basisB_subset := fun j => (S.basisB_subset_bdry j).trans (sdiff_subset.trans
        ((subset_iUnion (fun i => S.torusMap i '' modelPuncturedTorus4D) j).trans subset_union_right))
      basis_pairwiseDisjoint := S.toThickened.basis_pairwiseDisjoint }
  let S' : SmoothModelSurfaceStage4D b' :=
    { toThickened := T'
      genus_pos := S.genus_pos
      baseMap := baseM'
      baseOpenDom := baseDom'
      isOpen_baseOpenDom := hbaseDom'_o
      contMDiffOn_baseMap := hbaseM'_cd
      bij_fderiv_baseMap := hbaseM'_bij
      base_subset_dom := hbase_sub_dom'
      injOn_base := hinj_base'
      agrees_b := fun q => by change S.baseMap (Ψ (handleToEuc4 q.1)) = G.b.map (attMap q); rw [hΨ_handle, S.agrees_b (attMap q)]
      torusMap := S.torusMap
      torusOpenDom := S.torusOpenDom
      isOpen_torusOpenDom := S.isOpen_torusOpenDom
      contMDiffOn_torusMap := S.contMDiffOn_torusMap
      bij_fderiv_torusMap := S.bij_fderiv_torusMap
      torus_subset_dom := S.torus_subset_dom
      injOn_torus := S.injOn_torus
      torus_pw_disjoint := S.torus_pw_disjoint
      seamParam := S.seamParam
      seam_glue := fun j p => by
        have hp_seam : punctureSeamMap S.toThickened.genus S.genus_pos j p ∈ punctureSeam S.toThickened.genus j := by
          change ‖(punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus • (p.1.1 : Euc2)) -
            punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos S.genus_pos),
            mem_sphere_zero_iff_norm.mp p.2, mul_one]
        change S.baseMap (Ψ (handleToEuc4 _)) = _
        rw [hΨ_handle, hΨ_seam j _ hp_seam, S.seam_glue j p]
      base_inter_torus := hbase_inter_torus'
      thickening_eq := rfl
      intSet_eq := rfl
      coreSurface_eq := hcore_eq'
      basisA_subset_bdry := fun j => (S.basisA_subset_bdry j).trans (sdiff_subset_sdiff Subset.rfl hint'_sub_int)
      basisB_subset_bdry := fun j => (S.basisB_subset_bdry j).trans (sdiff_subset_sdiff Subset.rfl hint'_sub_int)
      basisA_eq := S.basisA_eq
      basisB_eq := S.basisB_eq }
  let grope' : SmoothModelGrope4D b' 2 :=
    { stage := S'
      childA := G.grope.childA
      childB := G.grope.childB
      childA_inter_stage := fun j => Subset.antisymm
        ((inter_subset_inter_right _ hthick'_sub).trans (G.grope.childA_inter_stage j).subset)
        (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G.grope.childA j)) (S'.toThickened.basisA_subset j))
      childB_inter_stage := fun j => Subset.antisymm
        ((inter_subset_inter_right _ hthick'_sub).trans (G.grope.childB_inter_stage j).subset)
        (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G.grope.childB j)) (S'.toThickened.basisB_subset j))
      child_body_pw := G.grope.child_body_pw
      child_openCaps_disj_body := fun x =>
        (G.grope.child_openCaps_disj_body x).mono_right
          (union_subset_union (union_subset_union hthick'_sub Subset.rfl) Subset.rfl) }
  have hbody'_sub : grope'.bodyCarrier ⊆ G.grope.bodyCarrier :=
    union_subset_union (union_subset_union hthick'_sub Subset.rfl) Subset.rfl
  have hcollar' : (Φ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (grope'.stage.baseMap ∘ complexTwoToEuc4CLE_A8) := by
    refine G.collar.trans ?_
    let U_v : Set complexTwoSpace := {w : complexTwoSpace | ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).2‖ < a}
    have hUv_o : IsOpen U_v := isOpen_lt
      (continuous_snd.comp (contDiff_euc4ToEuc2Prod.continuous.comp complexTwoToEuc4CLE_A8.continuous)).norm continuous_const
    have hUv_sub : attachingCircle ⊆ U_v := fun w hw => by
      rcases attachingCircle_iff.mp hw with ⟨_, hw2⟩
      change ‖complexToEuc2CLE_A8 w.2‖ < a; rw [hw2, map_zero, norm_zero]; exact ha0
    filter_upwards [hUv_o.mem_nhdsSet.mpr hUv_sub] with w hw
    change S.baseMap (complexTwoToEuc4CLE_A8 w) = S.baseMap (Ψ (complexTwoToEuc4CLE_A8 w))
    congr 1; dsimp only [Ψ]; rw [hgv_id_v _ hw, euc2ProdToEuc4_euc4ToEuc2Prod]
  let G' : P1BStep3OutletHeight2Grope orient K_obs g Φ :=
    { b := b'
      grope := grope'
      collar := hcollar'
      leaf_pw := fun ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ hne => by
        cases i₁ <;> cases i₂ <;> exact G.leaf_pw hne
      leaf_open_body := fun ⟨j, i⟩ => by
        rcases i with i | i
        · exact (G.leaf_open_body ⟨j, Sum.inl i⟩).mono_right hbody'_sub
        · exact (G.leaf_open_body ⟨j, Sum.inr i⟩).mono_right hbody'_sub
      leaf_transverse := fun ⟨j, i⟩ => by
        rcases i with i | i
        · exact G.leaf_transverse ⟨j, Sum.inl i⟩
        · exact G.leaf_transverse ⟨j, Sum.inr i⟩
      leaf_fin := fun ⟨j, i⟩ => by
        rcases i with i | i
        · exact G.leaf_fin ⟨j, Sum.inl i⟩
        · exact G.leaf_fin ⟨j, Sum.inr i⟩
      leaf_no_triple := fun ⟨j, i⟩ => by
        rcases i with i | i
        · exact G.leaf_no_triple ⟨j, Sum.inl i⟩
        · exact G.leaf_no_triple ⟨j, Sum.inr i⟩
      leaf_balanced := fun ⟨j, i⟩ => by
        rcases i with i | i
        · exact G.leaf_balanced ⟨j, Sum.inl i⟩
        · exact G.leaf_balanced ⟨j, Sum.inr i⟩
      obs_clear := G.obs_clear.mono_left (union_subset_union hbody'_sub Subset.rfl) }
  refine ⟨G', hb'_sub_Uatt, hbody'_sub, rfl, rfl, union_subset_union hbody'_sub Subset.rfl, ?_,
    fun ⟨j, i⟩ => ⟨⟨j, i⟩, by cases i <;> rfl⟩⟩
  -- `G'.grope.carrier \ range b'.map ⊆ G.grope.carrier \ range G.b.map`:
  rintro y ⟨hy, hnb'⟩
  refine ⟨(union_subset_union hbody'_sub Subset.rfl) hy, fun hbg => ?_⟩
  rcases hy with ((hySt | hyCA) | hyCB) | hyCaps
  · rcases hySt with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyTor
    · by_cases hp1 : ‖(p.1 : Euc2)‖ = 1
      · let qp : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact hnb' ⟨qp, by
          change G.b.map (attMap qp) = S.baseMap (Ψ (handleToEuc4 p))
          rw [hΨ_handle, S.agrees_b (attMap qp)]⟩
      · rcases hbg with ⟨q, hq⟩
        rw [← S.agrees_b q] at hq
        have hq_pb : q.1 ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j => by
          by_contra hlt; push Not at hlt
          have h1 := punctureBall_norm_lt_quarter S.genus_pos j hlt.le
          rw [mem_sphere_zero_iff_norm.mp q.2] at h1; linarith
        change S.baseMap (handleToEuc4 q.1) = S.baseMap (Ψ (handleToEuc4 p)) at hq
        rw [hΨ_handle p] at hq
        have hEq := isEmbedding_handleToEuc4.injective (S.injOn_base ⟨q.1, hq_pb, rfl⟩ ⟨Ψ_h p, hΨ_h_pb hp, rfl⟩ hq)
        have hn1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        have hEq1 : (q.1.1 : Euc2) = ((Ψ_h p).1 : Euc2) := congrArg (fun x : StandardHandle => (x.1 : Euc2)) hEq
        exact hp1 (hEq1 ▸ hn1)
    · rcases mem_iUnion.mp hyTor with ⟨j, hj⟩
      exact Set.disjoint_left.mp (S.torus_disjoint_bdry j) hj hbg
  · rcases mem_iUnion.mp hyCA with ⟨j, hj⟩
    have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (h := 1) (G.grope.childA j) ∩ S.toThickened.thickening :=
      ⟨hj, S.toThickened.bdry_subset hbg⟩
    rw [G.grope.childA_inter_stage j] at hmem
    exact Set.disjoint_left.mp (S.torus_disjoint_bdry j) (S.basisA_subset_bdry j hmem).1 hbg
  · rcases mem_iUnion.mp hyCB with ⟨j, hj⟩
    have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (h := 1) (G.grope.childB j) ∩ S.toThickened.thickening :=
      ⟨hj, S.toThickened.bdry_subset hbg⟩
    rw [G.grope.childB_inter_stage j] at hmem
    exact Set.disjoint_left.mp (S.torus_disjoint_bdry j) (S.basisB_subset_bdry j hmem).1 hbg
  · exact Set.disjoint_left.mp (p1bStep3_p181_height2_capsCarrier_disj_bdy G.grope) hyCaps hbg

end ShrinkBdyNormal

/-! ## Section 2 — Handle Dual Environment & Live Height-2 Slot Structures -/

section HandleDualPackets

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι_P : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι_P}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Handle-Level Dual Environment (`P1BStep3P181HandleDualEnv`)**:
Encapsulates the fixed Stage-2/Stage-3 exterior collar geometry `(S₂', j', S_B, D_ext)` for one
handle `(T6, dec, i₁, i₂)` inside open room `Ω_pkg`. -/
structure P1BStep3P181HandleDualEnv
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (Ω_pkg : Set M) where
  hr₃_W : (dec.r₃ i₁ i₂).surface.image ⊆ T6.W
  hΩ_open : IsOpen Ω_pkg
  hΩ_obs : Disjoint Ω_pkg OG.obstacleWExt
  b₂' : FramedDiskBoundary M OG.obstacleWExt
  S₂' : SmoothModelSurfaceStage4D b₂'
  j' : Fin S₂'.toThickened.genus
  S_B : SmoothModelSurfaceStage4D (S₂'.toThickened.basisB j')
  ε_ext : ℝ
  α_ext : ℝ
  ρ_ext : ℝ
  Λ_c : ℝ
  δ_B : ℝ
  δ_B' : ℝ
  ρ_tor : ℝ
  lam_tor : ℝ
  hε0 : 0 < ε_ext
  hρext0 : 0 < ρ_ext
  hρext32 : ρ_ext ≤ 1 / 32
  hΛc0 : 0 < Λ_c
  hδB8 : δ_B ≤ 1 / 8
  hδB'4 : δ_B' ≤ δ_B / 4
  hlam0 : 0 < lam_tor
  hlam1 : lam_tor ≤ 1
  b_ext : FramedDiskBoundary M OG.obstacleWExt
  D_ext : SmoothCap4D b_ext
  hDext_R3 : ∀ y ∈ Set.range D_ext.disc.framing, y ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image → y ∈ S_B.toThickened.coreSurface
  hDext_formula : ∀ p : StandardHandle,
    D_ext.disc.framing p = S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext (extAffMerid (handleToEuc4 p)))
  hDext_hits : ∀ s : ℝ, (hs : |s| ≤ 1 / 8) →
    let u_hit : Euc2 := extMeridHitPt ε_ext Λ_c ρ_ext s
    let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (by
      have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by rw [euc2_norm_sq_expand]; simp
      nlinarith [(abs_le.mp hs).1, (abs_le.mp hs).2, norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)])⟩
    1 - δ_B' < ‖u_hit‖ ∧ ‖u_hit‖ < 1 ∧
    D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) =
      S_B.baseMap (euc2ProdToEuc4 (u_hit, 0)) ∧
    (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
      D_ext.disc.framing (x, v_s) = y →
      x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_hit, 0))) ∧
    IsManifoldTransverseAt 4
      (fun x : Euc2 => S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
        (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
      (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_hit
  hSB_collar_r3 : ∀ u : Euc2, (hu_lo : 1 - δ_B / 4 ≤ ‖u‖) → ‖u‖ ≤ 1 →
    have hu_pos : 0 < ‖u‖ := by linarith only [hu_lo, hδB8]
    have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    let z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
    z_u ∈ (dec.r₃ i₁ i₂).surface.sites.puncturedDisk ∧
    (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)) ∧
    S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion z_u))
  huInv_open : ∀ U : Set Euc2, IsOpen U → (∀ u ∈ U, 1 - δ_B / 4 < ‖u‖ ∧ ‖u‖ < 1) →
    IsOpen ((fun u : Euc2 =>
      if hu : ‖u‖ = 0 then (0 : ℂ) else
      let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)),
          inv_mul_cancel₀ hu]
      (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val) '' U)
  hOff_core : ∀ (u_p v_p : Euc2), 1 - δ_B' < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
    S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ T6.Φ '' (dec.r₃ i₁ i₂).surface.image

/-- Complex planar coordinate on `(dec.r₃ i₁ i₂).surface` corresponding to collar point `u ∈ Euc2`. -/
def P1BStep3P181HandleDualEnv.zOf
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {Ω_pkg : Set M} (env : P1BStep3P181HandleDualEnv T6 dec i₁ i₂ Ω_pkg) (u : Euc2) : ℂ :=
  if hu : ‖u‖ = 0 then 0 else
  let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
  (1 - env.ρ_tor * (1 + env.Λ_c * (1 - ‖u‖))) •
    (p1bStep3_pinchBridgeCircle env.lam_tor (unitCircleEquivBoundaryS1_A9.symm
      ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val

/-- Unique Stage-3 planar hit point `zHit α ∈ ℂ` of the core of `D_ext.subCap α ρ`. -/
def P1BStep3P181HandleDualEnv.zHit
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {Ω_pkg : Set M} (env : P1BStep3P181HandleDualEnv T6 dec i₁ i₂ Ω_pkg) (α : ℝ) : ℂ :=
  env.zOf (extMeridHitPt env.ε_ext env.Λ_c env.ρ_ext (Real.sin α))

/-- **Single Live Height-2 Dual Slot (`P1BStep3P181HandleSlot env`)**:
Holds one private height-2 capped grope + embedded meridian `(T_slot, D_slot)` inside `Ω_pkg`
capable of being shrunk into any round planar guard ball (`.shrinkIntoBall`) or split on-demand
into `N` balanced `P1BStep3SurfaceDualSpheres` (`.split`). -/
structure P1BStep3P181HandleSlot
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {Ω_pkg : Set M} (env : P1BStep3P181HandleDualEnv T6 dec i₁ i₂ Ω_pkg) where
  α_slot : ℝ
  ρ_slot : ℝ
  hα_slot : |α_slot| ≤ 1 / 16
  hρ_slot0 : 0 < ρ_slot
  hρ_slot32 : ρ_slot ≤ 1 / 32
  b_slot : FramedDiskBoundary M OG.obstacleWExt
  T_slot : SmoothModelGrope4D b_slot 2
  D_slot : SmoothCap4D b_slot
  hT_sub_Ω : T_slot.carrier ⊆ Ω_pkg
  hT_disj_base : Disjoint T_slot.carrier T6.baseCarrier
  hD_sub_Ω : Set.range D_slot.disc.framing ⊆ Ω_pkg
  hD_inj : Function.Injective D_slot.disc.framing
  hD_rng_ext : Set.range D_slot.disc.framing ⊆ Set.range env.D_ext.disc.framing
  hD_fr : ∀ p : StandardHandle,
    D_slot.disc.framing p = (env.D_ext.subCap hα_slot hρ_slot0 hρ_slot32).disc.framing p
  hD_open_disj_T : Disjoint (D_slot.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) T_slot.carrier
  hT_open_disj_D : Disjoint T_slot.openCapsCarrier (Set.range D_slot.disc.framing)

/-- Compact carrier `T_slot.carrier ∪ range D_slot.disc.framing` of a height-2 slot. -/
def P1BStep3P181HandleSlot.closedCarrier
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {Ω_pkg : Set M} {env : P1BStep3P181HandleDualEnv T6 dec i₁ i₂ Ω_pkg}
    (S : P1BStep3P181HandleSlot env) : Set M :=
  S.T_slot.carrier ∪ Set.range S.D_slot.disc.framing

lemma P1BStep3P181HandleSlot.isCompact_closedCarrier
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {Ω_pkg : Set M} {env : P1BStep3P181HandleDualEnv T6 dec i₁ i₂ Ω_pkg}
    (S : P1BStep3P181HandleSlot env) : IsCompact S.closedCarrier :=
  ((SmoothModelGrope4D.isCompact_bodyCarrier S.T_slot).union
    (SmoothModelGrope4D.isCompact_capsCarrier S.T_slot)).union
    (isCompact_range S.D_slot.disc.framing.continuous)

lemma P1BStep3P181HandleSlot.closedCarrier_subset_Ω
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {Ω_pkg : Set M} {env : P1BStep3P181HandleDualEnv T6 dec i₁ i₂ Ω_pkg}
    (S : P1BStep3P181HandleSlot env) : S.closedCarrier ⊆ Ω_pkg :=
  union_subset S.hT_sub_Ω S.hD_sub_Ω

/-- Unique Stage-3 planar hit point `S.zCenter ∈ ℂ` of `S.D_slot.disc.core`. -/
def P1BStep3P181HandleSlot.zCenter
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {Ω_pkg : Set M} {env : P1BStep3P181HandleDualEnv T6 dec i₁ i₂ Ω_pkg}
    (S : P1BStep3P181HandleSlot env) : ℂ :=
  env.zHit S.α_slot

omit [SecondCountableTopology M] in
private lemma p181_subCap_framing_apply_02B2 {K_o : Set M} {b : FramedDiskBoundary M K_o}
    (C : SmoothCap4D b) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (p : StandardHandle) :
    (C.subCap hα hρ0 hρ32).disc.framing p =
      C.disc.framing (p.1, ⟨WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0, Real.sin α + ρ * (p.2 : Euc2) 1],
        mem_closedBall_zero_iff.mpr (by
          have h1 : |Real.sin α| ≤ 1 / 16 := Real.abs_sin_le_abs.trans hα
          have hp0 : |(p.2 : Euc2) 0| ≤ 1 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
          have hp1 : |(p.2 : Euc2) 1| ≤ 1 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
          have hsq : ‖(WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0, Real.sin α + ρ * (p.2 : Euc2) 1] : Euc2)‖ ^ 2 =
              (ρ * (p.2 : Euc2) 0) ^ 2 + (Real.sin α + ρ * (p.2 : Euc2) 1) ^ 2 := by
            rw [euc2_norm_sq_expand]; simp
          have ha : |ρ * (p.2 : Euc2) 0| ≤ 1 / 32 := by
            rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg ((p.2 : Euc2) 0)]
          have hb : |Real.sin α + ρ * (p.2 : Euc2) 1| ≤ 3 / 32 := by
            calc |Real.sin α + ρ * (p.2 : Euc2) 1| ≤ |Real.sin α| + |ρ * (p.2 : Euc2) 1| := abs_add_le _ _
              _ = |Real.sin α| + ρ * |(p.2 : Euc2) 1| := by rw [abs_mul, abs_of_pos hρ0]
              _ ≤ 3 / 32 := by nlinarith [abs_nonneg ((p.2 : Euc2) 1)]
          nlinarith [(abs_le.mp ha).1, (abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp hb).2,
            norm_nonneg (WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0, Real.sin α + ρ * (p.2 : Euc2) 1] : Euc2)])⟩) := by
  rw [← (C.subCap hα hρ0 hρ32).disc.extMap_eq p, ← C.disc.extMap_eq]
  rfl

lemma P1BStep3P181HandleSlot.zCenter_props
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {Ω_pkg : Set M} {env : P1BStep3P181HandleDualEnv T6 dec i₁ i₂ Ω_pkg}
    (S : P1BStep3P181HandleSlot env) :
    S.zCenter ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2) ∧
    S.D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
      T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion S.zCenter)) ∧
    (∀ w : ClosedD2, S.D_slot.disc.core w ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image → (w : Euc2) = 0) := by
  have hs0 : |Real.sin S.α_slot| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans S.hα_slot).trans (by norm_num)
  let u_c : Euc2 := extMeridHitPt env.ε_ext env.Λ_c env.ρ_ext (Real.sin S.α_slot)
  have hhit := env.hDext_hits (Real.sin S.α_slot) hs0
  have hu_pos : 0 < ‖u_c‖ := by linarith only [hhit.1, env.hδB'4, env.hδB8]
  have hcol := env.hSB_collar_r3 u_c (by linarith only [hhit.1, env.hδB'4]) hhit.2.1.le
  have hz_eq : S.zCenter = (1 - env.ρ_tor * (1 + env.Λ_c * (1 - ‖u_c‖))) •
      (p1bStep3_pinchBridgeCircle env.lam_tor (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u_c‖⁻¹ • u_c, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne'])⟩)).val := by
    dsimp only [P1BStep3P181HandleSlot.zCenter, P1BStep3P181HandleDualEnv.zHit, P1BStep3P181HandleDualEnv.zOf]
    rw [dite_eq_right hu_pos.ne']
  have hcore_eq : ∀ w : ClosedD2, S.D_slot.disc.core w =
      env.D_ext.disc.framing (w, ⟨WithLp.toLp 2 ![0, Real.sin S.α_slot], mem_closedBall_zero_iff.mpr (by
        have hsq : ‖(WithLp.toLp 2 ![0, Real.sin S.α_slot] : Euc2)‖ ^ 2 = Real.sin S.α_slot ^ 2 := by
          rw [euc2_norm_sq_expand]; simp
        nlinarith [(abs_le.mp hs0).1, (abs_le.mp hs0).2, norm_nonneg (WithLp.toLp 2 ![0, Real.sin S.α_slot] : Euc2)])⟩) := fun w => by
    change S.D_slot.disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [S.hD_fr, p181_subCap_framing_apply_02B2 env.D_ext S.hα_slot S.hρ_slot0 S.hρ_slot32]
    congr 1; exact Prod.ext rfl (Subtype.ext (by ext i; fin_cases i <;> simp))
  refine ⟨hz_eq.symm ▸ hcol.2.1 hhit.2.1, ?_, ?_⟩
  · rw [hcore_eq ⟨0, mem_closedBall_self zero_le_one⟩, hhit.2.2.1, hz_eq]; exact hcol.2.2
  · intro w hw
    have hSB : S.D_slot.disc.core w ∈ env.S_B.toThickened.coreSurface :=
      env.hDext_R3 _ (S.hD_rng_ext (S.D_slot.disc.range_core_subset (mem_range_self w))) hw
    exact congrArg Subtype.val (hhit.2.2.2.1 w _ hSB (hcore_eq w).symm).1

/-- **In-Place Shrinking of a Live Slot into a Round Planar Guard Ball**:
Shrinks `(T_slot, D_slot)` so `range D_slot'.disc.framing ∩ T6.Φ '' r₃.image ⊆ ψ_pl '' ball S.zCenter r_z`,
preserving `S'.zCenter = S.zCenter` and `S'.closedCarrier ⊆ S.closedCarrier`! -/
theorem P1BStep3P181HandleSlot.shrinkIntoBall
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {Ω_pkg : Set M} {env : P1BStep3P181HandleDualEnv T6 dec i₁ i₂ Ω_pkg}
    (S : P1BStep3P181HandleSlot env) {r_z : ℝ} (hrz0 : 0 < r_z)
    (hB_sub : closedBall S.zCenter r_z ⊆
      ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk (3 / 4))) :
    ∃ S' : P1BStep3P181HandleSlot env,
      S'.α_slot = S.α_slot ∧
      S'.closedCarrier ⊆ S.closedCarrier ∧
      Set.range S'.D_slot.disc.framing ∩ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
        T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization ''
          ((dec.r₃ i₁ i₂).surface.sites.planeInclusion '' ball S.zCenter r_z)) := by
  let S3 := (dec.r₃ i₁ i₂).surface
  have hB_src : ball S.zCenter r_z ⊆ S3.sites.planeChartSource := fun z hz => by
    have h34 := (hB_sub (ball_subset_closedBall hz)).2
    rw [HandleSites.planeChartSource, S3.sites.remainingPlane_iff]
    intro p hp hm
    exact S3.sites.remainingPlane_iff.mp h34 p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
  have hUb_open : IsOpen (S3.sites.planeInclusion '' ball S.zCenter r_z) :=
    (S3.sites.diffeoOn_planeInclusion.mono hB_src).image isOpen_ball
  let K_rem : Set M := T6.Φ '' (S3.parametrization '' (S3.sites.surface \ S3.sites.planeInclusion '' ball S.zCenter r_z))
  have hKrem_cl : IsClosed K_rem :=
    (((S3.sites.isCompact_surface.diff hUb_open).image_of_continuousOn
      (S3.continuousOn_parametrization.mono sdiff_subset)).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((image_mono sdiff_subset).trans env.hr₃_W))).isClosed
  have hCore_V : Set.range S.D_slot.disc.core ⊆ K_remᶜ := by
    rintro _ ⟨w, rfl⟩ ⟨_, ⟨a, ⟨ha_s, ha_n⟩, rfl⟩, hEq⟩
    have hw0 := S.zCenter_props.2.2 w (hEq ▸ mem_image_of_mem _ (mem_image_of_mem _ ha_s))
    have hpt : S.D_slot.disc.core w = T6.Φ (S3.parametrization (S3.sites.planeInclusion S.zCenter)) := by
      have hw_eq : w = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hw0
      rw [hw_eq]; exact S.zCenter_props.2.1
    have hz_s : S3.sites.planeInclusion S.zCenter ∈ S3.sites.surface :=
      (S3.sites.planeInclusion_mem_surface_iff (hB_src (mem_ball_self hrz0))).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hB_sub (mem_closedBall_self hrz0.le)).1).le)
    have ha_eq := S3.embeddingOn_parametrization.injOn ha_s hz_s
      (T6.injective (env.hr₃_W (mem_image_of_mem _ ha_s)) (env.hr₃_W (mem_image_of_mem _ hz_s)) (hEq.trans hpt))
    exact ha_n ⟨S.zCenter, mem_ball_self hrz0, ha_eq.symm⟩
  obtain ⟨ρ', hρ'0, hρ'32, b', T', D', _, _, _, hT'_open, hT'_car, hD'_rng, hD'_open, hD'_inj, hD'_fr⟩ :=
    p1bStep3_p181_slot_shrink_into_open env.D_ext S.hα_slot S.hρ_slot0 S.hρ_slot32 S.T_slot S.D_slot
      S.hD_inj S.hD_fr hKrem_cl.isOpen_compl hCore_V zero_lt_one
  let S' : P1BStep3P181HandleSlot env :=
    { α_slot := S.α_slot
      ρ_slot := S.ρ_slot * ρ'
      hα_slot := S.hα_slot
      hρ_slot0 := mul_pos S.hρ_slot0 hρ'0
      hρ_slot32 := by nlinarith only [S.hρ_slot0, S.hρ_slot32, hρ'0, hρ'32]
      b_slot := b'
      T_slot := T'
      D_slot := D'
      hT_sub_Ω := hT'_car.trans S.hT_sub_Ω
      hT_disj_base := S.hT_disj_base.mono_left hT'_car
      hD_sub_Ω := (hD'_rng.trans inter_subset_left).trans S.hD_sub_Ω
      hD_inj := hD'_inj
      hD_rng_ext := (hD'_rng.trans inter_subset_left).trans S.hD_rng_ext
      hD_fr := hD'_fr
      hD_open_disj_T := S.hD_open_disj_T.mono hD'_open hT'_car
      hT_open_disj_D := S.hT_open_disj_D.mono hT'_open (hD'_rng.trans inter_subset_left) }
  refine ⟨S', rfl, union_subset_union hT'_car (hD'_rng.trans inter_subset_left), ?_⟩
  rintro y ⟨hyD, ⟨_, ⟨a, ha_s, rfl⟩, rfl⟩⟩
  by_contra hnot
  exact (hD'_rng hyD).2 ⟨_, ⟨a, ⟨ha_s, fun ⟨z, hz, hzEq⟩ => hnot ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, by rw [hzEq]⟩⟩, rfl⟩, rfl⟩

/-- **On-Demand Lemma 18.2 Splitting of One Live Slot into `N` Balanced `P1BStep3SurfaceDualSpheres`**. -/
theorem P1BStep3P181HandleSlot.split
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {Ω_pkg : Set M} {env : P1BStep3P181HandleDualEnv T6 dec i₁ i₂ Ω_pkg}
    (S : P1BStep3P181HandleSlot env) {K_avoid : Set M}
    (hK_cl : IsClosed K_avoid) (hDisj : Disjoint S.closedCarrier K_avoid) (N : ℕ) :
    Nonempty (P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt (dec.r₃ i₁ i₂).surface T6.Φ Ω_pkg K_avoid N) := by
  have hr3_sub_base : T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆ T6.baseCarrier := by
    have h1 : (dec.r₃ i₁ i₂).surface.image ⊆ T6.tower.support := by
      have h2 : (dec.r₃ i₁ i₂).surface.image ⊆ (dec.h₂ i₁ i₂).support := by
        rw [dec.eq₃ i₁ i₂]; exact (dec.r₃ i₁ i₂).body.trans (Tower.stage (dec.h₃ i₁ i₂))
      have h3 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support := by
        rw [dec.eq₂ i₁]; exact Tower.child_subset (dec.h₂ i₁) i₂
      have h4 : (dec.h₁ i₁).support ⊆ T6.tower.support := by
        conv_rhs => rw [dec.eq₁]
        exact Tower.child_subset dec.h₁ i₁
      exact h2.trans (h3.trans h4)
    exact (image_mono (h1.trans subset_union_left)).trans subset_union_left
  exact p1bStep3_p181_slot_split_surfaceDualSpheres T6 (dec.r₃ i₁ i₂).surface env.hr₃_W
    env.hΩ_open env.hΩ_obs hK_cl env.S₂' env.j' env.S_B
    env.hε0 env.hρext0 env.hρext32 env.hΛc0 env.hδB8 env.hδB'4 env.hlam0 env.hlam1
    env.D_ext env.hDext_R3 env.hDext_formula env.hDext_hits env.hSB_collar_r3 env.huInv_open env.hOff_core
    S.hα_slot S.hρ_slot0 S.hρ_slot32 S.T_slot S.D_slot S.hD_inj S.hD_rng_ext S.hD_fr
    S.hD_open_disj_T S.hT_open_disj_D
    (fun y hy => ⟨S.hT_sub_Ω hy, fun h => h.elim
      (fun hK => Set.disjoint_left.mp hDisj (Or.inl hy) hK)
      (fun hr3 => Set.disjoint_left.mp S.hT_disj_base hy (hr3_sub_base hr3))⟩)
    (fun y hy => ⟨S.hD_sub_Ω hy, fun hK => Set.disjoint_left.mp hDisj (Or.inr hy) hK⟩) N

end HandleDualPackets

/-! ## Section 3 — Complete Per-Handle Dual Factory (`F₇⁺` + `M_slots` Height-2 Slots) -/

section HandleDualFactory

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι_P : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι_P}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

omit [SecondCountableTopology M] in
private lemma p181_openCapsCarrier_subset_capsCarrier {K_obs : Set M} :
    ∀ {d : ℕ} {b : FramedDiskBoundary M K_obs} (G : SmoothModelGrope4D b d),
      SmoothModelGrope4D.openCapsCarrier G ⊆ SmoothModelGrope4D.capsCarrier G
  | 0, _, _C => image_subset_range _ _
  | _ + 1, _, G => union_subset_union
      (iUnion_mono fun j => p181_openCapsCarrier_subset_capsCarrier (G.childA j))
      (iUnion_mono fun j => p181_openCapsCarrier_subset_capsCarrier (G.childB j))

omit [SecondCountableTopology M] in
private lemma p181_swapAB_for_factor {K_obs : Set M} {b₂ : FramedDiskBoundary M K_obs}
    (S₂ : SmoothModelSurfaceStage4D b₂) (j : Fin S₂.toThickened.genus) (f : TorusFactor) :
    ∃ (b₂' : FramedDiskBoundary M K_obs) (S₂' : SmoothModelSurfaceStage4D b₂') (j' : Fin S₂'.toThickened.genus),
      S₂'.toThickened.thickening = S₂.toThickened.thickening ∧
      S₂'.torusMap j' '' modelPuncturedTorus4D = S₂.torusMap j '' modelPuncturedTorus4D ∧
      (∀ p, (S₂'.toThickened.basisA j').map p =
        match f with | .first => (S₂.toThickened.basisB j).map p | .second => (S₂.toThickened.basisA j).map p) ∧
      (∀ p, (S₂'.toThickened.basisB j').map p =
        match f with | .first => (S₂.toThickened.basisA j).map p | .second => (S₂.toThickened.basisB j).map p) ∧
      (∀ (side : Bool) {z : Euc4}, 0 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 2 →
        S₂'.torusMap j' (extBasisModel4D side z) =
          S₂.torusMap j (extBasisModel4D (match f with | .first => !side | .second => side) z)) ∧
      (∀ (θ φ wv : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → ‖wv‖ ≤ 1 →
        S₂'.torusMap j' (torusThickMap θ φ wv) =
          match f with
          | .first => S₂.torusMap j (torusThickMap φ θ (-wv))
          | .second => S₂.torusMap j (torusThickMap θ φ wv)) ∧
      (∀ z : Euc4, S₂'.torusMap j' z =
        match f with | .second => S₂.torusMap j z | .first => S₂.p1bStep3A_swapAB.torusMap j z) := by
  cases f
  · refine ⟨b₂.p1bStep3A_negV, S₂.p1bStep3A_swapAB, j, rfl, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_, fun _ => rfl⟩
    · change (S₂.torusMap j ∘ p1bStep3A_torusSwapInv) '' modelPuncturedTorus4D = _
      rw [Set.image_comp, p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D]
    · intro side z hlo hhi; exact S₂.p1bStep3A_swapAB_torusMap_extBasis j side hlo hhi
    · intro θ φ wv hθ hφ hwv
      change S₂.torusMap j (p1bStep3A_torusSwapInv (torusThickMap θ φ wv)) = _
      rw [p1bStep3A_torusSwapInv_torusThickMap hθ hφ (by linarith only [hwv])]
  · exact ⟨b₂, S₂, j, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ => rfl⟩

omit [SecondCountableTopology M] in
private lemma p181_Kproj_disj_of_torEq
    {K_obs : Set M} {b₂ b₂' : FramedDiskBoundary M K_obs}
    (r₂ r_dual : FramedSurface)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M} (hΦ_inj : InjOn Φ W)
    {e_r2 : OpenPartialHomeomorph (r₂.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf2 : Set r₂.sites.ambientSurface} {ρ_tube2 : ℝ}
    (he2_eq : ⇑e_r2 = r₂.chart) (hsurf2_sub : r₂.sites.surface ⊆ U_surf2)
    (htube2_sub : U_surf2 ×ˢ ball (0 : ℂ) ρ_tube2 ⊆ e_r2.source ∩ r₂.chart ⁻¹' W)
    (p_j : r₂.sites.sites) (f_tgt : TorusFactor)
    (S₂ : SmoothModelSurfaceStage4D b₂) (j : Fin S₂.toThickened.genus)
    (S₂' : SmoothModelSurfaceStage4D b₂') (j' : Fin S₂'.toThickened.genus)
    (hTor : ∀ z : Euc4, S₂'.torusMap j' z =
      match f_tgt with | .second => S₂.torusMap j z | .first => S₂.p1bStep3A_swapAB.torusMap j z)
    {ρ_tor : ℝ} (hρtor0 : 0 < ρ_tor) (hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hρtor_tube : ρ_tor < ρ_tube2)
    (hS2_tor : ∀ z : Euc4, S₂.torusMap j z =
      Φ (r₂.chart (Prod.map (r₂.sites.torusInclusion p_j.1) id
        (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 z))))
    (hRdual_split : ∀ y ∈ Φ '' r_dual.image,
      y ∉ S₂.toThickened.thickening ∨
      ∃ z_d : ℂ, 1 - ρ_tube2 < ‖z_d‖ ∧ ‖z_d‖ ≤ 1 ∧
        y = Φ (r₂.chart (r₂.sites.outletChart p_j.1 (p1bStep3_swapFactor f_tgt) 1 (z_d, 0))))
    {α ρ : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 8) :
    Disjoint (Φ '' r_dual.image)
      (S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  have hraw := p1bStep3A_Kproj_disj_r3Dual r₂ r_dual hΦ_inj he2_eq hsurf2_sub htube2_sub
    p_j f_tgt S₂ j hρtor0 hρtor_le hρtor_tube hS2_tor hRdual_split hα0 hα16 hρ0 hρ
  rw [Set.disjoint_left]; intro y hy1 ⟨w, hw, hEqw⟩
  refine Set.disjoint_left.mp hraw hy1 ⟨w, hw, ?_⟩
  cases f_tgt
  · exact (hTor w).symm.trans hEqw
  · exact (hTor w).symm.trans hEqw

/-- Auxiliary admissibility lemma: for `t = ⟨i₃, i₄, i₅, o⟩` under `(i₁, i₂d)`, the Stage-6
outlet circle `(dec.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o` lies in `(dec.h₂ i₁ i₂d).interiorSupport`
and is completely disjoint from `r₂`, `r₃(i₂)`, `r₃(i₂d)`, `r₄`, `r₅`, and all sibling `h₃', h₄', h₅'`. -/
private lemma p181_stage6_outletCircle_disj_other
    {T : Tower} (hadm : T.Admissible) (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (t : P1BStep3P181H2TermIdx dec i₁ (p1bStep3_dualStage2Outlet dec i₂)) :
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    let g_t := (dec.r₆ i₁ i₂d t.1 t.2.1 t.2.2.1).outletCircle t.2.2.2
    g_t.support ⊆ (dec.h₂ i₁ i₂d).support ∧
    Disjoint g_t.support
      ((dec.r₂ i₁).surface.image ∪ (dec.r₃ i₁ i₂).surface.image ∪
        ((dec.r₃ i₁ i₂d).surface.image ∪ (dec.r₄ i₁ i₂d t.1).surface.image ∪
          (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ∪
          (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂d i₃'.1).support) ∪
          (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂d t.1 i₄'.1).support) ∪
          (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
            (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).support))) := by
  intro i₂d g_t
  rcases t with ⟨i₃, i₄, i₅, o⟩
  have hi₂_ne : i₂d ≠ i₂ := fun h =>
    p1bStep3_swapFactor_ne i₂.1.2 (congrArg (fun x : (dec.r₂ i₁).Outlet => x.1.2) h)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hadm
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂d) (dec.h₃ i₁ i₂d)).Admissible := dec.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂d i₃) (dec.h₄ i₁ i₂d i₃)).Admissible := dec.eq₄ i₁ i₂d i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂d i₃ i₄) (dec.h₅ i₁ i₂d i₃ i₄)).Admissible := dec.eq₅ i₁ i₂d i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach (dec.r₆ i₁ i₂d i₃ i₄ i₅) (dec.h₆ i₁ i₂d i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂d i₃ i₄ i₅ ▸ ha₅.sub i₅
  have hgt_int5 : g_t.support ⊆ (dec.h₅ i₁ i₂d i₃ i₄ i₅).interiorSupport := by
    intro x hx
    have h6_out := (dec.r₆ i₁ i₂d i₃ i₄ i₅).surface.outgoingBoundary_subset_interior o.1 hx
    have hx_r6 : x ∈ (dec.r₆ i₁ i₂d i₃ i₄ i₅).support := subset_union_left h6_out.1
    refine ⟨dec.eq₆ i₁ i₂d i₃ i₄ i₅ ▸ Tower.stage _ hx_r6, fun hb => ?_⟩
    rw [dec.eq₆ i₁ i₂d i₃ i₄ i₅, Tower.attachingBoundary] at hb
    exact h6_out.2 hb
  have hgt_sup5 : g_t.support ⊆ (dec.h₅ i₁ i₂d i₃ i₄ i₅).support := hgt_int5.trans (dec.h₅ i₁ i₂d i₃ i₄ i₅).nostrict
  have hgt_int4 : g_t.support ⊆ (dec.h₄ i₁ i₂d i₃ i₄).interiorSupport := fun x hx => by
    refine ⟨dec.eq₅ i₁ i₂d i₃ i₄ ▸ Tower.child_subset _ i₅ (hgt_sup5 hx), fun hb => ?_⟩
    rw [dec.eq₅ i₁ i₂d i₃ i₄, Tower.attachingBoundary] at hb
    have hr5 : x ∈ (dec.r₅ i₁ i₂d i₃ i₄).support :=
      subset_union_left ((dec.r₅ i₁ i₂d i₃ i₄).surface.attachingBoundary_subset_image hb)
    exact Set.disjoint_left.mp (ha₅.interior_disjoint i₅) (hgt_int5 hx) hr5
  have hgt_sup4 : g_t.support ⊆ (dec.h₄ i₁ i₂d i₃ i₄).support := hgt_int4.trans (dec.h₄ i₁ i₂d i₃ i₄).nostrict
  have hgt_int3 : g_t.support ⊆ (dec.h₃ i₁ i₂d i₃).interiorSupport := fun x hx => by
    refine ⟨dec.eq₄ i₁ i₂d i₃ ▸ Tower.child_subset _ i₄ (hgt_sup4 hx), fun hb => ?_⟩
    rw [dec.eq₄ i₁ i₂d i₃, Tower.attachingBoundary] at hb
    have hr4 : x ∈ (dec.r₄ i₁ i₂d i₃).support :=
      subset_union_left ((dec.r₄ i₁ i₂d i₃).surface.attachingBoundary_subset_image hb)
    exact Set.disjoint_left.mp (ha₄.interior_disjoint i₄) (hgt_int4 hx) hr4
  have hgt_sup3 : g_t.support ⊆ (dec.h₃ i₁ i₂d i₃).support := hgt_int3.trans (dec.h₃ i₁ i₂d i₃).nostrict
  have hgt_int2 : g_t.support ⊆ (dec.h₂ i₁ i₂d).interiorSupport := fun x hx => by
    refine ⟨dec.eq₃ i₁ i₂d ▸ Tower.child_subset _ i₃ (hgt_sup3 hx), fun hb => ?_⟩
    rw [dec.eq₃ i₁ i₂d, Tower.attachingBoundary] at hb
    have hr3 : x ∈ (dec.r₃ i₁ i₂d).support :=
      subset_union_left ((dec.r₃ i₁ i₂d).surface.attachingBoundary_subset_image hb)
    exact Set.disjoint_left.mp (ha₃.interior_disjoint i₃) (hgt_int3 hx) hr3
  refine ⟨hgt_int2.trans (dec.h₂ i₁ i₂d).nostrict, ?_⟩
  refine Disjoint.union_right (Disjoint.union_right ?_ ?_)
    (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_) ?_) ?_)
  · exact (ha₂.interior_disjoint i₂d).mono hgt_int2 (dec.r₂ i₁).body
  · exact (ha₂.sibling_interior_disjoint hi₂_ne).mono hgt_int2
      ((dec.r₃ i₁ i₂).body.trans (dec.eq₃ i₁ i₂ ▸ Tower.stage _))
  · exact (ha₃.interior_disjoint i₃).mono hgt_int3 (dec.r₃ i₁ i₂d).body
  · exact (ha₄.interior_disjoint i₄).mono hgt_int4 (dec.r₄ i₁ i₂d i₃).body
  · exact (ha₅.interior_disjoint i₅).mono hgt_int5 (dec.r₅ i₁ i₂d i₃ i₄).body
  · exact disjoint_iUnion_right.mpr fun ⟨i₃', hne⟩ => (ha₃.sibling_interior_disjoint hne.symm).mono_left hgt_int3
  · exact disjoint_iUnion_right.mpr fun ⟨i₄', hne⟩ => (ha₄.sibling_interior_disjoint hne.symm).mono_left hgt_int4
  · exact disjoint_iUnion_right.mpr fun ⟨i₅', hne⟩ => (ha₅.sibling_interior_disjoint hne.symm).mono_left hgt_int5

set_option maxHeartbeats 4000000 in
/-- **Per-Handle BKKPR Prop. 18.1 Half-2 Dual Factory & `F₇⁺` Contraction
(`p1bStep3_p181_build_handle_Fplus_and_slots`)**:
Inside a private open handle room `Ω_pkg` avoiding `OG.obstacleWExt` and closed `Z_bad`:
- Builds `env : P1BStep3P181HandleDualEnv T6 dec i₁ i₂ Ω_pkg` and `M_slots` **strictly pairwise-disjoint**
  height-2 dual slots `slots : Fin M_slots → P1BStep3P181HandleSlot env` inside `Ω_pkg \ Z_bad` with
  distinct Stage-3 planar centers `slots q₁.zCenter ≠ slots q₂.zCenter`!
- Simultaneously pushes ALL Stage-8 leaf caps of `G_out` off `⋃ q, (slots q).closedCarrier`,
  contracts `G_out → F_cap` (`2 → 1 → 0_bal`), and restores exact outer collar germs, yielding
  globally pairwise core-disjoint, balanced, generic `F_cap t` with:
  - `(F_cap t).disc.core '' OpenD2 ⊆ Ω_pkg \ (Z_bad ∪ T6.baseCarrier)`,
  - `Set.range (F_cap t).disc.core ⊆ Ω_pkg \ Z_bad`,
  - `Disjoint (Set.range (F_cap t).disc.core) (slots q).closedCarrier` for ALL `t, q`! -/
theorem p1bStep3_p181_build_handle_Fplus_and_slots
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (hColL : Disjoint (Set.range T6.collar.collarMap ∪ T6.Φ '' T6.L)
      (T6.Φ '' (dec.h₁ i₁).support))
    (G_out : ∀ t : P1BStep3P181H2TermIdx dec i₁ (p1bStep3_dualStage2Outlet dec i₂),
      P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
        ((dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) t.1 t.2.1 t.2.2.1).outletCircle t.2.2.2) T6.Φ)
    (hGout_pw : Pairwise fun t₁ t₂ => Disjoint (G_out t₁).grope.carrier (G_out t₂).grope.carrier)
    (hGout_open_base : ∀ t, Disjoint ((G_out t).grope.carrier \ Set.range (G_out t).b.map) T6.baseCarrier)
    {Ω_pkg Z_bad : Set M}
    (hΩ_open : IsOpen Ω_pkg) (hΩ_obs : Disjoint Ω_pkg OG.obstacleWExt)
    (hZbad_cl : IsClosed Z_bad)
    (hΩ_tor : T6.Φ '' ((dec.r₂ i₁).surface.chart ''
      (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))) ⊆ Ω_pkg \ Z_bad)
    (hΩ_h2d : T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ⊆ Ω_pkg \ Z_bad)
    (hΩ_Gout : ∀ t, (G_out t).grope.carrier \ Set.range (G_out t).b.map ⊆ Ω_pkg \ Z_bad)
    (M_slots : ℕ) :
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    ∃ (env : P1BStep3P181HandleDualEnv T6 dec i₁ i₂ Ω_pkg)
      (slots : Fin M_slots → P1BStep3P181HandleSlot env)
      (b_F : P1BStep3P181H2TermIdx dec i₁ i₂d → FramedDiskBoundary M OG.obstacleWExt)
      (F_cap : ∀ t : P1BStep3P181H2TermIdx dec i₁ i₂d, SmoothCap4D (b_F t)),
      (∀ q, Disjoint (slots q).closedCarrier Z_bad) ∧
      (∀ q, Disjoint (slots q).closedCarrier
        (uniDual_baseRest T6 dec i₁ i₂ ∪ T6.Φ '' (dec.h₂ i₁ i₂d).support ∪
          T6.Φ '' (dec.r₂ i₁).surface.image)) ∧
      (∀ q, Disjoint (slots q).closedCarrier
        (T6.Φ '' (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, (dec.h₃ i₁ i₂ i₃).support) ∪
          T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles))) ∧
      Pairwise (fun q₁ q₂ : Fin M_slots => Disjoint (slots q₁).closedCarrier (slots q₂).closedCarrier) ∧
      Function.Injective (fun q : Fin M_slots => (slots q).zCenter) ∧
      (∀ t, (F_cap t).disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ⊆ Ω_pkg \ (Z_bad ∪ T6.baseCarrier)) ∧
      (∀ t, Set.range (F_cap t).disc.core ⊆ Ω_pkg \ Z_bad) ∧
      (∀ t q, Disjoint (Set.range (F_cap t).disc.core) (slots q).closedCarrier) ∧
      (∀ t, (T6.Φ ∘ ((dec.r₆ i₁ i₂d t.1 t.2.1 t.2.2.1).outletCircle t.2.2.2).chart) =ᶠ[𝓝ˢ attachingCircle]
        ((F_cap t).disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Pairwise (fun t₁ t₂ => Disjoint (Set.range (F_cap t₁).disc.core) (Set.range (F_cap t₂).disc.core)) ∧
      (∀ t (u v : Euc2), u ∈ ClosedD2 → v ∈ ClosedD2 → u ≠ v →
        discCoreMap4D (F_cap t).disc u = discCoreMap4D (F_cap t).disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ t (u v : Euc2), u ∈ ClosedD2 → v ∈ ClosedD2 → u ≠ v →
        discCoreMap4D (F_cap t).disc u = discCoreMap4D (F_cap t).disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D (F_cap t).disc) (discCoreMap4D (F_cap t).disc) u v) ∧
      (∀ t, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (F_cap t).disc.core p.1 = (F_cap t).disc.core p.2}.Finite) ∧
      (∀ t (u v w : Euc2), u ∈ ClosedD2 → v ∈ ClosedD2 → w ∈ ClosedD2 →
        discCoreMap4D (F_cap t).disc u = discCoreMap4D (F_cap t).disc v →
        discCoreMap4D (F_cap t).disc u = discCoreMap4D (F_cap t).disc w → u = v ∨ u = w ∨ v = w) ∧
      (∀ t, discSelfInterSignSum P.orient (F_cap t).disc = 0) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let i₂d : (dec.r₂ i₁).Outlet := p1bStep3_dualStage2Outlet dec i₂
  have hi₂_ne : i₂d ≠ i₂ := fun h =>
    p1bStep3_swapFactor_ne i₂.1.2 (congrArg (fun o : (dec.r₂ i₁).Outlet => o.1.2) h)
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  let r₃d := dec.r₃ i₁ i₂d
  have hr₂_W : r₂.surface.image ⊆ T6.W := (r₂.body.trans (Tower.stage (dec.h₂ i₁))).trans hs₂
  have hr₃_W : r₃.surface.image ⊆ T6.W :=
    r₃.body.trans ((dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂)).trans ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂))
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  have hT6base_cl : IsClosed T6.baseCarrier := by
    have h1 : IsCompact (T6.Φ '' (T6.tower.support ∪ T6.L)) :=
      (T6.tower.compact_support.union T6.compactL).image_of_continuousOn (T6.smooth.continuousOn.mono T6.base_sub)
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
    exact (h1.union (isCompact_range T6.collar.isEmbedding.continuous)).isClosed
  -- Incorporate `uniDual_baseRest T6 dec i₁ i₂` into `Z_eff` so `T_ext` and `F_cap` avoid ALL of `T6.baseCarrier`!
  obtain ⟨hKrest_cl, hKrest_tor, hKrest_h2d, hBase_part⟩ := uniDual_baseRest_props T6 dec i₁ i₂ hColL
  let Z_eff : Set M := Z_bad ∪ uniDual_baseRest T6 dec i₁ i₂
  have hZeff_cl : IsClosed Z_eff := hZbad_cl.union hKrest_cl
  have hΩ_tor_eff : T6.Φ '' (r₂.surface.chart ''
      ((r₂.surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))) ⊆ Ω_pkg \ Z_eff :=
    fun y hy => ⟨(hΩ_tor hy).1, fun h => h.elim (hΩ_tor hy).2 (Set.disjoint_right.mp hKrest_tor hy)⟩
  have hΩ_h2d_eff : T6.Φ '' (dec.h₂ i₁ i₂d).support ⊆ Ω_pkg \ Z_eff :=
    fun y hy => ⟨(hΩ_h2d hy).1, fun h => h.elim (hΩ_h2d hy).2 (Set.disjoint_right.mp hKrest_h2d hy)⟩
  have hKrest_sub_base : uniDual_baseRest T6 dec i₁ i₂ ⊆ T6.baseCarrier := by
    rintro y ((hL | hCol) | ⟨x, hx, rfl⟩)
    · exact Or.inl (image_mono subset_union_right hL)
    · exact Or.inr hCol
    · refine Or.inl ⟨x, Or.inl ?_, rfl⟩
      rw [dec.eq₁]
      rcases hx with ((hr1 | hh1) | hh2) | hh3
      · exact Tower.stage _ hr1
      · rcases mem_iUnion₂.mp hh1 with ⟨i₁', _, h⟩; exact Tower.child_subset _ i₁' h
      · rcases mem_iUnion₂.mp hh2 with ⟨i₂', _, h⟩
        exact Tower.child_subset dec.h₁ i₁ (dec.eq₂ i₁ ▸ Tower.child_subset _ i₂' h)
      · rcases mem_iUnion.mp hh3 with ⟨i₃, h⟩
        exact Tower.child_subset dec.h₁ i₁ (dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂ (dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃ h))
  -- Step 1: Shrink each `G_out t`'s boundary normal fiber into `Ω_pkg \ (Z_eff ∪ K_other_h2 t ∪ r₂ ∪ r₃)`!
  have : Finite (P1BStep3P181H2TermIdx dec i₁ i₂d) := by
    have : Finite (dec.r₃ i₁ i₂d).Outlet := inferInstance
    have : ∀ i₃, Finite (dec.r₄ i₁ i₂d i₃).Outlet := fun _ => inferInstance
    have : ∀ i₃ i₄, Finite (dec.r₅ i₁ i₂d i₃ i₄).Outlet := fun _ _ => inferInstance
    have : ∀ i₃ i₄ i₅, Finite (dec.r₆ i₁ i₂d i₃ i₄ i₅).Outlet := fun _ _ _ => inferInstance
    infer_instance
  let _ : Fintype (P1BStep3P181H2TermIdx dec i₁ i₂d) := Fintype.ofFinite _
  let S_other_c (t : P1BStep3P181H2TermIdx dec i₁ i₂d) : Set complexTwoSpace :=
    (dec.r₃ i₁ i₂d).surface.image ∪ (dec.r₄ i₁ i₂d t.1).surface.image ∪
    (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ∪
    (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂d i₃'.1).support) ∪
    (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂d t.1 i₄'.1).support) ∪
    (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
      (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).support)
  have hSoth_W : ∀ t, S_other_c t ⊆ T6.W := fun t => by
    have hsub : S_other_c t ⊆ (dec.h₂ i₁ i₂d).support := by
      have hh3 (i₃) : (dec.h₃ i₁ i₂d i₃).support ⊆ (dec.h₂ i₁ i₂d).support := dec.eq₃ i₁ i₂d ▸ Tower.child_subset _ i₃
      have hh4 (i₃ i₄) : (dec.h₄ i₁ i₂d i₃ i₄).support ⊆ (dec.h₂ i₁ i₂d).support :=
        (dec.eq₄ i₁ i₂d i₃ ▸ Tower.child_subset _ i₄).trans (hh3 i₃)
      have hh5 (i₃ i₄ i₅) : (dec.h₅ i₁ i₂d i₃ i₄ i₅).support ⊆ (dec.h₂ i₁ i₂d).support :=
        (dec.eq₅ i₁ i₂d i₃ i₄ ▸ Tower.child_subset _ i₅).trans (hh4 i₃ i₄)
      refine union_subset (union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_) ?_
      · exact (dec.r₃ i₁ i₂d).body.trans (dec.eq₃ i₁ i₂d ▸ Tower.stage _)
      · exact ((dec.r₄ i₁ i₂d t.1).body.trans (dec.eq₄ i₁ i₂d t.1 ▸ Tower.stage _)).trans (hh3 t.1)
      · exact ((dec.r₅ i₁ i₂d t.1 t.2.1).body.trans (dec.eq₅ i₁ i₂d t.1 t.2.1 ▸ Tower.stage _)).trans (hh4 t.1 t.2.1)
      · exact iUnion_subset fun i₃' => hh3 i₃'.1
      · exact iUnion_subset fun i₄' => hh4 t.1 i₄'.1
      · exact iUnion_subset fun i₅' => hh5 t.1 t.2.1 i₅'.1
    exact hsub.trans hh2d_W
  have hKoth_cl : ∀ t, IsClosed (T6.Φ '' (r₂.surface.image ∪ r₃.surface.image ∪ S_other_c t)) := fun t => by
    have : Finite (dec.r₃ i₁ i₂d).Outlet := inferInstance
    have : Finite (dec.r₄ i₁ i₂d t.1).Outlet := inferInstance
    have : Finite (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet := inferInstance
    have hc : IsCompact (r₂.surface.image ∪ r₃.surface.image ∪ S_other_c t) :=
      (r₂.surface.isCompact_image.union r₃.surface.isCompact_image).union
        ((((((dec.r₃ i₁ i₂d).surface.isCompact_image.union (dec.r₄ i₁ i₂d t.1).surface.isCompact_image).union
          (dec.r₅ i₁ i₂d t.1 t.2.1).surface.isCompact_image).union
          (isCompact_iUnion fun i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1} => (dec.h₃ i₁ i₂d i₃'.1).compact_support)).union
          (isCompact_iUnion fun i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1} => (dec.h₄ i₁ i₂d t.1 i₄'.1).compact_support)).union
          (isCompact_iUnion fun i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1} => (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).compact_support))
    exact (hc.image_of_continuousOn (T6.smooth.continuousOn.mono
      (union_subset (union_subset hr₂_W hr₃_W) (hSoth_W t)))).isClosed
  have hGsh_ex : ∀ t : P1BStep3P181H2TermIdx dec i₁ i₂d,
      ∃ G' : P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
          ((dec.r₆ i₁ i₂d t.1 t.2.1 t.2.2.1).outletCircle t.2.2.2) T6.Φ,
        Set.range G'.b.map ⊆ (Ω_pkg \ Z_eff) \ T6.Φ '' (r₂.surface.image ∪ r₃.surface.image ∪ S_other_c t) ∧
        G'.grope.carrier ⊆ (G_out t).grope.carrier ∧
        G'.grope.carrier \ Set.range G'.b.map ⊆ (G_out t).grope.carrier \ Set.range (G_out t).b.map := fun t => by
    have hdisj := p181_stage6_outletCircle_disj_other T6.admissible dec i₁ i₂ t
    have hgt_U : T6.Φ '' ((dec.r₆ i₁ i₂d t.1 t.2.1 t.2.2.1).outletCircle t.2.2.2).support ⊆
        (Ω_pkg \ Z_eff) \ T6.Φ '' (r₂.surface.image ∪ r₃.surface.image ∪ S_other_c t) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨hΩ_h2d_eff ⟨x, hdisj.1 hx, rfl⟩, ?_⟩
      rintro ⟨x', hx', hEq⟩
      have hxW : x ∈ T6.W := hh2d_W (hdisj.1 hx)
      have hx'W : x' ∈ T6.W := (union_subset (union_subset hr₂_W hr₃_W) (hSoth_W t)) hx'
      exact Set.disjoint_left.mp hdisj.2 hx ((T6.injective hx'W hxW hEq) ▸ hx')
    obtain ⟨G', hb', _, _, _, hcar', hsdiff', _⟩ :=
      p1bStep3_p181_grope2_shrinkBdyNormal P.orient (G_out t) ((hΩ_open.sdiff hZeff_cl).sdiff (hKoth_cl t)) hgt_U
    exact ⟨G', hb', hcar', hsdiff'⟩
  choose G_sh hGsh_bdy hGsh_car hGsh_sdiff using hGsh_ex
  have hGsh_pw : Pairwise fun t₁ t₂ => Disjoint (G_sh t₁).grope.carrier (G_sh t₂).grope.carrier :=
    fun t₁ t₂ hne => (hGout_pw hne).mono (hGsh_car t₁) (hGsh_car t₂)
  have hGsh_open_base : ∀ t, Disjoint ((G_sh t).grope.carrier \ Set.range (G_sh t).b.map) T6.baseCarrier :=
    fun t => (hGout_open_base t).mono_left (hGsh_sdiff t)
  have hGsh_sub_Ω : ∀ t, (G_sh t).grope.carrier ⊆ Ω_pkg \ Z_eff := fun t y hy => by
    by_cases hb : y ∈ Set.range (G_sh t).b.map
    · exact (hGsh_bdy t hb).1
    · have hs := hGsh_sdiff t ⟨hy, hb⟩
      exact ⟨(hΩ_Gout t hs).1, fun h => h.elim (hΩ_Gout t hs).2
        (fun hR => Set.disjoint_left.mp (hGout_open_base t) hs (hKrest_sub_base hR))⟩
  have hGsh_disj_Koth : ∀ t, Disjoint (G_sh t).grope.carrier (T6.Φ '' (r₂.surface.image ∪ r₃.surface.image ∪ S_other_c t)) := by
    intro t; rw [Set.disjoint_left]; intro y hy hK
    by_cases hb : y ∈ Set.range (G_sh t).b.map
    · exact (hGsh_bdy t hb).2 hK
    · have hbase : T6.Φ '' (r₂.surface.image ∪ r₃.surface.image ∪ S_other_c t) ⊆ T6.baseCarrier := by
        rintro _ ⟨x, hx, rfl⟩; left; refine ⟨x, Or.inl ?_, rfl⟩
        rw [dec.eq₁]; refine Tower.child_subset dec.h₁ i₁ ?_; rw [dec.eq₂ i₁]
        rcases hx with (h2 | h3) | ho
        · exact Tower.stage _ (r₂.body h2)
        · exact Tower.child_subset _ i₂ (dec.eq₃ i₁ i₂ ▸ Tower.stage _ (r₃.body h3))
        · have hh3 (i₃) : (dec.h₃ i₁ i₂d i₃).support ⊆ (dec.h₂ i₁ i₂d).support := dec.eq₃ i₁ i₂d ▸ Tower.child_subset _ i₃
          have hh4 (i₃ i₄) : (dec.h₄ i₁ i₂d i₃ i₄).support ⊆ (dec.h₂ i₁ i₂d).support :=
            (dec.eq₄ i₁ i₂d i₃ ▸ Tower.child_subset _ i₄).trans (hh3 i₃)
          have hh5 (i₃ i₄ i₅) : (dec.h₅ i₁ i₂d i₃ i₄ i₅).support ⊆ (dec.h₂ i₁ i₂d).support :=
            (dec.eq₅ i₁ i₂d i₃ i₄ ▸ Tower.child_subset _ i₅).trans (hh4 i₃ i₄)
          refine Tower.child_subset _ i₂d ?_
          rcases ho with ((((h3d | h4) | h5) | s3) | s4) | s5
          · exact dec.eq₃ i₁ i₂d ▸ Tower.stage _ (r₃d.body h3d)
          · exact hh3 t.1 (dec.eq₄ i₁ i₂d t.1 ▸ Tower.stage _ ((dec.r₄ i₁ i₂d t.1).body h4))
          · exact hh4 t.1 t.2.1 (dec.eq₅ i₁ i₂d t.1 t.2.1 ▸ Tower.stage _ ((dec.r₅ i₁ i₂d t.1 t.2.1).body h5))
          · rcases mem_iUnion.mp s3 with ⟨i₃', h⟩; exact hh3 i₃'.1 h
          · rcases mem_iUnion.mp s4 with ⟨i₄', h⟩; exact hh4 t.1 i₄'.1 h
          · rcases mem_iUnion.mp s5 with ⟨i₅', h⟩; exact hh5 t.1 t.2.1 i₅'.1 h
      exact Set.disjoint_left.mp (hGsh_open_base t) ⟨hy, hb⟩ (hbase hK)
  -- Build pairwise-disjoint compact-closure open `W_t` around `(G_sh t).grope.carrier` and `V_out t` for `02A`!
  obtain ⟨O_t0, hOt0_o, hGsh_Ot0, hOt0_pw⟩ := p1bStep3_lf_compact_disjoint_open_nbhds
    (fun t => (G_sh t).grope.carrier)
    (fun t => (SmoothModelGrope4D.isCompact_bodyCarrier (G_sh t).grope).union
      (SmoothModelGrope4D.isCompact_capsCarrier (G_sh t).grope))
    hGsh_pw (locallyFinite_of_finite _)
  have hWt_ex : ∀ t, ∃ W_t : Set M,
      IsOpen W_t ∧ (G_sh t).grope.carrier ⊆ W_t ∧
      closure W_t ⊆ O_t0 t ∩ (Ω_pkg \ T6.Φ '' (r₂.surface.image ∪ r₃.surface.image ∪ S_other_c t)) := fun t => by
    obtain ⟨W_t, hWto, hsub, hcl, _⟩ := exists_open_between_and_isCompact_closure
      ((SmoothModelGrope4D.isCompact_bodyCarrier (G_sh t).grope).union
        (SmoothModelGrope4D.isCompact_capsCarrier (G_sh t).grope))
      ((hOt0_o t).inter (hΩ_open.sdiff (hKoth_cl t)))
      (fun y hy => ⟨hGsh_Ot0 t hy, (hGsh_sub_Ω t hy).1, Set.disjoint_left.mp (hGsh_disj_Koth t) hy⟩)
    exact ⟨W_t, hWto, hsub, hcl⟩
  choose W_t hWt_o hGsh_Wt hWt_cl using hWt_ex
  let V_out (t : P1BStep3P181H2TermIdx dec i₁ i₂d) : Set M := W_t t ∩ (Ω_pkg \ (Z_eff ∪ T6.baseCarrier))
  have hVout_o : ∀ t, IsOpen (V_out t) := fun t => (hWt_o t).inter (hΩ_open.sdiff (hZeff_cl.union hT6base_cl))
  have hGsh_caps_disj_base : ∀ t, Disjoint (G_sh t).grope.capsCarrier T6.baseCarrier := fun t =>
    (hGsh_open_base t).mono_left fun y hy =>
      show y ∈ (G_sh t).grope.carrier ∧ y ∉ Set.range (G_sh t).b.map from
        ⟨Or.inr hy, Set.disjoint_left.mp (p1bStep3_p181_height2_capsCarrier_disj_bdy (G_sh t).grope) hy⟩
  let K_caps_all : Set M := ⋃ t, (G_sh t).grope.capsCarrier
  have hKcaps_cl : IsClosed K_caps_all :=
    (isCompact_iUnion fun t => SmoothModelGrope4D.isCompact_capsCarrier (G_sh t).grope).isClosed
  have hKcaps_disj_base : Disjoint K_caps_all T6.baseCarrier := disjoint_iUnion_left.mpr hGsh_caps_disj_base
  -- Step 2: Side-separated child boxes for `r₂`, open `W_clean := T6.W ∩ T6.Φ ⁻¹' (Ω_pkg \ (Z_eff ∪ K_caps_all))`!
  obtain ⟨U_c0, ρ_side, hρside_pos, hUc0_o, hUc0_W, hUc0_int, hUc0_disj, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes ha₂ T6.openW hs₂ T6.openW (Tower.nostrict _ |>.trans hs₂)
  let W_clean : Set complexTwoSpace := T6.W ∩ T6.Φ ⁻¹' (Ω_pkg \ (Z_eff ∪ K_caps_all))
  have hWcl_o : IsOpen W_clean :=
    T6.smooth.continuousOn.isOpen_inter_preimage T6.openW (hΩ_open.sdiff (hZeff_cl.union hKcaps_cl))
  have hWcl_W : W_clean ⊆ T6.W := inter_subset_left
  have hh2d_base : T6.Φ '' (dec.h₂ i₁ i₂d).support ⊆ T6.baseCarrier := by
    rintro _ ⟨x, hx, rfl⟩; left; refine ⟨x, Or.inl ?_, rfl⟩
    rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ (dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂d hx)
  have hh2d_Wcl : (dec.h₂ i₁ i₂d).support ⊆ W_clean := fun x hx =>
    ⟨hh2d_W hx, (hΩ_h2d_eff ⟨x, hx, rfl⟩).1, fun h => h.elim (hΩ_h2d_eff ⟨x, hx, rfl⟩).2
      (fun hC => Set.disjoint_left.mp hKcaps_disj_base hC (hh2d_base ⟨x, hx, rfl⟩))⟩
  let U_d_cl : Set complexTwoSpace := U_c0 i₂d ∩ W_clean
  have hUdcl_o : IsOpen U_d_cl := (hUc0_o i₂d).inter hWcl_o
  have hUdcl_int : (dec.h₂ i₁ i₂d).interiorSupport ⊆ U_d_cl := fun x hx =>
    ⟨hUc0_int i₂d hx, hh2d_Wcl ((dec.h₂ i₁ i₂d).nostrict hx)⟩
  -- SameBoundaryGerm thickenings for `i₂d` and `i₂`!
  have hgerm_d : SameBoundaryGerm (dec.h₂ i₁ i₂d).attachingBoundary.chart (r₂.outletCircle i₂d).chart := ha₂.entry i₂d
  have hgerm_s : SameBoundaryGerm r₃.surface.attachingBoundary.chart (r₂.outletCircle i₂).chart := by
    have h := ha₂.entry i₂; rwa [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at h
  obtain ⟨V_gd, hVgd_nhds, hVgd_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm_d
  obtain ⟨V_gd', hVgd'_o, hVgd'_sub, hVgd'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVgd_nhds
  obtain ⟨ε_gd, hεgd_pos, hεgd_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVgd'_o hVgd'_sub
  obtain ⟨V_gs, hVgs_nhds, hVgs_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm_s
  obtain ⟨V_gs', hVgs'_o, hVgs'_sub, hVgs'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVgs_nhds
  obtain ⟨ε_gs, hεgs_pos, hεgs_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVgs'_o hVgs'_sub
  -- Site clearances & open tubes for `r₂`, `r₃`, `r₃d`!
  obtain ⟨η₂0, hη₂0_pos, hη₂0_half, hη₂0_sites⟩ := p1bStep3_sites_exists_eta r₂.surface.sites
  let η₂ : ℝ := η₂0 / 2
  have hη₂_pos : 0 < η₂ := half_pos hη₂0_pos
  have hη₂_half : η₂ < 1 / 2 := by dsimp [η₂]; linarith
  have hη₂_sites : ∀ p ∈ r₂.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₂ :=
    fun p hp => by dsimp [η₂]; linarith [hη₂0_sites p hp]
  obtain ⟨η₃, hη₃_pos, hη₃_half, hη₃_sites⟩ := p1bStep3_sites_exists_eta r₃.surface.sites
  obtain ⟨η₃d, hη₃d_pos, hη₃d_half, hη₃d_sites⟩ := p1bStep3_sites_exists_eta r₃d.surface.sites
  obtain ⟨ρ_surf2, ρ_tube2, hρsurf2_pos, hρtube2_pos, hSurf2⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface (K := OG.obstacleWExt) r₂.surface
      (by obtain ⟨x⟩ := dec.ne₂ i₁; exact ⟨x.1, x.2⟩)
      T6.openW T6.smooth T6.regular T6.injective hr₂_W hW_obs hη₂_pos hη₂_half hη₂_sites
  obtain ⟨e_r2, U_surf2, _, _, ρ_tube0, _, _, he_eq2, _, hsurf2_sub, hρt0_pos, htube2_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₂.surface T6.openW hr₂_W
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  -- `W_clean`-clear tube around the handle torus `K_tor := torusInclusion i₂.1.1 '' puncturedTorus` of `r₂`!
  let K_tor : Set r₂.surface.sites.ambientSurface := r₂.surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus
  have hKtor_cpt : IsCompact K_tor :=
    isCompact_puncturedTorus.image_of_continuousOn
      ((r₂.surface.sites.diffeoOn_torusInclusion i₂.1.1.2).cont.mono puncturedTorus_subset_chart)
  have hKtor_sub : K_tor ⊆ r₂.surface.sites.surface := by
    rintro _ ⟨t, ht, rfl⟩; exact r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht
  have hKtor_Wcl : r₂.surface.chart '' (K_tor ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W_clean := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hmem : T6.Φ (r₂.surface.chart (s, 0)) ∈ Ω_pkg \ Z_eff := hΩ_tor_eff ⟨_, ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, rfl⟩
    have hbase : T6.Φ (r₂.surface.chart (s, 0)) ∈ T6.baseCarrier := Or.inl ⟨_, Or.inl (by
      rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ (dec.eq₂ i₁ ▸ Tower.stage _ (r₂.body ⟨s, hKtor_sub hs, rfl⟩))), rfl⟩
    exact ⟨hr₂_W ⟨s, hKtor_sub hs, rfl⟩, hmem.1, fun h => h.elim hmem.2 (fun hC => Set.disjoint_left.mp hKcaps_disj_base hC hbase)⟩
  obtain ⟨ρ_nK, hρnK_pos, hρnK_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₂.surface T6.openW hr₂_W hKtor_cpt hKtor_sub hWcl_o hKtor_Wcl
  -- Boundary tube of `r₂` inside `T6.W`.
  obtain ⟨e_b2, hb2_src, _, hb2_eq⟩ :=
    r₂.surface.attachingBoundary.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  have hOb2_o : IsOpen (e_b2.source ∩ r₂.surface.attachingBoundary.chart ⁻¹' T6.W) :=
    (hb2_eq ▸ e_b2.continuousOn).isOpen_inter_preimage e_b2.open_source T6.openW
  have hOb2_att : attachingCircle ⊆ e_b2.source ∩ r₂.surface.attachingBoundary.chart ⁻¹' T6.W :=
    fun w hw => ⟨hb2_src hw, hr₂_W (r₂.surface.attachingBoundary_subset_image ⟨w, hw, rfl⟩)⟩
  obtain ⟨ε_b2w, hεb2w_pos, hεb2w_thick⟩ :=
    isCompact_attachingCircle.exists_thickening_subset_open hOb2_o hOb2_att
  let ρ_b2w : ℝ := min (ε_b2w / 4) (1 / 4)
  have hρb2w_pos : 0 < ρ_b2w := lt_min (by positivity) (by norm_num)
  obtain ⟨C_η2, hCη2_pos, hCη2_bd⟩ := p1bStep3_collarChi_deriv_bound hη₂_pos
  -- Uniform `η_c, δ_c, Λ_c`:
  let e1 : ℝ := min (min (1 / 4) (η₃ / 2)) (min (η₃d / 2) (ρ_tube2 / 2))
  let e2 : ℝ := min (min (ρ_tube0 / 2) (4 * ρ_side)) (min (4 * ρ_nK) (min (2 * ε_gd) (2 * ε_gs)))
  let η_c : ℝ := min e1 e2
  have he1_0 : 0 < e1 := lt_min (lt_min (by norm_num) (half_pos hη₃_pos)) (lt_min (half_pos hη₃d_pos) (half_pos hρtube2_pos))
  have he2_0 : 0 < e2 := lt_min (lt_min (half_pos hρt0_pos) (by positivity)) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hηc0 : 0 < η_c := lt_min he1_0 he2_0
  have hηc_4 : η_c ≤ 1 / 4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηc_η3 : η_c ≤ η₃ / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηc_η3d : η_c ≤ η₃d / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηc_tube2 : η_c ≤ ρ_tube2 / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηc_tube0 : η_c ≤ ρ_tube0 / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηc_side : η_c ≤ 4 * ρ_side := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηc_nK : η_c ≤ 4 * ρ_nK := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηc_egd : η_c ≤ 2 * ε_gd := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηc_egs : η_c ≤ 2 * ε_gs := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hηc_sites3 : ∀ p ∈ r₃.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c :=
    fun p hp => by linarith [hη₃_sites p hp]
  have hηc_sites3d : ∀ p ∈ r₃d.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c :=
    fun p hp => by linarith [hη₃d_sites p hp]
  let δ_c : ℝ := η_c / 8
  have hδc0 : 0 < δ_c := by positivity
  have hδc_η : δ_c ≤ η_c / 8 := le_rfl
  have hδc8 : δ_c ≤ 1 / 8 := by dsimp [δ_c]; linarith
  let Λ_c : ℝ := 1 / 4
  have hΛc0 : 0 < Λ_c := by norm_num
  have hΛc2 : Λ_c ≤ 1 / 2 := by norm_num
  -- Step 3: Call `p1bStep3_p181_lift_h2_modeII_extCollar` (`02A`) on `dec.h₂ i₁ i₂d` & `extCollar` on `r₃`!
  obtain ⟨ρ_d_max, K_bd, K_ext_lift, hρd_pos, hKbd_cpt, hKbd_sub, hKextl_cpt, hKextl_sub, hGA_build⟩ :=
    p1bStep3_p181_lift_h2_modeII_extCollar T6 dec i₁ i₂d
      hUdcl_o (inter_subset_right.trans hWcl_W) hUdcl_int
      hZeff_cl (Set.disjoint_left.mpr fun _ hZ hy => (hΩ_h2d_eff hy).2 hZ)
      (fun t => (G_sh t).grope) (fun t => (G_sh t).collar.symm)
      V_out hVout_o
      (fun t => hΩ_obs.mono_left (inter_subset_right.trans sdiff_subset))
      (fun t => Set.disjoint_left.mpr fun _ hV hZ => hV.2.2 (Or.inl hZ))
      (fun t => Set.disjoint_left.mpr fun _ hV hh2 => hV.2.2 (Or.inr (hh2d_base hh2)))
      (fun t y ⟨hyB, hnb⟩ => ⟨hGsh_Wt t (Or.inl hyB), (hGsh_sub_Ω t (Or.inl hyB)).1,
        fun h => h.elim (hGsh_sub_Ω t (Or.inl hyB)).2 (Set.disjoint_left.mp (hGsh_open_base t) ⟨Or.inl hyB, hnb⟩)⟩)
      (fun t => by
        have hopen_sdiff : (G_sh t).grope.openCapsCarrier ⊆ (G_sh t).grope.carrier \ Set.range (G_sh t).b.map := fun y hy =>
          ⟨Or.inr (p181_openCapsCarrier_subset_capsCarrier _ hy),
            Set.disjoint_left.mp (p1bStep3_p181_height2_capsCarrier_disj_bdy (G_sh t).grope)
              (p181_openCapsCarrier_subset_capsCarrier _ hy)⟩
        exact Disjoint.union_right
          (Set.disjoint_left.mpr fun _ hy hZ => (hGsh_sub_Ω t (hopen_sdiff hy).1).2 hZ)
          ((hGsh_open_base t).mono hopen_sdiff hh2d_base))
      (fun t₁ t₂ hne => (hOt0_pw hne).mono
        (union_subset ((inter_subset_left.trans subset_closure).trans ((hWt_cl t₁).trans inter_subset_left)) (hGsh_Ot0 t₁))
        (union_subset ((inter_subset_left.trans subset_closure).trans ((hWt_cl t₂).trans inter_subset_left)) (hGsh_Ot0 t₂)))
      (fun t => by
        have hsub : V_out t ∪ (G_sh t).grope.openCapsCarrier ⊆ W_t t :=
          union_subset inter_subset_left ((p181_openCapsCarrier_subset_capsCarrier _).trans
            (subset_union_right.trans (hGsh_Wt t)))
        exact Set.disjoint_left.mpr fun _ hy hS => ((hWt_cl t) (closure_mono hsub hy)).2.2 (image_mono subset_union_right hS))
      (fun t => (hGsh_disj_Koth t).mono
        ((p1bStep3_p181_grope2_horizSlice_subset_bodyCarrier (G_sh t).grope).trans subset_union_left)
        (image_mono subset_union_right))
      hηc0 (by linarith) hηc_sites3d hδc0 hδc_η hΛc0 hΛc2
  obtain ⟨e_r3, U_surf3, ρ_s_max, ρ_tube3, he_eq3, hsurf3_sub, htube3_sub, hρs_pos, hρt3_pos, _, hSB_build⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar (K := OG.obstacleWExt) r₃.surface
      (by obtain ⟨x⟩ := dec.ne₃ i₁ i₂; exact ⟨x.1, x.2⟩)
      T6.openW T6.smooth T6.regular T6.injective hr₃_W hW_obs hηc0 (by linarith) hηc_sites3 hδc0 hδc_η hΛc0 hΛc2
  -- Separate `K_ext_lift ∪ ⋃ t, (G_sh t).grope.carrier` from `r₂.surface`'s open tube!
  let K_ext_all : Set M := K_ext_lift ∪ ⋃ t, (G_sh t).grope.carrier
  have hKextall_cl : IsClosed K_ext_all :=
    (hKextl_cpt.union (isCompact_iUnion fun t =>
      (SmoothModelGrope4D.isCompact_bodyCarrier (G_sh t).grope).union
        (SmoothModelGrope4D.isCompact_capsCarrier (G_sh t).grope))).isClosed
  have hKextall_disj_r2r3 : Disjoint K_ext_all (T6.Φ '' (r₂.surface.image ∪ r₃.surface.image)) := by
    refine Disjoint.union_left ?_ (disjoint_iUnion_left.mpr fun t =>
      (hGsh_disj_Koth t).mono_right (image_mono subset_union_left))
    rw [Set.disjoint_left]; intro y hyK hy23
    rcases mem_iUnion.mp (hKextl_sub hyK) with ⟨t, hV | hO⟩
    · exact (hWt_cl t (subset_closure hV.1)).2.2 (image_mono subset_union_left hy23)
    · exact Set.disjoint_left.mp (hGsh_disj_Koth t)
        (Or.inr (p181_openCapsCarrier_subset_capsCarrier _ hO)) (image_mono subset_union_left hy23)
  obtain ⟨ρ_kex, hρkex_pos, hρkex_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₂.surface T6.openW hr₂_W
      r₂.surface.sites.isCompact_surface Subset.rfl
      (T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hKextall_cl.isOpen_compl)
      (by rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
          exact ⟨hr₂_W ⟨s, hs, rfl⟩, fun hK => Set.disjoint_left.mp hKextall_disj_r2r3 hK ⟨_, Or.inl ⟨s, hs, rfl⟩, rfl⟩⟩)
  -- Compact inner parts of `K_bd`, `r₃.surface`, and `(dec.h₂ i₁ i₂d).support` separated from `r₂.surface`!
  obtain ⟨hKs3_cpt, hKs3_sub, hKs3_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r₃.surface hηc0 (by linarith) hηc_sites3
  let K_bs0 : Set complexTwoSpace := r₃.surface.chart ''
    ((r₃.surface.sites.planeInclusion '' (r₃.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η_c / 8)) ∪
      ⋃ p ∈ r₃.surface.sites.sites, r₃.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKbs0_cpt : IsCompact K_bs0 :=
    (hKs3_cpt.prod isCompact_singleton).image_of_continuousOn (r₃.surface.diffeoOn.cont.mono fun _ h => ⟨hKs3_sub h.1, h.2⟩)
  have hKbs0_Uc : K_bs0 ⊆ U_c0 i₂ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
    exact hUc0_int i₂ ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body ⟨s, hKs3_sub hs, rfl⟩), fun hb =>
      Set.disjoint_left.mp hKs3_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩ (by simpa [dec.eq₃ i₁ i₂] using hb)⟩
  obtain ⟨O_bs, hObs_o, hKbs0_Obs, hObs_cl_cpt, hObs_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKbs0_cpt (hUc0_o i₂) hKbs0_Uc
  obtain ⟨ρ_Obs, hρObs_pos, hρObs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₃.surface T6.openW hr₃_W hKs3_cpt hKs3_sub hObs_o hKbs0_Obs
  obtain ⟨ρ_sbd, hρsbd_pos, hSep_d⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hKbd_cpt
      ((hUc0_disj i₂d).mono (hKbd_sub.trans inter_subset_left) r₂.body)
  obtain ⟨ρ_sbs, hρsbs_pos, hSep_s⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hObs_cl_cpt
      ((hUc0_disj i₂).mono hObs_cl_sub r₂.body)
  let ε_far : ℝ := min (ε_gs / 2) (min (η₃ / 2) (min (ρ_tube2 / 2) (1 / 4)))
  have hεfar_pos : 0 < ε_far := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hεfar_gs : ε_far ≤ ε_gs / 2 := min_le_left _ _
  have hεfar_η3 : ε_far ≤ η₃ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεfar_t2 : ε_far ≤ ρ_tube2 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεfar_4 : ε_far ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr3_band_sub_chart : ∀ z : ℂ, 1 - ε_far < ‖z‖ → ‖z‖ ≤ 1 →
      z ∈ r₃.surface.sites.puncturedDisk ∧
      (‖z‖ < 1 → z ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2)) ∧
      r₃.surface.parametrization (r₃.surface.sites.planeInclusion z) =
        r₂.surface.chart (r₂.surface.sites.outletChart i₂.1.1.1 i₂.1.2 1 (z, 0)) := by
    intro z hz_lo hz_hi
    have hz_rem : ∀ (rad : ℝ), rad ≤ 2 → z ∈ r₃.surface.sites.remainingPlane (closedDisk rad) := by
      intro rad hrad; rw [r₃.surface.sites.remainingPlane_iff]; intro p hp hmem
      have h1 : ‖z - p.center‖ ≤ rad * p.radius := by
        rw [closedDisk_mem] at hmem
        have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
          change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
        rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
          ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem; exact hmem
      linarith [hη₃_sites p hp, norm_sub_norm_le z p.center, mul_le_mul_of_nonneg_right hrad p.radius_pos.le]
    refine ⟨⟨mem_closedUnitDisk_iff.mpr hz_hi, by
        rw [HandleSites.puncturedPlane, r₃.surface.sites.remainingPlane_iff]
        intro p hp hmem
        exact (r₃.surface.sites.remainingPlane_iff.mp (hz_rem 1 (by norm_num))) p hp
          (closedDisk_mem.mpr (mem_ball_zero_iff.mp hmem).le)⟩,
      fun hlt => ⟨mem_ball_zero_iff.mpr hlt, hz_rem 2 le_rfl⟩, ?_⟩
    have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
    have hz_V : (z, (0 : ℂ)) ∈ V_gs := hVgs'_mem (hεgs_thick (Metric.mem_thickening_iff.mpr
      ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, scale_radialDirection z]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]; linarith⟩))
    have hEq := hVgs_eq (z, 0) hz_V
    rw [TowerStage.outletCircle, r₂.surface.outgoingBoundary_eq i₂.1, r₂.freeFactorUntwisted i₂.1 i₂.2] at hEq
    exact hEq
  let O_band_far : Set r₃.surface.sites.ambientSurface :=
    r₃.surface.sites.planeInclusion '' {z : ℂ | 1 - ε_far < ‖z‖ ∧ ‖z‖ < 1 + ε_far}
  have hObf_open : IsOpen O_band_far := by
    have hsub_ch : {z : ℂ | 1 - ε_far < ‖z‖ ∧ ‖z‖ < 1 + ε_far} ⊆ r₃.surface.sites.planeChartSource := by
      intro z ⟨hz_lo, _⟩; rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]; intro p hp hmem
      rw [closedDisk_mem] at hmem
      have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
        change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
        ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
      linarith [hη₃_sites p hp, p.radius_pos, norm_sub_norm_le z p.center]
    exact (r₃.surface.sites.diffeoOn_planeInclusion.mono hsub_ch).image
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  let R3_far_c : Set complexTwoSpace := r₃.surface.parametrization '' (r₃.surface.sites.surface \ O_band_far)
  have hR3far_cpt : IsCompact R3_far_c :=
    (r₃.surface.sites.isCompact_surface.diff hObf_open).image_of_continuousOn
      (r₃.surface.continuousOn_parametrization.mono sdiff_subset)
  have hR3far_disj_r2 : Disjoint R3_far_c r₂.surface.image := by
    rw [Set.disjoint_left]; rintro _ ⟨x, ⟨hx_s, hx_nO⟩, rfl⟩ hy2
    have hy_int : r₃.surface.parametrization x ∈ (dec.h₂ i₁ i₂).interiorSupport := by
      refine ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body ⟨x, hx_s, rfl⟩), fun hb => ?_⟩
      rw [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at hb
      rcases hb with ⟨w, hw, hEq⟩; rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
      have hpl : r₃.surface.parametrization (r₃.surface.sites.planeInclusion w.1) = r₃.surface.parametrization x := by
        have h0 : r₃.surface.chart (r₃.surface.sites.planeInclusion w.1, w.2) = r₃.surface.parametrization x := hEq
        rwa [hw2] at h0
      have hx_eq := r₃.surface.embeddingOn_parametrization.injOn
        (r₃.surface.sites.plane_mem_surface (hr3_band_sub_chart w.1 (by linarith) hw1.le).1) hx_s hpl
      exact hx_nO ⟨w.1, ⟨by linarith, by linarith⟩, hx_eq⟩
    exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) hy_int (r₂.body hy2)
  obtain ⟨ρ_r3far, hρr3far_pos, hSep_r3far⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hR3far_cpt hR3far_disj_r2
  -- Split FULL `(dec.h₂ i₁ i₂d).support` via `p1bStep3_p181_towerSupport_split` (`02A`)!
  obtain ⟨K_hd_in, hKhdin_cpt, hKhdin_int, hKhdin_split⟩ :=
    p1bStep3_p181_towerSupport_split (ha₂.sub i₂d)
      (lt_min (lt_min (by positivity : 0 < ε_gd / 2) (by positivity : 0 < η₃d / 2))
        (by positivity : 0 < ρ_tube0 / 2))
  have hKhdin_disj_r2 : Disjoint K_hd_in r₂.surface.image :=
    (ha₂.interior_disjoint i₂d).mono hKhdin_int r₂.body
  obtain ⟨ρ_hdin, hρhdin_pos, hSep_hdin⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hKhdin_cpt hKhdin_disj_r2
  -- Step 4: Choose `ρ_base > 0` below ALL thresholds!
  let rm1 : ℝ := min (min ρ_surf2 (1 / (2 * Real.pi))) (min δ_pt (ρ_tube2 / 2))
  let rm2 : ℝ := min (min (ρ_tube0 / 2) ρ_tube3) (min ρ_side (ρ_nK / 2))
  let rm3 : ℝ := min (min (ρ_kex / 2) ρ_b2w) (min (1 / (4 * C_η2)) ((1 - η₂ / 2) / 2))
  let rm4 : ℝ := min (min (8 * ρ_d_max) (8 * ρ_s_max)) (min (4 * ρ_Obs) ρ_sbd)
  let rm5 : ℝ := min (min ρ_sbs ρ_r3far) (min ρ_hdin (2 * ε_far))
  let rm6 : ℝ := min (ε_gd / 2) (ε_gs / 2)
  let ρ_max : ℝ := min (min (min rm1 rm2) (min rm3 rm4)) (min rm5 rm6)
  have hrm1 : 0 < rm1 := lt_min (lt_min hρsurf2_pos (by positivity)) (lt_min hδpt_pos (half_pos hρtube2_pos))
  have hrm2 : 0 < rm2 := lt_min (lt_min (half_pos hρt0_pos) hρt3_pos) (lt_min hρside_pos (half_pos hρnK_pos))
  have hrm3 : 0 < rm3 := lt_min (lt_min (half_pos hρkex_pos) hρb2w_pos) (lt_min (by positivity) (by linarith only [hη₂_half]))
  have hrm4 : 0 < rm4 := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) hρsbd_pos)
  have hrm5 : 0 < rm5 := lt_min (lt_min hρsbs_pos hρr3far_pos) (lt_min hρhdin_pos (by positivity))
  have hrm6 : 0 < rm6 := lt_min (half_pos hεgd_pos) (half_pos hεgs_pos)
  have hρmax_pos : 0 < ρ_max := lt_min (lt_min (lt_min hrm1 hrm2) (lt_min hrm3 hrm4)) (lt_min hrm5 hrm6)
  let ρ_base : ℝ := ρ_max / 2
  have hρ0 : 0 < ρ_base := half_pos hρmax_pos
  have hρ_lt_max : ρ_base < ρ_max := half_lt_self hρmax_pos
  have hρ_m1 : ρ_base < rm1 := lt_of_lt_of_le hρ_lt_max ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hρ_m2 : ρ_base < rm2 := lt_of_lt_of_le hρ_lt_max ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hρ_m3 : ρ_base < rm3 := lt_of_lt_of_le hρ_lt_max ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_m4 : ρ_base < rm4 := lt_of_lt_of_le hρ_lt_max ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ_m5 : ρ_base < rm5 := lt_of_lt_of_le hρ_lt_max ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_m6 : ρ_base < rm6 := lt_of_lt_of_le hρ_lt_max ((min_le_right _ _).trans (min_le_right _ _))
  have hρ_surf2 : ρ_base < ρ_surf2 := lt_of_lt_of_le hρ_m1 ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_m1 ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_pt : ρ_base < δ_pt := lt_of_lt_of_le hρ_m1 ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_tube2 : ρ_base < ρ_tube2 / 2 := lt_of_lt_of_le hρ_m1 ((min_le_right _ _).trans (min_le_right _ _))
  have hρ_tube0 : ρ_base < ρ_tube0 / 2 := lt_of_lt_of_le hρ_m2 ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_tube3 : ρ_base < ρ_tube3 := lt_of_lt_of_le hρ_m2 ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_side : ρ_base < ρ_side := lt_of_lt_of_le hρ_m2 ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_nK : ρ_base < ρ_nK / 2 := lt_of_lt_of_le hρ_m2 ((min_le_right _ _).trans (min_le_right _ _))
  have hρ_kex : ρ_base < ρ_kex / 2 := lt_of_lt_of_le hρ_m3 ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_b2w : ρ_base < ρ_b2w := lt_of_lt_of_le hρ_m3 ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_Cη2 : ρ_base * C_η2 ≤ 1 / 4 := by
    have h1 : ρ_base < 1 / (4 * C_η2) := lt_of_lt_of_le hρ_m3 ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ρ_base * C_η2 < (1 / (4 * C_η2)) * C_η2 := mul_lt_mul_of_pos_right h1 hCη2_pos
    have h3 : (1 / (4 * C_η2)) * C_η2 = 1 / 4 := by field_simp [hCη2_pos.ne']
    linarith only [h2, h3]
  have hρ_rad2 : ρ_base < (1 - η₂ / 2) / 2 := lt_of_lt_of_le hρ_m3 ((min_le_right _ _).trans (min_le_right _ _))
  have hρ_d_lt : ρ_base < 8 * ρ_d_max := lt_of_lt_of_le hρ_m4 ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_s_lt : ρ_base < 8 * ρ_s_max := lt_of_lt_of_le hρ_m4 ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_Obs_lt : ρ_base < 4 * ρ_Obs := lt_of_lt_of_le hρ_m4 ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_sbd_lt : ρ_base < ρ_sbd := lt_of_lt_of_le hρ_m4 ((min_le_right _ _).trans (min_le_right _ _))
  have hρ_sbs_lt : ρ_base < ρ_sbs := lt_of_lt_of_le hρ_m5 ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_r3far_lt : ρ_base < ρ_r3far := lt_of_lt_of_le hρ_m5 ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_hdin_lt : ρ_base < ρ_hdin := lt_of_lt_of_le hρ_m5 ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_far_lt : ρ_base < 2 * ε_far := lt_of_lt_of_le hρ_m5 ((min_le_right _ _).trans (min_le_right _ _))
  have hρ_egd_lt : ρ_base < ε_gd / 2 := lt_of_lt_of_le hρ_m6 (min_le_left _ _)
  have hρ_egs_lt : ρ_base < ε_gs / 2 := lt_of_lt_of_le hρ_m6 (min_le_right _ _)
  let ρ_tor : ℝ := ρ_base / 8
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hρtor_pos : 0 < ρ_tor := by positivity
  have hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi) := by
    dsimp only [ρ_tor]
    have h1 : (1 / (2 * Real.pi)) / 8 = 1 / (16 * Real.pi) := by ring
    linarith
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρtor_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  -- Step 5: Build Stage-2 `S₂` + swap to `S₂'`, `G_A`, and `S_B`!
  obtain ⟨_, hpol2_cd, _, hpol2_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη₂_pos (by linarith) hρ0 (by norm_num : |(1 : ℝ)| = 1)
      hCη2_pos hCη2_bd hρ_Cη2 hρ_rad2
  let b2_fun : attachingRegion → M := fun p =>
    T6.Φ (r₂.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1)))
  have hb2_mem : ∀ p : attachingRegion,
      p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1) ∈ e_b2.source ∧
      r₂.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1)) ∈ T6.W := fun p => by
    have hu1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη₂_pos (by linarith) hρ0 (by norm_num : |(1 : ℝ)| = 1)
      hρ_rad2 hu1.le (mem_closedBall_zero_iff.mp p.1.2.2)
    set w := p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1)
    have h1 : |‖w.1‖ - 1| ≤ ρ_base := hbd.2.2 hu1
    have h2 : ‖w.2‖ ≤ 2 * ρ_base := hbd.2.1
    have hrad1 : ‖(radialDirection w.1).val‖ = 1 := unitSphere.unit _
    have hdist1 : dist w.1 (radialDirection w.1).val = |‖w.1‖ - 1| := by
      rw [dist_eq_norm]
      have hsub : w.1 - (radialDirection w.1).val = (‖w.1‖ - 1) • (radialDirection w.1).val := by
        rw [sub_smul, one_smul, scale_radialDirection w.1]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
    exact hεb2w_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection w.1).val, 0),
      attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
        rw [Prod.dist_eq, max_lt_iff, hdist1, dist_zero_right]
        have hρ_ε : ρ_base < ε_b2w / 4 := lt_of_lt_of_le hρ_b2w (min_le_left _ _)
        constructor <;> linarith⟩)
  have hb2_cont : Continuous b2_fun := by
    have hp_cont : Continuous (fun p : attachingRegion => p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1)) :=
      hpol2_cd.continuousOn.comp_continuous (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) fun p => by
        show |(euc4ToEuc2Prod (handleToEuc4 p.1)).2 1| < 3 / 2
        have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
        simpa [handleToEuc4] using lt_of_le_of_lt hle (by norm_num)
    exact T6.smooth.continuousOn.comp_continuous
      ((hb2_eq ▸ e_b2.continuousOn).comp_continuous hp_cont fun p => (hb2_mem p).1) fun p => (hb2_mem p).2
  have hb2_inj : Function.Injective b2_fun := fun p₁ p₂ hEq => by
    have h1 := T6.injective (hb2_mem p₁).2 (hb2_mem p₂).2 hEq
    have h2 := e_b2.injOn (hb2_mem p₁).1 (hb2_mem p₂).1 (by rw [congrFun hb2_eq, congrFun hb2_eq]; exact h1)
    have hbd_v (p : attachingRegion) : |(euc4ToEuc2Prod (handleToEuc4 p.1)).2 1| ≤ 3 / 2 := by
      have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      simpa [handleToEuc4] using hle.trans (by norm_num)
    exact Subtype.ext (isEmbedding_handleToEuc4.injective (hpol2_inj (hbd_v p₁) (hbd_v p₂) h2))
  obtain ⟨b₂, hb2_eq_fun⟩ : ∃ b₂ : FramedDiskBoundary M OG.obstacleWExt, ∀ p, b₂.map p = b2_fun p :=
    ⟨{ map := b2_fun
       isEmbedding := by
         let _ : CompactSpace attachingRegion :=
           isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
             (continuous_subtype_val.comp continuous_fst)).isCompact
         exact (hb2_cont.isClosedEmbedding hb2_inj).isEmbedding
       disjoint_obstacle := Set.disjoint_left.mpr fun _ ⟨p, hp⟩ hObs =>
         Set.disjoint_left.mp hW_obs ⟨_, (hb2_mem p).2, hp⟩ hObs }, fun _ => rfl⟩
  obtain ⟨e₂, S₂, hG₂, hS2_W, hS2_tube, _, _, hS2_torNorm, hS2_basis, hS2_torEq, _, _⟩ :=
    hSurf2 ρ_base hρ0 hρ_surf2 (b := b₂) (TW := id) contDiff_id (fun _ => by rw [fderiv_id]; exact Function.bijective_id)
      Function.injective_id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (sgn := 1) (by norm_num) hb2_eq_fun
  let j₀ := e₂.symm i₂.1.1
  let j : Fin S₂.toThickened.genus := j₀.cast hG₂.symm
  have hej : e₂ j₀ = i₂.1.1 := e₂.apply_symm_apply i₂.1.1
  obtain ⟨b₂', S₂', j', hS2'_thick, hS2'_tor_img, hS2'_basA, hS2'_basB, hS2'_ext, hS2'_torMap, hS2'_torEq_match⟩ :=
    p181_swapAB_for_factor S₂ j i₂.1.2
  have hS2_disj_Kextall : Disjoint S₂.toThickened.thickening K_ext_all := by
    rw [Set.disjoint_left]; intro y hyS hyK
    rcases hS2_tube hyS with ⟨z', hz', hEq⟩
    have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
        r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_kex)) :=
      image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
    exact (hρkex_sub (hsub hz')).2 (hEq ▸ hyK)
  have hS2'_tor_in_Wcl : S₂'.torusMap j' '' modelPuncturedTorus4D ⊆ T6.Φ '' W_clean := by
    rw [hS2'_tor_img]; rintro _ ⟨z, hz, rfl⟩
    rw [hS2_torEq j₀, hej]
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩
    set tw := p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap θ.1 φ.1 v.1)
    have htw1 : tw.1 ∈ puncturedTorus := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq v
    have htw2 : ‖tw.2‖ ≤ ρ_tor := by
      dsimp only [tw, p1bStep3_oaiTorusPinchedMapSigned]
      rw [p1bStep3_oaiTorusPinchedMap_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)]
      simp only [p1bStep3_normalSign, one_mul, Complex.eta]
      rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, LinearIsometryEquiv.norm_map]
      nlinarith only [mem_closedBall_zero_iff.mp v.2, hρtor_pos]
    exact ⟨_, hρnK_sub ⟨(r₂.surface.sites.torusInclusion i₂.1.1.1 tw.1, tw.2),
      ⟨⟨tw.1, htw1, rfl⟩, mem_closedBall_zero_iff.mpr (by dsimp [ρ_tor] at htw2; linarith)⟩, rfl⟩, rfl⟩
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  let TW_n : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
  obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
  have hOut2_eq (o : r₂.Outlet) :
      (r₂.outletCircle o).chart = r₂.surface.chart ∘ r₂.surface.sites.outletChart o.1.1.1 o.1.2 1 := by
    rw [TowerStage.outletCircle, r₂.surface.outgoingBoundary_eq, r₂.freeFactorUntwisted o.1 o.2]
  let sgn_d : ℝ := match i₂.1.2 with | .second => 1 | .first => -1
  let sgn_s : ℝ := match i₂.1.2 with | .second => -1 | .first => 1
  have hsgn_d : |sgn_d| = 1 := by dsimp only [sgn_d]; cases i₂.1.2 <;> norm_num
  have hsgn_s : |sgn_s| = 1 := by dsimp only [sgn_s]; cases i₂.1.2 <;> norm_num
  have hExtCol_props : ∀ (isSelf : Bool) (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o : r₂.Outlet := match isSelf with | true => i₂ | false => i₂d
      let sg : ℝ := match isSelf with | true => sgn_s | false => sgn_d
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sg (TW_n (handleToEuc4 p))
      let out := o.1.2.outletCoordinates w_pol
      ((match isSelf with
        | true => r₃.surface.attachingBoundary.chart w_pol
        | false => (dec.h₂ i₁ i₂d).attachingBoundary.chart w_pol) =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2)) ∧
      out.1 ∈ puncturedTorus ∧
      ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube2 ∧ ‖out.2‖ < ρ_tube0 ∧ ‖out.2‖ < ρ_nK ∧
      (o.1.2 = .first → 0 < out.2.re) ∧ (o.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) := by
    intro isSelf p hge o sg w_pol out
    have hu_lo : 1 - η_c / 8 ≤ ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1‖ := by
      rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_hi : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1‖ ≤ 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv_le : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2‖ ≤ 1 := by
      rw [hTWn_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hsg : |sg| = 1 := by cases isSelf <;> [exact hsgn_d; exact hsgn_s]
    have hp := uniDual_extPolarCollarMap_outlet_props hηc0 (by linarith) hδc0 hδc_η hρtor_pos hρtor_le
      hΛc0 hΛc2 hsg o.1.2 hu_lo hu_hi hv_le
    have hdist_ac : ∀ (ε_g : ℝ), η_c / 8 + 4 * ρ_tor < ε_g → w_pol ∈ Metric.thickening ε_g attachingCircle := by
      intro ε_g hlt
      have hrad1 : ‖(radialDirection w_pol.1).val‖ = 1 := unitSphere.unit _
      refine Metric.mem_thickening_iff.mpr ⟨((radialDirection w_pol.1).val, 0),
        attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
      have hsub : w_pol.1 - (radialDirection w_pol.1).val = (‖w_pol.1‖ - 1) • (radialDirection w_pol.1).val := by
        rw [sub_smul, one_smul, scale_radialDirection w_pol.1]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith [hp.2.2.2.2.1])]
      constructor <;> linarith [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1]
    have hgerm_eq : (match isSelf with
        | true => r₃.surface.attachingBoundary.chart w_pol
        | false => (dec.h₂ i₁ i₂d).attachingBoundary.chart w_pol) =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2) := by
      cases isSelf
      · dsimp only [o, sg, w_pol, out]
        have hV := hVgd_eq w_pol (hVgd'_mem (hεgd_thick (hdist_ac ε_gd (by dsimp [ρ_tor]; linarith))))
        rw [hV, hOut2_eq i₂d]
        simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, i₂d, p1bStep3_dualStage2Outlet]; rfl
      · dsimp only [o, sg, w_pol, out]
        have hV := hVgs_eq w_pol (hVgs'_mem (hεgs_thick (hdist_ac ε_gs (by dsimp [ρ_tor]; linarith))))
        rw [hV, hOut2_eq i₂]
        simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]; rfl
    refine ⟨hgerm_eq, hδpt o.1.2 _ _ (lt_of_le_of_lt hp.2.2.2.1 (by dsimp [ρ_tor]; linarith)),
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      hp.1, hp.2.1, fun hlt => hp.2.2.2.2.2.2.2 (by rw [hTWn_norm]; simpa [handleToEuc4] using hlt)⟩
  have hExtCol_d : ∀ (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p))
      let out := i₂d.1.2.outletCoordinates w_pol
      ((dec.h₂ i₁ i₂d).attachingBoundary.chart w_pol =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2)) ∧
      out.1 ∈ puncturedTorus ∧
      ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube2 ∧ ‖out.2‖ < ρ_tube0 ∧ ‖out.2‖ < ρ_nK ∧
      (i₂d.1.2 = .first → 0 < out.2.re) ∧ (i₂d.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) := fun p hge => hExtCol_props false p hge
  have hExtCol_s : ∀ (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p))
      let out := i₂.1.2.outletCoordinates w_pol
      (r₃.surface.attachingBoundary.chart w_pol =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2)) ∧
      out.1 ∈ puncturedTorus ∧
      ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube2 ∧ ‖out.2‖ < ρ_tube0 ∧ ‖out.2‖ < ρ_nK ∧
      (i₂.1.2 = .first → 0 < out.2.re) ∧ (i₂.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) := fun p hge => hExtCol_props true p hge
  have hbA_match : ∀ p : attachingRegion,
      (S₂'.toThickened.basisA j').map p =
        T6.Φ ((dec.r₃ i₁ i₂d).surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p.1)))) := fun p => by
    have hp1 : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p.1))).1‖ = 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1]
    have hEq_g := (hExtCol_d p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1] at hEq_g
    have hAtt_eq : (dec.r₃ i₁ i₂d).surface.attachingBoundary.chart = (dec.h₂ i₁ i₂d).attachingBoundary.chart := by
      rw [dec.eq₃ i₁ i₂d]; rfl
    rw [hAtt_eq, hEq_g]
    dsimp only [TW_n]
    rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p, hS2'_basA p]
    cases hf : i₂.1.2
    · have h1 := (hS2_basis j₀ η_c hηc0 p).2
      rw [h1, hej]; simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, sgn_d, HandleSites.outletChart, lam_tor, ρ_tor, Prod.map]
    · have h1 := (hS2_basis j₀ η_c hηc0 p).1
      rw [h1, hej]; simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, sgn_d, HandleSites.outletChart, lam_tor, ρ_tor, Prod.map]
  have hbB_match : ∀ p : attachingRegion,
      (S₂'.toThickened.basisB j').map p =
        T6.Φ (r₃.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p.1)))) := fun p => by
    have hp1 : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p.1))).1‖ = 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1]
    have hEq_g := (hExtCol_s p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1] at hEq_g
    rw [hEq_g]
    dsimp only [TW_n]
    rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p, hS2'_basB p]
    cases hf : i₂.1.2
    · have h1 := (hS2_basis j₀ η_c hηc0 p).1
      rw [h1, hej]; simp [hf, sgn_s, HandleSites.outletChart, lam_tor, ρ_tor, Prod.map]
    · have h1 := (hS2_basis j₀ η_c hηc0 p).2
      rw [h1, hej]; simp [hf, sgn_s, HandleSites.outletChart, lam_tor, ρ_tor, Prod.map]
  obtain ⟨G_A, η_colA, hηcolA0, hηcolA_le, hGA_col_raw, _, hGA_disj_Zfull, hGA_body, hGA_caps, hGA_open, hGA_rot_avoid⟩ :=
    hGA_build ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn_d hbA_match
  obtain ⟨_, _, S_B, _, _, _, hSB_twoZone, _, _, _, ⟨η_colB, hηcolB0, hηcolB_le, hSB_col_raw⟩, _, _⟩ :=
    hSB_build ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn_s hbB_match
  let δ_A : ℝ := 4 * η_colA; let δ_B : ℝ := 4 * η_colB
  have hδA0 : 0 < δ_A := by dsimp [δ_A]; positivity
  have hδA8 : δ_A ≤ 1 / 8 := by dsimp [δ_A]; linarith
  have hδB0 : 0 < δ_B := by dsimp [δ_B]; positivity
  have hδB8 : δ_B ≤ 1 / 8 := by dsimp [δ_B]; linarith
  have hS2'_ext_match : ∀ (side : Bool) (p : StandardHandle), 1 - δ_c / 4 ≤ ‖(p.1 : Euc2)‖ →
      S₂'.torusMap j' (extBasisModel4D side (collarLinMap Λ_c (handleToEuc4 p))) =
        T6.Φ ((match side with | true => r₃.surface.attachingBoundary.chart | false => (dec.h₂ i₁ i₂d).attachingBoundary.chart)
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c (match side with | true => sgn_s | false => sgn_d) (TW_n (handleToEuc4 p)))) := by
    intro side p hge
    have hp_lo : 1 - δ_c / 4 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by simpa [handleToEuc4] using hge
    have hp_hi : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv0 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 0| ≤ 1 := by
      simpa [handleToEuc4] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hv1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ 1 := by
      simpa [handleToEuc4] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hcl_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ = 1 - Λ_c * (1 - ‖(p.1 : Euc2)‖) := by
      have hp1_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith only [hge, hδc8]
      have h1mL_pos : 0 < 1 - Λ_c * (1 - ‖(p.1 : Euc2)‖) := by
        dsimp only [Λ_c]; linarith only [hge, hδc8]
      rw [collarLinMap_norm_fst (by simpa [handleToEuc4] using hp1_pos)
        (by simpa [handleToEuc4] using h1mL_pos), handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcl_lo : 0 < ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ := by
      rw [hcl_norm]; dsimp only [Λ_c]; linarith only [hge, hδc8]
    have hcl_hi : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ < 2 := by
      rw [hcl_norm]; dsimp only [Λ_c]; linarith only [show ‖(p.1 : Euc2)‖ ≤ 1 from mem_closedBall_zero_iff.mp p.1.2]
    have hgerm : (match side with | true => r₃.surface.attachingBoundary.chart | false => (dec.h₂ i₁ i₂d).attachingBoundary.chart)
        (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c (match side with | true => sgn_s | false => sgn_d) (TW_n (handleToEuc4 p))) =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1
          ((match side with | true => i₂ | false => i₂d).1.2.outletCoordinates
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c (match side with | true => sgn_s | false => sgn_d) (TW_n (handleToEuc4 p)))).1,
          ((match side with | true => i₂ | false => i₂d).1.2.outletCoordinates
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c (match side with | true => sgn_s | false => sgn_d) (TW_n (handleToEuc4 p)))).2) := by
      cases side
      · exact (hExtCol_d p (by dsimp [δ_c] at hge; linarith)).1
      · exact (hExtCol_s p (by dsimp [δ_c] at hge; linarith)).1
    rw [hgerm, hS2'_ext side hcl_lo hcl_hi, hS2_torEq j₀, hej]
    cases hf : i₂.1.2
    · rw [p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith) hδc0 hδc_η hδc8 hρtor_pos hρtor_le
          hΛc0 hΛc2 (by norm_num) (!side) hp_lo hp_hi hv0 hv1]
      cases side <;> simp [sgn_s, sgn_d, i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, TW_n, lam_tor, Prod.map]
    · rw [p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith) hδc0 hδc_η hδc8 hρtor_pos hρtor_le
          hΛc0 hΛc2 (by norm_num) side hp_lo hp_hi hv0 hv1]
      cases side <;> simp [sgn_s, sgn_d, i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, TW_n, lam_tor, Prod.map]
  have hGA_col : ∀ p : StandardHandle, 1 - δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
      G_A.stage.baseMap (handleToEuc4 p) =
        S₂'.torusMap j' (extBasisModel4D false (collarLinMap Λ_c (handleToEuc4 p))) := fun p hge => by
    have hAtt_eq : (dec.r₃ i₁ i₂d).surface.attachingBoundary.chart = (dec.h₂ i₁ i₂d).attachingBoundary.chart := by
      rw [dec.eq₃ i₁ i₂d]; rfl
    rw [hGA_col_raw p (by dsimp [δ_A] at hge; linarith), hAtt_eq, hS2'_ext_match false p (by dsimp [δ_A] at hge; linarith)]
  have hSB_col : ∀ p : StandardHandle, 1 - δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_B.baseMap (handleToEuc4 p) =
        S₂'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (handleToEuc4 p))) := fun p hge => by
    rw [hSB_col_raw p (by dsimp [δ_B] at hge; linarith), hS2'_ext_match true p (by dsimp [δ_B] at hge; linarith)]
  -- Step 6: Verify `hGA_inter_S2`, `hSB_inter_S2`, `hGA_disj_SB`, `hGA_openCaps_disj`, and `G_A` clean bounds!
  have hGA_body_Wcl : G_A.bodyCarrier ⊆ T6.Φ '' W_clean := fun y hy => by
    rcases hGA_body y hy with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exact ⟨z, (hKbd_sub hz).2, rfl⟩
    · have hAtt_eq : (dec.r₃ i₁ i₂d).surface.attachingBoundary.chart = (dec.h₂ i₁ i₂d).attachingBoundary.chart := by
        rw [dec.eq₃ i₁ i₂d]; rfl
      obtain ⟨heq, ht, _, _, _, hnK, _, _, _⟩ := hExtCol_d p hge
      rw [hAtt_eq, heq]
      exact ⟨_, hρnK_sub ⟨(r₂.surface.sites.torusInclusion i₂.1.1.1 _, _),
        ⟨⟨_, ht, rfl⟩, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩, rfl⟩
  have hGA_inter_S2 : G_A.bodyCarrier ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisA j').map := by
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G_A) (S₂'.toThickened.basisA_subset j'))
    rintro y ⟨hy_b, hy_S⟩
    rw [hS2'_thick] at hy_S
    rcases hGA_body y hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbd)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      exact Set.disjoint_left.mp hSep_d hz ((T6.injective (hWcl_W (hKbd_sub hz).2) hz'W hEq.symm) ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        have hAtt_eq : (dec.r₃ i₁ i₂d).surface.attachingBoundary.chart = (dec.h₂ i₁ i₂d).attachingBoundary.chart := by
          rw [dec.eq₃ i₁ i₂d]; rfl
        obtain ⟨heq, ht, _, ht2, _, _, _, _, hexit⟩ := hExtCol_d p hge
        rw [hAtt_eq, heq] at hy_S
        have hle := hS2_torNorm j₀ _ _ ht (by rw [hej]; exact hy_S) ht2
        dsimp only [ρ_tor] at hexit; linarith [hexit hlt]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hbA_match ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hSB_twoZone_clean : ∀ y ∈ S_B.toThickened.thickening,
      y ∈ T6.Φ '' closure O_bs ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ (r₃.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p)))) := fun y hy => by
    rcases hSB_twoZone y hy with ⟨z, hz, rfl⟩ | hcol
    · left; refine ⟨z, subset_closure (hρObs_sub ?_), rfl⟩
      exact (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by dsimp [ρ_tor]; linarith)))) hz
    · exact Or.inr hcol
  have hSB_inter_S2 : S_B.toThickened.thickening ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisB j').map := by
    apply Subset.antisymm _ (subset_inter S_B.toThickened.bdry_subset (S₂'.toThickened.basisB_subset j'))
    rintro y ⟨hy_b, hy_S⟩
    rw [hS2'_thick] at hy_S
    rcases hSB_twoZone_clean y hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbs)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      exact Set.disjoint_left.mp hSep_s hz ((T6.injective (hUc0_W i₂ (hObs_cl_sub hz)) hz'W hEq.symm) ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, ht2, _, _, _, _, hexit⟩ := hExtCol_s p hge
        rw [heq] at hy_S
        have hle := hS2_torNorm j₀ _ _ ht (by rw [hej]; exact hy_S) ht2
        dsimp only [ρ_tor] at hexit; linarith [hexit hlt]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hbB_match ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hGA_disj_SB : Disjoint G_A.bodyCarrier S_B.toThickened.thickening := by
    rw [Set.disjoint_left]; intro y hyA hyB
    have hAtt_eq : (dec.r₃ i₁ i₂d).surface.attachingBoundary.chart = (dec.h₂ i₁ i₂d).attachingBoundary.chart := by
      rw [dec.eq₃ i₁ i₂d]; rfl
    rcases hGA_body y hyA with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, rfl⟩
    · rcases hSB_twoZone_clean _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact Set.disjoint_left.mp (hUc0_pw hi₂_ne) (hKbd_sub hz₁).1
          ((T6.injective (hWcl_W (hKbd_sub hz₁).2) (hUc0_W i₂ (hObs_cl_sub hz₂)) hEq.symm) ▸ hObs_cl_sub hz₂)
      · obtain ⟨heq, ht, hside, _, ht0, _, hpos, hneg, _⟩ := hExtCol_s p₂ hge₂
        have hs2 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
          ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩
        have hzx := T6.injective (hWcl_W (hKbd_sub hz₁).2) (heq.symm ▸ hs2.2) hEq
        rw [heq] at hzx
        exact hUc0_side i₂d i₂ hi₂_ne _ _ ht hside.le hpos hneg (hzx ▸ (hKbd_sub hz₁).1)
    · rcases hSB_twoZone_clean _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · obtain ⟨heq, ht, hside, _, ht0, _, hpos, hneg, _⟩ := hExtCol_d p₁ hge₁
        rw [hAtt_eq] at hEq
        have hs1 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
          ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩
        have hzx := T6.injective (heq.symm ▸ hs1.2) (hUc0_W i₂ (hObs_cl_sub hz₂)) hEq.symm
        rw [heq] at hzx
        exact hUc0_side i₂ i₂d hi₂_ne.symm _ _ ht hside.le hpos hneg (hzx.symm ▸ hObs_cl_sub hz₂)
      · obtain ⟨heq₁, ht₁, _, _, ht0₁, _, hpos₁, hneg₁, _⟩ := hExtCol_d p₁ hge₁
        obtain ⟨heq₂, ht₂, _, _, ht0₂, _, hpos₂, hneg₂, _⟩ := hExtCol_s p₂ hge₂
        rw [hAtt_eq] at hEq
        have hs1 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
          ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht₁), mem_ball_zero_iff.mpr ht0₁⟩
        have hs2 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
          ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht₂), mem_ball_zero_iff.mpr ht0₂⟩
        have hzx := T6.injective (heq₁.symm ▸ hs1.2) (heq₂.symm ▸ hs2.2) hEq
        rw [heq₁, heq₂] at hzx
        have hpair := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact hzx)
        have hre := congrArg (fun q : r₂.surface.sites.ambientSurface × ℂ => q.2.re) hpair
        dsimp only at hre
        cases hf : i₂.1.2
        · linarith [hneg₁ (by simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf]), hpos₂ hf]
        · linarith [hpos₁ (by simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf]), hneg₂ hf]
  have hKbd_disj_S2 : Disjoint (T6.Φ '' K_bd) S₂.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hyS
    have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
        r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbd)) :=
      image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
    rcases hS2_tube hyS with ⟨z', hz', hEq⟩
    have hz'W : z' ∈ T6.W := by
      rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
    exact Set.disjoint_left.mp hSep_d hz ((T6.injective (hWcl_W (hKbd_sub hz).2) hz'W hEq.symm) ▸ hsub hz')
  have hGA_caps_disj_S2 : Disjoint G_A.capsCarrier S₂'.toThickened.thickening := by
    rw [hS2'_thick]
    exact Disjoint.mono_left hGA_caps (Disjoint.union_left hKbd_disj_S2
      (hS2_disj_Kextall.symm.mono_left subset_union_left))
  have hGA_openCaps_disj : Disjoint G_A.openCapsCarrier (S₂'.toThickened.thickening ∪ G_A.bodyCarrier) :=
    Disjoint.union_right (hGA_caps_disj_S2.mono_left (p181_openCapsCarrier_subset_capsCarrier G_A))
      (Disjoint.union_left (disjoint_iUnion_left.mpr fun l => G_A.child_openCaps_disj_body (Sum.inl l))
        (disjoint_iUnion_left.mpr fun l => G_A.child_openCaps_disj_body (Sum.inr l)))
  have hGA_car_sub_Ω : G_A.carrier ⊆ Ω_pkg \ Z_eff := by
    rintro y (hb | hc)
    · have h1 := hGA_body_Wcl hb; rcases h1 with ⟨z, hz, rfl⟩; exact ⟨hz.2.1, fun hZ => hz.2.2 (Or.inl hZ)⟩
    · rcases hGA_caps hc with ⟨z, hz, rfl⟩ | hK
      · exact ⟨(hKbd_sub hz).2.2.1, fun hZ => (hKbd_sub hz).2.2.2 (Or.inl hZ)⟩
      · rcases mem_iUnion.mp (hKextl_sub hK) with ⟨t, hV | hO⟩
        · exact ⟨hV.2.1, fun hZ => hV.2.2 (Or.inl hZ)⟩
        · exact hGsh_sub_Ω t (Or.inr (p181_openCapsCarrier_subset_capsCarrier _ hO))
  have hGA_car_disj_r3 : Disjoint G_A.carrier (T6.Φ '' r₃.surface.image) := by
    have hr3_sub_h2 : r₃.surface.image ⊆ U_c0 i₂ ∪ r₂.surface.image := fun x hx => by
      by_cases hA : x ∈ (dec.h₂ i₁ i₂).attachingBoundary.support
      · rw [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at hA
        rcases hA with ⟨w, hw, rfl⟩
        rw [hVgs_eq w (hVgs'_mem (hVgs'_sub hw)), hOut2_eq i₂, Function.comp_apply]
        rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
        have hw_eq : w = (w.1, 0) := Prod.ext rfl hw2
        rw [hw_eq, HandleSites.outletChart_base, hw1, sub_self]
        have hsd : i₂.1.2.signedDistance 0 = 0 := by cases i₂.1.2 <;> simp [TorusFactor.signedDistance]
        rw [hsd, Complex.ofReal_zero]
        exact Or.inr ⟨r₂.surface.sites.generatingCircle i₂.1.1.1 i₂.1.2 (radialDirection w.1),
          r₂.surface.sites.torus_mem_surface i₂.1.1.2 _
            (axes_subset_puncturedTorus (coordinateCircle_axes i₂.1.2 (radialDirection w.1))), rfl⟩
      · exact Or.inl (hUc0_int i₂ ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body hx), hA⟩)
    rw [Set.disjoint_left]; intro y hy ⟨x, hx, hEqx⟩
    rcases hy with hb | hc
    · rcases hGA_body y hb with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · have hzx := T6.injective (hWcl_W (hKbd_sub hz).2) (hr₃_W hx) hEqx.symm
        rcases hr3_sub_h2 (hzx ▸ hx) with hU2 | hR2
        · exact Set.disjoint_left.mp (hUc0_pw hi₂_ne) (hKbd_sub hz).1 hU2
        · exact Set.disjoint_left.mp (hUc0_disj i₂d) (hKbd_sub hz).1 (r₂.body hR2)
      · have hAtt_eq : (dec.r₃ i₁ i₂d).surface.attachingBoundary.chart = (dec.h₂ i₁ i₂d).attachingBoundary.chart := by
          rw [dec.eq₃ i₁ i₂d]; rfl
        obtain ⟨heq, ht, hside, _, ht0, _, hpos, hneg, _⟩ := hExtCol_d p hge
        rw [hAtt_eq] at hEqx
        have hs1 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
          ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩
        have hzx := T6.injective (heq.symm ▸ hs1.2) (hr₃_W hx) hEqx.symm
        rw [heq] at hzx
        rcases hr3_sub_h2 (hzx ▸ hx) with hU2 | ⟨s, hs, hEqs⟩
        · exact hUc0_side i₂ i₂d hi₂_ne.symm _ _ ht hside.le hpos hneg hU2
        · have hs2 := htube2_sub (a := (s, 0)) ⟨hsurf2_sub hs, mem_ball_self hρt0_pos⟩
          have hpair := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact hEqs.symm)
          have hw0 : (i₂d.1.2.outletCoordinates _).2 = 0 := congrArg Prod.snd hpair
          cases hf : i₂d.1.2
          · have := hpos hf; rw [hw0] at this; simp at this
          · have := hneg hf; rw [hw0] at this; simp at this
    · rcases hGA_caps hc with ⟨z, hz, rfl⟩ | hK
      · have hzx := T6.injective (hWcl_W (hKbd_sub hz).2) (hr₃_W hx) hEqx.symm
        rcases hr3_sub_h2 (hzx ▸ hx) with hU2 | hR2
        · exact Set.disjoint_left.mp (hUc0_pw hi₂_ne) (hKbd_sub hz).1 hU2
        · exact Set.disjoint_left.mp (hUc0_disj i₂d) (hKbd_sub hz).1 (r₂.body hR2)
      · exact Set.disjoint_left.mp hKextall_disj_r2r3 (Or.inl hK) ⟨x, Or.inr hx, hEqx⟩
  -- Step 7: 3-piece partition of `T6.Φ '' r₃.surface.image` (`R3_in ∪ S₂'.thickening ∪ S_B.coreSurface`)!
  have hSB_collar_r3 : ∀ u : Euc2, (hu_lo : 1 - δ_B / 4 ≤ ‖u‖) → ‖u‖ ≤ 1 →
      have hu_pos : 0 < ‖u‖ := by linarith only [hu_lo, hδB8]
      have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      let z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
      z_u ∈ r₃.surface.sites.puncturedDisk ∧
      (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2)) ∧
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
        T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u)) := by
    intro u hu_lo hu_hi hu_pos hdir z_u
    have hrout_hi : 1 + Λ_c * (1 - ‖u‖) ≤ 2 := by dsimp only [Λ_c]; linarith only [hu_lo, hδB8]
    have hrout_lo : 1 ≤ 1 + Λ_c * (1 - ‖u‖) := by nlinarith only [hΛc0, hu_hi]
    have h1m_pos : 0 < 1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖)) := by
      have hpi4 : (1 : ℝ) / (2 * Real.pi) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.two_le_pi])
      have : ρ_tor < 1 / 4 := by dsimp [ρ_tor]; linarith only [hρ_pi, hpi4]
      nlinarith only [hrout_hi, hρtor_pos, this]
    have hz_norm : ‖z_u‖ = 1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖)) := by
      dsimp only [z_u]; rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
    have hz_gt_far : 1 - ε_far < ‖z_u‖ := by
      rw [hz_norm]
      have hprod : ρ_tor * (1 + Λ_c * (1 - ‖u‖)) ≤ ρ_tor * 2 :=
        mul_le_mul_of_nonneg_left hrout_hi hρtor_pos.le
      dsimp only [ρ_tor] at hprod ⊢
      linarith only [hprod, hρ_far_lt, hεfar_pos]
    have hz_le1 : ‖z_u‖ ≤ 1 := by rw [hz_norm]; nlinarith only [hrout_lo, hρtor_pos]
    obtain ⟨hz_pd, hz_rem, hz_chart⟩ := hr3_band_sub_chart z_u hz_gt_far hz_le1
    refine ⟨hz_pd, fun _ => hz_rem (by rw [hz_norm]; nlinarith only [hrout_lo, hρtor_pos]), ?_⟩
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hcol := hSB_col p_u hu_lo
    change S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      S₂'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))) at hcol
    rw [hcol, hz_chart]
    have hcore := p1bStep3_sub1E_oaiTorusPinched_extBasis_core hρtor_pos hρtor_le hΛc0 hΛc2 i₂.1.2 (by linarith only [hu_lo, hδB8]) hu_hi
    have htor : S₂'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))) =
        T6.Φ (r₂.surface.chart (Prod.map (r₂.surface.sites.torusInclusion i₂.1.1.1) id
          (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1
            (match i₂.1.2 with
              | .second => extBasisModel4D true (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))
              | .first => torusSwapAB4D (extBasisModel4D true (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))))))) := by
      have hcl_n : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))).1‖ = 1 - Λ_c * (1 - ‖u‖) := by
        rw [collarLinMap_norm_fst (by simpa using hu_pos)
          (by simpa using show (0 : ℝ) < 1 - Λ_c * (1 - ‖u‖) by dsimp only [Λ_c]; linarith only [hu_lo, hδB8]),
          euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hS2'_ext true (by rw [hcl_n]; dsimp only [Λ_c]; linarith only [hu_lo, hδB8])
        (by rw [hcl_n]; dsimp only [Λ_c]; linarith only [hu_hi])]
      cases hf : i₂.1.2
      · simp only [Bool.not_true]
        rw [← p1bStep3_sub1E_torusSwapAB4D_extBasisTrue_core hΛc0 hΛc2 (by linarith only [hu_lo, hδB8]) hu_hi, hS2_torEq j₀, hej]
      · rw [hS2_torEq j₀, hej]
    rw [htor]
    simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, id_eq]
    exact congrArg (fun p => T6.Φ (r₂.surface.chart (Prod.map (r₂.surface.sites.torusInclusion i₂.1.1.1) id p))) hcore
  obtain ⟨uInv, _, _, huInv_surj, huInv_open⟩ :=
    p1bStep3A_polarCollar_homeo_props hρtor_pos hρtor_le hΛc0 hΛc2 hδB0 hδB8
  let δ_band : ℝ := ρ_tor * (1 + Λ_c * (δ_B / 4))
  have hδb_lt_far : δ_band < ε_far := by
    dsimp only [δ_band, ρ_tor]; nlinarith only [hρ0, hρ_far_lt, hΛc0, hΛc2, hδB0, hδB8]
  let O_band_in : Set r₃.surface.sites.ambientSurface :=
    r₃.surface.sites.planeInclusion '' {z : ℂ | 1 - δ_band < ‖z‖ ∧ ‖z‖ < 1 + ε_far}
  have hObi_open : IsOpen O_band_in := by
    have hsub_ch : {z : ℂ | 1 - δ_band < ‖z‖ ∧ ‖z‖ < 1 + ε_far} ⊆ r₃.surface.sites.planeChartSource := by
      intro z ⟨hz_lo, _⟩; rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]; intro p hp hmem
      rw [closedDisk_mem] at hmem
      have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
        change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
        ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
      linarith [hη₃_sites p hp, p.radius_pos, norm_sub_norm_le z p.center, hδb_lt_far]
    exact (r₃.surface.sites.diffeoOn_planeInclusion.mono hsub_ch).image
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  let R3_in_c : Set complexTwoSpace := r₃.surface.parametrization '' (r₃.surface.sites.surface \ O_band_in)
  have hR3in_cpt_c : IsCompact R3_in_c :=
    (r₃.surface.sites.isCompact_surface.diff hObi_open).image_of_continuousOn
      (r₃.surface.continuousOn_parametrization.mono sdiff_subset)
  let R3_in : Set M := T6.Φ '' R3_in_c
  have hR3in_cl : IsClosed R3_in :=
    (hR3in_cpt_c.image_of_continuousOn (T6.smooth.continuousOn.mono (by
      rintro _ ⟨x, hx, rfl⟩; exact hr₃_W ⟨x, hx.1, rfl⟩))).isClosed
  have hR3in_disj_tor : Disjoint R3_in (S₂'.torusMap j' '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨x, ⟨hx_s, hx_nO⟩, rfl⟩, rfl⟩ hy_tor
    have hy_S2 : T6.Φ (r₃.surface.parametrization x) ∈ S₂.toThickened.thickening := by
      rw [← hS2'_thick, S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j', hy_tor⟩)
    by_cases hx_far : x ∈ O_band_far
    · rcases hx_far with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 := by
        have hmem := (r₃.surface.sites.planeInclusion_mem_surface_iff (by
          rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]; intro p hp hmem
          rw [closedDisk_mem] at hmem
          have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
            change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
            ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
          linarith [hη₃_sites p hp, p.radius_pos, norm_sub_norm_le z p.center])).mp hx_s
        exact mem_closedUnitDisk_iff.mp hmem
      have hz_n_in : ‖z‖ ≤ 1 - δ_band := by
        by_contra hgt; push Not at hgt; exact hx_nO ⟨z, ⟨hgt, by linarith⟩, rfl⟩
      have hch := (hr3_band_sub_chart z hz_lo hz_le1).2.2
      rw [hch, HandleSites.outletChart_base] at hy_S2
      have hgen_pt : i₂.1.2.coordinateCircle (radialDirection z) ∈ puncturedTorus :=
        axes_subset_puncturedTorus (coordinateCircle_axes i₂.1.2 (radialDirection z))
      have hnorm_w : ‖((i₂.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ = 1 - ‖z‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        cases i₂.1.2
        · simp [TorusFactor.signedDistance, abs_of_nonneg (by linarith : 0 ≤ 1 - ‖z‖)]
        · simp only [TorusFactor.signedDistance, abs_neg]; exact abs_of_nonneg (by linarith : 0 ≤ 1 - ‖z‖)
      have hle_tor := hS2_torNorm j₀ _ _ hgen_pt (by simpa [hej, HandleSites.generatingCircle] using hy_S2) (by rw [hnorm_w]; linarith)
      rw [hnorm_w] at hle_tor
      have hgt_tor : ρ_tor < δ_band := by dsimp only [δ_band]; nlinarith only [hρtor_pos, hΛc0, hδB0]
      dsimp only [ρ_tor] at hgt_tor
      linarith
    · have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_r3far)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hy_S2 with ⟨z', hz', hEq'⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      exact Set.disjoint_left.mp hSep_r3far ⟨x, ⟨hx_s, hx_far⟩, rfl⟩ ((T6.injective (hr₃_W ⟨x, hx_s, rfl⟩) hz'W hEq'.symm) ▸ hsub hz')
  have hr3_partition : T6.Φ '' r₃.surface.image ⊆ R3_in ∪ S₂'.toThickened.thickening ∪ S_B.toThickened.coreSurface := by
    rintro _ ⟨_, ⟨x, hx_s, rfl⟩, rfl⟩
    by_cases hx_in : x ∈ O_band_in
    · rcases hx_in with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 := by
        have hmem := (r₃.surface.sites.planeInclusion_mem_surface_iff (by
          rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]; intro p hp hmem
          rw [closedDisk_mem] at hmem
          have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
            change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
            ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
          linarith [hη₃_sites p hp, p.radius_pos, norm_sub_norm_le z p.center, hδb_lt_far])).mp hx_s
        exact mem_closedUnitDisk_iff.mp hmem
      by_cases hz_tor : 1 - ρ_tor ≤ ‖z‖
      · left; right; rw [hS2'_thick, S₂.thickening_eq]; right; refine mem_iUnion.mpr ⟨j, ?_⟩
        obtain ⟨z_m, hz_m, hz_eq⟩ := p1bStep3_sub1E_outlet_innerBand_mem_modelTorus hρtor_pos hρtor_le i₂.1.2 hz_tor hz_le1
        refine ⟨z_m, hz_m, ?_⟩
        rw [hS2_torEq j₀, hej, (hr3_band_sub_chart z (by linarith) hz_le1).2.2]
        simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, id_eq]
        dsimp only [ρ_tor] at hz_eq; rw [hz_eq]
      · push Not at hz_tor; right
        obtain ⟨hu_lo, hu_hi, hu_eq⟩ := huInv_surj z hz_lo hz_tor
        set u := uInv z
        have hu_ne : ‖u‖ ≠ 0 := by linarith
        have hcol := (hSB_collar_r3 u hu_lo.le hu_hi.le).2.2
        have hzu : (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
            (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
              ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
                rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ hu_ne])⟩)).val = z := by
          dsimp only [lam_tor]; dsimp only at hu_eq
          rw [dite_eq_right hu_ne] at hu_eq
          exact hu_eq
        rw [hzu] at hcol
        rw [← hcol, S_B.coreSurface_eq]; left
        let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact ⟨handleToEuc4 p_u, ⟨p_u, ⟨fun l => by
          by_contra hlt; push Not at hlt
          have := punctureBall_norm_lt_quarter S_B.genus_pos l hlt.le; linarith, rfl⟩, rfl⟩, rfl⟩
    · left; left; exact ⟨_, ⟨x, ⟨hx_s, hx_in⟩, rfl⟩, rfl⟩
  -- Step 8: Build `Z_core`, `V_amb`, `A_avoid`, and run `p1bStep3A_exterior_TMinus_coreAvoid` (`RouteB_03B`)!
  let Z_core : Set M :=
    T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ T6.Φ '' r₂.surface.image ∪ ⋃ t, p1bStep3_p181_grope2_horizSlice (G_sh t).grope
  have hZcore_cl : IsClosed Z_core :=
    (((dec.h₂ i₁ i₂d).compact_support.image_of_continuousOn (T6.smooth.continuousOn.mono hh2d_W)).union
      (r₂.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₂_W))).isClosed.union
      (isCompact_iUnion fun t => p1bStep3_p181_isCompact_grope2_horizSlice (G_sh t).grope).isClosed
  let α_ext : ℝ := gropeShiftBound 3
  have hαext0 : 0 < α_ext := by dsimp [α_ext, gropeShiftBound]; positivity
  have hαext16 : α_ext ≤ 1 / 16 := (gropeShiftBound_le_200 3).trans (by norm_num)
  let ρ_ext : ℝ := min (Real.sin α_ext / 8) (1 / 32)
  have hρext0 : 0 < ρ_ext := by
    have hα_lt_pi : α_ext < Real.pi := by linarith [Real.two_le_pi]
    exact lt_min (by have := Real.sin_pos_of_pos_of_lt_pi hαext0 hα_lt_pi; positivity) (by norm_num)
  have hZcore_disj_proj : Disjoint Z_core
      (S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
    have hKproj_sub_S2 : S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆ S₂.toThickened.thickening := by
      rintro _ ⟨w, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
      rw [← hS2'_thick, S₂'.thickening_eq]; right; refine mem_iUnion.mpr ⟨j', _, ?_, rfl⟩
      rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hαext0 hαext16 hρext0 (min_le_left _ _) h1 h2 h3]
      let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
      let θ : BoundaryS1 := ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)])⟩
      let φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α_ext + ρ_ext * v 1)
      let φ : BoundaryS1 := ⟨rotAngle2D φ_a torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      let wv : ClosedD2 := ⟨rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ_ext * v 0) torusBaseE0,
        mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      refine ⟨((θ, φ), wv), ⟨?_, trivial⟩, rfl⟩
      have hφ_bd : |φ_a| ≤ 1 / 8 := by
        have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans h3
        have hsin : |Real.sin α_ext| ≤ 1 / 16 := Real.abs_sin_le_abs.trans (by rw [abs_of_pos hαext0]; exact hαext16)
        have h2u : |2 * (‖u‖ - 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hsum : |Real.sin α_ext + ρ_ext * v 1| ≤ 1 := by
          calc |Real.sin α_ext + ρ_ext * v 1| ≤ |Real.sin α_ext| + |ρ_ext * v 1| := abs_add_le _ _
            _ ≤ 1 / 16 + (1 / 32) * 1 := by
                rw [abs_mul, abs_of_pos hρext0]
                have hρ32 : ρ_ext ≤ 1 / 32 := min_le_right _ _
                nlinarith only [hsin, hv1, hρext0, hρ32, abs_nonneg (v 1)]
            _ ≤ 1 := by norm_num
        dsimp only [φ_a]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        nlinarith only [h2u, hsum, abs_nonneg (2 * (‖u‖ - 1)), abs_nonneg (Real.sin α_ext + ρ_ext * v 1)]
      have hcos : 1 / 2 ≤ Real.cos φ_a := by
        have hc1 := Real.one_sub_sq_div_two_le_cos (x := φ_a)
        have h2 : φ_a ^ 2 ≤ (1 / 8) ^ 2 := by rw [← sq_abs]; nlinarith only [hφ_bd, abs_nonneg φ_a]
        linarith only [hc1, h2]
      have hsq : ‖φ.1 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos φ_a := by
        rw [euc2_norm_sq_expand]
        simp only [φ, rotAngle2D, torusAntiE0, torusBaseE0, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, mul_neg, mul_one, add_zero, sub_zero]
        linear_combination Real.cos_sq_add_sin_sq φ_a
      change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
      linarith only [hcos, hsq, sq_nonneg ‖θ.1 - torusBaseE0‖]
    have hRdual_split : ∀ y ∈ T6.Φ '' r₃d.surface.image,
        y ∉ S₂.toThickened.thickening ∨
        ∃ z_d : ℂ, 1 - ρ_tube0 < ‖z_d‖ ∧ ‖z_d‖ ≤ 1 ∧
          y = T6.Φ (r₂.surface.chart (r₂.surface.sites.outletChart i₂.1.1.1 (p1bStep3_swapFactor i₂.1.2) 1 (z_d, 0))) := by
      rintro _ ⟨x, hx, rfl⟩
      have hxb : x ∈ (dec.h₂ i₁ i₂d).support := dec.eq₃ i₁ i₂d ▸ Tower.stage _ (r₃d.body hx)
      rcases hKhdin_split x hxb with hIn | ⟨z_d, hlo, hhi, hEq⟩
      · left; intro hyS
        have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
            r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_hdin)) :=
          image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
        rcases hS2_tube hyS with ⟨z', hz', hEq'⟩
        have hz'W : z' ∈ T6.W := by
          rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
        exact Set.disjoint_left.mp hSep_hdin hIn ((T6.injective (hh2d_W hxb) hz'W hEq'.symm) ▸ hsub hz')
      · right
        have h1 : 1 - ε_gd / 2 < ‖z_d‖ := by linarith [min_le_left (min (ε_gd / 2) (η₃d / 2)) (ρ_tube0 / 2), min_le_left (ε_gd / 2) (η₃d / 2)]
        have h2 : 1 - ρ_tube0 < ‖z_d‖ := by linarith [min_le_right (min (ε_gd / 2) (η₃d / 2)) (ρ_tube0 / 2)]
        have hrad1 : ‖(radialDirection z_d).val‖ = 1 := unitSphere.unit _
        have hz_V : (z_d, (0 : ℂ)) ∈ V_gd := hVgd'_mem (hεgd_thick (Metric.mem_thickening_iff.mpr
          ⟨((radialDirection z_d).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
            have hsub : z_d - (radialDirection z_d).val = (‖z_d‖ - 1) • (radialDirection z_d).val := by
              rw [sub_smul, one_smul, scale_radialDirection z_d]
            rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]; linarith⟩))
        have hEq2 := hVgd_eq (z_d, 0) hz_V
        rw [hOut2_eq i₂d] at hEq2
        exact ⟨z_d, h2, hhi, by rw [hEq, hEq2]; rfl⟩
    have hKproj_r3d := p181_Kproj_disj_of_torEq r₂.surface r₃d.surface T6.injective
      he_eq2 hsurf2_sub htube2_sub i₂.1.1 i₂.1.2 S₂ j S₂' j' hS2'_torEq_match hρtor_pos hρtor_le
      (by dsimp [ρ_tor]; linarith) (fun z => by rw [hS2_torEq j₀, hej]) hRdual_split
      hαext0 hαext16 hρext0 (min_le_left _ _)
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hyP
      rcases hKhdin_split x hx with hIn | ⟨z_d, hlo, hhi, hEq⟩
      · have hyS := hKproj_sub_S2 hyP
        have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
            r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_hdin)) :=
          image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
        rcases hS2_tube hyS with ⟨z', hz', hEq'⟩
        have hz'W : z' ∈ T6.W := by
          rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
        exact Set.disjoint_left.mp hSep_hdin hIn ((T6.injective (hh2d_W hx) hz'W hEq'.symm) ▸ hsub hz')
      · have h1 : 1 - η₃d / 2 < ‖z_d‖ := by
          linarith [min_le_left (min (ε_gd / 2) (η₃d / 2)) (ρ_tube0 / 2), min_le_right (ε_gd / 2) (η₃d / 2)]
        have hz_pd : z_d ∈ r₃d.surface.sites.puncturedDisk := by
          refine ⟨mem_closedUnitDisk_iff.mpr hhi, ?_⟩
          rw [HandleSites.puncturedPlane, r₃d.surface.sites.remainingPlane_iff]; intro p hp hmem
          rw [mem_ball_zero_iff] at hmem
          have hinv : p.inverse.parametrize z_d = (p.radius⁻¹ : ℝ) • (z_d - p.center) := by
            change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z_d = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
            ← div_eq_inv_mul, div_lt_iff₀ p.radius_pos, one_mul] at hmem
          linarith [hη₃d_sites p hp, p.radius_pos, norm_sub_norm_le z_d p.center]
        exact Set.disjoint_left.mp hKproj_r3d ⟨x, by
          rw [hEq, dec.eq₃ i₁ i₂d]; exact ⟨r₃d.surface.sites.planeInclusion z_d, r₃d.surface.sites.plane_mem_surface hz_pd, rfl⟩, rfl⟩ hyP
    · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨w, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, hEq⟩
      rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hαext0 hαext16 hρext0 (min_le_left _ _) h1 h2 h3] at hEq
      let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
      let θ : Euc2 := ‖u‖⁻¹ • u
      let φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α_ext + ρ_ext * v 1)
      let φ : Euc2 := rotAngle2D φ_a torusAntiE0
      let wv : Euc2 := rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ_ext * v 0) torusBaseE0
      have hθ1 : ‖θ‖ = 1 := by dsimp [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
      have hφ1 : ‖φ‖ = 1 := by dsimp [φ]; rw [norm_rotAngle2D, norm_torusAntiE0]
      have hwv1 : ‖wv‖ = 1 := by dsimp [wv]; rw [norm_rotAngle2D, norm_torusBaseE0]
      have hq_pt : (⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩) ∈ torusPunctured2D := by
        have hφ_bd : |φ_a| ≤ 1 / 8 := by
          have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans h3
          have hsin : |Real.sin α_ext| ≤ 1 / 16 := Real.abs_sin_le_abs.trans (by rw [abs_of_pos hαext0]; exact hαext16)
          have h2u : |2 * (‖u‖ - 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hsum : |Real.sin α_ext + ρ_ext * v 1| ≤ 1 := by
            calc |Real.sin α_ext + ρ_ext * v 1| ≤ |Real.sin α_ext| + |ρ_ext * v 1| := abs_add_le _ _
              _ ≤ 1 / 16 + (1 / 32) * 1 := by
                  rw [abs_mul, abs_of_pos hρext0]
                  have hρ32 : ρ_ext ≤ 1 / 32 := min_le_right _ _
                  nlinarith only [hsin, hv1, hρext0, hρ32, abs_nonneg (v 1)]
              _ ≤ 1 := by norm_num
          dsimp only [φ_a]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
          nlinarith only [h2u, hsum, abs_nonneg (2 * (‖u‖ - 1)), abs_nonneg (Real.sin α_ext + ρ_ext * v 1)]
        have hcos : 1 / 2 ≤ Real.cos φ_a := by
          have hc1 := Real.one_sub_sq_div_two_le_cos (x := φ_a)
          have h2 : φ_a ^ 2 ≤ (1 / 8) ^ 2 := by rw [← sq_abs]; nlinarith only [hφ_bd, abs_nonneg φ_a]
          linarith only [hc1, h2]
        have hsq : ‖φ - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos φ_a := by
          rw [euc2_norm_sq_expand]
          simp only [φ, rotAngle2D, torusAntiE0, torusBaseE0, PiLp.sub_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_zero, mul_neg, mul_one, add_zero, sub_zero]
          linear_combination Real.cos_sq_add_sin_sq φ_a
        change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2
        linarith only [hcos, hsq, sq_nonneg ‖θ - torusBaseE0‖]
      have hS2_eq : ∃ (t : twoTorus) (wc : ℂ), t ∈ puncturedTorus ∧ ‖wc‖ = ρ_tor ∧
          S₂'.torusMap j' (torusThickMap θ φ wv) = T6.Φ (r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 t, wc)) := by
        rw [hS2'_torMap θ φ wv hθ1 hφ1 hwv1.le]
        cases hf : i₂.1.2
        · dsimp only
          rw [hS2_torEq j₀, hej]
          let wv' : ClosedD2 := ⟨-wv, mem_closedBall_zero_iff.mpr (by rw [norm_neg]; exact hwv1.le)⟩
          have hwv'1 : ‖wv'.1‖ = 1 := by dsimp [wv']; rw [norm_neg]; exact hwv1
          have hq' : (⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩, ⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩) ∈ torusPunctured2D := by
            change (1 / 16 : ℝ) ≤ ‖φ - torusBaseE0‖ ^ 2 + ‖θ - torusBaseE0‖ ^ 2
            change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 at hq_pt; linarith only [hq_pt]
          refine ⟨(p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap φ θ wv'.1)).1,
            (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap φ θ wv'.1)).2,
            p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq' wv', ?_, rfl⟩
          dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
          rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hφ1 hθ1 hwv'1.le]
          simp only [p1bStep3_normalSign, one_mul, Complex.eta]
          rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, LinearIsometryEquiv.norm_map, hwv'1, mul_one]
        · dsimp only
          rw [hS2_torEq j₀, hej]
          refine ⟨(p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap θ φ wv)).1,
            (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap θ φ wv)).2,
            p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq_pt ⟨wv, mem_closedBall_zero_iff.mpr hwv1.le⟩, ?_, rfl⟩
          dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
          rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hθ1 hφ1 hwv1.le]
          simp only [p1bStep3_normalSign, one_mul, Complex.eta]
          rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, LinearIsometryEquiv.norm_map, hwv1, mul_one]
      obtain ⟨t, wc, ht, hwc_norm, htor_eq⟩ := hS2_eq
      rw [htor_eq] at hEq
      have hs1 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 t, wc))
        ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht),
         mem_ball_zero_iff.mpr (by rw [hwc_norm]; dsimp [ρ_tor]; linarith)⟩
      have hs2 := htube2_sub (a := (s, 0)) ⟨hsurf2_sub hs, mem_ball_self hρt0_pos⟩
      have h2 := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact T6.injective hs1.2 hs2.2 hEq)
      have hw0 : wc = 0 := congrArg Prod.snd h2
      rw [hw0, norm_zero] at hwc_norm; linarith
    · exact hS2_disj_Kextall.symm.mono
        (iUnion_subset fun t => ((p1bStep3_p181_grope2_horizSlice_subset_bodyCarrier (G_sh t).grope).trans
          subset_union_left).trans ((subset_iUnion (fun t => (G_sh t).grope.carrier) t).trans subset_union_right))
        hKproj_sub_S2
  have hZcore_rot_disj : ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
      {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3) (hρs : ρ_ext ≤ |Real.sin β| / 8),
      have hρ32 : ρ_ext ≤ 1 / 32 := min_le_right _ _
      Disjoint ((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).1.carrier Z_core := by
    intro c hc0 hc β hβ0 hβ hρs hρ32
    have hsub_GA : ((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).1.carrier ⊆ G_A.carrier :=
      union_subset_union
        (((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).2.1.trans
          ((G_A.shrinkOuterCollar hc0 hc).2.1.trans sdiff_subset))
        (((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).2.2.1.trans
          (G_A.shrinkOuterCollar hc0 hc).2.2.1.le)
    refine Disjoint.union_right (Disjoint.union_right (hGA_rot_avoid hc0 hc hβ0 hβ hρext0 hρs) ?_) ?_
    · rw [Set.disjoint_left]; intro y hy ⟨_, ⟨s, hs, rfl⟩, hEq_s⟩
      have hy_not_bdy : y ∉ Set.range (S₂'.toThickened.basisA j').map := by
        rcases hy with hb | hc'
        · exact ((G_A.shrinkOuterCollar hc0 hc).2.1 (((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).2.1 hb)).2
        · exact fun hbd => Set.disjoint_left.mp hGA_caps_disj_S2
            ((G_A.shrinkOuterCollar hc0 hc).2.2.1 ▸ (((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).2.2.1 hc'))
            (S₂'.toThickened.basisA_subset j' hbd)
      rcases hsub_GA hy with hb | hc'
      · rcases hGA_body y hb with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
        · exact Set.disjoint_left.mp (hUc0_disj i₂d) (hKbd_sub hz).1
            (r₂.body ((T6.injective (hWcl_W (hKbd_sub hz).2) (hr₂_W ⟨s, hs, rfl⟩) hEq_s.symm) ▸ ⟨s, hs, rfl⟩))
        · have hAtt_eq : (dec.r₃ i₁ i₂d).surface.attachingBoundary.chart = (dec.h₂ i₁ i₂d).attachingBoundary.chart := by
            rw [dec.eq₃ i₁ i₂d]; rfl
          obtain ⟨heq, ht, _, _, ht0, _, hpos, hneg, _⟩ := hExtCol_d p hge
          rw [hAtt_eq] at hEq_s
          have hs1 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
            ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩
          have hs2 := htube2_sub (a := (s, 0)) ⟨hsurf2_sub hs, mem_ball_self hρt0_pos⟩
          have hzx := T6.injective (heq.symm ▸ hs1.2) (hr₂_W ⟨s, hs, rfl⟩) hEq_s.symm
          rw [heq] at hzx
          have hpair := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact hzx)
          have hw0 : (i₂d.1.2.outletCoordinates _).2 = 0 := congrArg Prod.snd hpair
          cases hf : i₂d.1.2
          · have := hpos hf; rw [hw0] at this; simp at this
          · have := hneg hf; rw [hw0] at this; simp at this
      · rcases hGA_caps hc' with ⟨z, hz, rfl⟩ | hK
        · exact Set.disjoint_left.mp (hUc0_disj i₂d) (hKbd_sub hz).1
            (r₂.body ((T6.injective (hWcl_W (hKbd_sub hz).2) (hr₂_W ⟨s, hs, rfl⟩) hEq_s.symm) ▸ ⟨s, hs, rfl⟩))
        · exact Set.disjoint_left.mp hKextall_disj_r2r3 (Or.inl hK) ⟨_, Or.inl ⟨s, hs, rfl⟩, hEq_s⟩
    · exact hGA_disj_Zfull.mono hsub_GA subset_union_right
  let V_amb : Set M :=
    ((Ω_pkg \ (Z_eff ∪ K_caps_all)) ∩ (T6.Φ '' T6.W)) \ (T6.Φ '' K_bd ∪ K_ext_lift ∪ R3_in)
  have hKbd_M_cl : IsClosed (T6.Φ '' K_bd) :=
    (hKbd_cpt.image_of_continuousOn (T6.smooth.continuousOn.mono ((hKbd_sub.trans inter_subset_right).trans hWcl_W))).isClosed
  have hVamb_o : IsOpen V_amb :=
    ((hΩ_open.sdiff (hZeff_cl.union hKcaps_cl)).inter T6.openV).sdiff ((hKbd_M_cl.union hKextl_cpt.isClosed).union hR3in_cl)
  have hVamb_tor : S₂'.torusMap j' '' modelPuncturedTorus4D ⊆ V_amb := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hS2'_tor_in_Wcl hy
    have hyS2 : T6.Φ z ∈ S₂.toThickened.thickening := by
      rw [← hS2'_thick, S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j', hy⟩)
    refine ⟨⟨⟨hz.2.1, hz.2.2⟩, ⟨z, hz.1, rfl⟩⟩, ?_⟩
    rintro ((hKbd | hKext) | hR3)
    · exact Set.disjoint_left.mp hKbd_disj_S2 hKbd hyS2
    · exact Set.disjoint_left.mp hS2_disj_Kextall hyS2 (Or.inl hKext)
    · exact Set.disjoint_left.mp hR3in_disj_tor hR3 hy
  obtain ⟨ε_ext, δ_B', b_ext, T_ext, D_ext, hε0, _, _, hδB'0, hδB'4, _, hText_body_sub, hText_caps_sub,
      hText_open_sub, hText_body_Z, hText_caps_Z, hText_disj_S2, hText_disj_SB, hText_inter_D,
      hDext_injOn, hDext_sub, _, _, hDext_formula, hDext_hits⟩ :=
    p1bStep3A_exterior_TMinus_coreAvoid S₂' j' G_A S_B
      hδA0 hδA8 hΛc0 hΛc2 hδB0 hδB8 hΛc0 hΛc2 hGA_col hSB_col
      hGA_inter_S2 hSB_inter_S2 hGA_disj_SB hGA_openCaps_disj
      (ε_max := 1 / 8) (by norm_num) hαext0 le_rfl hρext0 (min_le_left _ _)
      V_amb hVamb_o hVamb_tor
      (hΩ_obs.mono_left (sdiff_subset.trans (inter_subset_left.trans sdiff_subset)))
      (Disjoint.mono_right hGA_open (Set.disjoint_left.mpr fun _ hV hO => hV.2 (Or.inl hO)))
      ∅ isClosed_empty (empty_disjoint _)
      Z_core hZcore_cl hZcore_disj_proj hZcore_rot_disj
  have hDext_inj : Function.Injective D_ext.disc.framing := fun p₁ p₂ h => hDext_injOn (mem_univ _) (mem_univ _) h
  have hDext_R3 : ∀ y ∈ Set.range D_ext.disc.framing, y ∈ T6.Φ '' r₃.surface.image → y ∈ S_B.toThickened.coreSurface := fun y hD hw => by
    rcases hr3_partition hw with (hR3 | hS2) | hSB
    · exact ((hDext_sub hD).1.2 (Or.inr hR3)).elim
    · exact ((hDext_sub hD).2 (Or.inl (Or.inl hS2))).elim
    · exact hSB
  -- Check `T_ext.carrier ⊆ Ω_pkg \ (Z_bad ∪ T6.baseCarrier)` and all hypotheses of `02B1` Section 2!
  have hText_car_disj_r3 : Disjoint T_ext.carrier (T6.Φ '' r₃.surface.image) := by
    rw [Set.disjoint_left]; rintro y (hb | hc) hr3
    · rcases hr3_partition hr3 with (hR3 | hS2) | hSB
      · rcases hText_body_sub hb with hGA | ⟨hV, _⟩
        · exact Set.disjoint_left.mp hGA_car_disj_r3 (Or.inl hGA) hr3
        · exact hV.2 (Or.inr hR3)
      · exact Set.disjoint_left.mp hText_disj_S2 hb hS2
      · exact Set.disjoint_left.mp hText_disj_SB hb (S_B.toThickened.coreSurface_subset hSB)
    · exact Set.disjoint_left.mp hGA_car_disj_r3 (Or.inr (hText_caps_sub hc)) hr3
  have hText_car_UZ : T_ext.carrier ⊆ Ω_pkg \ (Z_bad ∪ T6.baseCarrier) := by
    rintro y (hb | hc)
    · have hΩe : y ∈ Ω_pkg \ Z_eff := by
        rcases hText_body_sub hb with hGA | ⟨hV, _⟩
        · exact hGA_car_sub_Ω (Or.inl hGA)
        · exact ⟨hV.1.1.1, fun hZ => hV.1.1.2 (Or.inl hZ)⟩
      refine ⟨hΩe.1, fun hbad => ?_⟩
      rcases hbad with hZb | hBase
      · exact hΩe.2 (Or.inl hZb)
      · rcases hBase_part hBase with ((hRest | hh2d) | hr2) | hr3
        · exact hΩe.2 (Or.inr hRest)
        · exact Set.disjoint_left.mp hText_body_Z hb (Or.inl (Or.inl hh2d))
        · exact Set.disjoint_left.mp hText_body_Z hb (Or.inl (Or.inr hr2))
        · exact Set.disjoint_left.mp hText_car_disj_r3 (Or.inl hb) hr3
    · have hΩe := hGA_car_sub_Ω (Or.inr (hText_caps_sub hc))
      refine ⟨hΩe.1, fun hbad => ?_⟩
      rcases hbad with hZb | hBase
      · exact hΩe.2 (Or.inl hZb)
      · rcases hBase_part hBase with ((hRest | hh2d) | hr2) | hr3
        · exact hΩe.2 (Or.inr hRest)
        · exact Set.disjoint_left.mp hText_caps_Z hc (Or.inl (Or.inl hh2d))
        · exact Set.disjoint_left.mp hText_caps_Z hc (Or.inl (Or.inr hr2))
        · exact Set.disjoint_left.mp hText_car_disj_r3 (Or.inr hc) hr3
  have hDext_open_disj_Text : Disjoint (D_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) T_ext.carrier := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (hb | hc)
    · have hmem : D_ext.disc.framing p ∈ Set.range b_ext.map := hText_inter_D ▸ ⟨hb, mem_range_self p⟩
      exact Set.disjoint_left.mp D_ext.open_disj_bdy ⟨p, hp, rfl⟩ hmem
    · exact (hDext_sub (mem_range_self p)).1.2 (Or.inl (hGA_caps (hText_caps_sub hc)))
  have hText_open_disj_Dext : Disjoint T_ext.openCapsCarrier (Set.range D_ext.disc.framing) :=
    Set.disjoint_left.mpr fun _ ho hD => (hDext_sub hD).1.2 (Or.inl (hGA_open (hText_open_sub ho)))
  have hGsh_horiz_disj : ∀ t, Disjoint (p1bStep3_p181_grope2_horizSlice (G_sh t).grope)
      (T_ext.carrier ∪ Set.range D_ext.disc.framing) := fun t => by
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
    · exact hText_body_Z.symm.mono_left ((subset_iUnion (fun t => p1bStep3_p181_grope2_horizSlice (G_sh t).grope) t).trans subset_union_right)
    · exact hText_caps_Z.symm.mono_left ((subset_iUnion (fun t => p1bStep3_p181_grope2_horizSlice (G_sh t).grope) t).trans subset_union_right)
    · exact Set.disjoint_right.mpr fun y hD hh => (hDext_sub hD).2 (Or.inr (Or.inr (mem_iUnion.mpr ⟨t, hh⟩)))
  have hGsh_caps_disj_bodyD : ∀ t, Disjoint (G_sh t).grope.capsCarrier (T_ext.bodyCarrier ∪ Set.range D_ext.disc.framing) := by
    intro t; rw [Set.disjoint_left]; intro y hyC hBD
    have hyAll : y ∈ K_caps_all := mem_iUnion.mpr ⟨t, hyC⟩
    rcases hBD with hB | hD
    · rcases hText_body_sub hB with hGA | ⟨hV, _⟩
      · rcases hGA_body_Wcl hGA with ⟨z, hz, rfl⟩; exact hz.2.2 (Or.inr hyAll)
      · exact hV.1.1.2 (Or.inr hyAll)
    · exact (hDext_sub hD).1.1.1.2 (Or.inr hyAll)
  -- Step 9: Run `p1bStep3_p181_split_Text_height2_push_Gkeep_and_contract_Fplus` (`02B1` Section 2)!
  obtain ⟨α_h, ρ_h, hα_h, hρ_h0, hρ_h32, T_ext2, D_ext2, b_F, F_cap,
      hT2_UZ, _, hD2_rng, hD2_inj, hD2_fr, hα_inj, hD2_open_T2, hT2_open_D2, hT2_pw,
      hF_open_UZ, hF_rng, hF_disj_T2, hF_germ, hF_pw, hF_dp_open, hF_tr, hF_fin, hF_nt, hF_bal⟩ :=
    p1bStep3_p181_split_Text_height2_push_Gkeep_and_contract_Fplus P.orient
      hΩ_open hΩ_obs (hZbad_cl.union hT6base_cl) T_ext D_ext hDext_inj hText_car_UZ
      hDext_open_disj_Text hText_open_disj_Dext
      (fun y hy => (hDext_sub hy).1.1.1.1)
      (fun t => (G_sh t).grope) hGsh_pw (fun t => (G_sh t).leaf_transverse)
      (fun t y hy => ⟨(hGsh_sub_Ω t hy.1).1, fun h => h.elim
        (fun hZb => (hGsh_sub_Ω t hy.1).2 (Or.inl hZb))
        (fun hB => Set.disjoint_left.mp (hGsh_open_base t) hy hB)⟩)
      hGsh_horiz_disj hGsh_caps_disj_bodyD M_slots
  -- Step 10: Verify `hOff_core` on `S_B`'s outer collar and package `(env, slots, b_F, F_cap)`!
  have hOff_core : ∀ (u_p v_p : Euc2), 1 - δ_B' < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
      S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ T6.Φ '' r₃.surface.image := by
    rintro u_p v_p hup_lo hup_hi hvp_le hvp_ne ⟨_, ⟨s, hs, rfl⟩, hEq_s⟩
    let p_in : StandardHandle := (⟨u_p, mem_closedBall_zero_iff.mpr hup_hi.le⟩, ⟨v_p, mem_closedBall_zero_iff.mpr hvp_le⟩)
    have hraw := hSB_col_raw p_in (by dsimp [p_in, δ_B] at *; linarith only [hup_lo, hδB'4])
    change S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) = _ at hraw
    rw [hraw] at hEq_s
    set z_tw := TW_n (handleToEuc4 p_in)
    set w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s z_tw
    have hztw_n : ‖(euc4ToEuc2Prod z_tw).1‖ = ‖u_p‖ := by rw [hTWn_norm]; simp [p_in, handleToEuc4]
    have hztw_v : (euc4ToEuc2Prod z_tw).2 = v_p := by rw [hTWn_snd]; simp [p_in, handleToEuc4]
    have hw2_ne : w_pol.2 ≠ 0 := by
      by_cases hv1 : v_p 1 = 0
      · have hv0 : v_p 0 ≠ 0 := fun h0 => hvp_ne (by ext i; fin_cases i <;> assumption)
        intro h0; have hre : w_pol.2.re = 0 := congrArg Complex.re h0
        have hre_eq : w_pol.2.re = (ρ_tor / 8) * v_p 0 := by
          dsimp only [w_pol]
          rw [p1bStep3A_extPolarCollarMap_eq_outer hηc0 hδc0 hδc_η hδc8
            (by rw [hztw_n]; dsimp only [δ_B] at hδB'4; linarith only [hup_lo, hδB'4, hηcolB_le, hδc0]), hztw_v]
        rw [hre_eq] at hre; exact mul_ne_zero (by positivity) hv0 hre
      · intro h0; have him : w_pol.2.im = 0 := congrArg Complex.im h0
        have hiff := p1bStep3A_extPolarCollarMap_im_eq_zero_iff hηc0 hδc0 hρtor_pos hΛc0 hΛc2 hsgn_s
          (z := z_tw) (by rw [hztw_n]; linarith only [hup_lo, hup_hi, hδB'4, hδB8])
          (by rw [hztw_v]; exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_p 1).trans hvp_le).trans (by norm_num))
        exact hv1 (hztw_v ▸ hiff.mp him)
    have hprop := uniDual_extPolarCollarMap_outlet_props hηc0 (by linarith only [hηc_4]) hδc0 hδc_η hρtor_pos hρtor_le
      hΛc0 hΛc2 hsgn_s i₂.1.2 (by rw [hztw_n]; dsimp only [δ_B] at hδB'4; linarith only [hup_lo, hδB'4, hηcolB_le, hδc_η, hδc0])
      (by rw [hztw_n]; exact hup_hi.le) (by rw [hztw_v]; exact hvp_le)
    have hηc_far : η_c / 4 ≤ ε_far := by
      dsimp only [ε_far]
      exact le_min (by linarith only [hηc_egs])
        (le_min (by linarith only [hηc_η3, hη₃_pos])
          (le_min (by linarith only [hηc_tube2, hρtube2_pos]) (by linarith only [hηc_4])))
    have hw1_pd : w_pol.1 ∈ r₃.surface.sites.puncturedDisk :=
      (hr3_band_sub_chart w_pol.1 (by dsimp [ρ_tor] at *; linarith only [hprop.2.2.2.2.2.1, hηc_far, hρ_far_lt]) hprop.2.2.2.2.1).1
    have hw2_lt : ‖w_pol.2‖ < ρ_tube3 := by dsimp [ρ_tor] at *; linarith only [hprop.2.2.2.2.2.2.1, hρ_tube3, hρ0]
    have hs1 := htube3_sub (a := (r₃.surface.sites.planeInclusion w_pol.1, w_pol.2))
      ⟨hsurf3_sub (r₃.surface.sites.plane_mem_surface hw1_pd), mem_ball_zero_iff.mpr hw2_lt⟩
    have hs2 := htube3_sub (a := (s, 0)) ⟨hsurf3_sub hs, mem_ball_self hρt3_pos⟩
    exact hw2_ne (congrArg Prod.snd (e_r3.injOn hs1.1 hs2.1 (by rw [congrFun he_eq3, congrFun he_eq3]; exact T6.injective hs1.2 hs2.2 hEq_s.symm)))
  let env : P1BStep3P181HandleDualEnv T6 dec i₁ i₂ Ω_pkg :=
    { hr₃_W := hr₃_W
      hΩ_open := hΩ_open
      hΩ_obs := hΩ_obs
      b₂' := b₂'
      S₂' := S₂'
      j' := j'
      S_B := S_B
      ε_ext := ε_ext
      α_ext := α_ext
      ρ_ext := ρ_ext
      Λ_c := Λ_c
      δ_B := δ_B
      δ_B' := δ_B'
      ρ_tor := ρ_tor
      lam_tor := lam_tor
      hε0 := hε0
      hρext0 := hρext0
      hρext32 := min_le_right _ _
      hΛc0 := hΛc0
      hδB8 := hδB8
      hδB'4 := hδB'4
      hlam0 := hlam0
      hlam1 := hlam1
      b_ext := b_ext
      D_ext := D_ext
      hDext_R3 := hDext_R3
      hDext_formula := hDext_formula
      hDext_hits := hDext_hits
      hSB_collar_r3 := hSB_collar_r3
      huInv_open := huInv_open
      hOff_core := hOff_core }
  let slots_raw : Fin M_slots → P1BStep3P181HandleSlot env := fun q =>
    { α_slot := α_h q
      ρ_slot := ρ_h
      hα_slot := hα_h q
      hρ_slot0 := hρ_h0
      hρ_slot32 := hρ_h32
      b_slot := b_ext.subDisc (hα_h q) hρ_h0 hρ_h32
      T_slot := T_ext2 q
      D_slot := D_ext2 q
      hT_sub_Ω := fun y hy => (hT2_UZ q hy).1
      hT_disj_base := Set.disjoint_left.mpr fun _ hy hB => (hT2_UZ q hy).2 (Or.inr hB)
      hD_sub_Ω := fun y hy => (hDext_sub (hD2_rng q hy)).1.1.1.1
      hD_inj := hD2_inj q
      hD_rng_ext := hD2_rng q
      hD_fr := hD2_fr q
      hD_open_disj_T := hD2_open_T2 q
      hT_open_disj_D := hT2_open_D2 q }
  have hSlots_sh_ex : ∀ q : Fin M_slots, ∃ S' : P1BStep3P181HandleSlot env,
      S'.α_slot = (slots_raw q).α_slot ∧
      S'.closedCarrier ⊆ (slots_raw q).closedCarrier ∧
      Disjoint S'.closedCarrier
        (T6.Φ '' (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, (dec.h₃ i₁ i₂ i₃).support) ∪
          T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.axisCircles)) := fun q => by
    have hrem2_o : IsOpen (ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2)) := by
      have hK_cpt : IsCompact (⋃ p ∈ r₃.surface.sites.sites, p.parametrize '' closedDisk 2) :=
        r₃.surface.sites.finite.isCompact_biUnion fun p _ => (isCompact_closedDisk 2).image p.continuous_parametrize
      have hEq : r₃.surface.sites.remainingPlane (closedDisk 2) = (⋃ p ∈ r₃.surface.sites.sites, p.parametrize '' closedDisk 2)ᶜ := by
        ext z; simp only [HandleSites.remainingPlane, mem_compl_iff, mem_iUnion, exists_prop]
      rw [hEq]; exact isOpen_ball.inter hK_cpt.isClosed.isOpen_compl
    obtain ⟨r_q, hrq0, hrq_sub⟩ := Metric.isOpen_iff.mp hrem2_o (slots_raw q).zCenter (slots_raw q).zCenter_props.1
    have hBq_sub : closedBall (slots_raw q).zCenter (r_q / 2) ⊆
        ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4)) := by
      intro z hz
      have h2 := hrq_sub (closedBall_subset_ball (half_lt_self hrq0) hz)
      refine ⟨h2.1, ?_⟩
      rw [r₃.surface.sites.remainingPlane_iff]; intro p hp hm
      exact r₃.surface.sites.remainingPlane_iff.mp h2.2 p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
    obtain ⟨S', hα', hsub', hball'⟩ := (slots_raw q).shrinkIntoBall (half_pos hrq0) hBq_sub
    refine ⟨S', hα', hsub', Disjoint.union_right ?_ ?_⟩
    · refine Disjoint.mono_left hsub' (Disjoint.union_left ?_ ?_)
      · exact Set.disjoint_left.mpr fun _ hy hh3 => (hT2_UZ q hy).2 (Or.inr (hKrest_sub_base (Or.inr (by
          rcases hh3 with ⟨x, hx, rfl⟩; exact ⟨x, Or.inr hx, rfl⟩))))
      · exact Set.disjoint_left.mpr fun _ hy hh3 => (hDext_sub (hD2_rng q hy)).1.1.1.2 (Or.inl (Or.inr (Or.inr (by
          rcases hh3 with ⟨x, hx, rfl⟩; exact ⟨x, Or.inr hx, rfl⟩))))
    · refine Disjoint.union_left ?_ ?_
      · exact S'.hT_disj_base.mono_right (by
          rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact Or.inl ⟨_, Or.inl (by
            rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ (dec.eq₂ i₁ ▸
              Tower.child_subset (dec.h₂ i₁) i₂ (dec.eq₃ i₁ i₂ ▸ Tower.stage _ (r₃.body
                ⟨x, (r₃.surface.sites.axisCircles_subset_interior hx).1, rfl⟩)))), rfl⟩)
      · rw [Set.disjoint_left]; rintro _ hyD ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hy_r3 : T6.Φ (r₃.surface.parametrization x) ∈ T6.Φ '' r₃.surface.image :=
          ⟨_, ⟨x, (r₃.surface.sites.axisCircles_subset_interior hx).1, rfl⟩, rfl⟩
        rcases hball' ⟨hyD, hy_r3⟩ with ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hEq⟩
        have hz_src : z ∈ r₃.surface.sites.planeChartSource := by
          have h34 := (hBq_sub (ball_subset_closedBall hz)).2
          rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]
          intro p hp hm; exact r₃.surface.sites.remainingPlane_iff.mp h34 p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
        have hz_s : r₃.surface.sites.planeInclusion z ∈ r₃.surface.sites.surface :=
          (r₃.surface.sites.planeInclusion_mem_surface_iff hz_src).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBq_sub (ball_subset_closedBall hz)).1).le)
        have hxeq := r₃.surface.embeddingOn_parametrization.injOn hz_s (r₃.surface.sites.axisCircles_subset_interior hx).1
          (T6.injective (hr₃_W ⟨_, hz_s, rfl⟩) (hr₃_W ⟨_, (r₃.surface.sites.axisCircles_subset_interior hx).1, rfl⟩) hEq)
        exact r₃.surface.sites.planeInclusion_not_mem_axisCircles hz_src (hxeq.symm ▸ hx)
  choose slots hslots_α hslots_sub hslots_h3_ax using hSlots_sh_ex
  have hz_inj : Function.Injective (fun q : Fin M_slots => (slots q).zCenter) := fun q₁ q₂ hEq => by
    by_contra hne
    have hpt : (D_ext2 q₁).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
        (D_ext2 q₂).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ := by
      have h1 := (slots_raw q₁).zCenter_props.2.1
      have h2 := (slots_raw q₂).zCenter_props.2.1
      have hzEq : (slots_raw q₁).zCenter = (slots_raw q₂).zCenter := by
        simpa only [P1BStep3P181HandleSlot.zCenter, hslots_α q₁, hslots_α q₂] using hEq
      exact h1.trans ((congrArg (fun z => T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z))) hzEq).trans h2.symm)
    exact Set.disjoint_left.mp (hT2_pw hne)
      (Or.inr ((D_ext2 q₁).disc.range_core_subset ⟨_, rfl⟩))
      (Or.inr ((D_ext2 q₂).disc.range_core_subset ⟨_, hpt.symm⟩))
  refine ⟨env, slots, b_F, F_cap, ?_, ?_, hslots_h3_ax,
    fun q₁ q₂ hne => (hT2_pw hne).mono (hslots_sub q₁) (hslots_sub q₂), hz_inj, hF_open_UZ, ?_,
    fun t q => (hF_disj_T2 t q).mono_right (hslots_sub q),
    fun t => (G_sh t).collar.trans (hF_germ t).symm, hF_pw, hF_dp_open, hF_tr, hF_fin, hF_nt, hF_bal⟩
  · intro q; refine Disjoint.mono_left (hslots_sub q)
      (Disjoint.union_left (Set.disjoint_left.mpr fun _ hy hZ => (hT2_UZ q hy).2 (Or.inl hZ)) ?_)
    exact Set.disjoint_left.mpr fun _ hy hZ => (hDext_sub (hD2_rng q hy)).1.1.1.2 (Or.inl (Or.inl hZ))
  · intro q; refine Disjoint.mono_left (hslots_sub q) (Disjoint.union_left ?_ ?_)
    · rw [Set.disjoint_left]; rintro _ hy ((hRest | hh2d) | hr2)
      · exact (hT2_UZ q hy).2 (Or.inr (hKrest_sub_base hRest))
      · exact (hT2_UZ q hy).2 (Or.inr (Or.inl (by
          rcases hh2d with ⟨x, hx, rfl⟩
          exact ⟨x, Or.inl (dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁ (dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂d hx)), rfl⟩)))
      · exact (hT2_UZ q hy).2 (Or.inr (Or.inl (by
          rcases hr2 with ⟨x, hx, rfl⟩
          exact ⟨x, Or.inl (dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁ (dec.eq₂ i₁ ▸ Tower.stage (dec.h₂ i₁) (r₂.body hx))), rfl⟩)))
    · rw [Set.disjoint_left]; rintro _ hy ((hRest | hh2d) | hr2)
      · exact (hDext_sub (hD2_rng q hy)).1.1.1.2 (Or.inl (Or.inr hRest))
      · exact (hDext_sub (hD2_rng q hy)).2 (Or.inr (Or.inl (Or.inl hh2d)))
      · exact (hDext_sub (hD2_rng q hy)).2 (Or.inr (Or.inl (Or.inr hr2)))
  · intro t y hy
    rcases hF_rng t hy with hUZ | hb
    · exact ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl hZ)⟩
    · exact ⟨(hGsh_bdy t hb).1.1, fun hZ => (hGsh_bdy t hb).1.2 (Or.inl hZ)⟩

end HandleDualFactory

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181_grope2_shrinkBdyNormal
#print axioms Poincare4DModern.Core.P1BStep3P181HandleSlot.shrinkIntoBall
#print axioms Poincare4DModern.Core.P1BStep3P181HandleSlot.split
#print axioms Poincare4DModern.Core.p1bStep3_p181_build_handle_Fplus_and_slots
