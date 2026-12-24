import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_02A_InductiveModeIILift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_02B1_CollarRestoreAndPushContract4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03B1_DualCoreRooms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — UniDual Part 3C2A: Outer Normal Clamp & Stage-6 Outlet Separation
(`OAI_SwarmP1BDirect_Step3_UniDual_03C2A_ShrinkBdyNormal4D`)

Self-contained modular helpers feeding `UniDual_03C2B_Half2SlotsAndFPlus4D`:
1. **`p1bStep3_uniDual_03C2A_grope2_shrinkBdyNormal`**: radially clamps ONLY the outer normal
   fiber of `G : P1BStep3OutletHeight2Grope` near `{‖u‖ = 1}` into any open `U_att ⊇ Φ '' g.support`
   while preserving `{‖u‖ ≤ 1/2}` (all tori, children, leaf caps) AND `{‖v‖ < a}` (exact
   `𝓝ˢ attachingCircle` collar germ) pointwise identically!
2. **`p1bStep3_uniDual_03C2A_stage6_outletCircle_disj_other`**: proves every Stage-6 outlet circle
   of `t : P1BStep3P181H2TermIdx dec i₁ i₂d` lies in `(dec.h₂ i₁ i₂d).support` and is 100% disjoint
   from `r₂ ∪ r₃ ∪ r₃d ∪ r₄ ∪ r₅ ∪ sibling h₃/h₄/h₅`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section ShrinkBdyNormal

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1600000 in
/-- **Outer-Collar Normal Clamp (`p1bStep3_uniDual_03C2A_grope2_shrinkBdyNormal`)**:
Clamps ONLY the outer normal fiber of `G : P1BStep3OutletHeight2Grope` near `{‖u‖ = 1}` so that
`Set.range G'.b.map ⊆ U_att` for any open `U_att ⊇ Φ '' g.support`, leaving `{‖u‖ ≤ 1/2}` (all
tori, children, leaf caps) AND `{‖v‖ < a}` (exact `𝓝ˢ attachingCircle` collar germ) fixed! -/
theorem p1bStep3_uniDual_03C2A_grope2_shrinkBdyNormal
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
  have hS1_sub : ∀ u : BoundaryS1, G.grope.stage.baseMap (euc2ProdToEuc4 (u.1, 0)) ∈ U_att := fun u => by
    let w : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
    have hw_ac : w ∈ attachingCircle := attachingCircle_iff.mpr
      ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_sphere_zero_iff_norm.mp u.2, rfl⟩
    have hEq := Filter.EventuallyEq.self_of_nhdsSet G.collar hw_ac
    have h4 : complexTwoToEuc4CLE_A8 w = euc2ProdToEuc4 (u.1, 0) := by
      simp [w, complexTwoToEuc4CLE_A8_apply]
    change Φ (g.chart w) = G.grope.stage.baseMap (complexTwoToEuc4CLE_A8 w) at hEq
    rw [← h4, ← hEq]
    exact hUatt_g ⟨g.chart w, ⟨w, hw_ac, rfl⟩, rfl⟩
  let S1_E4 : Set Euc4 := (fun u : BoundaryS1 => euc2ProdToEuc4 (u.1, 0)) '' univ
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
    Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have hχ_bnd (u : Euc2) : 0 ≤ χ u ∧ χ u ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ_zero {u : Euc2} (hu : ‖u‖ ≤ 1 / 2) : χ u = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by nlinarith [norm_nonneg u])) (by norm_num))
  have hχ_one {u : Euc2} (hu : 3 / 4 ≤ ‖u‖) : χ u = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < (3 / 4) ^ 2 - (1 / 2) ^ 2)).mpr
      (by nlinarith [norm_nonneg u]))
  let g_v : Euc2 → Euc2 → Euc2 := fun u v =>
    WithLp.toLp 2 ![(1 - χ u) * v 0 + χ u * ψ (v 0), (1 - χ u) * v 1 + χ u * ψ (v 1)]
  let Ψ : Euc4 → Euc4 := fun z => let p := euc4ToEuc2Prod z; euc2ProdToEuc4 (p.1, g_v p.1 p.2)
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
        calc |(1 - χ u) * v 0 + χ u * ψ (v 0)| ≤ |(1 - χ u) * v 0| + |χ u * ψ (v 0)| := abs_add_le _ _
          _ = (1 - χ u) * |v 0| + χ u * |ψ (v 0)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [(hχ_bnd u).2]), abs_of_nonneg (hχ_bnd u).1]
          _ ≤ (1 - χ u) * |v 0| + χ u * |v 0| := by nlinarith [hψ_le_abs (v 0), (hχ_bnd u).1]
          _ = |v 0| := by ring
      have h1 : |(1 - χ u) * v 1 + χ u * ψ (v 1)| ≤ |v 1| := by
        calc |(1 - χ u) * v 1 + χ u * ψ (v 1)| ≤ |(1 - χ u) * v 1| + |χ u * ψ (v 1)| := abs_add_le _ _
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
      simp only [g_v, hχ_one hu, sub_self, zero_mul, one_mul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 := hψ_le_half hv0; have h1 := hψ_le_half hv1
      rw [← sq_abs (ψ (v 0)), ← sq_abs (ψ (v 1))]
      nlinarith [abs_nonneg (ψ (v 0)), abs_nonneg (ψ (v 1))]
    nlinarith [norm_nonneg (g_v u v)]
  have hΨ_inj : Function.Injective Ψ := fun z₁ z₂ hEq => by
    have hu : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by rw [← hΨ_fst z₁, ← hΨ_fst z₂, hEq]
    have hv : g_v (euc4ToEuc2Prod z₁).1 (euc4ToEuc2Prod z₁).2 = g_v (euc4ToEuc2Prod z₁).1 (euc4ToEuc2Prod z₂).2 := by
      have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
      simpa [Ψ, euc4ToEuc2Prod_euc2ProdToEuc4, hu] using h2
    set c := χ (euc4ToEuc2Prod z₁).1
    have hMono : StrictMono (fun x : ℝ => (1 - c) * x + c * ψ x) := by
      apply strictMono_of_deriv_pos fun x => ?_
      have hd : HasDerivAt (fun t : ℝ => (1 - c) * t + c * ψ t) ((1 - c) * 1 + c * η x) x :=
        ((hasDerivAt_id x).const_mul (1 - c)).add ((hψ_deriv x).const_mul c)
      rw [hd.deriv]; nlinarith [(hχ_bnd (euc4ToEuc2Prod z₁).1).1, (hχ_bnd (euc4ToEuc2Prod z₁).1).2, (hη_bnd x).1, hlam0]
    have hv_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      ext i; fin_cases i
      · exact hMono.injective (by simpa [g_v, c] using congrArg (fun v : Euc2 => v 0) hv)
      · exact hMono.injective (by simpa [g_v, c] using congrArg (fun v : Euc2 => v 1) hv)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hu hv_eq]
  have hΨ_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ Ψ z) := fun z => by
    suffices hinj : Function.Injective (fderiv ℝ Ψ z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    intro w₁ w₂ hEq
    have hdiff : (fderiv ℝ Ψ z) (w₁ - w₂) = 0 := by rw [map_sub, hEq, sub_self]
    set d := w₁ - w₂
    have hd1 : (euc4ToEuc2Prod d).1 = 0 := by
      have hcomp : (euc4FstCLM : Euc4 → Euc2) ∘ Ψ = euc4FstCLM := funext hΨ_fst
      have h1 := congrArg (fun f => fderiv ℝ f z d) hcomp
      rw [fderiv_comp z euc4FstCLM.differentiableAt (hΨ_cd.differentiable (by simp) z),
        euc4FstCLM.fderiv, euc4FstCLM.fderiv] at h1
      simp only [ContinuousLinearMap.comp_apply, hdiff, map_zero] at h1; exact h1.symm
    let γ : ℝ → Euc4 := fun t => z + t • d
    have hγ_der : HasDerivAt γ d (0 : ℝ) := by simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
    have hγ0 : γ 0 = z := by simp [γ]
    have hγ_u : ∀ t : ℝ, (euc4ToEuc2Prod (γ t)).1 = (euc4ToEuc2Prod z).1 := fun t => by
      change euc4FstCLM (z + t • d) = euc4FstCLM z
      rw [euc4FstCLM.map_add, euc4FstCLM.map_smul, show euc4FstCLM d = 0 from hd1, smul_zero, add_zero]
    have hγ_v : ∀ t : ℝ, (euc4ToEuc2Prod (γ t)).2 = (euc4ToEuc2Prod z).2 + t • (euc4ToEuc2Prod d).2 := fun t => by
      change euc4SndCLM (z + t • d) = euc4SndCLM z + t • euc4SndCLM d
      rw [euc4SndCLM.map_add, euc4SndCLM.map_smul]
    have hder0 : HasDerivAt (Ψ ∘ γ) 0 (0 : ℝ) := by
      have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ (γ 0)) (γ 0) := (hΨ_cd.differentiable (by simp) (γ 0)).hasFDerivAt
      have h2 := h1.comp_hasDerivAt (0 : ℝ) hγ_der
      rwa [hγ0, hdiff] at h2
    have hd2 : (euc4ToEuc2Prod d).2 = 0 := by
      set u0 := (euc4ToEuc2Prod z).1; set v0 := (euc4ToEuc2Prod z).2; set dv := (euc4ToEuc2Prod d).2
      ext i
      let hproj_clm : Euc4 →L[ℝ] ℝ :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).comp euc4SndCLM
      have hproj : HasDerivAt (fun t : ℝ => (euc4ToEuc2Prod (Ψ (γ t))).2 i) 0 (0 : ℝ) := by
        have h1 : HasDerivAt (hproj_clm ∘ (Ψ ∘ γ)) 0 (0 : ℝ) := by
          simpa only [map_zero] using hproj_clm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hder0
        simpa [hproj_clm, Function.comp_def, euc4SndCLM] using h1
      have hfun : (fun t : ℝ => (euc4ToEuc2Prod (Ψ (γ t))).2 i) =
          fun t : ℝ => (1 - χ u0) * (v0 i + t * dv i) + χ u0 * ψ (v0 i + t * dv i) := by
        funext t; fin_cases i <;> simp [Ψ, g_v, hγ_u t, hγ_v t, u0, v0, dv]
      rw [hfun] at hproj
      have hlin : HasDerivAt (fun t : ℝ => v0 i + t * dv i) (dv i) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dv i)).const_add (v0 i)
      have hcalc : HasDerivAt (fun t : ℝ => (1 - χ u0) * (v0 i + t * dv i) + χ u0 * ψ (v0 i + t * dv i))
          (((1 - χ u0) + χ u0 * η (v0 i)) * dv i) (0 : ℝ) := by
        have h1 := hlin.const_mul (1 - χ u0)
        have h2 := ((by simpa using hψ_deriv (v0 i + 0 * dv i) : HasDerivAt ψ (η (v0 i)) (v0 i + 0 * dv i)).comp (0 : ℝ) hlin).const_mul (χ u0)
        exact (h1.add h2).congr_deriv (by ring)
      have heq0 : ((1 - χ u0) + χ u0 * η (v0 i)) * dv i = 0 := hcalc.unique hproj
      have hpos : 0 < (1 - χ u0) + χ u0 * η (v0 i) := by
        nlinarith [(hχ_bnd u0).1, (hχ_bnd u0).2, (hη_bnd (v0 i)).1, hlam0]
      exact (mul_eq_zero.mp heq0).resolve_left hpos.ne'
    have hd0 : d = 0 := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod d, show euc4ToEuc2Prod d = 0 from Prod.ext hd1 hd2]
      exact map_zero euc2ProdToEuc4CLM
    exact sub_eq_zero.mp hd0
  -- Pull back `G.grope.stage` by `Ψ`!
  let S := G.grope.stage
  let Ψ_h : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨g_v p.1.1 p.2.1, mem_closedBall_zero_iff.mpr ((hgv_norm_le p.1.1 p.2.1).trans (mem_closedBall_zero_iff.mp p.2.2))⟩)
  have hΨ_handle (p : StandardHandle) : Ψ (handleToEuc4 p) = handleToEuc4 (Ψ_h p) := by
    simp [Ψ, Ψ_h, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hΨ_h_cont : Continuous Ψ_h := by
    have h2 : Continuous (fun p : StandardHandle => g_v p.1.1 p.2.1) := by
      have h := (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).comp (hΨ_cd.continuous.comp isEmbedding_handleToEuc4.continuous)
      convert h using 1; funext p; simp [Ψ, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact continuous_fst.prodMk (h2.subtype_mk _)
  have hΨ_h_inj : Function.Injective Ψ_h := fun p₁ p₂ h =>
    isEmbedding_handleToEuc4.injective (hΨ_inj (by rw [hΨ_handle, hΨ_handle, h]))
  have hΨ_h_pb : ∀ {p : StandardHandle}, p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos →
      Ψ_h p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun hp j => hp j
  let attMap : attachingRegion → attachingRegion := fun q => ⟨Ψ_h q.1, q.2⟩
  have hatt_emb : Topology.IsEmbedding attMap := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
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
    change G.b.map (attMap q) ∈ U_att; rw [← S.agrees_b (attMap q)]
    refine (hratt_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (q.1.1.1, 0), ⟨⟨q.1.1.1, q.2⟩, trivial, rfl⟩, ?_⟩)).2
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
  have hbaseM'_bij : ∀ x ∈ baseDom', Function.Bijective (fderiv ℝ (chartAt Euc4 (baseM' x) ∘ baseM') x) := fun x hx => by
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
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
      have htp_cpt : IsCompact torusPunctured2D :=
        (isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
           (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
      have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
        unfold torusThickMap
        exact contDiff_euc2ProdToEuc4.continuous.comp
          (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd)))).smul
              (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
           ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd)))).smul
              (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
      exact isCompact_iUnion fun j => ((htp_cpt.prod isCompact_univ).image hcont).image_of_continuousOn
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
      exact ⟨handleToEuc4 p, ⟨p, by rw [hqp] at hq; exact hq, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨⟨handleToEuc4 p, ⟨p, punctureSeam_subset_puncturedDiscBase S.genus_pos j hp, rfl⟩, rfl⟩, ?_⟩
      change S.baseMap (Ψ (handleToEuc4 p)) ∈ _; rw [hΨ_handle p, hΨ_seam j p hp]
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
      exact mem_ball_zero_iff.mpr (lt_of_le_of_lt (hgv_norm_le p.1.1 p.2.1) (mem_ball_zero_iff.mp hp2))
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
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      exact hbase_sub_dom' ⟨p, fun j => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter S.genus_pos j hlt.le; dsimp [p] at this; linarith, rfl⟩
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
          rw [S.base_inter_torus j] at hmem; rcases hmem with ⟨_, ⟨r, hr, rfl⟩, hEq2⟩
          have hrq := isEmbedding_handleToEuc4.injective
            (S.injOn_base ⟨r, punctureSeam_subset_puncturedDiscBase S.genus_pos j hr, rfl⟩ ⟨q, hq_pb, rfl⟩ hEq2)
          have hlt := punctureBall_norm_lt_quarter S.genus_pos j hr.le
          have hq_ge' : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc2)‖ := hq_ge; rw [hrq] at hlt; linarith
        · left; refine ⟨hint'_sub_int (Or.inr hSeam), ?_⟩
          rintro ⟨_, ⟨q, ⟨hq_pb, hq_ge⟩, rfl⟩, hEq⟩
          rcases mem_iUnion.mp hSeam with ⟨j, _, ⟨p, ⟨hps, _⟩, rfl⟩, hEq2⟩
          change S.baseMap (Ψ (handleToEuc4 p)) = _ at hEq2; rw [hΨ_handle p, hΨ_seam j p hps] at hEq2
          have hqp := isEmbedding_handleToEuc4.injective
            (S.injOn_base ⟨q, hq_pb, rfl⟩ ⟨p, punctureSeam_subset_puncturedDiscBase S.genus_pos j hps, rfl⟩ (hEq.trans hEq2.symm))
          have hlt := punctureBall_norm_lt_quarter S.genus_pos j hps.le
          have hq_ge' : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc2)‖ := hq_ge; rw [← hqp] at hlt; linarith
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
          left; left; refine ⟨handleToEuc4 p, ⟨p, ⟨⟨mem_ball_zero_iff.mpr h2, mem_ball_zero_iff.mpr h3⟩, fun j => ?_⟩, rfl⟩,
            by dsimp only [p, handleToEuc4]; rw [euc2ProdToEuc4_euc4ToEuc2Prod z]⟩
          by_contra hle; push Not at hle; have := punctureBall_norm_lt_quarter S.genus_pos j hle; dsimp [p] at this; linarith
    rw [hEq_int]
    exact (S.toThickened.isOpen_intSet.sdiff hKout_cl).union
      (isOpen_image_of_contMDiffOn_bijective_fderiv hbaseDom'_o hbaseM'_cd hbaseM'_bij hUout4_o hUout4_sub)
  have hcore_eq' : S.toThickened.coreSurface =
      baseM' '' (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩ {p : StandardHandle | (p.2 : Euc2) = 0})) ∪
      ⋃ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorusCore := by
    rw [S.coreSurface_eq]; congr 1; ext y; simp only [mem_image, mem_inter_iff, mem_ofPred_eq]; constructor
    · rintro ⟨_, ⟨p, ⟨hp, hp0⟩, rfl⟩, rfl⟩
      refine ⟨handleToEuc4 p, ⟨p, ⟨hp, hp0⟩, rfl⟩, ?_⟩
      change S.baseMap (Ψ (handleToEuc4 p)) = _; rw [hΨ_handle p]
      congr 1; exact congrArg handleToEuc4 (Prod.ext rfl (Subtype.ext (by simp [Ψ_h, hp0, hgv_zero])))
    · rintro ⟨_, ⟨p, ⟨hp, hp0⟩, rfl⟩, rfl⟩
      refine ⟨handleToEuc4 p, ⟨p, ⟨hp, hp0⟩, rfl⟩, ?_⟩
      change _ = S.baseMap (Ψ (handleToEuc4 p)); rw [hΨ_handle p]
      congr 1; exact congrArg handleToEuc4 (Prod.ext rfl (Subtype.ext (by simp [Ψ_h, hp0, hgv_zero])))
  let T' : ThickenedSurface4D b' :=
    { genus := S.toThickened.genus, thickening := thick', isCompact_thickening := hthick'_cpt
      disjoint_K := S.toThickened.disjoint_K.mono_left hthick'_sub
      bdry_subset := by
        rintro _ ⟨q, rfl⟩; left
        refine ⟨handleToEuc4 q.1, ⟨q.1, fun j => ?_, rfl⟩, ?_⟩
        · by_contra hlt; push Not at hlt
          have h1 := punctureBall_norm_lt_quarter S.genus_pos j hlt.le
          rw [mem_sphere_zero_iff_norm.mp q.2] at h1; linarith
        · change S.baseMap (Ψ (handleToEuc4 q.1)) = G.b.map (attMap q); rw [hΨ_handle q.1, S.agrees_b (attMap q)]
      intSet := intSet', isOpen_intSet := hint'_open
      intSet_subset := by
        rintro y ((⟨_, ⟨p, ⟨⟨_, _⟩, hpj⟩, rfl⟩, rfl⟩ | hT) | hSeam)
        · exact Or.inl ⟨handleToEuc4 p, ⟨p, fun j => (hpj j).le, rfl⟩, rfl⟩
        · right; rcases mem_iUnion.mp hT with ⟨j, z, ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩, rfl⟩
          exact mem_iUnion.mpr ⟨j, _, ⟨(a, b), ⟨show (1 / 16 : ℝ) ≤ ‖a.1.1 - torusBaseE0‖ ^ 2 + ‖a.2.1 - torusBaseE0‖ ^ 2 from le_of_lt ha, trivial⟩, rfl⟩, rfl⟩
        · left; rcases mem_iUnion.mp hSeam with ⟨j, _, ⟨p, ⟨hps, _⟩, rfl⟩, rfl⟩
          exact ⟨handleToEuc4 p, ⟨p, punctureSeam_subset_puncturedDiscBase S.genus_pos j hps, rfl⟩, rfl⟩
      coreSurface := S.toThickened.coreSurface, isCompact_coreSurface := S.toThickened.isCompact_coreSurface
      coreSurface_subset := by
        rw [hcore_eq']; refine union_subset_union (image_mono (image_mono inter_subset_left))
          (iUnion_mono fun j => image_mono (by
            rintro _ ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩))
      isSmooth2DTrace_core := S.toThickened.isSmooth2DTrace_core
      core_bdry_subset := by
        rintro _ ⟨z, -, rfl⟩
        have hq : attMap ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩ =
            ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩ :=
          Subtype.ext (Prod.ext rfl (Subtype.ext (hgv_zero _)))
        change G.b.map (attMap _) ∈ S.toThickened.coreSurface; rw [hq]; exact S.toThickened.core_bdry_subset ⟨z, trivial, rfl⟩
      basisA := S.toThickened.basisA, basisB := S.toThickened.basisB
      basisA_subset := fun j => (S.basisA_subset_bdry j).trans (sdiff_subset.trans
        ((subset_iUnion (fun i => S.torusMap i '' modelPuncturedTorus4D) j).trans subset_union_right))
      basisB_subset := fun j => (S.basisB_subset_bdry j).trans (sdiff_subset.trans
        ((subset_iUnion (fun i => S.torusMap i '' modelPuncturedTorus4D) j).trans subset_union_right))
      basis_pairwiseDisjoint := S.toThickened.basis_pairwiseDisjoint }
  let S' : SmoothModelSurfaceStage4D b' :=
    { toThickened := T', genus_pos := S.genus_pos
      baseMap := baseM', baseOpenDom := baseDom', isOpen_baseOpenDom := hbaseDom'_o
      contMDiffOn_baseMap := hbaseM'_cd, bij_fderiv_baseMap := hbaseM'_bij
      base_subset_dom := hbase_sub_dom', injOn_base := hinj_base'
      agrees_b := fun q => by change S.baseMap (Ψ (handleToEuc4 q.1)) = G.b.map (attMap q); rw [hΨ_handle, S.agrees_b (attMap q)]
      torusMap := S.torusMap, torusOpenDom := S.torusOpenDom, isOpen_torusOpenDom := S.isOpen_torusOpenDom
      contMDiffOn_torusMap := S.contMDiffOn_torusMap, bij_fderiv_torusMap := S.bij_fderiv_torusMap
      torus_subset_dom := S.torus_subset_dom, injOn_torus := S.injOn_torus, torus_pw_disjoint := S.torus_pw_disjoint
      seamParam := S.seamParam
      seam_glue := fun j p => by
        have hp_seam : punctureSeamMap S.toThickened.genus S.genus_pos j p ∈ punctureSeam S.toThickened.genus j := by
          change ‖(punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus • (p.1.1 : Euc2)) -
            punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos S.genus_pos),
            mem_sphere_zero_iff_norm.mp p.2, mul_one]
        change S.baseMap (Ψ (handleToEuc4 _)) = _; rw [hΨ_handle, hΨ_seam j _ hp_seam, S.seam_glue j p]
      base_inter_torus := hbase_inter_torus', thickening_eq := rfl, intSet_eq := rfl, coreSurface_eq := hcore_eq'
      basisA_subset_bdry := fun j => (S.basisA_subset_bdry j).trans (sdiff_subset_sdiff Subset.rfl hint'_sub_int)
      basisB_subset_bdry := fun j => (S.basisB_subset_bdry j).trans (sdiff_subset_sdiff Subset.rfl hint'_sub_int)
      basisA_eq := S.basisA_eq, basisB_eq := S.basisB_eq }
  let grope' : SmoothModelGrope4D b' 2 :=
    { stage := S', childA := G.grope.childA, childB := G.grope.childB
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
    { b := b', grope := grope', collar := hcollar'
      leaf_pw := fun ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ hne => by cases i₁ <;> cases i₂ <;> exact G.leaf_pw hne
      leaf_open_body := fun ⟨j, i⟩ => by
        cases i with
        | inl a => exact (G.leaf_open_body ⟨j, Sum.inl a⟩).mono_right hbody'_sub
        | inr b => exact (G.leaf_open_body ⟨j, Sum.inr b⟩).mono_right hbody'_sub
      leaf_transverse := fun ⟨j, i⟩ => by
        cases i with
        | inl a => exact G.leaf_transverse ⟨j, Sum.inl a⟩
        | inr b => exact G.leaf_transverse ⟨j, Sum.inr b⟩
      leaf_fin := fun ⟨j, i⟩ => by
        cases i with
        | inl a => exact G.leaf_fin ⟨j, Sum.inl a⟩
        | inr b => exact G.leaf_fin ⟨j, Sum.inr b⟩
      leaf_no_triple := fun ⟨j, i⟩ => by
        cases i with
        | inl a => exact G.leaf_no_triple ⟨j, Sum.inl a⟩
        | inr b => exact G.leaf_no_triple ⟨j, Sum.inr b⟩
      leaf_balanced := fun ⟨j, i⟩ => by
        cases i with
        | inl a => exact G.leaf_balanced ⟨j, Sum.inl a⟩
        | inr b => exact G.leaf_balanced ⟨j, Sum.inr b⟩
      obs_clear := G.obs_clear.mono_left (union_subset_union hbody'_sub Subset.rfl) }
  refine ⟨G', hb'_sub_Uatt, hbody'_sub, rfl, rfl, union_subset_union hbody'_sub Subset.rfl, ?_,
    fun ⟨j, i⟩ => ⟨⟨j, i⟩, by cases i <;> rfl⟩⟩
  rintro y ⟨hy, hnb'⟩
  refine ⟨(union_subset_union hbody'_sub Subset.rfl) hy, fun hbg => ?_⟩
  rcases hy with ((hySt | hyCA) | hyCB) | hyCaps
  · rcases hySt with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyTor
    · by_cases hp1 : ‖(p.1 : Euc2)‖ = 1
      · let qp : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact hnb' ⟨qp, by
          change G.b.map (attMap qp) = S.baseMap (Ψ (handleToEuc4 p))
          rw [hΨ_handle p]
          exact (S.agrees_b (attMap qp)).symm⟩
      · rcases hbg with ⟨q, hq⟩; rw [← S.agrees_b q] at hq
        have hq_pb : q.1 ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j => by
          by_contra hlt; push Not at hlt
          have h1 := punctureBall_norm_lt_quarter S.genus_pos j hlt.le
          rw [mem_sphere_zero_iff_norm.mp q.2] at h1; linarith
        change S.baseMap (handleToEuc4 q.1) = S.baseMap (Ψ (handleToEuc4 p)) at hq; rw [hΨ_handle p] at hq
        have hEq := isEmbedding_handleToEuc4.injective (S.injOn_base ⟨q.1, hq_pb, rfl⟩ ⟨Ψ_h p, hΨ_h_pb hp, rfl⟩ hq)
        have hn1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        have hEq1 : (q.1.1 : Euc2) = (p.1 : Euc2) := by
          simpa [Ψ_h] using congrArg (fun x : StandardHandle => (x.1 : Euc2)) hEq
        exact hp1 (hEq1 ▸ hn1)
    · rcases mem_iUnion.mp hyTor with ⟨j, hj⟩; exact Set.disjoint_left.mp (S.torus_disjoint_bdry j) hj hbg
  · rcases mem_iUnion.mp hyCA with ⟨j, hj⟩
    have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (G.grope.childA j) ∩ S.toThickened.thickening :=
      ⟨hj, S.toThickened.bdry_subset hbg⟩
    rw [G.grope.childA_inter_stage j] at hmem
    exact Set.disjoint_left.mp (S.torus_disjoint_bdry j) (S.basisA_subset_bdry j hmem).1 hbg
  · rcases mem_iUnion.mp hyCB with ⟨j, hj⟩
    have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (G.grope.childB j) ∩ S.toThickened.thickening :=
      ⟨hj, S.toThickened.bdry_subset hbg⟩
    rw [G.grope.childB_inter_stage j] at hmem
    exact Set.disjoint_left.mp (S.torus_disjoint_bdry j) (S.basisB_subset_bdry j hmem).1 hbg
  · exact Set.disjoint_left.mp (p1bStep3_p181_height2_capsCarrier_disj_bdy G.grope) hyCaps hbg

end ShrinkBdyNormal

/-! ## Stage-6 Outlet Circle Disjointness -/

section OutletDisjointness

/-- Every Stage-6 outlet circle of `t` inside `dec.h₂ i₁ i₂d` lies in `(dec.h₂ i₁ i₂d).support`
and is 100% disjoint from `r₂ ∪ r₃(i₁, i₂) ∪ r₃(i₁, i₂d) ∪ r₄ ∪ r₅ ∪ sibling h₃/h₄/h₅`. -/
lemma p1bStep3_uniDual_03C2A_stage6_outletCircle_disj_other
    {T : Tower} (hadm : T.Admissible) (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (t : P1BStep3P181H2TermIdx dec i₁ (p1bStep3_dualStage2Outlet dec i₂)) :
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    let g := (dec.r₆ i₁ i₂d t.1 t.2.1 t.2.2.1).outletCircle t.2.2.2
    g.support ⊆ (dec.h₂ i₁ i₂d).support ∧
    Disjoint g.support
      ((dec.r₂ i₁).surface.image ∪ (dec.r₃ i₁ i₂).surface.image ∪
        ((dec.r₃ i₁ i₂d).surface.image ∪
         (dec.r₄ i₁ i₂d t.1).surface.image ∪
         (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ∪
         (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂d i₃'.1).support) ∪
         (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂d t.1 i₄'.1).support) ∪
         (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1}, (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).support))) := by
  intro i₂d g
  have hi₂_ne : i₂d ≠ i₂ := p1bStep3_dualStage2Outlet_ne dec i₂
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hadm
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂d) (dec.h₃ i₁ i₂d)).Admissible := dec.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂d t.1) (dec.h₄ i₁ i₂d t.1)).Admissible := dec.eq₄ i₁ i₂d t.1 ▸ ha₃.sub t.1
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂d t.1 t.2.1) (dec.h₅ i₁ i₂d t.1 t.2.1)).Admissible :=
    dec.eq₅ i₁ i₂d t.1 t.2.1 ▸ ha₄.sub t.2.1
  have hchild_int : ∀ {m : StageType} {r_p : TowerStage m} {h_p : r_p.Outlet → Tower},
      (Tower.attach r_p h_p).Admissible → ∀ o : r_p.Outlet,
        (h_p o).interiorSupport ⊆ (Tower.attach r_p h_p).interiorSupport := fun {m r_p h_p} ha o x hx =>
    ⟨Tower.child_subset h_p o hx.1, fun hb =>
      hx.2 ((ha.contact o) ▸ ⟨subset_union_left (r_p.surface.attachingBoundary_subset_image hb), hx.1⟩)⟩
  have hg_int6 : g.support ⊆ (dec.h₅ i₁ i₂d t.1 t.2.1 t.2.2.1).interiorSupport := by
    rw [dec.eq₆ i₁ i₂d t.1 t.2.1 t.2.2.1]
    intro x hx
    have hsi := (dec.r₆ i₁ i₂d t.1 t.2.1 t.2.2.1).surface.outgoingBoundary_subset_interior t.2.2.2.1 hx
    exact ⟨Tower.stage _ (subset_union_left hsi.1), hsi.2⟩
  have hg_int5 : g.support ⊆ (dec.h₄ i₁ i₂d t.1 t.2.1).interiorSupport :=
    hg_int6.trans (by rw [dec.eq₅ i₁ i₂d t.1 t.2.1]; exact hchild_int ha₅ t.2.2.1)
  have hg_int4 : g.support ⊆ (dec.h₃ i₁ i₂d t.1).interiorSupport :=
    hg_int5.trans (by rw [dec.eq₄ i₁ i₂d t.1]; exact hchild_int ha₄ t.2.1)
  have hg_int3 : g.support ⊆ (dec.h₂ i₁ i₂d).interiorSupport :=
    hg_int4.trans (by rw [dec.eq₃ i₁ i₂d]; exact hchild_int ha₃ t.1)
  refine ⟨hg_int3.trans (Tower.nostrict _), ?_⟩
  refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
  · exact (ha₂.interior_disjoint i₂d).mono hg_int3 (dec.r₂ i₁).body
  · exact (ha₂.sibling_interior_disjoint hi₂_ne).mono hg_int3
      ((dec.r₃ i₁ i₂).body.trans (dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂)))
  · refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_) ?_) ?_
    · exact (ha₃.interior_disjoint t.1).mono hg_int4 (dec.r₃ i₁ i₂d).body
    · exact (ha₄.interior_disjoint t.2.1).mono hg_int5 (dec.r₄ i₁ i₂d t.1).body
    · exact (ha₅.interior_disjoint t.2.2.1).mono hg_int6 (dec.r₅ i₁ i₂d t.1 t.2.1).body
    · exact disjoint_iUnion_right.mpr fun ⟨i₃', hne⟩ => (ha₃.sibling_interior_disjoint hne.symm).mono_left hg_int4
    · exact disjoint_iUnion_right.mpr fun ⟨i₄', hne⟩ => (ha₄.sibling_interior_disjoint hne.symm).mono_left hg_int5
    · exact disjoint_iUnion_right.mpr fun ⟨i₅', hne⟩ => (ha₅.sibling_interior_disjoint hne.symm).mono_left hg_int6

end OutletDisjointness

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDual_03C2A_grope2_shrinkBdyNormal
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_03C2A_stage6_outletCircle_disj_other
