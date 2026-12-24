import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04A3_CollarPullbackAndHit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` — Module S2B_04A4: Open Collar Pullback & Core-Slice Lemmas
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04A4_PullbackAndHit4D`)

Provides:
1. **`s2b_collar_pullback_into_open`**:
   For any `S2BCollarTransition G V_inj C isB`, pulls back `s2bCollarOutPt isB θ w_in δ_v`
   (`0 < δ_v < δ_col`) strictly into `{r_lo < ‖u‖ < 1}` of `C`, within `δ_w` of `(θ, w_in)`.
2. **Core-slice and far-set separation helpers** (`s2bShellCoreSlice`, `s2bHitWMap`,
   `s2b_hasFDerivAt_hitWMap`, `s2b_unit_eq_rot_arcsin`, `s2b_pinch_away_min`,
   `s2b_rotAngle2D_dist_zero`, `s2b_contDiffAt_torusChordMap_zero`, `s2b_shellPinched_far_sep`)
   consumed by `S2B_04A5_CollarHitAndTransv4D`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1: Open Collar Pullback (`s2b_collar_pullback_into_open`) -/

section CollarPullbackS2B

omit [SecondCountableTopology M] in
/-- Pulls back the outward collar `s2bCollarOutPt isB θ w_in δ_v` (`0 < δ_v < δ_col`) strictly into
the open collar `{r_lo < ‖u‖ < 1}` of `C`, within `δ_w` of `(θ, w_in)`. -/
theorem s2b_collar_pullback_into_open
    {G : Euc4 → M} {V_inj : Set Euc4}
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C isB)
    {r_lo δ_w : ℝ} (hrlo0 : 0 < r_lo) (hrlo1 : r_lo < 1) (hδw0 : 0 < δ_w) :
    ∃ δ_col : ℝ, 0 < δ_col ∧ δ_col < 1 / 2 ∧
      ∀ {θ w_in : Euc 2} {δ_v : ℝ}, ‖θ‖ = 1 → ‖w_in‖ ≤ 1 → 0 < δ_v → δ_v < δ_col →
        let y := s2bCollarOutPt isB θ w_in δ_v
        y ∈ tr.V_col ∧
        r_lo < ‖euc4FstCLM (tr.H_inv y)‖ ∧
        ‖euc4FstCLM (tr.H_inv y)‖ < 1 ∧
        ‖euc4FstCLM (tr.H_inv y) - θ‖ < δ_w ∧
        ‖euc4SndCLM (tr.H_inv y) - w_in‖ < δ_w := by
  let K_att : Set (Euc 2 × Euc 2) := Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hKatt_cpt : IsCompact K_att :=
    (isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)
  let K0 : Set ((Euc 2 × Euc 2) × ℝ) := K_att ×ˢ ({(0 : ℝ)} : Set ℝ)
  have hK0_cpt : IsCompact K0 := hKatt_cpt.prod isCompact_singleton
  let outMap : (Euc 2 × Euc 2) × ℝ → Euc4 := fun q => s2bCollarOutPt isB q.1.1 q.1.2 q.2
  let U_Φ : Set ((Euc 2 × Euc 2) × ℝ) := outMap ⁻¹' tr.V_col
  have hUΦ_open : IsOpen U_Φ := tr.hV_open.preimage (s2b_contDiff_collarOutPt isB).continuous
  let Φ : (Euc 2 × Euc 2) × ℝ → Euc4 := fun q => tr.H_inv (outMap q)
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U_Φ :=
    tr.hHinv_cd.comp (s2b_contDiff_collarOutPt isB).contDiffOn fun _ hq => hq
  let ρ : (Euc 2 × Euc 2) × ℝ → ℝ := fun q => ‖euc4FstCLM (Φ q)‖ ^ 2 - 1
  have hρ_cd : ContDiffOn ℝ ∞ ρ U_Φ :=
    ((s2b_contDiff_norm_sq_euc2'.comp_contDiffOn (euc4FstCLM.contDiff.comp_contDiffOn hΦ_cd)).sub contDiffOn_const)
  have hK0_val : ∀ q ∈ K0, q ∈ U_Φ ∧ Φ q = euc2ProdToEuc4 q.1 := fun ⟨⟨θ, w_in⟩, δ⟩ hq => by
    have hθ : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.mp hq.1.1
    have hw : ‖w_in‖ ≤ 1 := mem_closedBall_zero_iff.mp hq.1.2
    have hδ : δ = 0 := hq.2
    subst hδ
    let p_att : attachingRegion := ⟨(⟨θ, mem_closedBall_zero_iff.mpr hθ.le⟩,
      ⟨w_in, mem_closedBall_zero_iff.mpr hw⟩), mem_sphere_zero_iff_norm.mpr hθ⟩
    have hout : outMap ((θ, w_in), 0) = if isB then torusBasisBMap p_att else torusBasisAMap p_att :=
      s2bCollarOutPt_zero isB p_att
    have hmem : outMap ((θ, w_in), 0) ∈ tr.V_col := hout ▸ tr.hBdy_sub p_att
    refine ⟨hmem, ?_⟩
    have hz_att : euc2ProdToEuc4 (θ, w_in) ∈ s2bAttachingCompact := by
      refine ⟨?_, ?_⟩
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hθ
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hw
    have hHz : tr.H (euc2ProdToEuc4 (θ, w_in)) = outMap ((θ, w_in), 0) := by
      rw [hout]; exact tr.hH_att p_att
    change tr.H_inv (outMap ((θ, w_in), 0)) = euc2ProdToEuc4 (θ, w_in)
    rw [← hHz, tr.hH_left _ (tr.hAtt_sub hz_att)]
  let e_dir : (Euc 2 × Euc 2) × ℝ := ((0, 0), 1)
  let dρ : (Euc 2 × Euc 2) × ℝ → ℝ := fun q => fderiv ℝ ρ q e_dir
  have hdρ_cont : ContinuousOn dρ U_Φ :=
    (ContinuousLinearMap.apply ℝ ℝ e_dir).continuous.comp_continuousOn
      (hρ_cd.continuousOn_fderiv_of_isOpen hUΦ_open (by simp))
  have hdρ_neg : ∀ q ∈ K0, dρ q < 0 := fun ⟨⟨θ, w_in⟩, δ⟩ hq => by
    have hθ : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.mp hq.1.1
    have hw : ‖w_in‖ ≤ 1 := mem_closedBall_zero_iff.mp hq.1.2
    have hδ : δ = 0 := hq.2
    subst hδ
    obtain ⟨hqU, hΦ0⟩ := hK0_val ((θ, w_in), 0) hq
    let z_att : Euc4 := euc2ProdToEuc4 (θ, w_in)
    have hz_att : z_att ∈ s2bAttachingCompact := by
      refine ⟨?_, ?_⟩
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hθ
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hw
    let ι : ℝ → (Euc 2 × Euc 2) × ℝ := fun t => ((θ, w_in), t)
    have hιd : HasDerivAt ι e_dir 0 := (hasDerivAt_const (0 : ℝ) (θ, w_in)).prodMk (hasDerivAt_id (0 : ℝ))
    let α : ℝ → Euc4 := Φ ∘ ι
    have hα0 : α 0 = z_att := hΦ0
    have hΦ_diff : DifferentiableAt ℝ Φ ((θ, w_in), 0) :=
      (hΦ_cd.contDiffAt (hUΦ_open.mem_nhds hqU)).differentiableAt (by simp)
    let v : Euc4 := fderiv ℝ Φ ((θ, w_in), 0) e_dir
    have hαd : HasDerivAt α v 0 := hΦ_diff.hasFDerivAt.comp_hasDerivAt 0 hιd
    let φ_rad : Euc4 → ℝ := fun x => ‖torusThickInvV (tr.H x)‖ ^ 2 - 1
    have hφ_cd : ContDiffOn ℝ ∞ φ_rad tr.W_col :=
      (s2b_contDiff_norm_sq_euc2'.comp_contDiffOn
        (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp
          tr.hH_cd fun _ hx => tr.hV_sub_dom (tr.hH_mapsTo hx))).sub contDiffOn_const
    have hφ_at : HasFDerivAt φ_rad (fderiv ℝ φ_rad z_att) (α 0) := by
      rw [hα0]
      exact ((hφ_cd.contDiffAt (tr.hW_open.mem_nhds (tr.hAtt_sub hz_att))).differentiableAt (by simp)).hasFDerivAt
    have hcomp1 : HasDerivAt (φ_rad ∘ α) (fderiv ℝ φ_rad z_att v) 0 := hφ_at.comp_hasDerivAt 0 hαd
    have hcomp2 : (φ_rad ∘ α) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => (1 + t) ^ 2 - 1 := by
      have hι_mem : ∀ᶠ t in 𝓝 (0 : ℝ), ι t ∈ U_Φ := hιd.continuousAt.eventually (hUΦ_open.mem_nhds hqU)
      filter_upwards [hι_mem, isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) by norm_num)] with t htU ht
      change ‖torusThickInvV (tr.H (tr.H_inv (outMap (ι t))))‖ ^ 2 - 1 = (1 + t) ^ 2 - 1
      rw [tr.hH_right _ htU]
      have h1t_nn : 0 ≤ 1 + t := by linarith [ht.1]
      have h1t_lt2 : 1 + t < 2 := by linarith [ht.2]
      have hvn : ‖torusThickInvV (outMap (ι t))‖ = 1 + t := by
        cases isB
        · dsimp only [outMap, ι, s2bCollarOutPt]; simp only [Bool.false_eq_true, ↓reduceIte]
          set u_v : Euc 2 := (1 + t) • rotAngle2D ((1 / 8 : ℝ) * w_in 1) torusBaseE0
          have hun : ‖u_v‖ = 1 + t := by
            rw [norm_smul, Real.norm_of_nonneg h1t_nn, norm_rotAngle2D, norm_torusBaseE0, mul_one]
          obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open
            (θ := θ) (φ := rotAngle2D ((1 / 8 : ℝ) * w_in 0) torusAntiE0) (v := u_v) hθ
            (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_v (0 : Fin 2)).trans_eq hun).trans_lt h1t_lt2)
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_v (1 : Fin 2)).trans_eq hun).trans_lt h1t_lt2)
          rw [k3, hun]
        · dsimp only [outMap, ι, s2bCollarOutPt]; simp only [↓reduceIte]
          set u_v : Euc 2 := (1 + t) • rotAngle2D ((1 / 8 : ℝ) * w_in 1) torusAntiE0
          have hun : ‖u_v‖ = 1 + t := by
            rw [norm_smul, Real.norm_of_nonneg h1t_nn, norm_rotAngle2D, norm_torusAntiE0, mul_one]
          obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open
            (θ := rotAngle2D ((1 / 8 : ℝ) * w_in 0) torusAntiE0) (φ := θ) (v := u_v)
            (by rw [norm_rotAngle2D, norm_torusAntiE0]) hθ
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_v (0 : Fin 2)).trans_eq hun).trans_lt h1t_lt2)
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_v (1 : Fin 2)).trans_eq hun).trans_lt h1t_lt2)
          rw [k3, hun]
      rw [hvn]
    have hderiv_val : fderiv ℝ φ_rad z_att v = 2 := by
      have hd2 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 - 1) 2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).pow 2 |>.sub_const (1 : ℝ)
      exact hcomp1.unique (hd2.congr_of_eventuallyEq hcomp2)
    have hfz : euc4FstCLM z_att = θ := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    let c : ℝ := ⟪θ, euc4FstCLM v⟫
    have hker : ⟪euc4FstCLM z_att, euc4FstCLM (v - c • euc2ProdToEuc4 (euc4FstCLM z_att, 0))⟫ = 0 := by
      have hf2 : euc4FstCLM (euc2ProdToEuc4 (θ, 0)) = θ := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [map_sub, map_smul, hfz, hf2, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hθ]
      dsimp only [c]; ring
    have h0 := tr.hKer_vanish z_att hz_att _ hker
    rw [map_sub, map_smul, smul_eq_mul] at h0
    have hrad_neg := tr.hRad_neg z_att hz_att
    have hc_neg : c < 0 := by
      have hmul : c * fderiv ℝ φ_rad z_att (euc2ProdToEuc4 (euc4FstCLM z_att, 0)) = 2 := by
        dsimp only [φ_rad] at hderiv_val ⊢; linarith
      nlinarith
    have hρ_d1 : HasDerivAt (ρ ∘ ι) (dρ ((θ, w_in), 0)) 0 :=
      ((hρ_cd.contDiffAt (hUΦ_open.mem_nhds hqU)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hιd
    have hρ_d2 : HasDerivAt (ρ ∘ ι) (2 * c) 0 := by
      have hfst_d : HasDerivAt (fun t => euc4FstCLM (α t)) (euc4FstCLM v) 0 :=
        euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hαd
      have hEq : (ρ ∘ ι) = fun t => @inner ℝ (Euc 2) _ (euc4FstCLM (α t)) (euc4FstCLM (α t)) - 1 := by
        funext t; dsimp only [ρ, α, Function.comp_apply]; rw [real_inner_self_eq_norm_sq]
      rw [hEq]
      have hin := (hfst_d.inner ℝ hfst_d).sub_const (1 : ℝ)
      rw [hα0, hfz] at hin
      have hval : ⟪θ, euc4FstCLM v⟫ + ⟪euc4FstCLM v, θ⟫ = 2 * c := by
        rw [real_inner_comm θ (euc4FstCLM v)]; dsimp only [c]; ring
      rw [hval] at hin
      exact hin
    have heq := hρ_d1.unique hρ_d2
    linarith
  let U_good : Set ((Euc 2 × Euc 2) × ℝ) :=
    U_Φ ∩ {q | dρ q < 0} ∩ {q | r_lo < ‖euc4FstCLM (Φ q)‖} ∩
      {q | ‖euc4FstCLM (Φ q) - q.1.1‖ < δ_w} ∩ {q | ‖euc4SndCLM (Φ q) - q.1.2‖ < δ_w}
  have hUgood_open : IsOpen U_good := by
    have h1 : IsOpen (U_Φ ∩ {q | dρ q < 0}) := hdρ_cont.isOpen_inter_preimage hUΦ_open isOpen_Iio
    have h2 : IsOpen (U_Φ ∩ {q | r_lo < ‖euc4FstCLM (Φ q)‖}) :=
      (euc4FstCLM.continuous.norm.comp_continuousOn hΦ_cd.continuousOn).isOpen_inter_preimage hUΦ_open isOpen_Ioi
    have h3 : IsOpen (U_Φ ∩ {q | ‖euc4FstCLM (Φ q) - q.1.1‖ < δ_w}) :=
      (((euc4FstCLM.continuous.comp_continuousOn hΦ_cd.continuousOn).sub
        (continuous_fst.comp continuous_fst).continuousOn).norm).isOpen_inter_preimage hUΦ_open isOpen_Iio
    have h4 : IsOpen (U_Φ ∩ {q | ‖euc4SndCLM (Φ q) - q.1.2‖ < δ_w}) :=
      (((euc4SndCLM.continuous.comp_continuousOn hΦ_cd.continuousOn).sub
        (continuous_snd.comp continuous_fst).continuousOn).norm).isOpen_inter_preimage hUΦ_open isOpen_Iio
    have hEq : U_good = (U_Φ ∩ {q | dρ q < 0}) ∩ (U_Φ ∩ {q | r_lo < ‖euc4FstCLM (Φ q)‖}) ∩
        (U_Φ ∩ {q | ‖euc4FstCLM (Φ q) - q.1.1‖ < δ_w}) ∩ (U_Φ ∩ {q | ‖euc4SndCLM (Φ q) - q.1.2‖ < δ_w}) := by
      ext q; simp only [U_good, mem_inter_iff]; tauto
    rw [hEq]
    exact ((h1.inter h2).inter h3).inter h4
  have hK0_good : K0 ⊆ U_good := fun q hq => by
    obtain ⟨hqU, hΦ0⟩ := hK0_val q hq
    have hf : euc4FstCLM (Φ q) = q.1.1 := by
      rw [hΦ0]; change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hs : euc4SndCLM (Φ q) = q.1.2 := by
      rw [hΦ0]; change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨⟨⟨⟨hqU, hdρ_neg q hq⟩, ?_⟩, ?_⟩, ?_⟩
    · change r_lo < ‖euc4FstCLM (Φ q)‖; rw [hf, mem_sphere_zero_iff_norm.mp hq.1.1]; exact hrlo1
    · change ‖euc4FstCLM (Φ q) - q.1.1‖ < δ_w; rw [hf, sub_self, norm_zero]; exact hδw0
    · change ‖euc4SndCLM (Φ q) - q.1.2‖ < δ_w; rw [hs, sub_self, norm_zero]; exact hδw0
  obtain ⟨r_g, hrg0, hrg_sub⟩ := hK0_cpt.exists_thickening_subset_open hUgood_open hK0_good
  refine ⟨min r_g (1 / 4), lt_min hrg0 (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun {θ w_in δ_v} hθ hw hδ0 hδlt => ?_⟩
  have hmem_t : ∀ t ∈ Set.Icc (0 : ℝ) δ_v, ((θ, w_in), t) ∈ U_good := fun t ht => by
    refine hrg_sub (Metric.mem_thickening_iff.mpr ⟨((θ, w_in), 0),
      ⟨⟨mem_sphere_zero_iff_norm.mpr hθ, mem_closedBall_zero_iff.mpr hw⟩, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg), Real.dist_eq, sub_zero,
      abs_of_nonneg ht.1]
    exact ht.2.trans_lt (hδlt.trans_le (min_le_left _ _))
  have hgood_δ := hmem_t δ_v ⟨hδ0.le, le_rfl⟩
  let g : ℝ → ℝ := fun t => ρ ((θ, w_in), t)
  have hg_cont : ContinuousOn g (Set.Icc 0 δ_v) :=
    hρ_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht =>
      (hmem_t t ht).1.1.1.1
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) δ_v, HasDerivAt g (dρ ((θ, w_in), t)) t := fun t ht =>
    ((hρ_cd.contDiffAt (hUΦ_open.mem_nhds (hmem_t t ⟨ht.1.le, ht.2.le⟩).1.1.1.1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (θ, w_in)).prodMk (hasDerivAt_id t))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => dρ ((θ, w_in), t)) hδ0 hg_cont hg_deriv
  have hg0 : g 0 = 0 := by
    obtain ⟨_, hΦ0⟩ := hK0_val ((θ, w_in), 0)
      ⟨⟨mem_sphere_zero_iff_norm.mpr hθ, mem_closedBall_zero_iff.mpr hw⟩, rfl⟩
    dsimp only [g, ρ]; rw [hΦ0]
    have hf : euc4FstCLM (euc2ProdToEuc4 (θ, w_in)) = θ := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hf, hθ]; norm_num
  have hdξ_neg : dρ ((θ, w_in), ξ) < 0 := (hmem_t ξ ⟨hξ.1.le, hξ.2.le⟩).1.1.1.2
  have hgδ_neg : g δ_v < 0 := by
    rw [hg0, sub_zero, sub_zero] at hslope
    have hmul := congrArg (· * δ_v) hslope
    rw [div_mul_cancel₀ _ hδ0.ne'] at hmul
    nlinarith
  have hnorm_lt1 : ‖euc4FstCLM (tr.H_inv (s2bCollarOutPt isB θ w_in δ_v))‖ < 1 := by
    dsimp only [g, ρ, Φ, outMap] at hgδ_neg
    nlinarith [norm_nonneg (euc4FstCLM (tr.H_inv (s2bCollarOutPt isB θ w_in δ_v)))]
  exact ⟨hgood_δ.1.1.1.1, hgood_δ.1.1.2, hnorm_lt1, hgood_δ.1.2, hgood_δ.2⟩

end CollarPullbackS2B

/-! ## Section 2: Core-Slice Derivatives, Rotation Bounds & Far-Set Separation -/

section CoreSliceHelpersS2B

/-- 2D core slice of `s2bShellPinched` at `v = 0` (`torusChordMap (x, 0)`), independent of
`(ε_t0, ε_t1, sgn)`. Parameter vector `p : Euc4` encodes `(τ, φ, s, ε_s) = (p 0, p 1, p 2, p 3)`. -/
def s2bShellCoreSlice (isB : Bool) (p : Euc4) (x : Euc 2) : Euc4 :=
  if isB then
    torusThickMap
      (rotAngle2D (p 1) (-(chordS1 (x 0))))
      (rotAngle2D (p 0) torusAntiE0)
      ((1 + p 3) • rotAngle2D (p 2) (-(s2bPinch2D (chordS1 (x 1)))))
  else
    torusThickMap
      (rotAngle2D (p 0) torusAntiE0)
      (rotAngle2D (p 1) (-(chordS1 (x 0))))
      ((1 + p 3) • rotAngle2D (p 2) (s2bPinch2D (chordS1 (x 1))))

lemma s2bShellPinched_on_chord_core (isB : Bool) (p : Euc4) (ε_t0 ε_t1 : ℝ) (sgn : Bool)
    {x : Euc 2} (hx0 : |x 0| < 2) (hx1 : |x 1| < 2) :
    s2bShellPinched isB (p 0) (p 1) (p 2) (p 3) ε_t0 ε_t1 sgn (torusChordMap (euc2ProdToEuc4 (x, 0))) =
      s2bShellCoreSlice isB p x := by
  have hch : torusChordMap (euc2ProdToEuc4 (x, 0)) = torusThickMap (chordS1 (x 0)) (chordS1 (x 1)) 0 := by
    unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hn0 : ‖chordS1 (x 0)‖ = 1 := norm_chordS1 hx0.le
  have hn1 : ‖s2bPinch2D (chordS1 (x 1))‖ = 1 := by rw [norm_s2bPinch2D, norm_chordS1 hx1.le]
  unfold s2bShellPinched
  rw [hch, s2bPinchTorus_on_thick (by simp)]
  cases isB
  · change s2bShellMidA _ _ _ _ _ _ sgn _ = _
    rw [s2bShellMidA_on_thick _ _ _ _ _ _ sgn hn0 hn1 (by simp) (by simp)]
    simp [s2bShellCoreSlice, tgReflY2D]
  · change s2bShellMidB _ _ _ _ _ _ sgn _ = _
    rw [s2bShellMidB_on_thick _ _ _ _ _ _ sgn hn0 hn1 (by simp) (by simp)]
    simp only [s2bShellCoreSlice, ↓reduceIte, map_zero, PiLp.zero_apply, mul_zero, add_zero]
    congr 1
    ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

lemma s2b_contDiff_rotAngle2D_pair :
    ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => rotAngle2D q.1 q.2) := by
  have hEq : (fun q : ℝ × Euc 2 => rotAngle2D q.1 q.2) = fun q =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => Real.cos q.1 * q.2 0 - Real.sin q.1 * q.2 1
        | ⟨1, _⟩ => Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1) := by
    funext q; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  have hc : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => Real.cos q.1) := Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => Real.sin q.1) := Real.contDiff_sin.comp contDiff_fst
  have h0 : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => q.2 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => q.2 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  fin_cases i
  · exact (hc.mul h0).sub (hs.mul h1)
  · exact (hs.mul h0).add (hc.mul h1)

private def s2bShellCoreAlg (isB : Bool) (q : Euc4 × (Euc 2 × Euc 2)) : Euc4 :=
  if isB then
    torusThickMap
      (rotAngle2D (q.1 1) (-q.2.1))
      (rotAngle2D (q.1 0) torusAntiE0)
      ((1 + q.1 3) • rotAngle2D (q.1 2) (-q.2.2))
  else
    torusThickMap
      (rotAngle2D (q.1 0) torusAntiE0)
      (rotAngle2D (q.1 1) (-q.2.1))
      ((1 + q.1 3) • rotAngle2D (q.1 2) q.2.2)

private lemma s2b_contDiff_shellCoreAlg (isB : Bool) :
    ContDiff ℝ ∞ (s2bShellCoreAlg isB) := by
  let D := Euc4 × (Euc 2 × Euc 2)
  have hτ : ContDiff ℝ ∞ (fun q : D => q.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp contDiff_fst
  have hφ : ContDiff ℝ ∞ (fun q : D => q.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun q : D => q.1 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp contDiff_fst
  have hε : ContDiff ℝ ∞ (fun q : D => q.1 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp contDiff_fst
  have hu10 : ContDiff ℝ ∞ (fun q : D => q.2.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hu11 : ContDiff ℝ ∞ (fun q : D => q.2.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hu20 : ContDiff ℝ ∞ (fun q : D => q.2.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hu21 : ContDiff ℝ ∞ (fun q : D => q.2.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have ha0 : ContDiff ℝ ∞ (fun q : D => -Real.cos (q.1 0)) := (Real.contDiff_cos.comp hτ).neg
  have ha1 : ContDiff ℝ ∞ (fun q : D => -Real.sin (q.1 0)) := (Real.contDiff_sin.comp hτ).neg
  have hb0 : ContDiff ℝ ∞ (fun q : D => Real.cos (q.1 1) * (-q.2.1 0) - Real.sin (q.1 1) * (-q.2.1 1)) :=
    ((Real.contDiff_cos.comp hφ).mul hu10.neg).sub ((Real.contDiff_sin.comp hφ).mul hu11.neg)
  have hb1 : ContDiff ℝ ∞ (fun q : D => Real.sin (q.1 1) * (-q.2.1 0) + Real.cos (q.1 1) * (-q.2.1 1)) :=
    ((Real.contDiff_sin.comp hφ).mul hu10.neg).add ((Real.contDiff_cos.comp hφ).mul hu11.neg)
  have hv0 : ContDiff ℝ ∞ (fun q : D => (1 + q.1 3) * (Real.cos (q.1 2) * q.2.2 0 - Real.sin (q.1 2) * q.2.2 1)) :=
    (contDiff_const.add hε).mul (((Real.contDiff_cos.comp hs).mul hu20).sub ((Real.contDiff_sin.comp hs).mul hu21))
  have hv1 : ContDiff ℝ ∞ (fun q : D => (1 + q.1 3) * (Real.sin (q.1 2) * q.2.2 0 + Real.cos (q.1 2) * q.2.2 1)) :=
    (contDiff_const.add hε).mul (((Real.contDiff_sin.comp hs).mul hu20).add ((Real.contDiff_cos.comp hs).mul hu21))
  cases isB
  · have hEq : s2bShellCoreAlg false = fun q : D =>
        (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => (1 + (1 / 4 : ℝ) * ((1 + q.1 3) * (Real.cos (q.1 2) * q.2.2 0 - Real.sin (q.1 2) * q.2.2 1))) * (-Real.cos (q.1 0))
          | ⟨1, _⟩ => (1 + (1 / 4 : ℝ) * ((1 + q.1 3) * (Real.cos (q.1 2) * q.2.2 0 - Real.sin (q.1 2) * q.2.2 1))) * (-Real.sin (q.1 0))
          | ⟨2, _⟩ => (1 + (1 / 4 : ℝ) * ((1 + q.1 3) * (Real.sin (q.1 2) * q.2.2 0 + Real.cos (q.1 2) * q.2.2 1))) * (Real.cos (q.1 1) * (-q.2.1 0) - Real.sin (q.1 1) * (-q.2.1 1))
          | ⟨3, _⟩ => (1 + (1 / 4 : ℝ) * ((1 + q.1 3) * (Real.sin (q.1 2) * q.2.2 0 + Real.cos (q.1 2) * q.2.2 1))) * (Real.sin (q.1 1) * (-q.2.1 0) + Real.cos (q.1 1) * (-q.2.1 1))) := by
      funext q; ext i; fin_cases i <;> simp [s2bShellCoreAlg, torusThickMap, euc2ProdToEuc4, rotAngle2D, torusAntiE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (contDiff_const.add (contDiff_const.mul hv0)).mul ha0
    · exact (contDiff_const.add (contDiff_const.mul hv0)).mul ha1
    · exact (contDiff_const.add (contDiff_const.mul hv1)).mul hb0
    · exact (contDiff_const.add (contDiff_const.mul hv1)).mul hb1
  · have hEq : s2bShellCoreAlg true = fun q : D =>
        (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => (1 + (1 / 4 : ℝ) * (-((1 + q.1 3) * (Real.cos (q.1 2) * q.2.2 0 - Real.sin (q.1 2) * q.2.2 1)))) * (Real.cos (q.1 1) * (-q.2.1 0) - Real.sin (q.1 1) * (-q.2.1 1))
          | ⟨1, _⟩ => (1 + (1 / 4 : ℝ) * (-((1 + q.1 3) * (Real.cos (q.1 2) * q.2.2 0 - Real.sin (q.1 2) * q.2.2 1)))) * (Real.sin (q.1 1) * (-q.2.1 0) + Real.cos (q.1 1) * (-q.2.1 1))
          | ⟨2, _⟩ => (1 + (1 / 4 : ℝ) * (-((1 + q.1 3) * (Real.sin (q.1 2) * q.2.2 0 + Real.cos (q.1 2) * q.2.2 1)))) * (-Real.cos (q.1 0))
          | ⟨3, _⟩ => (1 + (1 / 4 : ℝ) * (-((1 + q.1 3) * (Real.sin (q.1 2) * q.2.2 0 + Real.cos (q.1 2) * q.2.2 1)))) * (-Real.sin (q.1 0))) := by
      funext q; ext i; fin_cases i <;> (simp [s2bShellCoreAlg, torusThickMap, euc2ProdToEuc4, rotAngle2D, torusAntiE0]; left; ring)
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (contDiff_const.add (contDiff_const.mul hv0.neg)).mul hb0
    · exact (contDiff_const.add (contDiff_const.mul hv0.neg)).mul hb1
    · exact (contDiff_const.add (contDiff_const.mul hv1.neg)).mul ha0
    · exact (contDiff_const.add (contDiff_const.mul hv1.neg)).mul ha1

lemma s2b_contDiffOn_shellCoreSlice (isB : Bool) :
    ContDiffOn ℝ ∞ (fun q : Euc4 × Euc 2 => s2bShellCoreSlice isB q.1 q.2)
      (Set.univ ×ˢ Metric.ball (0 : Euc 2) 1) := by
  have hx0 : ContDiffOn ℝ ∞ (fun q : Euc4 × Euc 2 => q.2 0) (Set.univ ×ˢ Metric.ball (0 : Euc 2) 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).contDiffOn
  have hx1 : ContDiffOn ℝ ∞ (fun q : Euc4 × Euc 2 => q.2 1) (Set.univ ×ˢ Metric.ball (0 : Euc 2) 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd).contDiffOn
  have hmem0 : ∀ q ∈ (Set.univ : Set Euc4) ×ˢ Metric.ball (0 : Euc 2) 1,
      q.2 0 ∈ Set.Ioo (-2 : ℝ) 2 := fun q hq => abs_lt.mp <|
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.2 (0 : Fin 2)).trans_lt (mem_ball_zero_iff.mp hq.2)).trans (by norm_num)
  have hmem1 : ∀ q ∈ (Set.univ : Set Euc4) ×ˢ Metric.ball (0 : Euc 2) 1,
      q.2 1 ∈ Set.Ioo (-2 : ℝ) 2 := fun q hq => abs_lt.mp <|
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.2 (1 : Fin 2)).trans_lt (mem_ball_zero_iff.mp hq.2)).trans (by norm_num)
  have hc0 : ContDiffOn ℝ ∞ (fun q : Euc4 × Euc 2 => chordS1 (q.2 0)) (Set.univ ×ˢ Metric.ball (0 : Euc 2) 1) :=
    contDiffOn_chordS1.comp hx0 hmem0
  have hc1 : ContDiffOn ℝ ∞ (fun q : Euc4 × Euc 2 => chordS1 (q.2 1)) (Set.univ ×ˢ Metric.ball (0 : Euc 2) 1) :=
    contDiffOn_chordS1.comp hx1 hmem1
  have hp1 : ContDiffOn ℝ ∞ (fun q : Euc4 × Euc 2 => s2bPinch2D (chordS1 (q.2 1))) (Set.univ ×ˢ Metric.ball (0 : Euc 2) 1) :=
    contDiffOn_s2bPinch2D.comp hc1 fun q hq => by
      have hn : ‖chordS1 (q.2 1)‖ = 1 := norm_chordS1 (abs_lt.mpr (hmem1 q hq)).le
      exact norm_pos_iff.mp (by linarith)
  have hEq : (fun q : Euc4 × Euc 2 => s2bShellCoreSlice isB q.1 q.2) =
      s2bShellCoreAlg isB ∘ fun q : Euc4 × Euc 2 => (q.1, (chordS1 (q.2 0), s2bPinch2D (chordS1 (q.2 1)))) := by
    funext q; cases isB <;> simp [s2bShellCoreSlice, s2bShellCoreAlg]
  rw [hEq]
  exact (s2b_contDiff_shellCoreAlg isB).comp_contDiffOn (contDiff_fst.contDiffOn.prodMk (hc0.prodMk hp1))

/-- Smoothness of `torusChordMap` at `0 : Euc4`. -/
lemma s2b_contDiffAt_torusChordMap_zero : ContDiffAt ℝ ∞ torusChordMap (0 : Euc4) := by
  have hf0 : ContDiffAt ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).1 0) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4FstCLM.contDiff).contDiffAt
  have hf1 : ContDiffAt ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).1 1) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4FstCLM.contDiff).contDiffAt
  have h00 : (euc4ToEuc2Prod (0 : Euc4)).1 0 ∈ Set.Ioo (-2 : ℝ) 2 := by
    simp [euc4ToEuc2Prod, mkEuc2]
  have h01 : (euc4ToEuc2Prod (0 : Euc4)).1 1 ∈ Set.Ioo (-2 : ℝ) 2 := by
    simp [euc4ToEuc2Prod, mkEuc2]
  have hc0 : ContDiffAt ℝ ∞ (chordS1 ∘ fun w : Euc4 => (euc4ToEuc2Prod w).1 0) 0 :=
    (contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds h00)).comp (0 : Euc4) hf0
  have hc1 : ContDiffAt ℝ ∞ (chordS1 ∘ fun w : Euc4 => (euc4ToEuc2Prod w).1 1) 0 :=
    (contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds h01)).comp (0 : Euc4) hf1
  have hv0 : ContDiffAt ℝ ∞ (fun w : Euc4 => (1 : ℝ) + (1 / 4 : ℝ) * (euc4ToEuc2Prod w).2 0) 0 :=
    (contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff))).contDiffAt
  have hv1 : ContDiffAt ℝ ∞ (fun w : Euc4 => (1 : ℝ) + (1 / 4 : ℝ) * (euc4ToEuc2Prod w).2 1) 0 :=
    (contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff))).contDiffAt
  exact contDiff_euc2ProdToEuc4.contDiffAt.comp 0 ((hv0.smul hc0).prodMk (hv1.smul hc1))

/-- Reference normal map `wMap(x) = (8 arcsin((chordS1 x₀)₁), 8 arcsin((s2bPinch2D (chordS1 x₁))₁))`. -/
def s2bHitWMap (x : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![8 * Real.arcsin ((chordS1 (x 0)) 1), 8 * Real.arcsin ((s2bPinch2D (chordS1 (x 1))) 1)]

def s2bDiag8_12CLM : Euc 2 →L[ℝ] Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      match i with
      | ⟨0, _⟩ => (8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      | ⟨1, _⟩ => (12 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

lemma s2bDiag8_12CLM_bijective : Function.Bijective s2bDiag8_12CLM := by
  have hinj : Function.Injective s2bDiag8_12CLM := by
    rw [injective_iff_map_eq_zero]; intro v hv
    ext i; fin_cases i
    · have h0 := congrArg (fun u : Euc 2 => u 0) hv
      simp [s2bDiag8_12CLM] at h0
      exact h0
    · have h1 := congrArg (fun u : Euc 2 => u 1) hv
      simp [s2bDiag8_12CLM] at h1
      exact h1
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma s2b_hasFDerivAt_hitWMap : HasFDerivAt s2bHitWMap s2bDiag8_12CLM 0 := by
  have hf0 : HasDerivAt (fun s : ℝ => (chordS1 s) 1) 1 0 := by
    have hEq : (fun s : ℝ => (chordS1 s) 1) = fun s => s * Real.sqrt (1 - s ^ 2 / 4) := by
      funext s; simp [chordS1]
    rw [hEq]
    have hrad : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 4) 0 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_pow 2 (0 : ℝ)).div_const 4)
      rw [show (0 : ℝ) - (2 : ℕ) * (0 : ℝ) ^ (2 - 1) / 4 = 0 by norm_num] at h
      exact h
    have hsq : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s ^ 2 / 4)) 0 0 := by
      have h := hrad.sqrt (by norm_num)
      rw [show (0 : ℝ) / (2 * Real.sqrt (1 - (0 : ℝ) ^ 2 / 4)) = 0 by norm_num] at h
      exact h
    have hm := (hasDerivAt_id (0 : ℝ)).mul hsq
    rw [show (1 : ℝ) * Real.sqrt (1 - (0 : ℝ) ^ 2 / 4) + id (0 : ℝ) * 0 = 1 by simp] at hm
    exact hm
  have hf0_val : (chordS1 0) 1 = 0 := by simp [chordS1]
  have ha0 : HasDerivAt (fun s : ℝ => 8 * Real.arcsin ((chordS1 s) 1)) 8 0 := by
    have harc : HasDerivAt Real.arcsin 1 ((chordS1 0) 1) := by
      rw [hf0_val]; simpa using Real.hasDerivAt_arcsin (by norm_num : (0 : ℝ) ≠ -1) (by norm_num : (0 : ℝ) ≠ 1)
    have h := (harc.comp 0 hf0).const_mul (8 : ℝ)
    rw [show (8 : ℝ) * (1 * 1) = 8 by norm_num] at h
    exact h
  have hf1 : HasDerivAt (fun s : ℝ => (s2bPinch2D (chordS1 s)) 1) (3 / 2) 0 := by
    let g1 : ℝ → ℝ := fun s =>
      Real.sin ((1 / 2 : ℝ) * (chordS1 s) 1) * (1 - s ^ 2 / 2) +
        Real.cos ((1 / 2 : ℝ) * (chordS1 s) 1) * (chordS1 s) 1
    have hev : (fun s : ℝ => (s2bPinch2D (chordS1 s)) 1) =ᶠ[𝓝 (0 : ℝ)] g1 := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)] with s hs
      have hn : ‖chordS1 s‖ = 1 := norm_chordS1 (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
      unfold s2bPinch2D; rw [hn, div_one]
      simp only [rotAngle2D, g1, chordS1, Matrix.cons_val_zero, Matrix.cons_val_one]
    have harg : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * (chordS1 s) 1) (1 / 2) 0 := by
      simpa using hf0.const_mul (1 / 2 : ℝ)
    have hsin : HasDerivAt (fun s : ℝ => Real.sin ((1 / 2 : ℝ) * (chordS1 s) 1)) (1 / 2) 0 := by
      have h := (Real.hasDerivAt_sin ((1 / 2 : ℝ) * (chordS1 0) 1)).comp 0 harg
      rw [hf0_val, show Real.cos ((1 / 2 : ℝ) * 0) * (1 / 2) = 1 / 2 by simp] at h
      exact h
    have hcos : HasDerivAt (fun s : ℝ => Real.cos ((1 / 2 : ℝ) * (chordS1 s) 1)) 0 0 := by
      have h := (Real.hasDerivAt_cos ((1 / 2 : ℝ) * (chordS1 0) 1)).comp 0 harg
      rw [hf0_val, show -(Real.sin ((1 / 2 : ℝ) * 0)) * (1 / 2) = 0 by simp] at h
      exact h
    have hc0 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) 0 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2)
      rw [show (0 : ℝ) - (2 : ℕ) * (0 : ℝ) ^ (2 - 1) / 2 = 0 by norm_num] at h
      exact h
    have hg1 : HasDerivAt g1 (3 / 2) 0 := by
      have h := (hsin.mul hc0).add (hcos.mul hf0)
      rw [hf0_val, show (1 / 2 : ℝ) * (1 - (0 : ℝ) ^ 2 / 2) + Real.sin ((1 / 2 : ℝ) * 0) * 0 +
        (0 * 0 + Real.cos ((1 / 2 : ℝ) * 0) * 1) = 3 / 2 by norm_num] at h
      exact h
    exact hg1.congr_of_eventuallyEq hev
  have hf1_val : (s2bPinch2D (chordS1 0)) 1 = 0 := by
    have hc : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
    rw [hc, s2bPinch2D_baseE0]; simp [torusBaseE0]
  have ha1 : HasDerivAt (fun s : ℝ => 8 * Real.arcsin ((s2bPinch2D (chordS1 s)) 1)) 12 0 := by
    have harc : HasDerivAt Real.arcsin 1 ((s2bPinch2D (chordS1 0)) 1) := by
      rw [hf1_val]; simpa using Real.hasDerivAt_arcsin (by norm_num : (0 : ℝ) ≠ -1) (by norm_num : (0 : ℝ) ≠ 1)
    have h := (harc.comp 0 hf1).const_mul (8 : ℝ)
    rw [show (8 : ℝ) * (1 * (3 / 2)) = 12 by norm_num] at h
    exact h
  have hpi : HasFDerivAt (fun x : Euc 2 => fun i : Fin 2 =>
      match i with
      | ⟨0, _⟩ => 8 * Real.arcsin ((chordS1 (x 0)) 1)
      | ⟨1, _⟩ => 8 * Real.arcsin ((s2bPinch2D (chordS1 (x 1))) 1))
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => (8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | ⟨1, _⟩ => (12 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · dsimp only
      have h := ha0.hasFDerivAt.comp (0 : Euc 2) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have hL : (ContinuousLinearMap.toSpanSingleton ℝ (8 : ℝ)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) =
          (8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by ext v; simp [mul_comm]
      rw [hL] at h; exact h
    · dsimp only
      have h := ha1.hasFDerivAt.comp (0 : Euc 2) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      have hL : (ContinuousLinearMap.toSpanSingleton ℝ (12 : ℝ)).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
          (12 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by ext v; simp [mul_comm]
      rw [hL] at h; exact h
  have hEq : s2bHitWMap = fun x : Euc 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
      match i with
      | ⟨0, _⟩ => 8 * Real.arcsin ((chordS1 (x 0)) 1)
      | ⟨1, _⟩ => 8 * Real.arcsin ((s2bPinch2D (chordS1 (x 1))) 1)) := by
    funext x; ext i; fin_cases i <;> rfl
  rw [hEq]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp 0 hpi

lemma s2b_unit_eq_rot_arcsin {u : Euc 2} (hu : ‖u‖ = 1) (hu0 : 0 < u 0) :
    u = rotAngle2D (Real.arcsin (u 1)) torusBaseE0 ∧
    -u = rotAngle2D (Real.arcsin (u 1)) torusAntiE0 := by
  have hu1 : |u 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u (1 : Fin 2)).trans_eq hu
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at this
    simpa [Real.norm_eq_abs] using this.symm
  have hcos : Real.cos (Real.arcsin (u 1)) = u 0 := by
    rw [Real.cos_arcsin, show 1 - u 1 ^ 2 = u 0 ^ 2 by linarith, Real.sqrt_sq hu0.le]
  have hsin : Real.sin (Real.arcsin (u 1)) = u 1 := Real.sin_arcsin (abs_le.mp hu1).1 (abs_le.mp hu1).2
  constructor
  · ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, hcos, hsin]
  · ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, hcos, hsin]

lemma s2b_pinch_away_min {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ φ : Euc 2, ‖φ‖ = 1 → δ ≤ ‖φ - torusBaseE0‖ →
      c ≤ ‖s2bPinch2D φ - torusBaseE0‖ := by
  let K : Set (Euc 2) := Metric.sphere (0 : Euc 2) 1 ∩ {φ | δ ≤ ‖φ - torusBaseE0‖}
  have hK_cpt : IsCompact K :=
    (isCompact_sphere (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).inter
        (isClosed_Ici.preimage (continuous_id.sub continuous_const).norm))
      inter_subset_left
  by_cases hne : K.Nonempty
  · have hcont : ContinuousOn (fun φ => ‖s2bPinch2D φ - torusBaseE0‖) K :=
      ((contDiffOn_s2bPinch2D.continuousOn.mono fun φ hφ =>
        norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hφ.1]; norm_num)).sub continuousOn_const).norm
    obtain ⟨φ₀, hφ₀, hmin⟩ := hK_cpt.exists_isMinOn hne hcont
    have hpos : 0 < ‖s2bPinch2D φ₀ - torusBaseE0‖ := by
      rw [norm_pos_iff, sub_ne_zero]; intro hEq
      have hne0 : φ₀ ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hφ₀.1]; norm_num)
      have he0 : torusBaseE0 ≠ 0 := norm_pos_iff.mp (by rw [norm_torusBaseE0]; norm_num)
      have hφ_eq := s2bPinch2D_injOn hne0 he0 (hEq.trans s2bPinch2D_baseE0.symm)
      have hle : δ ≤ ‖φ₀ - torusBaseE0‖ := hφ₀.2
      rw [hφ_eq, sub_self, norm_zero] at hle; linarith
    exact ⟨‖s2bPinch2D φ₀ - torusBaseE0‖, hpos, fun φ hφ hge =>
      hmin ⟨mem_sphere_zero_iff_norm.mpr hφ, hge⟩⟩
  · refine ⟨1, zero_lt_one, fun φ hφ hge => ?_⟩
    exact (hne ⟨φ, mem_sphere_zero_iff_norm.mpr hφ, hge⟩).elim

lemma s2b_rotAngle2D_dist_zero (a : ℝ) (u : Euc 2) (hu : ‖u‖ = 1) :
    ‖rotAngle2D a u - u‖ ≤ |a| := by
  have h1 : ‖rotAngle2D a u - u‖ ^ 2 = 2 * (1 - Real.cos a) := by
    have husq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at this
      simpa [Real.norm_eq_abs] using this.symm
    have hcs := Real.cos_sq_add_sin_sq a
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith
  have h2 : 2 * (1 - Real.cos a) ≤ a ^ 2 := by
    have hhalf := Real.abs_sin_le_abs (x := a / 2)
    have hcos : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
      have := Real.cos_two_mul (a / 2)
      have hcs := Real.cos_sq_add_sin_sq (a / 2)
      have hm : 2 * (a / 2) = a := by ring
      rw [hm] at this; linarith
    rw [hcos]
    have hsq : Real.sin (a / 2) ^ 2 ≤ (a / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (a / 2)), ← sq_abs (a / 2)]
      nlinarith [abs_nonneg (Real.sin (a / 2)), abs_nonneg (a / 2)]
    nlinarith
  have h3 : ‖rotAngle2D a u - u‖ ^ 2 ≤ |a| ^ 2 := by rw [sq_abs]; linarith
  nlinarith [norm_nonneg (rotAngle2D a u - u), abs_nonneg a]

/-- Far-set separation for `s2bShellPinched`: any point `y` whose `(Θ/Φ, V)` coordinates lie within
`d_far` of `(torusAntiE0, ±torusBaseE0)` cannot lie in `S '' (swarmFullThickTorus4D ∩ {far})`. -/
lemma s2b_shellPinched_far_sep (isB : Bool)
    {τ_star φ_star s_star ε_s ε_t0 ε_t1 r_H_hit c_pinch d_far : ℝ}
    (hparams : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    (hc_pinch : ∀ φ : Euc 2, ‖φ‖ = 1 → r_H_hit / 4 ≤ ‖φ - torusBaseE0‖ →
      c_pinch ≤ ‖s2bPinch2D φ - torusBaseE0‖)
    (hdf_le1 : d_far ≤ r_H_hit / 8) (hdf_le2 : d_far ≤ c_pinch / 4)
    (hφ_sm : |φ_star| < d_far / 4) (hs_sm : |s_star| < d_far / 4) (hε_sm : ε_s < d_far / 4)
    {y : Euc4}
    (hy_other : ‖(if isB then torusThickInvTheta y else torusThickInvPhi y) - torusAntiE0‖ < d_far)
    (hy_v : ‖torusThickInvV y - (if isB then torusAntiE0 else torusBaseE0)‖ < d_far) :
    y ∉ s2bShellPinched isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn ''
      (swarmFullThickTorus4D ∩
        {z : Euc4 | (r_H_hit / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) := by
  rintro ⟨z, ⟨hz_full, hz_far⟩, hEq⟩
  rw [← hEq] at hy_other hy_v
  set S := s2bShellPinched isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
  have hz_dom := s2b_fullThick_sub_openDom hz_full
  obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hz_dom.1
  set θ := torusThickInvTheta z
  set φ := torusThickInvPhi z
  set v_in := torusThickInvV z
  have hv_le1 : ‖v_in‖ ≤ 1 := by
    rcases hz_full with ⟨θ', φ', v', hθ', hφ', hv', rfl⟩
    have hv0 : |v' 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' (0 : Fin 2)).trans hv').trans_lt (by norm_num)
    have hv1 : |v' 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' (1 : Fin 2)).trans hv').trans_lt (by norm_num)
    obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open hθ' hφ' hv0 hv1
    simpa [v_in, k3] using hv'
  set w_ref := tgReflY2D (!sgn) v_in
  have hwn : ‖w_ref‖ ≤ 1 := by
    have h1 : ‖w_ref‖ = ‖v_in‖ := by
      cases sgn <;> simp [w_ref, tgReflY2D]
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    linarith
  have hrad := hparams.rad_bounds (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w_ref (0 : Fin 2)).trans hwn).trans_lt (by norm_num))
  have hSz_inv :
      (if isB then torusThickInvTheta (S z) else torusThickInvPhi (S z)) = rotAngle2D φ_star (-θ) ∧
      torusThickInvV (S z) = (1 + ε_s + ε_t0 * w_ref 0) •
        rotAngle2D s_star (if isB then -(s2bPinch2D φ) else s2bPinch2D φ) := by
    have hz_rec : z = torusThickMap θ φ v_in := (torusThickMap_torusThickInv hz_dom.1).symm
    have hv0 : |v_in 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (0 : Fin 2)).trans hv_le1).trans_lt (by norm_num)
    have hv1 : |v_in 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (1 : Fin 2)).trans hv_le1).trans_lt (by norm_num)
    have hpz : s2bPinchTorus z = torusThickMap θ (s2bPinch2D φ) v_in := by
      conv_lhs => rw [hz_rec]
      exact s2bPinchTorus_on_thick hv1
    have hφp1 : ‖s2bPinch2D φ‖ = 1 := by rw [norm_s2bPinch2D, hφ1]
    cases isB
    · have hS1 : S z = s2bShellMidA τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusThickMap θ (s2bPinch2D φ) v_in) := by
        change s2bShellMid false _ _ _ _ _ _ sgn (s2bPinchTorus z) = _; rw [hpz]
      rw [hS1, s2bShellMidA_on_thick _ _ _ _ _ _ sgn hθ1 hφp1 hv0 hv1]
      set v_out : Euc 2 := (1 + ε_s + ε_t0 * w_ref 0) • rotAngle2D s_star (s2bPinch2D φ)
      have hvn : ‖v_out‖ < 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hrad.1]), norm_rotAngle2D, hφp1, mul_one]; linarith [hrad.2.2]
      obtain ⟨_, k2, k3, _⟩ := torusThickInv_leftInverse_open
        (θ := rotAngle2D (τ_star + ε_t1 * w_ref 1) torusAntiE0) (φ := rotAngle2D φ_star (-θ)) (v := v_out)
        (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_neg, hθ1])
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_out (0 : Fin 2)).trans_lt hvn))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_out (1 : Fin 2)).trans_lt hvn))
      exact ⟨k2, k3⟩
    · have hS1 : S z = s2bShellMidB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusThickMap θ (s2bPinch2D φ) v_in) := by
        change s2bShellMid true _ _ _ _ _ _ sgn (s2bPinchTorus z) = _; rw [hpz]
      rw [hS1, s2bShellMidB_on_thick _ _ _ _ _ _ sgn hθ1 hφp1 hv0 hv1]
      set v_out : Euc 2 := -(1 + ε_s + ε_t0 * w_ref 0) • rotAngle2D s_star (s2bPinch2D φ)
      have hvn : ‖v_out‖ < 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith [hrad.1]), norm_rotAngle2D, hφp1, mul_one]
        linarith [hrad.2.2]
      have hneg_rot : -(rotAngle2D s_star (s2bPinch2D φ)) = rotAngle2D s_star (-(s2bPinch2D φ)) := by
        ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
      obtain ⟨k1, _, k3, _⟩ := torusThickInv_leftInverse_open
        (θ := rotAngle2D φ_star (-θ)) (φ := rotAngle2D (τ_star + ε_t1 * w_ref 1) torusAntiE0) (v := v_out)
        (by rw [norm_rotAngle2D, norm_neg, hθ1]) (by rw [norm_rotAngle2D, norm_torusAntiE0])
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_out (0 : Fin 2)).trans_lt hvn))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_out (1 : Fin 2)).trans_lt hvn))
      refine ⟨by simpa only [↓reduceIte] using k1, ?_⟩
      simp only [↓reduceIte]
      rw [k3]; dsimp only [v_out]; rw [neg_smul, ← smul_neg, hneg_rot]
  have hfar_split : r_H_hit / 4 ≤ ‖θ - torusBaseE0‖ ∨ r_H_hit / 4 ≤ ‖φ - torusBaseE0‖ := by
    by_contra hboth; push Not at hboth
    have h1 : ‖θ - torusBaseE0‖ ^ 2 < (r_H_hit / 4) ^ 2 := by nlinarith [norm_nonneg (θ - torusBaseE0)]
    have h2 : ‖φ - torusBaseE0‖ ^ 2 < (r_H_hit / 4) ^ 2 := by nlinarith [norm_nonneg (φ - torusBaseE0)]
    have h3 : (r_H_hit / 2) ^ 2 ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := hz_far
    nlinarith
  rcases hfar_split with hθ_far | hφ_far
  · rw [hSz_inv.1] at hy_other
    have hneg_eq : ‖(-θ) - torusAntiE0‖ = ‖θ - torusBaseE0‖ := by
      have h1 : (-θ) - torusAntiE0 = -(θ - torusBaseE0) := by
        ext i; fin_cases i
        · simp [torusAntiE0, torusBaseE0]; ring
        · simp [torusAntiE0, torusBaseE0]
      rw [h1, norm_neg]
    have hrot_le : ‖rotAngle2D φ_star (-θ) - (-θ)‖ ≤ |φ_star| :=
      s2b_rotAngle2D_dist_zero φ_star (-θ) (by rw [norm_neg, hθ1])
    have htri : ‖(-θ) - torusAntiE0‖ ≤ ‖rotAngle2D φ_star (-θ) - (-θ)‖ + ‖rotAngle2D φ_star (-θ) - torusAntiE0‖ := by
      have h2 := norm_add_le (-(rotAngle2D φ_star (-θ) - (-θ))) (rotAngle2D φ_star (-θ) - torusAntiE0)
      rw [norm_neg] at h2
      have heq : -(rotAngle2D φ_star (-θ) - (-θ)) + (rotAngle2D φ_star (-θ) - torusAntiE0) = (-θ) - torusAntiE0 := by abel
      rwa [heq] at h2
    linarith
  · rw [hSz_inv.2] at hy_v
    have hc_le : c_pinch ≤ ‖s2bPinch2D φ - torusBaseE0‖ := hc_pinch φ hφ1 hφ_far
    set u_p : Euc 2 := if isB then -(s2bPinch2D φ) else s2bPinch2D φ
    set u_ref : Euc 2 := if isB then torusAntiE0 else torusBaseE0
    have hup_n : ‖u_p‖ = 1 := by cases isB <;> simp [u_p, norm_s2bPinch2D, hφ1]
    have hup_dist : ‖u_p - u_ref‖ = ‖s2bPinch2D φ - torusBaseE0‖ := by
      cases isB
      · rfl
      · have h1 : -(s2bPinch2D φ) - torusAntiE0 = -(s2bPinch2D φ - torusBaseE0) := by
          ext i; fin_cases i
          · simp [torusAntiE0, torusBaseE0]; ring
          · simp [torusAntiE0, torusBaseE0]
        simp only [u_p, u_ref, ↓reduceIte, h1, norm_neg]
    set r_s : ℝ := 1 + ε_s + ε_t0 * w_ref 0
    have h1 : ‖r_s • rotAngle2D s_star u_p - rotAngle2D s_star u_p‖ = r_s - 1 := by
      rw [show r_s • rotAngle2D s_star u_p - rotAngle2D s_star u_p = (r_s - 1) • rotAngle2D s_star u_p by module,
        norm_smul, Real.norm_of_nonneg (by linarith [hrad.1]), norm_rotAngle2D, hup_n, mul_one]
    have h2 : ‖rotAngle2D s_star u_p - u_p‖ ≤ |s_star| := s2b_rotAngle2D_dist_zero s_star u_p hup_n
    have htri : ‖u_p - u_ref‖ ≤
        ‖r_s • rotAngle2D s_star u_p - u_ref‖ +
        ‖r_s • rotAngle2D s_star u_p - rotAngle2D s_star u_p‖ +
        ‖rotAngle2D s_star u_p - u_p‖ := by
      have ha := norm_add_le (-(rotAngle2D s_star u_p - u_p))
        (-(r_s • rotAngle2D s_star u_p - rotAngle2D s_star u_p) + (r_s • rotAngle2D s_star u_p - u_ref))
      have hb := norm_add_le (-(r_s • rotAngle2D s_star u_p - rotAngle2D s_star u_p))
        (r_s • rotAngle2D s_star u_p - u_ref)
      rw [norm_neg] at ha; rw [norm_neg] at hb
      have hEq_v : -(rotAngle2D s_star u_p - u_p) +
          (-(r_s • rotAngle2D s_star u_p - rotAngle2D s_star u_p) + (r_s • rotAngle2D s_star u_p - u_ref)) =
          u_p - u_ref := by abel
      rw [hEq_v] at ha; linarith
    linarith

end CoreSliceHelpersS2B

#print axioms Poincare4DModern.Core.s2b_collar_pullback_into_open
#print axioms Poincare4DModern.Core.s2b_hasFDerivAt_hitWMap
#print axioms Poincare4DModern.Core.s2b_shellPinched_far_sep

end Poincare4DModern.Core
