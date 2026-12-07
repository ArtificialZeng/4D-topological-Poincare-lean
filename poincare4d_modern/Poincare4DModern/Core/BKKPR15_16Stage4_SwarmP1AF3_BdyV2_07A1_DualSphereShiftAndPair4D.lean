import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D

/-!
# Frontier #3 `Sub2.5` `ChildB` — Module BdyV2_07A1: Dual-Sphere Stability, Injectivity & One-Step Thinning Primitives
(`BKKPR15_16Stage4_SwarmP1AF3_BdyV2_07A1_DualSphereShiftAndPair4D`)

Core primitives for `Sub2.5` `ChildB` Piece 1 (`S31CSub25DualSpherePiece` / `S31CSub25PuncturedDualSphere`):

1. **Section 1 — Joint Smoothness, `v0ChartPush` Transverse Stability & Third-Radius Fill Stability**:
   - `bdyV2ClampDelta` + `bdyV2_v0ChartPush_joint_contMDiff`: global `C^∞` smoothness of
     `z ↦ v0ChartPush C (bdyV2ClampDelta (euc4SndCLM z 0)) (F (euc4FstCLM z, v_off))`.
   - `bdyV2_v0ChartPush_transverse_stability`: via `local_manifold_transverse_stability_normal_pert`,
     establishes quantitative transverse hit bijection & sign preservation under `v0ChartPush C δ`.
   - `bdyV2ThirdRadius`, `bdyV2_exists_open_nbhd_hasControlDiameter_third`,
     `bdyV2_controlled_fill_stable_third`: thickens compact `chainControlRadius η 3` sets to open
     `η / 3` neighborhoods avoiding closed obstacles (preserving `1/3 + 1/3 + 1/9 = 7/9 ≤ 1` weighted
     union headroom for stereographic cap homotopy!).
2. **Section 2 — Exact Neck & Outer-Collar Injectivity**:
   - `bdyV2_swarmBlendNeckShifted_injOn_neck`: `u ↦ swarmBlendNeckShifted (1/16) (u.1, 0)` is
     injective on all of `swarmContractionNeck`.
   - `bdyV2_exact_contraction_injOn_outer`: any `exists_swarmRound2_exact_contraction_of_capB` sphere
     is globally injective on `swarmContractionNeck ∪ {1/2 - r₀ ≤ ‖u‖ ≤ 1}`.
3. **Section 3 — One-Step Constant-Offset Slab-Preserving Thinning (`bdyV2_exists_capB_oneStep_exactThin`)**:
   - Picks `r₀ > 0` first (capturing inner-collar `‖z₂‖ < 63/128`, `Z_ext` & foreign-`M_B1` collar
     avoidance, and local framing injectivity on `{1/2 - r_inj ≤ ‖u‖ ≤ 1/2 + r_inj}`) and `ρ > 0`
     second, giving a single `thinHalfCollar_v5` step with exact constant normal offset `(±ρ/2, 0)`
     on `{‖u‖ ≤ 1/2 - r₀}`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval Classical

/-! ## Section 1: Joint Smoothness, `v0ChartPush` Transverse Stability & Third-Radius Fill Stability -/

section ChartPushStabilityAndThirdRadius

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M}

/-- Smooth clamp equal to `t` on `|t| ≤ 1/8` and supported in `|t| < 1/4`, with `|bdyV2ClampDelta t| ≤ 1/4`. -/
def bdyV2ClampDelta (t : ℝ) : ℝ :=
  t * Real.smoothTransition (2 - 64 * t ^ 2)

lemma contDiff_bdyV2ClampDelta : ContDiff ℝ ∞ bdyV2ClampDelta :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))))

lemma bdyV2ClampDelta_eq_self {t : ℝ} (ht : |t| ≤ 1 / 8) : bdyV2ClampDelta t = t := by
  unfold bdyV2ClampDelta
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma bdyV2ClampDelta_abs_le (t : ℝ) : |bdyV2ClampDelta t| ≤ 1 / 4 := by
  unfold bdyV2ClampDelta
  by_cases h : |t| ≤ 1 / 4
  · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    nlinarith [Real.smoothTransition.le_one (2 - 64 * t ^ 2), abs_nonneg t]
  · push Not at h
    have ht2 : (1 / 4 : ℝ) ^ 2 < t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, abs_zero]
    norm_num

/-- Joint `C^∞` smoothness of `z ↦ v0ChartPush C (bdyV2ClampDelta (euc4SndCLM z 0)) (F (euc4FstCLM z, v_off))`. -/
lemma bdyV2_v0ChartPush_joint_contMDiff
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {F : Euc4 → M} (hF : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F)
    (v_off : Euc 2) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (fun z : Euc4 => v0ChartPush C (bdyV2ClampDelta (euc4SndCLM z 0))
        (F (euc2ProdToEuc4 (euc4FstCLM z, v_off)))) := by
  let g : Euc4 → M := fun z => F (euc2ProdToEuc4 (euc4FstCLM z, v_off))
  have hg_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g :=
    hF.comp (euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk contDiff_const)).contMDiff
  have hK3_cl : IsClosed (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3) :=
    ((isCompact_closedBall (0 : Euc4) 3).image_of_continuousOn
      ((C.scaledEmbed_continuousOn hR.le).mono
        (Metric.closedBall_subset_closedBall (by norm_num)))).isClosed
  have hU35_open : IsOpen (C.scaledEmbed '' Metric.ball (0 : Euc4) (7 / 2)) :=
    v0Chart_isOpen_scaledEmbed_ball C (by norm_num) (by nlinarith [C.scale_pos])
  intro z₀
  by_cases hz : g z₀ ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) (7 / 2)
  · rcases hz with ⟨w₀, hw₀, hw₀_eq⟩
    have hnhds : g ⁻¹' (C.scaledEmbed '' Metric.ball (0 : Euc4) (7 / 2)) ∈ 𝓝 z₀ :=
      (hU35_open.preimage hg_sm.continuous).mem_nhds ⟨w₀, hw₀, hw₀_eq⟩
    have hUn_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (v0ChartUnscale C) (g z₀) := by
      have hsrc : g z₀ ∈ C.e.source := by
        rw [← hw₀_eq]
        refine C.e.map_target (C.closedBall_subset_target ?_)
        rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg C.scale_pos.le]
        nlinarith [mem_ball_zero_iff.mp hw₀, C.scale_pos]
      have he := (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt
        (C.e.open_source.mem_nhds hsrc)
      exact (((contDiff_id.sub contDiff_const).const_smul C.scale⁻¹).contMDiff.contMDiffAt).comp _ he
    have hd_cd : ContDiff ℝ ∞ (fun z : Euc4 => bdyV2ClampDelta (euc4SndCLM z 0)) :=
      contDiff_bdyV2ClampDelta.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff)
    have hUn_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => v0ChartUnscale C (g z)) z₀ :=
      contMDiffAt_iff_contDiffAt.mp (hUn_at.comp z₀ (hg_sm z₀))
    have hsc_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (fun z : Euc4 => v0Scale1 (bdyV2ClampDelta (euc4SndCLM z 0)) (v0ChartUnscale C (g z))) z₀ :=
      (contDiff_v0Scale1_joint.contDiffAt.comp z₀ (hd_cd.contDiffAt.prodMk hUn_cd)).contMDiffAt
    have hval_b4 : v0Scale1 (bdyV2ClampDelta (euc4SndCLM z₀ 0)) (v0ChartUnscale C (g z₀)) ∈ Metric.ball (0 : Euc4) 4 := by
      have hw₀4 : w₀ ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (7 / 2 : ℝ) ≤ 4) hw₀)
      rw [← hw₀_eq, v0ChartUnscale_scaledEmbed C hR.le hw₀4, mem_ball_zero_iff]
      by_cases h3 : 3 ≤ ‖w₀‖
      · rw [v0Scale1_eq_self_of_ge3 _ h3]; linarith [mem_ball_zero_iff.mp hw₀]
      · push Not at h3
        set d := bdyV2ClampDelta (euc4SndCLM z₀ 0)
        have hd_le : |d| ≤ 1 / 4 := bdyV2ClampDelta_abs_le _
        have hbp := v0BumpSq_bounds (‖w₀‖ ^ 2)
        have hfac : |1 - d * v0BumpSq (‖w₀‖ ^ 2)| ≤ 5 / 4 := by
          have hdb : |d * v0BumpSq (‖w₀‖ ^ 2)| ≤ 1 / 4 := by
            rw [abs_mul, abs_of_nonneg hbp.1]; nlinarith [abs_nonneg d]
          rcases abs_le.mp hdb with ⟨h1, h2⟩
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have h1 : ‖euc4FstCLM (v0Scale1 d w₀)‖ ≤ (5 / 4 : ℝ) * ‖euc4FstCLM w₀‖ := by
          rw [v0Scale1_fst, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
        have h2 : ‖euc4SndCLM (v0Scale1 d w₀)‖ = ‖euc4SndCLM w₀‖ := by rw [v0Scale1_snd]
        have hsq_sc := v0_euc4_norm_sq_split (v0Scale1 d w₀)
        have hsq_w := v0_euc4_norm_sq_split w₀
        have hsq_le : ‖v0Scale1 d w₀‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 * ‖w₀‖ ^ 2 := by
          rw [hsq_sc, h2]
          nlinarith [h1, norm_nonneg (euc4FstCLM (v0Scale1 d w₀)), norm_nonneg (euc4FstCLM w₀),
            sq_nonneg ‖euc4SndCLM w₀‖, hsq_w]
        nlinarith [norm_nonneg (v0Scale1 d w₀), norm_nonneg w₀]
    have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed
        (v0Scale1 (bdyV2ClampDelta (euc4SndCLM z₀ 0)) (v0ChartUnscale C (g z₀))) :=
      (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hval_b4)
    refine (hch_at.comp z₀ hsc_sm).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with z hz'
    rcases hz' with ⟨w, hw, hw_eq⟩
    have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (7 / 2 : ℝ) ≤ 4) hw)
    change v0ChartPush C (bdyV2ClampDelta (euc4SndCLM z 0)) (g z) =
      C.scaledEmbed (v0Scale1 (bdyV2ClampDelta (euc4SndCLM z 0)) (v0ChartUnscale C (g z)))
    rw [← hw_eq, v0ChartPush_scaledEmbed C hR _ hw4, v0ChartUnscale_scaledEmbed C hR.le hw4]
  · have hnot3 : g z₀ ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3 := fun h3 =>
      hz (Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 7 / 2)) h3)
    have hnhds : g ⁻¹' (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3)ᶜ ∈ 𝓝 z₀ :=
      (hK3_cl.isOpen_compl.preimage hg_sm.continuous).mem_nhds hnot3
    refine (hg_sm z₀).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with z hz'
    exact v0ChartPush_eq_self_outside C hR _ hz'

private lemma bdyV2_equiv_of_local_unique_boxes {X : Type*} {S S' : Set X} {sgn sgn' : X → ℤ}
    (U : S → Set X) (hU_pw : Pairwise fun a b => Disjoint (U a) (U b))
    (hcov : S' ⊆ ⋃ a : S, U a)
    (huniq : ∀ a : S, ∃ y, y ∈ U a ∧ y ∈ S' ∧ sgn' y = sgn a.1 ∧ ∀ z ∈ U a, z ∈ S' → z = y) :
    ∃ e : S ≃ S', (∀ a : S, sgn' (e a).1 = sgn a.1) ∧ (∀ a : S, (e a).1 ∈ U a) := by
  classical
  choose f hfU hfS' hfsgn hfuniq using huniq
  have hinv_ex : ∀ y : S', ∃ a : S, y.1 ∈ U a := fun y => mem_iUnion.mp (hcov y.2)
  choose g hgU using hinv_ex
  let e : S ≃ S' :=
    { toFun := fun a => ⟨f a, hfS' a⟩
      invFun := g
      left_inv := fun a => by
        by_contra hne
        exact Set.disjoint_left.mp (hU_pw hne) (hgU ⟨f a, hfS' a⟩) (hfU a)
      right_inv := fun y => Subtype.ext (hfuniq (g y) y.1 (hgU y) y.2).symm }
  exact ⟨e, fun a => hfsgn a, fun a => hfU a⟩

/-- Quantitative transverse hit stability under `v0ChartPush C δ` (`δ → 0⁺`) on `{‖u‖ ≤ r_in} × ClosedD2`. -/
theorem bdyV2_v0ChartPush_transverse_stability
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : CInfFramedDisc b₁) (E : CInfFramedDisc b₂)
    (v_off : ClosedD2) {r_in τ : ℝ} (hrin_pos : 0 < r_in) (hrin_lt : r_in < 1) (hτ : 0 < τ)
    (hS_fin : {p : ClosedD2 × ClosedD2 | ‖(p.1 : Euc 2)‖ ≤ r_in ∧
      discOffsetCore4D D v_off.1 p.1.1 = E.core p.2}.Finite)
    (hint : ∀ u w : ClosedD2, ‖(u : Euc 2)‖ ≤ r_in →
      discOffsetCore4D D v_off.1 u.1 = E.core w → ‖(u : Euc 2)‖ < r_in ∧ ‖(w : Euc 2)‖ < 1 / 2)
    (htransv : ∀ u w : ClosedD2, ‖(u : Euc 2)‖ ≤ r_in →
      discOffsetCore4D D v_off.1 u.1 = E.core w →
        manifoldTransverseSign4D orient (discOffsetCore4D D v_off.1) (discCoreMap4D E) u.1 w.1 ≠ 0) :
    ∃ δ_st : ℝ, 0 < δ_st ∧ δ_st ≤ 1 / 8 ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ_st →
        ∃ e : {p : ClosedD2 × ClosedD2 | ‖(p.1 : Euc 2)‖ ≤ r_in ∧
            discOffsetCore4D D v_off.1 p.1.1 = E.core p.2} ≃
          {p : ClosedD2 × ClosedD2 | ‖(p.1 : Euc 2)‖ ≤ r_in ∧
            v0ChartPush C δ (discOffsetCore4D D v_off.1 p.1.1) = E.core p.2},
          (∀ p, manifoldTransverseSign4D orient (fun u => v0ChartPush C δ (discOffsetCore4D D v_off.1 u))
              (discCoreMap4D E) (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discOffsetCore4D D v_off.1) (discCoreMap4D E)
              p.1.1.1 p.1.2.1) ∧
          (∀ p, dist (e p).1 p.1 < τ) ∧
          (∀ p, ‖((e p).1.1 : Euc 2)‖ < r_in ∧ ‖((e p).1.2 : Euc 2)‖ < 1 / 2) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let S : Set (ClosedD2 × ClosedD2) :=
    {p | ‖(p.1 : Euc 2)‖ ≤ r_in ∧ discOffsetCore4D D v_off.1 p.1.1 = E.core p.2}
  let F₁ : Euc4 → M := fun z =>
    v0ChartPush C (bdyV2ClampDelta (euc4SndCLM z 0)) (D.extMap (euc2ProdToEuc4 (euc4FstCLM z, v_off.1)))
  have hF₁_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₁ :=
    bdyV2_v0ChartPush_joint_contMDiff C hR D.contMDiff_extMap v_off.1
  have hF₁_zero (u : Euc 2) : F₁ (euc2ProdToEuc4 (u, 0)) = discOffsetCore4D D v_off.1 u := by
    change v0ChartPush C (bdyV2ClampDelta 0) (D.extMap (euc2ProdToEuc4 (u, v_off.1))) = _
    rw [bdyV2ClampDelta_eq_self (by norm_num), v0ChartPush_zero]; rfl
  have hF₁_delta {δ : ℝ} (hδ : |δ| ≤ 1 / 8) (u : Euc 2) :
      F₁ (euc2ProdToEuc4 (u, WithLp.toLp 2 ![δ, 0])) =
        v0ChartPush C δ (discOffsetCore4D D v_off.1 u) := by
    change v0ChartPush C (bdyV2ClampDelta δ) (D.extMap (euc2ProdToEuc4 (u, v_off.1))) = _
    rw [bdyV2ClampDelta_eq_self hδ]; rfl
  have hF₁_cont : Continuous (fun p : ℝ × ClosedD2 =>
      v0ChartPush C (bdyV2ClampDelta p.1) (discOffsetCore4D D v_off.1 p.2.1)) := by
    have hEq : (fun p : ℝ × ClosedD2 =>
        v0ChartPush C (bdyV2ClampDelta p.1) (discOffsetCore4D D v_off.1 p.2.1)) =
        fun p => F₁ (euc2ProdToEuc4 (p.2.1, WithLp.toLp 2 ![p.1, 0])) := by
      funext p; rfl
    rw [hEq]
    refine hF₁_sm.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk ?_))
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_const
  have hE_ext0 (u : ClosedD2) : E.extMap (euc2ProdToEuc4 (u.1, 0)) = E.core u :=
    E.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  -- Local box stability around each `p : S`
  have hloc : ∀ (p : S) (r_cap : ℝ), 0 < r_cap →
      ∃ (r_box δ_p : ℝ), 0 < r_box ∧ r_box ≤ r_cap ∧ 0 < δ_p ∧ δ_p ≤ 1 / 8 ∧
        (∀ q ∈ Metric.ball p.1 r_box, ‖(q.1 : Euc 2)‖ < r_in ∧ ‖(q.2 : Euc 2)‖ < 1 / 2) ∧
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ_p →
          ∃ q : ClosedD2 × ClosedD2,
            q ∈ Metric.ball p.1 r_box ∧
            (‖(q.1 : Euc 2)‖ ≤ r_in ∧ v0ChartPush C δ (discOffsetCore4D D v_off.1 q.1.1) = E.core q.2) ∧
            manifoldTransverseSign4D orient (fun u => v0ChartPush C δ (discOffsetCore4D D v_off.1 u))
              (discCoreMap4D E) q.1.1 q.2.1 =
            manifoldTransverseSign4D orient (discOffsetCore4D D v_off.1) (discCoreMap4D E)
              p.1.1.1 p.1.2.1 ∧
            ∀ q' ∈ Metric.ball p.1 r_box,
              v0ChartPush C δ (discOffsetCore4D D v_off.1 q'.1.1) = E.core q'.2 → q' = q := by
    intro p r_cap hrcap
    have hEq0 : F₁ (euc2ProdToEuc4 (p.1.1.1, 0)) = E.extMap (euc2ProdToEuc4 (p.1.2.1, 0)) := by
      rw [hF₁_zero, hE_ext0]; exact p.2.2
    have hsgn_ne : manifoldTransverseSign4D orient
        (fun u => F₁ (euc2ProdToEuc4 (u, 0))) (fun v => E.extMap (euc2ProdToEuc4 (v, 0)))
        p.1.1.1 p.1.2.1 ≠ 0 := by
      have hfun1 : (fun u => F₁ (euc2ProdToEuc4 (u, 0))) = discOffsetCore4D D v_off.1 :=
        funext hF₁_zero
      rw [hfun1]; exact htransv p.1.1 p.1.2 p.2.1 p.2.2
    obtain ⟨ρ_st, ε_st, hρ_st, hε_st, hstab⟩ :=
      local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
        hF₁_sm E.contMDiff_extMap hEq0 hsgn_ne
    obtain ⟨hn1, hn2⟩ := hint p.1.1 p.1.2 p.2.1 p.2.2
    let r_box : ℝ := min r_cap (min ρ_st
      (min ((r_in - ‖(p.1.1 : Euc 2)‖) / 4) ((1 / 2 - ‖(p.1.2 : Euc 2)‖) / 4)))
    have hrbox_pos : 0 < r_box :=
      lt_min hrcap (lt_min hρ_st (lt_min (by linarith) (by linarith)))
    have hrbox_le_cap : r_box ≤ r_cap := min_le_left _ _
    have hrbox_le_ρ : r_box ≤ ρ_st := (min_le_right _ _).trans (min_le_left _ _)
    have hrbox_le_1 : r_box ≤ (r_in - ‖(p.1.1 : Euc 2)‖) / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrbox_le_2 : r_box ≤ (1 / 2 - ‖(p.1.2 : Euc 2)‖) / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hball_in : ∀ q ∈ Metric.ball p.1 r_box, ‖(q.1 : Euc 2)‖ < r_in ∧ ‖(q.2 : Euc 2)‖ < 1 / 2 := by
      intro q hq
      have hmax := max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq :
        max (dist q.1 p.1.1) (dist q.2 p.1.2) < r_box)
      have h1 : ‖(q.1 : Euc 2)‖ - ‖(p.1.1 : Euc 2)‖ ≤ dist q.1 p.1.1 := by
        rw [Subtype.dist_eq, dist_eq_norm]; exact norm_sub_norm_le _ _
      have h2 : ‖(q.2 : Euc 2)‖ - ‖(p.1.2 : Euc 2)‖ ≤ dist q.2 p.1.2 := by
        rw [Subtype.dist_eq, dist_eq_norm]; exact norm_sub_norm_le _ _
      exact ⟨by linarith [hmax.1], by linarith [hmax.2]⟩
    -- Compact annulus `K_ann := (closedBall p.1 ρ_st × closedBall p.2 ρ_st) \ (ball p.1 r_box × ball p.2 r_box)`
    let K_ann : Set (Euc 2 × Euc 2) :=
      (Metric.closedBall p.1.1.1 ρ_st ×ˢ Metric.closedBall p.1.2.1 ρ_st) \
        (Metric.ball p.1.1.1 r_box ×ˢ Metric.ball p.1.2.1 r_box)
    have hKann_cpt : IsCompact K_ann :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff
        (Metric.isOpen_ball.prod Metric.isOpen_ball)
    have hKann_ne : ∀ z ∈ K_ann, F₁ (euc2ProdToEuc4 (z.1, 0)) ≠ E.extMap (euc2ProdToEuc4 (z.2, 0)) := by
      intro z hz hEqz
      obtain ⟨p_u, _, _, _, _, huniq0⟩ := hstab (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
        (fun _ _ => by simp [hε_st]) (fun _ _ => by simp [hε_st])
      have hzp : z = (p.1.1.1, p.1.2.1) :=
        (huniq0 z hz.1.1 hz.1.2 hEqz).trans
          (huniq0 (p.1.1.1, p.1.2.1) (mem_closedBall_self hρ_st.le) (mem_closedBall_self hρ_st.le) hEq0).symm
      exact hz.2 (by rw [hzp]; exact ⟨Metric.mem_ball_self hrbox_pos, Metric.mem_ball_self hrbox_pos⟩)
    -- Uniform distance gap on `K_ann` as `δ → 0`
    have hδann_ex : ∃ δ_ann : ℝ, 0 < δ_ann ∧
        ∀ z ∈ K_ann, ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ_ann →
          F₁ (euc2ProdToEuc4 (z.1, WithLp.toLp 2 ![δ, 0])) ≠ E.extMap (euc2ProdToEuc4 (z.2, 0)) := by
      let G_ann : ℝ × (Euc 2 × Euc 2) → ℝ := fun q =>
        dist (F₁ (euc2ProdToEuc4 (q.2.1, WithLp.toLp 2 ![q.1, 0]))) (E.extMap (euc2ProdToEuc4 (q.2.2, 0)))
      have hG_cont : Continuous G_ann := by
        have h1 : Continuous (fun q : ℝ × (Euc 2 × Euc 2) =>
            F₁ (euc2ProdToEuc4 (q.2.1, WithLp.toLp 2 ![q.1, 0]))) := by
          refine hF₁_sm.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
            ((continuous_fst.comp continuous_snd).prodMk ?_))
          refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact continuous_fst
          · exact continuous_const
        have h2 : Continuous (fun q : ℝ × (Euc 2 × Euc 2) => E.extMap (euc2ProdToEuc4 (q.2.2, 0))) :=
          E.contMDiff_extMap.continuous.comp
            (euc2ProdToEuc4CLM.continuous.comp ((continuous_snd.comp continuous_snd).prodMk continuous_const))
        exact h1.dist h2
      have hSlice : ({(0 : ℝ)} : Set ℝ) ×ˢ K_ann ⊆ {q | 0 < G_ann q} := by
        rintro ⟨t, z⟩ ⟨ht, hz⟩
        rcases Set.mem_singleton_iff.mp ht with rfl
        have h0 : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) = 0 := by ext i; fin_cases i <;> rfl
        change 0 < dist (F₁ (euc2ProdToEuc4 (z.1, WithLp.toLp 2 ![0, 0]))) (E.extMap (euc2ProdToEuc4 (z.2, 0)))
        rw [h0]; exact dist_pos.mpr (hKann_ne z hz)
      obtain ⟨U_t, V_z, hUt_open, _, h0_Ut, hK_Vz, hProd⟩ :=
        generalized_tube_lemma isCompact_singleton hKann_cpt (isOpen_lt continuous_const hG_cont) hSlice
      obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hUt_open 0 (h0_Ut rfl)
      refine ⟨ε / 2, half_pos hε, fun z hz δ hδ0 hδle hEq => ?_⟩
      have hmem : (δ, z) ∈ {q | 0 < G_ann q} := hProd (Set.mk_mem_prod
        (hε_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ0]; linarith))
        (hK_Vz hz))
      exact (dist_pos.mp hmem) hEq
    obtain ⟨δ_ann, hδann_pos, hδann_ne⟩ := hδann_ex
    let δ_p : ℝ := min (min (1 / 8) (ε_st / 2)) δ_ann
    have hδp_pos : 0 < δ_p := lt_min (lt_min (by norm_num) (half_pos hε_st)) hδann_pos
    refine ⟨r_box, δ_p, hrbox_pos, hrbox_le_cap, hδp_pos,
      (min_le_left _ _).trans (min_le_left _ _), hball_in, fun δ hδ0 hδle => ?_⟩
    have hδ_18 : |δ| ≤ 1 / 8 := by
      rw [abs_of_nonneg hδ0]; exact hδle.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ_est : δ < ε_st := lt_of_le_of_lt (hδle.trans ((min_le_left _ _).trans (min_le_right _ _))) (half_lt_self hε_st)
    have hδ_ann : δ ≤ δ_ann := hδle.trans (min_le_right _ _)
    let w_δ : Euc 2 := WithLp.toLp 2 ![δ, 0]
    have hwδ_norm : ‖w_δ‖ = δ := by
      have hsq : ‖w_δ‖ ^ 2 = δ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w_δ, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg w_δ]
    obtain ⟨uv, huv1_b, huv2_b, huv_Eq, huv_sgn, huv_uniq⟩ :=
      hstab (fun _ => w_δ) (fun _ => 0) contDiff_const contDiff_const
        (fun _ _ => by rw [fderiv_const_apply, norm_zero, hwδ_norm]; exact ⟨hδ_est, hε_st⟩)
        (fun _ _ => by simp [hε_st])
    have huv_W : uv ∈ Metric.ball p.1.1.1 r_box ×ˢ Metric.ball p.1.2.1 r_box := by
      by_contra hnotW
      exact hδann_ne uv ⟨⟨Metric.ball_subset_closedBall huv1_b, Metric.ball_subset_closedBall huv2_b⟩, hnotW⟩
        δ hδ0 hδ_ann huv_Eq
    have huv1_D2 : uv.1 ∈ ClosedD2 := by
      rw [ClosedD2, mem_closedBall_zero_iff]
      have h1 : ‖uv.1 - p.1.1.1‖ < r_box := by simpa [Metric.mem_ball, dist_eq_norm] using huv_W.1
      have htr := norm_add_le (uv.1 - p.1.1.1) p.1.1.1; rw [sub_add_cancel] at htr; linarith
    have huv2_D2 : uv.2 ∈ ClosedD2 := by
      rw [ClosedD2, mem_closedBall_zero_iff]
      have h1 : ‖uv.2 - p.1.2.1‖ < r_box := by simpa [Metric.mem_ball, dist_eq_norm] using huv_W.2
      have htr := norm_add_le (uv.2 - p.1.2.1) p.1.2.1; rw [sub_add_cancel] at htr; linarith
    let q : ClosedD2 × ClosedD2 := (⟨uv.1, huv1_D2⟩, ⟨uv.2, huv2_D2⟩)
    have hq_ball : q ∈ Metric.ball p.1 r_box := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Subtype.dist_eq, dist_eq_norm] using huv_W.1,
        by simpa [Subtype.dist_eq, dist_eq_norm] using huv_W.2⟩
    have hq_Eq : v0ChartPush C δ (discOffsetCore4D D v_off.1 q.1.1) = E.core q.2 := by
      rw [← hF₁_delta hδ_18 q.1.1, ← hE_ext0 q.2]
      exact huv_Eq
    have hfun_d : (fun u => F₁ (euc2ProdToEuc4 (u, w_δ))) =
        fun u => v0ChartPush C δ (discOffsetCore4D D v_off.1 u) :=
      funext (hF₁_delta hδ_18)
    have hfun_0 : (fun u => F₁ (euc2ProdToEuc4 (u, 0))) = discOffsetCore4D D v_off.1 :=
      funext hF₁_zero
    rw [hfun_d, hfun_0] at huv_sgn
    refine ⟨q, hq_ball, ⟨(hball_in q hq_ball).1.le, hq_Eq⟩, huv_sgn, fun q' hq'_ball hq'_Eq => ?_⟩
    have hq'1_cl : q'.1.1 ∈ Metric.closedBall p.1.1.1 ρ_st := by
      have hlt : dist q'.1 p.1.1 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_ball)).1
      rw [Metric.mem_closedBall, ← Subtype.dist_eq]; exact hlt.le.trans hrbox_le_ρ
    have hq'2_cl : q'.2.1 ∈ Metric.closedBall p.1.2.1 ρ_st := by
      have hlt : dist q'.2 p.1.2 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_ball)).2
      rw [Metric.mem_closedBall, ← Subtype.dist_eq]; exact hlt.le.trans hrbox_le_ρ
    have hq'_eEq : F₁ (euc2ProdToEuc4 (q'.1.1, w_δ)) = E.extMap (euc2ProdToEuc4 (q'.2.1, 0)) := by
      rw [hF₁_delta hδ_18, hE_ext0 q'.2]; exact hq'_Eq
    have hpair_eq := huv_uniq (q'.1.1, q'.2.1) hq'1_cl hq'2_cl hq'_eEq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair_eq)) (Subtype.ext (congrArg Prod.snd hpair_eq))
  -- Global pairwise-disjoint boxes around `p : S` + compact complement exclusion
  have hS_pw : ∃ δ_d : S → ℝ, (∀ p, 0 < δ_d p) ∧ (∀ p, δ_d p ≤ τ) ∧
      Pairwise fun a b : S => Disjoint (Metric.ball a.1 (δ_d a)) (Metric.ball b.1 (δ_d b)) := by
    let : Fintype S := hS_fin.fintype
    by_cases hcard : ∀ a b : S, a = b
    · exact ⟨fun _ => τ, fun _ => hτ, fun _ => le_rfl, fun a b hab => (hab (hcard a b)).elim⟩
    · refine ⟨fun a => min τ (if h : (Finset.univ.erase a).Nonempty then
          ((Finset.univ.erase a).inf' h fun b => dist a.1 b.1) / 3 else τ),
        fun a => lt_min hτ (by
          split_ifs with h
          · refine div_pos ((Finset.lt_inf'_iff h).mpr fun b hb => ?_) (by norm_num)
            exact dist_pos.mpr fun hEq => (Finset.mem_erase.mp hb).1 (Subtype.ext hEq).symm
          · exact hτ),
        fun _ => min_le_left _ _, fun a b hab => ?_⟩
      dsimp only; rw [Set.disjoint_left]; intro x hxa hxb
      have hne_a : (Finset.univ.erase a).Nonempty := ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩⟩
      have hne_b : (Finset.univ.erase b).Nonempty := ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩⟩
      have hda : dist x a.1 < dist a.1 b.1 / 3 := by
        have h1 : dist x a.1 < min τ (((Finset.univ.erase a).inf' hne_a fun c => dist a.1 c.1) / 3) := by
          simpa [Metric.mem_ball, hne_a] using hxa
        have h2 : (Finset.univ.erase a).inf' hne_a (fun c => dist a.1 c.1) ≤ dist a.1 b.1 :=
          Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩)
        linarith [lt_of_lt_of_le h1 (min_le_right _ _)]
      have hdb : dist x b.1 < dist b.1 a.1 / 3 := by
        have h1 : dist x b.1 < min τ (((Finset.univ.erase b).inf' hne_b fun c => dist b.1 c.1) / 3) := by
          simpa [Metric.mem_ball, hne_b] using hxb
        have h2 : (Finset.univ.erase b).inf' hne_b (fun c => dist b.1 c.1) ≤ dist b.1 a.1 :=
          Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩)
        linarith [lt_of_lt_of_le h1 (min_le_right _ _)]
      have htri := dist_triangle a.1 x b.1
      rw [dist_comm a.1 x] at htri
      rw [dist_comm b.1 a.1] at hdb
      have hpos : 0 < dist a.1 b.1 := dist_pos.mpr fun hEq => hab (Subtype.ext hEq)
      linarith
  obtain ⟨δ_d, hδd_pos, hδd_le, hδd_pw⟩ := hS_pw
  choose r_d δ_p hr_d_pos hr_d_le hδ_p_pos hδ_p_le hball_in hloc_spec using fun p : S => hloc p (δ_d p) (hδd_pos p)
  have hr_d_pw : Pairwise fun a b : S => Disjoint (Metric.ball a.1 (r_d a)) (Metric.ball b.1 (r_d b)) :=
    fun a b hab => (hδd_pw hab).mono (Metric.ball_subset_ball (hr_d_le a)) (Metric.ball_subset_ball (hr_d_le b))
  let K_rest : Set (ClosedD2 × ClosedD2) :=
    {q : ClosedD2 × ClosedD2 | ‖(q.1 : Euc 2)‖ ≤ r_in} \ ⋃ p : S, Metric.ball p.1 (r_d p)
  have hKrest_cpt : IsCompact K_rest :=
    (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.diff
      (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hKrest_ne : ∀ q ∈ K_rest, discOffsetCore4D D v_off.1 q.1.1 ≠ E.core q.2 := by
    intro q hq hEq
    exact hq.2 (mem_iUnion.mpr ⟨⟨q, hq.1, hEq⟩, Metric.mem_ball_self (hr_d_pos ⟨q, hq.1, hEq⟩)⟩)
  have hδrest_ex : ∃ δ_rest : ℝ, 0 < δ_rest ∧ δ_rest ≤ 1 / 8 ∧
      ∀ q ∈ K_rest, ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ_rest →
        v0ChartPush C δ (discOffsetCore4D D v_off.1 q.1.1) ≠ E.core q.2 := by
    let G_rest : ℝ × (ClosedD2 × ClosedD2) → ℝ := fun z =>
      dist (v0ChartPush C (bdyV2ClampDelta z.1) (discOffsetCore4D D v_off.1 z.2.1.1)) (E.core z.2.2)
    have hGr_cont : Continuous G_rest :=
      (hF₁_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).dist
        (E.core.continuous.comp (continuous_snd.comp continuous_snd))
    have hSlice : ({(0 : ℝ)} : Set ℝ) ×ˢ K_rest ⊆ {z | 0 < G_rest z} := by
      rintro ⟨t, q⟩ ⟨ht, hq⟩
      rcases Set.mem_singleton_iff.mp ht with rfl
      change 0 < dist (v0ChartPush C (bdyV2ClampDelta 0) (discOffsetCore4D D v_off.1 q.1.1)) (E.core q.2)
      rw [bdyV2ClampDelta_eq_self (by norm_num), v0ChartPush_zero]
      exact dist_pos.mpr (hKrest_ne q hq)
    obtain ⟨U_t, V_q, hUt_open, _, h0_Ut, hK_Vq, hProd⟩ :=
      generalized_tube_lemma isCompact_singleton hKrest_cpt (isOpen_lt continuous_const hGr_cont) hSlice
    obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hUt_open 0 (h0_Ut rfl)
    refine ⟨min (1 / 8) (ε / 2), lt_min (by norm_num) (half_pos hε), min_le_left _ _,
      fun q hq δ hδ0 hδle hEq => ?_⟩
    have hmem : (δ, q) ∈ {z | 0 < G_rest z} := hProd (Set.mk_mem_prod
      (hε_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ0]
                  linarith [hδle.trans (min_le_right _ _)]))
      (hK_Vq hq))
    have h18 : |δ| ≤ 1 / 8 := by rw [abs_of_nonneg hδ0]; exact hδle.trans (min_le_left _ _)
    change 0 < dist (v0ChartPush C (bdyV2ClampDelta δ) (discOffsetCore4D D v_off.1 q.1.1)) (E.core q.2) at hmem
    rw [bdyV2ClampDelta_eq_self h18] at hmem
    exact (dist_pos.mp hmem) hEq
  obtain ⟨δ_rest, hδrest_pos, hδrest_le, hδrest_ne⟩ := hδrest_ex
  let : Fintype S := hS_fin.fintype
  let Rfin : Finset ℝ := insert δ_rest (Finset.univ.image δ_p)
  let δ_st : ℝ := Rfin.min' (Finset.insert_nonempty _ _)
  have hδst_pos : 0 < δ_st := (Finset.lt_min'_iff Rfin (Finset.insert_nonempty _ _)).mpr fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hδrest_pos
    · rcases Finset.mem_image.mp hx' with ⟨p, _, rfl⟩; exact hδ_p_pos p
  have hδst_le_rest : δ_st ≤ δ_rest := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hδst_le_p : ∀ p : S, δ_st ≤ δ_p p := fun p =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩))
  refine ⟨δ_st, hδst_pos, hδst_le_rest.trans hδrest_le, fun δ hδ0 hδle => ?_⟩
  let S' : Set (ClosedD2 × ClosedD2) :=
    {p | ‖(p.1 : Euc 2)‖ ≤ r_in ∧ v0ChartPush C δ (discOffsetCore4D D v_off.1 p.1.1) = E.core p.2}
  have hcov : S' ⊆ ⋃ p : S, Metric.ball p.1 (r_d p) := by
    intro q hq
    by_contra hnot
    exact hδrest_ne q ⟨hq.1, hnot⟩ δ hδ0 (hδle.trans hδst_le_rest) hq.2
  obtain ⟨e, he_sgn, he_box⟩ := bdyV2_equiv_of_local_unique_boxes
    (sgn := fun p : ClosedD2 × ClosedD2 =>
      manifoldTransverseSign4D orient (discOffsetCore4D D v_off.1) (discCoreMap4D E) p.1.1 p.2.1)
    (sgn' := fun p : ClosedD2 × ClosedD2 =>
      manifoldTransverseSign4D orient (fun u => v0ChartPush C δ (discOffsetCore4D D v_off.1 u))
        (discCoreMap4D E) p.1.1 p.2.1)
    (fun p : S => Metric.ball p.1 (r_d p)) hr_d_pw hcov (fun p => by
      obtain ⟨q, hq_box, hq_S', hq_sgn, hq_uniq⟩ := hloc_spec p δ hδ0 (hδle.trans (hδst_le_p p))
      exact ⟨q, hq_box, hq_S', hq_sgn, fun z hz hS' => hq_uniq z hz hS'.2⟩)
  exact ⟨e, he_sgn,
    fun p => (Metric.mem_ball.mp (he_box p)).trans_le ((hr_d_le p).trans (hδd_le p)),
    fun p => hball_in p (e p).1 (he_box p)⟩

/-- Explicit `η / 3` control radius (preserving `1/3 + 1/3 + 1/9 = 7/9 ≤ 1` in weighted union!). -/
def bdyV2ThirdRadius (η : ControlRadius) : ControlRadius where
  toFun t := η t / 3
  continuous_toFun := η.continuous_toFun.div_const 3
  pos t := div_pos (η.pos t) (by norm_num)

lemma bdyV2ThirdRadius_eq (η : ControlRadius) (t : HalfLine) :
    bdyV2ThirdRadius η t = (1 / 3 : ℝ) * η t := by
  change η t / 3 = (1 / 3 : ℝ) * η t; ring

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Any compact set `A` avoiding closed `Z` with `HasControlDiameter r (chainControlRadius η 3) A`
(for 1-Lipschitz `η`, where `chainControlRadius η 3 = η / 12`) admits an open neighborhood `U_N`
avoiding `Z` with `HasControlDiameter r (bdyV2ThirdRadius η) U_N`! -/
lemma bdyV2_exists_open_nbhd_hasControlDiameter_third
    (hr : Continuous r) (η : ControlRadius)
    (hη_1lip : ∀ a b : HalfLine, |η a - η b| ≤ dist a b)
    {A Z : Set M} (hA_cpt : IsCompact A) (hZ_cl : IsClosed Z) (hAZ : Disjoint A Z)
    (hA_small : HasControlDiameter r (chainControlRadius η 3 (by omega)) A) :
    ∃ U_N : Set M, IsOpen U_N ∧ A ⊆ U_N ∧ Disjoint U_N Z ∧
      HasControlDiameter r (bdyV2ThirdRadius η) U_N := by
  classical
  by_cases hne : A.Nonempty
  · have hηr_cont : Continuous (fun x : M => η (r x)) := η.continuous_toFun.comp hr
    obtain ⟨x_min, hx_min_A, hx_min⟩ := hA_cpt.exists_isMinOn hne hηr_cont.continuousOn
    let m0 : ℝ := η (r x_min)
    have hm0_pos : 0 < m0 := η.pos (r x_min)
    -- Around each `x ∈ A`, pick an open ball `B x ⊆ Zᶜ` on which `dist (r z) (r x) < m0 / 100`
    have hBall_ex : ∀ x ∈ A, ∃ δ > 0, Metric.ball x δ ⊆ Zᶜ ∧
        ∀ z ∈ Metric.ball x δ, dist (r z) (r x) < m0 / 100 := by
      intro x hx
      have hxZ : x ∈ Zᶜ := Set.disjoint_left.mp hAZ hx
      have hU_open : IsOpen (Zᶜ ∩ (r ⁻¹' Metric.ball (r x) (m0 / 100))) :=
        hZ_cl.isOpen_compl.inter (Metric.isOpen_ball.preimage hr)
      have hxU : x ∈ Zᶜ ∩ (r ⁻¹' Metric.ball (r x) (m0 / 100)) :=
        ⟨hxZ, Metric.mem_ball_self (by positivity)⟩
      obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
      exact ⟨δ, hδ0, fun z hz => (hδ_sub hz).1, fun z hz => Metric.mem_ball.mp (hδ_sub hz).2⟩
    choose δ hδ_pos hδ_Z hδ_r using hBall_ex
    let U_N : Set M := ⋃ (x : A), Metric.ball x.1 (δ x.1 x.2)
    refine ⟨U_N, isOpen_iUnion fun _ => Metric.isOpen_ball,
      fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pos x hx)⟩,
      disjoint_iUnion_left.mpr fun x => Set.disjoint_iff_inter_eq_empty.mpr
        (Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz1, hz2⟩ => hδ_Z x.1 x.2 hz1 hz2), ?_⟩
    intro z₁ hz₁ z₂ hz₂
    rcases Set.mem_iUnion.mp hz₁ with ⟨⟨x₁, hx₁⟩, hzx₁⟩
    rcases Set.mem_iUnion.mp hz₂ with ⟨⟨x₂, hx₂⟩, hzx₂⟩
    have hd1 : dist (r z₁) (r x₁) < m0 / 100 := hδ_r x₁ hx₁ z₁ hzx₁
    have hd2 : dist (r z₂) (r x₂) < m0 / 100 := hδ_r x₂ hx₂ z₂ hzx₂
    have hmid : dist (r x₁) (r x₂) < η (r x₁) / 12 := by
      have h := hA_small x₁ hx₁ x₂ hx₂
      rw [chainControlRadius_eq_div_of_one_lipschitz η hη_1lip] at h
      have h12 : (4 : ℝ) * (3 : ℕ) = 12 := by norm_num
      rwa [h12] at h
    have hm0_le : m0 ≤ η (r x₁) := hx_min hx₁
    have hlip : η (r x₁) - η (r z₁) ≤ dist (r z₁) (r x₁) := by
      have h := (abs_le.mp (hη_1lip (r x₁) (r z₁))).2
      rw [dist_comm] at h; exact h
    have htri1 := dist_triangle (r z₁) (r x₁) (r x₂)
    have htri2 := dist_triangle (r z₁) (r x₂) (r z₂)
    rw [dist_comm (r x₂) (r z₂)] at htri2
    change dist (r z₁) (r z₂) < η (r z₁) / 3
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨∅, isOpen_empty, Subset.rfl, by simp, fun _ h => h.elim⟩

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Controlled filling stability from `chainControlRadius η 3` (`η / 12`) to `bdyV2ThirdRadius η` (`η / 3`),
saving a full `3×` factor for subsequent weighted-union gluing! -/
theorem bdyV2_controlled_fill_stable_third
    (hr : Continuous r)
    {Z : Set M} (hZ : IsClosed Z) (η : ControlRadius)
    (hη_1lip : ∀ a b : HalfLine, |η a - η b| ≤ dist a b)
    (γ : C(BoundaryS1, M)) (D : C(ClosedD2, M))
    (hD : ∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ z)
    (hclear : Disjoint (Set.range D) Z)
    (hsmall : HasControlDiameter r (chainControlRadius η 3 (by omega)) (Set.range D)) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ γ' : C(BoundaryS1, M), (∀ z, dist (γ' z) (γ z) < ε) →
        ∃ D' : C(ClosedD2, M), (∀ z, D' (boundaryS1ToD2 z) = γ' z) ∧
          Disjoint (Set.range D') Z ∧ HasControlDiameter r (bdyV2ThirdRadius η) (Set.range D') := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨U_N, hUN_open, hD_UN, hUN_clear, hUN_small⟩ :=
    bdyV2_exists_open_nbhd_hasControlDiameter_third hr η hη_1lip
      (isCompact_range D.continuous) hZ hclear hsmall
  have hγ : ∀ z, γ z ∈ U_N := fun z => hD_UN ⟨boundaryS1ToD2 z, hD z⟩
  obtain ⟨ε, hε, hh⟩ := Poincare4DModern.Outer.exists_close_loop_homotopy_manifold hr (δ := η)
    hUN_open γ hγ
  refine ⟨ε, hε, fun γ' hClose => ?_⟩
  obtain ⟨H, hH0, hH1, hHO, _⟩ := hh γ' hClose
  let rev (s : unitInterval) : unitInterval := ⟨1 - s.1, by constructor <;> linarith [s.2.1, s.2.2]⟩
  have hrev : Continuous rev := (continuous_const.sub continuous_subtype_val).subtype_mk _
  let H' : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => H (rev p.1, p.2), H.continuous.comp ((hrev.comp continuous_fst).prodMk continuous_snd)⟩
  have h0 (z : BoundaryS1) : H' (0, z) = γ' z := by
    change H (rev 0, z) = γ' z
    rw [show rev 0 = 1 from Subtype.ext (by norm_num [rev]), hH1]
  have h1 (z : BoundaryS1) : H' (1, z) = D (boundaryS1ToD2 z) := by
    change H (rev 1, z) = _
    rw [show rev 1 = 0 from Subtype.ext (by norm_num [rev]), hH0, hD]
  obtain ⟨D', hD', hsub⟩ := SwarmV5.swarm_glue_disc_and_boundary_homotopy D γ' H' h0 h1
  have hDsub : Set.range D' ⊆ U_N := by
    rintro _ ⟨w, rfl⟩
    rcases hsub w with h | ⟨p, hp⟩
    · exact hD_UN h
    · rw [← hp]; exact hHO (rev p.1) p.2
  exact ⟨D', hD', hUN_clear.mono_left hDsub, hUN_small.mono hDsub⟩

end ChartPushStabilityAndThirdRadius

/-! ## Section 2: Exact Neck & Outer-Collar Injectivity -/

section ExactNeckAndOuterInjectivity

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma bdyV2_rotAngle2D_torusBaseE0_eq_iff {a b : ℝ}
    (ha : |a - b| < 2 * Real.pi)
    (h : rotAngle2D a torusBaseE0 = rotAngle2D b torusBaseE0) : a = b := by
  have hc : Real.cos a = Real.cos b := by
    have h0 := congrArg (fun u : Euc 2 => u 0) h; simpa [rotAngle2D_torusBaseE0] using h0
  have hs : Real.sin a = Real.sin b := by
    have h1 := congrArg (fun u : Euc 2 => u 1) h; simpa [rotAngle2D_torusBaseE0] using h1
  have hcos_sub : Real.cos (a - b) = 1 := by
    rw [Real.cos_sub, hc, hs]; have := Real.cos_sq_add_sin_sq b; nlinarith
  rw [Real.cos_eq_one_iff] at hcos_sub
  rcases hcos_sub with ⟨k, hk⟩
  have hk0 : k = 0 := by
    have h1 : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by rwa [hk]
    rw [abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at h1
    have h2 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have h3 : |k| < 1 := by exact_mod_cast h2
    rcases abs_lt.mp h3 with ⟨h3a, h3b⟩; omega
  subst hk0; simp at hk; linarith

private lemma bdyV2_swarmThetaPreLong_strictAntiOn :
    StrictAntiOn swarmThetaPreLong (Set.Icc (-(495 / 1000 : ℝ)) (495 / 1000)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_swarmThetaPreLong.continuous.continuousOn
    fun s hs => deriv_swarmThetaPreLong_neg (abs_lt.mpr (by simpa [interior_Icc] using hs))

private lemma bdyV2_swarmR2_strictAntiOn_pos :
    StrictAntiOn (fun s => 1 - swarmBeta s * (1 - swarmG s)) (Set.Icc (495 / 1000 : ℝ) (1 / 2)) := by
  intro a ha b hb hab
  have ha_sq : 235 / 1000 < a ^ 2 := by nlinarith [ha.1]
  have hb_sq : b ^ 2 ≤ 1 / 4 := by nlinarith [hb.1, hb.2]
  have hβ_le : swarmBeta a ≤ swarmBeta b := by
    unfold swarmBeta
    exact Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by nlinarith [ha.1, hb.1, hab]) (by norm_num))
  have hβ_pos : 0 < swarmBeta a := by
    unfold swarmBeta
    exact Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by norm_num))
  have hg_lt : swarmG b < swarmG a := by
    unfold swarmG
    refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [ha.1, hb.1, hab])) (by positivity)
  have hga_lt1 : swarmG a < 1 := swarmG_lt_one_of_sq_gt ha_sq (by nlinarith [ha.1, ha.2])
  have hgb_lt1 : swarmG b < 1 := swarmG_lt_one_of_sq_gt (by nlinarith [ha.1, hab]) (by nlinarith [hb.1, hb.2])
  nlinarith

private lemma bdyV2_swarmR2_strictMonoOn_neg :
    StrictMonoOn (fun s => 1 - swarmBeta s * (1 - swarmG s)) (Set.Icc (-(1 / 2 : ℝ)) (-(495 / 1000))) := by
  intro a ha b hb hab
  have hneg : (fun s => 1 - swarmBeta s * (1 - swarmG s)) (-a) <
      (fun s => 1 - swarmBeta s * (1 - swarmG s)) (-b) :=
    bdyV2_swarmR2_strictAntiOn_pos ⟨by linarith [hb.2], by linarith [hb.1]⟩
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
  have hev (s : ℝ) : swarmBeta (-s) = swarmBeta s ∧ swarmG (-s) = swarmG s := by
    simp [swarmBeta, swarmG]
  dsimp only at hneg ⊢
  rw [(hev a).1, (hev a).2, (hev b).1, (hev b).2] at hneg
  exact hneg

/-- Global injectivity of the exact-neck core `u ↦ swarmBlendNeckShifted (1 / 16) (u.1, 0)` on `swarmContractionNeck`. -/
theorem bdyV2_swarmBlendNeckShifted_injOn_neck :
    Set.InjOn (fun u : SphereS2 => swarmBlendNeckShifted (1 / 16) (u.1, 0)) swarmContractionNeck := by
  intro u₁ hu₁ u₂ hu₂ hEq
  dsimp only at hEq
  have hf1 := v0ModelExactNeck_fst_snd hu₁
  have hf2 := v0ModelExactNeck_fst_snd hu₂
  set s₁ := u₁.1 2
  set s₂ := u₂.1 2
  have hfst_eq : swarmR1 s₁ • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s₁)) torusBaseE0 =
      swarmR1 s₂ • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s₂)) torusBaseE0 := by
    rw [← hf1.1, ← hf2.1, hEq]
  have hr1_eq : swarmR1 s₁ = swarmR1 s₂ := by
    have h := congrArg norm hfst_eq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [(swarmR1_bounds s₁).1]),
      Real.norm_of_nonneg (by linarith [(swarmR1_bounds s₂).1]),
      norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0, mul_one, mul_one] at h
    exact h
  have hrot_eq : rotAngle2D (swarmShiftAngle (swarmThetaPreLong s₁)) torusBaseE0 =
      rotAngle2D (swarmShiftAngle (swarmThetaPreLong s₂)) torusBaseE0 := by
    have hpos : swarmR1 s₁ ≠ 0 := by linarith [(swarmR1_bounds s₁).1]
    rw [hr1_eq] at hfst_eq
    exact smul_right_injective (Euc 2) (by rwa [← hr1_eq]) hfst_eq
  have hdiff_lt : |swarmShiftAngle (swarmThetaPreLong s₁) - swarmShiftAngle (swarmThetaPreLong s₂)| < 2 * Real.pi := by
    have hsub2pi : swarmShiftAngle (1 / 16 - 2 * Real.pi) = swarmShiftAngle (1 / 16) - 2 * Real.pi := by
      have h := swarmShiftAngle_add_two_pi (1 / 16 - 2 * Real.pi)
      rw [sub_add_cancel] at h; linarith
    have hlt_end : swarmShiftAngle (-(1 / 16)) < swarmShiftAngle (1 / 16) :=
      strictMono_swarmShiftAngle (by norm_num)
    have hbd (s : ℝ) : swarmShiftAngle (1 / 16) - 2 * Real.pi ≤ swarmShiftAngle (swarmThetaPreLong s) ∧
        swarmShiftAngle (swarmThetaPreLong s) ≤ swarmShiftAngle (-(1 / 16)) := by
      obtain ⟨hlo, hhi⟩ := swarmThetaPreLong_bounds s
      exact ⟨hsub2pi ▸ strictMono_swarmShiftAngle.monotone hlo, strictMono_swarmShiftAngle.monotone hhi⟩
    obtain ⟨h1lo, h1hi⟩ := hbd s₁
    obtain ⟨h2lo, h2hi⟩ := hbd s₂
    rw [abs_lt]; constructor <;> linarith
  have hth_eq : swarmThetaPreLong s₁ = swarmThetaPreLong s₂ :=
    strictMono_swarmShiftAngle.injective (bdyV2_rotAngle2D_torusBaseE0_eq_iff hdiff_lt hrot_eq)
  have hr2_eq : 1 - swarmBeta s₁ * (1 - swarmG s₁) = 1 - swarmBeta s₂ * (1 - swarmG s₂) := by
    rw [← hf1.2.2.1, ← hf2.2.2.1, hEq]
  -- Deduce `s₁ = s₂`!
  have hs_eq : s₁ = s₂ := by
    have h1ab := abs_le.mp (show |s₁| ≤ 1 / 2 from hu₁)
    have h2ab := abs_le.mp (show |s₂| ≤ 1 / 2 from hu₂)
    by_cases h1_pos : 495 / 1000 ≤ s₁
    · have hth1 : swarmThetaPreLong s₁ = 1 / 16 - 2 * Real.pi := swarmThetaPreLong_eq_pos h1_pos
      have h2_pos : 495 / 1000 ≤ s₂ := by
        by_contra hlt; push Not at hlt
        by_cases h2_neg : s₂ ≤ -(495 / 1000)
        · rw [hth1, swarmThetaPreLong_eq_neg h2_neg] at hth_eq; linarith [Real.two_le_pi]
        · push Not at h2_neg
          have hlt' := bdyV2_swarmThetaPreLong_strictAntiOn ⟨h2_neg.le, hlt.le⟩
            ⟨by norm_num, le_rfl⟩ hlt
          rw [swarmThetaPreLong_eq_pos le_rfl] at hlt'; linarith
      exact bdyV2_swarmR2_strictAntiOn_pos.injOn ⟨h1_pos, h1ab.2⟩ ⟨h2_pos, h2ab.2⟩ hr2_eq
    · push Not at h1_pos
      by_cases h1_neg : s₁ ≤ -(495 / 1000)
      · have hth1 : swarmThetaPreLong s₁ = -(1 / 16) := swarmThetaPreLong_eq_neg h1_neg
        have h2_neg : s₂ ≤ -(495 / 1000) := by
          by_contra hgt; push Not at hgt
          by_cases h2_pos : 495 / 1000 ≤ s₂
          · rw [hth1, swarmThetaPreLong_eq_pos h2_pos] at hth_eq; linarith [Real.two_le_pi]
          · push Not at h2_pos
            have hlt' := bdyV2_swarmThetaPreLong_strictAntiOn ⟨le_rfl, by norm_num⟩
              ⟨hgt.le, h2_pos.le⟩ hgt
            rw [swarmThetaPreLong_eq_neg le_rfl] at hlt'; linarith
        exact bdyV2_swarmR2_strictMonoOn_neg.injOn ⟨h1ab.1, h1_neg⟩ ⟨h2ab.1, h2_neg⟩ hr2_eq
      · push Not at h1_neg
        have h2_mid : -(495 / 1000 : ℝ) < s₂ ∧ s₂ < 495 / 1000 := by
          constructor
          · by_contra hle; push Not at hle
            have hlt' := bdyV2_swarmThetaPreLong_strictAntiOn ⟨le_rfl, by norm_num⟩
              ⟨h1_neg.le, h1_pos.le⟩ h1_neg
            rw [swarmThetaPreLong_eq_neg le_rfl] at hlt'
            rw [swarmThetaPreLong_eq_neg hle] at hth_eq; linarith
          · by_contra hge; push Not at hge
            have hlt' := bdyV2_swarmThetaPreLong_strictAntiOn ⟨h1_neg.le, h1_pos.le⟩
              ⟨by norm_num, le_rfl⟩ h1_pos
            rw [swarmThetaPreLong_eq_pos le_rfl] at hlt'
            rw [swarmThetaPreLong_eq_pos hge] at hth_eq; linarith
        exact bdyV2_swarmThetaPreLong_strictAntiOn.injOn ⟨h1_neg.le, h1_pos.le⟩ ⟨h2_mid.1.le, h2_mid.2.le⟩ hth_eq
  -- Now compare `euc4SndCLM` to deduce `swarmXY u₁.1 = swarmXY u₂.1`!
  have hsnd_formula (u : SphereS2) (hu : u ∈ swarmContractionNeck) :
      euc4SndCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0)) =
        ((1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2))) / ‖swarmXY u.1‖) • swarmAngleShift2D (swarmXY u.1) := by
    have hsq : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp u.2; have hn : ‖u.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
    have hxy_sq : ‖swarmXY u.1‖ ^ 2 = 1 - u.1 2 ^ 2 := by rw [norm_swarmXY_sq]; linarith
    have hs_sq : u.1 2 ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_abs (u.1 2), abs_nonneg (u.1 2), show |u.1 2| ≤ 1 / 2 from hu]
    have hxy_ge : (3 / 4 : ℝ) ≤ ‖swarmXY u.1‖ := by nlinarith [norm_nonneg (swarmXY u.1)]
    have hxy_pos : 0 < ‖swarmXY u.1‖ := by linarith
    have hxy_eq : ‖swarmXY u.1‖ = Real.sqrt (1 - u.1 2 ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (swarmXY u.1)), hxy_sq]
    have hg_eq : (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY u.1‖ = swarmG (u.1 2) := by
      unfold swarmG; rw [hxy_eq]
    have hhf := v0ModelExactNeck_fst_snd hu
    have hR1_pos : 0 < swarmR1 (u.1 2) +
        (1 - Real.cos ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8) -
          Real.sin ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8)) / 64 := by
      rw [swarmClamp2D_eq_self (by simp)]; simp; linarith [(swarmR1_bounds (u.1 2)).1]
    have hR2_pos : 0 < (1 - swarmBeta (u.1 2) * (1 - (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY u.1‖)) *
        ((1 - (Real.cos ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8) -
          Real.sin ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8)) / 64) / (63 / 64)) -
        (1 / 16 : ℝ) / 8 * swarmMu (u.1 2) * (swarmClamp2D 0) 0 := by
      rw [swarmClamp2D_eq_self (by simp), hg_eq]
      simp only [PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, sub_zero,
        show (1 - (1 : ℝ) / 64) / (63 / 64) = 1 by norm_num, mul_one]
      linarith [hhf.2.2.2.1]
    rw [swarmBlendNeckShifted_eq_psi_raw (1 / 16) (u.1, 0) hxy_ge hR1_pos hR2_pos]
    simp only [swarmPsiShift, swarmBlendNeckRaw, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [swarmChiXY_eq_one hxy_ge, swarmClamp2D_eq_self (by simp), hg_eq]
    simp only [PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, sub_zero,
      show (1 - (1 : ℝ) / 64) / (63 / 64) = 1 by norm_num, mul_one, one_mul]
    rw [add_sub_cancel]
    have hcoeff : 0 < (1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2))) / ‖swarmXY u.1‖ :=
      div_pos (by linarith [hhf.2.2.2.1]) hxy_pos
    rw [swarmAngleShift2D_smul_pos hcoeff]
  have hsnd_eq := congrArg euc4SndCLM hEq
  rw [hsnd_formula u₁ hu₁, hsnd_formula u₂ hu₂] at hsnd_eq
  have hxy_norm_eq : ‖swarmXY u₁.1‖ = ‖swarmXY u₂.1‖ := by
    have hsq1 : ‖swarmXY u₁.1‖ ^ 2 = 1 - s₁ ^ 2 := by
      have h := mem_sphere_zero_iff_norm.mp u₁.2; have hn : ‖u₁.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      rw [norm_swarmXY_sq]; simp only [Real.norm_eq_abs, sq_abs] at hn; linarith
    have hsq2 : ‖swarmXY u₂.1‖ ^ 2 = 1 - s₂ ^ 2 := by
      have h := mem_sphere_zero_iff_norm.mp u₂.2; have hn : ‖u₂.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      rw [norm_swarmXY_sq]; simp only [Real.norm_eq_abs, sq_abs] at hn; linarith
    rw [hs_eq] at hsq1; nlinarith [norm_nonneg (swarmXY u₁.1), norm_nonneg (swarmXY u₂.1)]
  have hxy1_pos : 0 < ‖swarmXY u₁.1‖ := by
    have hsq : u₁.1 0 ^ 2 + u₁.1 1 ^ 2 + s₁ ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp u₁.2; have hn : ‖u₁.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn; simpa [s₁, Real.norm_eq_abs, sq_abs] using hn
    have hxy_sq : ‖swarmXY u₁.1‖ ^ 2 = 1 - s₁ ^ 2 := by rw [norm_swarmXY_sq]; linarith
    have hs_sq : s₁ ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_abs s₁, abs_nonneg s₁, show |s₁| ≤ 1 / 2 from hu₁]
    nlinarith [norm_nonneg (swarmXY u₁.1)]
  have hc_ne : (1 - swarmBeta s₁ * (1 - swarmG s₁)) / ‖swarmXY u₁.1‖ ≠ 0 :=
    (div_pos (by linarith [hf1.2.2.2.1]) hxy1_pos).ne'
  rw [show u₂.1 2 = s₁ from hs_eq.symm, ← hxy_norm_eq] at hsnd_eq
  have hang_eq : swarmAngleShift2D (swarmXY u₁.1) = swarmAngleShift2D (swarmXY u₂.1) :=
    smul_right_injective (Euc 2) hc_ne hsnd_eq
  have hxy_eq : swarmXY u₁.1 = swarmXY u₂.1 :=
    swarmAngleShift2D_injOn (norm_pos_iff.mp hxy1_pos) (norm_pos_iff.mp (hxy_norm_eq ▸ hxy1_pos)) hang_eq
  apply Subtype.ext; ext i; fin_cases i
  · exact congrArg (fun v : Euc 2 => v 0) hxy_eq
  · exact congrArg (fun v : Euc 2 => v 1) hxy_eq
  · exact hs_eq

/-- Every `SphereS2` point lies either in `swarmContractionNeck` or in `Set.range (swarmContractionCapParam s)`. -/
lemma bdyV2_sphereS2_mem_neck_or_cap (y : SphereS2) :
    y ∈ swarmContractionNeck ∨ ∃ (s : Bool) (u : ClosedD2), y = swarmContractionCapParam s u := by
  by_cases hle : |y.1 2| ≤ 1 / 2
  · exact Or.inl hle
  · push Not at hle
    have hsq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp y.2; have hn : ‖y.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
    have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let u_v : Euc 2 := -(2 / Real.sqrt 3) • swarmXY y.1
    have hu_sq : ‖u_v‖ ^ 2 = (4 / 3 : ℝ) * (1 - y.1 2 ^ 2) := by
      have hn : ‖u_v‖ = (2 / Real.sqrt 3) * ‖swarmXY y.1‖ := by
        dsimp only [u_v]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by norm_num) h3pos)]
      rw [hn, mul_pow, div_pow, h3sq, norm_swarmXY_sq]; nlinarith
    have hu_le : ‖u_v‖ ≤ 1 := by
      have hy2 : 1 / 4 < y.1 2 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (y.1 2)]
      nlinarith [norm_nonneg u_v]
    let u : ClosedD2 := ⟨u_v, mem_closedBall_zero_iff.mpr hu_le⟩
    have hrad : Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) = |y.1 2| := by
      change Real.sqrt (1 - (3 / 4 : ℝ) * ‖u_v‖ ^ 2) = |y.1 2|
      rw [hu_sq, show 1 - (3 / 4 : ℝ) * ((4 / 3 : ℝ) * (1 - y.1 2 ^ 2)) = y.1 2 ^ 2 by ring,
        Real.sqrt_sq_eq_abs]
    refine Or.inr ⟨decide (0 ≤ y.1 2), u, ?_⟩
    apply Subtype.ext; ext i; fin_cases i
    · change y.1 0 = -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) * y.1 0)
      field_simp [h3pos.ne']
    · change y.1 1 = -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) * y.1 1)
      field_simp [h3pos.ne']
    · by_cases hpos : 0 ≤ y.1 2
      · change y.1 2 = if decide (0 ≤ y.1 2) then Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) else _
        rw [decide_eq_true hpos, ite_eq_left rfl, hrad, abs_of_nonneg hpos]
      · push Not at hpos
        change y.1 2 = if decide (0 ≤ y.1 2) then _ else -Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2)
        rw [decide_eq_false (not_le.mpr hpos), ite_eq_right Bool.false_ne_true, hrad, abs_of_neg hpos, neg_neg]

end ExactNeckAndOuterInjectivity

/-! ## Section 3: One-Step Constant-Offset Slab-Preserving Thinning -/

section OneStepExactThin

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M}

set_option maxHeartbeats 800000 in
/-- **One-Step Constant-Offset Slab-Preserving Thinning (`bdyV2_exists_capB_oneStep_exactThin`)**:
Chooses `r₀ ∈ (0, min (1/4) r_want)` FIRST (capturing inner-collar `‖z₂‖ < 63/128`, `Z_ext` and
`Z_MB_for` outer-collar avoidance, and local framing injectivity on `{1/2 - r_inj ≤ ‖u‖ ≤ 1/2 + r_inj}`),
and `ρ_th ∈ (0, min 1 ρ_want)` SECOND, yielding a single `M_B.thinHalfCollar_v5` step with
**exact constant parallel offset `(±ρ_th/2, 0)`** on `{‖u‖ ≤ 1/2 - r₀}`! -/
theorem bdyV2_exists_capB_oneStep_exactThin
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (M_B : SmoothCap4D b)
    (hCollar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p))
    {Z_ext Z_ns Z_MB_for : Set M}
    (hZext_cl : IsClosed Z_ext) (hZns_cl : IsClosed Z_ns) (hZfor_cl : IsClosed Z_MB_for)
    (hOuter_ext : Disjoint
      (M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
      Z_ext)
    (hOuter_for : Disjoint
      (M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
      Z_MB_for)
    (hCore_ext : Disjoint (Set.range M_B.disc.core) Z_ext)
    (hInner_ns : Disjoint (M_B.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) Z_ns)
    (hSlab_sub_ns : M_B.disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} ⊆ Z_ns)
    {r_want ρ_want : ℝ} (hrw : 0 < r_want) (hρw : 0 < ρ_want) :
    ∃ (M_B' : SmoothCap4D b) (r₀ r_inj ρ_th : ℝ),
      0 < r₀ ∧ r₀ < r_inj ∧ r_inj < 1 / 4 ∧ r₀ ≤ r_want ∧
      0 < ρ_th ∧ ρ_th ≤ min 1 ρ_want ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        M_B'.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p)) ∧
      Set.range M_B'.disc.framing ⊆ Set.range M_B.disc.framing ∧
      (∀ s : Bool, Disjoint
        (Set.range fun u : ClosedD2 => M_B'.disc.framing (u, swarmContractionOffset s)) Z_ext) ∧
      (∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
        M_B'.disc.framing (u, swarmContractionOffset s) =
          discOffsetCore4D M_B.disc (WithLp.toLp 2 ![if s then ρ_th / 2 else -(ρ_th / 2), 0]) u.1) ∧
      (∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
        M_B'.disc.framing (u, swarmContractionOffset s) ∉ Z_ns) ∧
      (∀ (s : Bool) (u : ClosedD2), 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ → ‖(u : Euc 2)‖ < 1 / 2 →
        M_B'.disc.framing (u, swarmContractionOffset s) ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 2 ∧
        ‖euc4SndCLM (v0ChartUnscale C (M_B'.disc.framing (u, swarmContractionOffset s)))‖ < 63 / 128) ∧
      Set.InjOn M_B.disc.framing {p : StandardHandle | 1 / 2 - r_inj ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 + r_inj} ∧
      Disjoint
        (M_B.disc.framing '' {p : StandardHandle | 1 / 2 - r₀ ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ 1 ∧ (p.2 : Euc 2) 1 = 0})
        Z_MB_for ∧
      Disjoint
        (M_B.disc.framing '' {p : StandardHandle | 1 / 2 - r₀ ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ (p.2 : Euc 2) 1 = 0})
        (M_B.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 - r_inj ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_th}) ∧
      (∀ (s : Bool) (u : ClosedD2), 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ → ‖(u : Euc 2)‖ < 1 / 2 →
        ∃ t : ℝ, (if s then 0 < t else t < 0) ∧ |t| ≤ 1 / 2 ∧
          M_B'.disc.framing (u, swarmContractionOffset s) =
            discOffsetCore4D M_B.disc (WithLp.toLp 2 ![t, 0]) u.1) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Step 1: Inner-collar `‖z₂‖ < 63/128` threshold `r_snd` directly on `M_B`
  obtain ⟨r_snd, hrsnd0, hrsnd4, hInner_snd⟩ := exists_capB_innerCollar_sndNorm_lt C hR M_B hCollar
  -- Step 2: Local framing injectivity radius `r_inj` around compact `K_half := {‖u‖ = 1/2} × ClosedD2`
  let K_half : Set Euc4 := handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 / 2}
  have hKhalf_cpt : IsCompact K_half :=
    (isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.image
      isEmbedding_handleToEuc4.continuous
  have hKhalf_inj : Set.InjOn M_B.disc.extMap K_half := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    rw [M_B.disc.extMap_eq, M_B.disc.extMap_eq, hCollar p₁ hp₁.ge, hCollar p₂ hp₂.ge] at hEq
    have h4 (p : StandardHandle) : swarmModelMeridianB.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
    have hmb := C.scaledEmbed_injOn hR.le (h4 p₁) (h4 p₂) hEq
    exact congrArg handleToEuc4 (swarmMeridianB_handle_injective hmb)
  -- Open neighborhood where `fderiv (chartAt ∘ M_B.disc.extMap)` is bijective
  have hReg_open : ∃ U_reg : Set Euc4, IsOpen U_reg ∧ K_half ⊆ U_reg ∧
      ∀ z ∈ U_reg, Function.Bijective (fderiv ℝ (chartAt Euc4 (M_B.disc.extMap z) ∘ M_B.disc.extMap) z) := by
    have hpt : ∀ z ∈ K_half, ∃ V : Set Euc4, IsOpen V ∧ z ∈ V ∧
        ∀ w ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (M_B.disc.extMap w) ∘ M_B.disc.extMap) w) := by
      rintro _ ⟨p, _, rfl⟩
      let e := chartAt Euc4 (M_B.disc.extMap (handleToEuc4 p))
      have hsrc : M_B.disc.extMap (handleToEuc4 p) ∈ e.source := mem_chart_source Euc4 _
      have hf_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ M_B.disc.extMap) (handleToEuc4 p) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds hsrc)).comp _ (M_B.disc.contMDiff_extMap (handleToEuc4 p))
      have hcd : ContDiffAt ℝ ∞ (e ∘ M_B.disc.extMap) (handleToEuc4 p) := contMDiffAt_iff_contDiffAt.mp hf_sm
      have hbij := M_B.bij_fderiv p
      let L_eq : Euc4 ≃L[ℝ] Euc4 :=
        (LinearEquiv.ofBijective (fderiv ℝ (e ∘ M_B.disc.extMap) (handleToEuc4 p)).toLinearMap hbij).toContinuousLinearEquiv
      have hev_inv : ∀ᶠ w in 𝓝 (handleToEuc4 p), Function.Bijective (fderiv ℝ (e ∘ M_B.disc.extMap) w) := by
        have hcont_fd : ContinuousAt (fderiv ℝ (e ∘ M_B.disc.extMap)) (handleToEuc4 p) :=
          hcd.continuousAt_fderiv (by simp)
        let δ_u : ℝ := 1 / (2 * ‖(L_eq.symm : Euc4 →L[ℝ] Euc4)‖ + 1)
        have hδu_pos : 0 < δ_u := div_pos zero_lt_one (by positivity)
        filter_upwards [hcont_fd.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδu_pos))] with w hw
        have hnorm_lt : ‖fderiv ℝ (e ∘ M_B.disc.extMap) w - (L_eq : Euc4 →L[ℝ] Euc4)‖ < δ_u := by
          have hLeq : (L_eq : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ M_B.disc.extMap) (handleToEuc4 p) := rfl
          rw [hLeq]; simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hinj : Function.Injective (fderiv ℝ (e ∘ M_B.disc.extMap) w) := by
          rw [injective_iff_map_eq_zero]
          intro v hv
          by_contra hv0
          have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          have h1 : ‖v‖ = ‖L_eq.symm ((fderiv ℝ (e ∘ M_B.disc.extMap) w - (L_eq : Euc4 →L[ℝ] Euc4)) v)‖ := by
            simp [hv]
          have h2 : ‖L_eq.symm ((fderiv ℝ (e ∘ M_B.disc.extMap) w - (L_eq : Euc4 →L[ℝ] Euc4)) v)‖ ≤
              ‖(L_eq.symm : Euc4 →L[ℝ] Euc4)‖ * (‖fderiv ℝ (e ∘ M_B.disc.extMap) w - (L_eq : Euc4 →L[ℝ] Euc4)‖ * ‖v‖) :=
            ((L_eq.symm : Euc4 →L[ℝ] Euc4).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((fderiv ℝ (e ∘ M_B.disc.extMap) w - (L_eq : Euc4 →L[ℝ] Euc4)).le_opNorm v) (norm_nonneg _))
          have h3 : ‖(L_eq.symm : Euc4 →L[ℝ] Euc4)‖ * δ_u < 1 := by
            dsimp only [δ_u]
            rw [mul_one_div, div_lt_one (by positivity)]; linarith [norm_nonneg (L_eq.symm : Euc4 →L[ℝ] Euc4)]
          have h4 : ‖(L_eq.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ (e ∘ M_B.disc.extMap) w - (L_eq : Euc4 →L[ℝ] Euc4)‖ < 1 := by
            nlinarith [norm_nonneg (L_eq.symm : Euc4 →L[ℝ] Euc4)]
          nlinarith
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hev_src : ∀ᶠ w in 𝓝 (handleToEuc4 p), M_B.disc.extMap w ∈ e.source :=
        (e.open_source.preimage M_B.disc.contMDiff_extMap.continuous).mem_nhds hsrc
      obtain ⟨V, hV_sub, hV_open, hp_V⟩ := _root_.mem_nhds_iff.mp (hev_inv.and hev_src)
      refine ⟨V, hV_open, hp_V, fun w hw => ?_⟩
      obtain ⟨hbij_e, hw_esrc⟩ := hV_sub hw
      let e' := chartAt Euc4 (M_B.disc.extMap w)
      have htrans_cd : ContDiffAt ℝ ∞ (e' ∘ e.symm) (e (M_B.disc.extMap w)) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e' ∘ e.symm) (e (M_B.disc.extMap w)) :=
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e'.open_source.mem_nhds (by rw [e.left_inv hw_esrc]; exact mem_chart_source Euc4 _))).comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_target.mem_nhds (e.map_source hw_esrc)))
        exact contMDiffAt_iff_contDiffAt.mp h1
      have htrans_inv_cd : ContDiffAt ℝ ∞ (e ∘ e'.symm) (e' (M_B.disc.extMap w)) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ e'.symm) (e' (M_B.disc.extMap w)) :=
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (by rw [e'.left_inv (mem_chart_source Euc4 _)]; exact hw_esrc))).comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e'.open_target.mem_nhds (e'.map_source (mem_chart_source Euc4 _))))
        exact contMDiffAt_iff_contDiffAt.mp h1
      have htr_bij : Function.Bijective (fderiv ℝ (e' ∘ e.symm) (e (M_B.disc.extMap w))) := by
        have hid1 : ((e ∘ e'.symm) ∘ (e' ∘ e.symm)) =ᶠ[𝓝 (e (M_B.disc.extMap w))] id := by
          have hop : IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
            e.continuousOn_invFun.isOpen_inter_preimage e.open_target e'.open_source
          filter_upwards [hop.mem_nhds ⟨e.map_source hw_esrc, by
            change e.symm (e (M_B.disc.extMap w)) ∈ e'.source
            rw [e.left_inv hw_esrc]; exact mem_chart_source Euc4 _⟩] with y hy
          simp only [Function.comp_apply, id_eq]
          rw [e'.left_inv hy.2, e.right_inv hy.1]
        have hid2 : ((e' ∘ e.symm) ∘ (e ∘ e'.symm)) =ᶠ[𝓝 (e' (M_B.disc.extMap w))] id := by
          have hop : IsOpen (e'.target ∩ e'.symm ⁻¹' e.source) :=
            e'.continuousOn_invFun.isOpen_inter_preimage e'.open_target e.open_source
          filter_upwards [hop.mem_nhds ⟨e'.map_source (mem_chart_source Euc4 _), by
            change e'.symm (e' (M_B.disc.extMap w)) ∈ e.source
            rw [e'.left_inv (mem_chart_source Euc4 _)]; exact hw_esrc⟩] with y hy
          simp only [Function.comp_apply, id_eq]
          rw [e.left_inv hy.2, e'.right_inv hy.1]
        have hcomp1 := fderiv_comp (e (M_B.disc.extMap w))
          (by simpa [e.left_inv hw_esrc] using htrans_inv_cd.differentiableAt (by simp))
          (htrans_cd.differentiableAt (by simp))
        rw [hid1.fderiv_eq, fderiv_id] at hcomp1
        have hcomp2 := fderiv_comp (e' (M_B.disc.extMap w))
          (by simpa [e'.left_inv (mem_chart_source Euc4 _)] using htrans_cd.differentiableAt (by simp))
          (htrans_inv_cd.differentiableAt (by simp))
        rw [hid2.fderiv_eq, fderiv_id] at hcomp2
        refine ⟨fun a b h => ?_, fun y => ⟨fderiv ℝ (e ∘ e'.symm) (e' (M_B.disc.extMap w)) y, ?_⟩⟩
        · have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp1
          have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp1
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
          rw [ha, hb, h]
        · have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp2
          simpa [e'.left_inv (mem_chart_source Euc4 _)] using hy.symm
      have heq_loc : (e' ∘ M_B.disc.extMap) =ᶠ[𝓝 w] (e' ∘ e.symm) ∘ (e ∘ M_B.disc.extMap) := by
        filter_upwards [(e.open_source.preimage M_B.disc.contMDiff_extMap.continuous).mem_nhds hw_esrc] with y hy
        simp [Function.comp_apply, e.left_inv hy]
      have he_cd_w : ContDiffAt ℝ ∞ (e ∘ M_B.disc.extMap) w :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds hw_esrc)).comp w (M_B.disc.contMDiff_extMap w))
      rw [heq_loc.fderiv_eq, fderiv_comp w (htrans_cd.differentiableAt (by simp)) (he_cd_w.differentiableAt (by simp))]
      exact htr_bij.comp hbij_e
    choose V hV_open hV_mem hV_bij using hpt
    refine ⟨⋃ z : K_half, V z.1 z.2, isOpen_iUnion fun _ => hV_open _ _,
      fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hV_mem z hz⟩, fun w hw => ?_⟩
    rcases Set.mem_iUnion.mp hw with ⟨z, hzw⟩
    exact hV_bij z.1 z.2 w hzw
  obtain ⟨U_reg, hUreg_open, hKhalf_sub, hUreg_bij⟩ := hReg_open
  obtain ⟨r_thk, hrthk_pos, _, hrthk_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUreg_open hKhalf_cpt hKhalf_sub
      M_B.disc.contMDiff_extMap.contMDiffOn hUreg_bij hKhalf_inj
  let r_inj : ℝ := min (1 / 8) (r_thk / 2)
  have hrinj_pos : 0 < r_inj := lt_min (by norm_num) (half_pos hrthk_pos)
  have hrinj_lt : r_inj < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hMB_inj_ann : Set.InjOn M_B.disc.framing
      {p : StandardHandle | 1 / 2 - r_inj ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 + r_inj} := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have hmem_thk (p : StandardHandle) (hp : 1 / 2 - r_inj ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 + r_inj) :
        handleToEuc4 p ∈ Metric.thickening r_thk K_half := by
      have hp_pos : 0 < ‖(p.1 : Euc 2)‖ := by linarith [min_le_left (1 / 8 : ℝ) (r_thk / 2)]
      let u0 : Euc 2 := ((1 / 2 : ℝ) / ‖(p.1 : Euc 2)‖) • (p.1 : Euc 2)
      have hu0_n : ‖u0‖ = 1 / 2 := by
        dsimp only [u0]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hp_pos.ne']
      let q : StandardHandle := (⟨u0, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.2)
      rw [Metric.mem_thickening_iff]
      refine ⟨handleToEuc4 q, ⟨q, hu0_n, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : handleToEuc4 p - handleToEuc4 q = euc2ProdToEuc4 ((p.1 : Euc 2) - u0, 0) := by
        ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4, q]
      rw [hsub]
      have hn : ‖euc2ProdToEuc4 ((p.1 : Euc 2) - u0, (0 : Euc 2))‖ = ‖(p.1 : Euc 2) - u0‖ := by
        have hsq : ‖euc2ProdToEuc4 ((p.1 : Euc 2) - u0, (0 : Euc 2))‖ ^ 2 = ‖(p.1 : Euc 2) - u0‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (euc2ProdToEuc4 ((p.1 : Euc 2) - u0, (0 : Euc 2))), norm_nonneg ((p.1 : Euc 2) - u0)]
      have hdiff : (p.1 : Euc 2) - u0 = ((‖(p.1 : Euc 2)‖ - 1 / 2) / ‖(p.1 : Euc 2)‖) • (p.1 : Euc 2) := by
        dsimp only [u0]; rw [sub_div, div_self hp_pos.ne', sub_smul, one_smul]
      rw [hn, hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hp_pos, div_mul_cancel₀ _ hp_pos.ne']
      have hle : r_inj ≤ r_thk / 2 := min_le_right _ _
      rw [abs_lt]; constructor <;> linarith [hp.1, hp.2]
    rw [← M_B.disc.extMap_eq p₁, ← M_B.disc.extMap_eq p₂] at hEq
    exact isEmbedding_handleToEuc4.injective (hrthk_inj (hmem_thk p₁ hp₁) (hmem_thk p₂ hp₂) hEq)
  -- Step 3: Pick `r₀ < min (min r_snd r_inj) r_want` clearing `Z_ext ∪ Z_MB_for ∪ M_B.core '' {‖u‖ ≤ 1/2 - r_inj}`
  -- on `{1/2 - r₀ ≤ ‖u‖ ≤ 1, w 1 = 0}`!
  let K_core_in : Set M := M_B.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r_inj}
  have hKcore_cl : IsClosed K_core_in :=
    ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image M_B.disc.core.continuous).isClosed
  have hOuter_core_in : Disjoint
      (M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
      K_core_in := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨u, hu, huEq⟩
    change ‖(u : Euc 2)‖ ≤ 1 / 2 - r_inj at hu
    exact Set.disjoint_left.mp hInner_ns ⟨u, lt_of_le_of_lt hu (by linarith), rfl⟩
      (huEq ▸ hSlab_sub_ns ⟨p, hp, rfl⟩)
  let Z_col_avoid : Set M := Z_ext ∪ Z_MB_for ∪ K_core_in
  have hZcol_cl : IsClosed Z_col_avoid := (hZext_cl.union hZfor_cl).union hKcore_cl
  have hOuter_col : Disjoint
      (M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
      Z_col_avoid :=
    (hOuter_ext.union_right hOuter_for).union_right hOuter_core_in
  have hr_col_ex : ∃ r_col : ℝ, 0 < r_col ∧
      Disjoint (M_B.disc.framing '' {p : StandardHandle | 1 / 2 - r_col ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
        Z_col_avoid := by
    let S_bad : Set StandardHandle :=
      {p : StandardHandle | (p.2 : Euc 2) 1 = 0 ∧ M_B.disc.framing p ∈ Z_col_avoid}
    have hSbad_cpt : IsCompact S_bad :=
      ((isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const).inter
          (hZcol_cl.preimage M_B.disc.framing.continuous)).isCompact
    by_cases hne : S_bad.Nonempty
    · obtain ⟨pmax, hpmax, hmax⟩ := hSbad_cpt.exists_isMaxOn hne
        ((continuous_subtype_val.comp continuous_fst).norm).continuousOn
      have hp_lt : ‖(pmax.1 : Euc 2)‖ < 1 / 2 := by
        by_contra hge; push Not at hge
        exact Set.disjoint_left.mp hOuter_col ⟨pmax, ⟨hge, hpmax.1⟩, rfl⟩ hpmax.2
      refine ⟨(1 / 2 - ‖(pmax.1 : Euc 2)‖) / 2, by linarith, Set.disjoint_left.mpr ?_⟩
      rintro _ ⟨p, hp, rfl⟩ hZ
      have hle := hmax ⟨hp.2, hZ⟩
      change ‖(p.1 : Euc 2)‖ ≤ ‖(pmax.1 : Euc 2)‖ at hle
      linarith [hp.1]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 8, by norm_num, Set.disjoint_left.mpr ?_⟩
      rintro _ ⟨p, hp, rfl⟩ hZ
      have hmem : p ∈ S_bad := ⟨hp.2, hZ⟩
      rw [hne] at hmem; exact hmem
  obtain ⟨r_col, hrcol_pos, hCol_disj⟩ := hr_col_ex
  let r₀ : ℝ := min (min r_snd (r_inj / 2)) (min r_col r_want)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hrsnd0 (half_pos hrinj_pos)) (lt_min hrcol_pos hrw)
  have hr₀_le_snd : r₀ ≤ r_snd := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_lt_inj : r₀ < r_inj := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hrinj_pos)
  have hr₀_le_col : r₀ ≤ r_col := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_le_want : r₀ ≤ r_want := (min_le_right _ _).trans (min_le_right _ _)
  -- Step 4: Now pick `ρ_th ∈ (0, min 1 ρ_want]` clearing `Z_ext ∪ Z_ns` on `{‖u‖ ≤ 1/2 - r₀}` AND clearing
  -- the compact collar image `K_col_in` on `{‖u‖ ≤ 1/2 - r_inj}`!
  let K_col_in : Set M := M_B.disc.framing ''
    {p : StandardHandle | 1 / 2 - r₀ ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ (p.2 : Euc 2) 1 = 0}
  have hKcol_cl : IsClosed K_col_in := by
    have hcl : IsClosed {p : StandardHandle | 1 / 2 - r₀ ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ (p.2 : Euc 2) 1 = 0} :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
          (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd)) continuous_const))
    exact (hcl.isCompact.image M_B.disc.framing.continuous).isClosed
  have hKcol_disj_core : Disjoint K_core_in K_col_in := by
    refine (hCol_disj.mono ?_ fun _ hx => Or.inr hx).symm
    exact Set.image_mono fun p hp => ⟨by linarith [hp.1, hr₀_le_col], hp.2.2⟩
  -- Helper: given closed `Z` disjoint from `M_B.disc.core '' {‖u‖ ≤ r_b}`, get `ρ > 0` so `{‖u‖ ≤ r_b, ‖w‖ ≤ ρ}` avoids `Z`
  have hThin_rad : ∀ (r_b : ℝ) (Z : Set M), IsClosed Z →
      Disjoint (M_B.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_b}) Z →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ r_b → ‖(p.2 : Euc 2)‖ ≤ ρ →
        M_B.disc.framing p ∉ Z := by
    intro r_b Z hZ_cl hDisj
    let S_z : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ r_b ∧ M_B.disc.framing p ∈ Z}
    have hSz_cpt : IsCompact S_z :=
      ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
        (hZ_cl.preimage M_B.disc.framing.continuous)).isCompact
    by_cases hne : S_z.Nonempty
    · obtain ⟨pmin, hpmin, hmin⟩ := hSz_cpt.exists_isMinOn hne
        ((continuous_subtype_val.comp continuous_snd).norm).continuousOn
      have hv_pos : 0 < ‖(pmin.2 : Euc 2)‖ := by
        refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
        have hv0 : (pmin.2 : Euc 2) = 0 := norm_eq_zero.mp h0.symm
        have hp_eq : pmin = (pmin.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hv0)
        exact Set.disjoint_left.mp hDisj ⟨pmin.1, hpmin.1, rfl⟩ (hp_eq ▸ hpmin.2)
      refine ⟨min 1 (‖(pmin.2 : Euc 2)‖ / 2), lt_min zero_lt_one (half_pos hv_pos), min_le_left _ _,
        fun p hp1 hp2 hpZ => ?_⟩
      have hge := hmin ⟨hp1, hpZ⟩
      have hlt : ‖(p.2 : Euc 2)‖ < ‖(pmin.2 : Euc 2)‖ :=
        lt_of_le_of_lt (hp2.trans (min_le_right _ _)) (by linarith)
      exact not_lt_of_ge hge hlt
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, le_rfl, fun p hp1 _ hpZ => ?_⟩
      have hmem : p ∈ S_z := ⟨hp1, hpZ⟩; rw [hne] at hmem; exact hmem
  obtain ⟨ρ_extns, hρextns0, _, hρextns_cl⟩ := hThin_rad (1 / 2 - r₀) (Z_ext ∪ Z_ns) (hZext_cl.union hZns_cl)
    (Disjoint.union_right (hCore_ext.mono_left (Set.image_subset_range _ _))
      (hInner_ns.mono_left (Set.image_mono fun (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀) =>
        show ‖(u : Euc 2)‖ < 1 / 2 by linarith)))
  obtain ⟨ρ_col, hρcol0, _, hρcol_cl⟩ := hThin_rad (1 / 2 - r_inj) K_col_in hKcol_cl hKcol_disj_core
  let ρ_th : ℝ := min (min 1 ρ_want) (min ρ_extns ρ_col)
  have hρth_pos : 0 < ρ_th := lt_min (lt_min zero_lt_one hρw) (lt_min hρextns0 hρcol0)
  have hρth_le_want : ρ_th ≤ min 1 ρ_want := min_le_left _ _
  have hρth_le1 : ρ_th ≤ 1 := hρth_le_want.trans (min_le_left _ _)
  have hρth_le_extns : ρ_th ≤ ρ_extns := (min_le_right _ _).trans (min_le_left _ _)
  have hρth_le_col : ρ_th ≤ ρ_col := (min_le_right _ _).trans (min_le_right _ _)
  let a : ℝ := 1 / 2 - r₀ / 2
  have ha0 : 0 < a := by dsimp only [a]; linarith
  have ha1 : a < 1 / 2 := by dsimp only [a]; linarith
  let M_B' := M_B.thinHalfCollar_v5 hρth_pos hρth_le1 ha0 ha1
  let w_in (s : Bool) : ClosedD2 :=
    ⟨WithLp.toLp 2 ![if s then ρ_th / 2 else -(ρ_th / 2), 0], by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![if s then ρ_th / 2 else -(ρ_th / 2), 0] : Euc 2)‖ ^ 2 = (ρ_th / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; cases s <;> simp [Real.norm_eq_abs, abs_of_pos hρth_pos]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![if s then ρ_th / 2 else -(ρ_th / 2), 0] : Euc 2)]⟩
  have hw_in_norm (s : Bool) : ‖(w_in s : Euc 2)‖ = ρ_th / 2 := by
    have hsq : ‖(w_in s : Euc 2)‖ ^ 2 = (ρ_th / 2) ^ 2 := by
      dsimp only [w_in]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; cases s <;> simp [Real.norm_eq_abs, abs_of_pos hρth_pos]
    nlinarith [norm_nonneg (w_in s : Euc 2)]
  have hExact_inner_h : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
      M_B'.disc.framing (u, swarmContractionOffset s) = M_B.disc.framing (u, w_in s) := by
    intro s u hu
    have hsc : thinNormalScale ρ_th (2 * a) (2 * ‖(u : Euc 2)‖) = ρ_th :=
      thinNormalScale_eq_rho (by dsimp only [a]; linarith) (by dsimp only [a]; linarith)
    change M_B.disc.framing (u, _) = M_B.disc.framing (u, w_in s)
    congr 1; refine Prod.ext rfl (Subtype.ext ?_)
    ext i; fin_cases i
    · change thinNormalScale ρ_th (2 * a) (2 * ‖(u : Euc 2)‖) * (swarmContractionOffset s : Euc 2) 0 = _
      rw [hsc]; cases s <;> simp [w_in, swarmContractionOffset] <;> ring
    · change thinNormalScale ρ_th (2 * a) (2 * ‖(u : Euc 2)‖) * (swarmContractionOffset s : Euc 2) 1 = _
      rw [hsc]; cases s <;> simp [w_in, swarmContractionOffset]
  have hExact_inner : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
      M_B'.disc.framing (u, swarmContractionOffset s) =
        discOffsetCore4D M_B.disc (WithLp.toLp 2 ![if s then ρ_th / 2 else -(ρ_th / 2), 0]) u.1 := fun s u hu =>
    (hExact_inner_h s u hu).trans (M_B.disc.extMap_eq (u, w_in s)).symm
  refine ⟨M_B', r₀, r_inj, ρ_th, hr₀_pos, hr₀_lt_inj, hrinj_lt, hr₀_le_want, hρth_pos, hρth_le_want,
    fun p hp => (M_B.thinHalfCollar_eq_of_half_v5 hρth_pos hρth_le1 ha0 ha1 p hp).trans (hCollar p hp),
    M_B.thinHalfCollar_range_subset_v5 hρth_pos hρth_le1 ha0 ha1, ?_, hExact_inner, ?_, ?_, hMB_inj_ann, ?_, ?_, ?_⟩
  · -- `Z_ext` avoidance on the whole sheet
    intro s; rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hZ
    dsimp only at hZ
    by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀
    · rw [hExact_inner_h s u hu] at hZ
      exact hρextns_cl (u, w_in s) hu (by rw [hw_in_norm s]; linarith) (Or.inl hZ)
    · push Not at hu
      let sc : ℝ := thinNormalScale ρ_th (2 * a) (2 * ‖(u : Euc 2)‖)
      have hsc0 : 0 ≤ sc := le_trans hρth_pos.le (thinNormalScale_bounds hρth_le1 _).1
      have hsc1 : sc ≤ 1 := (thinNormalScale_bounds hρth_le1 _).2
      let q : StandardHandle := (u, ⟨sc • (swarmContractionOffset s).1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hsc0]
        nlinarith [mem_closedBall_zero_iff.mp (swarmContractionOffset s).2]⟩)
      have hq_mem : q ∈ {p : StandardHandle | 1 / 2 - r_col ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
        ⟨by change 1 / 2 - r_col ≤ ‖(u : Euc 2)‖; linarith,
         by change (sc • (swarmContractionOffset s : Euc 2)) 1 = 0; simp [PiLp.smul_apply, swarmContractionOffset]⟩
      exact Set.disjoint_left.mp hCol_disj ⟨q, hq_mem, rfl⟩ (Or.inl (Or.inl hZ))
  · -- `Z_ns` avoidance on `{‖u‖ ≤ 1/2 - r₀}`
    intro s u hu hZ
    rw [hExact_inner_h s u hu] at hZ
    exact hρextns_cl (u, w_in s) hu (by rw [hw_in_norm s]; linarith) (Or.inr hZ)
  · -- Inner-collar `‖z₂‖ < 63/128`
    intro s u huge hult
    let sc : ℝ := thinNormalScale ρ_th (2 * a) (2 * ‖(u : Euc 2)‖)
    have hsc_pos : 0 < sc := lt_of_lt_of_le hρth_pos (thinNormalScale_bounds hρth_le1 _).1
    have hsc_le1 : sc ≤ 1 := (thinNormalScale_bounds hρth_le1 _).2
    let t : ℝ := sc * (if s then (1 / 2 : ℝ) else -(1 / 2))
    have ht : |t| ≤ 1 := by
      dsimp only [t]; rw [abs_mul, abs_of_pos hsc_pos]; cases s <;> simp <;> linarith
    have hpt : M_B'.disc.framing (u, swarmContractionOffset s) =
        M_B.disc.framing (u, ⟨WithLp.toLp 2 ![t, 0], by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖(WithLp.toLp 2 ![t, 0] : Euc 2)‖ ^ 2 = t ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_abs t, abs_nonneg t, norm_nonneg (WithLp.toLp 2 ![t, 0] : Euc 2)]⟩) := by
      change M_B.disc.framing (u, _) = M_B.disc.framing (u, _)
      congr 1; refine Prod.ext rfl (Subtype.ext ?_)
      ext i; fin_cases i
      · cases s <;> simp [t, sc, swarmContractionOffset, PiLp.smul_apply]
      · cases s <;> simp [swarmContractionOffset, PiLp.smul_apply]
    rw [hpt]
    exact hInner_snd u t ht (by linarith) hult
  · -- `Z_MB_for` avoidance on `{1/2 - r₀ ≤ ‖u‖ ≤ 1, w 1 = 0}`
    exact hCol_disj.mono
      (Set.image_mono fun (p : StandardHandle) hp =>
        show 1 / 2 - r_col ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0 from
          ⟨by linarith [hp.1, hr₀_le_col], hp.2.2⟩)
      fun _ hx => Or.inl (Or.inr hx)
  · -- Collar-vs-inner disjointness
    rw [Set.disjoint_left]; rintro _ hK ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact hρcol_cl p hp1 (hp2.trans hρth_le_col) hK
  · -- Collar signed `t` representation
    intro s u _ _
    let sc : ℝ := thinNormalScale ρ_th (2 * a) (2 * ‖(u : Euc 2)‖)
    have hsc_pos : 0 < sc := lt_of_lt_of_le hρth_pos (thinNormalScale_bounds hρth_le1 _).1
    have hsc_le1 : sc ≤ 1 := (thinNormalScale_bounds hρth_le1 _).2
    let t : ℝ := sc * (if s then (1 / 2 : ℝ) else -(1 / 2))
    have ht_half : |t| ≤ 1 / 2 := by
      dsimp only [t]; rw [abs_mul, abs_of_pos hsc_pos]; cases s <;> simp <;> linarith
    refine ⟨t, by cases s <;> simp [t] <;> linarith, ht_half, ?_⟩
    have hpt : M_B'.disc.framing (u, swarmContractionOffset s) =
        M_B.disc.framing (u, ⟨WithLp.toLp 2 ![t, 0], by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖(WithLp.toLp 2 ![t, 0] : Euc 2)‖ ^ 2 = t ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_abs t, abs_nonneg t, norm_nonneg (WithLp.toLp 2 ![t, 0] : Euc 2)]⟩) := by
      change M_B.disc.framing (u, _) = M_B.disc.framing (u, _)
      congr 1; refine Prod.ext rfl (Subtype.ext ?_)
      ext i; fin_cases i
      · cases s <;> simp [t, sc, swarmContractionOffset, PiLp.smul_apply]
      · cases s <;> simp [swarmContractionOffset, PiLp.smul_apply]
    exact hpt.trans (M_B.disc.extMap_eq _).symm

end OneStepExactThin

#print axioms bdyV2_v0ChartPush_joint_contMDiff
#print axioms bdyV2_v0ChartPush_transverse_stability
#print axioms bdyV2_exists_open_nbhd_hasControlDiameter_third
#print axioms bdyV2_controlled_fill_stable_third
#print axioms bdyV2_swarmBlendNeckShifted_injOn_neck
#print axioms bdyV2_sphereS2_mem_neck_or_cap
#print axioms bdyV2_exists_capB_oneStep_exactThin

end Poincare4DModern.Core
