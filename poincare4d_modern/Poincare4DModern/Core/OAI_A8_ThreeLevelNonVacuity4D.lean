import Poincare4DModern.Core.OAI_A8_ThreeLevelP1CBridge4D
import Poincare4DModern.Core.OAI_P1C_CornerModelCollar4D
import Poincare4DModern.Core.OAI_P1C_PositiveStageInsert4D
import Poincare4DModern.Core.OAI_P1C_PreparedDomainNonVacuity4D
import OAI.DifferentialTopology.Handles.CornerTori
import OAI.DifferentialTopology.Handles.PuncturedSquares
import OAI.DifferentialTopology.Handles.Meridians

/-!
# W2-A8 Continuation 1 — Module 4: Positive-Genus Decision 8/9 Non-Vacuity Witness

Constructs a concrete positive-genus 3-level `[.uncapped, .uncapped, .partiallyCapped]` OAI tower
family `G : TowerFamily Unit p1cCornerRegion` with **`Nonempty G.Terminal`** (positive genus at
ALL three levels!) that simultaneously inhabits:
1. ALL FIVE exact hypotheses of `P1CSecondLayerSeparated` (`OAI_P1C_SecondLayer4D.lean:25`),
2. P1C's Decision-15 `P1CPreparedRootTorusGeometry G` (upgrading P1C's witness to strictly positive
   genus `Nonempty G.Terminal`!), AND
3. Produces an unconditional 4-level `OAIInwardTowerChart complexTwoSpace` (`HasLevels Tower.cappingPattern`)
   inside `p1cCornerRegion` via `exists_inwardTowerCharts_of_preparedRootTori_A8`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open OAI.DifferentialTopology
open OAI.DifferentialTopology.Handles
open scoped Topology ContDiff

/-! ## Section 1: Explicit trivial meridian & `ExteriorCondition` in `p1cCornerRegion` -/

section CornerTrivialMeridian

private lemma zero_not_mem_p1cCornerRegion_A8 : (0 : complexTwoSpace) ∉ p1cCornerRegion :=
  fun h => h (Or.inl ⟨rfl, rfl, le_rfl⟩)

private lemma mem_p1cCornerRegion_of_pos_re_A8 {z : complexTwoSpace}
    (h1 : 0 < z.1.re) (h2 : 0 < z.2.re) : z ∈ p1cCornerRegion := by
  intro hray
  rcases hray with ⟨h2z, _, _⟩ | ⟨h1z, _, _⟩
  · rw [h2z] at h2; simp at h2
  · rw [h1z] at h1; simp at h1

private lemma positiveRays_iff_pos_real_A8 {x : complexTwoSpace}
    (hx1 : 0 < ‖x.1‖) (hx2 : 0 < ‖x.2‖) :
    PositiveRays x ↔ x.1.im = 0 ∧ x.2.im = 0 ∧ 0 < x.1.re ∧ 0 < x.2.re := by
  have h1 (z : ℂ) (hz : 0 < ‖z‖) : radialDirection z = (1 : unitCircle) ↔ z.im = 0 ∧ 0 < z.re := by
    constructor
    · intro h
      have he := scale_radialDirection z
      rw [h] at he
      have hr := congrArg Complex.re he
      have hi := congrArg Complex.im he
      simp at hr hi
      exact ⟨hi.symm, by linarith⟩
    · rintro ⟨hi, hr⟩
      have he : z = z.re • (1 : ℂ) := Complex.ext (by simp) (by simp [hi])
      nth_rw 1 [he]
      rw [radialDirection_smul hr]
      exact radialDirection_at (1 : unitCircle)
  rw [PositiveRays, h1 x.1 hx1, h1 x.2 hx2]
  tauto

private lemma p1cCornerCollar_mem_coords_A8 {x : complexTwoSpace}
    (hx : x ∈ p1cCornerCollar.support) :
    x.1.im = 0 ∧ x.2.im = 0 ∧ 0 < x.1.re ∧ 0 < x.2.re := by
  have hV : x ∈ p1cCornerRegion := hx.1
  have hi1 : x.1.im = 0 := hx.2.1.1.1.1
  have hi2 : x.2.im = 0 := hx.2.1.1.1.2
  have hr1 : 0 ≤ x.1.re := hx.2.1.1.2
  have hr2 : 0 ≤ x.2.re := hx.2.1.2
  refine ⟨hi1, hi2, ?_, ?_⟩
  · apply lt_of_le_of_ne hr1
    intro h0
    exact hV (Or.inr ⟨Complex.ext h0.symm hi1, hi2, hr2⟩)
  · apply lt_of_le_of_ne hr2
    intro h0
    exact hV (Or.inl ⟨Complex.ext h0.symm hi2, hi1, hr1⟩)

/-- **Explicit trivial meridian in `p1cCornerRegion` for ANY tower on `p1cCornerCollar`**:
Near the deleted corner `(0, 0)`, the compact tower support stays outside `ball 0 ε`, while
`p1cCornerCollar_condition` identifies the collar with `PositiveRays` on `0 < ‖x.1‖ < r₀ ∧ 0 < ‖x.2‖ < r₀`.
A small transverse imaginary square around `(r/2, r/2)` contracts via an explicit 2-step linear
homotopy to `(-r/2, r/2)` inside `ball 0 ε ∩ (p1cCornerRegion \ p1cCornerCollar.support)`. -/
theorem hasTrivialMeridian_p1cCorner_of_collar_A8
    (G : TowerFamily Unit p1cCornerRegion)
    (hcol : (G ()).collar = p1cCornerCollar) :
    ∃ x ∈ (G ()).collar.interiorSupport, HasTrivialMeridian p1cCornerRegion G.support x := by
  have hG_supp_eq : G.support = p1cCornerCollar.support ∪ (G ()).tower.support := by
    change (⋃ _ : Unit, (G ()).support) = _
    rw [iUnion_const, CollaredTower.support, hcol]
  have hT_comp : IsCompact (G ()).tower.support := (G ()).tower.compact_support
  have hT_sub : (G ()).tower.support ⊆ p1cCornerRegion :=
    (G ()).image.trans (G ()).support_subset_ambient
  have h0_not_T : (0 : complexTwoSpace) ∉ (G ()).tower.support :=
    fun h => zero_not_mem_p1cCornerRegion_A8 (hT_sub h)
  obtain ⟨ε, hε, hε_T⟩ := Metric.mem_nhds_iff.mp (hT_comp.isClosed.isOpen_compl.mem_nhds h0_not_T)
  -- Extract an explicit radius `r₀ > 0` from public `p1cCornerCollar_condition.1`!
  have hcond_ev := (p1cCornerCollar_condition.1).and self_mem_nhdsWithin
  obtain ⟨r₀, hcond_r₀, hr₀_pos⟩ := hcond_ev.exists
  have hr₀ : (0 : ℝ) < r₀ := hr₀_pos
  obtain ⟨_, hbox_r₀⟩ := hcond_r₀ ()
  let r : ℝ := min (r₀ / 2) (ε / 2)
  have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hε)
  have hr_r₀ : 2 * r ≤ r₀ := by linarith [min_le_left (r₀ / 2) (ε / 2)]
  have hr_ε : 2 * r ≤ ε := by linarith [min_le_right (r₀ / 2) (ε / 2)]
  let x₀ : complexTwoSpace := (((r / 2 : ℝ) : ℂ), ((r / 2 : ℝ) : ℂ))
  have hx₀_norm : ‖x₀.1‖ = r / 2 := by
    change ‖((r / 2 : ℝ) : ℂ)‖ = r / 2
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hx₀_punct : x₀ ∈ puncturedBidisk r₀ := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hx₀_norm]; linarith
    · rw [hx₀_norm]; linarith
    · change 0 < ‖x₀.1‖; rw [hx₀_norm]; linarith
    · change ‖x₀.1‖ < r₀; rw [hx₀_norm]; linarith
  have hx₀_posRays : PositiveRays x₀ := by
    rw [positiveRays_iff_pos_real_A8 hx₀_punct.1.1 hx₀_punct.2.1]
    exact ⟨Complex.ofReal_im _, Complex.ofReal_im _,
      by change (((r / 2 : ℝ) : ℂ)).re > 0; rw [Complex.ofReal_re]; linarith,
      by change (((r / 2 : ℝ) : ℂ)).re > 0; rw [Complex.ofReal_re]; linarith⟩
  have hx₀_int : x₀ ∈ p1cCornerCollar.interiorSupport :=
    (hbox_r₀ x₀ hx₀_punct).2.2 hx₀_posRays
  -- Open neighborhood `B_loc` around `x₀` inside `ball 0 ε ∩ puncturedDiskBox r₀`.
  let B_loc : Set complexTwoSpace :=
    {x : complexTwoSpace | ‖x.1‖ < min r₀ ε ∧ ‖x.2‖ < min r₀ ε ∧ 0 < x.1.re ∧ 0 < x.2.re}
  have hB_open : IsOpen B_loc :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).inter
        ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
          (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))))
  have hx₀_B : x₀ ∈ B_loc := by
    refine ⟨?_, ?_, by simp [x₀]; linarith, by simp [x₀]; linarith⟩
    · rw [hx₀_norm]; exact lt_min (by linarith) (by linarith)
    · change ‖x₀.1‖ < min r₀ ε; rw [hx₀_norm]; exact lt_min (by linarith) (by linarith)
  have hB_iff : ∀ x ∈ B_loc, x ∈ G.support ↔ x.1.im = 0 ∧ x.2.im = 0 := by
    intro x hx
    have hx_ball : x ∈ ball (0 : complexTwoSpace) ε := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨hx.1.trans_le (min_le_right _ _), hx.2.1.trans_le (min_le_right _ _)⟩
    have hx_nT : x ∉ (G ()).tower.support := hε_T hx_ball
    rw [hG_supp_eq, mem_union, or_iff_left hx_nT]
    have hx1_pos : 0 < ‖x.1‖ := lt_of_lt_of_le hx.2.2.1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm x.1))
    have hx2_pos : 0 < ‖x.2‖ := lt_of_lt_of_le hx.2.2.2 (le_trans (le_abs_self _) (Complex.abs_re_le_norm x.2))
    have hx_p : x ∈ puncturedBidisk r₀ :=
      ⟨⟨hx1_pos, hx.1.trans_le (min_le_left _ _)⟩, ⟨hx2_pos, hx.2.1.trans_le (min_le_left _ _)⟩⟩
    have hiff := (hbox_r₀ x hx_p).2.1
    change x ∈ ⋃ _ : Unit, p1cCornerCollar.support ↔ PositiveRays x at hiff
    rw [iUnion_const, positiveRays_iff_pos_real_A8 hx1_pos hx2_pos] at hiff
    rw [hiff]
    exact ⟨fun ⟨h1, h2, _, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hx.2.2.1, hx.2.2.2⟩⟩
  -- `RegularSheetPoint G.support x₀`: swap `(z.im, w.re)` via a continuous linear involution!
  let swapCLE : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
    (show complexTwoSpace ≃ₗ[ℝ] complexTwoSpace from {
      toFun := fun p => (⟨p.1.re, p.2.re⟩, ⟨p.1.im, p.2.im⟩)
      invFun := fun p => (⟨p.1.re, p.2.re⟩, ⟨p.1.im, p.2.im⟩)
      left_inv := fun p => by ext <;> rfl
      right_inv := fun p => by ext <;> rfl
      map_add' := fun a b => by ext <;> rfl
      map_smul' := fun c a => by apply Prod.ext <;> apply Complex.ext <;> simp
    }).toContinuousLinearEquiv
  let z₀ : complexTwoSpace := (⟨r / 2, r / 2⟩, 0)
  have hswap_z₀ : swapCLE z₀ = x₀ := by
    apply Prod.ext <;> apply Complex.ext <;> simp [swapCLE, z₀, x₀]
  have h_reg : RegularSheetPoint G.support x₀ := by
    refine ⟨swapCLE, z₀, hswap_z₀, LocalDiffeoAt.lin swapCLE z₀, rfl, ?_⟩
    filter_upwards [swapCLE.continuous.continuousAt (hB_open.mem_nhds (hswap_z₀ ▸ hx₀_B))] with y hy
    rw [hB_iff _ hy]
    constructor
    · rintro ⟨h1, h2⟩; exact Complex.ext h1 h2
    · intro h2; exact ⟨by change y.2.re = 0; rw [h2]; rfl, by change y.2.im = 0; rw [h2]; rfl⟩
  -- Transverse square `f (u, v) = (⟨r/2, (r/4)*u⟩, ⟨r/2, (r/4)*v⟩)` with submersion `μ (z, w) = (z.im, w.im)`.
  let f : coordinatePlane → complexTwoSpace :=
    fun p => (⟨r / 2, (r / 4) * p.1⟩, ⟨r / 2, (r / 4) * p.2⟩)
  let μCLM : complexTwoSpace →L[ℝ] coordinatePlane :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
  have hf_eq_add : f = fun p =>
      (((r / 2 : ℝ) : ℂ) + (((r / 4) * p.1 : ℝ) : ℂ) * Complex.I,
       ((r / 2 : ℝ) : ℂ) + (((r / 4) * p.2 : ℝ) : ℂ) * Complex.I) := by
    funext p; apply Prod.ext <;> apply Complex.ext <;> simp [f]
  have hf_cont : Continuous f := by
    rw [hf_eq_add]
    exact Continuous.prodMk (by fun_prop) (by fun_prop)
  have hnorm_bound (a b : ℝ) (ha : |a| ≤ r / 2) (hb : |b| ≤ r / 8) :
      ‖(⟨a, b⟩ : ℂ)‖ < min r₀ ε := by
    have h1 : (⟨a, b⟩ : ℂ) = (a : ℝ) + (b : ℝ) * Complex.I := by apply Complex.ext <;> simp
    rw [h1]
    have hle : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ |a| + |b| := by
      calc ‖(a : ℂ) + (b : ℂ) * Complex.I‖
          ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |a| + |b| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
    exact lt_of_le_of_lt hle (lt_min (by linarith) (by linarith))
  have hf_mem_B : ∀ p ∈ centeredSquare, f p ∈ B_loc := by
    intro p hp
    rw [parameterSquare_eq, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hp
    have hp1 : |p.1| ≤ 1 / 2 := Real.norm_eq_abs p.1 ▸ hp.1
    have hp2 : |p.2| ≤ 1 / 2 := Real.norm_eq_abs p.2 ▸ hp.2
    have hb1 : |(r / 4) * p.1| ≤ r / 8 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < r / 4)]; nlinarith
    have hb2 : |(r / 4) * p.2| ≤ r / 8 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < r / 4)]; nlinarith
    exact ⟨hnorm_bound _ _ (by rw [abs_of_pos (by linarith : 0 < r / 2)]) hb1,
      hnorm_bound _ _ (by rw [abs_of_pos (by linarith : 0 < r / 2)]) hb2,
      by change 0 < r / 2; linarith, by change 0 < r / 2; linarith⟩
  have hf_smooth : SmoothAt f 0 := by
    have hcd : ContDiff ℝ ∞ f := by
      rw [hf_eq_add]
      have h1 : ContDiff ℝ ∞ (fun p : coordinatePlane =>
          ((r / 2 : ℝ) : ℂ) + (((r / 4) * p.1 : ℝ) : ℂ) * Complex.I) :=
        contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const)
      have h2 : ContDiff ℝ ∞ (fun p : coordinatePlane =>
          ((r / 2 : ℝ) : ℂ) + (((r / 4) * p.2 : ℝ) : ℂ) * Complex.I) :=
        contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const)
      exact h1.prodMk h2
    exact SmoothAt.of_contDiff hcd
  have hsq : TransverseSquare G.support x₀ f := by
    refine ⟨hf_cont.continuousOn, by apply Prod.ext <;> apply Complex.ext <;> simp [f, x₀], ?_, hf_smooth, ?_⟩
    · rintro p ⟨hp, hpne⟩ hmem
      have him := (hB_iff _ (hf_mem_B p hp)).mp hmem
      have h1 : p.1 = 0 := (mul_eq_zero.mp (him.1 : (r / 4) * p.1 = 0)).resolve_left (by linarith)
      have h2 : p.2 = 0 := (mul_eq_zero.mp (him.2 : (r / 4) * p.2 = 0)).resolve_left (by linarith)
      exact hpne (Prod.ext h1 h2)
    · refine ⟨μCLM, ?_, ?_⟩
      · refine ⟨SmoothAt.lin μCLM x₀, ?_, by apply Prod.ext <;> simp [μCLM, x₀], ?_⟩
        · intro ⟨a, b⟩ _
          rw [differential_lin]
          exact ⟨(⟨0, a⟩, ⟨0, b⟩), by apply Prod.ext <;> rfl⟩
        · filter_upwards [hB_open.mem_nhds hx₀_B] with y hy
          rw [mem_compl_iff, not_not, hB_iff y hy]
          exact ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h0 => ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩⟩
      · let scaleCLE : coordinatePlane ≃L[ℝ] coordinatePlane :=
          (show coordinatePlane ≃ₗ[ℝ] coordinatePlane from {
            toFun := fun p => ((r / 4) * p.1, (r / 4) * p.2)
            invFun := fun p => ((4 / r) * p.1, (4 / r) * p.2)
            left_inv := fun p => by apply Prod.ext <;> dsimp <;> field_simp
            right_inv := fun p => by apply Prod.ext <;> dsimp <;> field_simp
            map_add' := fun a b => by apply Prod.ext <;> dsimp <;> ring
            map_smul' := fun c a => by apply Prod.ext <;> dsimp <;> ring
          }).toContinuousLinearEquiv
        have hcomp : ⇑μCLM ∘ f = ⇑scaleCLE := by
          funext p; apply Prod.ext <;> rfl
        rw [hcomp]
        exact LocalDiffeoAt.lin scaleCLE 0
  have hf_maps_V : MapsTo f centeredSquare p1cCornerRegion := fun p hp =>
    mem_p1cCornerRegion_of_pos_re_A8 (hf_mem_B p hp).2.2.1 (hf_mem_B p hp).2.2.2
  have hkills : TransverseSquare.KillsMeridianAt (p1cCornerRegion \ G.support) f := by
    apply hsq.finiteDisjointSupports_trivialTransport hf_maps_V
    intro D _ H hH
    let S : Set coordinatePlane := punctureOrigin centeredSquare
    let g₁ : coordinatePlane → complexTwoSpace :=
      fun p => (⟨-(r / 2), (r / 4) * p.1⟩, ⟨r / 2, (r / 4) * p.2⟩)
    let c₀ : complexTwoSpace := (⟨-(r / 2), 0⟩, ⟨r / 2, 0⟩)
    have hmem_compl (z : complexTwoSpace) (hz1 : ‖z.1‖ < min r₀ ε) (hz2 : ‖z.2‖ < min r₀ ε)
        (hz2re : 0 < z.2.re) (hnot : z.1.re < 0 ∨ z.1.im ≠ 0 ∨ z.2.im ≠ 0) :
        z ∈ p1cCornerRegion \ G.support := by
      have hz_ball : z ∈ ball (0 : complexTwoSpace) ε := by
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
        exact ⟨hz1.trans_le (min_le_right _ _), hz2.trans_le (min_le_right _ _)⟩
      have hz_nT : z ∉ (G ()).tower.support := hε_T hz_ball
      have hz2_ne : z.2 ≠ 0 := fun h => by rw [h] at hz2re; simp at hz2re
      have hz_V : z ∈ p1cCornerRegion := by
        intro hray
        rcases hray with ⟨h2z, _, _⟩ | ⟨h1z, h2im, _⟩
        · exact hz2_ne h2z
        · rcases hnot with h1neg | h1im | h2im'
          · rw [h1z] at h1neg; simp at h1neg
          · rw [h1z] at h1im; exact h1im rfl
          · exact h2im' h2im
      refine ⟨hz_V, ?_⟩
      rw [hG_supp_eq, mem_union]
      rintro (hcol_mem | hT_mem)
      · obtain ⟨hi1, hi2, hr1, _⟩ := p1cCornerCollar_mem_coords_A8 hcol_mem
        rcases hnot with h1neg | h1im | h2im'
        · linarith
        · exact h1im hi1
        · exact h2im' hi2
      · exact hz_nT hT_mem
    have hH1 : HomotopicOn f g₁ S (p1cCornerRegion \ G.support) := by
      let v : ℝ × coordinatePlane → complexTwoSpace := fun q =>
        (⟨(1 - 2 * q.1) * (r / 2), (r / 4) * q.2.1⟩, ⟨r / 2, (r / 4) * q.2.2⟩)
      have hv_cont : Continuous v := by
        have heq : v = fun q =>
            ((((1 - 2 * q.1) * (r / 2) : ℝ) : ℂ) + (((r / 4) * q.2.1 : ℝ) : ℂ) * Complex.I,
             ((r / 2 : ℝ) : ℂ) + (((r / 4) * q.2.2 : ℝ) : ℂ) * Complex.I) := by
          funext q; apply Prod.ext <;> apply Complex.ext <;> simp [v]
        rw [heq]
        exact Continuous.prodMk (by fun_prop) (by fun_prop)
      refine ⟨v, hv_cont.continuousOn, ?_, ?_, ?_, fun _ _ _ _ h => h.elim⟩
      · rintro ⟨t, p⟩ ⟨⟨ht0, ht1⟩, hp, hpne⟩
        rw [parameterSquare_eq, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hp
        have hp1 : |p.1| ≤ 1 / 2 := Real.norm_eq_abs p.1 ▸ hp.1
        have hp2 : |p.2| ≤ 1 / 2 := Real.norm_eq_abs p.2 ▸ hp.2
        have ha : |(1 - 2 * t) * (r / 2)| ≤ r / 2 := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < r / 2)]
          have : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith
        have hb1 : |(r / 4) * p.1| ≤ r / 8 := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < r / 4)]; nlinarith
        have hb2 : |(r / 4) * p.2| ≤ r / 8 := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < r / 4)]; nlinarith
        apply hmem_compl _ (hnorm_bound _ _ ha hb1)
          (hnorm_bound _ _ (by rw [abs_of_pos (by linarith : 0 < r / 2)]) hb2)
          (by change 0 < r / 2; linarith)
        by_cases hz1 : p.1 = 0
        · have hz2 : p.2 ≠ 0 := fun h2 => hpne (Prod.ext hz1 h2)
          exact Or.inr (Or.inr (mul_ne_zero (by linarith) hz2))
        · exact Or.inr (Or.inl (mul_ne_zero (by linarith) hz1))
      · intro p _; apply Prod.ext <;> apply Complex.ext <;> simp [v, f]
      · intro p _; apply Prod.ext <;> apply Complex.ext <;> (simp [v, g₁]; try ring)
    have hH2 : HomotopicOn g₁ (fun _ => c₀) S (p1cCornerRegion \ G.support) := by
      let v : ℝ × coordinatePlane → complexTwoSpace := fun q =>
        (⟨-(r / 2), (1 - q.1) * ((r / 4) * q.2.1)⟩, ⟨r / 2, (1 - q.1) * ((r / 4) * q.2.2)⟩)
      have hv_cont : Continuous v := by
        have heq : v = fun q =>
            (((-(r / 2) : ℝ) : ℂ) + (((1 - q.1) * ((r / 4) * q.2.1) : ℝ) : ℂ) * Complex.I,
             ((r / 2 : ℝ) : ℂ) + (((1 - q.1) * ((r / 4) * q.2.2) : ℝ) : ℂ) * Complex.I) := by
          funext q; apply Prod.ext <;> apply Complex.ext <;> simp [v]
        rw [heq]
        exact Continuous.prodMk (by fun_prop) (by fun_prop)
      refine ⟨v, hv_cont.continuousOn, ?_, ?_, ?_, fun _ _ _ _ h => h.elim⟩
      · rintro ⟨t, p⟩ ⟨⟨ht0, ht1⟩, hp, _⟩
        rw [parameterSquare_eq, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hp
        have hp1 : |p.1| ≤ 1 / 2 := Real.norm_eq_abs p.1 ▸ hp.1
        have hp2 : |p.2| ≤ 1 / 2 := Real.norm_eq_abs p.2 ▸ hp.2
        have hb1 : |(1 - t) * ((r / 4) * p.1)| ≤ r / 8 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_pos (by linarith : 0 < r / 4)]
          have : (r / 4) * |p.1| ≤ r / 8 := by nlinarith
          nlinarith [abs_nonneg p.1]
        have hb2 : |(1 - t) * ((r / 4) * p.2)| ≤ r / 8 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_pos (by linarith : 0 < r / 4)]
          have : (r / 4) * |p.2| ≤ r / 8 := by nlinarith
          nlinarith [abs_nonneg p.2]
        exact hmem_compl _
          (hnorm_bound _ _ (by rw [abs_neg, abs_of_pos (by linarith : 0 < r / 2)]) hb1)
          (hnorm_bound _ _ (by rw [abs_of_pos (by linarith : 0 < r / 2)]) hb2)
          (by change 0 < r / 2; linarith) (Or.inl (by change -(r / 2) < 0; linarith))
      · intro p _; apply Prod.ext <;> apply Complex.ext <;> simp [v, g₁]
      · intro p _; apply Prod.ext <;> apply Complex.ext <;> simp [v, c₀]
    have hperim := square_crossing.admissibleBoundary.compactOpenNhds
    have hc₀_mem : c₀ ∈ p1cCornerRegion \ G.support :=
      hmem_compl c₀
        (hnorm_bound _ _ (by rw [abs_neg, abs_of_pos (by linarith : 0 < r / 2)]) (by simp; linarith))
        (hnorm_bound _ _ (by rw [abs_of_pos (by linarith : 0 < r / 2)]) (by simp; linarith))
        (by change 0 < r / 2; linarith) (Or.inl (by change -(r / 2) < 0; linarith))
    exact hH.homotopicOn (hH1.trans hH2) hperim (by simp) (hH.const c₀ hc₀_mem)
  refine ⟨x₀, hcol ▸ hx₀_int, ?_⟩
  exact hsq.trivialMeridian
    (p1cCornerRegion_isOpen.mem_nhds (mem_p1cCornerRegion_of_pos_re_A8
      (by simp [x₀]; linarith) (by simp [x₀]; linarith)))
    hf_maps_V h_reg hkills

/-- Every `G : TowerFamily Unit p1cCornerRegion` on `p1cCornerCollar` automatically satisfies
`G.ExteriorCondition ∅` (via `hasTrivialMeridian_p1cCorner_of_collar_A8` + `CapCondition.pulls`). -/
theorem exteriorCondition_p1cCorner_of_collar_A8
    (G : TowerFamily Unit p1cCornerRegion)
    (hcol : (G ()).collar = p1cCornerCollar) :
    G.ExteriorCondition ∅ := by
  have hpw : G.PairwiseDisjoint := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
  obtain ⟨x₀, hx₀_col, hx₀_mer⟩ := hasTrivialMeridian_p1cCorner_of_collar_A8 G hcol
  refine ⟨hpw, by simpa using p1cCornerRegion_isOpen, disjoint_empty _,
    fun K hK _ => ⟨p1cCornerRegion, p1cCornerRegion_isOpen, hK.trans G.support_subset_ambient,
      Subset.rfl, p1cCornerRegion_inessential⟩, ?_⟩
  rw [sdiff_empty]
  exact hpw.propagates.pulls p1cCornerRegion_isOpen (G.proper p1cCornerRegion_isOpen)
    G.support_subset_ambient (fun i => by
      cases i
      exact ⟨x₀, hx₀_mer, hx₀_col⟩)

end CornerTrivialMeridian

/-! ## Section 2: Positive-genus level extension & Decision 8/9 non-vacuity witness -/

section PositiveGenusWitness

/-- Any genus-0 (`sites = ∅`) `TowerStage m` defines a framed embedded disk `DiffeoOn`
`zeroSlice closedUnitDisk` with `HasNullFrameLoop` and interior image `⊆ r.interiorSupport`. -/
private lemma emptySites_stage_disk_A8 {m : StageType} (r : TowerStage m)
    (hempty : r.surface.sites.sites = ∅) :
    DiffeoOn r.surface.attachingBoundary.chart (zeroSlice closedUnitDisk) ∧
    HasNullFrameLoop r.surface.attachingBoundary.chart ∧
    r.surface.attachingBoundary.chart '' zeroSlice (ball (0 : ℂ) 1) ⊆ r.interiorSupport := by
  have hpunct : r.surface.sites.puncturedDisk = closedUnitDisk := by
    simp [HandleSites.puncturedDisk, HandleSites.puncturedPlane, HandleSites.remainingPlane, hempty]
  have hd : DiffeoOn r.surface.attachingBoundary.chart (zeroSlice closedUnitDisk) := by
    rw [r.surface.attachingBoundary_eq]
    exact (hpunct ▸ r.surface.sites.thickenedBase_diffeoOn).join r.surface.diffeoOn
      (hpunct ▸ r.surface.sites.thickenedBase_maps)
  refine ⟨hd, r.surface.boundaryFraming, ?_⟩
  rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
  have hw0 : w = 0 := hw; subst hw0
  have hmem_im : r.surface.attachingBoundary.chart (z, 0) ∈ r.surface.image := by
    rw [r.surface.attachingBoundary_eq, r.surface.image_eq]
    exact mem_image_of_mem _ ((hpunct ▸ r.surface.sites.thickenedBase_maps) ⟨ball_subset_closedBall hz, rfl⟩)
  have hnot_bdy : r.surface.attachingBoundary.chart (z, 0) ∉ r.surface.attachingBoundary.support := by
    rintro ⟨y, hy, hEq⟩
    have hy_in : y ∈ zeroSlice closedUnitDisk := by
      have hy' : y ∈ zeroSlice unitCircleSet := zeroSlice_unitCircleSet.symm ▸ hy
      exact zeroSlice_mono (fun _ h => by
        rw [mem_closedUnitDisk_iff]; exact (mem_sphere_zero_iff_norm.mp h).le) hy'
    have hEq' := hd.injOn hy_in ⟨ball_subset_closedBall hz, rfl⟩ hEq
    subst hEq'
    have h1 : ‖z‖ = 1 := (attachingCircle_iff.mp hy).1
    exact (mem_ball_zero_iff.mp hz).ne h1
  exact Or.inl ⟨hmem_im, hnot_bdy⟩

/-- Helper: extending a tower with nonempty terminal set by children with nonempty terminal sets
yields a tower with nonempty terminal set. -/
private lemma nonempty_terminal_extend_A8 :
    ∀ (x : Tower) (a : x.Terminal → Tower),
      Nonempty x.Terminal → (∀ j, Nonempty (a j).Terminal) →
      Nonempty (x.extend a).Terminal
  | .terminal _, a, _, ha => ha ()
  | .attach _ h, a, ⟨⟨i, j⟩⟩, ha => by
    obtain ⟨t⟩ := nonempty_terminal_extend_A8 (h i) (fun j' => a ⟨i, j'⟩) ⟨j⟩ (fun j' => ha ⟨i, j'⟩)
    exact ⟨⟨i, t⟩⟩

/-- Extend any `G : TowerFamily Unit p1cCornerRegion` on `p1cCornerCollar` with `HasLevels l`
and `Nonempty G.Terminal` by ONE strictly positive-genus level `m` (preserving `p1cCornerCollar`
and producing `Nonempty G'.Terminal`!). -/
theorem extend_one_positive_level_p1cCorner_A8
    (G : TowerFamily Unit p1cCornerRegion)
    (hcol : (G ()).collar = p1cCornerCollar)
    {l : List StageType} (hl : ∀ i, (G i).tower.HasLevels l)
    (hne : Nonempty G.Terminal) (m : StageType) :
    ∃ G' : TowerFamily Unit p1cCornerRegion,
      (G' ()).collar = p1cCornerCollar ∧
      (∀ i, (G' i).tower.HasLevels (l ++ [m])) ∧
      Nonempty G'.Terminal := by
  classical
  have u : G.HasCollars p1cCornerCollarFamily := fun i => by cases i; exact hcol
  have g : G.ExteriorCondition ∅ := exteriorCondition_p1cCorner_of_collar_A8 G hcol
  have p := p1cCornerCollar_ambientTowerDomain
  obtain ⟨_, b, _⟩ := g.exists_diskFamily_disjoint p.openDomain
  obtain ⟨_, b, v⟩ := u.exists_terminalDisks_with_meridian_lifts p b (by simpa using g.liftsTransport)
  obtain ⟨_, _, d, c, f, _⟩ := b.exists_resolved_family g.inessential
    (b.supportConditions_cappedSupport p.openDomain) (u.finiteDisjointSupports p b v)
    (fun _ e => (mem_singleton_iff.mp e).symm ▸ by
      rw [sdiff_empty]; exact ⟨Subset.rfl, fun _ _ => id⟩) m
  have hex_st (j : G.Terminal) :
      ∃ st : TowerStage m,
        SameBoundaryGerm st.surface.attachingBoundary.chart (G.terminalBoundary j).chart ∧
        st.interiorSupport ⊆ (d j).interiorSupport := by
    obtain ⟨st, kid, hEq, _⟩ := Tower.exists_attachment_of_depth_cons (f j)
    have hcg := c.compatible j
    rw [hEq] at hcg
    refine ⟨st, hcg, ?_⟩
    rw [st.interiorSupport_eq, Tower.interiorSupport, hEq]
    exact sdiff_subset_sdiff_left subset_union_left
  choose st hst_germ hst_int using hex_st
  have hB_closed : IsClosed (p1cCornerRegion \ G.support)ᶜ :=
    (G.proper p1cCornerRegion_isOpen).isClosed_compl
  have hA_B (j : G.Terminal) : Disjoint (st j).interiorSupport (p1cCornerRegion \ G.support)ᶜ :=
    disjoint_compl_right_iff_subset.mpr ((hst_int j).trans (c.avoidsBase j))
  have hA_AA (j₁ j₂ : G.Terminal) (hne_j : j₁ ≠ j₂) :
      Disjoint (closure (st j₁).interiorSupport) (st j₂).interiorSupport := by
    have hcl : closure (st j₁).interiorSupport ⊆ (st j₁).support :=
      closure_minimal (st j₁).nostrict (st j₁).compact_support.isClosed
    refine (disjoint_left.mpr ?_).mono_left hcl
    intro x hx₁ hx₂
    by_cases hxb : x ∈ (st j₁).surface.attachingBoundary.support
    · rw [(hst_germ j₁).framedCircle_image_eq] at hxb
      exact (c.avoidsBase j₂ (hst_int j₂ hx₂)).2 (G.outlet_subset j₁ hxb)
    · exact disjoint_left.mp (c.pairwiseDisjoint hne_j)
        (hst_int j₁ ((st j₁).interiorSupport_eq.symm ▸ ⟨hx₁, hxb⟩)) (hst_int j₂ hx₂)
  obtain ⟨U, hU_open, hU_sub, hU_disj_B, hU_pw⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hB_closed (fun j => (st j).interiorSupport) hA_B hA_AA
  have hex_pos (j : G.Terminal) :
      ∃ st' : TowerStage m,
        SameBoundaryGerm st'.surface.attachingBoundary.chart (G.terminalBoundary j).chart ∧
        st'.interiorSupport ⊆ U j ∧
        st'.surface.sites.sites.Nonempty := by
    by_cases hne_s : (st j).surface.sites.sites.Nonempty
    · exact ⟨st j, hst_germ j, hU_sub j, hne_s⟩
    · have hempty : (st j).surface.sites.sites = ∅ := Set.not_nonempty_iff_eq_empty.mp hne_s
      obtain ⟨hd, hnull, hint⟩ := emptySites_stage_disk_A8 (st j) hempty
      obtain ⟨r, hr_germ, hr_int, hr_ne⟩ :=
        exists_positiveStage_inserted_P1C hd hnull (hU_open j) (hint.trans (hU_sub j)) m
      exact ⟨r, hr_germ.trans (hst_germ j), hr_int, hr_ne⟩
  choose st' hst'_germ hst'_int hst'_ne using hex_pos
  let z' : G.Terminal → Tower := fun j =>
    Tower.attach (st' j) (fun o => Tower.terminal ((st' j).outletCircle o))
  have hz'_int (j : G.Terminal) : (z' j).interiorSupport = (st' j).interiorSupport := by
    have hsup : (z' j).support = (st' j).support := by
      rw [Tower.support, union_eq_left]
      exact iUnion_subset fun o => ((st' j).tips o).trans (st' j).nostrict
    rw [Tower.interiorSupport, hsup, (st' j).interiorSupport_eq]; rfl
  have hz'_adm (j : G.Terminal) : (z' j).Admissible :=
    Tower.Admissible.make (fun _ => Tower.admissible_leaf)
      (fun _ => SameBoundaryGerm.refl)
      (fun _ => by simp [Tower.interiorSupport, Tower.support])
      (fun _ _ _ => by simp [Tower.interiorSupport, Tower.support])
  have hz'_lev (j : G.Terminal) : (z' j).HasLevels [m] := ⟨[], rfl, fun _ => rfl⟩
  have c' : G.CompatibleExtensions z' := by
    refine ⟨c.disjoint, hz'_adm, hst'_germ, ?_, ?_⟩
    · intro j
      rw [hz'_int j]
      exact (hst'_int j).trans (disjoint_compl_right_iff_subset.mp (hU_disj_B j))
    · intro j₁ j₂ hne_j
      rw [hz'_int j₁, hz'_int j₂]
      exact (hU_pw hne_j).mono (hst'_int j₁) (hst'_int j₂)
  refine ⟨c'.extend, hcol, fun i => c'.grade i (hl i) hz'_lev, ?_⟩
  obtain ⟨⟨i₀, t₀⟩⟩ := hne
  have hi₀ : i₀ = () := Subsingleton.elim _ _
  subst hi₀
  have hchild_ne (t : (G ()).tower.Terminal) : Nonempty (TowerFamily.extensionAt z' () t).Terminal := by
    obtain ⟨p₀, hp₀⟩ := hst'_ne ⟨(), t⟩
    exact ⟨⟨⟨(⟨p₀, hp₀⟩, .second), Or.inr rfl⟩, ()⟩⟩
  obtain ⟨t'⟩ := nonempty_terminal_extend_A8 (G ()).tower (TowerFamily.extensionAt z' ()) ⟨t₀⟩ hchild_ne
  exact ⟨⟨(), t'⟩⟩

/-- **Concrete Positive-Genus Decision 8/9 Non-Vacuity Witness (`a8b_threeLevel_p1c_input_nonvacuous`)**:
Constructs a genuine positive-genus 3-level `[.uncapped, .uncapped, .partiallyCapped]` OAI tower
family `G : TowerFamily Unit p1cCornerRegion` with **`Nonempty G.Terminal`** that inhabits:
- ALL FIVE exact hypotheses of `P1CSecondLayerSeparated`,
- P1C's Decision-15 `P1CPreparedRootTorusGeometry G`, AND
- Produces an unconditional 4-level `OAIInwardTowerChart complexTwoSpace` (`HasLevels Tower.cappingPattern`)
  inside `p1cCornerRegion` via `exists_inwardTowerCharts_of_preparedRootTori_A8`! -/
theorem a8b_threeLevel_p1c_input_nonvacuous :
    ∃ (G : TowerFamily Unit p1cCornerRegion),
      IsOpen p1cCornerRegion ∧
      G.PairwiseDisjoint ∧
      (∀ i, (G i).tower.HasLevels [.uncapped, .uncapped, .partiallyCapped]) ∧
      Nonempty G.Terminal ∧
      (∀ j : G.Terminal, ∃ d, SpanningDisk p1cCornerRegion (G.terminalBoundary j).circle d) ∧
      (∀ i, ∃ x ∈ (G i).collar.interiorSupport, HasTrivialMeridian p1cCornerRegion G.support x) ∧
      Nonempty (P1CPreparedRootTorusGeometry G) ∧
      ∃ C : OAIInwardTowerChart complexTwoSpace,
        C.V ⊆ p1cCornerRegion ∧ C.tower.HasLevels Tower.cappingPattern := by
  let G₀ : TowerFamily Unit p1cCornerRegion := fun _ => p1cCornerCollar.terminalTower
  have h0_col : (G₀ ()).collar = p1cCornerCollar := rfl
  have h0_lev : ∀ i, (G₀ i).tower.HasLevels [] := fun _ => rfl
  have h0_ne : Nonempty G₀.Terminal := ⟨⟨(), ()⟩⟩
  obtain ⟨G₁, h1_col, h1_lev, h1_ne⟩ :=
    extend_one_positive_level_p1cCorner_A8 G₀ h0_col h0_lev h0_ne .uncapped
  obtain ⟨G₂, h2_col, h2_lev, h2_ne⟩ :=
    extend_one_positive_level_p1cCorner_A8 G₁ h1_col h1_lev h1_ne .uncapped
  obtain ⟨G₃, h3_col, h3_lev, h3_ne⟩ :=
    extend_one_positive_level_p1cCorner_A8 G₂ h2_col h2_lev h2_ne .partiallyCapped
  have h3_lev' : ∀ i, (G₃ i).tower.HasLevels [.uncapped, .uncapped, .partiallyCapped] := by
    simpa using h3_lev
  have h3_ext : G₃.ExteriorCondition ∅ := exteriorCondition_p1cCorner_of_collar_A8 G₃ h3_col
  have h3_col_fam : G₃.HasCollars p1cCornerCollarFamily := fun i => by cases i; exact h3_col
  obtain ⟨P_tori⟩ := exists_preparedRootTorusGeometry_of_exterior_P1C
    p1cCornerCollar_ambientTowerDomain h3_col_fam h3_ext h3_lev'
  have h3_span : ∀ j : G₃.Terminal, ∃ d, SpanningDisk p1cCornerRegion (G₃.terminalBoundary j).circle d := by
    intro j
    have htbt : TrivialBoundaryTransport p1cCornerRegion (G₃.terminalBoundary j).circle :=
      h3_ext.inessential.trivialBoundaryTransport
        ⟨(G₃.terminalBoundary j).continuous_circle, fun t =>
          G₃.outlet_subset j (FramedCircle.circle_mem_image _ t)⟩
    exact htbt.exists_spanningDisk
  have h3_mer : ∀ i, ∃ x ∈ (G₃ i).collar.interiorSupport, HasTrivialMeridian p1cCornerRegion G₃.support x := by
    intro i; cases i
    exact hasTrivialMeridian_p1cCorner_of_collar_A8 G₃ h3_col
  obtain ⟨C, _, hC_sub, hC_lev, _⟩ :=
    exists_inwardTowerCharts_of_preparedRootTori_A8 (Homeomorph.refl p1cCornerRegion)
      p1cCornerRegion_isOpen P_tori
  exact ⟨G₃, p1cCornerRegion_isOpen, h3_ext.disjoint, h3_lev', h3_ne, h3_span, h3_mer,
    ⟨P_tori⟩, C (), hC_sub (), hC_lev ()⟩

end PositiveGenusWitness

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.hasTrivialMeridian_p1cCorner_of_collar_A8
#print axioms Poincare4DModern.Core.exteriorCondition_p1cCorner_of_collar_A8
#print axioms Poincare4DModern.Core.extend_one_positive_level_p1cCorner_A8
#print axioms Poincare4DModern.Core.a8b_threeLevel_p1c_input_nonvacuous
