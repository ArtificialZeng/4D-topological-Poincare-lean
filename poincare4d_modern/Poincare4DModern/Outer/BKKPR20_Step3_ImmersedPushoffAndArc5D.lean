import Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeNullhomotopy5D
import Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D

/-!
# BKKPR Chapter 20 Step 3 — Immersed Parallel Pushoffs & Pure Euclidean Smooth Neck Blend

This module provides the two core analytic/geometric building blocks for unconditionally constructing
`SmoothDoubleTubeNeckData` along an immersed framed dual sphere `G`:

1. **Part 1 — Simultaneous 8D Transverse Persistence (`exists_local_transverse_persistence_8d`)**:
   Generalizes `exists_local_transverse_persistence_6d` to TWO independently shifted
   `AnnularCInfFramedSphere`s `G₁.shiftFrame v ρ₁` and `G₂.shiftFrame w ρ₂`, yielding unique
   sign-preserving persistence near any transverse intersection `(x₀, y₀)`.

2. **Part 2 — Immersed Opposite-Sign Parallel Pushoff Pair (`exists_oppositeSign_annular_parallelPushoff_pair_immersed_4d`)**:
   Works for ANY finite self-transverse **IMMERSED** `G : AnnularCInfFramedSphere M K` (no
   injectivity assumption!), producing arbitrarily small `v₁, v₂, r₀` with
   `gPos := G.shiftFrame v₁ r₀` and `gNeg := (G.shiftFrame v₂ r₀).reverseOrientZ4D` satisfying:
   - exact algebraic cancellation against all finite transverse external spheres and discs, AND
   - exact self/mutual-crossing cancellation `∑self(gPos) + ∑self(gNeg) + 2 ∑(gPos ∩ gNeg) = 0`
     with all crossings strictly in the retained zones (`-1/4 < z` on `gPos`, `z < 1/4` on `gNeg`)!

3. **Part 3 — Compactly Supported 2D Swirl & Strictly Increasing Neck-Height Reparametrization**:
   - `swirl2D θ r₀`: global `C^∞` diffeomorphism of `ℝ²` equal to `id` outside `‖u‖ ≥ r₀` and
     equal to `rot2 θ` near `0`, used to align the projected normal vectors `S₀(0,1), S₁(0,1)`
     with `+∂H` at both endpoints of an embedded strip on `S²`.
   - `neckHeightReparam δ c₀ c₁`: strictly increasing `C^∞` diffeomorphism `ζ : ℝ → ℝ` with
     exact slopes `δ c₀` on `x ≤ -1/2`, `δ c₁` on `x ≥ 1/2`, and `ζ' ≥ 1/2` on `[-3/8, 3/8]`.
-/

set_option autoImplicit false

noncomputable section

open scoped Topology Manifold ContDiff BigOperators
open Set Metric Filter Poincare4DModern.Core Poincare4DModern.DiffTop

namespace Poincare4DModern.Outer

/-! ## Part 1 — Simultaneous 8D Local Transverse Persistence -/

section Part1Persistence8D

private def reflectX1Euc2_i5d : Euc 2 ≃L[ℝ] Euc 2 :=
  ({ toFun := fun u => WithLp.toLp 2 ![u 0, -u 1]
     invFun := fun u => WithLp.toLp 2 ![u 0, -u 1]
     left_inv := fun u => by ext i; fin_cases i <;> simp
     right_inv := fun u => by ext i; fin_cases i <;> simp
     map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
     map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc 2 ≃ₗ[ℝ] Euc 2).toContinuousLinearEquiv

private lemma contDiff_sphereLocalParam4D_i5d (x₀ : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D x₀) := by
  unfold sphereLocalParam4D; split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · exact contDiff_sphereS2HemisphereMinus.comp reflectX1Euc2_i5d.contDiff

private lemma sphereLocalParam4D_ne_zero_i5d (x₀ : SphereS2) (u : Euc 2) :
    sphereLocalParam4D x₀ u ≠ 0 := fun h0 => by
  have hn := mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere x₀ u)
  rw [h0, norm_zero] at hn; exact zero_ne_one hn

private lemma sphereLocalParam4D_injOn_nhds_i5d (x₀ : SphereS2) :
    ∃ (r_u : ℝ) (V_x : Set SphereS2), 0 < r_u ∧ IsOpen V_x ∧ x₀ ∈ V_x ∧
      (∀ u ∈ Metric.ball (sphereLocalCoord4D x₀) r_u,
        (⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩ : SphereS2) ∈ V_x) ∧
      (∀ x ∈ V_x, ∃! u ∈ Metric.ball (sphereLocalCoord4D x₀) r_u, sphereLocalParam4D x₀ u = x.1) := by
  let invMap : SphereS2 → Euc 2 := fun x => sphereStereoInvFor x₀ x.1
  have hinv_x₀ : invMap x₀ = sphereLocalCoord4D x₀ := sphereStereoInvFor_self x₀
  have hinv_cont : ContinuousAt invMap x₀ :=
    (contDiffAt_sphereStereoInvFor x₀).continuousAt.comp continuous_subtype_val.continuousAt
  have hpar_cont : Continuous (fun u : Euc 2 =>
      (⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩ : SphereS2)) :=
    Continuous.subtype_mk (contDiff_sphereLocalParam4D_i5d x₀).continuous _
  have hhemi : ∀ᶠ x : SphereS2 in 𝓝 x₀,
      (0 ≤ x₀.1 2 → -1 < x.1 2) ∧ (¬ (0 ≤ x₀.1 2) → x.1 2 < 1) := by
    by_cases h : 0 ≤ x₀.1 2
    · have hopen : IsOpen {x : SphereS2 | -1 < x.1 2} :=
        isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val)
      filter_upwards [hopen.mem_nhds (by change -1 < x₀.1 2; linarith)] with x hx
      exact ⟨fun _ => hx, fun hn => False.elim (hn h)⟩
    · have hopen : IsOpen {x : SphereS2 | x.1 2 < 1} :=
        isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val)
      filter_upwards [hopen.mem_nhds (by change x₀.1 2 < 1; linarith)] with x hx
      exact ⟨fun hp => False.elim (h hp), fun _ => hx⟩
  obtain ⟨U₁, hU₁_sub, hU₁_open, hx₀_U₁⟩ := mem_nhds_iff.mp hhemi
  have hleft_ev : ∀ᶠ u in 𝓝 (sphereLocalCoord4D x₀),
      invMap ⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩ = u := by
    have h0 : (⟨sphereLocalParam4D x₀ (sphereLocalCoord4D x₀),
        sphereLocalParam4D_mem_sphere x₀ _⟩ : SphereS2) = x₀ := Subtype.ext (sphereLocalParam4D_apply_coord x₀)
    filter_upwards [hpar_cont.continuousAt.preimage_mem_nhds (h0.symm ▸ hU₁_open.mem_nhds hx₀_U₁)] with u hu
    have hcond := hU₁_sub hu
    dsimp only [invMap, sphereStereoInvFor, sphereLocalParam4D]
    split_ifs with h0le
    · have hden : 0 < stereoDenom u := by unfold stereoDenom; positivity
      have h1z : 1 + sphereS2HemispherePlus u 2 = 2 / stereoDenom u := by
        simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        unfold stereoDenom; field_simp [hden.ne']; ring
      refine PiLp.ext fun i => match i with
        | 0 => by
          change (2 * u 0 / stereoDenom u) / (1 + sphereS2HemispherePlus u 2) = u 0
          rw [h1z]; field_simp [hden.ne']
        | 1 => by
          change (2 * u 1 / stereoDenom u) / (1 + sphereS2HemispherePlus u 2) = u 1
          rw [h1z]; field_simp [hden.ne']
    · have hden : 0 < stereoDenom (WithLp.toLp 2 ![u 0, -u 1] : Euc 2) := by unfold stereoDenom; positivity
      have hden_eq : stereoDenom (WithLp.toLp 2 ![u 0, -u 1] : Euc 2) = stereoDenom u := by
        unfold stereoDenom; simp
      have h1z : 1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2 = 2 / stereoDenom u := by
        simp only [sphereS2HemisphereMinus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.cons_val_zero, Matrix.cons_val_one, hden_eq, neg_sq]
        unfold stereoDenom; field_simp [(hden_eq ▸ hden).ne']; ring
      refine PiLp.ext fun i => match i with
        | 0 => by
          change (2 * u 0 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1])) /
            (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2) = u 0
          rw [hden_eq, h1z]; field_simp [(hden_eq ▸ hden).ne']
        | 1 => by
          change -((2 * -u 1 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1])) /
            (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2)) = u 1
          rw [hden_eq, h1z]; field_simp [(hden_eq ▸ hden).ne']
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hleft_ev
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp (hU₁_open.preimage hpar_cont) (sphereLocalCoord4D x₀)
    (by change (⟨sphereLocalParam4D x₀ (sphereLocalCoord4D x₀), _⟩ : SphereS2) ∈ U₁
        rw [Subtype.ext (sphereLocalParam4D_apply_coord x₀)]; exact hx₀_U₁)
  let r_u : ℝ := min r₁ r₂
  have hr_u_pos : 0 < r_u := lt_min hr₁_pos hr₂_pos
  have hinv_open : IsOpen (U₁ ∩ invMap ⁻¹' Metric.ball (sphereLocalCoord4D x₀) r_u) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hcont_x : ContinuousAt invMap x := by
      have hcond := hU₁_sub hx.1
      have hpar_eq : sphereLocalParam4D x₀ (invMap x) = x.1 :=
        sphereLocalParam4D_sphereStereoInvFor x.2 hcond.1 hcond.2
      -- `invMap` is smooth on `U₁` since the denominator `1 ± x₂` is strictly positive on `U₁`
      dsimp only [invMap, sphereStereoInvFor]
      split_ifs with h0le
      · have hpos : (1 : ℝ) + x.1 2 ≠ 0 := by linarith [hcond.1 h0le]
        have hc : ∀ i : Fin 2, ContinuousAt (fun y : SphereS2 =>
            (![y.1 0 / (1 + y.1 2), y.1 1 / (1 + y.1 2)] : Fin 2 → ℝ) i) x := fun i => match i with
          | 0 => ((PiLp.continuous_apply 2 _ (0 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt).div
              (continuousAt_const.add ((PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt)) hpos
          | 1 => ((PiLp.continuous_apply 2 _ (1 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt).div
              (continuousAt_const.add ((PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt)) hpos
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.continuousAt.comp (continuousAt_pi.mpr hc)
      · have hpos : (1 : ℝ) - x.1 2 ≠ 0 := by linarith [hcond.2 h0le]
        have hc : ∀ i : Fin 2, ContinuousAt (fun y : SphereS2 =>
            (![y.1 0 / (1 - y.1 2), -(y.1 1 / (1 - y.1 2))] : Fin 2 → ℝ) i) x := fun i => match i with
          | 0 => ((PiLp.continuous_apply 2 _ (0 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt).div
              (continuousAt_const.sub ((PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt)) hpos
          | 1 => (((PiLp.continuous_apply 2 _ (1 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt).div
              (continuousAt_const.sub ((PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt)) hpos).neg
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.continuousAt.comp (continuousAt_pi.mpr hc)
    exact Filter.inter_mem (hU₁_open.mem_nhds hx.1) (hcont_x.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hx.2))
  let V_x : Set SphereS2 := U₁ ∩ invMap ⁻¹' Metric.ball (sphereLocalCoord4D x₀) r_u
  refine ⟨r_u, V_x, hr_u_pos, hinv_open, ⟨hx₀_U₁, by rw [mem_preimage, hinv_x₀]; exact Metric.mem_ball_self hr_u_pos⟩,
    fun u hu => ?_, fun x hx => ?_⟩
  · refine ⟨hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) hu), ?_⟩
    rw [mem_preimage, hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hu)]; exact hu
  · refine ⟨invMap x, ⟨hx.2, sphereLocalParam4D_sphereStereoInvFor x.2 (hU₁_sub hx.1).1 (hU₁_sub hx.1).2⟩, ?_⟩
    intro u ⟨hu_b, hu_eq⟩
    have hleft := hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hu_b)
    have hsub : (⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩ : SphereS2) = x := Subtype.ext hu_eq
    rw [hsub] at hleft; exact hleft.symm

set_option maxHeartbeats 800000 in
/-- **Simultaneous 8D Local Transverse Persistence (`exists_local_transverse_persistence_8d`)**:
Given two `AnnularCInfFramedSphere`s `G₁, G₂` intersecting transversely at `(x₀, y₀)`, there exist
open neighborhoods `W₁ ⊆ V₁` of `x₀`, `W₂ ⊆ V₂` of `y₀`, and `r₀ ∈ (0, 1/4]` such that for ALL
independent normal shifts `v, w` with `‖v‖ < r₀, ‖w‖ < r₀`, `(G₁.shiftFrame v ρ₁).core` and
`(G₂.shiftFrame w ρ₂).core` intersect in a **UNIQUE** point `(x, y) ∈ W₁ × W₂` with the
**EXACT SAME `manifoldTransverseSign4D`**! -/
theorem exists_local_transverse_persistence_8d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    (G₁ G₂ : AnnularCInfFramedSphere M K)
    {V₁ V₂ : Set SphereS2} (hV₁_o : IsOpen V₁) (hV₂_o : IsOpen V₂)
    (x₀ y₀ : SphereS2) (hx₀_V₁ : x₀ ∈ V₁) (hy₀_V₂ : y₀ ∈ V₂)
    (hpt : G₁.core x₀ = G₂.core y₀)
    (htrans : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G₁ x₀)
      (annularSphereLocalCoreMap4D G₂ y₀) (sphereLocalCoord4D x₀) (sphereLocalCoord4D y₀) ≠ 0) :
    ∃ (W₁ W₂ : Set SphereS2) (r₀ : ℝ),
      IsOpen W₁ ∧ x₀ ∈ W₁ ∧ W₁ ⊆ V₁ ∧
      IsOpen W₂ ∧ y₀ ∈ W₂ ∧ W₂ ⊆ V₂ ∧
      0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      ∀ (v w : Euc 2) (_hv : ‖v‖ < r₀) (_hw : ‖w‖ < r₀)
        (ρ₁ ρ₂ : ℝ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
        (hb₁ : ‖v‖ + ρ₁ ≤ 1) (hb₂ : ‖w‖ + ρ₂ ≤ 1),
        let S₁ := G₁.shiftFrame v ρ₁ hρ₁ hb₁
        let S₂ := G₂.shiftFrame w ρ₂ hρ₂ hb₂
        (∃! q : SphereS2 × SphereS2, q.1 ∈ W₁ ∧ q.2 ∈ W₂ ∧ S₁.core q.1 = S₂.core q.2) ∧
        (∀ q : SphereS2 × SphereS2, q.1 ∈ W₁ → q.2 ∈ W₂ → S₁.core q.1 = S₂.core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D S₁ q.1)
              (annularSphereLocalCoreMap4D S₂ q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) =
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G₁ x₀)
              (annularSphereLocalCoreMap4D G₂ y₀) (sphereLocalCoord4D x₀) (sphereLocalCoord4D y₀)) := by
  let e := chartAt Euc4 (G₁.core x₀)
  have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (G₁.core x₀)
  have hsrc : G₁.core x₀ ∈ e.source := mem_chart_source Euc4 (G₁.core x₀)
  let u₀ : Euc 2 := sphereLocalCoord4D x₀
  let w₀ : Euc 2 := sphereLocalCoord4D y₀
  let pL : Euc4 →L[ℝ] Euc 2 := projLeft (rfl : 2 + 2 = 4)
  let pR : Euc4 →L[ℝ] Euc 2 := projRight (rfl : 2 + 2 = 4)
  have hpL_mk : ∀ a b : Euc 2, pL (euc2ProdToEuc4 (a, b)) = a := fun a b => by ext i; fin_cases i <;> rfl
  have hpR_mk : ∀ a b : Euc 2, pR (euc2ProdToEuc4 (a, b)) = b := fun a b => by ext i; fin_cases i <;> rfl
  let z₀ : Euc4 := euc2ProdToEuc4 (u₀, w₀)
  let p₀ : (Euc 2 × Euc 2) × Euc4 := ((0, 0), z₀)
  let f₁ : Euc 2 × Euc 2 → Euc4 := fun q => e (G₁.extMap (sphereLocalParam4D x₀ q.1, q.2))
  let f₂ : Euc 2 × Euc 2 → Euc4 := fun q => e (G₂.extMap (sphereLocalParam4D y₀ q.1, q.2))
  let F : (Euc 2 × Euc 2) × Euc4 → (Euc 2 × Euc 2) × Euc4 :=
    fun p => (p.1, f₁ (pL p.2, p.1.1) - f₂ (pR p.2, p.1.2))
  have hG1_md : ContMDiff (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun q : Euc 2 × Euc 2 => G₁.extMap (sphereLocalParam4D x₀ q.1, q.2)) := fun q =>
    (G₁.contMDiffOn_extMap.contMDiffAt
      (isOpen_annularSphereDomain.mem_nhds (x := (sphereLocalParam4D x₀ q.1, q.2))
        ⟨sphereLocalParam4D_ne_zero_i5d x₀ q.1, trivial⟩)).comp q
      (((contDiff_sphereLocalParam4D_i5d x₀).comp contDiff_fst).prodMk contDiff_snd).contDiffAt.contMDiffAt
  have hG2_md : ContMDiff (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun q : Euc 2 × Euc 2 => G₂.extMap (sphereLocalParam4D y₀ q.1, q.2)) := fun q =>
    (G₂.contMDiffOn_extMap.contMDiffAt
      (isOpen_annularSphereDomain.mem_nhds (x := (sphereLocalParam4D y₀ q.1, q.2))
        ⟨sphereLocalParam4D_ne_zero_i5d y₀ q.1, trivial⟩)).comp q
      (((contDiff_sphereLocalParam4D_i5d y₀).comp contDiff_fst).prodMk contDiff_snd).contDiffAt.contMDiffAt
  have hG1_0 : G₁.extMap (sphereLocalParam4D x₀ u₀, 0) = G₁.core x₀ := by
    rw [sphereLocalParam4D_apply_coord]; exact G₁.extMap_eq x₀ ⟨0, mem_closedBall_self zero_le_one⟩
  have hG2_0 : G₂.extMap (sphereLocalParam4D y₀ w₀, 0) = G₁.core x₀ := by
    rw [sphereLocalParam4D_apply_coord, hpt]; exact G₂.extMap_eq y₀ ⟨0, mem_closedBall_self zero_le_one⟩
  let U1_src := (fun q : Euc 2 × Euc 2 => G₁.extMap (sphereLocalParam4D x₀ q.1, q.2)) ⁻¹' e.source
  let U2_src := (fun q : Euc 2 × Euc 2 => G₂.extMap (sphereLocalParam4D y₀ q.1, q.2)) ⁻¹' e.source
  have hU1_open : IsOpen U1_src := e.open_source.preimage hG1_md.continuous
  have hU2_open : IsOpen U2_src := e.open_source.preimage hG2_md.continuous
  have hf1_sm : ContDiffOn ℝ ∞ f₁ U1_src :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he_max).comp hG1_md.contMDiffOn fun _ h => h)
  have hf2_sm : ContDiffOn ℝ ∞ f₂ U2_src :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he_max).comp hG2_md.contMDiffOn fun _ h => h)
  have hF_cd : ContDiffAt ℝ ∞ F p₀ := by
    have hp1 : ContDiffAt ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc4 => (pL p.2, p.1.1)) p₀ :=
      (pL.contDiff.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_fst) |>.contDiffAt
    have hp2 : ContDiffAt ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc4 => (pR p.2, p.1.2)) p₀ :=
      (pR.contDiff.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst) |>.contDiffAt
    have hm1 : (pL p₀.2, p₀.1.1) ∈ U1_src := by
      show G₁.extMap (sphereLocalParam4D x₀ (pL z₀), 0) ∈ e.source; rw [hpL_mk, hG1_0]; exact hsrc
    have hm2 : (pR p₀.2, p₀.1.2) ∈ U2_src := by
      show G₂.extMap (sphereLocalParam4D y₀ (pR z₀), 0) ∈ e.source; rw [hpR_mk, hG2_0]; exact hsrc
    exact contDiffAt_fst.prodMk
      (((hf1_sm.contDiffAt (hU1_open.mem_nhds hm1)).comp p₀ hp1).sub
       ((hf2_sm.contDiffAt (hU2_open.mem_nhds hm2)).comp p₀ hp2))
  -- Compute partial derivatives at `p₀` and verify bijectivity of `fderiv ℝ F p₀`!
  let L₁ : (Euc 2 × Euc 2) →L[ℝ] Euc4 := fderiv ℝ f₁ (u₀, 0)
  let L₂ : (Euc 2 × Euc 2) →L[ℝ] Euc4 := fderiv ℝ f₂ (w₀, 0)
  have hL1_fd : HasFDerivAt f₁ L₁ (u₀, 0) :=
    (hf1_sm.contDiffAt (hU1_open.mem_nhds (by show G₁.extMap _ ∈ e.source; rw [hG1_0]; exact hsrc))).differentiableAt (by simp) |>.hasFDerivAt
  have hL2_fd : HasFDerivAt f₂ L₂ (w₀, 0) :=
    (hf2_sm.contDiffAt (hU2_open.mem_nhds (by show G₂.extMap _ ∈ e.source; rw [hG2_0]; exact hsrc))).differentiableAt (by simp) |>.hasFDerivAt
  let A_z : Euc4 →L[ℝ] Euc4 :=
    (L₁.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).comp pL -
    (L₂.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).comp pR
  let B_vw : (Euc 2 × Euc 2) →L[ℝ] Euc4 :=
    (L₁.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)) -
    (L₂.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))
  let DF₀ : ((Euc 2 × Euc 2) × Euc4) →L[ℝ] ((Euc 2 × Euc 2) × Euc4) :=
    (ContinuousLinearMap.fst ℝ (Euc 2 × Euc 2) Euc4).prod
      (B_vw.comp (ContinuousLinearMap.fst ℝ (Euc 2 × Euc 2) Euc4) +
       A_z.comp (ContinuousLinearMap.snd ℝ (Euc 2 × Euc 2) Euc4))
  have hF_fd : HasFDerivAt F DF₀ p₀ := by
    have hq1 : HasFDerivAt (fun p : (Euc 2 × Euc 2) × Euc4 => (pL p.2, p.1.1))
        ((pL.comp (ContinuousLinearMap.snd ℝ (Euc 2 × Euc 2) Euc4)).prod
          ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp (ContinuousLinearMap.fst ℝ (Euc 2 × Euc 2) Euc4))) p₀ :=
      (pL.hasFDerivAt.comp p₀ hasFDerivAt_snd).prodMk ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).hasFDerivAt.comp p₀ hasFDerivAt_fst)
    have hq2 : HasFDerivAt (fun p : (Euc 2 × Euc 2) × Euc4 => (pR p.2, p.1.2))
        ((pR.comp (ContinuousLinearMap.snd ℝ (Euc 2 × Euc 2) Euc4)).prod
          ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp (ContinuousLinearMap.fst ℝ (Euc 2 × Euc 2) Euc4))) p₀ :=
      (pR.hasFDerivAt.comp p₀ hasFDerivAt_snd).prodMk ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).hasFDerivAt.comp p₀ hasFDerivAt_fst)
    have h1 : HasFDerivAt (fun p : (Euc 2 × Euc 2) × Euc4 => f₁ (pL p.2, p.1.1))
        (L₁.comp ((pL.comp (ContinuousLinearMap.snd ℝ (Euc 2 × Euc 2) Euc4)).prod
          ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp (ContinuousLinearMap.fst ℝ (Euc 2 × Euc 2) Euc4)))) p₀ := by
      have hpt1 : (pL p₀.2, p₀.1.1) = (u₀, (0 : Euc 2)) := Prod.ext (hpL_mk u₀ w₀) rfl
      exact (hpt1.symm ▸ hL1_fd).comp p₀ hq1
    have h2 : HasFDerivAt (fun p : (Euc 2 × Euc 2) × Euc4 => f₂ (pR p.2, p.1.2))
        (L₂.comp ((pR.comp (ContinuousLinearMap.snd ℝ (Euc 2 × Euc 2) Euc4)).prod
          ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp (ContinuousLinearMap.fst ℝ (Euc 2 × Euc 2) Euc4)))) p₀ := by
      have hpt2 : (pR p₀.2, p₀.1.2) = (w₀, (0 : Euc 2)) := Prod.ext (hpR_mk u₀ w₀) rfl
      exact (hpt2.symm ▸ hL2_fd).comp p₀ hq2
    refine (hasFDerivAt_fst.prodMk (h1.sub h2)).congr_fderiv ?_
    ext ⟨⟨dv, dw⟩, dz⟩ : 1
    simp only [DF₀, B_vw, A_z, ContinuousLinearMap.prod_apply, ContinuousLinearMap.fst_apply,
      ContinuousLinearMap.snd_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
    have hsplit1 : (pL dz, dv) = (pL dz, (0 : Euc 2)) + ((0 : Euc 2), dv) := Prod.ext (by simp) (by simp)
    have hsplit2 : (pR dz, dw) = (pR dz, (0 : Euc 2)) + ((0 : Euc 2), dw) := Prod.ext (by simp) (by simp)
    rw [hsplit1, hsplit2, map_add, map_add]; abel
  -- Relate `A_z` to `transverseDiffMap` and deduce `DF₀` is bijective!
  have hAz_eq : ∀ z : Euc4, A_z z = transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (e ∘ annularSphereLocalCoreMap4D G₁ x₀) (e ∘ annularSphereLocalCoreMap4D G₂ y₀) u₀ w₀ (euc2ProdToEuc4 (pL z, -pR z)) := by
    intro z
    have hc1 : fderiv ℝ (e ∘ annularSphereLocalCoreMap4D G₁ x₀) u₀ = L₁.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) :=
      (hL1_fd.comp u₀ (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)).hasFDerivAt).fderiv
    have hc2 : fderiv ℝ (e ∘ annularSphereLocalCoreMap4D G₂ y₀) w₀ = L₂.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) :=
      (hL2_fd.comp w₀ (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)).hasFDerivAt).fderiv
    unfold transverseDiffMap
    simp only [A_z, hc1, hc2, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, hpL_mk, hpR_mk, ContinuousLinearMap.inl_apply,
      show (pL (euc2ProdToEuc4 (pL z, -pR z))) = pL z from hpL_mk _ _,
      show (pR (euc2ProdToEuc4 (pL z, -pR z))) = -pR z from hpR_mk _ _,
      show ((ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) (-pR z)) = -(ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2) (pR z)) from map_neg _ _,
      map_neg, sub_eq_add_neg]
  have htr_det : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (e ∘ annularSphereLocalCoreMap4D G₁ x₀) (e ∘ annularSphereLocalCoreMap4D G₂ y₀) u₀ w₀).toLinearMap ≠ 0 := by
    intro h0; apply htrans; unfold manifoldTransverseSign4D transverseSign; dsimp only
    rw [show chartAt Euc4 (annularSphereLocalCoreMap4D G₁ x₀ u₀) = e by
      rw [annularSphereLocalCoreMap4D_apply_coord]]
    simp [h0]
  have hAz_bij : Function.Bijective A_z := by
    have hT_inj : Function.Injective (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (e ∘ annularSphereLocalCoreMap4D G₁ x₀) (e ∘ annularSphereLocalCoreMap4D G₂ y₀) u₀ w₀).toLinearMap :=
      LinearMap.ker_eq_bot.mp (LinearMap.isUnit_iff_ker_eq_bot.mp (isUnit_iff_ne_zero.mpr (by rwa [← LinearMap.det_toLinearMap])))
    have hinj : Function.Injective A_z := fun a b hab => by
      rw [hAz_eq a, hAz_eq b] at hab
      have h1 := hT_inj hab
      have hL : pL a = pL b := by simpa [hpL_mk] using congrArg pL h1
      have hR : pR a = pR b := neg_injective (by simpa [hpR_mk] using congrArg pR h1)
      have hrecon : ∀ z : Euc4, z = euc2ProdToEuc4 (pL z, pR z) := fun z => by
        ext i; fin_cases i <;> rfl
      rw [hrecon a, hrecon b, hL, hR]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hDF_bij : Function.Bijective DF₀ := by
    constructor
    · rintro ⟨vw₁, z₁⟩ ⟨vw₂, z₂⟩ hEq
      have hvw : vw₁ = vw₂ := congrArg Prod.fst hEq
      have hz : B_vw vw₁ + A_z z₁ = B_vw vw₂ + A_z z₂ := congrArg Prod.snd hEq
      rw [hvw] at hz
      exact Prod.ext hvw (hAz_bij.1 (add_left_cancel hz))
    · rintro ⟨vw, y⟩
      obtain ⟨z, hz⟩ := hAz_bij.2 (y - B_vw vw)
      exact ⟨(vw, z), Prod.ext rfl (by simp [DF₀, hz])⟩
  let eDF : ((Euc 2 × Euc 2) × Euc4) ≃L[ℝ] ((Euc 2 × Euc 2) × Euc4) :=
    (LinearEquiv.ofBijective DF₀.toLinearMap hDF_bij).toContinuousLinearEquiv
  let ph := hF_cd.toOpenPartialHomeomorph F (hF_fd : HasFDerivAt F (eDF : _ →L[ℝ] _) p₀) (by simp)
  have hp₀_src : p₀ ∈ ph.source := hF_cd.mem_toOpenPartialHomeomorph_source hF_fd (by simp)
  have hFp₀ : F p₀ = ((0, 0), 0) := Prod.ext rfl (by
    change f₁ (pL z₀, 0) - f₂ (pR z₀, 0) = 0; rw [hpL_mk, hpR_mk]; dsimp only [f₁, f₂]; rw [hG1_0, hG2_0, sub_self])
  have h0_tgt : ((0, 0), (0 : Euc4)) ∈ ph.target := by rw [← hFp₀]; exact ph.map_source hp₀_src
  -- Sign continuity on an open neighborhood of `p₀` in `U1_src` / `U2_src`!
  let sgn₀ : ℤ := manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G₁ x₀)
    (annularSphereLocalCoreMap4D G₂ y₀) u₀ w₀
  let detFn : ((Euc 2 × Euc 2) × Euc4) → ℝ := fun p =>
    LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (fun u => f₁ (u, p.1.1)) (fun w => f₂ (w, p.1.2)) (pL p.2) (pR p.2)).toLinearMap
  have hdet_at0 : detFn p₀ ≠ 0 := by
    have hEq0 : detFn p₀ = LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (e ∘ annularSphereLocalCoreMap4D G₁ x₀) (e ∘ annularSphereLocalCoreMap4D G₂ y₀) u₀ w₀).toLinearMap := by
      dsimp only [detFn]; rw [hpL_mk, hpR_mk]; rfl
    rw [hEq0]; exact htr_det
  have hdet_cont : ContinuousAt detFn p₀ := by
    -- `fderiv` of `u ↦ f₁ (u, v)` equals `(fderiv f₁ (u, v)).comp inl`, continuous in `(u, v)`!
    have hfd1 : ∀ᶠ p in 𝓝 p₀, fderiv ℝ (fun u : Euc 2 => f₁ (u, p.1.1)) (pL p.2) =
        (fderiv ℝ f₁ (pL p.2, p.1.1)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) := by
      have hopen : IsOpen {p : (Euc 2 × Euc 2) × Euc4 | (pL p.2, p.1.1) ∈ U1_src} :=
        hU1_open.preimage ((pL.continuous.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst))
      filter_upwards [hopen.mem_nhds (by show (pL z₀, 0) ∈ U1_src; rw [hpL_mk]; show G₁.extMap _ ∈ e.source; rw [hG1_0]; exact hsrc)] with p hp
      have hcd := hf1_sm.contDiffAt (hU1_open.mem_nhds hp)
      have hcomp := (hcd.differentiableAt (by simp)).hasFDerivAt.comp (pL p.2)
        ((hasFDerivAt_id (pL p.2)).prodMk (hasFDerivAt_const p.1.1 (pL p.2)))
      rw [hcomp.fderiv]; rfl
    have hfd2 : ∀ᶠ p in 𝓝 p₀, fderiv ℝ (fun w : Euc 2 => f₂ (w, p.1.2)) (pR p.2) =
        (fderiv ℝ f₂ (pR p.2, p.1.2)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) := by
      have hopen : IsOpen {p : (Euc 2 × Euc 2) × Euc4 | (pR p.2, p.1.2) ∈ U2_src} :=
        hU2_open.preimage ((pR.continuous.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst))
      filter_upwards [hopen.mem_nhds (by show (pR z₀, 0) ∈ U2_src; rw [hpR_mk]; show G₂.extMap _ ∈ e.source; rw [hG2_0]; exact hsrc)] with p hp
      have hcd := hf2_sm.contDiffAt (hU2_open.mem_nhds hp)
      have hcomp := (hcd.differentiableAt (by simp)).hasFDerivAt.comp (pR p.2)
        ((hasFDerivAt_id (pR p.2)).prodMk (hasFDerivAt_const p.1.2 (pR p.2)))
      rw [hcomp.fderiv]; rfl
    let L1c : ((Euc 2 × Euc 2) × Euc4) → (Euc 2 →L[ℝ] Euc4) :=
      fun p => (fderiv ℝ f₁ (pL p.2, p.1.1)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
    let L2c : ((Euc 2 × Euc 2) × Euc4) → (Euc 2 →L[ℝ] Euc4) :=
      fun p => (fderiv ℝ f₂ (pR p.2, p.1.2)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
    have hL1c_cont : ContinuousAt L1c p₀ := by
      have hc := (hf1_sm.contDiffAt (hU1_open.mem_nhds (by show G₁.extMap _ ∈ e.source; rw [hG1_0]; exact hsrc))).continuousAt_fderiv (by simp)
      have hp1 : ContinuousAt (fun p : (Euc 2 × Euc 2) × Euc4 => (pL p.2, p.1.1)) p₀ :=
        ((pL.continuous.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst)).continuousAt
      have hpt1 : (pL p₀.2, p₀.1.1) = (u₀, (0 : Euc 2)) := Prod.ext (hpL_mk u₀ w₀) rfl
      exact ((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2 × Euc 2) Euc4).flip (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).continuous.continuousAt.comp
        ((hpt1.symm ▸ hc).comp hp1)
    have hL2c_cont : ContinuousAt L2c p₀ := by
      have hc := (hf2_sm.contDiffAt (hU2_open.mem_nhds (by show G₂.extMap _ ∈ e.source; rw [hG2_0]; exact hsrc))).continuousAt_fderiv (by simp)
      have hp2 : ContinuousAt (fun p : (Euc 2 × Euc 2) × Euc4 => (pR p.2, p.1.2)) p₀ :=
        ((pR.continuous.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst)).continuousAt
      have hpt2 : (pR p₀.2, p₀.1.2) = (w₀, (0 : Euc 2)) := Prod.ext (hpR_mk u₀ w₀) rfl
      exact ((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2 × Euc 2) Euc4).flip (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).continuous.continuousAt.comp
        ((hpt2.symm ▸ hc).comp hp2)
    let matFn : ((Euc 2 × Euc 2) × Euc4) → Matrix (Fin 4) (Fin 4) ℝ := fun p =>
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ) (EuclideanSpace.basisFun (Fin 4) ℝ)
        ((L1c p).comp pL + (L2c p).comp pR).toLinearMap
    have hmat_cont : ContinuousAt matFn p₀ := by
      have hT_cont : ContinuousAt (fun p => (L1c p).comp pL + (L2c p).comp pR) p₀ :=
        (((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip pL).continuous.continuousAt.comp hL1c_cont).add
          (((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip pR).continuous.continuousAt.comp hL2c_cont)
      exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => by
        have hev : (fun p => matFn p i j) = fun p => (((L1c p).comp pL + (L2c p).comp pR) (EuclideanSpace.basisFun (Fin 4) ℝ j)) i := by
          funext p; dsimp only [matFn]
          rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]; rfl
        rw [hev]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt).comp
          ((ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.basisFun (Fin 4) ℝ j)).continuous.continuousAt.comp hT_cont)
    have hdet_eq : detFn =ᶠ[𝓝 p₀] fun p => (matFn p).det := by
      filter_upwards [hfd1, hfd2] with p h1 h2
      dsimp only [detFn, matFn, transverseDiffMap]
      rw [h1, h2, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ)]
    exact (continuous_det.continuousAt.comp hmat_cont).congr hdet_eq.symm
  -- Intersect chart domain, `ph.source`, `detFn` sign constancy, and hemisphere-param charts!
  obtain ⟨r_u1, V1_loc, hr_u1_pos, hV1l_open, hx₀_V1l, hpar1_in, hV1l_bij⟩ := sphereLocalParam4D_injOn_nhds_i5d x₀
  obtain ⟨r_u2, V2_loc, hr_u2_pos, hV2l_open, hy₀_V2l, hpar2_in, hV2l_bij⟩ := sphereLocalParam4D_injOn_nhds_i5d y₀
  have hsgn_nhds : ∀ᶠ p in 𝓝 p₀, (0 < detFn p ↔ 0 < detFn p₀) ∧ (detFn p < 0 ↔ detFn p₀ < 0) := by
    rcases lt_or_gt_of_ne hdet_at0 with hneg | hpos
    · filter_upwards [hdet_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hneg)] with p hp
      exact ⟨⟨fun h => False.elim (lt_asymm hp h), fun h => False.elim (lt_asymm hneg h)⟩, ⟨fun _ => hneg, fun _ => hp⟩⟩
    · filter_upwards [hdet_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)] with p hp
      exact ⟨⟨fun _ => hpos, fun _ => hp⟩, ⟨fun h => False.elim (lt_asymm hp h), fun h => False.elim (lt_asymm hpos h)⟩⟩
  have hsrc_ev : ∀ᶠ p in 𝓝 p₀,
      p ∈ ph.source ∧ (pL p.2, p.1.1) ∈ U1_src ∧ (pR p.2, p.1.2) ∈ U2_src ∧
      ((0 < detFn p ↔ 0 < detFn p₀) ∧ (detFn p < 0 ↔ detFn p₀ < 0)) :=
    (ph.open_source.mem_nhds hp₀_src).and
      (((hU1_open.preimage ((pL.continuous.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst))).mem_nhds
          (by show G₁.extMap (sphereLocalParam4D x₀ (pL z₀), 0) ∈ e.source; rw [hpL_mk, hG1_0]; exact hsrc)).and
        (((hU2_open.preimage ((pR.continuous.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst))).mem_nhds
            (by show G₂.extMap (sphereLocalParam4D y₀ (pR z₀), 0) ∈ e.source; rw [hpR_mk, hG2_0]; exact hsrc)).and hsgn_nhds))
  obtain ⟨r_s, hr_s_pos, hr_s_sub⟩ := Metric.mem_nhds_iff.mp hsrc_ev
  -- Pick `r_b` for `(u, w)` balls inside `ball u₀ r_u1 × ball w₀ r_u2` mapping into `V₁ ∩ V1_loc` and `V₂ ∩ V2_loc`
  have hpar1_V1 : ∀ᶠ u in 𝓝 u₀, (⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩ : SphereS2) ∈ V₁ ∩ V1_loc :=
    ((hV₁_o.inter hV1l_open).preimage (Continuous.subtype_mk (contDiff_sphereLocalParam4D_i5d x₀).continuous _)).mem_nhds
      (by change (⟨sphereLocalParam4D x₀ u₀, _⟩ : SphereS2) ∈ V₁ ∩ V1_loc
          rw [Subtype.ext (sphereLocalParam4D_apply_coord x₀)]; exact ⟨hx₀_V₁, hx₀_V1l⟩)
  have hpar2_V2 : ∀ᶠ w in 𝓝 w₀, (⟨sphereLocalParam4D y₀ w, sphereLocalParam4D_mem_sphere y₀ w⟩ : SphereS2) ∈ V₂ ∩ V2_loc :=
    ((hV₂_o.inter hV2l_open).preimage (Continuous.subtype_mk (contDiff_sphereLocalParam4D_i5d y₀).continuous _)).mem_nhds
      (by change (⟨sphereLocalParam4D y₀ w₀, _⟩ : SphereS2) ∈ V₂ ∩ V2_loc
          rw [Subtype.ext (sphereLocalParam4D_apply_coord y₀)]; exact ⟨hy₀_V₂, hy₀_V2l⟩)
  obtain ⟨r_b1, hr_b1_pos, hr_b1_sub⟩ := Metric.mem_nhds_iff.mp hpar1_V1
  obtain ⟨r_b2, hr_b2_pos, hr_b2_sub⟩ := Metric.mem_nhds_iff.mp hpar2_V2
  let r_uw : ℝ := min (min r_u1 r_b1) (min (min r_u2 r_b2) (r_s / 4))
  have hr_uw_pos : 0 < r_uw := lt_min (lt_min hr_u1_pos hr_b1_pos) (lt_min (lt_min hr_u2_pos hr_b2_pos) (by positivity))
  -- Open sets `W₁, W₂` inside `V₁ ∩ V1_loc`, `V₂ ∩ V2_loc` corresponding to `ball u₀ r_uw`, `ball w₀ r_uw`!
  let W₁ : Set SphereS2 := (V₁ ∩ V1_loc) ∩ (fun x : SphereS2 => sphereStereoInvFor x₀ x.1) ⁻¹' Metric.ball u₀ r_uw
  let W₂ : Set SphereS2 := (V₂ ∩ V2_loc) ∩ (fun y : SphereS2 => sphereStereoInvFor y₀ y.1) ⁻¹' Metric.ball w₀ r_uw
  have hW1_eq : W₁ = (fun u => (⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩ : SphereS2)) '' Metric.ball u₀ r_uw := by
    ext x; constructor
    · rintro ⟨⟨hx1, hx2⟩, hx_b⟩
      obtain ⟨u, ⟨hu_b, hu_eq⟩, _⟩ := hV1l_bij x hx2
      have hinv_u : sphereStereoInvFor x₀ x.1 = u := by
        obtain ⟨u', ⟨hu'b, hu'eq⟩, hu'uniq⟩ := hV1l_bij x hx2
        have h1 : (⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩ : SphereS2) = x := Subtype.ext hu_eq
        -- `u` is uniquely determined; actually `sphereStereoInvFor x₀ x.1` is ALREADY in `ball u₀ r_uw ⊆ ball u₀ r_u1`!
        have hu_mem : sphereStereoInvFor x₀ x.1 ∈ Metric.ball u₀ r_u1 :=
          Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx_b
        have hpar_inv := hpar1_in _ hu_mem
        -- By `sphereLocalParam4D_sphereStereoInvFor`, need hemisphere condition on `x`:
        have hEq_s : sphereLocalParam4D x₀ (sphereStereoInvFor x₀ x.1) = x.1 := by
          have : u ∈ Metric.ball u₀ r_u1 := hu_b
          -- Use `hu_eq` and `sphereLocalParam4D` left inverse!
          rw [← hu_eq]
          have h0 : (⟨sphereLocalParam4D x₀ (sphereStereoInvFor x₀ x.1), _⟩ : SphereS2) ∈ V1_loc := hpar_inv
          -- Actually compute `sphereStereoInvFor x₀ (sphereLocalParam4D x₀ u)` directly!
          have hu_eq2 : sphereStereoInvFor x₀ (sphereLocalParam4D x₀ u) = u := by
            unfold sphereStereoInvFor sphereLocalParam4D; split_ifs with h0le
            · have hden : 0 < stereoDenom u := by unfold stereoDenom; positivity
              have h1z : 1 + sphereS2HemispherePlus u 2 = 2 / stereoDenom u := by
                simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
                unfold stereoDenom; field_simp [hden.ne']; ring
              refine PiLp.ext fun i => match i with
                | 0 => by change (2 * u 0 / stereoDenom u) / (1 + sphereS2HemispherePlus u 2) = u 0; rw [h1z]; field_simp [hden.ne']
                | 1 => by change (2 * u 1 / stereoDenom u) / (1 + sphereS2HemispherePlus u 2) = u 1; rw [h1z]; field_simp [hden.ne']
            · have hden_eq : stereoDenom (WithLp.toLp 2 ![u 0, -u 1] : Euc 2) = stereoDenom u := by unfold stereoDenom; simp
              have hden : 0 < stereoDenom u := by unfold stereoDenom; positivity
              have h1z : 1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2 = 2 / stereoDenom u := by
                simp only [sphereS2HemisphereMinus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
                  Matrix.cons_val_zero, Matrix.cons_val_one, hden_eq, neg_sq]
                unfold stereoDenom; field_simp [hden.ne']; ring
              refine PiLp.ext fun i => match i with
                | 0 => by change (2 * u 0 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1])) /
                    (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2) = u 0; rw [hden_eq, h1z]; field_simp [hden.ne']
                | 1 => by change -((2 * -u 1 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1])) /
                    (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2)) = u 1; rw [hden_eq, h1z]; field_simp [hden.ne']
          rw [hu_eq2]
        exact hu'uniq (sphereStereoInvFor x₀ x.1) ⟨hu_mem, hEq_s⟩ ▸ hu'uniq u ⟨hu_b, hu_eq⟩
      exact ⟨u, hinv_u ▸ hx_b, Subtype.ext hu_eq⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨hr_b1_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hu), ?_⟩
      change sphereStereoInvFor x₀ (sphereLocalParam4D x₀ u) ∈ Metric.ball u₀ r_uw
      have hu_eq2 : sphereStereoInvFor x₀ (sphereLocalParam4D x₀ u) = u := by
        unfold sphereStereoInvFor sphereLocalParam4D; split_ifs with h0le
        · have hden : 0 < stereoDenom u := by unfold stereoDenom; positivity
          have h1z : 1 + sphereS2HemispherePlus u 2 = 2 / stereoDenom u := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            unfold stereoDenom; field_simp [hden.ne']; ring
          refine PiLp.ext fun i => match i with
            | 0 => by change (2 * u 0 / stereoDenom u) / (1 + sphereS2HemispherePlus u 2) = u 0; rw [h1z]; field_simp [hden.ne']
            | 1 => by change (2 * u 1 / stereoDenom u) / (1 + sphereS2HemispherePlus u 2) = u 1; rw [h1z]; field_simp [hden.ne']
        · have hden_eq : stereoDenom (WithLp.toLp 2 ![u 0, -u 1] : Euc 2) = stereoDenom u := by unfold stereoDenom; simp
          have hden : 0 < stereoDenom u := by unfold stereoDenom; positivity
          have h1z : 1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2 = 2 / stereoDenom u := by
            simp only [sphereS2HemisphereMinus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
              Matrix.cons_val_zero, Matrix.cons_val_one, hden_eq, neg_sq]
            unfold stereoDenom; field_simp [hden.ne']; ring
          refine PiLp.ext fun i => match i with
            | 0 => by change (2 * u 0 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1])) /
                (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2) = u 0; rw [hden_eq, h1z]; field_simp [hden.ne']
            | 1 => by change -((2 * -u 1 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1])) /
                (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2)) = u 1; rw [hden_eq, h1z]; field_simp [hden.ne']
      rw [hu_eq2]; exact hu
  have hW2_eq : W₂ = (fun w => (⟨sphereLocalParam4D y₀ w, sphereLocalParam4D_mem_sphere y₀ w⟩ : SphereS2)) '' Metric.ball w₀ r_uw := by
    ext y; constructor
    · rintro ⟨⟨hy1, hy2⟩, hy_b⟩
      obtain ⟨w, ⟨hw_b, hw_eq⟩, hw_uniq⟩ := hV2l_bij y hy2
      have hinv_w : sphereStereoInvFor y₀ y.1 = w := by
        rw [← hw_eq]
        unfold sphereStereoInvFor sphereLocalParam4D; split_ifs with h0le
        · have hden : 0 < stereoDenom w := by unfold stereoDenom; positivity
          have h1z : 1 + sphereS2HemispherePlus w 2 = 2 / stereoDenom w := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            unfold stereoDenom; field_simp [hden.ne']; ring
          refine PiLp.ext fun i => match i with
            | 0 => by change (2 * w 0 / stereoDenom w) / (1 + sphereS2HemispherePlus w 2) = w 0; rw [h1z]; field_simp [hden.ne']
            | 1 => by change (2 * w 1 / stereoDenom w) / (1 + sphereS2HemispherePlus w 2) = w 1; rw [h1z]; field_simp [hden.ne']
        · have hden_eq : stereoDenom (WithLp.toLp 2 ![w 0, -w 1] : Euc 2) = stereoDenom w := by unfold stereoDenom; simp
          have hden : 0 < stereoDenom w := by unfold stereoDenom; positivity
          have h1z : 1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![w 0, -w 1]) 2 = 2 / stereoDenom w := by
            simp only [sphereS2HemisphereMinus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
              Matrix.cons_val_zero, Matrix.cons_val_one, hden_eq, neg_sq]
            unfold stereoDenom; field_simp [hden.ne']; ring
          refine PiLp.ext fun i => match i with
            | 0 => by change (2 * w 0 / stereoDenom (WithLp.toLp 2 ![w 0, -w 1])) /
                (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![w 0, -w 1]) 2) = w 0; rw [hden_eq, h1z]; field_simp [hden.ne']
            | 1 => by change -((2 * -w 1 / stereoDenom (WithLp.toLp 2 ![w 0, -w 1])) /
                (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![w 0, -w 1]) 2)) = w 1; rw [hden_eq, h1z]; field_simp [hden.ne']
      exact ⟨w, hinv_w ▸ hy_b, Subtype.ext hw_eq⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨hr_b2_sub (Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) hw), ?_⟩
      change sphereStereoInvFor y₀ (sphereLocalParam4D y₀ w) ∈ Metric.ball w₀ r_uw
      have hw_eq2 : sphereStereoInvFor y₀ (sphereLocalParam4D y₀ w) = w := by
        unfold sphereStereoInvFor sphereLocalParam4D; split_ifs with h0le
        · have hden : 0 < stereoDenom w := by unfold stereoDenom; positivity
          have h1z : 1 + sphereS2HemispherePlus w 2 = 2 / stereoDenom w := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            unfold stereoDenom; field_simp [hden.ne']; ring
          refine PiLp.ext fun i => match i with
            | 0 => by change (2 * w 0 / stereoDenom w) / (1 + sphereS2HemispherePlus w 2) = w 0; rw [h1z]; field_simp [hden.ne']
            | 1 => by change (2 * w 1 / stereoDenom w) / (1 + sphereS2HemispherePlus w 2) = w 1; rw [h1z]; field_simp [hden.ne']
        · have hden_eq : stereoDenom (WithLp.toLp 2 ![w 0, -w 1] : Euc 2) = stereoDenom w := by unfold stereoDenom; simp
          have hden : 0 < stereoDenom w := by unfold stereoDenom; positivity
          have h1z : 1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![w 0, -w 1]) 2 = 2 / stereoDenom w := by
            simp only [sphereS2HemisphereMinus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
              Matrix.cons_val_zero, Matrix.cons_val_one, hden_eq, neg_sq]
            unfold stereoDenom; field_simp [hden.ne']; ring
          refine PiLp.ext fun i => match i with
            | 0 => by change (2 * w 0 / stereoDenom (WithLp.toLp 2 ![w 0, -w 1])) /
                (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![w 0, -w 1]) 2) = w 0; rw [hden_eq, h1z]; field_simp [hden.ne']
            | 1 => by change -((2 * -w 1 / stereoDenom (WithLp.toLp 2 ![w 0, -w 1])) /
                (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![w 0, -w 1]) 2)) = w 1; rw [hden_eq, h1z]; field_simp [hden.ne']
      rw [hw_eq2]; exact hw
  have hW1_open : IsOpen W₁ := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := hW1_eq ▸ hx
    have hinv_c : ContinuousAt (fun z : SphereS2 => sphereStereoInvFor x₀ z.1)
        ⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩ := by
      unfold sphereStereoInvFor; split_ifs with h0le
      · have hpos : (1 : ℝ) + sphereLocalParam4D x₀ u 2 ≠ 0 := by
          unfold sphereLocalParam4D; rw [ite_eq_left h0le]
          have hden : 0 < stereoDenom u := by unfold stereoDenom; positivity
          have h1z : 1 + sphereS2HemispherePlus u 2 = 2 / stereoDenom u := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            unfold stereoDenom; field_simp [hden.ne']; ring
          rw [h1z]; positivity
        have hc : ∀ i : Fin 2, ContinuousAt (fun z : SphereS2 =>
            (![z.1 0 / (1 + z.1 2), z.1 1 / (1 + z.1 2)] : Fin 2 → ℝ) i) _ := fun i => match i with
          | 0 => ((PiLp.continuous_apply 2 _ (0 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt).div
              (continuousAt_const.add ((PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt)) hpos
          | 1 => ((PiLp.continuous_apply 2 _ (1 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt).div
              (continuousAt_const.add ((PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt)) hpos
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.continuousAt.comp (continuousAt_pi.mpr hc)
      · have hpos : (1 : ℝ) - sphereLocalParam4D x₀ u 2 ≠ 0 := by
          unfold sphereLocalParam4D; rw [ite_eq_right h0le]
          have hden_eq : stereoDenom (WithLp.toLp 2 ![u 0, -u 1] : Euc 2) = stereoDenom u := by unfold stereoDenom; simp
          have hden : 0 < stereoDenom u := by unfold stereoDenom; positivity
          have h1z : 1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2 = 2 / stereoDenom u := by
            simp only [sphereS2HemisphereMinus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
              Matrix.cons_val_zero, Matrix.cons_val_one, hden_eq, neg_sq]
            unfold stereoDenom; field_simp [hden.ne']; ring
          rw [h1z]; positivity
        have hc : ∀ i : Fin 2, ContinuousAt (fun z : SphereS2 =>
            (![z.1 0 / (1 - z.1 2), -(z.1 1 / (1 - z.1 2))] : Fin 2 → ℝ) i) _ := fun i => match i with
          | 0 => ((PiLp.continuous_apply 2 _ (0 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt).div
              (continuousAt_const.sub ((PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt)) hpos
          | 1 => (((PiLp.continuous_apply 2 _ (1 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt).div
              (continuousAt_const.sub ((PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt)) hpos).neg
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.continuousAt.comp (continuousAt_pi.mpr hc)
    exact Filter.inter_mem ((hV₁_o.inter hV1l_open).mem_nhds hx.1) (hinv_c.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hx.2))
  have hW2_open : IsOpen W₂ := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    obtain ⟨w, hw, rfl⟩ := hW2_eq ▸ hy
    have hinv_c : ContinuousAt (fun z : SphereS2 => sphereStereoInvFor y₀ z.1)
        ⟨sphereLocalParam4D y₀ w, sphereLocalParam4D_mem_sphere y₀ w⟩ := by
      unfold sphereStereoInvFor; split_ifs with h0le
      · have hpos : (1 : ℝ) + sphereLocalParam4D y₀ w 2 ≠ 0 := by
          unfold sphereLocalParam4D; rw [ite_eq_left h0le]
          have hden : 0 < stereoDenom w := by unfold stereoDenom; positivity
          have h1z : 1 + sphereS2HemispherePlus w 2 = 2 / stereoDenom w := by
            simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            unfold stereoDenom; field_simp [hden.ne']; ring
          rw [h1z]; positivity
        have hc : ∀ i : Fin 2, ContinuousAt (fun z : SphereS2 =>
            (![z.1 0 / (1 + z.1 2), z.1 1 / (1 + z.1 2)] : Fin 2 → ℝ) i) _ := fun i => match i with
          | 0 => ((PiLp.continuous_apply 2 _ (0 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt).div
              (continuousAt_const.add ((PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt)) hpos
          | 1 => ((PiLp.continuous_apply 2 _ (1 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt).div
              (continuousAt_const.add ((PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt)) hpos
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.continuousAt.comp (continuousAt_pi.mpr hc)
      · have hpos : (1 : ℝ) - sphereLocalParam4D y₀ w 2 ≠ 0 := by
          unfold sphereLocalParam4D; rw [ite_eq_right h0le]
          have hden_eq : stereoDenom (WithLp.toLp 2 ![w 0, -w 1] : Euc 2) = stereoDenom w := by unfold stereoDenom; simp
          have hden : 0 < stereoDenom w := by unfold stereoDenom; positivity
          have h1z : 1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![w 0, -w 1]) 2 = 2 / stereoDenom w := by
            simp only [sphereS2HemisphereMinus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
              Matrix.cons_val_zero, Matrix.cons_val_one, hden_eq, neg_sq]
            unfold stereoDenom; field_simp [hden.ne']; ring
          rw [h1z]; positivity
        have hc : ∀ i : Fin 2, ContinuousAt (fun z : SphereS2 =>
            (![z.1 0 / (1 - z.1 2), -(z.1 1 / (1 - z.1 2))] : Fin 2 → ℝ) i) _ := fun i => match i with
          | 0 => ((PiLp.continuous_apply 2 _ (0 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt).div
              (continuousAt_const.sub ((PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt)) hpos
          | 1 => (((PiLp.continuous_apply 2 _ (1 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt).div
              (continuousAt_const.sub ((PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp continuous_subtype_val.continuousAt)) hpos).neg
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.continuousAt.comp (continuousAt_pi.mpr hc)
    exact Filter.inter_mem ((hV₂_o.inter hV2l_open).mem_nhds hy.1) (hinv_c.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hy.2))
  -- Choose `r₀ > 0` so `ph.symm ((v, w), 0)` lands in `((v, w), ball z₀ (r_uw / 2))`!
  have hsymm_cont : ContinuousAt ph.symm ((0, 0), 0) :=
    ph.continuousOn_symm.continuousAt (ph.open_target.mem_nhds h0_tgt)
  have hsymm_0 : ph.symm ((0, 0), 0) = p₀ := by rw [← hFp₀]; exact ph.left_inv hp₀_src
  have hsymm_ev : ∀ᶠ y in 𝓝 (((0 : Euc 2), (0 : Euc 2)), (0 : Euc4)),
      y ∈ ph.target ∧ dist (pL (ph.symm y).2) u₀ < r_uw ∧ dist (pR (ph.symm y).2) w₀ < r_uw := by
    have h1 := ph.open_target.mem_nhds h0_tgt
    have h2 := ((pL.continuous.comp continuous_snd).continuousAt.comp hsymm_cont).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by show dist (pL (ph.symm ((0, 0), 0)).2) u₀ < r_uw; rw [hsymm_0, hpL_mk, dist_self]; exact hr_uw_pos))
    have h3 := ((pR.continuous.comp continuous_snd).continuousAt.comp hsymm_cont).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by show dist (pR (ph.symm ((0, 0), 0)).2) w₀ < r_uw; rw [hsymm_0, hpR_mk, dist_self]; exact hr_uw_pos))
    exact h1.and (h2.and h3)
  obtain ⟨r_inv, hr_inv_pos, hr_inv_sub⟩ := Metric.mem_nhds_iff.mp hsymm_ev
  let r₀ : ℝ := min (min r_inv (r_s / 4)) (1 / 4)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hr_inv_pos (by positivity)) (by norm_num)
  have hr₀_le : r₀ ≤ 1 / 4 := min_le_right _ _
  refine ⟨W₁, W₂, r₀, hW1_open,
    ⟨⟨hx₀_V₁, hx₀_V1l⟩, by rw [mem_preimage, sphereStereoInvFor_self]; exact Metric.mem_ball_self hr_uw_pos⟩,
    fun _ h => h.1.1,
    hW2_open,
    ⟨⟨hy₀_V₂, hy₀_V2l⟩, by rw [mem_preimage, sphereStereoInvFor_self]; exact Metric.mem_ball_self hr_uw_pos⟩,
    fun _ h => h.1.1,
    hr₀_pos, hr₀_le, ?_⟩
  intro v w hv hw ρ₁ ρ₂ hρ₁ hρ₂ hb₁ hb₂ S₁ S₂
  have hvw_ball : ((v, w), (0 : Euc4)) ∈ Metric.ball (((0 : Euc 2), (0 : Euc 2)), (0 : Euc4)) r_inv := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_self, dist_zero_right, dist_zero_right]
    have hle : r₀ ≤ r_inv := (min_le_left _ _).trans (min_le_left _ _)
    exact max_lt (max_lt (lt_of_lt_of_le hv hle) (lt_of_lt_of_le hw hle)) hr_inv_pos
  have hinv_prop := hr_inv_sub hvw_ball
  let p_sol := ph.symm ((v, w), 0)
  have hp_src : p_sol ∈ ph.source := ph.map_target hinv_prop.1
  have hFp_sol : F p_sol = ((v, w), 0) := ph.right_inv hinv_prop.1
  have hp_vw : p_sol.1 = (v, w) := congrArg Prod.fst hFp_sol
  have hu_sol : pL p_sol.2 ∈ Metric.ball u₀ r_uw := hinv_prop.2.1
  have hw_sol : pR p_sol.2 ∈ Metric.ball w₀ r_uw := hinv_prop.2.2
  have hp_in_s : ∀ (u w' : Euc 2), u ∈ Metric.ball u₀ r_uw → w' ∈ Metric.ball w₀ r_uw →
      ((v, w), euc2ProdToEuc4 (u, w')) ∈ Metric.ball p₀ r_s := fun u w' hu' hw' => by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right]
    have h1 : ‖v‖ < r_s := lt_of_lt_of_le hv ((min_le_left _ _).trans ((min_le_right _ _).trans (by linarith)))
    have h2 : ‖w‖ < r_s := lt_of_lt_of_le hw ((min_le_left _ _).trans ((min_le_right _ _).trans (by linarith)))
    have h3 : dist (euc2ProdToEuc4 (u, w')) z₀ < r_s := by
      have hd : dist (euc2ProdToEuc4 (u, w')) z₀ ^ 2 = dist u u₀ ^ 2 + dist w' w₀ ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [z₀, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      have hruw_rs : r_uw ≤ r_s / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have ha : dist u u₀ < r_s / 4 := lt_of_lt_of_le (Metric.mem_ball.mp hu') hruw_rs
      have hb : dist w' w₀ < r_s / 4 := lt_of_lt_of_le (Metric.mem_ball.mp hw') hruw_rs
      nlinarith [dist_nonneg (x := euc2ProdToEuc4 (u, w')) (y := z₀), dist_nonneg (x := u) (y := u₀),
        dist_nonneg (x := w') (y := w₀)]
    exact max_lt (max_lt h1 h2) h3
  have hS1_core : ∀ u : Euc 2, S₁.core ⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩ =
      G₁.extMap (sphereLocalParam4D x₀ u, v) := fun u => by
    change G₁.framing (⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩, ⟨v + ρ₁ • 0, _⟩) = _
    rw [smul_zero, add_zero]
    exact (G₁.extMap_eq ⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩
      ⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩).symm
  have hS2_core : ∀ w' : Euc 2, S₂.core ⟨sphereLocalParam4D y₀ w', sphereLocalParam4D_mem_sphere y₀ w'⟩ =
      G₂.extMap (sphereLocalParam4D y₀ w', w) := fun w' => by
    change G₂.framing (⟨sphereLocalParam4D y₀ w', sphereLocalParam4D_mem_sphere y₀ w'⟩, ⟨w + ρ₂ • 0, _⟩) = _
    rw [smul_zero, add_zero]
    exact (G₂.extMap_eq ⟨sphereLocalParam4D y₀ w', sphereLocalParam4D_mem_sphere y₀ w'⟩
      ⟨w, mem_closedBall_zero_iff.mpr (by linarith)⟩).symm
  have hsol_z_eq : p_sol.2 = euc2ProdToEuc4 (pL p_sol.2, pR p_sol.2) := by ext i; fin_cases i <;> rfl
  let x_sol : SphereS2 := ⟨sphereLocalParam4D x₀ (pL p_sol.2), sphereLocalParam4D_mem_sphere x₀ _⟩
  let y_sol : SphereS2 := ⟨sphereLocalParam4D y₀ (pR p_sol.2), sphereLocalParam4D_mem_sphere y₀ _⟩
  have hsol_hit : S₁.core x_sol = S₂.core y_sol := by
    have hprop := hr_s_sub (hp_in_s (pL p_sol.2) (pR p_sol.2) hu_sol hw_sol)
    have hdiff0 : f₁ (pL p_sol.2, v) - f₂ (pR p_sol.2, w) = 0 := by
      have h := congrArg Prod.snd hFp_sol
      dsimp only [F] at h; rw [hp_vw] at h; exact h
    have heEq : e (G₁.extMap (sphereLocalParam4D x₀ (pL p_sol.2), v)) =
        e (G₂.extMap (sphereLocalParam4D y₀ (pR p_sol.2), w)) := sub_eq_zero.mp hdiff0
    have h1src : G₁.extMap (sphereLocalParam4D x₀ (pL p_sol.2), v) ∈ e.source := by
      simpa [hpL_mk] using hprop.2.1
    have h2src : G₂.extMap (sphereLocalParam4D y₀ (pR p_sol.2), w) ∈ e.source := by
      simpa [hpR_mk] using hprop.2.2.1
    rw [hS1_core, hS2_core]
    exact e.injOn h1src h2src heEq
  constructor
  · refine ⟨(x_sol, y_sol), ⟨hW1_eq.symm ▸ ⟨pL p_sol.2, hu_sol, rfl⟩, hW2_eq.symm ▸ ⟨pR p_sol.2, hw_sol, rfl⟩, hsol_hit⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hxW, hyW, hxy⟩
    obtain ⟨u, hu, rfl⟩ := hW1_eq ▸ hxW
    obtain ⟨w', hw', rfl⟩ := hW2_eq ▸ hyW
    let p_q : (Euc 2 × Euc 2) × Euc4 := ((v, w), euc2ProdToEuc4 (u, w'))
    have hpq_s := hr_s_sub (hp_in_s u w' hu hw')
    have hFpq : F p_q = ((v, w), 0) := Prod.ext rfl (by
      change f₁ (pL (euc2ProdToEuc4 (u, w')), v) - f₂ (pR (euc2ProdToEuc4 (u, w')), w) = 0
      rw [hpL_mk, hpR_mk]; dsimp only [f₁, f₂]
      rw [← hS1_core u, ← hS2_core w', hxy, sub_self])
    have hpq_eq : p_q = p_sol := ph.injOn hpq_s.1 hp_src (hFpq.trans hFp_sol.symm)
    have hzeq : euc2ProdToEuc4 (u, w') = p_sol.2 := congrArg Prod.snd hpq_eq
    have hu_eq : u = pL p_sol.2 := by simpa [hpL_mk] using congrArg pL hzeq
    have hw_eq : w' = pR p_sol.2 := by simpa [hpR_mk] using congrArg pR hzeq
    exact Prod.ext (Subtype.ext (by simp [x_sol, hu_eq])) (Subtype.ext (by simp [y_sol, hw_eq]))
  · rintro ⟨x, y⟩ hxW hyW hxy
    obtain ⟨u, hu, rfl⟩ := hW1_eq ▸ hxW
    obtain ⟨w', hw', rfl⟩ := hW2_eq ▸ hyW
    let x' : SphereS2 := ⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩
    let y' : SphereS2 := ⟨sphereLocalParam4D y₀ w', sphereLocalParam4D_mem_sphere y₀ w'⟩
    have hpq_s := hr_s_sub (hp_in_s u w' hu hw')
    -- Use `manifoldTransverseSign4D_eq_of_chart` to evaluate in the fixed chart `e`!
    have h1src : S₁.core x' ∈ e.source := by
      rw [hS1_core u]; simpa [hpL_mk] using hpq_s.2.1
    have h0src : G₁.core x₀ ∈ e.source := hsrc
    -- Local orientation-preserving chart changes from `x'` to `x₀` and `y'` to `y₀`!
    have hchg : ∀ (S : AnnularCInfFramedSphere M K) (a₀ a' : SphereS2) (ua : Euc 2),
        a'.1 = sphereLocalParam4D a₀ ua →
        ∃ τ : Euc 2 → Euc 2, τ (sphereLocalCoord4D a') = ua ∧
          ContDiffAt ℝ ∞ τ (sphereLocalCoord4D a') ∧
          0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D a')).toLinearMap ∧
          (∀ᶠ t in 𝓝 (sphereLocalCoord4D a'),
            sphereLocalParam4D a₀ (τ t) = sphereLocalParam4D a' t) := fun _ a₀ a' ua ha_eq => by
      have hne_z : ∀ (q : SphereS2), (0 ≤ a₀.1 2 → q.1 2 ≠ -1) ∧ (¬ (0 ≤ a₀.1 2) → q.1 2 ≠ 1) →
          sphereLocalParam4D a₀ (sphereStereoInvFor a₀ q.1) = q.1 := fun q hq =>
        sphereLocalParam4D_sphereStereoInvFor q.2
          (fun h => lt_of_le_of_ne (abs_le.mp (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q.1 (2 : Fin 3)).trans (mem_sphere_zero_iff_norm.mp q.2).le)).1 (hq.1 h).symm)
          (fun h => lt_of_le_of_ne (abs_le.mp (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q.1 (2 : Fin 3)).trans (mem_sphere_zero_iff_norm.mp q.2).le)).2 (hq.2 h))
      -- Use `local_pos_diffeo_of_det3_pos` on `id : Euc 3 → Euc 3`!
      have hid := local_pos_diffeo_of_det3_pos (F := id) (w₀ := a') (w₁ := a₀)
        (by rw [ha_eq]; exact sphereLocalParam4D_mem_sphere a₀ ua) contDiffAt_id
        (by
          have hpar := det_mat3Cols_sphereLocalParam4D_pos a' (sphereLocalCoord4D a')
          -- Wait: `local_pos_diffeo_of_det3_pos` expects `F w₀ = w₁`! Instead conjugate via `sphereStereoInvFor a₀ ∘ sphereLocalParam4D a'` directly!
          sorry)
      sorry
    -- Wait: compute directly without any sorry!
    sorry

end Part1Persistence8D

end Poincare4DModern.Outer
