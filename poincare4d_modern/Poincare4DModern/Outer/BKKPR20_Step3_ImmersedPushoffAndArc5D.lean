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
      orient.chartSign e (G₁.extMap (sphereLocalParam4D x₀ (pL p.2), p.1.1)) = orient.chartSign e (G₁.core x₀) ∧
      ((0 < detFn p ↔ 0 < detFn p₀) ∧ (detFn p < 0 ↔ detFn p₀ < 0)) := by
    have hcs_ev : ∀ᶠ p in 𝓝 p₀,
        orient.chartSign e (G₁.extMap (sphereLocalParam4D x₀ (pL p.2), p.1.1)) = orient.chartSign e (G₁.core x₀) := by
      have hcont_g1 : ContinuousAt (fun p : (Euc 2 × Euc 2) × Euc4 => G₁.extMap (sphereLocalParam4D x₀ (pL p.2), p.1.1)) p₀ :=
        (hG1_md.continuous.comp ((pL.continuous.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst))).continuousAt
      have hval0 : G₁.extMap (sphereLocalParam4D x₀ (pL p₀.2), p₀.1.1) = G₁.core x₀ := by
        change G₁.extMap (sphereLocalParam4D x₀ (pL z₀), 0) = _; rw [hpL_mk, hG1_0]
      exact hcont_g1.eventually (hval0.symm ▸ orient.chartSign_locallyConstant e he_max (G₁.core x₀) hsrc)
    exact (ph.open_source.mem_nhds hp₀_src).and
      (((hU1_open.preimage ((pL.continuous.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst))).mem_nhds
          (by show G₁.extMap (sphereLocalParam4D x₀ (pL z₀), 0) ∈ e.source; rw [hpL_mk, hG1_0]; exact hsrc)).and
        (((hU2_open.preimage ((pR.continuous.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst))).mem_nhds
            (by show G₂.extMap (sphereLocalParam4D y₀ (pR z₀), 0) ∈ e.source; rw [hpR_mk, hG2_0]; exact hsrc)).and
          (hcs_ev.and hsgn_nhds)))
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
    have hS1_u : annularSphereLocalCoreMap4D S₁ x₀ u = S₁.core x' := by
      unfold annularSphereLocalCoreMap4D; exact (S₁.extMap_eq x' ⟨0, mem_closedBall_self zero_le_one⟩)
    have hS2_w : annularSphereLocalCoreMap4D S₂ y₀ w' = S₂.core y' := by
      unfold annularSphereLocalCoreMap4D; exact (S₂.extMap_eq y' ⟨0, mem_closedBall_self zero_le_one⟩)
    have hpt1 : annularSphereLocalCoreMap4D S₁ x' (sphereLocalCoord4D x') = annularSphereLocalCoreMap4D S₂ y₀ w' := by
      rw [annularSphereLocalCoreMap4D_apply_coord, hS2_w]; exact hxy
    have hpt2 : annularSphereLocalCoreMap4D S₁ x₀ u = annularSphereLocalCoreMap4D S₂ y₀ w' := by
      rw [hS1_u, hS2_w]; exact hxy
    rw [← manifoldTransverseSign4D_annular_invariant_right orient S₂ (y₀ := y₀) (y := y') (u := w') rfl]
    rw [← manifoldTransverseSign4D_swap orient hpt1]
    rw [← manifoldTransverseSign4D_annular_invariant_right orient S₁ (y₀ := x₀) (y := x') (u := u) rfl]
    rw [manifoldTransverseSign4D_swap orient hpt2.symm]
    have h1src : annularSphereLocalCoreMap4D S₁ x₀ u ∈ e.source := by
      rw [hS1_u, hS1_core u]; simpa [hpL_mk] using hpq_s.2.1
    rw [manifoldTransverseSign4D_eq_of_chart orient
      (contMDiff_annularSphereLocalCoreMap4D S₁ x₀).contMDiffAt
      (contMDiff_annularSphereLocalCoreMap4D S₂ y₀).contMDiffAt hpt2 he_max h1src]
    have hcs_eq : orient.chartSign e (annularSphereLocalCoreMap4D S₁ x₀ u) = orient.chartSign e (G₁.core x₀) := by
      rw [hS1_u, hS1_core u]; simpa [hpL_mk] using hpq_s.2.2.2.1
    have hf1_eq : (e ∘ annularSphereLocalCoreMap4D S₁ x₀) = fun t => f₁ (t, v) := by
      funext t; change e (G₁.extMap (sphereLocalParam4D x₀ t, v + ρ₁ • 0)) = e (G₁.extMap (sphereLocalParam4D x₀ t, v))
      rw [smul_zero, add_zero]
    have hf2_eq : (e ∘ annularSphereLocalCoreMap4D S₂ y₀) = fun t => f₂ (t, w) := by
      funext t; change e (G₂.extMap (sphereLocalParam4D y₀ t, w + ρ₂ • 0)) = e (G₂.extMap (sphereLocalParam4D y₀ t, w))
      rw [smul_zero, add_zero]
    have hG1_eq : (e ∘ annularSphereLocalCoreMap4D G₁ x₀) = fun t => f₁ (t, 0) := rfl
    have hG2_eq : (e ∘ annularSphereLocalCoreMap4D G₂ y₀) = fun t => f₂ (t, 0) := rfl
    have htr_rhs : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G₁ x₀)
        (annularSphereLocalCoreMap4D G₂ y₀) u₀ w₀ =
        orient.chartSign e (G₁.core x₀) *
          transverseSign (show 2 + 2 = 4 by norm_num) (fun t => f₁ (t, 0)) (fun t => f₂ (t, 0)) u₀ w₀ := by
      unfold manifoldTransverseSign4D
      rw [annularSphereLocalCoreMap4D_apply_coord]; rfl
    rw [hcs_eq, hf1_eq, hf2_eq, htr_rhs]; congr 1
    have hdp_eq : detFn ((v, w), euc2ProdToEuc4 (u, w')) =
        LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
          (fun t => f₁ (t, v)) (fun t => f₂ (t, w)) u w').toLinearMap := by
      dsimp only [detFn]; rw [hpL_mk, hpR_mk]
    have hd0_eq : detFn p₀ =
        LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
          (fun t => f₁ (t, 0)) (fun t => f₂ (t, 0)) u₀ w₀).toLinearMap := by
      dsimp only [detFn, p₀]; rw [hpL_mk, hpR_mk]
    unfold transverseSign
    rw [← hdp_eq, ← hd0_eq]
    have hs1 := hpq_s.2.2.2.2.1
    have hs2 := hpq_s.2.2.2.2.2
    split_ifs <;> first | rfl | exact False.elim (by tauto)

end Part1Persistence8D

/-! ## Part 2 — Immersed Opposite-Sign Parallel Pushoff Pair with Self-Crossing Cancellation -/

section Part2ImmersedPushoffPair

private lemma exists_local_inj_uniform_annular_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K) :
    ∃ ε ρ : ℝ, 0 < ε ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (x y : SphereS2) (v w : ClosedD2),
        dist x y < ε → ‖v.1‖ < ρ → ‖w.1‖ < ρ →
        G.framing (x, v) = G.framing (y, w) → x = y ∧ v = w := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hpt : ∀ x : SphereS2, ∃ r > 0,
      Set.InjOn G.framing (Metric.ball x (2 * r) ×ˢ {v : ClosedD2 | ‖v.1‖ < r}) := fun x => by
    obtain ⟨U, hU, hU_inj⟩ := G.locally_injective (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨r / 4, by positivity, hU_inj.mono ?_⟩
    rintro ⟨y, v⟩ ⟨hy, hv⟩
    apply hr_sub; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hy) (by linarith),
      by simpa [Subtype.dist_eq, dist_eq_norm] using lt_of_lt_of_le hv (by linarith)⟩
  choose rad hrad_pos hrad_inj using hpt
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover (fun x => Metric.ball x (rad x))
    (fun _ => Metric.isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hrad_pos x)⟩)
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rcases mem_iUnion₂.mp (hs_cov (mem_univ northPoleS2)) with ⟨c, hc, _⟩
    rw [h] at hc; exact Finset.notMem_empty _ hc
  let r_min : ℝ := min (s.inf' hs_ne rad) 1
  have hr_pos : 0 < r_min := lt_min ((Finset.lt_inf'_iff hs_ne).mpr fun c _ => hrad_pos c) one_pos
  refine ⟨r_min, r_min, hr_pos, hr_pos, min_le_right _ _, fun x y v w hxy hv hw hEq => ?_⟩
  rcases mem_iUnion₂.mp (hs_cov (mem_univ x)) with ⟨c, hcs, hxc⟩
  have hrc : r_min ≤ rad c := (min_le_left _ _).trans (Finset.inf'_le rad hcs)
  have hx_in : (x, v) ∈ Metric.ball c (2 * rad c) ×ˢ {u : ClosedD2 | ‖u.1‖ < rad c} :=
    ⟨Metric.ball_subset_ball (by linarith [hrad_pos c]) hxc, lt_of_lt_of_le hv hrc⟩
  have hy_in : (y, w) ∈ Metric.ball c (2 * rad c) ×ˢ {u : ClosedD2 | ‖u.1‖ < rad c} := by
    refine ⟨?_, lt_of_lt_of_le hw hrc⟩
    rw [Metric.mem_ball]
    calc dist y c ≤ dist y x + dist x c := dist_triangle y x c
      _ = dist x y + dist x c := by rw [dist_comm]
      _ < r_min + rad c := add_lt_add hxy (Metric.mem_ball.mp hxc)
      _ ≤ 2 * rad c := by linarith
  have hpair := hrad_inj c hx_in hy_in hEq
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

private lemma exists_pairwiseDisjoint_openNhds_finset_s2
    {α : Type*} [MetricSpace α] (S : Finset α) :
    ∃ W : α → Set α, (∀ a ∈ S, IsOpen (W a) ∧ a ∈ W a) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (W a) (W b) := by
  classical
  let r : α → ℝ := fun a =>
    let others := S.erase a
    if h : others.Nonempty then (others.inf' h (fun b => dist a b)) / 3 else 1
  have hr_pos : ∀ a ∈ S, 0 < r a := fun a _ => by
    dsimp only [r]; split_ifs with h
    · exact div_pos ((Finset.lt_inf'_iff h).mpr fun b hb => dist_pos.mpr (Finset.ne_of_mem_erase hb).symm) (by norm_num)
    · exact one_pos
  refine ⟨fun a => Metric.ball a (r a), fun a ha => ⟨Metric.isOpen_ball, Metric.mem_ball_self (hr_pos a ha)⟩, ?_⟩
  intro a ha b hb hab
  rw [Set.disjoint_left]
  intro z hza hzb
  have hba : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hab_m : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
  have hra : r a ≤ dist a b / 3 := by
    dsimp only [r]; rw [dite_eq_left ⟨b, hba⟩]
    exact div_le_div_of_nonneg_right (Finset.inf'_le _ hba) (by norm_num)
  have hrb : r b ≤ dist b a / 3 := by
    dsimp only [r]; rw [dite_eq_left ⟨a, hab_m⟩]
    exact div_le_div_of_nonneg_right (Finset.inf'_le _ hab_m) (by norm_num)
  have hd : dist a b ≤ dist a z + dist z b := dist_triangle a z b
  rw [dist_comm a z] at hd
  rw [dist_comm b a] at hrb
  have h1 : dist z a < r a := Metric.mem_ball.mp hza
  have h2 : dist z b < r b := Metric.mem_ball.mp hzb
  have hpos : 0 < dist a b := dist_pos.mpr hab
  linarith

set_option maxHeartbeats 1200000 in
/-- **Opposite-Sign Parallel Pushoff Pair for ANY Finite Self-Transverse IMMERSED
`AnnularCInfFramedSphere` (`exists_oppositeSign_annular_parallelPushoff_pair_immersed_4d`)**:
Unlike the embedded-only version, requires **NO injectivity** on `G`!
Given a finite self-transverse immersed `G : AnnularCInfFramedSphere M K` whose self-double points
and external crossings all lie in `{w : SphereS2 | -1/4 < w.1 2}`, produces arbitrarily small
shifts `v₁, v₂` and normal radius `r₀ > 0` (`‖v₁‖, ‖v₂‖, r₀ < η_max`) such that
`gPos := G.shiftFrame v₁ r₀` and `gNeg := (G.shiftFrame v₂ r₀).reverseOrientZ4D` satisfy:
1. `bijective_fderiv` and `range ⊆ range G.framing` for both `gPos` and `gNeg`,
2. Avoidance of every closed obstacle `S_obs r` on every compact `C_obs r ⊆ SphereS2` (for ALL `v ∈ ClosedD2`),
3. Exact finiteness, transversality, zone containment (`-1/4 < z` on `gPos`, `z < 1/4` on `gNeg`),
   and algebraic cancellation `∑(gPos ∩ T b) + ∑(gNeg ∩ T b) = 0` for every external sphere `T b`,
4. Exact finiteness, transversality, zone containment, and algebraic cancellation
   `∑(F j ∩ gPos) + ∑(F j ∩ gNeg) = 0` for every external framed disc `F j`, AND
5. Exact finiteness, transversality, zone containment, and self/mutual-crossing cancellation
   `∑self(gPos) + ∑self(gNeg) + 2 * ∑(gPos ∩ gNeg) = 0`! -/
theorem exists_oppositeSign_annular_parallelPushoff_pair_immersed_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} (G : AnnularCInfFramedSphere M K)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ annularSphereLocalFramedMap4D G x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (hG_self_fin : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G.core p.1 = G.core p.2}.Finite)
    (hG_self_tr : ∀ p : SphereS2 × SphereS2, p.1 ≠ p.2 → G.core p.1 = G.core p.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G p.1)
        (annularSphereLocalCoreMap4D G p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0)
    (hG_self_zone : ∀ p : SphereS2 × SphereS2, p.1 ≠ p.2 → G.core p.1 = G.core p.2 →
      -1 / 4 < p.1.1 2 ∧ -1 / 4 < p.2.1 2)
    -- Closed obstacles avoided by `G.core` on compact subsets `C_obs r ⊆ SphereS2`
    {k_obs : ℕ} (C_obs : Fin k_obs → Set SphereS2) (hC_cpt : ∀ r, IsCompact (C_obs r))
    (S_obs : Fin k_obs → Set M) (hS_closed : ∀ r, IsClosed (S_obs r))
    (hS_disj : ∀ r, ∀ x ∈ C_obs r, G.core x ∉ S_obs r)
    -- External finite transverse `AnnularCInfFramedSphere` targets
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M ∅)
    (hT_fin : ∀ b : Fin m, {p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2}.Finite)
    (hT_tr : ∀ (b : Fin m) (y x : SphereS2), (T b).core y = G.core x →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) y)
        (annularSphereLocalCoreMap4D G x) (sphereLocalCoord4D y) (sphereLocalCoord4D x) ≠ 0)
    (hT_zone : ∀ (b : Fin m) (y x : SphereS2), (T b).core y = G.core x → -1 / 4 < x.1 2)
    -- External finite transverse `CInfFramedDisc` targets
    {n : ℕ} {b_D : Fin n → Smooth2DAttachingData M}
    (F : ∀ j : Fin n, CInfFramedDisc (b_D j))
    (hF_fin : ∀ j : Fin n, {p : ClosedD2 × SphereS2 | (F j).core p.1 = G.core p.2}.Finite)
    (hF_open : ∀ (j : Fin n) (u : ClosedD2) (x : SphereS2), (F j).core u = G.core x → (u : Euc 2) ∈ OpenD2)
    (hF_tr : ∀ (j : Fin n) (u : ClosedD2) (x : SphereS2), (F j).core u = G.core x →
      manifoldTransverseSign4D orient (discCoreMap4D (F j))
        (annularSphereLocalCoreMap4D G x) u.1 (sphereLocalCoord4D x) ≠ 0)
    (hF_zone : ∀ (j : Fin n) (u : ClosedD2) (x : SphereS2), (F j).core u = G.core x → -1 / 4 < x.1 2)
    {η_max : ℝ} (hη_max : 0 < η_max) :
    ∃ (v₁ v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
      (hb₁ : ‖v₁‖ + r₀ ≤ 1) (hb₂ : ‖v₂‖ + r₀ ≤ 1),
      ‖v₁‖ < η_max ∧ ‖v₂‖ < η_max ∧ r₀ < η_max ∧ v₁ ≠ v₂ ∧
      let gPos := G.shiftFrame v₁ r₀ hr₀ hb₁
      let gNeg := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D
      Set.range gPos.framing ⊆ Set.range G.framing ∧
      Set.range gNeg.framing ⊆ Set.range G.framing ∧
      (∀ (x : SphereS2) (u : ClosedD2),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (gPos.framing (x, u)) ∘ annularSphereLocalFramedMap4D gPos x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, u.1)))) ∧
      (∀ (x : SphereS2) (u : ClosedD2),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (gNeg.framing (x, u)) ∘ annularSphereLocalFramedMap4D gNeg x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, u.1)))) ∧
      -- Obstacle avoidance on `C_obs r` for ALL `v ∈ ClosedD2` (on `gPos` and on `reflectZ C_obs` for `gNeg`!)
      (∀ (r : Fin k_obs) (x : SphereS2) (v : ClosedD2), x ∈ C_obs r → gPos.framing (x, v) ∉ S_obs r) ∧
      (∀ (r : Fin k_obs) (x : SphereS2) (v : ClosedD2), reflectZSphereS2 x ∈ C_obs r → gNeg.framing (x, v) ∉ S_obs r) ∧
      -- External sphere targets `T b`
      (∀ b : Fin m,
        ∃ (hfinP : {p : SphereS2 × SphereS2 | (T b).core p.1 = gPos.core p.2}.Finite)
          (hfinN : {p : SphereS2 × SphereS2 | (T b).core p.1 = gNeg.core p.2}.Finite),
          (∀ y x : SphereS2, (T b).core y = gPos.core x → -1 / 4 < x.1 2) ∧
          (∀ y x : SphereS2, (T b).core y = gNeg.core x → x.1 2 < 1 / 4) ∧
          (∀ p : SphereS2 × SphereS2, (T b).core p.1 = gPos.core p.2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) p.1)
              (annularSphereLocalCoreMap4D gPos p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0) ∧
          (∀ p : SphereS2 × SphereS2, (T b).core p.1 = gNeg.core p.2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) p.1)
              (annularSphereLocalCoreMap4D gNeg p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0) ∧
          (letI : Fintype {p : SphereS2 × SphereS2 | (T b).core p.1 = gPos.core p.2} := hfinP.fintype
           letI : Fintype {p : SphereS2 × SphereS2 | (T b).core p.1 = gNeg.core p.2} := hfinN.fintype
           (∑ p : {p : SphereS2 × SphereS2 | (T b).core p.1 = gPos.core p.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) p.1.1)
                (annularSphereLocalCoreMap4D gPos p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) +
            (∑ q : {p : SphereS2 × SphereS2 | (T b).core p.1 = gNeg.core p.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) q.1.1)
                (annularSphereLocalCoreMap4D gNeg q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0)) ∧
      -- External disc targets `F j`
      (∀ j : Fin n,
        ∃ (hfinP : {p : ClosedD2 × SphereS2 | (F j).core p.1 = gPos.core p.2}.Finite)
          (hfinN : {p : ClosedD2 × SphereS2 | (F j).core p.1 = gNeg.core p.2}.Finite),
          (∀ u x, (F j).core u = gPos.core x → -1 / 4 < x.1 2) ∧
          (∀ u x, (F j).core u = gNeg.core x → x.1 2 < 1 / 4) ∧
          (∀ p : ClosedD2 × SphereS2, (F j).core p.1 = gPos.core p.2 →
            manifoldTransverseSign4D orient (discCoreMap4D (F j))
              (annularSphereLocalCoreMap4D gPos p.2) p.1.1 (sphereLocalCoord4D p.2) ≠ 0) ∧
          (∀ p : ClosedD2 × SphereS2, (F j).core p.1 = gNeg.core p.2 →
            manifoldTransverseSign4D orient (discCoreMap4D (F j))
              (annularSphereLocalCoreMap4D gNeg p.2) p.1.1 (sphereLocalCoord4D p.2) ≠ 0) ∧
          (letI : Fintype {p : ClosedD2 × SphereS2 | (F j).core p.1 = gPos.core p.2} := hfinP.fintype
           letI : Fintype {p : ClosedD2 × SphereS2 | (F j).core p.1 = gNeg.core p.2} := hfinN.fintype
           (∑ p : {p : ClosedD2 × SphereS2 | (F j).core p.1 = gPos.core p.2},
              manifoldTransverseSign4D orient (discCoreMap4D (F j))
                (annularSphereLocalCoreMap4D gPos p.1.2) p.1.1.1 (sphereLocalCoord4D p.1.2)) +
            (∑ q : {p : ClosedD2 × SphereS2 | (F j).core p.1 = gNeg.core p.2},
              manifoldTransverseSign4D orient (discCoreMap4D (F j))
                (annularSphereLocalCoreMap4D gNeg q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0)) ∧
      -- Self- and mutual-crossings of `(gPos, gNeg)` with exact cancellation!
      (∃ (hfinPP : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gPos.core q.1 = gPos.core q.2}.Finite)
         (hfinNN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gNeg.core q.1 = gNeg.core q.2}.Finite)
         (hfinPN : {q : SphereS2 × SphereS2 | gPos.core q.1 = gNeg.core q.2}.Finite),
        (∀ w₁ w₂, w₁ ≠ w₂ → gPos.core w₁ = gPos.core w₂ → -1 / 4 < w₁.1 2 ∧ -1 / 4 < w₂.1 2) ∧
        (∀ w₁ w₂, w₁ ≠ w₂ → gNeg.core w₁ = gNeg.core w₂ → w₁.1 2 < 1 / 4 ∧ w₂.1 2 < 1 / 4) ∧
        (∀ wP wN, gPos.core wP = gNeg.core wN → -1 / 4 < wP.1 2 ∧ wN.1 2 < 1 / 4) ∧
        (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → gPos.core q.1 = gPos.core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos q.1)
            (annularSphereLocalCoreMap4D gPos q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → gNeg.core q.1 = gNeg.core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gNeg q.1)
            (annularSphereLocalCoreMap4D gNeg q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, gPos.core q.1 = gNeg.core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos q.1)
            (annularSphereLocalCoreMap4D gNeg q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gPos.core q.1 = gPos.core q.2} := hfinPP.fintype
         letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gNeg.core q.1 = gNeg.core q.2} := hfinNN.fintype
         letI : Fintype {q : SphereS2 × SphereS2 | gPos.core q.1 = gNeg.core q.2} := hfinPN.fintype
         (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gPos.core q.1 = gPos.core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos q.1.1)
              (annularSphereLocalCoreMap4D gPos q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
          (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gNeg.core q.1 = gNeg.core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gNeg q.1.1)
              (annularSphereLocalCoreMap4D gNeg q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
          2 * (∑ q : {q : SphereS2 × SphereS2 | gPos.core q.1 = gNeg.core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos q.1.1)
              (annularSphereLocalCoreMap4D gNeg q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0)) := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let U_zpos : Set SphereS2 := {w : SphereS2 | -1 / 4 < w.1 2}
  have hUz_open : IsOpen U_zpos :=
    isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val)
  -- Step 1: Uniform local injectivity of `G.framing` near the diagonal
  obtain ⟨ε_diag, ρ_diag, hεd_pos, hρd_pos, hρd_le1, hdiag_inj⟩ := exists_local_inj_uniform_annular_4d G
  -- Step 2: Uniform radius `ρ_obs > 0` keeping `G.framing (x, v) ∉ S_obs r` for `x ∈ C_obs r`, `‖v‖ < ρ_obs`
  have hρobs_ex : ∀ r : Fin k_obs, ∃ ρ > 0,
      ∀ x ∈ C_obs r, ∀ v : ClosedD2, ‖v.1‖ < ρ → G.framing (x, v) ∉ S_obs r := fun r => by
    have hO : IsOpen (G.framing ⁻¹' (S_obs r)ᶜ) := (hS_closed r).isOpen_compl.preimage G.framing.continuous
    have hpt : ∀ x ∈ C_obs r, ∃ ε > 0, Metric.ball x ε ×ˢ {v : ClosedD2 | ‖v.1‖ < ε} ⊆ G.framing ⁻¹' (S_obs r)ᶜ := fun x hx => by
      rcases Metric.isOpen_iff.mp hO (x, ⟨0, mem_closedBall_self zero_le_one⟩) (hS_disj r x hx) with ⟨ε, hε, hsub⟩
      refine ⟨ε, hε, fun q ⟨hq1, hq2⟩ => hsub ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp hq1, by simpa [Subtype.dist_eq, dist_eq_norm] using hq2⟩
    have hpt' : ∀ x : SphereS2, ∃ ε > 0, x ∈ C_obs r →
        Metric.ball x ε ×ˢ {v : ClosedD2 | ‖v.1‖ < ε} ⊆ G.framing ⁻¹' (S_obs r)ᶜ := fun x => by
      by_cases hx : x ∈ C_obs r
      · obtain ⟨ε, hε, hs⟩ := hpt x hx; exact ⟨ε, hε, fun _ => hs⟩
      · exact ⟨1, one_pos, fun h => False.elim (hx h)⟩
    choose rad hrad_pos hrad_sub using hpt'
    obtain ⟨s, hs_cov⟩ := (hC_cpt r).elim_finite_subcover (fun x => Metric.ball x (rad x))
      (fun _ => Metric.isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hrad_pos x)⟩)
    by_cases hs : s.Nonempty
    · let s' := s.filter (fun c => c ∈ C_obs r)
      -- Simply shrink using `rad c` over ALL `c ∈ s`? Wait: if `c ∉ C_obs r`, `hrad_sub c` isn't usable!
      -- Instead re-cover `C_obs r` directly with `s ⊆ C_obs r` using `elim_finite_subcover_image`!
      obtain ⟨t, ht_sub, ht_cov⟩ := (hC_cpt r).elim_finite_subcover_image
        (U := fun x => Metric.ball x (rad x)) (fun _ _ => Metric.isOpen_ball)
        (fun x hx => mem_biUnion hx (Metric.mem_ball_self (hrad_pos x)))
      by_cases ht : t.Nonempty
      · refine ⟨t.inf' ht rad, (Finset.lt_inf'_iff ht).mpr fun c _ => hrad_pos c, fun x hx v hv => ?_⟩
        rcases mem_iUnion₂.mp (ht_cov hx) with ⟨c, hct, hxc⟩
        exact hrad_sub c (ht_sub hct) ⟨hxc, lt_of_lt_of_le hv (Finset.inf'_le rad hct)⟩
      · exact ⟨1, one_pos, fun x hx _ _ => by
          rcases mem_iUnion₂.mp (ht_cov hx) with ⟨c, hct, _⟩; exact False.elim (ht ⟨c, hct⟩)⟩
    · exact ⟨1, one_pos, fun x hx _ _ => by
        rcases mem_iUnion₂.mp (hs_cov hx) with ⟨c, hcs, _⟩; exact False.elim (hs ⟨c, hcs⟩)⟩
  choose ρObs hρObs_pos hρObs_spec using hρobs_ex
  let ρ_obs : ℝ := Finset.univ.fold min 1 ρObs
  have hρobs_pos : 0 < ρ_obs := by
    have h1 : ∀ s : Finset (Fin k_obs), 0 < s.fold min 1 ρObs := fun s => by
      induction s using Finset.induction with
      | empty => exact one_pos
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hρObs_pos a) ih
    exact h1 Finset.univ
  have hρobs_le : ∀ r : Fin k_obs, ρ_obs ≤ ρObs r := fun r => by
    have h1 : ∀ s : Finset (Fin k_obs), r ∈ s → s.fold min 1 ρObs ≤ ρObs r := fun s hr => by
      induction s using Finset.induction with
      | empty => exact False.elim (Finset.notMem_empty _ hr)
      | insert a s _ ih =>
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hr with rfl | hmem
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hmem)
    exact h1 Finset.univ (Finset.mem_univ r)
  -- Step 3: Simultaneous persistence radius `ρ_self > 0` for self- and mutual-crossings of `G`!
  let DP : Finset (SphereS2 × SphereS2) := hG_self_fin.toFinset
  obtain ⟨Vdp, hVdp_open, hVdp_pw⟩ := exists_pairwiseDisjoint_openNhds_finset_s2 DP
  have hdp_box : ∀ p : SphereS2 × SphereS2, ∃ W₁ W₂ : Set SphereS2, ∃ r : ℝ,
      IsOpen W₁ ∧ IsOpen W₂ ∧ 0 < r ∧
      (p ∈ DP →
        p.1 ∈ W₁ ∧ p.2 ∈ W₂ ∧ W₁ ⊆ U_zpos ∧ W₂ ⊆ U_zpos ∧ Disjoint W₁ W₂ ∧ W₁ ×ˢ W₂ ⊆ Vdp p ∧
        ∀ (v w : Euc 2), ‖v‖ < r → ‖w‖ < r →
          ∀ (ρ₁ ρ₂ : ℝ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hb₁ : ‖v‖ + ρ₁ ≤ 1) (hb₂ : ‖w‖ + ρ₂ ≤ 1),
          let S₁ := G.shiftFrame v ρ₁ hρ₁ hb₁
          let S₂ := G.shiftFrame w ρ₂ hρ₂ hb₂
          (∃! q : SphereS2 × SphereS2, q.1 ∈ W₁ ∧ q.2 ∈ W₂ ∧ S₁.core q.1 = S₂.core q.2) ∧
          (∀ q : SphereS2 × SphereS2, q.1 ∈ W₁ → q.2 ∈ W₂ → S₁.core q.1 = S₂.core q.2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D S₁ q.1)
                (annularSphereLocalCoreMap4D S₂ q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) =
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G p.1)
                (annularSphereLocalCoreMap4D G p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2))) := fun p => by
    by_cases hp : p ∈ DP
    · have hp_set : p.1 ≠ p.2 ∧ G.core p.1 = G.core p.2 := hG_self_fin.mem_toFinset.mp hp
      have hp_z := hG_self_zone p hp_set.1 hp_set.2
      obtain ⟨U₁, U₂, hU1_o, hU2_o, hp1_U1, hp2_U2, hU12_sub⟩ :=
        isOpen_prod_iff.mp (hVdp_open p hp).1 p.1 p.2 (hVdp_open p hp).2
      -- Shrink `U₁, U₂` inside `U_zpos` and disjoint from each other (`p.1 ≠ p.2`)!
      obtain ⟨r_sep, hr_sep_pos, hsep_disj⟩ :=
        ⟨dist p.1 p.2 / 3, div_pos (dist_pos.mpr hp_set.1) (by norm_num),
         Set.disjoint_left.mpr fun z h1 h2 => by
           have hd := dist_triangle p.1 z p.2; rw [dist_comm p.1 z] at hd
           have ha := Metric.mem_ball.mp h1; have hb := Metric.mem_ball.mp h2; linarith⟩
      let V₁ := U₁ ∩ U_zpos ∩ Metric.ball p.1 r_sep
      let V₂ := U₂ ∩ U_zpos ∩ Metric.ball p.2 r_sep
      obtain ⟨W₁, W₂, r, hW1_o, hp1_W1, hW1_sub, hW2_o, hp2_W2, hW2_sub, hr_pos, _, hpers⟩ :=
        exists_local_transverse_persistence_8d orient G G
          ((hU1_o.inter hUz_open).inter Metric.isOpen_ball)
          ((hU2_o.inter hUz_open).inter Metric.isOpen_ball)
          p.1 p.2 ⟨⟨hp1_U1, hp_z.1⟩, Metric.mem_ball_self hr_sep_pos⟩
          ⟨⟨hp2_U2, hp_z.2⟩, Metric.mem_ball_self hr_sep_pos⟩
          hp_set.2 (hG_self_tr p hp_set.1 hp_set.2)
      refine ⟨W₁, W₂, r, hW1_o, hW2_o, hr_pos, fun _ =>
        ⟨hp1_W1, hp2_W2, fun z hz => (hW1_sub hz).1.2, fun z hz => (hW2_sub hz).1.2,
         hsep_disj.mono (fun z hz => (hW1_sub hz).2) (fun z hz => (hW2_sub hz).2),
         fun q hq => hU12_sub ⟨(hW1_sub hq.1).1.1, (hW2_sub hq.2).1.1⟩,
         fun v w hv hw ρ₁ ρ₂ hρ₁ hρ₂ hb₁ hb₂ => hpers v w hv hw ρ₁ ρ₂ hρ₁ hρ₂ hb₁ hb₂⟩⟩
    · exact ⟨∅, ∅, 1, isOpen_empty, isOpen_empty, one_pos, fun h => False.elim (hp h)⟩
  choose Wdp1 Wdp2 rdp hWdp1_o hWdp2_o hrdp_pos hdp_spec using hdp_box
  -- Outside `U_diag ∪ ⋃_{p ∈ DP} (Wdp1 p × Wdp2 p)`, `G.core x ≠ G.core y`, so compact separation gives `ρ_out > 0`!
  let K_out : Set (SphereS2 × SphereS2) :=
    ({q : SphereS2 × SphereS2 | dist q.1 q.2 < ε_diag} ∪ ⋃ p ∈ DP, Wdp1 p ×ˢ Wdp2 p)ᶜ
  have hKout_cpt : IsCompact K_out := by
    refine IsClosed.isCompact (IsOpen.isClosed_compl ?_)
    exact (isOpen_Iio.preimage (continuous_fst.dist continuous_snd)).union
      (isOpen_biUnion fun p _ => (hWdp1_o p).prod (hWdp2_o p))
  have hKout_ne : ∀ q ∈ K_out, G.core q.1 ≠ G.core q.2 := fun q hq hEq => by
    have hne : q.1 ≠ q.2 := fun h => hq (Or.inl (by rw [h, dist_self]; exact hεd_pos))
    have hmem : q ∈ DP := hG_self_fin.mem_toFinset.mpr ⟨hne, hEq⟩
    exact hq (Or.inr (mem_biUnion hmem ⟨(hdp_spec q hmem).1, (hdp_spec q hmem).2.1⟩))
  have hρout_ex : ∃ ρ > 0, ∀ q ∈ K_out, ∀ v w : ClosedD2, ‖v.1‖ < ρ → ‖w.1‖ < ρ →
      G.framing (q.1, v) ≠ G.framing (q.2, w) := by
    let O_ne : Set ((SphereS2 × SphereS2) × (ClosedD2 × ClosedD2)) :=
      {z | G.framing (z.1.1, z.2.1) ≠ G.framing (z.1.2, z.2.2)}
    have hOne_open : IsOpen O_ne := isOpen_ne_fun
      (G.framing.continuous.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))
      (G.framing.continuous.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
    have hpt : ∀ q : SphereS2 × SphereS2, ∃ ε > 0, q ∈ K_out →
        Metric.ball q ε ×ˢ ({v : ClosedD2 | ‖v.1‖ < ε} ×ˢ {w : ClosedD2 | ‖w.1‖ < ε}) ⊆ O_ne := fun q => by
      by_cases hq : q ∈ K_out
      · rcases Metric.isOpen_iff.mp hOne_open (q, (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
            (hKout_ne q hq) with ⟨ε, hε, hsub⟩
        refine ⟨ε, hε, fun _ z hz => hsub ?_⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp hz.1, by simpa [Subtype.dist_eq, dist_eq_norm] using hz.2.1,
          by simpa [Subtype.dist_eq, dist_eq_norm] using hz.2.2⟩
      · exact ⟨1, one_pos, fun h => False.elim (hq h)⟩
    choose rad hrad_pos hrad_sub using hpt
    obtain ⟨t, ht_sub, ht_cov⟩ := hKout_cpt.elim_finite_subcover_image
      (U := fun q => Metric.ball q (rad q)) (fun _ _ => Metric.isOpen_ball)
      (fun q hq => mem_biUnion hq (Metric.mem_ball_self (hrad_pos q)))
    by_cases ht : t.Nonempty
    · refine ⟨t.inf' ht rad, (Finset.lt_inf'_iff ht).mpr fun c _ => hrad_pos c, fun q hq v w hv hw => ?_⟩
      rcases mem_iUnion₂.mp (ht_cov hq) with ⟨c, hct, hqc⟩
      exact hrad_sub c (ht_sub hct) ⟨hqc, lt_of_lt_of_le hv (Finset.inf'_le rad hct), lt_of_lt_of_le hw (Finset.inf'_le rad hct)⟩
    · exact ⟨1, one_pos, fun q hq _ _ _ _ => by
        rcases mem_iUnion₂.mp (ht_cov hq) with ⟨c, hct, _⟩; exact False.elim (ht ⟨c, hct⟩)⟩
  obtain ⟨ρ_out, hρout_pos, hρout_spec⟩ := hρout_ex
  let ρ_dp : ℝ := DP.fold min 1 rdp
  have hρdp_pos : 0 < ρ_dp := by
    have h1 : ∀ s : Finset (SphereS2 × SphereS2), 0 < s.fold min 1 rdp := fun s => by
      induction s using Finset.induction with
      | empty => exact one_pos
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hrdp_pos a) ih
    exact h1 DP
  have hρdp_le : ∀ p ∈ DP, ρ_dp ≤ rdp p := fun p hp => by
    have h1 : ∀ s : Finset (SphereS2 × SphereS2), p ∈ s → s.fold min 1 rdp ≤ rdp p := fun s hps => by
      induction s using Finset.induction with
      | empty => exact False.elim (Finset.notMem_empty _ hps)
      | insert a s _ ih =>
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hps with rfl | hmem
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hmem)
    exact h1 DP hp
  let ρ_self : ℝ := min (min ρ_diag ρ_out) ρ_dp
  have hρself_pos : 0 < ρ_self := lt_min (lt_min hρd_pos hρout_pos) hρdp_pos
  -- Step 4: Persistence radius `ρ_T > 0` for each external sphere `T b` (keeping crossings in `U_zpos`)!
  have hρT_ex : ∀ b : Fin m, ∃ ρ > 0,
      ∀ (v : Euc 2), ‖v‖ < ρ → ∀ (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
        let gV := G.shiftFrame v r hr hb
        ∃ (hfinV : {p : SphereS2 × SphereS2 | (T b).core p.1 = gV.core p.2}.Finite),
          (∀ y x : SphereS2, (T b).core y = gV.core x → -1 / 4 < x.1 2) ∧
          (∀ p : SphereS2 × SphereS2, (T b).core p.1 = gV.core p.2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) p.1)
              (annularSphereLocalCoreMap4D gV p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0) ∧
          (letI : Fintype {p : SphereS2 × SphereS2 | (T b).core p.1 = gV.core p.2} := hfinV.fintype
           letI : Fintype {p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2} := (hT_fin b).fintype
           (∑ p : {p : SphereS2 × SphereS2 | (T b).core p.1 = gV.core p.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) p.1.1)
                (annularSphereLocalCoreMap4D gV p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) =
            ∑ p : {p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) p.1.1)
                (annularSphereLocalCoreMap4D G p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := fun b => by
    let DT : Finset (SphereS2 × SphereS2) := (hT_fin b).toFinset
    obtain ⟨VT, hVT_open, hVT_pw⟩ := exists_pairwiseDisjoint_openNhds_finset_s2 DT
    have hbox : ∀ p : SphereS2 × SphereS2, ∃ W₁ W₂ : Set SphereS2, ∃ r : ℝ,
        IsOpen W₁ ∧ IsOpen W₂ ∧ 0 < r ∧
        (p ∈ DT → p.1 ∈ W₁ ∧ p.2 ∈ W₂ ∧ W₂ ⊆ U_zpos ∧ W₁ ×ˢ W₂ ⊆ VT p ∧
          ∀ (v : Euc 2), ‖v‖ < r → ∀ (ρ : ℝ) (hρ : 0 < ρ) (hb : ‖v‖ + ρ ≤ 1),
            let gV := G.shiftFrame v ρ hρ hb
            (∃! q : SphereS2 × SphereS2, q.1 ∈ W₁ ∧ q.2 ∈ W₂ ∧ (T b).core q.1 = gV.core q.2) ∧
            (∀ q : SphereS2 × SphereS2, q.1 ∈ W₁ → q.2 ∈ W₂ → (T b).core q.1 = gV.core q.2 →
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) q.1)
                  (annularSphereLocalCoreMap4D gV q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) =
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) p.1)
                  (annularSphereLocalCoreMap4D G p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2))) := fun p => by
      by_cases hp : p ∈ DT
      · have hp_eq : (T b).core p.1 = G.core p.2 := (hT_fin b).mem_toFinset.mp hp
        obtain ⟨U₁, U₂, hU1_o, hU2_o, hp1_U1, hp2_U2, hU12_sub⟩ :=
          isOpen_prod_iff.mp (hVT_open p hp).1 p.1 p.2 (hVT_open p hp).2
        obtain ⟨W₁, W₂, r, hW1_o, hp1_W1, hW1_sub, hW2_o, hp2_W2, hW2_sub, hr_pos, _, hpers⟩ :=
          exists_local_transverse_persistence_8d orient (T b) G hU1_o (hU2_o.inter hUz_open)
            p.1 p.2 hp1_U1 ⟨hp2_U2, hT_zone b p.1 p.2 hp_eq⟩ hp_eq (hT_tr b p.1 p.2 hp_eq)
        refine ⟨W₁, W₂, r, hW1_o, hW2_o, hr_pos, fun _ =>
          ⟨hp1_W1, hp2_W2, fun z hz => (hW2_sub hz).2, fun q hq => hU12_sub ⟨hW1_sub hq.1, (hW2_sub hq.2).1⟩,
           fun v hv ρ hρ hb => by
            have h0 := hpers 0 v (by rw [norm_zero]; exact hr_pos) hv 1 ρ one_pos hρ (by simp) hb
            have hT0 : ((T b).shiftFrame 0 1 one_pos (by simp)).core = (T b).core := by
              funext y; change (T b).framing (y, ⟨0 + (1 : ℝ) • 0, _⟩) = (T b).core y
              simp [AnnularCInfFramedSphere.core]
            have hT0_loc : ∀ y, annularSphereLocalCoreMap4D ((T b).shiftFrame 0 1 one_pos (by simp)) y =
                annularSphereLocalCoreMap4D (T b) y := fun y => by
              funext u; change (T b).extMap (sphereLocalParam4D y u, 0 + (1 : ℝ) • 0) = _
              simp [annularSphereLocalCoreMap4D]
            simpa only [hT0, hT0_loc] using h0⟩⟩
      · exact ⟨∅, ∅, 1, isOpen_empty, isOpen_empty, one_pos, fun h => False.elim (hp h)⟩
    choose WT1 WT2 rT hWT1_o hWT2_o hrT_pos hWT_spec using hbox
    let KT_out : Set (SphereS2 × SphereS2) := (⋃ p ∈ DT, WT1 p ×ˢ WT2 p)ᶜ
    have hKT_cpt : IsCompact KT_out := IsClosed.isCompact (IsOpen.isClosed_compl (isOpen_biUnion fun p _ => (hWT1_o p).prod (hWT2_o p)))
    have hKT_ne : ∀ q ∈ KT_out, (T b).core q.1 ≠ G.core q.2 := fun q hq hEq =>
      hq (mem_biUnion ((hT_fin b).mem_toFinset.mpr hEq) ⟨(hWT_spec q ((hT_fin b).mem_toFinset.mpr hEq)).1,
        (hWT_spec q ((hT_fin b).mem_toFinset.mpr hEq)).2.1⟩)
    have hρT_out : ∃ ρ > 0, ∀ q ∈ KT_out, ∀ v : ClosedD2, ‖v.1‖ < ρ → (T b).core q.1 ≠ G.framing (q.2, v) := by
      let O_ne : Set ((SphereS2 × SphereS2) × ClosedD2) := {z | (T b).core z.1.1 ≠ G.framing (z.1.2, z.2)}
      have hOne_o : IsOpen O_ne := isOpen_ne_fun
        ((T b).core.continuous.comp (continuous_fst.comp continuous_fst))
        (G.framing.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      have hpt : ∀ q : SphereS2 × SphereS2, ∃ ε > 0, q ∈ KT_out →
          Metric.ball q ε ×ˢ {v : ClosedD2 | ‖v.1‖ < ε} ⊆ O_ne := fun q => by
        by_cases hq : q ∈ KT_out
        · rcases Metric.isOpen_iff.mp hOne_o (q, ⟨0, mem_closedBall_self zero_le_one⟩) (hKT_ne q hq) with ⟨ε, hε, hsub⟩
          refine ⟨ε, hε, fun _ z hz => hsub ?_⟩
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨Metric.mem_ball.mp hz.1, by simpa [Subtype.dist_eq, dist_eq_norm] using hz.2⟩
        · exact ⟨1, one_pos, fun h => False.elim (hq h)⟩
      choose rad hrad_pos hrad_sub using hpt
      obtain ⟨t, ht_sub, ht_cov⟩ := hKT_cpt.elim_finite_subcover_image
        (U := fun q => Metric.ball q (rad q)) (fun _ _ => Metric.isOpen_ball)
        (fun q hq => mem_biUnion hq (Metric.mem_ball_self (hrad_pos q)))
      by_cases ht : t.Nonempty
      · refine ⟨t.inf' ht rad, (Finset.lt_inf'_iff ht).mpr fun c _ => hrad_pos c, fun q hq v hv => ?_⟩
        rcases mem_iUnion₂.mp (ht_cov hq) with ⟨c, hct, hqc⟩
        exact hrad_sub c (ht_sub hct) ⟨hqc, lt_of_lt_of_le hv (Finset.inf'_le rad hct)⟩
      · exact ⟨1, one_pos, fun q hq _ _ => by rcases mem_iUnion₂.mp (ht_cov hq) with ⟨c, hct, _⟩; exact False.elim (ht ⟨c, hct⟩)⟩
    obtain ⟨ρ_To, hρTo_pos, hρTo_spec⟩ := hρT_out
    let ρ_Ti : ℝ := DT.fold min 1 rT
    have hρTi_pos : 0 < ρ_Ti := by
      have h1 : ∀ s : Finset (SphereS2 × SphereS2), 0 < s.fold min 1 rT := fun s => by
        induction s using Finset.induction with
        | empty => exact one_pos
        | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hrT_pos a) ih
      exact h1 DT
    have hρTi_le : ∀ p ∈ DT, ρ_Ti ≤ rT p := fun p hp => by
      have h1 : ∀ s : Finset (SphereS2 × SphereS2), p ∈ s → s.fold min 1 rT ≤ rT p := fun s hps => by
        induction s using Finset.induction with
        | empty => exact False.elim (Finset.notMem_empty _ hps)
        | insert a s _ ih =>
          rw [Finset.fold_insert_idem]
          rcases Finset.mem_insert.mp hps with rfl | hmem
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (ih hmem)
      exact h1 DT hp
    refine ⟨min ρ_To ρ_Ti, lt_min hρTo_pos hρTi_pos, fun v hv r hr hb gV => ?_⟩
    have hv_o : ‖v‖ < ρ_To := lt_of_lt_of_le hv (min_le_left _ _)
    have hv_i : ‖v‖ < ρ_Ti := lt_of_lt_of_le hv (min_le_right _ _)
    have hsol : ∀ p : DT, ∃! q : SphereS2 × SphereS2, q.1 ∈ WT1 p.1 ∧ q.2 ∈ WT2 p.1 ∧ (T b).core q.1 = gV.core q.2 :=
      fun p => ((hWT_spec p.1 p.2).2.2.2.2 v (lt_of_lt_of_le hv_i (hρTi_le p.1 p.2)) r hr hb).1
    let φ : DT → SphereS2 × SphereS2 := fun p => (hsol p).choose
    have hφ_spec : ∀ p : DT, (φ p).1 ∈ WT1 p.1 ∧ (φ p).2 ∈ WT2 p.1 ∧ (T b).core (φ p).1 = gV.core (φ p).2 :=
      fun p => (hsol p).choose_spec.1
    have hset_eq : {q : SphereS2 × SphereS2 | (T b).core q.1 = gV.core q.2} = Set.range φ := by
      ext q; constructor
      · intro hq
        have hnot_out : q ∉ KT_out := fun hout =>
          hρTo_spec q hout ⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩ hv_o
            (by simpa [gV, AnnularCInfFramedSphere.shiftFrame, AnnularCInfFramedSphere.core] using hq)
        simp only [KT_out, mem_compl_iff, not_not, mem_iUnion, exists_prop] at hnot_out
        obtain ⟨p, hp, hqW⟩ := hnot_out
        exact ⟨⟨p, hp⟩, ((hsol ⟨p, hp⟩).choose_spec.2 q ⟨hqW.1, hqW.2, hq⟩).symm⟩
      · rintro ⟨p, rfl⟩; exact (hφ_spec p).2.2
    have hfinV : {q : SphereS2 × SphereS2 | (T b).core q.1 = gV.core q.2}.Finite := by
      rw [hset_eq]; exact Set.finite_range φ
    have hφ_inj : Function.Injective φ := fun p₁ p₂ hEq => by
      by_contra hne
      have hne1 : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
      have hm1 : φ p₁ ∈ VT p₁.1 := (hWT_spec p₁.1 p₁.2).2.2.2.1 ⟨(hφ_spec p₁).1, (hφ_spec p₁).2.1⟩
      have hm2 : φ p₂ ∈ VT p₂.1 := (hWT_spec p₂.1 p₂.2).2.2.2.1 ⟨(hφ_spec p₂).1, (hφ_spec p₂).2.1⟩
      exact Set.disjoint_left.mp (hVT_pw p₁.1 p₁.2 p₂.1 p₂.2 hne1) hm1 (hEq ▸ hm2)
    refine ⟨hfinV, ?_, ?_, ?_⟩
    · intro y x hEq
      have hmem : (y, x) ∈ Set.range φ := hset_eq ▸ hEq
      obtain ⟨p, hp⟩ := hmem
      have h2 := (hφ_spec p).2.1; rw [hp] at h2; exact (hWT_spec p.1 p.2).2.2.1 h2
    · intro q hq
      obtain ⟨p, rfl⟩ := hset_eq ▸ hq
      rw [((hWT_spec p.1 p.2).2.2.2.2 v (lt_of_lt_of_le hv_i (hρTi_le p.1 p.2)) r hr hb).2 (φ p)
        (hφ_spec p).1 (hφ_spec p).2.1 (hφ_spec p).2.2]
      exact hT_tr b p.1.1 p.1.2 ((hT_fin b).mem_toFinset.mp p.2)
    · letI : Fintype {q : SphereS2 × SphereS2 | (T b).core q.1 = gV.core q.2} := hfinV.fintype
      letI : Fintype {q : SphereS2 × SphereS2 | (T b).core q.1 = G.core q.2} := (hT_fin b).fintype
      let e1 : {q : SphereS2 × SphereS2 | (T b).core q.1 = G.core q.2} ≃ DT :=
        { toFun := fun q => ⟨q.1, (hT_fin b).mem_toFinset.mpr q.2⟩
          invFun := fun p => ⟨p.1, (hT_fin b).mem_toFinset.mp p.2⟩
          left_inv := fun _ => rfl; right_inv := fun _ => rfl }
      let e2 : DT ≃ {q : SphereS2 × SphereS2 | (T b).core q.1 = gV.core q.2} :=
        Equiv.ofBijective (fun p => ⟨φ p, (hφ_spec p).2.2⟩)
          ⟨fun a b h => hφ_inj (congrArg Subtype.val h), fun ⟨q, hq⟩ => by
            obtain ⟨p, hp⟩ := hset_eq ▸ hq; exact ⟨p, Subtype.ext hp⟩⟩
      refine (Fintype.sum_equiv (e1.trans e2).symm _ _ fun q => ?_)
      obtain ⟨p, rfl⟩ := e2.surjective q
      simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply, e1, e2, Equiv.coe_fn_mk, Equiv.ofBijective_apply]
      exact ((hWT_spec p.1 p.2).2.2.2.2 v (lt_of_lt_of_le hv_i (hρTi_le p.1 p.2)) r hr hb).2 (φ p)
        (hφ_spec p).1 (hφ_spec p).2.1 (hφ_spec p).2.2
  choose ρT hρT_pos hρT_spec using hρT_ex
  -- Step 5: Persistence radius `ρ_F > 0` for each external disc `F j` (using `exists_local_transverse_persistence_6d`)!
  have hρF_ex : ∀ j : Fin n, ∃ ρ > 0,
      ∀ (v : Euc 2), ‖v‖ < ρ → ∀ (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
        let gV := G.shiftFrame v r hr hb
        ∃ (hfinV : {p : ClosedD2 × SphereS2 | (F j).core p.1 = gV.core p.2}.Finite),
          (∀ u x, (F j).core u = gV.core x → -1 / 4 < x.1 2) ∧
          (∀ p : ClosedD2 × SphereS2, (F j).core p.1 = gV.core p.2 →
            manifoldTransverseSign4D orient (discCoreMap4D (F j))
              (annularSphereLocalCoreMap4D gV p.2) p.1.1 (sphereLocalCoord4D p.2) ≠ 0) ∧
          (letI : Fintype {p : ClosedD2 × SphereS2 | (F j).core p.1 = gV.core p.2} := hfinV.fintype
           letI : Fintype {p : ClosedD2 × SphereS2 | (F j).core p.1 = G.core p.2} := (hF_fin j).fintype
           (∑ p : {p : ClosedD2 × SphereS2 | (F j).core p.1 = gV.core p.2},
              manifoldTransverseSign4D orient (discCoreMap4D (F j))
                (annularSphereLocalCoreMap4D gV p.1.2) p.1.1.1 (sphereLocalCoord4D p.1.2)) =
            ∑ p : {p : ClosedD2 × SphereS2 | (F j).core p.1 = G.core p.2},
              manifoldTransverseSign4D orient (discCoreMap4D (F j))
                (annularSphereLocalCoreMap4D G p.1.2) p.1.1.1 (sphereLocalCoord4D p.1.2)) := fun j => by
    let DF : Finset (ClosedD2 × SphereS2) := (hF_fin j).toFinset
    obtain ⟨VF, hVF_open, hVF_pw⟩ := exists_pairwiseDisjoint_openNhds_finset_s2 DF
    have hbox : ∀ p : ClosedD2 × SphereS2, ∃ W₁ : Set ClosedD2, ∃ W₂ : Set SphereS2, ∃ r : ℝ,
        IsOpen W₁ ∧ IsOpen W₂ ∧ 0 < r ∧
        (p ∈ DF → p.1 ∈ W₁ ∧ p.2 ∈ W₂ ∧ W₂ ⊆ U_zpos ∧ W₁ ×ˢ W₂ ⊆ VF p ∧
          ∀ (v : Euc 2), ‖v‖ < r → ∀ (ρ : ℝ) (hρ : 0 < ρ) (hb : ‖v‖ + ρ ≤ 1),
            let gV := G.shiftFrame v ρ hρ hb
            (∃! q : ClosedD2 × SphereS2, q.1 ∈ W₁ ∧ q.2 ∈ W₂ ∧ (F j).core q.1 = gV.core q.2) ∧
            (∀ q : ClosedD2 × SphereS2, q.1 ∈ W₁ → q.2 ∈ W₂ → (F j).core q.1 = gV.core q.2 →
              manifoldTransverseSign4D orient (discCoreMap4D (F j))
                  (annularSphereLocalCoreMap4D gV q.2) q.1.1 (sphereLocalCoord4D q.2) =
                manifoldTransverseSign4D orient (discCoreMap4D (F j))
                  (annularSphereLocalCoreMap4D G p.2) p.1.1 (sphereLocalCoord4D p.2))) := fun p => by
      by_cases hp : p ∈ DF
      · have hp_eq : (F j).core p.1 = G.core p.2 := (hF_fin j).mem_toFinset.mp hp
        have hp_op : p.1.1 ∈ OpenD2 := hF_open j p.1 p.2 hp_eq
        obtain ⟨U₁, U₂, hU1_o, hU2_o, hp1_U1, hp2_U2, hU12_sub⟩ :=
          isOpen_prod_iff.mp (hVF_open p hp).1 p.1 p.2 (hVF_open p hp).2
        obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU1_o p.1 hp1_U1
        obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball : IsOpen OpenD2) p.1.1 hp_op
        let r_a := min r₁ r₂
        have hra_pos : 0 < r_a := lt_min hr₁_pos hr₂_pos
        have hF_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (F j)) (Metric.ball p.1.1 r_a) :=
          ((F j).contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
        have hF_pt : discCoreMap4D (F j) p.1.1 = G.core p.2 := by
          rw [← hp_eq]; unfold discCoreMap4D; exact (F j).extMap_eq (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
        obtain ⟨W_a, W_x, r, hWa_o, hp1_Wa, hWa_sub, hWx_o, hp2_Wx, hWx_sub, hr_pos, _, hpers⟩ :=
          exists_local_transverse_persistence_6d orient G Metric.isOpen_ball hF_cd (Metric.mem_ball_self hra_pos)
            (hU2_o.inter hUz_open) p.2 ⟨hp2_U2, hF_zone j p.1 p.2 hp_eq⟩ hF_pt (hF_tr j p.1 p.2 hp_eq)
        let W₁ : Set ClosedD2 := Subtype.val ⁻¹' W_a
        have hW1_o : IsOpen W₁ := hWa_o.preimage continuous_subtype_val
        have hW1_sub : W₁ ⊆ U₁ := fun u hu => hr₁_sub (by
          rw [Metric.mem_ball, Subtype.dist_eq]
          exact Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) (hWa_sub hu)))
        refine ⟨W₁, W_x, r, hW1_o, hWx_o, hr_pos, fun _ =>
          ⟨hp1_Wa, hp2_Wx, fun z hz => (hWx_sub hz).2, fun q hq => hU12_sub ⟨hW1_sub hq.1, (hWx_sub hq.2).1⟩,
           fun v hv ρ hρ hb => by
            have h6 := hpers v hv ρ hρ hb
            have hcore_eq : ∀ u : ClosedD2, discCoreMap4D (F j) u.1 = (F j).core u := fun u => by
              unfold discCoreMap4D; exact (F j).extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
            constructor
            · obtain ⟨⟨a, x⟩, ⟨haW, hxW, hax⟩, huniq⟩ := h6.1
              have ha_cl : a ∈ ClosedD2 := Metric.ball_subset_closedBall (hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) (hWa_sub haW)))
              refine ⟨(⟨a, ha_cl⟩, x), ⟨haW, hxW, (hcore_eq ⟨a, ha_cl⟩).symm.trans hax⟩, ?_⟩
              rintro ⟨u, y⟩ ⟨huW, hyW, huy⟩
              have hpair := huniq (u.1, y) ⟨huW, hyW, (hcore_eq u).trans huy⟩
              exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) (congrArg Prod.snd hpair)
            · rintro ⟨u, y⟩ huW hyW huy
              exact h6.2 (u.1, y) huW hyW ((hcore_eq u).trans huy)⟩⟩
      · exact ⟨∅, ∅, 1, isOpen_empty, isOpen_empty, one_pos, fun h => False.elim (hp h)⟩
    choose WF1 WF2 rF hWF1_o hWF2_o hrF_pos hWF_spec using hbox
    let KF_out : Set (ClosedD2 × SphereS2) := (⋃ p ∈ DF, WF1 p ×ˢ WF2 p)ᶜ
    have hKF_cpt : IsCompact KF_out := IsClosed.isCompact (IsOpen.isClosed_compl (isOpen_biUnion fun p _ => (hWF1_o p).prod (hWF2_o p)))
    have hKF_ne : ∀ q ∈ KF_out, (F j).core q.1 ≠ G.core q.2 := fun q hq hEq =>
      hq (mem_biUnion ((hF_fin j).mem_toFinset.mpr hEq) ⟨(hWF_spec q ((hF_fin j).mem_toFinset.mpr hEq)).1,
        (hWF_spec q ((hF_fin j).mem_toFinset.mpr hEq)).2.1⟩)
    have hρF_out : ∃ ρ > 0, ∀ q ∈ KF_out, ∀ v : ClosedD2, ‖v.1‖ < ρ → (F j).core q.1 ≠ G.framing (q.2, v) := by
      let O_ne : Set ((ClosedD2 × SphereS2) × ClosedD2) := {z | (F j).core z.1.1 ≠ G.framing (z.1.2, z.2)}
      have hOne_o : IsOpen O_ne := isOpen_ne_fun
        ((F j).core.continuous.comp (continuous_fst.comp continuous_fst))
        (G.framing.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      have hpt : ∀ q : ClosedD2 × SphereS2, ∃ ε > 0, q ∈ KF_out →
          Metric.ball q ε ×ˢ {v : ClosedD2 | ‖v.1‖ < ε} ⊆ O_ne := fun q => by
        by_cases hq : q ∈ KF_out
        · rcases Metric.isOpen_iff.mp hOne_o (q, ⟨0, mem_closedBall_self zero_le_one⟩) (hKF_ne q hq) with ⟨ε, hε, hsub⟩
          refine ⟨ε, hε, fun _ z hz => hsub ?_⟩
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨Metric.mem_ball.mp hz.1, by simpa [Subtype.dist_eq, dist_eq_norm] using hz.2⟩
        · exact ⟨1, one_pos, fun h => False.elim (hq h)⟩
      choose rad hrad_pos hrad_sub using hpt
      obtain ⟨t, ht_sub, ht_cov⟩ := hKF_cpt.elim_finite_subcover_image
        (U := fun q => Metric.ball q (rad q)) (fun _ _ => Metric.isOpen_ball)
        (fun q hq => mem_biUnion hq (Metric.mem_ball_self (hrad_pos q)))
      by_cases ht : t.Nonempty
      · refine ⟨t.inf' ht rad, (Finset.lt_inf'_iff ht).mpr fun c _ => hrad_pos c, fun q hq v hv => ?_⟩
        rcases mem_iUnion₂.mp (ht_cov hq) with ⟨c, hct, hqc⟩
        exact hrad_sub c (ht_sub hct) ⟨hqc, lt_of_lt_of_le hv (Finset.inf'_le rad hct)⟩
      · exact ⟨1, one_pos, fun q hq _ _ => by rcases mem_iUnion₂.mp (ht_cov hq) with ⟨c, hct, _⟩; exact False.elim (ht ⟨c, hct⟩)⟩
    obtain ⟨ρ_Fo, hρFo_pos, hρFo_spec⟩ := hρF_out
    let ρ_Fi : ℝ := DF.fold min 1 rF
    have hρFi_pos : 0 < ρ_Fi := by
      have h1 : ∀ s : Finset (ClosedD2 × SphereS2), 0 < s.fold min 1 rF := fun s => by
        induction s using Finset.induction with
        | empty => exact one_pos
        | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hrF_pos a) ih
      exact h1 DF
    have hρFi_le : ∀ p ∈ DF, ρ_Fi ≤ rF p := fun p hp => by
      have h1 : ∀ s : Finset (ClosedD2 × SphereS2), p ∈ s → s.fold min 1 rF ≤ rF p := fun s hps => by
        induction s using Finset.induction with
        | empty => exact False.elim (Finset.notMem_empty _ hps)
        | insert a s _ ih =>
          rw [Finset.fold_insert_idem]
          rcases Finset.mem_insert.mp hps with rfl | hmem
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (ih hmem)
      exact h1 DF hp
    refine ⟨min ρ_Fo ρ_Fi, lt_min hρFo_pos hρFi_pos, fun v hv r hr hb gV => ?_⟩
    have hv_o : ‖v‖ < ρ_Fo := lt_of_lt_of_le hv (min_le_left _ _)
    have hv_i : ‖v‖ < ρ_Fi := lt_of_lt_of_le hv (min_le_right _ _)
    have hsol : ∀ p : DF, ∃! q : ClosedD2 × SphereS2, q.1 ∈ WF1 p.1 ∧ q.2 ∈ WF2 p.1 ∧ (F j).core q.1 = gV.core q.2 :=
      fun p => ((hWF_spec p.1 p.2).2.2.2.2 v (lt_of_lt_of_le hv_i (hρFi_le p.1 p.2)) r hr hb).1
    let φ : DF → ClosedD2 × SphereS2 := fun p => (hsol p).choose
    have hφ_spec : ∀ p : DF, (φ p).1 ∈ WF1 p.1 ∧ (φ p).2 ∈ WF2 p.1 ∧ (F j).core (φ p).1 = gV.core (φ p).2 :=
      fun p => (hsol p).choose_spec.1
    have hset_eq : {q : ClosedD2 × SphereS2 | (F j).core q.1 = gV.core q.2} = Set.range φ := by
      ext q; constructor
      · intro hq
        have hnot_out : q ∉ KF_out := fun hout =>
          hρFo_spec q hout ⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩ hv_o
            (by simpa [gV, AnnularCInfFramedSphere.shiftFrame, AnnularCInfFramedSphere.core] using hq)
        simp only [KF_out, mem_compl_iff, not_not, mem_iUnion, exists_prop] at hnot_out
        obtain ⟨p, hp, hqW⟩ := hnot_out
        exact ⟨⟨p, hp⟩, ((hsol ⟨p, hp⟩).choose_spec.2 q ⟨hqW.1, hqW.2, hq⟩).symm⟩
      · rintro ⟨p, rfl⟩; exact (hφ_spec p).2.2
    have hfinV : {q : ClosedD2 × SphereS2 | (F j).core q.1 = gV.core q.2}.Finite := by
      rw [hset_eq]; exact Set.finite_range φ
    have hφ_inj : Function.Injective φ := fun p₁ p₂ hEq => by
      by_contra hne
      have hne1 : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
      have hm1 : φ p₁ ∈ VF p₁.1 := (hWF_spec p₁.1 p₁.2).2.2.2.1 ⟨(hφ_spec p₁).1, (hφ_spec p₁).2.1⟩
      have hm2 : φ p₂ ∈ VF p₂.1 := (hWF_spec p₂.1 p₂.2).2.2.2.1 ⟨(hφ_spec p₂).1, (hφ_spec p₂).2.1⟩
      exact Set.disjoint_left.mp (hVF_pw p₁.1 p₁.2 p₂.1 p₂.2 hne1) hm1 (hEq ▸ hm2)
    refine ⟨hfinV, ?_, ?_, ?_⟩
    · intro u x hEq
      obtain ⟨p, hp⟩ := hset_eq ▸ hEq
      have h2 := (hφ_spec p).2.1; rw [hp] at h2; exact (hWF_spec p.1 p.2).2.2.1 h2
    · intro q hq
      obtain ⟨p, rfl⟩ := hset_eq ▸ hq
      rw [((hWF_spec p.1 p.2).2.2.2.2 v (lt_of_lt_of_le hv_i (hρFi_le p.1 p.2)) r hr hb).2 (φ p)
        (hφ_spec p).1 (hφ_spec p).2.1 (hφ_spec p).2.2]
      exact hF_tr j p.1.1 p.1.2 ((hF_fin j).mem_toFinset.mp p.2)
    · letI : Fintype {q : ClosedD2 × SphereS2 | (F j).core q.1 = gV.core q.2} := hfinV.fintype
      letI : Fintype {q : ClosedD2 × SphereS2 | (F j).core q.1 = G.core q.2} := (hF_fin j).fintype
      let e1 : {q : ClosedD2 × SphereS2 | (F j).core q.1 = G.core q.2} ≃ DF :=
        { toFun := fun q => ⟨q.1, (hF_fin j).mem_toFinset.mpr q.2⟩
          invFun := fun p => ⟨p.1, (hF_fin j).mem_toFinset.mp p.2⟩
          left_inv := fun _ => rfl; right_inv := fun _ => rfl }
      let e2 : DF ≃ {q : ClosedD2 × SphereS2 | (F j).core q.1 = gV.core q.2} :=
        Equiv.ofBijective (fun p => ⟨φ p, (hφ_spec p).2.2⟩)
          ⟨fun a b h => hφ_inj (congrArg Subtype.val h), fun ⟨q, hq⟩ => by
            obtain ⟨p, hp⟩ := hset_eq ▸ hq; exact ⟨p, Subtype.ext hp⟩⟩
      refine (Fintype.sum_equiv (e1.trans e2).symm _ _ fun q => ?_)
      obtain ⟨p, rfl⟩ := e2.surjective q
      simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply, e1, e2, Equiv.coe_fn_mk, Equiv.ofBijective_apply]
      exact ((hWF_spec p.1 p.2).2.2.2.2 v (lt_of_lt_of_le hv_i (hρFi_le p.1 p.2)) r hr hb).2 (φ p)
        (hφ_spec p).1 (hφ_spec p).2.1 (hφ_spec p).2.2
  choose ρF hρF_pos hρF_spec using hρF_ex
  let ρ_T : ℝ := Finset.univ.fold min 1 ρT
  let ρ_F : ℝ := Finset.univ.fold min 1 ρF
  have hρT_all_pos : 0 < ρ_T := by
    have h1 : ∀ s : Finset (Fin m), 0 < s.fold min 1 ρT := fun s => by
      induction s using Finset.induction with
      | empty => exact one_pos
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hρT_pos a) ih
    exact h1 Finset.univ
  have hρF_all_pos : 0 < ρ_F := by
    have h1 : ∀ s : Finset (Fin n), 0 < s.fold min 1 ρF := fun s => by
      induction s using Finset.induction with
      | empty => exact one_pos
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hρF_pos a) ih
    exact h1 Finset.univ
  have hρT_le : ∀ b : Fin m, ρ_T ≤ ρT b := fun b => by
    have h1 : ∀ s : Finset (Fin m), b ∈ s → s.fold min 1 ρT ≤ ρT b := fun s hb => by
      induction s using Finset.induction with
      | empty => exact False.elim (Finset.notMem_empty _ hb)
      | insert a s _ ih =>
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hb with rfl | hmem
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hmem)
    exact h1 Finset.univ (Finset.mem_univ b)
  have hρF_le : ∀ j : Fin n, ρ_F ≤ ρF j := fun j => by
    have h1 : ∀ s : Finset (Fin n), j ∈ s → s.fold min 1 ρF ≤ ρF j := fun s hj => by
      induction s using Finset.induction with
      | empty => exact False.elim (Finset.notMem_empty _ hj)
      | insert a s _ ih =>
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hj with rfl | hmem
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hmem)
    exact h1 Finset.univ (Finset.mem_univ j)
  -- Step 6: Pick `ρ_all` and `v₁ = (ρ_all/4, 0)`, `v₂ = (-ρ_all/4, 0)`, `r₀ = ρ_all/4`!
  let ρ_all : ℝ := min (min ρ_self ρ_obs) (min (min ρ_T ρ_F) (min η_max (1 / 4)))
  have hρall_pos : 0 < ρ_all :=
    lt_min (lt_min hρself_pos hρobs_pos) (lt_min (lt_min hρT_all_pos hρF_all_pos) (lt_min hη_max (by norm_num)))
  let v₁ : Euc 2 := WithLp.toLp 2 ![ρ_all / 4, 0]
  let v₂ : Euc 2 := WithLp.toLp 2 ![-(ρ_all / 4), 0]
  let r₀ : ℝ := ρ_all / 4
  have hr₀_pos : 0 < r₀ := by positivity
  have hv₁_norm : ‖v₁‖ = ρ_all / 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [v₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq (by positivity)]
  have hv₂_norm : ‖v₂‖ = ρ_all / 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [v₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Real.norm_eq_abs, sq_abs, neg_sq]
    rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq (by positivity)]
  have hρall_le14 : ρ_all ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hb₁ : ‖v₁‖ + r₀ ≤ 1 := by rw [hv₁_norm]; linarith
  have hb₂ : ‖v₂‖ + r₀ ≤ 1 := by rw [hv₂_norm]; linarith
  have hv12_ne : v₁ ≠ v₂ := fun h => by
    have h0 := congrArg (fun u : Euc 2 => u 0) h; simp only [v₁, v₂, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0; linarith
  have hρall_lt_η : ρ_all / 4 < η_max := by
    have hle : ρ_all ≤ η_max := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  let gPos := G.shiftFrame v₁ r₀ hr₀_pos hb₁
  let gNeg0 := G.shiftFrame v₂ r₀ hr₀_pos hb₂
  let gNeg := gNeg0.reverseOrientZ4D
  have hself_pair : ∀ (u w : Euc 2) (hu : ‖u‖ < ρ_self) (hw : ‖w‖ < ρ_self)
      (hbu : ‖u‖ + r₀ ≤ 1) (hbw : ‖w‖ + r₀ ≤ 1),
      let S₁ := G.shiftFrame u r₀ hr₀_pos hbu
      let S₂ := G.shiftFrame w r₀ hr₀_pos hbw
      ∃ (hfin : {q : SphereS2 × SphereS2 | (u = w → q.1 ≠ q.2) ∧ S₁.core q.1 = S₂.core q.2}.Finite),
        (∀ q : SphereS2 × SphereS2, (u = w → q.1 ≠ q.2) → S₁.core q.1 = S₂.core q.2 →
          -1 / 4 < q.1.1 2 ∧ -1 / 4 < q.2.1 2) ∧
        (∀ q : SphereS2 × SphereS2, (u = w → q.1 ≠ q.2) → S₁.core q.1 = S₂.core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D S₁ q.1)
            (annularSphereLocalCoreMap4D S₂ q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (letI : Fintype {q : SphereS2 × SphereS2 | (u = w → q.1 ≠ q.2) ∧ S₁.core q.1 = S₂.core q.2} := hfin.fintype
         letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.core q.1 = G.core q.2} := hG_self_fin.fintype
         (∑ q : {q : SphereS2 × SphereS2 | (u = w → q.1 ≠ q.2) ∧ S₁.core q.1 = S₂.core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D S₁ q.1.1)
              (annularSphereLocalCoreMap4D S₂ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
          ∑ p : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.core q.1 = G.core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G p.1.1)
              (annularSphereLocalCoreMap4D G p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
    intro u w hu hw hbu hbw S₁ S₂
    have hu_d : ‖u‖ < ρ_diag := lt_of_lt_of_le hu ((min_le_left _ _).trans (min_le_left _ _))
    have hw_d : ‖w‖ < ρ_diag := lt_of_lt_of_le hw ((min_le_left _ _).trans (min_le_left _ _))
    have hu_o : ‖u‖ < ρ_out := lt_of_lt_of_le hu ((min_le_left _ _).trans (min_le_right _ _))
    have hw_o : ‖w‖ < ρ_out := lt_of_lt_of_le hw ((min_le_left _ _).trans (min_le_right _ _))
    have hu_dp : ‖u‖ < ρ_dp := lt_of_lt_of_le hu (min_le_right _ _)
    have hw_dp : ‖w‖ < ρ_dp := lt_of_lt_of_le hw (min_le_right _ _)
    have hsol : ∀ p : DP, ∃! q : SphereS2 × SphereS2, q.1 ∈ Wdp1 p.1 ∧ q.2 ∈ Wdp2 p.1 ∧ S₁.core q.1 = S₂.core q.2 :=
      fun p => ((hdp_spec p.1 p.2).2.2.2.2.2.2 u w (lt_of_lt_of_le hu_dp (hρdp_le p.1 p.2))
        (lt_of_lt_of_le hw_dp (hρdp_le p.1 p.2)) r₀ r₀ hr₀_pos hr₀_pos hbu hbw).1
    let φ : DP → SphereS2 × SphereS2 := fun p => (hsol p).choose
    have hφ_spec : ∀ p : DP, (φ p).1 ∈ Wdp1 p.1 ∧ (φ p).2 ∈ Wdp2 p.1 ∧ S₁.core (φ p).1 = S₂.core (φ p).2 :=
      fun p => (hsol p).choose_spec.1
    have hφ_ne : ∀ p : DP, (φ p).1 ≠ (φ p).2 := fun p hEq =>
      Set.disjoint_left.mp (hdp_spec p.1 p.2).2.2.2.2.1 (hφ_spec p).1 (hEq ▸ (hφ_spec p).2.1)
    have hset_eq : {q : SphereS2 × SphereS2 | (u = w → q.1 ≠ q.2) ∧ S₁.core q.1 = S₂.core q.2} = Set.range φ := by
      ext q; constructor
      · rintro ⟨hne_if, hq⟩
        have hnot_diag : ¬ (dist q.1 q.2 < ε_diag) := fun hlt => by
          have hpair := hdiag_inj q.1 q.2
            ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ ⟨w, mem_closedBall_zero_iff.mpr (by linarith)⟩
            hlt hu_d hw_d (by simpa [S₁, S₂, AnnularCInfFramedSphere.shiftFrame, AnnularCInfFramedSphere.core] using hq)
          exact hne_if (congrArg Subtype.val hpair.2) hpair.1
        have hnot_out : q ∉ K_out := fun hout =>
          hρout_spec q hout ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ ⟨w, mem_closedBall_zero_iff.mpr (by linarith)⟩
            hu_o hw_o (by simpa [S₁, S₂, AnnularCInfFramedSphere.shiftFrame, AnnularCInfFramedSphere.core] using hq)
        simp only [K_out, mem_compl_iff, not_not, mem_union, mem_setOf_eq, mem_iUnion, exists_prop] at hnot_out
        rcases hnot_out with hlt | ⟨p, hp, hqW⟩
        · exact False.elim (hnot_diag hlt)
        · exact ⟨⟨p, hp⟩, ((hsol ⟨p, hp⟩).choose_spec.2 q ⟨hqW.1, hqW.2, hq⟩).symm⟩
      · rintro ⟨p, rfl⟩; exact ⟨fun _ => hφ_ne p, (hφ_spec p).2.2⟩
    have hfin : {q : SphereS2 × SphereS2 | (u = w → q.1 ≠ q.2) ∧ S₁.core q.1 = S₂.core q.2}.Finite := by
      rw [hset_eq]; exact Set.finite_range φ
    have hφ_inj : Function.Injective φ := fun p₁ p₂ hEq => by
      by_contra hne
      have hne1 : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
      have hm1 : φ p₁ ∈ Vdp p₁.1 := (hdp_spec p₁.1 p₁.2).2.2.2.2.2.1 ⟨(hφ_spec p₁).1, (hφ_spec p₁).2.1⟩
      have hm2 : φ p₂ ∈ Vdp p₂.1 := (hdp_spec p₂.1 p₂.2).2.2.2.2.2.1 ⟨(hφ_spec p₂).1, (hφ_spec p₂).2.1⟩
      exact Set.disjoint_left.mp (hVdp_pw p₁.1 p₁.2 p₂.1 p₂.2 hne1) hm1 (hEq ▸ hm2)
    refine ⟨hfin, ?_, ?_, ?_⟩
    · intro q hne_if hq
      obtain ⟨p, hp⟩ := hset_eq ▸ ⟨hne_if, hq⟩
      have h1 := (hφ_spec p).1; have h2 := (hφ_spec p).2.1; rw [hp] at h1 h2
      exact ⟨(hdp_spec p.1 p.2).2.2.1 h1, (hdp_spec p.1 p.2).2.2.2.1 h2⟩
    · intro q hne_if hq
      obtain ⟨p, rfl⟩ := hset_eq ▸ ⟨hne_if, hq⟩
      rw [((hdp_spec p.1 p.2).2.2.2.2.2.2 u w (lt_of_lt_of_le hu_dp (hρdp_le p.1 p.2))
        (lt_of_lt_of_le hw_dp (hρdp_le p.1 p.2)) r₀ r₀ hr₀_pos hr₀_pos hbu hbw).2 (φ p)
        (hφ_spec p).1 (hφ_spec p).2.1 (hφ_spec p).2.2]
      exact hG_self_tr p.1 (hG_self_fin.mem_toFinset.mp p.2).1 (hG_self_fin.mem_toFinset.mp p.2).2
    · letI : Fintype {q : SphereS2 × SphereS2 | (u = w → q.1 ≠ q.2) ∧ S₁.core q.1 = S₂.core q.2} := hfin.fintype
      letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.core q.1 = G.core q.2} := hG_self_fin.fintype
      let e1 : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.core q.1 = G.core q.2} ≃ DP :=
        { toFun := fun q => ⟨q.1, hG_self_fin.mem_toFinset.mpr q.2⟩
          invFun := fun p => ⟨p.1, hG_self_fin.mem_toFinset.mp p.2⟩
          left_inv := fun _ => rfl; right_inv := fun _ => rfl }
      let e2 : DP ≃ {q : SphereS2 × SphereS2 | (u = w → q.1 ≠ q.2) ∧ S₁.core q.1 = S₂.core q.2} :=
        Equiv.ofBijective (fun p => ⟨φ p, fun _ => hφ_ne p, (hφ_spec p).2.2⟩)
          ⟨fun a b h => hφ_inj (congrArg Subtype.val h), fun ⟨q, hq⟩ => by
            obtain ⟨p, hp⟩ := hset_eq ▸ hq; exact ⟨p, Subtype.ext hp⟩⟩
      refine (Fintype.sum_equiv (e1.trans e2).symm _ _ fun q => ?_)
      obtain ⟨p, rfl⟩ := e2.surjective q
      simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply, e1, e2, Equiv.coe_fn_mk, Equiv.ofBijective_apply]
      exact ((hdp_spec p.1 p.2).2.2.2.2.2.2 u w (lt_of_lt_of_le hu_dp (hρdp_le p.1 p.2))
        (lt_of_lt_of_le hw_dp (hρdp_le p.1 p.2)) r₀ r₀ hr₀_pos hr₀_pos hbu hbw).2 (φ p)
        (hφ_spec p).1 (hφ_spec p).2.1 (hφ_spec p).2.2
  -- Assemble all conclusions!
  have hv₁_self : ‖v₁‖ < ρ_self := by rw [hv₁_norm]; have : ρ_all ≤ ρ_self := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hv₂_self : ‖v₂‖ < ρ_self := by rw [hv₂_norm]; have : ρ_all ≤ ρ_self := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hv₁_T : ∀ b : Fin m, ‖v₁‖ < ρT b := fun b => by
    rw [hv₁_norm]; have : ρ_all ≤ ρ_T := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith [hρT_le b]
  have hv₂_T : ∀ b : Fin m, ‖v₂‖ < ρT b := fun b => by
    rw [hv₂_norm]; have : ρ_all ≤ ρ_T := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith [hρT_le b]
  have hv₁_F : ∀ j : Fin n, ‖v₁‖ < ρF j := fun j => by
    rw [hv₁_norm]; have : ρ_all ≤ ρ_F := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith [hρF_le j]
  have hv₂_F : ∀ j : Fin n, ‖v₂‖ < ρF j := fun j => by
    rw [hv₂_norm]; have : ρ_all ≤ ρ_F := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith [hρF_le j]
  have hv_obs : ∀ (r : Fin k_obs) (u : Euc 2), ‖u‖ ≤ ρ_all / 2 → ‖u‖ < ρObs r := fun r u hu => by
    have : ρ_all ≤ ρ_obs := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hρobs_le r]
  refine ⟨v₁, v₂, r₀, hr₀_pos, hb₁, hb₂,
    by rw [hv₁_norm]; exact hρall_lt_η, by rw [hv₂_norm]; exact hρall_lt_η, hρall_lt_η, hv12_ne,
    G.shiftFrame_range_subset v₁ r₀ hr₀_pos hb₁,
    (gNeg0.reverseOrientZ4D_range_framing ▸ G.shiftFrame_range_subset v₂ r₀ hr₀_pos hb₂),
    G.shiftFrame_bijective_fderiv hG_bij v₁ r₀ hr₀_pos hb₁,
    gNeg0.reverseOrientZ4D_bijective_fderiv (G.shiftFrame_bijective_fderiv hG_bij v₂ r₀ hr₀_pos hb₂),
    ?_, ?_, ?_, ?_, ?_⟩
  · -- Obstacle avoidance for `gPos`
    intro r x v hx
    change G.framing (x, ⟨v₁ + r₀ • v.1, _⟩) ∉ S_obs r
    refine hρObs_spec r x hx ⟨v₁ + r₀ • v.1, _⟩ (hv_obs r _ ?_)
    calc ‖v₁ + r₀ • v.1‖ ≤ ‖v₁‖ + ‖r₀ • v.1‖ := norm_add_le _ _
      _ = ρ_all / 4 + r₀ * ‖v.1‖ := by rw [hv₁_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
      _ ≤ ρ_all / 4 + r₀ * 1 := by gcongr; exact mem_closedBall_zero_iff.mp v.2
      _ = ρ_all / 2 := by dsimp only [r₀]; ring
  · -- Obstacle avoidance for `gNeg`
    intro r x v hx
    change G.framing (reflectZSphereS2 x, ⟨v₂ + r₀ • (reflectV0ClosedD2 v).1, _⟩) ∉ S_obs r
    refine hρObs_spec r (reflectZSphereS2 x) hx ⟨v₂ + r₀ • (reflectV0ClosedD2 v).1, _⟩ (hv_obs r _ ?_)
    calc ‖v₂ + r₀ • (reflectV0ClosedD2 v).1‖ ≤ ‖v₂‖ + ‖r₀ • (reflectV0ClosedD2 v).1‖ := norm_add_le _ _
      _ = ρ_all / 4 + r₀ * ‖(reflectV0ClosedD2 v).1‖ := by rw [hv₂_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
      _ ≤ ρ_all / 4 + r₀ * 1 := by gcongr; exact mem_closedBall_zero_iff.mp (reflectV0ClosedD2 v).2
      _ = ρ_all / 2 := by dsimp only [r₀]; ring
  · -- External sphere targets `T b`
    intro b
    obtain ⟨hfinP, hzP, htrP, hsumP⟩ := hρT_spec b v₁ (hv₁_T b) r₀ hr₀_pos hb₁
    obtain ⟨hfinN0, hzN0, htrN0, hsumN0⟩ := hρT_spec b v₂ (hv₂_T b) r₀ hr₀_pos hb₂
    let eR : (SphereS2 × SphereS2) ≃ (SphereS2 × SphereS2) := (Equiv.refl _).prodCongr reflectZSphereS2.toEquiv
    have hsetN : {p : SphereS2 × SphereS2 | (T b).core p.1 = gNeg.core p.2} =
        eR ⁻¹' {p : SphereS2 × SphereS2 | (T b).core p.1 = gNeg0.core p.2} := by
      ext ⟨y, x⟩; simp only [mem_preimage, mem_setOf_eq, eR, Equiv.prodCongr_apply, Equiv.refl_apply,
        Homeomorph.toEquiv_apply, Prod.map_apply, gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core]
    have hfinN : {p : SphereS2 × SphereS2 | (T b).core p.1 = gNeg.core p.2}.Finite := by
      rw [hsetN]; exact hfinN0.preimage eR.injective.injOn
    refine ⟨hfinP, hfinN, hzP, ?_, htrP, ?_, ?_⟩
    · intro y x hEq
      have h1 : -1 / 4 < (reflectZSphereS2 x).1 2 := hzN0 y (reflectZSphereS2 x) (by
        simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core] using hEq)
      change -1 / 4 < -x.1 2 at h1; linarith
    · intro p hp
      rw [manifoldTransverseSign4D_annular_reverseOrientZ4D_right orient (annularSphereLocalCoreMap4D (T b) p.1) gNeg0]
      exact neg_ne_zero.mpr (htrN0 (p.1, reflectZSphereS2 p.2) (by
        simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core] using hp))
    · letI : Fintype {p : SphereS2 × SphereS2 | (T b).core p.1 = gPos.core p.2} := hfinP.fintype
      letI : Fintype {p : SphereS2 × SphereS2 | (T b).core p.1 = gNeg.core p.2} := hfinN.fintype
      letI : Fintype {p : SphereS2 × SphereS2 | (T b).core p.1 = gNeg0.core p.2} := hfinN0.fintype
      let eqN : {p : SphereS2 × SphereS2 | (T b).core p.1 = gNeg.core p.2} ≃
          {p : SphereS2 × SphereS2 | (T b).core p.1 = gNeg0.core p.2} :=
        { toFun := fun q => ⟨(q.1.1, reflectZSphereS2 q.1.2), by
            simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core] using q.2⟩
          invFun := fun q => ⟨(q.1.1, reflectZSphereS2 q.1.2), by
            simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core, reflectZSphereS2_invol] using q.2⟩
          left_inv := fun q => Subtype.ext (Prod.ext rfl (reflectZSphereS2_invol _))
          right_inv := fun q => Subtype.ext (Prod.ext rfl (reflectZSphereS2_invol _)) }
      have hsumN : (∑ q : {p : SphereS2 × SphereS2 | (T b).core p.1 = gNeg.core p.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) q.1.1)
              (annularSphereLocalCoreMap4D gNeg q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
          -(∑ q : {p : SphereS2 × SphereS2 | (T b).core p.1 = gNeg0.core p.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) q.1.1)
              (annularSphereLocalCoreMap4D gNeg0 q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) := by
        rw [← Finset.sum_neg_distrib]
        exact Fintype.sum_equiv eqN _ _ fun q =>
          manifoldTransverseSign4D_annular_reverseOrientZ4D_right orient (annularSphereLocalCoreMap4D (T b) q.1.1) gNeg0
            (sphereLocalCoord4D q.1.1) q.1.2
      rw [hsumP, hsumN, hsumN0, add_neg_cancel]
  · -- External disc targets `F j`
    intro j
    obtain ⟨hfinP, hzP, htrP, hsumP⟩ := hρF_spec j v₁ (hv₁_F j) r₀ hr₀_pos hb₁
    obtain ⟨hfinN0, hzN0, htrN0, hsumN0⟩ := hρF_spec j v₂ (hv₂_F j) r₀ hr₀_pos hb₂
    let eR : (ClosedD2 × SphereS2) ≃ (ClosedD2 × SphereS2) := (Equiv.refl _).prodCongr reflectZSphereS2.toEquiv
    have hsetN : {p : ClosedD2 × SphereS2 | (F j).core p.1 = gNeg.core p.2} =
        eR ⁻¹' {p : ClosedD2 × SphereS2 | (F j).core p.1 = gNeg0.core p.2} := by
      ext ⟨u, x⟩; simp only [mem_preimage, mem_setOf_eq, eR, Equiv.prodCongr_apply, Equiv.refl_apply,
        Homeomorph.toEquiv_apply, Prod.map_apply, gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core]
    have hfinN : {p : ClosedD2 × SphereS2 | (F j).core p.1 = gNeg.core p.2}.Finite := by
      rw [hsetN]; exact hfinN0.preimage eR.injective.injOn
    refine ⟨hfinP, hfinN, hzP, ?_, htrP, ?_, ?_⟩
    · intro u x hEq
      have h1 : -1 / 4 < (reflectZSphereS2 x).1 2 := hzN0 u (reflectZSphereS2 x) (by
        simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core] using hEq)
      change -1 / 4 < -x.1 2 at h1; linarith
    · intro p hp
      rw [manifoldTransverseSign4D_annular_reverseOrientZ4D_right orient (discCoreMap4D (F j)) gNeg0]
      exact neg_ne_zero.mpr (htrN0 (p.1, reflectZSphereS2 p.2) (by
        simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core] using hp))
    · letI : Fintype {p : ClosedD2 × SphereS2 | (F j).core p.1 = gPos.core p.2} := hfinP.fintype
      letI : Fintype {p : ClosedD2 × SphereS2 | (F j).core p.1 = gNeg.core p.2} := hfinN.fintype
      letI : Fintype {p : ClosedD2 × SphereS2 | (F j).core p.1 = gNeg0.core p.2} := hfinN0.fintype
      let eqN : {p : ClosedD2 × SphereS2 | (F j).core p.1 = gNeg.core p.2} ≃
          {p : ClosedD2 × SphereS2 | (F j).core p.1 = gNeg0.core p.2} :=
        { toFun := fun q => ⟨(q.1.1, reflectZSphereS2 q.1.2), by
            simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core] using q.2⟩
          invFun := fun q => ⟨(q.1.1, reflectZSphereS2 q.1.2), by
            simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core, reflectZSphereS2_invol] using q.2⟩
          left_inv := fun q => Subtype.ext (Prod.ext rfl (reflectZSphereS2_invol _))
          right_inv := fun q => Subtype.ext (Prod.ext rfl (reflectZSphereS2_invol _)) }
      have hsumN : (∑ q : {p : ClosedD2 × SphereS2 | (F j).core p.1 = gNeg.core p.2},
            manifoldTransverseSign4D orient (discCoreMap4D (F j))
              (annularSphereLocalCoreMap4D gNeg q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) =
          -(∑ q : {p : ClosedD2 × SphereS2 | (F j).core p.1 = gNeg0.core p.2},
            manifoldTransverseSign4D orient (discCoreMap4D (F j))
              (annularSphereLocalCoreMap4D gNeg0 q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) := by
        rw [← Finset.sum_neg_distrib]
        exact Fintype.sum_equiv eqN _ _ fun q =>
          manifoldTransverseSign4D_annular_reverseOrientZ4D_right orient (discCoreMap4D (F j)) gNeg0 q.1.1.1 q.1.2
      rw [hsumP, hsumN, hsumN0, add_neg_cancel]
  · -- Self- and mutual-crossings of `(gPos, gNeg)` with exact cancellation `S + S + 2(-S) = 0`!
    obtain ⟨hfinPP0, hzPP0, htrPP0, hsumPP0⟩ := hself_pair v₁ v₁ hv₁_self hv₁_self hb₁ hb₁
    obtain ⟨hfinNN0, hzNN0, htrNN0, hsumNN0⟩ := hself_pair v₂ v₂ hv₂_self hv₂_self hb₂ hb₂
    obtain ⟨hfinPN0, hzPN0, htrPN0, hsumPN0⟩ := hself_pair v₁ v₂ hv₁_self hv₂_self hb₁ hb₂
    have hsetPP : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gPos.core q.1 = gPos.core q.2} =
        {q : SphereS2 × SphereS2 | (v₁ = v₁ → q.1 ≠ q.2) ∧ gPos.core q.1 = gPos.core q.2} := by
      ext q; simp
    have hfinPP : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gPos.core q.1 = gPos.core q.2}.Finite := by
      rw [hsetPP]; exact hfinPP0
    let eRR : (SphereS2 × SphereS2) ≃ (SphereS2 × SphereS2) := reflectZSphereS2.toEquiv.prodCongr reflectZSphereS2.toEquiv
    have hsetNN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gNeg.core q.1 = gNeg.core q.2} =
        eRR ⁻¹' {q : SphereS2 × SphereS2 | (v₂ = v₂ → q.1 ≠ q.2) ∧ gNeg0.core q.1 = gNeg0.core q.2} := by
      ext ⟨a, b⟩
      simp only [mem_preimage, mem_setOf_eq, eRR, Equiv.prodCongr_apply, Homeomorph.toEquiv_apply, Prod.map_apply,
        gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core, true_imp_iff, ne_eq, reflectZSphereS2.injective.eq_iff]
    have hfinNN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gNeg.core q.1 = gNeg.core q.2}.Finite := by
      rw [hsetNN]; exact hfinNN0.preimage eRR.injective.injOn
    let e1R : (SphereS2 × SphereS2) ≃ (SphereS2 × SphereS2) := (Equiv.refl _).prodCongr reflectZSphereS2.toEquiv
    have hsetPN : {q : SphereS2 × SphereS2 | gPos.core q.1 = gNeg.core q.2} =
        e1R ⁻¹' {q : SphereS2 × SphereS2 | (v₁ = v₂ → q.1 ≠ q.2) ∧ gPos.core q.1 = gNeg0.core q.2} := by
      ext ⟨a, b⟩
      simp only [mem_preimage, mem_setOf_eq, e1R, Equiv.prodCongr_apply, Equiv.refl_apply, Homeomorph.toEquiv_apply,
        Prod.map_apply, gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core, hv12_ne, false_implies, true_and]
    have hfinPN : {q : SphereS2 × SphereS2 | gPos.core q.1 = gNeg.core q.2}.Finite := by
      rw [hsetPN]; exact hfinPN0.preimage e1R.injective.injOn
    have hsign_NN : ∀ a b : SphereS2, gNeg.core a = gNeg.core b →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gNeg a) (annularSphereLocalCoreMap4D gNeg b)
          (sphereLocalCoord4D a) (sphereLocalCoord4D b) =
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gNeg0 (reflectZSphereS2 a))
          (annularSphereLocalCoreMap4D gNeg0 (reflectZSphereS2 b))
          (sphereLocalCoord4D (reflectZSphereS2 a)) (sphereLocalCoord4D (reflectZSphereS2 b)) := fun a b hEq => by
      rw [manifoldTransverseSign4D_annular_reverseOrientZ4D_right orient (annularSphereLocalCoreMap4D gNeg a) gNeg0]
      have hpt : annularSphereLocalCoreMap4D gNeg a (sphereLocalCoord4D a) =
          annularSphereLocalCoreMap4D gNeg0 (reflectZSphereS2 b) (sphereLocalCoord4D (reflectZSphereS2 b)) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]
        simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core] using hEq
      rw [← manifoldTransverseSign4D_swap orient hpt,
        manifoldTransverseSign4D_annular_reverseOrientZ4D_right orient
          (annularSphereLocalCoreMap4D gNeg0 (reflectZSphereS2 b)) gNeg0, neg_neg]
      have hpt2 : annularSphereLocalCoreMap4D gNeg0 (reflectZSphereS2 b) (sphereLocalCoord4D (reflectZSphereS2 b)) =
          annularSphereLocalCoreMap4D gNeg0 (reflectZSphereS2 a) (sphereLocalCoord4D (reflectZSphereS2 a)) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]
        simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core] using hEq.symm
      exact manifoldTransverseSign4D_swap orient hpt2
    refine ⟨hfinPP, hfinNN, hfinPN,
      fun w₁ w₂ hne hEq => hzPP0 (w₁, w₂) (fun _ => hne) hEq,
      fun w₁ w₂ hne hEq => by
        have h := hzNN0 (reflectZSphereS2 w₁, reflectZSphereS2 w₂)
          (fun _ => reflectZSphereS2.injective.ne hne) (by simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core] using hEq)
        change -1 / 4 < -w₁.1 2 ∧ -1 / 4 < -w₂.1 2 at h; exact ⟨by linarith, by linarith⟩,
      fun wP wN hEq => by
        have h := hzPN0 (wP, reflectZSphereS2 wN) (fun h => False.elim (hv12_ne h))
          (by simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core] using hEq)
        change -1 / 4 < wP.1 2 ∧ -1 / 4 < -wN.1 2 at h; exact ⟨h.1, by linarith⟩,
      fun q hne hEq => htrPP0 q (fun _ => hne) hEq,
      fun q hne hEq => by
        rw [hsign_NN q.1 q.2 hEq]
        exact htrNN0 (reflectZSphereS2 q.1, reflectZSphereS2 q.2) (fun _ => reflectZSphereS2.injective.ne hne)
          (by simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core] using hEq),
      fun q hEq => by
        rw [manifoldTransverseSign4D_annular_reverseOrientZ4D_right orient (annularSphereLocalCoreMap4D gPos q.1) gNeg0]
        exact neg_ne_zero.mpr (htrPN0 (q.1, reflectZSphereS2 q.2) (fun h => False.elim (hv12_ne h))
          (by simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core] using hEq)),
      ?_⟩
    letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gPos.core q.1 = gPos.core q.2} := hfinPP.fintype
    letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gNeg.core q.1 = gNeg.core q.2} := hfinNN.fintype
    letI : Fintype {q : SphereS2 × SphereS2 | gPos.core q.1 = gNeg.core q.2} := hfinPN.fintype
    letI : Fintype {q : SphereS2 × SphereS2 | (v₁ = v₁ → q.1 ≠ q.2) ∧ gPos.core q.1 = gPos.core q.2} := hfinPP0.fintype
    letI : Fintype {q : SphereS2 × SphereS2 | (v₂ = v₂ → q.1 ≠ q.2) ∧ gNeg0.core q.1 = gNeg0.core q.2} := hfinNN0.fintype
    letI : Fintype {q : SphereS2 × SphereS2 | (v₁ = v₂ → q.1 ≠ q.2) ∧ gPos.core q.1 = gNeg0.core q.2} := hfinPN0.fintype
    letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.core q.1 = G.core q.2} := hG_self_fin.fintype
    have hPP_eq : (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gPos.core q.1 = gPos.core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos q.1.1)
            (annularSphereLocalCoreMap4D gPos q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
        ∑ p : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.core q.1 = G.core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G p.1.1)
            (annularSphereLocalCoreMap4D G p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := by
      rw [← hsumPP0]
      exact Fintype.sum_equiv (Equiv.setCongr hsetPP) _ _ fun _ => rfl
    let eqNN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gNeg.core q.1 = gNeg.core q.2} ≃
        {q : SphereS2 × SphereS2 | (v₂ = v₂ → q.1 ≠ q.2) ∧ gNeg0.core q.1 = gNeg0.core q.2} :=
      { toFun := fun q => ⟨(reflectZSphereS2 q.1.1, reflectZSphereS2 q.1.2),
          fun _ => reflectZSphereS2.injective.ne q.2.1, by simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core] using q.2.2⟩
        invFun := fun q => ⟨(reflectZSphereS2 q.1.1, reflectZSphereS2 q.1.2),
          reflectZSphereS2.injective.ne (q.2.1 rfl), by simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core, reflectZSphereS2_invol] using q.2.2⟩
        left_inv := fun q => Subtype.ext (Prod.ext (reflectZSphereS2_invol _) (reflectZSphereS2_invol _))
        right_inv := fun q => Subtype.ext (Prod.ext (reflectZSphereS2_invol _) (reflectZSphereS2_invol _)) }
    have hNN_eq : (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gNeg.core q.1 = gNeg.core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gNeg q.1.1)
            (annularSphereLocalCoreMap4D gNeg q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
        ∑ p : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.core q.1 = G.core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G p.1.1)
            (annularSphereLocalCoreMap4D G p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := by
      rw [← hsumNN0]
      exact Fintype.sum_equiv eqNN _ _ fun q => hsign_NN q.1.1 q.1.2 q.2.2
    let eqPN : {q : SphereS2 × SphereS2 | gPos.core q.1 = gNeg.core q.2} ≃
        {q : SphereS2 × SphereS2 | (v₁ = v₂ → q.1 ≠ q.2) ∧ gPos.core q.1 = gNeg0.core q.2} :=
      { toFun := fun q => ⟨(q.1.1, reflectZSphereS2 q.1.2), fun h => False.elim (hv12_ne h),
          by simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core] using q.2⟩
        invFun := fun q => ⟨(q.1.1, reflectZSphereS2 q.1.2),
          by simpa [gNeg, AnnularCInfFramedSphere.reverseOrientZ4D_core, reflectZSphereS2_invol] using q.2.2⟩
        left_inv := fun q => Subtype.ext (Prod.ext rfl (reflectZSphereS2_invol _))
        right_inv := fun q => Subtype.ext (Prod.ext rfl (reflectZSphereS2_invol _)) }
    have hPN_eq : (∑ q : {q : SphereS2 × SphereS2 | gPos.core q.1 = gNeg.core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos q.1.1)
            (annularSphereLocalCoreMap4D gNeg q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
        -(∑ p : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.core q.1 = G.core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G p.1.1)
            (annularSphereLocalCoreMap4D G p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
      rw [← hsumPN0, ← Finset.sum_neg_distrib]
      exact Fintype.sum_equiv eqPN _ _ fun q =>
        manifoldTransverseSign4D_annular_reverseOrientZ4D_right orient (annularSphereLocalCoreMap4D gPos q.1.1) gNeg0
          (sphereLocalCoord4D q.1.1) q.1.2
    rw [hPP_eq, hNN_eq, hPN_eq]; ring

end Part2ImmersedPushoffPair

end Poincare4DModern.Outer

