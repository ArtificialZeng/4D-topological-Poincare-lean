import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj_Model2B_4D

/-!
# AGY #58 — `Fin 3` Linking Casson Model (Part 2C: Universal Complement 1-Connectedness)
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 3: Universal Two-Scale Complement `1`-Connectedness (`Fin 3`) -/

private def atkBdyTube0 (ρ : ℝ) (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) : Euc4 :=
  WithLp.toLp 2 ![(1 + ρ * p.2.1 0) * p.1.1 0, (1 + ρ * p.2.1 0) * p.1.1 1,
    (1 / 16 : ℝ) * p.2.1 1, (1 / 16 : ℝ) * p.2.1 2]

private def atkTube2Diffeo (x : Euc4) : Euc4 :=
  atkAffDisc2 (WithLp.toLp 2 ![x 0, x 1, 16 * x 2, 16 * x 3])

private def atkTube2DiffeoInv (x : Euc4) : Euc4 :=
  WithLp.toLp 2 ![atkAffDisc2Inv x 0, atkAffDisc2Inv x 1,
    (1 / 16 : ℝ) * atkAffDisc2Inv x 2, (1 / 16 : ℝ) * atkAffDisc2Inv x 3]

private def atkBdyTube (ρ : ℝ) : Fin 3 → BoundaryS1 × Outer.Q3Open (1 + 1 / 64) → Euc4
  | ⟨0, _⟩ => atkBdyTube0 ρ
  | ⟨1, _⟩ => fun p => bentDiffeoEuc4 (atkBdyTube0 ρ p)
  | ⟨2, _⟩ => fun p => atkTube2Diffeo (atkBdyTube0 ρ p)

private lemma atk_q3_bounds {w : Euc 3} {R : ℝ} (hw : Outer.q3Gauge w < R) :
    |w 0| < R ∧ w 1 ^ 2 + w 2 ^ 2 < R ^ 2 := by
  have h0 : |w 0| < R := lt_of_le_of_lt (le_max_left _ _) hw
  have h12 : Real.sqrt (w 1 ^ 2 + w 2 ^ 2) < R := lt_of_le_of_lt (le_max_right _ _) hw
  have hsq : w 1 ^ 2 + w 2 ^ 2 < R ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ w 1 ^ 2 + w 2 ^ 2)
    nlinarith [Real.sqrt_nonneg (w 1 ^ 2 + w 2 ^ 2)]
  exact ⟨h0, hsq⟩

private lemma atk_isOpenEmbedding_bdyTube0 {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 16) :
    Topology.IsOpenEmbedding (atkBdyTube0 ρ) := by
  let U : Set Euc4 :=
    {x : Euc4 | |((Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - 1) / ρ)| < 1 + 1 / 64 ∧
      Real.sqrt ((16 * x 2) ^ 2 + (16 * x 3) ^ 2) < 1 + 1 / 64}
  have hU_open : IsOpen U := by
    have hc : ∀ k : Fin 4, Continuous (fun x : Euc4 => x k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    exact (isOpen_lt ((((((hc 0).pow 2).add ((hc 1).pow 2)).sqrt.sub continuous_const).div_const ρ).abs) continuous_const).inter
      (isOpen_lt ((((continuous_const.mul (hc 2)).pow 2).add ((continuous_const.mul (hc 3)).pow 2)).sqrt) continuous_const)
  have hU_pos : ∀ x ∈ U, 0 < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := fun x hx => by
    have := (lt_div_iff₀ hρ_pos).mp (abs_lt.mp hx.1).1; nlinarith
  let invFun : U → BoundaryS1 × Outer.Q3Open (1 + 1 / 64) := fun x =>
    let rad := Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2)
    (⟨WithLp.toLp 2 ![x.1 0 / rad, x.1 1 / rad], by
      rw [BoundaryS1, mem_sphere_zero_iff_norm]
      have hrp : 0 < rad := hU_pos x.1 x.2
      have hsq : ‖(WithLp.toLp 2 ![x.1 0 / rad, x.1 1 / rad] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hrad_sq : rad ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hrp.ne']; linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x.1 0 / rad, x.1 1 / rad] : Euc 2)]⟩,
     ⟨WithLp.toLp 2 ![(rad - 1) / ρ, 16 * x.1 2, 16 * x.1 3], max_lt x.2.1 x.2.2⟩)
  have hmaps : ∀ p, atkBdyTube0 ρ p ∈ U := fun p => by
    have hb := atk_q3_bounds p.2.2
    have hrad_pos : 0 < 1 + ρ * p.2.1 0 := by have := (abs_lt.mp hb.1).1; nlinarith
    have hθsq : p.1.1 0 ^ 2 + p.1.1 1 ^ 2 = 1 := by
      have hn : ‖p.1.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.1.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
    have hrad_eq : Real.sqrt (atkBdyTube0 ρ p 0 ^ 2 + atkBdyTube0 ρ p 1 ^ 2) = 1 + ρ * p.2.1 0 := by
      have h1 : atkBdyTube0 ρ p 0 ^ 2 + atkBdyTube0 ρ p 1 ^ 2 = (1 + ρ * p.2.1 0) ^ 2 := by
        simp only [atkBdyTube0, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
      rw [h1, Real.sqrt_sq hrad_pos.le]
    refine ⟨by rw [hrad_eq, show (1 + ρ * p.2.1 0 - 1) / ρ = p.2.1 0 by field_simp [hρ_pos.ne']; ring]; exact hb.1,
      by simp only [atkBdyTube0, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, show 16 * ((1 / 16 : ℝ) * p.2.1 1) = p.2.1 1 by ring,
          show 16 * ((1 / 16 : ℝ) * p.2.1 2) = p.2.1 2 by ring]; exact lt_of_le_of_lt (le_max_right _ _) p.2.2⟩
  let h : (BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) ≃ₜ U :=
    { toFun := fun p => ⟨atkBdyTube0 ρ p, hmaps p⟩
      invFun := invFun
      left_inv := fun p => by
        have hb := atk_q3_bounds p.2.2
        have hrad_pos : 0 < 1 + ρ * p.2.1 0 := by have := (abs_lt.mp hb.1).1; nlinarith
        have hθsq : p.1.1 0 ^ 2 + p.1.1 1 ^ 2 = 1 := by
          have hn : ‖p.1.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.1.2, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
        have hrad_eq : Real.sqrt (atkBdyTube0 ρ p 0 ^ 2 + atkBdyTube0 ρ p 1 ^ 2) = 1 + ρ * p.2.1 0 := by
          have h1 : atkBdyTube0 ρ p 0 ^ 2 + atkBdyTube0 ρ p 1 ^ 2 = (1 + ρ * p.2.1 0) ^ 2 := by
            simp only [atkBdyTube0, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
          rw [h1, Real.sqrt_sq hrad_pos.le]
        apply Prod.ext
        · apply Subtype.ext; ext k; fin_cases k
          · change atkBdyTube0 ρ p 0 / Real.sqrt _ = p.1.1 0; rw [hrad_eq]
            change (1 + ρ * p.2.1 0) * p.1.1 0 / (1 + ρ * p.2.1 0) = p.1.1 0; field_simp [hrad_pos.ne']
          · change atkBdyTube0 ρ p 1 / Real.sqrt _ = p.1.1 1; rw [hrad_eq]
            change (1 + ρ * p.2.1 0) * p.1.1 1 / (1 + ρ * p.2.1 0) = p.1.1 1; field_simp [hrad_pos.ne']
        · apply Subtype.ext; ext k; fin_cases k
          · change (Real.sqrt _ - 1) / ρ = p.2.1 0; rw [hrad_eq]; field_simp [hρ_pos.ne']; ring
          · change 16 * ((1 / 16 : ℝ) * p.2.1 1) = p.2.1 1; ring
          · change 16 * ((1 / 16 : ℝ) * p.2.1 2) = p.2.1 2; ring
      right_inv := fun x => by
        apply Subtype.ext; have hrp : 0 < Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2) := hU_pos x.1 x.2
        ext k; fin_cases k
        · change (1 + ρ * ((Real.sqrt _ - 1) / ρ)) * (x.1 0 / Real.sqrt _) = x.1 0; field_simp [hρ_pos.ne', hrp.ne']; ring
        · change (1 + ρ * ((Real.sqrt _ - 1) / ρ)) * (x.1 1 / Real.sqrt _) = x.1 1; field_simp [hρ_pos.ne', hrp.ne']; ring
        · change (1 / 16 : ℝ) * (16 * x.1 2) = x.1 2; ring
        · change (1 / 16 : ℝ) * (16 * x.1 3) = x.1 3; ring
      continuous_toFun := by
        refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)) _
        have hc1 : ∀ j : Fin 2, Continuous (fun p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64) => p.1.1 j) :=
          fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (continuous_subtype_val.comp continuous_fst)
        have hc2 : ∀ j : Fin 3, Continuous (fun p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64) => p.2.1 j) :=
          fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (continuous_subtype_val.comp continuous_snd)
        fin_cases k
        · exact (continuous_const.add (continuous_const.mul (hc2 0))).mul (hc1 0)
        · exact (continuous_const.add (continuous_const.mul (hc2 0))).mul (hc1 1)
        · exact continuous_const.mul (hc2 1)
        · exact continuous_const.mul (hc2 2)
      continuous_invFun := by
        have hx : ∀ k : Fin 4, Continuous (fun x : U => x.1 k) := fun k =>
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val
        have hrad : Continuous (fun x : U => Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2)) :=
          (((hx 0).pow 2).add ((hx 1).pow 2)).sqrt
        refine Continuous.prodMk ?_ ?_
        · refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)) _
          fin_cases k
          · exact (hx 0).div hrad (fun x => (hU_pos x.1 x.2).ne')
          · exact (hx 1).div hrad (fun x => (hU_pos x.1 x.2).ne')
        · refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)) _
          fin_cases k
          · exact (hrad.sub continuous_const).div_const ρ
          · exact continuous_const.mul (hx 2)
          · exact continuous_const.mul (hx 3) }
  exact hU_open.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

set_option maxHeartbeats 800000 in
lemma atk_one_connected_compl_all (ρ : ControlRadius) :
    IsDeltaEtaOneConnected
      (fun x : {y : Euc4 // y ∉ (∅ : Set Euc4) ∪ ⋃ i : Fin 3, Set.range (atkBoundary i).map} =>
        shellControlAt atkR x.1)
      (chainControlRadius ρ 2 (by omega)) ρ := by
  let B : Set Euc4 := (∅ : Set Euc4) ∪ ⋃ i : Fin 3, Set.range (atkBoundary i).map
  intro γ hγ_small
  let γM : C(BoundaryS1, Euc4) := ⟨fun z => (γ z).1, continuous_subtype_val.comp γ.continuous⟩
  obtain ⟨D₀, hD₀_bdy, hD₀_small⟩ :=
    isDeltaOneConnected_shellControlAt atkR atkR_pos (chainControlRadius ρ 2 (by omega)) γM
      (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact hγ_small (γ x) ⟨x, rfl⟩ (γ y) ⟨y, rfl⟩)
  have hcptAtt : CompactSpace attachingRegion := by
    have hsub : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hsub.isCompact
  have hcptS1 : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hB_cpt : IsCompact B := by
    dsimp [B]; rw [empty_union]
    exact isCompact_iUnion fun i => isCompact_range (atkBoundary i).isEmbedding.continuous
  have hγM_disj_B : Disjoint (Set.range γM) B := by
    rw [Set.disjoint_left]; rintro _ ⟨z, rfl⟩ hzB; exact (γ z).2 hzB
  obtain ⟨d_gap, hd_gap_pos, hd_gap⟩ : ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Set.range γM, ∀ b ∈ B, d ≤ dist y b := by
    by_cases hBne : B.Nonempty
    · obtain ⟨⟨y0, b0⟩, ⟨hy0, hb0⟩, hmin⟩ :=
        ((isCompact_range γM.continuous).prod hB_cpt).exists_isMinOn
          (Set.Nonempty.prod ⟨γM basePointS1, basePointS1, rfl⟩ hBne) continuous_dist.continuousOn
      exact ⟨dist y0 b0, dist_pos.mpr (fun h => Set.disjoint_left.mp hγM_disj_B hy0 (h ▸ hb0)),
        fun y hy b hb => isMinOn_iff.mp hmin (y, b) ⟨hy, hb⟩⟩
    · exact ⟨1, zero_lt_one, fun _ _ b hb => False.elim (hBne ⟨b, hb⟩)⟩
  let ρt : ℝ := min (1 / 16) (d_gap / 16)
  have hρt_pos : 0 < ρt := lt_min (by norm_num) (by positivity)
  have hρt_le : ρt ≤ 1 / 16 := min_le_left _ _
  let hT2_homeo : Euc4 ≃ₜ Euc4 :=
    { toFun := atkTube2Diffeo, invFun := atkTube2DiffeoInv
      left_inv := fun x => by
        unfold atkTube2DiffeoInv atkTube2Diffeo
        rw [atk_affDisc2_left_inv]; ext k; fin_cases k <;> simp
      right_inv := fun x => by
        change atkAffDisc2 (WithLp.toLp 2 ![atkAffDisc2Inv x 0, atkAffDisc2Inv x 1,
          16 * ((1 / 16 : ℝ) * atkAffDisc2Inv x 2), 16 * ((1 / 16 : ℝ) * atkAffDisc2Inv x 3)]) = x
        have h : (WithLp.toLp 2 ![atkAffDisc2Inv x 0, atkAffDisc2Inv x 1,
            16 * ((1 / 16 : ℝ) * atkAffDisc2Inv x 2), 16 * ((1 / 16 : ℝ) * atkAffDisc2Inv x 3)] : Euc4) =
            atkAffDisc2Inv x := by ext k; fin_cases k <;> simp
        rw [h, atk_affDisc2_right_inv]
      continuous_toFun := by
        have hc : ∀ k : Fin 4, Continuous (fun x : Euc4 => x k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
        exact atk_contDiff_affDisc2.continuous.comp ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
          (continuous_pi fun k => by fin_cases k <;> [exact hc 0; exact hc 1; exact continuous_const.mul (hc 2); exact continuous_const.mul (hc 3)]))
      continuous_invFun := by
        have hc : ∀ k : Fin 4, Continuous (fun x : Euc4 => atkAffDisc2Inv x k) := fun k =>
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp atk_contDiff_affDisc2Inv.continuous
        exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun k => by
          fin_cases k <;> [exact hc 0; exact hc 1; exact continuous_const.mul (hc 2); exact continuous_const.mul (hc 3)]) }
  have hOpen : ∀ k : Fin 3, Topology.IsOpenEmbedding (atkBdyTube ρt k) := fun k => by
    fin_cases k
    · exact atk_isOpenEmbedding_bdyTube0 hρt_pos hρt_le
    · let hB : Euc4 ≃ₜ Euc4 :=
        { toFun := bentDiffeoEuc4, invFun := bentDiffeoInvEuc4
          left_inv := bentDiffeoInvEuc4_left, right_inv := bentDiffeoInvEuc4_right
          continuous_toFun := contDiff_bentDiffeoEuc4.continuous
          continuous_invFun := contDiff_bentDiffeoInvEuc4.continuous }
      exact hB.isOpenEmbedding.comp (atk_isOpenEmbedding_bdyTube0 hρt_pos hρt_le)
    · change Topology.IsOpenEmbedding (hT2_homeo ∘ atkBdyTube0 ρt)
      exact hT2_homeo.isOpenEmbedding.comp (atk_isOpenEmbedding_bdyTube0 hρt_pos hρt_le)
  have hTube_x2_01 : ∀ (k : Fin 2) p, -1 ≤ atkBdyTube ρt k.castSucc p 2 := fun k ⟨θ, y⟩ => by
    have hb := atk_q3_bounds y.2
    have hy1_sq : y.1 1 ^ 2 ≤ (1 + 1 / 64 : ℝ) ^ 2 := by nlinarith [sq_nonneg (y.1 2)]
    have hy1_ge : -(2 : ℝ) ≤ y.1 1 := by nlinarith
    fin_cases k
    · change -1 ≤ (1 / 16 : ℝ) * y.1 1; linarith
    · change -1 ≤ ((1 + ρt * y.1 0) * θ.1 1) ^ 2 - 1 / 4 + (1 / 16 : ℝ) * y.1 1
      nlinarith [sq_nonneg ((1 + ρt * y.1 0) * θ.1 1)]
  have hTube_x2_2 : ∀ p, atkBdyTube ρt 2 p 2 ≤ -199 := fun ⟨θ, y⟩ => by
    have hb := atk_q3_bounds y.2
    have hθ1 : |θ.1 1| ≤ 1 := by
      have hn : ‖θ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn; simp only [Real.norm_eq_abs, sq_abs] at hn
      nlinarith [sq_nonneg (θ.1 0), abs_nonneg (θ.1 1), sq_abs (θ.1 1)]
    change -1999 / 10 + (1 / 8 : ℝ) * ((1 + ρt * y.1 0) * θ.1 1) ≤ -199
    have h1 : |(1 + ρt * y.1 0) * θ.1 1| ≤ 2 := by
      rw [abs_mul]; have h0 := abs_lt.mp hb.1
      have ha : |1 + ρt * y.1 0| ≤ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      nlinarith [abs_nonneg (1 + ρt * y.1 0), abs_nonneg (θ.1 1)]
    linarith [(abs_le.mp h1).2]
  have hPw : Pairwise (Disjoint on fun k : Fin 3 => Set.range (atkBdyTube ρt k)) := by
    have h01 : Disjoint (Set.range (atkBdyTube0 ρt)) (Set.range (fun p => bentDiffeoEuc4 (atkBdyTube0 ρt p))) := by
      rw [Set.disjoint_left]; rintro _ ⟨⟨θ₁, y₁⟩, rfl⟩ ⟨⟨θ₂, y₂⟩, hEq⟩
      have h2 : (1 / 16 : ℝ) * y₁.1 1 = ((1 + ρt * y₂.1 0) * θ₂.1 1) ^ 2 - 1 / 4 + (1 / 16 : ℝ) * y₂.1 1 := by
        simpa [atkBdyTube0, bentDiffeoEuc4] using congrArg (fun w : Euc4 => w 2) hEq.symm
      have h3 : (1 / 16 : ℝ) * y₁.1 2 = (1 + ρt * y₂.1 0) * θ₂.1 0 + (1 / 16 : ℝ) * y₂.1 2 := by
        simpa [atkBdyTube0, bentDiffeoEuc4] using congrArg (fun w : Euc4 => w 3) hEq.symm
      have hb1 := atk_q3_bounds y₁.2; have hb2 := atk_q3_bounds y₂.2
      have hθsq : θ₂.1 0 ^ 2 + θ₂.1 1 ^ 2 = 1 := by
        have hn : ‖θ₂.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ₂.2, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
      have hy1_b : -2 ≤ y₁.1 1 ∧ y₁.1 1 ≤ 2 ∧ -2 ≤ y₁.1 2 ∧ y₁.1 2 ≤ 2 :=
        ⟨by nlinarith only [hb1.2, sq_nonneg (y₁.1 2)], by nlinarith only [hb1.2, sq_nonneg (y₁.1 2)],
         by nlinarith only [hb1.2, sq_nonneg (y₁.1 1)], by nlinarith only [hb1.2, sq_nonneg (y₁.1 1)]⟩
      have hy2_b : -2 ≤ y₂.1 1 ∧ y₂.1 1 ≤ 2 ∧ -2 ≤ y₂.1 2 ∧ y₂.1 2 ≤ 2 :=
        ⟨by nlinarith only [hb2.2, sq_nonneg (y₂.1 2)], by nlinarith only [hb2.2, sq_nonneg (y₂.1 2)],
         by nlinarith only [hb2.2, sq_nonneg (y₂.1 1)], by nlinarith only [hb2.2, sq_nonneg (y₂.1 1)]⟩
      have h1_le : ((1 + ρt * y₂.1 0) * θ₂.1 1) ^ 2 ≤ 1 / 2 := by
        linarith only [h2, hy1_b.1, hy1_b.2.1, hy2_b.1, hy2_b.2.1]
      have h0_abs : -(1 / 4 : ℝ) ≤ (1 + ρt * y₂.1 0) * θ₂.1 0 ∧ (1 + ρt * y₂.1 0) * θ₂.1 0 ≤ 1 / 4 :=
        ⟨by linarith only [h3, hy1_b.2.2.1, hy2_b.2.2.2], by linarith only [h3, hy1_b.2.2.2, hy2_b.2.2.1]⟩
      have h0_le : ((1 + ρt * y₂.1 0) * θ₂.1 0) ^ 2 ≤ 1 / 16 := by nlinarith only [h0_abs.1, h0_abs.2]
      have hsum : ((1 + ρt * y₂.1 0) * θ₂.1 0) ^ 2 + ((1 + ρt * y₂.1 0) * θ₂.1 1) ^ 2 = (1 + ρt * y₂.1 0) ^ 2 := by
        calc _ = (1 + ρt * y₂.1 0) ^ 2 * (θ₂.1 0 ^ 2 + θ₂.1 1 ^ 2) := by ring
          _ = _ := by rw [hθsq, mul_one]
      have hr2_ge' : 7 / 8 ≤ 1 + ρt * y₂.1 0 := by have h0 := (abs_lt.mp hb2.1).1; nlinarith only [hρt_pos, hρt_le, h0]
      have hr2_sq : (7 / 8 : ℝ) ^ 2 ≤ (1 + ρt * y₂.1 0) ^ 2 := by nlinarith only [hr2_ge']
      linarith only [hsum, h0_le, h1_le, hr2_sq]
    have h2_disj : ∀ a : Fin 2, Disjoint (Set.range (atkBdyTube ρt 2)) (Set.range (atkBdyTube ρt a.castSucc)) := by
      intro a; rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      have h2 := congrArg (fun w : Euc4 => w 2) hq
      linarith [hTube_x2_2 p, hTube_x2_01 a q]
    intro i j hij; fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact h01
    · exact (h2_disj 0).symm
    · exact h01.symm
    · exact False.elim (hij rfl)
    · exact (h2_disj 1).symm
    · exact h2_disj 0
    · exact h2_disj 1
    · exact False.elim (hij rfl)
  have hBall : ∀ k : Fin 3, Set.range (atkBdyTube ρt k) ⊆ Metric.closedBall (0 : Euc4) atkR := by
    rintro k _ ⟨⟨θ, y⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    have hb := atk_q3_bounds y.2
    have hθsq : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
      have hn : ‖θ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
    have hθ0 : |θ.1 0| ≤ 1 := by nlinarith [sq_nonneg (θ.1 1), sq_abs (θ.1 0), abs_nonneg (θ.1 0)]
    have hθ1 : |θ.1 1| ≤ 1 := by nlinarith [sq_nonneg (θ.1 0), sq_abs (θ.1 1), abs_nonneg (θ.1 1)]
    have hy0 := abs_lt.mp hb.1
    have hr_le : |1 + ρt * y.1 0| ≤ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hr_sq : (1 + ρt * y.1 0) ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (1 + ρt * y.1 0)]
    have h12 : y.1 1 ^ 2 + y.1 2 ^ 2 ≤ 4 := by nlinarith
    have hnsq : ‖atkBdyTube ρt k (θ, y)‖ ^ 2 ≤ atkR ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0_abs : |(1 + ρt * y.1 0) * θ.1 0| ≤ 2 := by
        rw [abs_mul]; nlinarith only [hr_le, hθ0, abs_nonneg (1 + ρt * y.1 0), abs_nonneg (θ.1 0)]
      have h1_abs : |(1 + ρt * y.1 0) * θ.1 1| ≤ 2 := by
        rw [abs_mul]; nlinarith only [hr_le, hθ1, abs_nonneg (1 + ρt * y.1 0), abs_nonneg (θ.1 1)]
      have h0' := abs_le.mp h0_abs; have h1' := abs_le.mp h1_abs
      have hy1_b : -2 ≤ y.1 1 ∧ y.1 1 ≤ 2 :=
        ⟨by nlinarith only [h12, sq_nonneg (y.1 2)], by nlinarith only [h12, sq_nonneg (y.1 2)]⟩
      have hy2_b : -2 ≤ y.1 2 ∧ y.1 2 ≤ 2 :=
        ⟨by nlinarith only [h12, sq_nonneg (y.1 1)], by nlinarith only [h12, sq_nonneg (y.1 1)]⟩
      have hs0 : ((1 + ρt * y.1 0) * θ.1 0) ^ 2 ≤ 4 := by nlinarith only [h0'.1, h0'.2]
      have hs1 : ((1 + ρt * y.1 0) * θ.1 1) ^ 2 ≤ 4 := by nlinarith only [h1'.1, h1'.2]
      fin_cases k
      · change ((1 + ρt * y.1 0) * θ.1 0) ^ 2 + ((1 + ρt * y.1 0) * θ.1 1) ^ 2 +
          ((1 / 16 : ℝ) * y.1 1) ^ 2 + ((1 / 16 : ℝ) * y.1 2) ^ 2 ≤ 250 ^ 2
        have hs2 : ((1 / 16 : ℝ) * y.1 1) ^ 2 ≤ 1 := by nlinarith only [hy1_b.1, hy1_b.2]
        have hs3 : ((1 / 16 : ℝ) * y.1 2) ^ 2 ≤ 1 := by nlinarith only [hy2_b.1, hy2_b.2]
        linarith only [hs0, hs1, hs2, hs3]
      · change ((1 + ρt * y.1 0) * θ.1 0) ^ 2 + ((1 + ρt * y.1 0) * θ.1 1) ^ 2 +
          (((1 + ρt * y.1 0) * θ.1 1) ^ 2 - 1 / 4 + (1 / 16 : ℝ) * y.1 1) ^ 2 +
          ((1 + ρt * y.1 0) * θ.1 0 + (1 / 16 : ℝ) * y.1 2) ^ 2 ≤ 250 ^ 2
        have hs2 : (((1 + ρt * y.1 0) * θ.1 1) ^ 2 - 1 / 4 + (1 / 16 : ℝ) * y.1 1) ^ 2 ≤ 25 := by
          have hnn : 0 ≤ ((1 + ρt * y.1 0) * θ.1 1) ^ 2 := sq_nonneg _
          nlinarith only [hnn, hs1, hy1_b.1, hy1_b.2]
        have hs3 : ((1 + ρt * y.1 0) * θ.1 0 + (1 / 16 : ℝ) * y.1 2) ^ 2 ≤ 25 := by
          nlinarith only [h0'.1, h0'.2, hy2_b.1, hy2_b.2]
        linarith only [hs0, hs1, hs2, hs3]
      · change ((1 / 64 : ℝ) * (16 * ((1 / 16 : ℝ) * y.1 1))) ^ 2 +
          (1 / 4 - (1 / 8 : ℝ) * ((1 + ρt * y.1 0) * θ.1 0)) ^ 2 +
          (-1999 / 10 + (1 / 8 : ℝ) * ((1 + ρt * y.1 0) * θ.1 1)) ^ 2 +
          ((1 / 64 : ℝ) * (16 * ((1 / 16 : ℝ) * y.1 2))) ^ 2 ≤ 250 ^ 2
        have hs0' : ((1 / 64 : ℝ) * (16 * ((1 / 16 : ℝ) * y.1 1))) ^ 2 ≤ 1 := by nlinarith only [hy1_b.1, hy1_b.2]
        have hs1' : (1 / 4 - (1 / 8 : ℝ) * ((1 + ρt * y.1 0) * θ.1 0)) ^ 2 ≤ 1 := by nlinarith only [h0'.1, h0'.2]
        have hs2' : (-1999 / 10 + (1 / 8 : ℝ) * ((1 + ρt * y.1 0) * θ.1 1)) ^ 2 ≤ 201 ^ 2 := by
          nlinarith only [h1'.1, h1'.2]
        have hs3' : ((1 / 64 : ℝ) * (16 * ((1 / 16 : ℝ) * y.1 2))) ^ 2 ≤ 1 := by nlinarith only [hy2_b.1, hy2_b.2]
        linarith only [hs0', hs1', hs2', hs3']
    nlinarith [norm_nonneg (atkBdyTube ρt k (θ, y)), atkR_pos]
  let Core : Fin 3 → Set Euc4 := fun k =>
    atkBdyTube ρt k '' {p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64) | Outer.q3Gauge p.2.1 ≤ 1}
  have hB_sub_Core : B ⊆ ⋃ k : Fin 3, Core k := by
    rintro x (hx | hx)
    · exact False.elim hx
    · rcases mem_iUnion.mp hx with ⟨i, q, rfl⟩
      let θ : BoundaryS1 := ⟨q.1.1, q.2⟩
      have hv_norm : Real.sqrt ((q.1.2 : Euc 2) 0 ^ 2 + (q.1.2 : Euc 2) 1 ^ 2) ≤ 1 := by
        have h1 := norm_le_one_of_closedD2 q.1.2
        have hsq := EuclideanSpace.norm_sq_eq (q.1.2 : Euc 2)
        rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]; exact h1
      let y : Outer.Q3Open (1 + 1 / 64) :=
        ⟨WithLp.toLp 2 ![(0 : ℝ), (q.1.2 : Euc 2) 0, (q.1.2 : Euc 2) 1],
          max_lt (by norm_num) (lt_of_le_of_lt hv_norm (by norm_num))⟩
      refine mem_iUnion.mpr ⟨i, (θ, y),
        show Outer.q3Gauge y.1 ≤ 1 from max_le (by change |(0 : ℝ)| ≤ 1; norm_num)
          (by change Real.sqrt ((q.1.2 : Euc 2) 0 ^ 2 + (q.1.2 : Euc 2) 1 ^ 2) ≤ 1; exact hv_norm), ?_⟩
      fin_cases i
      · ext k; fin_cases k <;> simp [atkBdyTube, atkBdyTube0, atkBoundary, witnessBoundary0,
          scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4, mkEuc4, θ, y]
      · change bentDiffeoEuc4 (atkBdyTube0 ρt (θ, y)) = witnessBoundary1.map q
        congr 1; ext k; fin_cases k <;> simp [atkBdyTube0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4, mkEuc4, θ, y]
      · change atkTube2Diffeo (atkBdyTube0 ρt (θ, y)) = atkBoundary2.map q
        ext k; fin_cases k <;> simp [atkTube2Diffeo, atkAffDisc2, atkBdyTube0, atkBoundary2,
          handleToEuc4, euc2ProdToEuc4, mkEuc4, θ, y]
  have hD₀_bdy_disj : Disjoint (Set.range (fun z : BoundaryS1 => D₀ (boundaryS1ToD2 z))) (⋃ k : Fin 3, Core k) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, rfl⟩ hmem
    change D₀ (boundaryS1ToD2 z) ∈ ⋃ k : Fin 3, Core k at hmem
    rw [hD₀_bdy z] at hmem
    rcases mem_iUnion.mp hmem with ⟨k, ⟨θ, y⟩, hy_le, hEq⟩
    have hy0 : |y.1 0| ≤ 1 := (le_max_left _ _).trans hy_le
    have hy12 : Real.sqrt (y.1 1 ^ 2 + y.1 2 ^ 2) ≤ 1 := (le_max_right _ _).trans hy_le
    have hv_mem : (WithLp.toLp 2 ![y.1 1, y.1 2] : Euc 2) ∈ ClosedD2 := by
      rw [ClosedD2, mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![y.1 1, y.1 2] : Euc 2)‖ ^ 2 = y.1 1 ^ 2 + y.1 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      have hle1 : y.1 1 ^ 2 + y.1 2 ^ 2 ≤ 1 := by
        have := Real.sq_sqrt (by positivity : 0 ≤ y.1 1 ^ 2 + y.1 2 ^ 2)
        nlinarith [Real.sqrt_nonneg (y.1 1 ^ 2 + y.1 2 ^ 2)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![y.1 1, y.1 2] : Euc 2)]
    let q : attachingRegion := ⟨(boundaryS1ToD2 θ, ⟨WithLp.toLp 2 ![y.1 1, y.1 2], hv_mem⟩), θ.2⟩
    have hdist_ge : d_gap ≤ dist (γM z) ((atkBoundary k).map q) :=
      hd_gap (γM z) ⟨z, rfl⟩ _ (Or.inr (mem_iUnion.mpr ⟨k, q, rfl⟩))
    have hθsq : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
      have hn : ‖θ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
    have hy0_b := abs_le.mp hy0
    have hy2 : y.1 0 ^ 2 ≤ 1 := by nlinarith only [hy0_b.1, hy0_b.2]
    have hθ02 : θ.1 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (θ.1 1)]
    have hθ12 : θ.1 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (θ.1 0)]
    have hdist_le : dist (atkBdyTube ρt k (θ, y)) ((atkBoundary k).map q) ≤ 8 * ρt := by
      rw [dist_eq_norm]
      have hnsq : ‖atkBdyTube ρt k (θ, y) - (atkBoundary k).map q‖ ^ 2 ≤ (8 * ρt) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [Real.norm_eq_abs, sq_abs]
        fin_cases k
        · change ((1 + ρt * y.1 0) * θ.1 0 - θ.1 0) ^ 2 + ((1 + ρt * y.1 0) * θ.1 1 - θ.1 1) ^ 2 +
            ((1 / 16 : ℝ) * y.1 1 - (1 / 16 : ℝ) * y.1 1) ^ 2 +
            ((1 / 16 : ℝ) * y.1 2 - (1 / 16 : ℝ) * y.1 2) ^ 2 ≤ (8 * ρt) ^ 2
          have hsum : ((1 + ρt * y.1 0) * θ.1 0 - θ.1 0) ^ 2 + ((1 + ρt * y.1 0) * θ.1 1 - θ.1 1) ^ 2 +
              ((1 / 16 : ℝ) * y.1 1 - (1 / 16 : ℝ) * y.1 1) ^ 2 +
              ((1 / 16 : ℝ) * y.1 2 - (1 / 16 : ℝ) * y.1 2) ^ 2 =
              ρt ^ 2 * y.1 0 ^ 2 * (θ.1 0 ^ 2 + θ.1 1 ^ 2) := by ring
          rw [hsum, hθsq, mul_one]; nlinarith only [hy2, sq_nonneg ρt]
        · change ((1 + ρt * y.1 0) * θ.1 0 - θ.1 0) ^ 2 + ((1 + ρt * y.1 0) * θ.1 1 - θ.1 1) ^ 2 +
            (((1 + ρt * y.1 0) * θ.1 1) ^ 2 - 1 / 4 + (1 / 16 : ℝ) * y.1 1 -
              (θ.1 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * y.1 1)) ^ 2 +
            ((1 + ρt * y.1 0) * θ.1 0 + (1 / 16 : ℝ) * y.1 2 - (θ.1 0 + (1 / 16 : ℝ) * y.1 2)) ^ 2 ≤ (8 * ρt) ^ 2
          have hρy : -1 ≤ ρt * y.1 0 ∧ ρt * y.1 0 ≤ 1 :=
            ⟨by nlinarith only [hρt_pos, hρt_le, hy0_b.1], by nlinarith only [hρt_pos, hρt_le, hy0_b.2]⟩
          have h2p : (2 + ρt * y.1 0) ^ 2 ≤ 9 := by nlinarith only [hρy.1, hρy.2]
          have hθ14 : θ.1 1 ^ 4 ≤ 1 := by nlinarith only [hθ12, sq_nonneg (θ.1 1)]
          have hy_t0 : y.1 0 ^ 2 * θ.1 0 ^ 2 ≤ 1 := by nlinarith only [hy2, hθ02, sq_nonneg (y.1 0), sq_nonneg (θ.1 0)]
          have hy_t1 : y.1 0 ^ 2 * θ.1 1 ^ 2 ≤ 1 := by nlinarith only [hy2, hθ12, sq_nonneg (y.1 0), sq_nonneg (θ.1 1)]
          have hy_t2 : y.1 0 ^ 2 * ((2 + ρt * y.1 0) ^ 2 * θ.1 1 ^ 4) ≤ 9 := by
            have hA : (2 + ρt * y.1 0) ^ 2 * θ.1 1 ^ 4 ≤ 9 := by
              nlinarith only [h2p, hθ14, sq_nonneg (2 + ρt * y.1 0), sq_nonneg (θ.1 1 ^ 2)]
            have hAnn : 0 ≤ (2 + ρt * y.1 0) ^ 2 * θ.1 1 ^ 4 := by positivity
            nlinarith only [hy2, hA, hAnn, sq_nonneg (y.1 0)]
          have hfac : ((1 + ρt * y.1 0) * θ.1 0 - θ.1 0) ^ 2 + ((1 + ρt * y.1 0) * θ.1 1 - θ.1 1) ^ 2 +
              (((1 + ρt * y.1 0) * θ.1 1) ^ 2 - 1 / 4 + (1 / 16 : ℝ) * y.1 1 -
                (θ.1 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * y.1 1)) ^ 2 +
              ((1 + ρt * y.1 0) * θ.1 0 + (1 / 16 : ℝ) * y.1 2 - (θ.1 0 + (1 / 16 : ℝ) * y.1 2)) ^ 2 =
              ρt ^ 2 * (2 * (y.1 0 ^ 2 * θ.1 0 ^ 2) + y.1 0 ^ 2 * θ.1 1 ^ 2 +
                y.1 0 ^ 2 * ((2 + ρt * y.1 0) ^ 2 * θ.1 1 ^ 4)) := by ring
          rw [hfac]; nlinarith only [hy_t0, hy_t1, hy_t2, sq_nonneg ρt]
        · change ((1 / 64 : ℝ) * (16 * ((1 / 16 : ℝ) * y.1 1)) - (1 / 64 : ℝ) * y.1 1) ^ 2 +
            (1 / 4 - (1 / 8 : ℝ) * ((1 + ρt * y.1 0) * θ.1 0) - (1 / 4 - (1 / 8 : ℝ) * θ.1 0)) ^ 2 +
            (-1999 / 10 + (1 / 8 : ℝ) * ((1 + ρt * y.1 0) * θ.1 1) - (-1999 / 10 + (1 / 8 : ℝ) * θ.1 1)) ^ 2 +
            ((1 / 64 : ℝ) * (16 * ((1 / 16 : ℝ) * y.1 2)) - (1 / 64 : ℝ) * y.1 2) ^ 2 ≤ (8 * ρt) ^ 2
          have hsum : ((1 / 64 : ℝ) * (16 * ((1 / 16 : ℝ) * y.1 1)) - (1 / 64 : ℝ) * y.1 1) ^ 2 +
              (1 / 4 - (1 / 8 : ℝ) * ((1 + ρt * y.1 0) * θ.1 0) - (1 / 4 - (1 / 8 : ℝ) * θ.1 0)) ^ 2 +
              (-1999 / 10 + (1 / 8 : ℝ) * ((1 + ρt * y.1 0) * θ.1 1) - (-1999 / 10 + (1 / 8 : ℝ) * θ.1 1)) ^ 2 +
              ((1 / 64 : ℝ) * (16 * ((1 / 16 : ℝ) * y.1 2)) - (1 / 64 : ℝ) * y.1 2) ^ 2 =
              (1 / 64 : ℝ) * ρt ^ 2 * y.1 0 ^ 2 * (θ.1 0 ^ 2 + θ.1 1 ^ 2) := by ring
          rw [hsum, hθsq, mul_one]; nlinarith only [hy2, sq_nonneg ρt]
      nlinarith [norm_nonneg (atkBdyTube ρt k (θ, y) - (atkBoundary k).map q), hρt_pos]
    rw [hEq] at hdist_le
    linarith [min_le_right (1 / 16 : ℝ) (d_gap / 16)]
  obtain ⟨D₁, hD₁_disj, hD₁_bdy, hD₁_move⟩ :=
    Outer.exists_disc_avoid_codim3_circleTubes_4d (atkBdyTube ρt) hOpen hPw
      (locallyFinite_of_finite _) D₀ hD₀_bdy_disj
  have hD₁_avoid : ∀ u : ClosedD2, D₁ u ∉ B := fun u hu =>
    Set.disjoint_left.mp hD₁_disj ⟨u, rfl⟩ (hB_sub_Core hu)
  have hr_eq : ∀ u : ClosedD2, shellControlAt atkR (D₁ u) = shellControlAt atkR (D₀ u) := fun u => by
    rcases hD₁_move u with heq | ⟨k, h0, h1⟩
    · rw [heq]
    · rw [shellControlAt_eq_zero_of_norm_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hBall k h1),
        shellControlAt_eq_zero_of_norm_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hBall k h0)]
  refine ⟨⟨fun u => ⟨D₁ u, hD₁_avoid u⟩, D₁.continuous.subtype_mk _⟩,
    fun z => Subtype.ext ((hD₁_bdy z).trans (hD₀_bdy z)), ?_⟩
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  change dist (shellControlAt atkR (D₁ u)) (shellControlAt atkR (D₁ v)) < ρ (shellControlAt atkR (D₁ u))
  rw [hr_eq u, hr_eq v]
  exact (hD₀_small (D₀ u) ⟨u, rfl⟩ (D₀ v) ⟨v, rfl⟩).trans_le (chainControlRadius_le_self ρ (by omega) _)

end Poincare4DModern.Core
