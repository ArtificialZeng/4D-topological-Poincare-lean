import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckCoordinatePush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Step 2: local cap drop and extraction of the regular height minimum -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The stereographic inverse is a left inverse everywhere on its plane. -/
lemma sphereLocalInv4D_sphereLocalParam4D_self (w : SphereS2) (u : Euc 2) :
    sphereLocalInv4D w (sphereLocalParam4D w u) = u := by
  unfold sphereLocalInv4D sphereLocalParam4D
  have hden_ne : (1 : ℝ) + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by positivity
  split_ifs
  · refine PiLp.ext fun i => ?_; match i with
    | 0 =>
      simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hden_ne]; ring
    | 1 =>
      simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hden_ne]; ring
  · refine PiLp.ext fun i => ?_; match i with
    | 0 =>
      simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hden_ne]; ring
    | 1 =>
      simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hden_ne]; ring

set_option maxHeartbeats 2000000 in
/-- **Helper for Theorem B (`exists_push2_drop1_min_4d`)**:
Drops `q_min = (0, 0, y_min, 0)` along `dir = 2` to `(0, 0, 7/4, 0)` via `Φ_drop1`, then extracts the
global `x₂`-minimum `x_min` of `A_4 = Ψ_drop1(Ψ_1(att_a.core))` inside `{x₀² + x₁² + x₂² ≤ 4}`,
together with the local smooth chart `f_4`, `r_f`, `r_st ≤ 1/32`, and all hypotheses of
`exists_local_surface_straighten_fix_x2_4d`! -/
lemma exists_push2_drop1_min_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (att_a : AnnularCInfFramedSphere M ∅)
    (ha_inj : Function.Injective att_a.framing) (ha_reg : att_a.IsRegular)
    (Ψ_1 : ManifoldSmoothIsotopy4D M)
    (e_big : OpenPartialHomeomorph M Euc4)
    (he_big : e_big ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {R_big y_min : ℝ} (hy_gt2 : 2 < y_min) (hR_gt : y_min < R_big)
    (he_tgt : e_big.target = beltAnnDomOf R_big)
    (hq_hit : e_big.symm (WithLp.toLp 2 ![0, 0, y_min, 0]) ∈ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
    (hA3_out2 : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 →
      e_big.symm x ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
    (hA3_ray : ∀ y : ℝ, 2 ≤ y → y < y_min →
      e_big.symm (WithLp.toLp 2 ![0, 0, y, 0]) ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core) :
    ∃ (Φ_drop1 : SmoothAmbientIsotopy4D (beltAnnDomOf R_big)) (K_drop1 : Set Euc4)
      (x_min : Euc4) (θ_min : SphereS2) (r_f r_st : ℝ),
      let Ψ_drop1 : ManifoldSmoothIsotopy4D M := Φ_drop1.liftToManifold e_big he_big (by rw [he_tgt])
      let A_4 : Set M := Ψ_drop1.toGlobal.homeo 1 '' (Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
      let f_4 : Euc 2 → Euc4 := fun z =>
        e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
          (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))))
      IsCompact K_drop1 ∧ K_drop1 ⊆ beltAnnDomOf R_big ∧
      (∀ x ∈ K_drop1, (5 / 4 : ℝ) ≤ x 2 ∧ |x 3| ≤ 1 / 4) ∧
      (∀ t x, x ∉ K_drop1 → Φ_drop1.toAmbient.homeo t x = x) ∧
      x_min 0 ^ 2 + x_min 1 ^ 2 + x_min 3 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 ∧
      (111 / 64 : ℝ) < x_min 2 ∧ x_min 2 ≤ 7 / 4 ∧
      Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ_min)) = e_big.symm x_min ∧
      (∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 → e_big.symm x ∈ A_4 → x_min 2 ≤ x 2) ∧
      0 < r_f ∧ 0 < r_st ∧ r_st ≤ 1 / 32 ∧
      ContDiffOn ℝ ∞ f_4 (Metric.ball 0 r_f) ∧
      f_4 0 = x_min ∧
      Function.Injective (fderiv ℝ f_4 0) ∧
      (∀ z ∈ Metric.ball (0 : Euc 2) r_f, x_min 2 ≤ f_4 z 2) ∧
      (∀ z : Euc 2, (fderiv ℝ f_4 0 z) 2 = 0) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z ∈ Metric.ball (0 : Euc 2) r_f, ‖f_4 z - x_min‖ < δ → ‖z‖ < ε) ∧
      (∀ z ∈ Metric.ball (0 : Euc 2) r_f,
        Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
          (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))) ∈ e_big.source ∧
        (if 0 ≤ θ_min.1 2 then -1 / 2 < sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2
         else sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2 < 1 / 2)) ∧
      (∀ x ∈ beltAnnDomOf R_big, ‖x - x_min‖ ≤ r_st → e_big.symm x ∈ A_4 →
        ∃ z ∈ Metric.ball (0 : Euc 2) r_f, f_4 z = x) := by
  let A_3 : Set M := Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core
  have hA3_cpt : IsCompact A_3 :=
    (isCompact_range att_a.core.continuous).image (Ψ_1.toGlobal.homeo 1).continuous
  let r_eps : ℝ := min ((y_min - 2) / 4) (min ((R_big - y_min) / 4) (1 / 256))
  have hreps_pos : 0 < r_eps := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hreps_le1 : r_eps ≤ (y_min - 2) / 4 := min_le_left _ _
  have hreps_le2 : r_eps ≤ (R_big - y_min) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hreps_le3 : r_eps ≤ 1 / 256 := (min_le_right _ _).trans (min_le_right _ _)
  -- Step 1: Compact vertical segment `seg := {(0, 0, y, 0) | y ∈ [27/16, y_min - r_eps]}` avoids `A_3`!
  let seg : Set Euc4 := (fun y : ℝ => WithLp.toLp 2 ![0, 0, y, 0]) '' Set.Icc (27 / 16) (y_min - r_eps)
  have hseg_cpt : IsCompact seg :=
    isCompact_Icc.image ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_id; exact continuous_const]))
  have hO3_open : IsOpen (e_big.target ∩ e_big.symm ⁻¹' A_3ᶜ) :=
    e_big.continuousOn_symm.isOpen_inter_preimage e_big.open_target hA3_cpt.isClosed.isOpen_compl
  have hseg_sub : seg ⊆ e_big.target ∩ e_big.symm ⁻¹' A_3ᶜ := by
    rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    have hy_dom : WithLp.toLp 2 ![(0 : ℝ), 0, y, 0] ∈ beltAnnDomOf R_big :=
      ⟨by change (1 / 4 : ℝ) < 0 ^ 2 + 0 ^ 2 + y ^ 2; nlinarith,
       by change (0 : ℝ) ^ 2 + 0 ^ 2 + y ^ 2 < R_big ^ 2; nlinarith,
       by change |(0 : ℝ)| < Real.pi / 2; rw [abs_zero]; positivity⟩
    refine ⟨by rwa [he_tgt], ?_⟩
    by_cases hy2' : y ≤ 2
    · exact hA3_out2 _ hy_dom (by change (0 : ℝ) ^ 2 + 0 ^ 2 + y ^ 2 ≤ 4; nlinarith)
    · push Not at hy2'
      exact hA3_ray y hy2'.le (by linarith)
  obtain ⟨δ_seg, hδseg_pos, hδseg_thick⟩ := hseg_cpt.exists_thickening_subset_open hO3_open hseg_sub
  have hδseg_sub : ∀ p ∈ seg, Metric.ball p δ_seg ⊆ e_big.target ∩ e_big.symm ⁻¹' A_3ᶜ := by
    intro p hp x hx
    apply hδseg_thick
    exact Metric.mem_thickening_iff.mpr ⟨p, hp, Metric.mem_ball.mp hx⟩
  let r_cyl : ℝ := min (δ_seg / 2) r_eps
  have hrcyl_pos : 0 < r_cyl := lt_min (by positivity) hreps_pos
  have hrcyl_lt_δ : r_cyl < δ_seg := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrcyl_le_eps : r_cyl ≤ r_eps := min_le_right _ _
  have hcyl_avoid : ∀ x : Euc4, x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ r_cyl ^ 2 →
      27 / 16 ≤ x 2 → x 2 ≤ y_min - r_eps → e_big.symm x ∉ A_3 := fun x htr hlo hhi => by
    let p : Euc4 := WithLp.toLp 2 ![0, 0, x 2, 0]
    have hp_seg : p ∈ seg := ⟨x 2, ⟨hlo, hhi⟩, rfl⟩
    have hdist : dist x p < δ_seg := by
      rw [dist_eq_norm]
      have hsq : ‖x - p‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [p, Real.norm_eq_abs, sq_abs] <;> ring
      have hle : ‖x - p‖ ≤ r_cyl := by nlinarith [norm_nonneg (x - p)]
      linarith
    exact (hδseg_sub p hp_seg hdist).2
  -- Construct `Φ_drop1` pushing `c_min = (0, 0, y_min, 0)` to `(0, 0, 7/4, 0)`!
  let c_min : Euc4 := WithLp.toLp 2 ![0, 0, y_min, 0]
  let K_drop1 : Set Euc4 := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ r_cyl ^ 2 ∧
    27 / 16 ≤ x 2 ∧ x 2 ≤ y_min + r_cyl}
  have hKdrop1_sub : K_drop1 ⊆ beltAnnDomOf R_big := fun x ⟨h1, h2, h3⟩ => by
    have hx3s : x 3 ^ 2 ≤ r_cyl ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx3_abs : |x 3| ≤ r_cyl := by rw [← sq_abs] at hx3s; nlinarith [abs_nonneg (x 3)]
    refine ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)], ?_, by linarith [Real.two_le_pi]⟩
    have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ r_cyl ^ 2 := by nlinarith [sq_nonneg (x 3)]
    have hr1 : r_cyl ≤ (R_big - y_min) / 4 := hrcyl_le_eps.trans hreps_le2
    nlinarith
  have hKdrop1_cpt : IsCompact K_drop1 := by
    have hcl : IsClosed K_drop1 :=
      (isClosed_le ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
        ((PiLp.continuous_apply 2 _ 3).pow 2)) continuous_const).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ 2) continuous_const))
    refine (isCompact_closedBall (0 : Euc4) (y_min + 2)).of_isClosed_subset hcl fun x ⟨h1, h2, h3⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2) + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs] <;> ring
    nlinarith [norm_nonneg x]
  have hKdrop1_geom : ∀ x ∈ K_drop1, (5 / 4 : ℝ) ≤ x 2 ∧ |x 3| ≤ 1 / 4 := fun x ⟨h1, h2, _⟩ => by
    have hx3s : x 3 ^ 2 ≤ r_cyl ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx3_abs : |x 3| ≤ r_cyl := by rw [← sq_abs] at hx3s; nlinarith [abs_nonneg (x 3)]
    exact ⟨by linarith, by linarith⟩
  have htr2_eq : ∀ x : Euc4, (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i - c_min i) ^ 2) =
      x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 := fun x => by rw [Fin.sum_univ_four]; simp [c_min] <;> ring
  obtain ⟨Φ_drop1, hdrop1_out, hdrop1_push, hdrop1_bd⟩ :=
    exists_smoothSlabPush4D_verified (U := beltAnnDomOf R_big) c_min (2 : Fin 4)
      (d := 7 / 4 - y_min) (a_lo := 27 / 16) (a_min := 7 / 4) (a_max := y_min) (a_hi := y_min + r_cyl)
      (R_tr := r_cyl) (by norm_num) (by linarith) (by linarith) hrcyl_pos
      (fun x ⟨h1, h2, h3⟩ => hKdrop1_sub ⟨by rwa [← htr2_eq x], h2, h3⟩)
  have hdrop1_fix : ∀ t x, x ∉ K_drop1 → Φ_drop1.toAmbient.homeo t x = x := fun t x hx => by
    apply hdrop1_out t x; rw [htr2_eq x]
    by_contra hall; push Not at hall; exact hx ⟨hall.1, hall.2.1, hall.2.2⟩
  let Ψ_drop1 : ManifoldSmoothIsotopy4D M := Φ_drop1.liftToManifold e_big he_big (by rw [he_tgt])
  let A_4 : Set M := Ψ_drop1.toGlobal.homeo 1 '' A_3
  have hA4_cpt : IsCompact A_4 := hA3_cpt.image (Ψ_drop1.toGlobal.homeo 1).continuous
  have hΨdrop1_fix : ∀ p, p ∉ e_big.symm '' K_drop1 → Ψ_drop1.toGlobal.homeo 1 p = p := fun p hp => by
    by_cases hps : p ∈ e_big.source
    · change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_drop1.toAmbient).homeo 1 p = p
      rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1 hps]
      change e_big.symm (Φ_drop1.toAmbient.homeo (1 : ℝ) (e_big p)) = p
      rw [hdrop1_fix 1 (e_big p) (fun h => hp ⟨e_big p, h, e_big.left_inv hps⟩), e_big.left_inv hps]
    · exact DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
  have h74_mem : e_big.symm (WithLp.toLp 2 ![0, 0, 7 / 4, 0]) ∈ A_4 := by
    have hc_tgt : c_min ∈ e_big.target := by rw [he_tgt]; exact hKdrop1_sub ⟨by simp [c_min]; positivity, by simp [c_min]; linarith, by simp [c_min]; linarith⟩
    refine ⟨e_big.symm c_min, hq_hit, ?_⟩
    change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_drop1.toAmbient).homeo 1 (e_big.symm c_min) = _
    rw [DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1 hc_tgt]
    have hpush := hdrop1_push c_min (by rw [htr2_eq]; simp [c_min]; positivity)
      (by simp [c_min]; linarith) (by simp [c_min]) (by simp [c_min]) (by simp [c_min]; linarith)
    change e_big.symm (Φ_drop1.toAmbient.homeo (1 : ℝ) c_min) = _
    rw [hpush]; congr 1; ext i; fin_cases i <;> simp [c_min, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
  -- Key property of `A_4`: every `x ∈ beltAnnDomOf R_big` with `x₀²+x₁²+x₂² ≤ 4` and `e_big.symm x ∈ A_4`
  -- came from `K_drop1` with `y_min - r_eps < x_pre 2`, hence `111/64 < x 2` and `x₀²+x₁²+x₃² ≤ r_cyl²`!
  have hA4_in4 : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 → e_big.symm x ∈ A_4 →
      x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ r_cyl ^ 2 ∧ (111 / 64 : ℝ) < x 2 := fun x hx hx4 ⟨p, hp3, hpEq⟩ => by
    have hp_in : p ∈ e_big.symm '' K_drop1 := by
      by_contra hnot
      have hfix := hΨdrop1_fix p hnot
      have hp_eq : p = e_big.symm x := hfix.symm.trans hpEq
      exact hA3_out2 x hx hx4 (hp_eq ▸ hp3)
    rcases hp_in with ⟨x_pre, hxpre_K, rfl⟩
    have hxpre_tgt : x_pre ∈ e_big.target := by rw [he_tgt]; exact hKdrop1_sub hxpre_K
    have hx_eq_img : Φ_drop1.toAmbient.homeo 1 x_pre = x := by
      have h1 : (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_drop1.toAmbient).homeo 1 (e_big.symm x_pre) =
          e_big.symm (Φ_drop1.toAmbient.homeo 1 x_pre) :=
        DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1 hxpre_tgt
      have h2 : e_big.symm (Φ_drop1.toAmbient.homeo 1 x_pre) = e_big.symm x := h1.symm.trans hpEq
      have hdom_img : Φ_drop1.toAmbient.homeo 1 x_pre ∈ beltAnnDomOf R_big := by
        by_contra hnot
        have hnotK : Φ_drop1.toAmbient.homeo 1 x_pre ∉ K_drop1 := fun h => hnot (hKdrop1_sub h)
        -- Actually `Φ_drop1.toAmbient.homeo 1` maps `beltAnnDomOf R_big` into itself (fixes complement)!
        have hfix_inv := hdrop1_fix 1 (Φ_drop1.toAmbient.homeo 1 x_pre) hnotK
        have h3 := (Φ_drop1.toAmbient.homeo 1).injective hfix_inv
        exact hnotK (h3.symm ▸ hxpre_K)
      exact e_big.symm.injOn (show _ ∈ e_big.target from he_tgt.symm ▸ hdom_img)
        (show _ ∈ e_big.target from he_tgt.symm ▸ hx) h2
    have hgt : y_min - r_eps < x_pre 2 := by
      by_contra hle; push Not at hle
      exact hcyl_avoid x_pre hxpre_K.1 hxpre_K.2.1 hle hp3
    have hbd := hdrop1_bd x_pre
    rw [hx_eq_img] at hbd
    have h0 : x 0 = x_pre 0 := hbd.2.2 0 (by decide)
    have h1 : x 1 = x_pre 1 := hbd.2.2 1 (by decide)
    have h3 : x 3 = x_pre 3 := hbd.2.2 3 (by decide)
    have hmin : min (0 : ℝ) (7 / 4 - y_min) = 7 / 4 - y_min := min_eq_right (by linarith)
    rw [hmin] at hbd
    refine ⟨by rw [h0, h1, h3]; exact hxpre_K.1, ?_⟩
    linarith
  -- Step 2: Global minimum `x_min` of `x ↦ x 2` on `S_low`!
  let B_low : Set Euc4 := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ r_cyl ^ 2 ∧
    111 / 64 ≤ x 2 ∧ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4}
  have hBlow_sub : B_low ⊆ beltAnnDomOf R_big := fun x ⟨h1, h2, h3⟩ => by
    have hx3s : x 3 ^ 2 ≤ r_cyl ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx3_abs : |x 3| ≤ r_cyl := by rw [← sq_abs] at hx3s; nlinarith [abs_nonneg (x 3)]
    exact ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)], by nlinarith, by linarith [Real.two_le_pi]⟩
  have hBlow_cpt : IsCompact B_low := by
    have hcl : IsClosed B_low :=
      (isClosed_le ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
        ((PiLp.continuous_apply 2 _ 3).pow 2)) continuous_const).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)).inter
        (isClosed_le ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
          ((PiLp.continuous_apply 2 _ 2).pow 2)) continuous_const))
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun x ⟨h1, _, h3⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + x 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs] <;> ring
    have hx3s : x 3 ^ 2 ≤ r_cyl ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    nlinarith [norm_nonneg x]
  let S_low : Set Euc4 := B_low ∩ e_big.symm ⁻¹' A_4
  have hSlow_cpt : IsCompact S_low := by
    have hsub : B_low ⊆ e_big.target := by rw [he_tgt]; exact hBlow_sub
    have hcl_B : IsClosed {x : B_low | e_big.symm x.1 ∈ A_4} :=
      hA4_cpt.isClosed.preimage (e_big.continuousOn_symm.comp_continuous continuous_subtype_val fun x => hsub x.2)
    have himg : S_low = Subtype.val '' {x : B_low | e_big.symm x.1 ∈ A_4} := by
      ext x; constructor
      · intro ⟨hxB, hxA⟩; exact ⟨⟨x, hxB⟩, hxA, rfl⟩
      · rintro ⟨⟨x, hxB⟩, hxA, rfl⟩; exact ⟨hxB, hxA⟩
    have hS_cl : IsClosed S_low := by rw [himg]; exact hBlow_cpt.isClosed.isClosedMap_subtype_val _ hcl_B
    exact hBlow_cpt.of_isClosed_subset hS_cl Set.inter_subset_left
  have hSlow_ne : S_low.Nonempty := ⟨WithLp.toLp 2 ![0, 0, 7 / 4, 0],
    ⟨⟨by simp; positivity, by simp; norm_num, by simp; norm_num⟩, h74_mem⟩⟩
  obtain ⟨x_min, hxmin_mem, hxmin_le⟩ :=
    hSlow_cpt.exists_isMinOn hSlow_ne (PiLp.continuous_apply 2 _ 2).continuousOn
  have hxmin_dom : x_min ∈ beltAnnDomOf R_big := hBlow_sub hxmin_mem.1
  have hxmin_tgt : x_min ∈ e_big.target := by rwa [he_tgt]
  have hxmin_in4 := hA4_in4 x_min hxmin_dom hxmin_mem.1.2.2 hxmin_mem.2
  have hxmin_tr : x_min 0 ^ 2 + x_min 1 ^ 2 + x_min 3 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by
    nlinarith [hxmin_in4.1, hrcyl_pos, hrcyl_le_eps, hreps_le3]
  have hxmin_lo : (111 / 64 : ℝ) < x_min 2 := hxmin_in4.2
  have hxmin_hi : x_min 2 ≤ 7 / 4 := by
    have h1 := hxmin_le (show WithLp.toLp 2 ![(0 : ℝ), 0, 7 / 4, 0] ∈ S_low from
      ⟨⟨by simp; positivity, by simp; norm_num, by simp; norm_num⟩, h74_mem⟩)
    simpa using h1
  have hA4_min : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 → e_big.symm x ∈ A_4 →
      x_min 2 ≤ x 2 := fun x hx hx4 hxA => by
    have hin := hA4_in4 x hx hx4 hxA
    exact hxmin_le ⟨⟨hin.1, hin.2.le, hx4⟩, hxA⟩
  rcases hxmin_mem.2 with ⟨_, ⟨_, ⟨θ_min, rfl⟩, rfl⟩, hθmin_eq⟩
  -- Define `f_4 : Euc 2 → Euc4` and find `r_f`, `r_st`!
  let Ψ_14 : ManifoldSmoothIsotopy4D M := Ψ_1.trans Ψ_drop1
  have hΨ14_one : ∀ p : M, Ψ_14.toGlobal.homeo 1 p = Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 p) := fun p => by
    unfold Ψ_14 ManifoldSmoothIsotopy4D.trans GlobalIsotopy.trans GlobalIsotopy.homeo
    rfl
  let f_4 : Euc 2 → Euc4 := fun z =>
    e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
      (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))))
  have hf4_0 : f_4 0 = x_min := by
    change e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
      (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + 0)))) = x_min
    rw [add_zero, annularLocalCoreMap4D_apply_coord, hθmin_eq, e_big.right_inv hxmin_tgt]
  have hloc_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun z : Euc 2 => Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
        (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z)))) := by
    refine Ψ_drop1.contMDiff_one.comp (Ψ_1.contMDiff_one.comp ?_)
    unfold annularLocalCoreMap4D
    exact att_a.contMDiffOn_extMap.comp_contMDiff
      (((contDiff_sphereLocalParam4D θ_min).comp (contDiff_const.add contDiff_id)).prodMk contDiff_const).contMDiff
      fun z => mem_annularSphereDomain_of_sphere ⟨_, sphereLocalParam4D_mem_sphere θ_min _⟩ 0
  have h0_src : Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
      (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + 0))) ∈ e_big.source := by
    rw [add_zero, annularLocalCoreMap4D_apply_coord, hθmin_eq]
    exact e_big.map_target hxmin_tgt
  have hf4_cd0 : ContDiffAt ℝ ∞ f_4 0 :=
    contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas he_big).contMDiffAt
      (e_big.open_source.mem_nhds h0_src)).comp 0 hloc_sm.contMDiffAt)
  let U_good : Set (Euc 2) :=
    ((fun z : Euc 2 => Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
        (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z)))) ⁻¹' e_big.source) ∩
    {z : Euc 2 | (if 0 ≤ θ_min.1 2 then -1 / 2 < sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2
                  else sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2 < 1 / 2)}
  have hUgood_open : IsOpen U_good := by
    refine (e_big.open_source.preimage hloc_sm.continuous).inter ?_
    have hcont_p : Continuous (fun z : Euc 2 => sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2) :=
      (PiLp.continuous_apply 2 _ 2).comp ((contDiff_sphereLocalParam4D θ_min).continuous.comp (continuous_const.add continuous_id))
    split_ifs
    · exact isOpen_Ioi.preimage hcont_p
    · exact isOpen_Iio.preimage hcont_p
  have h0_Ugood : (0 : Euc 2) ∈ U_good := by
    refine ⟨h0_src, ?_⟩
    change (if 0 ≤ θ_min.1 2 then -1 / 2 < sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + 0) 2
      else sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + 0) 2 < 1 / 2)
    rw [add_zero, sphereLocalParam4D_apply_coord]; split_ifs <;> linarith
  have hUcd_cd : ContDiffOn ℝ ∞ f_4 U_good :=
    contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas he_big).comp hloc_sm.contMDiffOn (fun _ hz => hz.1)
  have hball4_nhds : {z : Euc 2 | f_4 z 0 ^ 2 + f_4 z 1 ^ 2 + f_4 z 2 ^ 2 < 4} ∈ 𝓝 (0 : Euc 2) := by
    have hcont : ContinuousAt (fun z : Euc 2 => f_4 z 0 ^ 2 + f_4 z 1 ^ 2 + f_4 z 2 ^ 2) 0 :=
      ((((PiLp.continuous_apply 2 _ 0).continuousAt.comp hf4_cd0.continuousAt).pow 2).add
        (((PiLp.continuous_apply 2 _ 1).continuousAt.comp hf4_cd0.continuousAt).pow 2)).add
        (((PiLp.continuous_apply 2 _ 2).continuousAt.comp hf4_cd0.continuousAt).pow 2)
    refine hcont.eventually (isOpen_Iio.mem_nhds ?_)
    change f_4 0 0 ^ 2 + f_4 0 1 ^ 2 + f_4 0 2 ^ 2 < 4
    rw [hf4_0]; nlinarith [sq_nonneg (x_min 3)]
  have hUall_nhds : U_good ∩ {z : Euc 2 | f_4 z 0 ^ 2 + f_4 z 1 ^ 2 + f_4 z 2 ^ 2 < 4} ∈ 𝓝 (0 : Euc 2) :=
    Filter.inter_mem (hUgood_open.mem_nhds h0_Ugood) hball4_nhds
  obtain ⟨r_f_big, hrfbig_pos, hrfbig_sub⟩ := Metric.mem_nhds_iff.mp hUall_nhds
  have hrfbig_good (z : Euc 2) (hz : z ∈ Metric.ball 0 r_f_big) :
      z ∈ U_good ∧ f_4 z 0 ^ 2 + f_4 z 1 ^ 2 + f_4 z 2 ^ 2 < 4 := hrfbig_sub hz
  let r_f : ℝ := r_f_big / 2
  have hrf_pos : 0 < r_f := half_pos hrfbig_pos
  have hrf_cl_sub : Metric.closedBall (0 : Euc 2) r_f ⊆ Metric.ball (0 : Euc 2) r_f_big :=
    Metric.closedBall_subset_ball (by dsimp only [r_f]; linarith)
  have hf4_cd : ContDiffOn ℝ ∞ f_4 (Metric.ball 0 r_f) :=
    hUcd_cd.mono fun z hz => (hrfbig_good z (hrf_cl_sub (Metric.ball_subset_closedBall hz))).1
  have hf4_good : ∀ z ∈ Metric.closedBall (0 : Euc 2) r_f,
      Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
        (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))) ∈ e_big.source ∧
      (if 0 ≤ θ_min.1 2 then -1 / 2 < sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2
       else sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2 < 1 / 2) ∧
      f_4 z 0 ^ 2 + f_4 z 1 ^ 2 + f_4 z 2 ^ 2 < 4 := fun z hz => by
    have h := hrfbig_good z (hrf_cl_sub hz)
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hLocalCore (u : Euc 2) : annularLocalCoreMap4D att_a θ_min u =
      att_a.core ⟨sphereLocalParam4D θ_min u, sphereLocalParam4D_mem_sphere θ_min u⟩ := by
    exact att_a.extMap_eq ⟨sphereLocalParam4D θ_min u, sphereLocalParam4D_mem_sphere θ_min u⟩
      ⟨0, mem_closedBall_self zero_le_one⟩
  have hf4_min : ∀ z ∈ Metric.ball (0 : Euc 2) r_f, x_min 2 ≤ f_4 z 2 := fun z hz => by
    have hg := hf4_good z (Metric.ball_subset_closedBall hz)
    have hdom : f_4 z ∈ beltAnnDomOf R_big := by rw [← he_tgt]; exact e_big.map_source hg.1
    have hmem : e_big.symm (f_4 z) ∈ A_4 := by
      change e_big.symm (e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
        (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))))) ∈ A_4
      rw [e_big.left_inv hg.1]
      exact ⟨Ψ_1.toGlobal.homeo 1 (att_a.core ⟨sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z),
        sphereLocalParam4D_mem_sphere θ_min _⟩), ⟨_, ⟨_, rfl⟩, rfl⟩, by
        congr 2; exact (hLocalCore (sphereLocalCoord4D θ_min + z)).symm⟩
    exact hA4_min (f_4 z) hdom hg.2.2.le hmem
  have hf4_horz : ∀ z : Euc 2, (fderiv ℝ f_4 0 z) 2 = 0 := by
    have hmin_loc : IsLocalMin (fun z : Euc 2 => f_4 z 2) 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf_pos)] with z hz
      change f_4 0 2 ≤ f_4 z 2
      rw [hf4_0]; exact hf4_min z hz
    have hfd : HasFDerivAt (fun z : Euc 2 => f_4 z 2)
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).comp (fderiv ℝ f_4 0)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp 0
        (hf4_cd0.differentiableAt (by simp)).hasFDerivAt
    have h0 := hmin_loc.hasFDerivAt_eq_zero hfd
    intro z
    have := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L z) h0
    simpa using this
  have hf4_inj_cl : Set.InjOn f_4 (Metric.closedBall (0 : Euc 2) r_f) := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := (hf4_good z₁ hz₁).1
    have h2 := (hf4_good z₂ hz₂).1
    have hM := e_big.injOn h1 h2 hEq
    have hcore := (Ψ_1.toGlobal.homeo 1).injective ((Ψ_drop1.toGlobal.homeo 1).injective hM)
    have hcore1 : annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z₁) =
        att_a.core ⟨sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z₁), sphereLocalParam4D_mem_sphere θ_min _⟩ :=
      hLocalCore (sphereLocalCoord4D θ_min + z₁)
    have hcore2 : annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z₂) =
        att_a.core ⟨sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z₂), sphereLocalParam4D_mem_sphere θ_min _⟩ :=
      hLocalCore (sphereLocalCoord4D θ_min + z₂)
    rw [hcore1, hcore2] at hcore
    have hθ := congrArg (fun p : SphereS2 × ClosedD2 => p.1.1) (ha_inj hcore)
    have hcoord := congrArg (sphereLocalInv4D θ_min) hθ
    rw [sphereLocalInv4D_sphereLocalParam4D_self, sphereLocalInv4D_sphereLocalParam4D_self] at hcoord
    exact add_left_cancel hcoord
  have hf4_closed : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ Metric.ball (0 : Euc 2) r_f, ‖f_4 z - x_min‖ < δ → ‖z‖ < ε := fun ε hε => by
    let K_ε : Set (Euc 2) := Metric.closedBall (0 : Euc 2) r_f \ Metric.ball (0 : Euc 2) ε
    have hKε_cpt : IsCompact K_ε := (isCompact_closedBall 0 r_f).diff Metric.isOpen_ball
    by_cases hne : K_ε.Nonempty
    · have hcont : ContinuousOn (fun z : Euc 2 => ‖f_4 z - x_min‖) K_ε := by
        have hf4_cont_cl : ContinuousOn f_4 (Metric.closedBall 0 r_f) :=
          (hUcd_cd.mono fun z hz => (hrfbig_good z (hrf_cl_sub hz)).1).continuousOn
        exact (hf4_cont_cl.mono Set.diff_subset |>.sub continuousOn_const).norm
      obtain ⟨z₀, hz₀_mem, hz₀_le⟩ := hKε_cpt.exists_isMinOn hne hcont
      have hpos : 0 < ‖f_4 z₀ - x_min‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro hEq
        have hz₀_0 := hf4_inj_cl hz₀_mem.1 (Metric.mem_closedBall_self hrf_pos.le) (hEq.trans hf4_0.symm)
        exact hz₀_mem.2 (hz₀_0 ▸ Metric.mem_ball_self hε)
      refine ⟨‖f_4 z₀ - x_min‖, hpos, fun z hz hlt => ?_⟩
      by_contra hge; push Not at hge
      have hz_K : z ∈ K_ε := ⟨Metric.ball_subset_closedBall hz, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
      exact (not_lt_of_ge (show ‖f_4 z₀ - x_min‖ ≤ ‖f_4 z - x_min‖ from hz₀_le hz_K)) hlt
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun z hz _ => ?_⟩
      by_contra hge; push Not at hge
      have hz_K : z ∈ K_ε := ⟨Metric.ball_subset_closedBall hz, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
      rw [hne] at hz_K; exact hz_K
  have hf4_inj : Function.Injective (fderiv ℝ f_4 0) := by
    let p₀ := att_a.core θ_min
    let ch₀ := chartAt Euc4 p₀
    have hch₀ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p₀
    let G_ch : Euc4 → Euc4 := e_big ∘ (Ψ_14.toGlobal.homeo 1) ∘ ch₀.symm
    let G_inv : Euc4 → Euc4 := ch₀ ∘ (Ψ_14.toGlobal.homeo 1).symm ∘ e_big.symm
    have hpm_src : Ψ_14.toGlobal.homeo 1 p₀ ∈ e_big.source := by
      change Ψ_14.toGlobal.homeo 1 (att_a.core θ_min) ∈ e_big.source
      rw [hΨ14_one, hθmin_eq]; exact e_big.map_target hxmin_tgt
    have hG_cd : ContDiffAt ℝ ∞ G_ch (ch₀ p₀) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch₀.symm (ch₀ p₀) :=
        (contMDiffOn_symm_of_mem_maximalAtlas hch₀).contMDiffAt
          (ch₀.open_target.mem_nhds (ch₀.map_source (mem_chart_source Euc4 p₀)))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ_14.toGlobal.homeo 1) (ch₀.symm (ch₀ p₀)) :=
        Ψ_14.contMDiff_one.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big (Ψ_14.toGlobal.homeo 1 (ch₀.symm (ch₀ p₀))) :=
        (contMDiffOn_of_mem_maximalAtlas he_big).contMDiffAt
          (e_big.open_source.mem_nhds (by rwa [ch₀.left_inv (mem_chart_source Euc4 p₀)]))
      exact contMDiffAt_iff_contDiffAt.mp (h3.comp (ch₀ p₀) (h2.comp (ch₀ p₀) h1))
    have hGinv_cd : ContDiffAt ℝ ∞ G_inv (G_ch (ch₀ p₀)) := by
      have hGpt : G_ch (ch₀ p₀) = x_min := by
        change e_big (Ψ_14.toGlobal.homeo 1 (ch₀.symm (ch₀ p₀))) = x_min
        rw [ch₀.left_inv (mem_chart_source Euc4 p₀), hΨ14_one, hθmin_eq, e_big.right_inv hxmin_tgt]
      rw [hGpt]
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big.symm x_min :=
        (contMDiffOn_symm_of_mem_maximalAtlas he_big).contMDiffAt (e_big.open_target.mem_nhds hxmin_tgt)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ_14.toGlobal.homeo 1).symm (e_big.symm x_min) :=
        Ψ_14.contMDiff_one_symm.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch₀ ((Ψ_14.toGlobal.homeo 1).symm (e_big.symm x_min)) :=
        (contMDiffOn_of_mem_maximalAtlas hch₀).contMDiffAt (ch₀.open_source.mem_nhds (by
          rw [← hθmin_eq, ← hΨ14_one, (Ψ_14.toGlobal.homeo 1).symm_apply_apply]; exact mem_chart_source Euc4 p₀))
      exact contMDiffAt_iff_contDiffAt.mp (h3.comp x_min (h2.comp x_min h1))
    have hG_left : (G_inv ∘ G_ch) =ᶠ[𝓝 (ch₀ p₀)] id := by
      have h1 : ∀ᶠ z in 𝓝 (ch₀ p₀), z ∈ ch₀.target := ch₀.open_target.mem_nhds (ch₀.map_source (mem_chart_source Euc4 p₀))
      have hcont : ContinuousAt (fun z : Euc4 => Ψ_14.toGlobal.homeo 1 (ch₀.symm z)) (ch₀ p₀) :=
        (Ψ_14.toGlobal.homeo 1).continuous.continuousAt.comp
          (ch₀.continuousOn_symm.continuousAt (ch₀.open_target.mem_nhds (ch₀.map_source (mem_chart_source Euc4 p₀))))
      have h2 : ∀ᶠ z in 𝓝 (ch₀ p₀), Ψ_14.toGlobal.homeo 1 (ch₀.symm z) ∈ e_big.source :=
        hcont.eventually_mem (by
          change e_big.source ∈ 𝓝 (Ψ_14.toGlobal.homeo 1 (ch₀.symm (ch₀ p₀)))
          rw [ch₀.left_inv (mem_chart_source Euc4 p₀)]
          exact e_big.open_source.mem_nhds hpm_src)
      filter_upwards [h1, h2] with z hz1 hz2
      change ch₀ ((Ψ_14.toGlobal.homeo 1).symm (e_big.symm (e_big (Ψ_14.toGlobal.homeo 1 (ch₀.symm z))))) = z
      rw [e_big.left_inv hz2, (Ψ_14.toGlobal.homeo 1).symm_apply_apply, ch₀.right_inv hz1]
    have hG_inj : Function.Injective (fderiv ℝ G_ch (ch₀ p₀)) := by
      have hcomp := fderiv_comp (ch₀ p₀) (hGinv_cd.differentiableAt (by simp)) (hG_cd.differentiableAt (by simp))
      have hid : fderiv ℝ (G_inv ∘ G_ch) (ch₀ p₀) = ContinuousLinearMap.id ℝ Euc4 := by
        rw [hG_left.fderiv_eq, (hasFDerivAt_id (ch₀ p₀)).fderiv]
      intro a b hEq
      have h1 := congrArg (fderiv ℝ G_inv (G_ch (ch₀ p₀))) hEq
      change ((fderiv ℝ G_inv (G_ch (ch₀ p₀))).comp (fderiv ℝ G_ch (ch₀ p₀))) a =
        ((fderiv ℝ G_inv (G_ch (ch₀ p₀))).comp (fderiv ℝ G_ch (ch₀ p₀))) b at h1
      rw [← hcomp, hid] at h1; exact h1
    let emb2 : Euc 2 →L[ℝ] Euc4 :=
      euc4ProdCLEStep2.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
    have hemb2_inj : Function.Injective emb2 := fun a b hEq => congrArg Prod.fst (euc4ProdCLEStep2.symm.injective hEq)
    let g : Euc 2 → Euc4 := fun u => euc2ProdToEuc4 (sphereLocalCoord4D θ_min + u, 0)
    have hfg (u : Euc 2) : annularLocalFramedMap4D att_a θ_min (g u) =
        annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + u) := by
      simp only [annularLocalFramedMap4D, annularLocalCoreMap4D, g, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hfg0 : annularLocalFramedMap4D att_a θ_min (g 0) = p₀ := by
      rw [hfg, add_zero, annularLocalCoreMap4D_apply_coord]
    have hf4_ev : f_4 =ᶠ[𝓝 (0 : Euc 2)] G_ch ∘ ((ch₀ ∘ annularLocalFramedMap4D att_a θ_min) ∘ g) := by
      have hgc : Continuous g :=
        euc4ProdCLEStep2.symm.continuous.comp ((continuous_const.add continuous_id).prodMk continuous_const)
      have hcont : ContinuousAt (fun u : Euc 2 => annularLocalFramedMap4D att_a θ_min (g u)) 0 :=
        (contMDiff_annularLocalFramedMap4D att_a θ_min).continuous.continuousAt.comp hgc.continuousAt
      filter_upwards [hcont.eventually (show ch₀.source ∈ 𝓝 (annularLocalFramedMap4D att_a θ_min (g 0)) by
        rw [hfg0]; exact ch₀.open_source.mem_nhds (mem_chart_source Euc4 p₀))] with u hu
      change e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
          (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + u)))) =
        e_big (Ψ_14.toGlobal.homeo 1 (ch₀.symm (ch₀ (annularLocalFramedMap4D att_a θ_min (g u)))))
      rw [ch₀.left_inv hu, hΨ14_one, hfg]
    have hg_fd : HasFDerivAt g emb2 0 := by
      have hsum : g = fun u => euc2ProdToEuc4 (sphereLocalCoord4D θ_min, 0) + emb2 u := by
        funext u
        change euc4ProdCLEStep2.symm (sphereLocalCoord4D θ_min + u, (0 : Euc 2)) =
          euc4ProdCLEStep2.symm (sphereLocalCoord4D θ_min, 0) + euc4ProdCLEStep2.symm (u, 0)
        rw [← map_add]
        congr 1
        exact Prod.ext rfl (zero_add _).symm
      rw [hsum]
      exact ((hasFDerivAt_const _ (0 : Euc 2)).add emb2.hasFDerivAt).congr_fderiv (by simp)
    have hg0 : g 0 = euc2ProdToEuc4 (sphereLocalCoord4D θ_min, 0) := by simp [g]
    have h0_pt : (ch₀ ∘ annularLocalFramedMap4D att_a θ_min) (g 0) = ch₀ p₀ :=
      congrArg ch₀ hfg0
    have hinner_diff : DifferentiableAt ℝ (ch₀ ∘ annularLocalFramedMap4D att_a θ_min) (g 0) := by
      rw [hg0]
      exact (contDiffAt_chart_annularLocalFramedMap4D att_a θ_min).differentiableAt (by simp)
    have hfd_inner : fderiv ℝ ((ch₀ ∘ annularLocalFramedMap4D att_a θ_min) ∘ g) 0 =
        (fderiv ℝ (ch₀ ∘ annularLocalFramedMap4D att_a θ_min) (g 0)).comp emb2 := by
      rw [fderiv_comp 0 hinner_diff hg_fd.differentiableAt, hg_fd.fderiv]
    have houter_diff : DifferentiableAt ℝ G_ch (((ch₀ ∘ annularLocalFramedMap4D att_a θ_min) ∘ g) 0) := by
      change DifferentiableAt ℝ G_ch ((ch₀ ∘ annularLocalFramedMap4D att_a θ_min) (g 0))
      rw [h0_pt]
      exact hG_cd.differentiableAt (by simp)
    have hfd_tot : fderiv ℝ f_4 0 = (fderiv ℝ G_ch (ch₀ p₀)).comp
        ((fderiv ℝ (ch₀ ∘ annularLocalFramedMap4D att_a θ_min) (g 0)).comp emb2) := by
      rw [hf4_ev.fderiv_eq, fderiv_comp 0 houter_diff (hinner_diff.comp 0 hg_fd.differentiableAt),
        hfd_inner]
      change (fderiv ℝ G_ch ((ch₀ ∘ annularLocalFramedMap4D att_a θ_min) (g 0))).comp _ = _
      rw [h0_pt]
    have hA_inj : Function.Injective (fderiv ℝ (ch₀ ∘ annularLocalFramedMap4D att_a θ_min) (g 0)) := by
      rw [hg0]
      exact (ha_reg θ_min).1
    rw [hfd_tot]
    exact hG_inj.comp (hA_inj.comp hemb2_inj)
  -- Find `r_st ≤ 1/32` so `e_big.symm '' closedBall x_min r_st` meets `A_4` ONLY inside `f_4 '' ball 0 r_f`!
  let V_θ : Set SphereS2 := {θ : SphereS2 |
    (if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2) ∧
    sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min ∈ Metric.ball (0 : Euc 2) r_f}
  have hVθ_open : IsOpen V_θ := by
    have h1 : IsOpen {θ : SphereS2 | if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2} := by
      split_ifs
      · exact isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
      · exact isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
    have hcont : ContinuousOn (fun θ : SphereS2 => sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min)
        {θ : SphereS2 | if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2} := fun θ hθ =>
      (((contDiffAt_neckSlideSphereLocalInv4D (θ₀ := θ_min) (w := θ.1) (by
          change (if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2) at hθ
          split_ifs at hθ ⊢ <;> linarith)).continuousAt.comp
        continuous_subtype_val.continuousAt).sub continuousAt_const).continuousWithinAt
    exact hcont.isOpen_inter_preimage h1 Metric.isOpen_ball
  have hθm_Vθ : θ_min ∈ V_θ := by
    refine ⟨?_, ?_⟩
    · change if 0 ≤ θ_min.1 2 then -1 / 2 < θ_min.1 2 else θ_min.1 2 < 1 / 2
      split_ifs <;> linarith
    · change sphereLocalInv4D θ_min θ_min.1 - sphereLocalCoord4D θ_min ∈ Metric.ball (0 : Euc 2) r_f
      rw [sphereLocalInv4D_self, sub_self]; exact Metric.mem_ball_self hrf_pos
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hKfar_cl : IsClosed ((Ψ_drop1.toGlobal.homeo 1 ∘ Ψ_1.toGlobal.homeo 1 ∘ att_a.core) '' V_θᶜ) :=
    (hVθ_open.isClosed_compl.isCompact.image
      ((Ψ_drop1.toGlobal.homeo 1).continuous.comp ((Ψ_1.toGlobal.homeo 1).continuous.comp att_a.core.continuous))).isClosed
  have hxmin_notKfar : e_big.symm x_min ∉ (Ψ_drop1.toGlobal.homeo 1 ∘ Ψ_1.toGlobal.homeo 1 ∘ att_a.core) '' V_θᶜ := by
    rintro ⟨θ, hθ, hEq⟩
    have hθ_eq : θ = θ_min := congrArg Prod.fst (ha_inj ((Ψ_1.toGlobal.homeo 1).injective
      ((Ψ_drop1.toGlobal.homeo 1).injective (hEq.trans hθmin_eq.symm))))
    exact hθ (hθ_eq ▸ hθm_Vθ)
  obtain ⟨r_far4, hrfar4_pos, hrfar4_sub⟩ := Metric.isOpen_iff.mp
    (e_big.continuousOn_symm.isOpen_inter_preimage e_big.open_target hKfar_cl.isOpen_compl) x_min
    ⟨hxmin_tgt, hxmin_notKfar⟩
  let r_st : ℝ := min (1 / 32) (r_far4 / 2)
  have hrst_pos : 0 < r_st := lt_min (by norm_num) (by positivity)
  refine ⟨Φ_drop1, K_drop1, x_min, θ_min, r_f, r_st, hKdrop1_cpt, hKdrop1_sub, hKdrop1_geom, hdrop1_fix,
    hxmin_tr, hxmin_lo, hxmin_hi, hθmin_eq, hA4_min, hrf_pos, hrst_pos, min_le_left _ _,
    hf4_cd, hf4_0, hf4_inj, hf4_min, hf4_horz, hf4_closed,
    fun z hz => ⟨(hf4_good z (Metric.ball_subset_closedBall hz)).1, (hf4_good z (Metric.ball_subset_closedBall hz)).2.1⟩,
    fun x hx hx_dist hxA => ?_⟩
  rcases hxA with ⟨_, ⟨_, ⟨θ, rfl⟩, rfl⟩, hθEq⟩
  have hθ_V : θ ∈ V_θ := by
    by_contra hnot
    have hball_mem : x ∈ Metric.ball x_min r_far4 := by
      rw [Metric.mem_ball, dist_eq_norm]; have : r_st ≤ r_far4 / 2 := min_le_right _ _; linarith
    exact (hrfar4_sub hball_mem).2 ⟨θ, hnot, hθEq⟩
  let z : Euc 2 := sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min
  refine ⟨z, hθ_V.2, ?_⟩
  have hparam : sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) = θ.1 := by
    have heq : sphereLocalCoord4D θ_min + z = sphereLocalInv4D θ_min θ.1 := by dsimp only [z]; abel
    rw [heq]; exact sphereLocalParam4D_sphereLocalInv4D θ_min θ.2 (by
      have hh : (if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2) := hθ_V.1
      split_ifs at hh ⊢ <;> linarith)
  have hcore_eq : annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z) = att_a.core θ := by
    change att_a.extMap (sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z), 0) = att_a.core θ
    rw [hparam]; exact att_a.extMap_eq θ ⟨0, mem_closedBall_self zero_le_one⟩
  change e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z)))) = x
  rw [hcore_eq, hθEq, e_big.right_inv (by rwa [he_tgt])]


#print axioms sphereLocalInv4D_sphereLocalParam4D_self
#print axioms exists_push2_drop1_min_4d
end Poincare4DModern.Outer
