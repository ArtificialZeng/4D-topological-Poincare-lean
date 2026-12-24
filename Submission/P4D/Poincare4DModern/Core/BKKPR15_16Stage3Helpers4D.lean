import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Stage 3 Helpers — 2D Point-Moving Diffeos, Disjoint Whitney Arcs, `Δω = ±1` Boundary Twist, & Fig. 15.9 Push-Off

Self-contained smooth differential topology building blocks for Stage 3 (BKKPR Lemma 15.3),
Stage 4 (Prop. 16.1), and Stage 5 (Prop. 16.2):

1. **Part 3.1 (`exists_euc2_diffeo_moving_finite_points`, `exists_pairwiseDisjoint_arcs_in_openD2`,
   `exists_pairwiseDisjoint_arcs_in_sphereS2`)**:
   Compactly supported `C^∞` 2D bump-translation diffeomorphisms via Banach contraction + IFT,
   producing global `C^∞` diffeomorphisms moving any finite injective tuple in `Metric.ball 0 R`
   to any other (fixing a closed annulus outside `closedBall 0 R₁`), yielding pairwise disjoint
   smooth embedded arcs with disjoint rectangular collars in `OpenD2 \ Z` and `SphereS2 \ Z`.
2. **Part 3.2 (`boundaryTwistP`, `boundaryTwistFrame`, `boundaryTwistModel4D`)**:
   Explicit closed-form `C^∞` 4D boundary twist (`ZERO` integrals!) on the half-plane `y ≥ 0`
   fixing `y = 0` and `(−1/2, 1/2)ᶜ ∪ [18, ∞)` pointwise, non-degenerate immersion everywhere,
   carrying a global smooth orthonormal normal 2-frame rotating by **exact `±2π`** (`Δω = ±1`)
   along `y = 0` relative to the Whitney boundary frame!
3. **Part 3.3 (`fig15_9Shear4D`, `fig15_9_diffeo_4d`)**:
   Explicit compactly supported `C^∞` 4D diffeomorphism executing BKKPR Fig. 15.9: pushes the
   transverse sheet `{x₀ = 0, x₂ = c}` off the Whitney disc half-plane `{x₁ = 0, x₂ ≥ 0, x₃ = 0}`
   across the boundary sheet `{x₂ = 0, x₃ = 0}`, removing the interior intersection with `W` and
   creating **EXACTLY TWO** opposite-sign transverse intersections with `{x₂ = 0, x₃ = 0}`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Topology unitInterval Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Part 3.1 — Compactly Supported 2D Point-Moving Diffeomorphisms & Pairwise Disjoint Arcs -/

section PointMovingDiffeo2D

/-- Smooth `C^∞` bump-translation map `u ↦ u + radialBump2D x₀ r u • w` on `Euc 2`. -/
def bumpShift2D (x₀ w : Euc 2) (r : ℝ) (u : Euc 2) : Euc 2 :=
  u + radialBump2D x₀ r u • w

lemma bumpShift2D_contDiff (x₀ w : Euc 2) (r : ℝ) :
    ContDiff ℝ ∞ (bumpShift2D x₀ w r) :=
  contDiff_id.add ((radialBump2D_contDiff x₀ r).smul contDiff_const)

lemma bumpShift2D_at_center (x₀ w : Euc 2) {r : ℝ} (hr : 0 < r) :
    bumpShift2D x₀ w r x₀ = x₀ + w := by
  unfold bumpShift2D
  rw [radialBump2D_one_of_le hr (by simp; linarith), one_smul]

lemma bumpShift2D_eq_self_outside (x₀ w : Euc 2) {r : ℝ} (hr : 0 < r)
    {u : Euc 2} (hu : 3 / 4 * r ≤ ‖u - x₀‖) :
    bumpShift2D x₀ w r u = u := by
  unfold bumpShift2D
  rw [radialBump2D_zero_of_ge hr hu, zero_smul, add_zero]

/-- Elementary 1-step compactly supported `C^∞` diffeomorphism of `Euc 2` supported inside
`Metric.closedBall x₀ r` moving `x₀` to `x₀ + w`, for sufficiently small `‖w‖`. -/
lemma exists_bumpShift2D_diffeo (x₀ : Euc 2) {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧
      ∀ w : Euc 2, ‖w‖ ≤ η →
        ∃ Φ : Euc 2 ≃ₜ Euc 2,
          (∀ u, Φ u = bumpShift2D x₀ w r u) ∧
          ContDiff ℝ ∞ Φ ∧
          ContDiff ℝ ∞ Φ.symm ∧
          Φ x₀ = x₀ + w ∧
          (∀ u, 3 / 4 * r ≤ ‖u - x₀‖ → Φ u = u ∧ Φ.symm u = u) := by
  obtain ⟨B, hB_pos, hB⟩ := radialBump2D_fderiv_bounded x₀ hr
  refine ⟨1 / (2 * B), by positivity, fun w hw => ?_⟩
  have hLip_b : LipschitzWith (⟨B, hB_pos.le⟩ : NNReal) (radialBump2D x₀ r) :=
    lipschitzWith_of_nnnorm_fderiv_le ((radialBump2D_contDiff x₀ r).differentiable (by simp))
      (fun u => by change ‖fderiv ℝ (radialBump2D x₀ r) u‖ ≤ B; exact hB u)
  have hbw_le : B * ‖w‖ ≤ 1 / 2 := by
    calc B * ‖w‖ ≤ B * (1 / (2 * B)) := mul_le_mul_of_nonneg_left hw hB_pos.le
      _ = 1 / 2 := by field_simp [hB_pos.ne']
  have hpert_lip : ∀ u v : Euc 2,
      ‖radialBump2D x₀ r u • w - radialBump2D x₀ r v • w‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    intro u v
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have h1 : |radialBump2D x₀ r u - radialBump2D x₀ r v| ≤ B * ‖u - v‖ := by
      have h := hLip_b.dist_le_mul u v
      rw [Real.dist_eq, dist_eq_norm] at h
      exact h
    calc |radialBump2D x₀ r u - radialBump2D x₀ r v| * ‖w‖
        ≤ (B * ‖u - v‖) * ‖w‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
      _ = (B * ‖w‖) * ‖u - v‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖u - v‖ := mul_le_mul_of_nonneg_right hbw_le (norm_nonneg _)
  have hinj : Function.Injective (bumpShift2D x₀ w r) := by
    intro u v hEq
    have hsub : u - v = -(radialBump2D x₀ r u • w - radialBump2D x₀ r v • w) := by
      unfold bumpShift2D at hEq
      ext i
      have hi := congrArg (fun z : Euc 2 => z i) hEq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have hnorm : ‖u - v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
      calc ‖u - v‖ = ‖-(radialBump2D x₀ r u • w - radialBump2D x₀ r v • w)‖ := by rw [hsub]
        _ = ‖radialBump2D x₀ r u • w - radialBump2D x₀ r v • w‖ := norm_neg _
        _ ≤ (1 / 2 : ℝ) * ‖u - v‖ := hpert_lip u v
    have h0 : ‖u - v‖ = 0 := by linarith [norm_nonneg (u - v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hsurj : Function.Surjective (bumpShift2D x₀ w r) := by
    intro y
    let T : Euc 2 → Euc 2 := fun u => y - radialBump2D x₀ r u • w
    have hT_contr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T := by
      refine ⟨NNReal.coe_lt_coe.mp (show (1 / 2 : ℝ) < 1 by norm_num), LipschitzWith.of_dist_le_mul fun u v => ?_⟩
      change dist (y - radialBump2D x₀ r u • w) (y - radialBump2D x₀ r v • w) ≤ (1 / 2 : ℝ) * dist u v
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : (y - radialBump2D x₀ r u • w) - (y - radialBump2D x₀ r v • w) =
          -(radialBump2D x₀ r u • w - radialBump2D x₀ r v • w) := by abel
      rw [hsub, norm_neg]
      exact hpert_lip u v
    refine ⟨hT_contr.fixedPoint T, ?_⟩
    have hfp : T (hT_contr.fixedPoint T) = hT_contr.fixedPoint T := hT_contr.fixedPoint_isFixedPt
    dsimp only [T] at hfp
    unfold bumpShift2D
    ext i
    have hi := congrArg (fun z : Euc 2 => z i) hfp
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hbij_fd : ∀ u : Euc 2, Function.Bijective (fderiv ℝ (bumpShift2D x₀ w r) u) := by
    intro u
    have hfd : HasFDerivAt (bumpShift2D x₀ w r)
        (ContinuousLinearMap.id ℝ (Euc 2) +
          (fderiv ℝ (radialBump2D x₀ r) u).smulRight w) u := by
      exact (hasFDerivAt_id u).add
        ((((radialBump2D_contDiff x₀ r).differentiable (by simp) u).hasFDerivAt).smul_const w)
    have hfd_eq : fderiv ℝ (bumpShift2D x₀ w r) u =
        ContinuousLinearMap.id ℝ (Euc 2) + (fderiv ℝ (radialBump2D x₀ r) u).smulRight w :=
      hfd.fderiv
    have hfd_inj : Function.Injective (fderiv ℝ (bumpShift2D x₀ w r) u) := by
      rw [hfd_eq, injective_iff_map_eq_zero]
      intro v hv
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply] at hv
      have hveq : v = -(fderiv ℝ (radialBump2D x₀ r) u v • w) := eq_neg_of_add_eq_zero_left hv
      have hle : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
        calc ‖v‖ = ‖-(fderiv ℝ (radialBump2D x₀ r) u v • w)‖ := congrArg norm hveq
          _ = ‖fderiv ℝ (radialBump2D x₀ r) u v • w‖ := norm_neg _
          _ = ‖fderiv ℝ (radialBump2D x₀ r) u v‖ * ‖w‖ := norm_smul _ _
          _ ≤ (‖fderiv ℝ (radialBump2D x₀ r) u‖ * ‖v‖) * ‖w‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm (fderiv ℝ (radialBump2D x₀ r) u) v) (norm_nonneg w)
          _ ≤ (B * ‖v‖) * ‖w‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB u) (norm_nonneg v)) (norm_nonneg w)
          _ = (B * ‖w‖) * ‖v‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hbw_le (norm_nonneg v)
      exact norm_eq_zero.mp (by linarith [norm_nonneg v])
    exact ⟨hfd_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hfd_inj⟩
  let e : Euc 2 ≃ Euc 2 := Equiv.ofBijective (bumpShift2D x₀ w r) ⟨hinj, hsurj⟩
  have he_symm_cd : ContDiff ℝ ∞ e.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let z := e.symm y
    have hz_eq : bumpShift2D x₀ w r z = y := e.apply_symm_apply y
    have hcd_z : ContDiffAt ℝ ∞ (bumpShift2D x₀ w r) z := (bumpShift2D_contDiff x₀ w r).contDiffAt
    let L : Euc 2 ≃L[ℝ] Euc 2 :=
      (LinearEquiv.ofBijective (fderiv ℝ (bumpShift2D x₀ w r) z).toLinearMap (hbij_fd z)).toContinuousLinearEquiv
    have hfd : HasFDerivAt (bumpShift2D x₀ w r) (L : Euc 2 →L[ℝ] Euc 2) z := by
      have hLeq : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ (bumpShift2D x₀ w r) z :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hcd_z.differentiableAt (by simp)).hasFDerivAt
    let ph := hcd_z.toOpenPartialHomeomorph (bumpShift2D x₀ w r) hfd (by simp)
    have hy_tgt : y ∈ ph.target := by
      rw [← hz_eq]; exact ph.map_source (hcd_z.mem_toOpenPartialHomeomorph_source hfd (by simp))
    have hcd_symm : ContDiffAt ℝ ∞ ph.symm y := by
      have hz_eq' : ph.symm y = z := by
        have hmem := hcd_z.mem_toOpenPartialHomeomorph_source hfd (by simp)
        have h1 : ph z = y := hz_eq
        rw [← h1, ph.left_inv hmem]
      exact ph.contDiffAt_symm hy_tgt (by rw [hz_eq']; exact hfd) (by rw [hz_eq']; exact hcd_z)
    have hev : e.symm =ᶠ[𝓝 y] ph.symm := by
      filter_upwards [ph.open_target.mem_nhds hy_tgt] with u hu
      have h1 : bumpShift2D x₀ w r (ph.symm u) = u := ph.right_inv hu
      exact e.injective ((e.apply_symm_apply u).trans h1.symm)
    exact hcd_symm.congr_of_eventuallyEq hev
  let Φ : Euc 2 ≃ₜ Euc 2 :=
    { toEquiv := e
      continuous_toFun := (bumpShift2D_contDiff x₀ w r).continuous
      continuous_invFun := he_symm_cd.continuous }
  refine ⟨Φ, fun _ => rfl, bumpShift2D_contDiff x₀ w r, he_symm_cd,
    bumpShift2D_at_center x₀ w hr, fun u hu => ?_⟩
  have h1 : Φ u = u := bumpShift2D_eq_self_outside x₀ w hr hu
  exact ⟨h1, by calc Φ.symm u = Φ.symm (Φ u) := by rw [h1]
    _ = u := Φ.symm_apply_apply u⟩

/-- Move a single point `a` to `b` along a straight segment inside an open set `U ⊆ Euc 2`
by a compactly supported `C^∞` diffeomorphism of `Euc 2` fixing `Uᶜ` pointwise! -/
lemma exists_euc2_diffeo_move_segment {U : Set (Euc 2)} (hU : IsOpen U)
    {a b : Euc 2} (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t • (b - a) ∈ U) :
    ∃ Φ : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm ∧
      Φ a = b ∧
      (∀ u, u ∉ U → Φ u = u ∧ Φ.symm u = u) := by
  let seg : Set (Euc 2) := (fun t : ℝ => a + t • (b - a)) '' Set.Icc (0 : ℝ) 1
  have hseg_cpt : IsCompact seg :=
    isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  have hseg_sub : seg ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hseg t ht
  -- Uniform radius `r > 0` around `seg` inside `U`.
  have hrad_ex : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ seg, Metric.closedBall x r ⊆ U := by
    have hpt : ∀ x : Euc 2, ∃ ρ : ℝ, 0 < ρ ∧ (x ∈ seg → Metric.ball x (2 * ρ) ⊆ U) := by
      intro x
      by_cases hx : x ∈ seg
      · obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hU x (hseg_sub hx)
        exact ⟨ρ / 2, half_pos hρ, fun _ => by simpa [mul_div_cancel₀] using hρ_sub⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
    choose ρ hρ_pos hρ_sub using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hseg_cpt.elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hρ_pos x)⟩)
    have ha_seg : a ∈ seg := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hs_ne : s.Nonempty := by
      rcases mem_iUnion₂.mp (hs_cov ha_seg) with ⟨c, hc, _⟩; exact ⟨c, hc⟩
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨c, hc⟩; exact ⟨c, hs_fin.mem_toFinset.mpr hc⟩
    let r := sFin.inf' hsFin_ne ρ / 2
    have hr_pos : 0 < r := half_pos ((Finset.lt_inf'_iff hsFin_ne).mpr fun c _ => hρ_pos c)
    refine ⟨r, hr_pos, fun x hx y hy => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨c, hcs, hxc⟩
    have hrc : r ≤ ρ c / 2 := div_le_div_of_nonneg_right
      (Finset.inf'_le ρ (hs_fin.mem_toFinset.mpr hcs)) (by norm_num)
    refine hρ_sub c (hs_sub hcs) ?_
    rw [Metric.mem_ball] at hxc ⊢
    have hyx : dist y x ≤ r := Metric.mem_closedBall.mp hy
    linarith [dist_triangle y x c]
  obtain ⟨r, hr_pos, hr_sub⟩ := hrad_ex
  -- Uniform step bound `η > 0` for `bumpShift2D x₀ w r` (translation-invariant in `x₀`!).
  obtain ⟨η, hη_pos, hstep0⟩ := exists_bumpShift2D_diffeo (0 : Euc 2) hr_pos
  -- Choose `N ≥ 1` with `‖b - a‖ / N ≤ η`.
  obtain ⟨N0, hN0⟩ := exists_nat_gt (‖b - a‖ / η)
  let N : ℕ := max N0 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_max_right _ _; exact_mod_cast (by omega : 0 < N)
  let stepW : Euc 2 := ((N : ℝ)⁻¹) • (b - a)
  have hstepW_le : ‖stepW‖ ≤ η := by
    dsimp only [stepW]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hN_pos, inv_mul_eq_div, div_le_iff₀ hN_pos]
    have hle : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N0 1
    have h1 := (div_lt_iff₀ hη_pos).mp (lt_of_lt_of_le hN0 hle)
    linarith
  have hstep_at : ∀ k : ℕ, k < N →
      ∃ Ψ : Euc 2 ≃ₜ Euc 2,
        ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ.symm ∧
        Ψ (a + ((k : ℝ) / (N : ℝ)) • (b - a)) = a + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • (b - a) ∧
        (∀ u, u ∉ U → Ψ u = u ∧ Ψ.symm u = u) := by
    intro k hk
    let xk : Euc 2 := a + ((k : ℝ) / (N : ℝ)) • (b - a)
    obtain ⟨Φ₀, _, hΦ₀_cd, hΦ₀_scd, hΦ₀_0, hΦ₀_out⟩ := hstep0 stepW hstepW_le
    let T : Euc 2 ≃ₜ Euc 2 := Homeomorph.addRight xk
    let Ψ : Euc 2 ≃ₜ Euc 2 := (T.symm.trans Φ₀).trans T
    have hT_cd : ContDiff ℝ ∞ T := contDiff_id.add contDiff_const
    have hTs_cd : ContDiff ℝ ∞ T.symm := contDiff_id.sub contDiff_const
    have hxk_seg : xk ∈ seg := ⟨(k : ℝ) / (N : ℝ),
      ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le, (div_le_one hN_pos).mpr (by exact_mod_cast hk.le)⟩, rfl⟩
    refine ⟨Ψ, hT_cd.comp (hΦ₀_cd.comp hTs_cd), hT_cd.comp (hΦ₀_scd.comp hTs_cd), ?_, fun u hu => ?_⟩
    · change Φ₀ (xk - xk) + xk = a + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • (b - a)
      rw [sub_self, hΦ₀_0, zero_add]
      dsimp only [xk, stepW]
      rw [Nat.cast_succ, add_div, add_smul, one_div]
      abel
    · have hdist : r < ‖u - xk‖ := by
        by_contra hle; push Not at hle
        exact hu (hr_sub xk hxk_seg (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle))
      have hge : 3 / 4 * r ≤ ‖(u - xk) - 0‖ := by rw [sub_zero]; linarith
      obtain ⟨h1, h2⟩ := hΦ₀_out (u - xk) hge
      constructor
      · change Φ₀ (u - xk) + xk = u; rw [h1, sub_add_cancel]
      · change Φ₀.symm (u - xk) + xk = u; rw [h2, sub_add_cancel]
  -- Compose the `N` single-step diffeomorphisms by induction on `m ≤ N`.
  have hind : ∀ m : ℕ, m ≤ N →
      ∃ Φ : Euc 2 ≃ₜ Euc 2,
        ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
        Φ a = a + ((m : ℝ) / (N : ℝ)) • (b - a) ∧
        (∀ u, u ∉ U → Φ u = u ∧ Φ.symm u = u) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Homeomorph.refl _, contDiff_id, contDiff_id, by simp, fun _ _ => ⟨rfl, rfl⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨Φ₁, h1cd, h1scd, h1a, h1out⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨Ψ, h2cd, h2scd, h2pt, h2out⟩ := hstep_at k hk
      refine ⟨Φ₁.trans Ψ, h2cd.comp h1cd, h1scd.comp h2scd, ?_, fun u hu => ?_⟩
      · change Ψ (Φ₁ a) = _; rw [h1a, h2pt]
      · exact ⟨by change Ψ (Φ₁ u) = u; rw [(h1out u hu).1, (h2out u hu).1],
               by change Φ₁.symm (Ψ.symm u) = u; rw [(h2out u hu).2, (h1out u hu).2]⟩
  obtain ⟨Φ, hcd, hscd, hΦa, hout⟩ := hind N le_rfl
  refine ⟨Φ, hcd, hscd, ?_, hout⟩
  rw [hΦa, div_self hN_pos.ne', one_smul, add_sub_cancel]

/-- Move a single point `a` to `b` inside `Metric.ball 0 R \ F` (for any finite set `F` avoiding
`a, b`) by a compactly supported `C^∞` diffeomorphism of `Euc 2` fixing `F` and
`(Metric.ball 0 R)ᶜ` pointwise! -/
lemma exists_euc2_diffeo_move_one_point {R : ℝ} (hR : 0 < R)
    {F : Set (Euc 2)} (hF : F.Finite)
    {a b : Euc 2} (ha : a ∈ Metric.ball (0 : Euc 2) R) (hb : b ∈ Metric.ball (0 : Euc 2) R)
    (haF : a ∉ F) (hbF : b ∉ F) :
    ∃ Φ : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm ∧
      Φ a = b ∧
      (∀ u ∈ F, Φ u = u ∧ Φ.symm u = u) ∧
      (∀ u, u ∉ Metric.ball (0 : Euc 2) R → Φ u = u ∧ Φ.symm u = u) := by
  -- Find an intermediate waypoint `m ∈ Metric.ball 0 R` so both segments `[a, m]` and `[m, b]` avoid `F`!
  -- Any point `m` on the circle `‖m‖ = r_m` avoids the finitely many lines through `{a, b}` and `F`!
  let BadLines : Set (Euc 2) :=
    ⋃ x ∈ ({a, b} : Set (Euc 2)), ⋃ q ∈ F, {u : Euc 2 | ∃ t : ℝ, u = x + t • (q - x)}
  have hex_mid : ∃ m : Euc 2, m ∈ Metric.ball (0 : Euc 2) R ∧ m ∉ BadLines := by
    -- Pick `s : ℝ` on the horizontal line `y = R/2`? Even easier: `m(s) = (s, (R/2) * s^2)` (parabola!)
    -- meets any affine line in at most 2 points!
    let r0 : ℝ := min (R / 4) (1 / 4)
    have hr0 : 0 < r0 := lt_min (by positivity) (by norm_num)
    let para : ℝ → Euc 2 := fun s => WithLp.toLp 2 ![s, s ^ 2]
    have hpara_in : ∀ s ∈ Set.Ioo (0 : ℝ) r0, para s ∈ Metric.ball (0 : Euc 2) R := fun s hs => by
      rw [mem_ball_zero_iff]
      have hs0 : 0 < s := hs.1
      have hs1 : s < R / 4 := lt_of_lt_of_le hs.2 (min_le_left _ _)
      have hs2 : s < 1 / 4 := lt_of_lt_of_le hs.2 (min_le_right _ _)
      have hsq : ‖para s‖ ^ 2 < R ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [para, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        have hs_sq1 : s ^ 2 ≤ 1 := by nlinarith
        have h4 : (s ^ 2) ^ 2 ≤ s ^ 2 := by
          rw [sq]; exact mul_le_of_le_one_right (sq_nonneg s) hs_sq1
        have hs_R : s ^ 2 < R ^ 2 / 16 := by nlinarith
        nlinarith
      nlinarith [norm_nonneg (para s)]
    have hline_fin : ∀ x q : Euc 2, x ≠ q →
        {s : ℝ | ∃ t : ℝ, para s = x + t • (q - x)}.Finite := by
      intro x q hxq
      let A : ℝ := q 0 - x 0
      let B : ℝ := q 1 - x 1
      have hAB : A ≠ 0 ∨ B ≠ 0 := by
        by_contra h; push Not at h
        exact hxq (by ext i; fin_cases i <;> [exact (sub_eq_zero.mp h.1).symm; exact (sub_eq_zero.mp h.2).symm])
      let P : Polynomial ℝ :=
        Polynomial.C (B * x 0 - A * x 1) + Polynomial.C (-B) * Polynomial.X + Polynomial.C A * Polynomial.X ^ 2
      have hP_ne : P ≠ 0 := by
        intro hP0
        rcases hAB with hA | hB
        · have hc := congrArg (fun p : Polynomial ℝ => p.coeff 2) hP0
          simp [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
          exact hA hc
        · have hc := congrArg (fun p : Polynomial ℝ => p.coeff 1) hP0
          simp [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
          exact hB hc
      refine (P.roots.toFinset.finite_toSet).subset fun s ⟨t, ht⟩ => ?_
      have h0 : s = x 0 + t * A := by
        have := congrArg (fun v : Euc 2 => v 0) ht; simpa [para, A] using this
      have h1 : s ^ 2 = x 1 + t * B := by
        have := congrArg (fun v : Euc 2 => v 1) ht; simpa [para, B] using this
      have heval : P.eval s = 0 := by
        simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_pow]
        rw [h1, h0]; ring
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr heval)
    have hbad_fin : (para ⁻¹' BadLines).Finite := by
      have hEq : para ⁻¹' BadLines =
          ⋃ x ∈ ({a, b} : Set (Euc 2)), ⋃ q ∈ F, {s : ℝ | ∃ t : ℝ, para s = x + t • (q - x)} := by
        ext s; simp [BadLines]
      rw [hEq]
      refine ((Set.finite_singleton b).insert a).biUnion fun x hx => hF.biUnion fun q hq => hline_fin x q ?_
      rintro rfl
      rcases hx with rfl | rfl
      · exact haF hq
      · exact hbF hq
    obtain ⟨s, hsIoo, hsNot⟩ := ((Set.Ioo_infinite hr0).sdiff hbad_fin).nonempty
    exact ⟨para s, hpara_in s hsIoo, hsNot⟩
  obtain ⟨m, hm_ball, hm_notBad⟩ := hex_mid
  have hseg_avoid : ∀ x : Euc 2, x ∈ ({a, b} : Set (Euc 2)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (m - x) ∉ F := by
    intro x hx t ht hmemF
    by_cases ht0 : t = 0
    · rw [ht0, zero_smul, add_zero] at hmemF
      rcases hx with rfl | rfl <;> [exact haF hmemF; exact hbF hmemF]
    · apply hm_notBad
      refine mem_iUnion₂.mpr ⟨x, hx, mem_iUnion₂.mpr ⟨x + t • (m - x), hmemF, t⁻¹, ?_⟩⟩
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0, one_smul, add_sub_cancel]
  let U : Set (Euc 2) := Metric.ball (0 : Euc 2) R \ F
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff hF.isClosed
  have hseg1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t • (m - a) ∈ U := fun t ht =>
    ⟨by
      have hconv := convex_ball (0 : Euc 2) R ha hm_ball (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have heq : (1 - t) • a + t • m = a + t • (m - a) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rwa [heq] at hconv,
     hseg_avoid a (Or.inl rfl) t ht⟩
  have hseg2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, m + t • (b - m) ∈ U := fun t ht =>
    ⟨by
      have hconv := convex_ball (0 : Euc 2) R hm_ball hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have heq : (1 - t) • m + t • b = m + t • (b - m) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rwa [heq] at hconv,
     by
      have heq : m + t • (b - m) = b + (1 - t) • (m - b) := by
        rw [sub_smul, one_smul, smul_sub, smul_sub]; abel
      rw [heq]
      exact hseg_avoid b (Or.inr rfl) (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  obtain ⟨Φ₁, h1cd, h1scd, h1m, h1out⟩ := exists_euc2_diffeo_move_segment hU_open hseg1
  obtain ⟨Φ₂, h2cd, h2scd, h2b, h2out⟩ := exists_euc2_diffeo_move_segment hU_open hseg2
  refine ⟨Φ₁.trans Φ₂, h2cd.comp h1cd, h1scd.comp h2scd,
    by change Φ₂ (Φ₁ a) = b; rw [h1m, h2b],
    fun u hu => ⟨by change Φ₂ (Φ₁ u) = u; rw [(h1out u (fun h => h.2 hu)).1, (h2out u (fun h => h.2 hu)).1],
                 by change Φ₁.symm (Φ₂.symm u) = u; rw [(h2out u (fun h => h.2 hu)).2, (h1out u (fun h => h.2 hu)).2]⟩,
    fun u hu => ⟨by change Φ₂ (Φ₁ u) = u; rw [(h1out u (fun h => hu h.1)).1, (h2out u (fun h => hu h.1)).1],
                 by change Φ₁.symm (Φ₂.symm u) = u; rw [(h2out u (fun h => hu h.1)).2, (h1out u (fun h => hu h.1)).2]⟩⟩

/-- **Multi-Point Compactly Supported 2D Diffeomorphism (`exists_euc2_diffeo_moving_finite_points`)**:
Given ANY radius `R > 0`, ANY finite fixed set `F ⊆ Euc 2`, and ANY two injective tuples
`p q : Fin N → Euc 2` inside `Metric.ball 0 R \ F`, constructs a global `C^∞` diffeomorphism
`Φ : Euc 2 ≃ₜ Euc 2` fixing `F` and `(Metric.ball 0 R)ᶜ` pointwise with `∀ k, Φ (p k) = q k`! -/
theorem exists_euc2_diffeo_moving_finite_points {R : ℝ} (hR : 0 < R)
    {F : Set (Euc 2)} (hF : F.Finite)
    {N : ℕ} (p q : Fin N → Euc 2)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
    (hp_ball : ∀ k, p k ∈ Metric.ball (0 : Euc 2) R)
    (hq_ball : ∀ k, q k ∈ Metric.ball (0 : Euc 2) R)
    (hp_F : ∀ k, p k ∉ F) (hq_F : ∀ k, q k ∉ F) :
    ∃ Φ : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm ∧
      (∀ k, Φ (p k) = q k) ∧
      (∀ u ∈ F, Φ u = u ∧ Φ.symm u = u) ∧
      (∀ u, u ∉ Metric.ball (0 : Euc 2) R → Φ u = u ∧ Φ.symm u = u) := by
  -- Helper: move `p` to `t` when `Disjoint (Set.range p) (Set.range t)`!
  have hmove_disj : ∀ (a b : Fin N → Euc 2),
      Function.Injective a → Function.Injective b →
      (∀ k, a k ∈ Metric.ball (0 : Euc 2) R) → (∀ k, b k ∈ Metric.ball (0 : Euc 2) R) →
      (∀ k, a k ∉ F) → (∀ k, b k ∉ F) →
      Disjoint (Set.range a) (Set.range b) →
      ∃ Φ : Euc 2 ≃ₜ Euc 2,
        ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
        (∀ k, Φ (a k) = b k) ∧
        (∀ u ∈ F, Φ u = u ∧ Φ.symm u = u) ∧
        (∀ u, u ∉ Metric.ball (0 : Euc 2) R → Φ u = u ∧ Φ.symm u = u) := by
    intro a b ha_inj hb_inj ha_B hb_B ha_F hb_F hab_disj
    have hind : ∀ m : ℕ, m ≤ N →
        ∃ Φ : Euc 2 ≃ₜ Euc 2,
          ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
          (∀ k : Fin N, k.1 < m → Φ (a k) = b k) ∧
          (∀ k : Fin N, m ≤ k.1 → Φ (a k) = a k) ∧
          (∀ u ∈ F, Φ u = u ∧ Φ.symm u = u) ∧
          (∀ u, u ∉ Metric.ball (0 : Euc 2) R → Φ u = u ∧ Φ.symm u = u) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨Homeomorph.refl _, contDiff_id, contDiff_id, fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
      | succ m ih =>
        intro hm
        obtain ⟨Φ₁, h1cd, h1scd, h1lt, h1ge, h1F, h1out⟩ := ih (Nat.le_of_succ_le hm)
        let k₀ : Fin N := ⟨m, hm⟩
        let F_step : Set (Euc 2) :=
          F ∪ (fun k : {k : Fin N // k.1 < m} => b k.1) '' Set.univ ∪
            (fun k : {k : Fin N // m < k.1} => a k.1) '' Set.univ
        have hFstep_fin : F_step.Finite :=
          (hF.union (Set.finite_univ.image _)).union (Set.finite_univ.image _)
        have hak₀_not : a k₀ ∉ F_step := by
          rintro ((h | ⟨⟨k, hk⟩, _, heq⟩) | ⟨⟨k, hk⟩, _, heq⟩)
          · exact ha_F k₀ h
          · exact Set.disjoint_left.mp hab_disj ⟨k₀, rfl⟩ ⟨k, heq⟩
          · have : k = k₀ := ha_inj heq; subst this; exact lt_irrefl m hk
        have hbk₀_not : b k₀ ∉ F_step := by
          rintro ((h | ⟨⟨k, hk⟩, _, heq⟩) | ⟨⟨k, hk⟩, _, heq⟩)
          · exact hb_F k₀ h
          · have : k = k₀ := hb_inj heq; subst this; exact lt_irrefl m hk
          · exact Set.disjoint_left.mp hab_disj ⟨k, heq⟩ ⟨k₀, rfl⟩
        obtain ⟨Ψ, h2cd, h2scd, h2ab, h2F, h2out⟩ :=
          exists_euc2_diffeo_move_one_point hR hFstep_fin (ha_B k₀) (hb_B k₀) hak₀_not hbk₀_not
        refine ⟨Φ₁.trans Ψ, h2cd.comp h1cd, h1scd.comp h2scd, ?_, ?_, ?_, ?_⟩
        · intro k hk
          change Ψ (Φ₁ (a k)) = b k
          by_cases hkm : k.1 < m
          · rw [h1lt k hkm]
            exact (h2F (b k) (Or.inl (Or.inr ⟨⟨k, hkm⟩, trivial, rfl⟩))).1
          · have hkeq : k = k₀ := Fin.ext (by dsimp only [k₀]; omega)
            rw [hkeq, h1ge k₀ le_rfl, h2ab]
        · intro k hk
          change Ψ (Φ₁ (a k)) = a k
          have hgt : m < k.1 := by omega
          rw [h1ge k (by omega)]
          exact (h2F (a k) (Or.inr ⟨⟨k, hgt⟩, trivial, rfl⟩)).1
        · intro u hu
          have h1 := h1F u hu
          have h2 := h2F u (Or.inl (Or.inl hu))
          exact ⟨by change Ψ (Φ₁ u) = u; rw [h1.1, h2.1],
                 by change Φ₁.symm (Ψ.symm u) = u; rw [h2.2, h1.2]⟩
        · intro u hu
          have h1 := h1out u hu
          have h2 := h2out u hu
          exact ⟨by change Ψ (Φ₁ u) = u; rw [h1.1, h2.1],
                 by change Φ₁.symm (Ψ.symm u) = u; rw [h2.2, h1.2]⟩
    obtain ⟨Φ, hcd, hscd, hlt, _, hF', hout⟩ := hind N le_rfl
    exact ⟨Φ, hcd, hscd, fun k => hlt k k.2, hF', hout⟩
  -- Pick `N` fresh auxiliary points `t : Fin N → ball 0 R` disjoint from `F ∪ range p ∪ range q`!
  let Avoid : Set (Euc 2) := F ∪ Set.range p ∪ Set.range q
  have hAvoid_fin : Avoid.Finite := (hF.union (Set.finite_range p)).union (Set.finite_range q)
  have haux : ∃ t : Fin N → Euc 2, Function.Injective t ∧
      (∀ k, t k ∈ Metric.ball (0 : Euc 2) R) ∧ (∀ k, t k ∉ Avoid) := by
    have hinf : (Metric.ball (0 : Euc 2) R \ Avoid).Infinite := by
      have hseg_inf : ((fun s : ℝ => WithLp.toLp 2 ![s, (0 : ℝ)]) '' Set.Ioo (0 : ℝ) R).Infinite :=
        (Set.Ioo_infinite hR).image fun s₁ _ s₂ _ h => by
          simpa using congrArg (fun v : Euc 2 => v 0) h
      have hsub : ((fun s : ℝ => WithLp.toLp 2 ![s, (0 : ℝ)]) '' Set.Ioo (0 : ℝ) R) ⊆ Metric.ball (0 : Euc 2) R := by
        rintro _ ⟨s, hs, rfl⟩
        rw [mem_ball_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![s, (0 : ℝ)] : Euc 2)‖ ^ 2 < R ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp; nlinarith [hs.1, hs.2]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![s, (0 : ℝ)] : Euc 2)]
      exact (hseg_inf.mono hsub).sdiff hAvoid_fin
    obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq N
    let eS := S.equivFinOfCardEq hS_card
    refine ⟨fun k => (eS.symm k).1, fun k₁ k₂ h => eS.symm.injective (Subtype.ext h),
      fun k => (hS_sub (eS.symm k).2).1, fun k => (hS_sub (eS.symm k).2).2⟩
  obtain ⟨t, ht_inj, ht_B, ht_av⟩ := haux
  obtain ⟨Φ₁, h1cd, h1scd, h1pt, h1F, h1out⟩ :=
    hmove_disj p t hp_inj ht_inj hp_ball ht_B hp_F (fun k h => ht_av k (Or.inl (Or.inl h)))
      (Set.disjoint_left.mpr fun _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ => ht_av k₂ (Or.inl (Or.inr ⟨k₁, hk₁.trans hk₂.symm⟩)))
  obtain ⟨Φ₂, h2cd, h2scd, h2tq, h2F, h2out⟩ :=
    hmove_disj t q ht_inj hq_inj ht_B hq_ball (fun k h => ht_av k (Or.inl (Or.inl h))) hq_F
      (Set.disjoint_left.mpr fun _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ => ht_av k₁ (Or.inr ⟨k₂, hk₂.trans hk₁.symm⟩))
  refine ⟨Φ₁.trans Φ₂, h2cd.comp h1cd, h1scd.comp h2scd,
    fun k => by change Φ₂ (Φ₁ (p k)) = q k; rw [h1pt k, h2tq k],
    fun u hu => ⟨by change Φ₂ (Φ₁ u) = u; rw [(h1F u hu).1, (h2F u hu).1],
                 by change Φ₁.symm (Φ₂.symm u) = u; rw [(h2F u hu).2, (h1F u hu).2]⟩,
    fun u hu => ⟨by change Φ₂ (Φ₁ u) = u; rw [(h1out u hu).1, (h2out u hu).1],
                 by change Φ₁.symm (Φ₂.symm u) = u; rw [(h2out u hu).2, (h1out u hu).2]⟩⟩

/-- **Pairwise Disjoint Smooth Embedded Arcs with Disjoint Collars in `OpenD2 \ Z`**:
Given `m : ℕ` pairs `(a k, b k)` of `2m` distinct points in `OpenD2 \ Z` (`Z` finite), produces
a global `C^∞` diffeomorphism `Ψ : Euc 2 ≃ₜ Euc 2` supported inside `OpenD2`, heights
`y_arc : Fin m → ℝ`, and a margin `δ > 0` such that:
- For every `k`, the horizontal rectangle `R_k := [-1/4 - δ, 1/4 + δ] × [y_arc k - δ, y_arc k + δ]`
  lies inside `Metric.ball 0 (3/4) ⊆ OpenD2`,
- The `R_k` are pairwise disjoint,
- `Ψ (-(1/4), y_arc k) = a k` and `Ψ (1/4, y_arc k) = b k`, AND
- `Ψ '' R_k` lies inside `OpenD2 \ Z`! -/
theorem exists_pairwiseDisjoint_arcs_in_openD2 {m : ℕ}
    (a b : Fin m → Euc 2) {Z : Set (Euc 2)} (hZ : Z.Finite)
    (ha_open : ∀ k, a k ∈ OpenD2) (hb_open : ∀ k, b k ∈ OpenD2)
    (ha_Z : ∀ k, a k ∉ Z) (hb_Z : ∀ k, b k ∉ Z)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ k₁ k₂, a k₁ ≠ b k₂) :
    ∃ (Ψ : Euc 2 ≃ₜ Euc 2) (y_arc : Fin m → ℝ) (δ : ℝ),
      0 < δ ∧
      ContDiff ℝ ∞ Ψ ∧
      ContDiff ℝ ∞ Ψ.symm ∧
      (∀ u, ‖u‖ ≥ 1 → Ψ u = u ∧ Ψ.symm u = u) ∧
      (∀ k, Ψ (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc k]) = a k) ∧
      (∀ k, Ψ (WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc k]) = b k) ∧
      (∀ k (u : Euc 2), |u 0| ≤ 1 / 4 + δ → |u 1 - y_arc k| ≤ δ →
        Ψ u ∈ OpenD2 ∧ Ψ u ∉ Z) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → 2 * δ < |y_arc k₁ - y_arc k₂|) := by
  let y_arc : Fin m → ℝ := fun k => -(1 / 4 : ℝ) + ((k.1 : ℝ) + 1) / (2 * ((m : ℝ) + 1))
  let δ : ℝ := 1 / (8 * ((m : ℝ) + 1))
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hy_bound : ∀ k : Fin m, |y_arc k| < 1 / 4 := fun k => by
    dsimp only [y_arc]
    rw [abs_lt]
    have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hk_lt : (k.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.2
    have hlo : 0 < ((k.1 : ℝ) + 1) / (2 * ((m : ℝ) + 1)) := by positivity
    have hhi : ((k.1 : ℝ) + 1) / (2 * ((m : ℝ) + 1)) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    constructor <;> linarith
  have hy_sep : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → 2 * δ < |y_arc k₁ - y_arc k₂| := by
    intro k₁ k₂ hne
    have hsub : y_arc k₁ - y_arc k₂ = ((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (2 * ((m : ℝ) + 1)) := by
      dsimp only [y_arc]; ring
    rw [hsub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1))]
    have hge1 : (1 : ℝ) ≤ |(k₁.1 : ℝ) - (k₂.1 : ℝ)| := by
      have hne' : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with h | h
      · have : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    dsimp only [δ]
    have hlt : 2 * (1 / (8 * ((m : ℝ) + 1))) < 1 / (2 * ((m : ℝ) + 1)) := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    exact lt_of_lt_of_le hlt (div_le_div_of_nonneg_right hge1 (by positivity))
  -- Enumerate `Z_in := Z ∩ OpenD2` as `zList : Fin nZ → Euc 2` and map them to `(0, z_y l)` with `z_y l ∈ (1/2, 3/4)`!
  let Z_in : Set (Euc 2) := Z ∩ OpenD2
  have hZin_fin : Z_in.Finite := hZ.subset Set.inter_subset_left
  let Z_fs := hZin_fin.toFinset
  let nZ := Z_fs.card
  let eZ : Fin nZ ≃ Z_fs := Z_fs.equivFin.symm
  let pAll : Fin (m + m + nZ) → Euc 2 := fun idx =>
    if h1 : idx.1 < m then WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc ⟨idx.1, h1⟩]
    else if h2 : idx.1 < m + m then WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc ⟨idx.1 - m, by omega⟩]
    else WithLp.toLp 2 ![(0 : ℝ), (1 / 2 : ℝ) + ((idx.1 - (m + m) : ℕ) + 1 : ℝ) / (4 * ((nZ : ℝ) + 1))]
  let qAll : Fin (m + m + nZ) → Euc 2 := fun idx =>
    if h1 : idx.1 < m then a ⟨idx.1, h1⟩
    else if h2 : idx.1 < m + m then b ⟨idx.1 - m, by omega⟩
    else (eZ ⟨idx.1 - (m + m), by omega⟩).1
  have hp_inj : Function.Injective pAll := by
    intro i j hEq
    have h0 := congrArg (fun v : Euc 2 => v 0) hEq
    have h1 := congrArg (fun v : Euc 2 => v 1) hEq
    dsimp only [pAll] at h0 h1
    by_cases hi1 : i.1 < m <;> by_cases hj1 : j.1 < m
    · simp only [dite_eq_left hi1, dite_eq_left hj1, WithLp.ofLp_toLp, Matrix.cons_val_one,
        Matrix.cons_val_zero] at h1
      have hfin : (⟨i.1, hi1⟩ : Fin m) = ⟨j.1, hj1⟩ := by
        by_contra hne; have := hy_sep _ _ hne; rw [h1, sub_self, abs_zero] at this; linarith
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hfin)
    · exfalso
      by_cases hj2 : j.1 < m + m
      · simp only [dite_eq_left hi1, dite_eq_right hj1, dite_eq_left hj2, WithLp.ofLp_toLp,
          Matrix.cons_val_zero] at h0; norm_num at h0
      · simp only [dite_eq_left hi1, dite_eq_right hj1, dite_eq_right hj2, WithLp.ofLp_toLp,
          Matrix.cons_val_zero] at h0; norm_num at h0
    · exfalso
      by_cases hi2 : i.1 < m + m
      · simp only [dite_eq_right hi1, dite_eq_left hi2, dite_eq_left hj1, WithLp.ofLp_toLp,
          Matrix.cons_val_zero] at h0; norm_num at h0
      · simp only [dite_eq_right hi1, dite_eq_right hi2, dite_eq_left hj1, WithLp.ofLp_toLp,
          Matrix.cons_val_zero] at h0; norm_num at h0
    · by_cases hi2 : i.1 < m + m <;> by_cases hj2 : j.1 < m + m
      · simp only [dite_eq_right hi1, dite_eq_left hi2, dite_eq_right hj1, dite_eq_left hj2,
          WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        have hfin : (⟨i.1 - m, by omega⟩ : Fin m) = ⟨j.1 - m, by omega⟩ := by
          by_contra hne; have := hy_sep _ _ hne; rw [h1, sub_self, abs_zero] at this; linarith
        exact Fin.ext (by have := congrArg (Fin.val : Fin m → ℕ) hfin; dsimp only at this; omega)
      · exfalso
        simp only [dite_eq_right hi1, dite_eq_left hi2, dite_eq_right hj1, dite_eq_right hj2,
          WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0; norm_num at h0
      · exfalso
        simp only [dite_eq_right hi1, dite_eq_right hi2, dite_eq_right hj1, dite_eq_left hj2,
          WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0; norm_num at h0
      · simp only [dite_eq_right hi1, dite_eq_right hi2, dite_eq_right hj1, dite_eq_right hj2,
          WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        have hden : (4 * ((nZ : ℝ) + 1)) ≠ 0 := by positivity
        have h2 : ((i.1 - (m + m) : ℕ) : ℝ) = ((j.1 - (m + m) : ℕ) : ℝ) := by
          have h3 := add_left_cancel h1
          have h4 := (div_left_inj' hden).mp h3
          linarith
        have h5 : i.1 - (m + m) = j.1 - (m + m) := Nat.cast_injective h2
        exact Fin.ext (by omega)
  have hq_inj : Function.Injective qAll := by
    intro i j hEq
    dsimp only [qAll] at hEq
    by_cases hi1 : i.1 < m <;> by_cases hj1 : j.1 < m
    · simp only [dite_eq_left hi1, dite_eq_left hj1] at hEq
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (ha_inj hEq))
    · by_cases hj2 : j.1 < m + m
      · simp only [dite_eq_left hi1, dite_eq_right hj1, dite_eq_left hj2] at hEq
        exact False.elim (hab_disj _ _ hEq)
      · simp only [dite_eq_left hi1, dite_eq_right hj1, dite_eq_right hj2] at hEq
        exact False.elim (ha_Z _ ((hZin_fin.mem_toFinset.mp (eZ _).2).1 |> fun hz => hEq.symm ▸ hz))
    · by_cases hi2 : i.1 < m + m
      · simp only [dite_eq_right hi1, dite_eq_left hi2, dite_eq_left hj1] at hEq
        exact False.elim (hab_disj _ _ hEq.symm)
      · simp only [dite_eq_right hi1, dite_eq_right hi2, dite_eq_left hj1] at hEq
        exact False.elim (ha_Z _ ((hZin_fin.mem_toFinset.mp (eZ _).2).1 |> fun hz => hEq ▸ hz))
    · by_cases hi2 : i.1 < m + m <;> by_cases hj2 : j.1 < m + m
      · simp only [dite_eq_right hi1, dite_eq_left hi2, dite_eq_right hj1, dite_eq_left hj2] at hEq
        exact Fin.ext (by have := congrArg Fin.val (hb_inj hEq); dsimp only at this; omega)
      · simp only [dite_eq_right hi1, dite_eq_left hi2, dite_eq_right hj1, dite_eq_right hj2] at hEq
        exact False.elim (hb_Z _ ((hZin_fin.mem_toFinset.mp (eZ _).2).1 |> fun hz => hEq.symm ▸ hz))
      · simp only [dite_eq_right hi1, dite_eq_right hi2, dite_eq_right hj1, dite_eq_left hj2] at hEq
        exact False.elim (hb_Z _ ((hZin_fin.mem_toFinset.mp (eZ _).2).1 |> fun hz => hEq ▸ hz))
      · simp only [dite_eq_right hi1, dite_eq_right hi2, dite_eq_right hj1, dite_eq_right hj2] at hEq
        have := congrArg Fin.val (eZ.injective (Subtype.ext hEq)); dsimp only at this
        exact Fin.ext (by omega)
  have hp_ball : ∀ idx, pAll idx ∈ Metric.ball (0 : Euc 2) 1 := by
    intro idx; dsimp only [pAll]; rw [mem_ball_zero_iff]
    split_ifs with h1 h2
    · have hsq : ‖(WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc ⟨idx.1, h1⟩] : Euc 2)‖ ^ 2 < 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have hy := hy_bound ⟨idx.1, h1⟩; rw [abs_lt] at hy; nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc ⟨idx.1, h1⟩] : Euc 2)]
    · have hsq : ‖(WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc ⟨idx.1 - m, by omega⟩] : Euc 2)‖ ^ 2 < 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have hy := hy_bound ⟨idx.1 - m, by omega⟩; rw [abs_lt] at hy; nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc ⟨idx.1 - m, by omega⟩] : Euc 2)]
    · have hlt : ((idx.1 - (m + m) : ℕ) + 1 : ℝ) / (4 * ((nZ : ℝ) + 1)) < 1 / 4 := by
        rw [div_lt_iff₀ (by positivity)]
        have : ((idx.1 - (m + m) : ℕ) : ℝ) + 1 ≤ (nZ : ℝ) := by
          exact_mod_cast (show idx.1 - (m + m) + 1 ≤ nZ by omega)
        linarith
      have hnn : 0 < ((idx.1 - (m + m) : ℕ) + 1 : ℝ) / (4 * ((nZ : ℝ) + 1)) := by positivity
      have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), (1 / 2 : ℝ) + ((idx.1 - (m + m) : ℕ) + 1 : ℝ) / (4 * ((nZ : ℝ) + 1))] : Euc 2)‖ ^ 2 < 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), (1 / 2 : ℝ) + ((idx.1 - (m + m) : ℕ) + 1 : ℝ) / (4 * ((nZ : ℝ) + 1))] : Euc 2)]
  have hq_ball : ∀ idx, qAll idx ∈ Metric.ball (0 : Euc 2) 1 := by
    intro idx; dsimp only [qAll]
    split_ifs with h1 h2
    · exact ha_open _
    · exact hb_open _
    · exact (hZin_fin.mem_toFinset.mp (eZ _).2).2
  obtain ⟨Ψ, hΨ_cd, hΨ_scd, hΨ_pq, _, hΨ_out⟩ :=
    exists_euc2_diffeo_moving_finite_points zero_lt_one Set.finite_empty pAll qAll
      hp_inj hq_inj hp_ball hq_ball (fun _ h => h) (fun _ h => h)
  refine ⟨Ψ, y_arc, δ, hδ_pos, hΨ_cd, hΨ_scd,
    fun u hu => hΨ_out u (by rw [mem_ball_zero_iff]; linarith),
    fun k => by
      have h := hΨ_pq ⟨k.1, by omega⟩
      dsimp only [pAll, qAll] at h; rw [dite_eq_left k.2, dite_eq_left k.2] at h; exact h,
    fun k => by
      have hk := k.2
      have h := hΨ_pq ⟨m + k.1, by omega⟩
      have h1 : ¬ (m + k.1 < m) := by omega
      have h2 : m + k.1 < m + m := by omega
      dsimp only [pAll, qAll] at h; rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h1, dite_eq_left h2] at h
      have hidx : (⟨m + k.1 - m, by omega⟩ : Fin m) = k := Fin.ext (show m + k.1 - m = k.1 by omega)
      simpa [hidx] using h,
    ?_, hy_sep⟩
  intro k u hu0 hu1
  have hδ_le8 : δ ≤ 1 / 8 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hy_lt : |y_arc k| < 1 / 4 := hy_bound k
  have hu1_lt : |u 1| < 3 / 8 := by
    have htri := abs_add_le (u 1 - y_arc k) (y_arc k)
    rw [sub_add_cancel] at htri; linarith
  have hu_open : u ∈ OpenD2 := by
    rw [OpenD2, mem_ball_zero_iff]
    have hsq : ‖u‖ ^ 2 < 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      have h0' : u 0 ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      have h1' : u 1 ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu1_lt.le 2
      nlinarith
    nlinarith [norm_nonneg u]
  have hΨu_open : Ψ u ∈ OpenD2 := by
    by_contra hnot
    have hfix := (hΨ_out (Ψ u) hnot).2
    rw [Ψ.symm_apply_apply] at hfix
    exact hnot (hfix ▸ hu_open)
  refine ⟨hΨu_open, fun hz => ?_⟩
  have hz_in : Ψ u ∈ Z_in := ⟨hz, hΨu_open⟩
  let l : Fin nZ := eZ.symm ⟨Ψ u, hZin_fin.mem_toFinset.mpr hz_in⟩
  have hq_eq : qAll ⟨m + m + l.1, by omega⟩ = Ψ u := by
    have hl := l.2
    dsimp only [qAll]
    have h1 : ¬ (m + m + l.1 < m) := by omega
    have h2 : ¬ (m + m + l.1 < m + m) := by omega
    rw [dite_eq_right h1, dite_eq_right h2]
    have hidx : (⟨m + m + l.1 - (m + m), by omega⟩ : Fin nZ) = l :=
      Fin.ext (show m + m + l.1 - (m + m) = l.1 by omega)
    rw [hidx]
    change (eZ (eZ.symm ⟨Ψ u, _⟩)).1 = Ψ u
    rw [Equiv.apply_symm_apply]
  have hu_eq : u = pAll ⟨m + m + l.1, by omega⟩ :=
    Ψ.injective (hq_eq.symm.trans (hΨ_pq ⟨m + m + l.1, by omega⟩).symm)
  have hu1_ge : 1 / 2 ≤ u 1 := by
    rw [hu_eq]; dsimp only [pAll]
    have h1 : ¬ (m + m + l.1 < m) := by omega
    have h2 : ¬ (m + m + l.1 < m + m) := by omega
    rw [dite_eq_right h1, dite_eq_right h2]
    have hsub : m + m + l.1 - (m + m) = l.1 := by omega
    change (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) + (((m + m + l.1 - (m + m) : ℕ) : ℝ) + 1) / (4 * ((nZ : ℝ) + 1))
    rw [hsub]
    have hpos : (0 : ℝ) < ((l.1 : ℝ) + 1) / (4 * ((nZ : ℝ) + 1)) :=
      div_pos (by linarith [Nat.cast_nonneg (α := ℝ) l.1]) (by linarith [Nat.cast_nonneg (α := ℝ) nZ])
    linarith
  have := (abs_lt.mp hu1_lt).2
  linarith

end PointMovingDiffeo2D

/-! ## Part 3.2 — Explicit Closed-Form `Δω = ±1` Smooth 4D Boundary Twist (Zero Integrals!) -/

section ExplicitBoundaryTwist4D

/-- Smooth angle function `θ_±(x) = sgn * 2π * smoothTransition(2x + 1/2)` ramping from `0` (on `x ≤ -1/4`)
to `±2π` (on `x ≥ 1/4`). -/
def bdyTwistAngle (sgn : ℝ) (x : ℝ) : ℝ :=
  sgn * (2 * Real.pi) * Real.smoothTransition (2 * x + 1 / 2)

lemma bdyTwistAngle_contDiff (sgn : ℝ) : ContDiff ℝ ∞ (bdyTwistAngle sgn) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const))

lemma bdyTwistAngle_zero_of_le (sgn : ℝ) {x : ℝ} (hx : x ≤ -(1 / 4 : ℝ)) :
    bdyTwistAngle sgn x = 0 := by
  unfold bdyTwistAngle
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma bdyTwistAngle_end_of_ge (sgn : ℝ) {x : ℝ} (hx : (1 / 4 : ℝ) ≤ x) :
    bdyTwistAngle sgn x = sgn * (2 * Real.pi) := by
  unfold bdyTwistAngle
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma cos_bdyTwistAngle_eq_one_outside {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {x : ℝ}
    (hx : (1 / 4 : ℝ) ≤ |x|) : Real.cos (bdyTwistAngle sgn x) = 1 := by
  rcases le_abs.mp hx with h | h
  · rw [bdyTwistAngle_end_of_ge sgn h]
    rcases hsgn with rfl | rfl <;> simp [Real.cos_two_pi]
  · rw [bdyTwistAngle_zero_of_le sgn (by linarith), Real.cos_zero]

lemma sin_bdyTwistAngle_eq_zero_outside {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {x : ℝ}
    (hx : (1 / 4 : ℝ) ≤ |x|) : Real.sin (bdyTwistAngle sgn x) = 0 := by
  rcases le_abs.mp hx with h | h
  · rw [bdyTwistAngle_end_of_ge sgn h]
    rcases hsgn with rfl | rfl <;> simp [Real.sin_two_pi]
  · rw [bdyTwistAngle_zero_of_le sgn (by linarith), Real.sin_zero]

/-- Smooth ramp `b(y) = smoothTransition(y - 1/2)`: `= 0` on `y ≤ 1/2`, `= 1` on `y ≥ 3/2`. -/
def bdyTwistB (y : ℝ) : ℝ := Real.smoothTransition (y - 1 / 2)

/-- Smooth bump `h(y) = smoothTransition((y - 1/4) / (3/2)) * (1 - smoothTransition((y - 2) / 32))`:
`= 0` on `y ≤ 1/4` and `y ≥ 34`, strictly increasing on `(1/4, 7/4) ⊇ [1/2, 3/2]`, gently decreasing on `[2, 34]`. -/
def bdyTwistH (y : ℝ) : ℝ :=
  Real.smoothTransition ((y - 1 / 4) / (3 / 2)) * (1 - Real.smoothTransition ((y - 2) / 32))

lemma bdyTwistB_contDiff : ContDiff ℝ ∞ bdyTwistB :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma bdyTwistH_contDiff : ContDiff ℝ ∞ bdyTwistH :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

/-- Uniform upper bound `|deriv Real.smoothTransition t| ≤ 5` for ALL `t : ℝ`. -/
lemma abs_deriv_smoothTransition_le_five (t : ℝ) : |deriv Real.smoothTransition t| ≤ 5 := by
  by_cases h0 : t ≤ 0
  · by_cases hlt : t < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs; exact Real.smoothTransition.zero_of_nonpos hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; norm_num
    · have ht0 : t = 0 := le_antisymm h0 (not_lt.mp hlt); subst ht0
      have hhd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition 0) 0 :=
        ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) 0).hasDerivAt
      have hleft : HasDerivWithinAt Real.smoothTransition 0 (Set.Iic 0) 0 :=
        (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr
          (fun s hs => Real.smoothTransition.zero_of_nonpos hs) (Real.smoothTransition.zero_of_nonpos le_rfl)
      have h0' : deriv Real.smoothTransition 0 = 0 :=
        (hhd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
          (hleft.derivWithin (uniqueDiffWithinAt_Iic 0))
      rw [h0', abs_zero]; norm_num
  · by_cases h1 : 1 ≤ t
    · by_cases hgt : 1 < t
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with s hs; exact Real.smoothTransition.one_of_one_le hs.le
        rw [hev.deriv_eq, deriv_const, abs_zero]; norm_num
      · have ht1 : t = 1 := le_antisymm (not_lt.mp hgt) h1; subst ht1
        have hhd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition 1) 1 :=
          ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) 1).hasDerivAt
        have hright : HasDerivWithinAt Real.smoothTransition 0 (Set.Ici 1) 1 :=
          (hasDerivWithinAt_const 1 (Set.Ici 1) (1 : ℝ)).congr
            (fun s hs => Real.smoothTransition.one_of_one_le hs) (Real.smoothTransition.one_of_one_le le_rfl)
        have h1' : deriv Real.smoothTransition 1 = 0 :=
          (hhd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 1)).symm.trans
            (hright.derivWithin (uniqueDiffWithinAt_Ici 1))
        rw [h1', abs_zero]; norm_num
    · push Not at h0 h1
      have h1t : 0 < 1 - t := sub_pos.mpr h1
      have hda_pos : ∀ {x : ℝ}, 0 < x → HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x := fun {x} hx => by
        have hev : expNegInvGlue =ᶠ[𝓝 x] fun s => Real.exp (-s⁻¹) := by
          filter_upwards [Ioi_mem_nhds hx] with s hs
          unfold expNegInvGlue; exact ite_eq_right (not_le.mpr hs)
        have h1' : HasDerivAt (fun s : ℝ => -s⁻¹) (x⁻¹ ^ 2) x := by
          have hi := (hasDerivAt_inv hx.ne').fun_neg
          convert hi using 1; rw [neg_neg, inv_pow]
        exact (h1'.exp).congr_of_eventuallyEq hev
      have hA := hda_pos h0
      have hB0 := hda_pos h1t
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        rw [zero_sub] at h; exact h
      have hB : HasDerivAt (fun s : ℝ => expNegInvGlue (1 - s))
          (Real.exp (-(1 - t)⁻¹) * (1 - t)⁻¹ ^ 2 * (-1)) t := hB0.comp t hsub
      have hden_pos : 0 < expNegInvGlue t + expNegInvGlue (1 - t) :=
        add_pos (expNegInvGlue.pos_of_pos h0) (expNegInvGlue.pos_of_pos h1t)
      have hq : HasDerivAt Real.smoothTransition
          ((Real.exp (-t⁻¹) * t⁻¹ ^ 2 * (expNegInvGlue t + expNegInvGlue (1 - t)) -
            expNegInvGlue t * (Real.exp (-t⁻¹) * t⁻¹ ^ 2 +
              Real.exp (-(1 - t)⁻¹) * (1 - t)⁻¹ ^ 2 * (-1))) /
            (expNegInvGlue t + expNegInvGlue (1 - t)) ^ 2) t :=
        hA.div (hA.add hB) hden_pos.ne'
      have hAeq : expNegInvGlue t = Real.exp (-t⁻¹) := by
        unfold expNegInvGlue; exact ite_eq_right (not_le.mpr h0)
      have hBeq : expNegInvGlue (1 - t) = Real.exp (-(1 - t)⁻¹) := by
        unfold expNegInvGlue; exact ite_eq_right (not_le.mpr h1t)
      have hd_eq : deriv Real.smoothTransition t =
          (Real.exp (-t⁻¹) * Real.exp (-(1 - t)⁻¹) * (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2)) /
            (Real.exp (-t⁻¹) + Real.exp (-(1 - t)⁻¹)) ^ 2 := by
        rw [hq.deriv, hAeq, hBeq]; ring
      rw [hd_eq, abs_of_pos (by positivity)]
      have hmagic : ∀ u : ℝ, 0 < u → u ^ 2 * Real.exp (-u) ≤ 4 * Real.exp (-2) := fun u hu => by
        have h1' : u / 2 ≤ Real.exp (u / 2 - 1) := by linarith [Real.add_one_le_exp (u / 2 - 1)]
        have h2' : (u / 2) ^ 2 ≤ Real.exp (u / 2 - 1) ^ 2 := pow_le_pow_left₀ (by positivity) h1' 2
        have h3' : Real.exp (u / 2 - 1) ^ 2 = Real.exp (u - 2) := by rw [sq, ← Real.exp_add]; congr 1; ring
        rw [h3'] at h2'
        have h4' : u ^ 2 ≤ 4 * Real.exp (u - 2) := by linarith
        calc u ^ 2 * Real.exp (-u) ≤ (4 * Real.exp (u - 2)) * Real.exp (-u) :=
              mul_le_mul_of_nonneg_right h4' (Real.exp_pos _).le
          _ = 4 * Real.exp (-2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hhalf : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
          (Real.exp (-s⁻¹) * Real.exp (-(1 - s)⁻¹) * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2)) /
            (Real.exp (-s⁻¹) + Real.exp (-(1 - s)⁻¹)) ^ 2 ≤ 5 := fun s hs0 hs_le => by
        set a := Real.exp (-s⁻¹)
        set b := Real.exp (-(1 - s)⁻¹)
        have ha' : 0 < a := Real.exp_pos _
        have hb' : 0 < b := Real.exp_pos _
        have h1ms : 1 / 2 ≤ 1 - s := by linarith
        have hv_le : (1 - s)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have hv2_le : (1 - s)⁻¹ ^ 2 ≤ 4 := by nlinarith [inv_pos.mpr (by linarith : 0 < 1 - s)]
        have hb_ge : Real.exp (-2) ≤ b := Real.exp_le_exp.mpr (by linarith)
        have hu_bd : a * s⁻¹ ^ 2 ≤ 4 * Real.exp (-2) := by rw [mul_comm]; exact hmagic s⁻¹ (inv_pos.mpr hs0)
        have h1t : a * b * s⁻¹ ^ 2 ≤ 4 * b ^ 2 := by
          calc a * b * s⁻¹ ^ 2 = (a * s⁻¹ ^ 2) * b := by ring
            _ ≤ (4 * Real.exp (-2)) * b := mul_le_mul_of_nonneg_right hu_bd hb'.le
            _ ≤ (4 * b) * b := mul_le_mul_of_nonneg_right (by linarith) hb'.le
            _ = 4 * b ^ 2 := by ring
        have h2t : a * b * (1 - s)⁻¹ ^ 2 ≤ (a + b) ^ 2 := by
          have hab : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
          calc a * b * (1 - s)⁻¹ ^ 2 ≤ a * b * 4 := mul_le_mul_of_nonneg_left hv2_le (by positivity)
            _ = 4 * (a * b) := by ring
            _ ≤ (a + b) ^ 2 := hab
        have hb2_le : b ^ 2 ≤ (a + b) ^ 2 := by nlinarith
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      rcases le_total t (1 / 2) with hle | hge
      · exact hhalf t h0 hle
      · have hsym := hhalf (1 - t) (sub_pos.mpr h1) (by linarith)
        have h11 : 1 - (1 - t) = t := by ring
        rw [h11] at hsym
        convert hsym using 1
        ring

/-- Explicit closed-form `C^∞` 3D curve family `P_±(x, y) ∈ ℝ³` for the `Δω = ±1` boundary twist:
- `P_±(x, 0) = 0`,
- `P_±(x, y) = (0, y, 0)` for `|x| ≥ 1/4` OR `y ≥ 34`,
- `∂_y P_±(x, 0) = (0, cos θ_±(x), sin θ_±(x))` (1 full `±2π` rotation on `x ∈ [-1/4, 1/4]`),
- `∂_y P_±(x, y) ≠ 0` AND `(∂_y P_±(x, y))₀ / ‖∂_y P_±(x, y)‖ ≥ -1/2 > -1` for ALL `x ∈ ℝ, y ≥ 0`! -/
def bdyTwistP (sgn : ℝ) (x y : ℝ) : Euc 3 :=
  WithLp.toLp 2 ![
    bdyTwistH y * (1 - Real.cos (bdyTwistAngle sgn x)),
    y * (bdyTwistB y + (1 - bdyTwistB y) * Real.cos (bdyTwistAngle sgn x)),
    y * (1 - bdyTwistB y) * Real.sin (bdyTwistAngle sgn x)
  ]

/-- Explicit closed-form `y`-derivative `∂_y P_±(x, y) ∈ ℝ³` (zero `deriv` opacity!). -/
def bdyTwistVel (sgn : ℝ) (x y : ℝ) : Euc 3 :=
  let c := Real.cos (bdyTwistAngle sgn x)
  let s := Real.sin (bdyTwistAngle sgn x)
  let b := bdyTwistB y
  let db := deriv Real.smoothTransition (y - 1 / 2)
  let dh := (2 / 3 : ℝ) * deriv Real.smoothTransition ((y - 1 / 4) / (3 / 2)) *
      (1 - Real.smoothTransition ((y - 2) / 32)) -
      Real.smoothTransition ((y - 1 / 4) / (3 / 2)) * ((1 / 32 : ℝ) * deriv Real.smoothTransition ((y - 2) / 32))
  WithLp.toLp 2 ![
    dh * (1 - c),
    (b + (1 - b) * c) + y * (db * (1 - c)),
    ((1 - b) - y * db) * s
  ]

lemma bdyTwistP_contDiff (sgn : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => bdyTwistP sgn p.1 p.2) := by
  have hpi : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fun i : Fin 3 =>
      (![bdyTwistH p.2 * (1 - Real.cos (bdyTwistAngle sgn p.1)),
        p.2 * (bdyTwistB p.2 + (1 - bdyTwistB p.2) * Real.cos (bdyTwistAngle sgn p.1)),
        p.2 * (1 - bdyTwistB p.2) * Real.sin (bdyTwistAngle sgn p.1)] : Fin 3 → ℝ) i) := by
    refine contDiff_pi.mpr fun i => ?_
    have hθ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => bdyTwistAngle sgn p.1) :=
      (bdyTwistAngle_contDiff sgn).comp contDiff_fst
    have hb : ContDiff ℝ ∞ (fun p : ℝ × ℝ => bdyTwistB p.2) := bdyTwistB_contDiff.comp contDiff_snd
    have hh : ContDiff ℝ ∞ (fun p : ℝ × ℝ => bdyTwistH p.2) := bdyTwistH_contDiff.comp contDiff_snd
    fin_cases i
    · exact hh.mul (contDiff_const.sub (Real.contDiff_cos.comp hθ))
    · exact contDiff_snd.mul (hb.add ((contDiff_const.sub hb).mul (Real.contDiff_cos.comp hθ)))
    · exact (contDiff_snd.mul (contDiff_const.sub hb)).mul (Real.contDiff_sin.comp hθ)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi

lemma bdyTwistVel_contDiff (sgn : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => bdyTwistVel sgn p.1 p.2) := by
  have hd_st : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    contDiffOn_univ.mp ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hpi : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fun i : Fin 3 =>
      let c := Real.cos (bdyTwistAngle sgn p.1)
      let s := Real.sin (bdyTwistAngle sgn p.1)
      let b := bdyTwistB p.2
      let db := deriv Real.smoothTransition (p.2 - 1 / 2)
      let dh := (2 / 3 : ℝ) * deriv Real.smoothTransition ((p.2 - 1 / 4) / (3 / 2)) *
          (1 - Real.smoothTransition ((p.2 - 2) / 32)) -
          Real.smoothTransition ((p.2 - 1 / 4) / (3 / 2)) * ((1 / 32 : ℝ) * deriv Real.smoothTransition ((p.2 - 2) / 32))
      (![dh * (1 - c), (b + (1 - b) * c) + p.2 * (db * (1 - c)), ((1 - b) - p.2 * db) * s] : Fin 3 → ℝ) i) := by
    refine contDiff_pi.mpr fun i => ?_
    have hθ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => bdyTwistAngle sgn p.1) :=
      (bdyTwistAngle_contDiff sgn).comp contDiff_fst
    have hc := Real.contDiff_cos.comp hθ
    have hs := Real.contDiff_sin.comp hθ
    have hb : ContDiff ℝ ∞ (fun p : ℝ × ℝ => bdyTwistB p.2) := bdyTwistB_contDiff.comp contDiff_snd
    have hdb : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv Real.smoothTransition (p.2 - 1 / 2)) :=
      hd_st.comp (contDiff_snd.sub contDiff_const)
    have hs1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.smoothTransition ((p.2 - 1 / 4) / (3 / 2))) :=
      Real.smoothTransition.contDiff.comp ((contDiff_snd.sub contDiff_const).div_const _)
    have hs2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.smoothTransition ((p.2 - 2) / 32)) :=
      Real.smoothTransition.contDiff.comp ((contDiff_snd.sub contDiff_const).div_const _)
    have hds1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv Real.smoothTransition ((p.2 - 1 / 4) / (3 / 2))) :=
      hd_st.comp ((contDiff_snd.sub contDiff_const).div_const _)
    have hds2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv Real.smoothTransition ((p.2 - 2) / 32)) :=
      hd_st.comp ((contDiff_snd.sub contDiff_const).div_const _)
    have hdh : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
        (2 / 3 : ℝ) * deriv Real.smoothTransition ((p.2 - 1 / 4) / (3 / 2)) *
          (1 - Real.smoothTransition ((p.2 - 2) / 32)) -
          Real.smoothTransition ((p.2 - 1 / 4) / (3 / 2)) *
            ((1 / 32 : ℝ) * deriv Real.smoothTransition ((p.2 - 2) / 32))) :=
      ((contDiff_const.mul hds1).mul (contDiff_const.sub hs2)).sub
        (hs1.mul (contDiff_const.mul hds2))
    fin_cases i
    · exact hdh.mul (contDiff_const.sub hc)
    · exact (hb.add ((contDiff_const.sub hb).mul hc)).add (contDiff_snd.mul (hdb.mul (contDiff_const.sub hc)))
    · exact ((contDiff_const.sub hb).sub (contDiff_snd.mul hdb)).mul hs
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi

lemma hasDerivAt_bdyTwistP_y (sgn x y : ℝ) :
    HasDerivAt (fun t => bdyTwistP sgn x t) (bdyTwistVel sgn x y) y := by
  have hd_st : ∀ u : ℝ, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition u) u := fun u =>
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) u).hasDerivAt
  have hdb : HasDerivAt bdyTwistB (deriv Real.smoothTransition (y - 1 / 2)) y := by
    have h1 := (hd_st (y - 1 / 2)).comp y ((hasDerivAt_id y).sub_const (1 / 2 : ℝ))
    convert h1 using 1
    · funext t; rfl
    · ring
  have hdh : HasDerivAt bdyTwistH
      ((2 / 3 : ℝ) * deriv Real.smoothTransition ((y - 1 / 4) / (3 / 2)) *
        (1 - Real.smoothTransition ((y - 2) / 32)) -
        Real.smoothTransition ((y - 1 / 4) / (3 / 2)) * ((1 / 32 : ℝ) * deriv Real.smoothTransition ((y - 2) / 32))) y := by
    have ha : HasDerivAt (fun t => Real.smoothTransition ((t - 1 / 4) / (3 / 2)))
        ((2 / 3 : ℝ) * deriv Real.smoothTransition ((y - 1 / 4) / (3 / 2))) y := by
      have h1 := (hd_st ((y - 1 / 4) / (3 / 2))).comp y (((hasDerivAt_id y).sub_const (1 / 4 : ℝ)).div_const (3 / 2 : ℝ))
      convert h1 using 1
      · funext t; rfl
      · ring
    have hb : HasDerivAt (fun t => 1 - Real.smoothTransition ((t - 2) / 32))
        (-((1 / 32 : ℝ) * deriv Real.smoothTransition ((y - 2) / 32))) y := by
      have h1 := (hd_st ((y - 2) / 32)).comp y (((hasDerivAt_id y).sub_const (2 : ℝ)).div_const (32 : ℝ))
      have h2 := (hasDerivAt_const y (1 : ℝ)).fun_sub h1
      convert h2 using 1
      · funext t; rfl
      · ring
    have hm := ha.fun_mul hb
    convert hm using 1
    · funext t; rfl
    · ring
  have h0 : HasDerivAt (fun t => bdyTwistP sgn x t 0) (bdyTwistVel sgn x y 0) y := by
    have h := hdh.mul_const (1 - Real.cos (bdyTwistAngle sgn x))
    simpa [bdyTwistP, bdyTwistVel] using h
  have h1 : HasDerivAt (fun t => bdyTwistP sgn x t 1) (bdyTwistVel sgn x y 1) y := by
    have hlin : HasDerivAt (fun t => bdyTwistB t + (1 - bdyTwistB t) * Real.cos (bdyTwistAngle sgn x))
        (deriv Real.smoothTransition (y - 1 / 2) * (1 - Real.cos (bdyTwistAngle sgn x))) y := by
      have ha := hdb.fun_add (((hasDerivAt_const y (1 : ℝ)).fun_sub hdb).mul_const (Real.cos (bdyTwistAngle sgn x)))
      convert ha using 1; ring
    have hm := (hasDerivAt_id y).fun_mul hlin
    convert hm using 1
    · funext t; rfl
    · change (bdyTwistB y + (1 - bdyTwistB y) * Real.cos (bdyTwistAngle sgn x)) +
        y * (deriv Real.smoothTransition (y - 1 / 2) * (1 - Real.cos (bdyTwistAngle sgn x))) = _
      simp only [id_eq]; ring
  have h2 : HasDerivAt (fun t => bdyTwistP sgn x t 2) (bdyTwistVel sgn x y 2) y := by
    have hm := ((hasDerivAt_id y).fun_mul ((hasDerivAt_const y (1 : ℝ)).fun_sub hdb)).mul_const (Real.sin (bdyTwistAngle sgn x))
    convert hm using 1
    · funext t; rfl
    · change ((1 - bdyTwistB y) - y * deriv Real.smoothTransition (y - 1 / 2)) * Real.sin (bdyTwistAngle sgn x) = _
      simp only [id_eq]; ring
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun t : ℝ => fun i : Fin 3 => bdyTwistP sgn x t i)
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (bdyTwistVel sgn x y i))) y := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact h0.hasFDerivAt
    · exact h1.hasFDerivAt
    · exact h2.hasFDerivAt
  have hcomp := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp y hpi
  convert hcomp using 1
  · funext t; ext i; rfl
  · apply ContinuousLinearMap.ext; intro t; ext i; fin_cases i <;> simp

lemma bdyTwistP_at_zero (sgn x : ℝ) : bdyTwistP sgn x 0 = 0 := by
  ext i
  have hh0 : bdyTwistH 0 = 0 := by
    unfold bdyTwistH
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num), zero_mul]
  fin_cases i <;> simp [bdyTwistP, hh0]

lemma bdyTwistP_outside {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {x y : ℝ}
    (hout : (1 / 4 : ℝ) ≤ |x| ∨ 34 ≤ y) :
    bdyTwistP sgn x y = WithLp.toLp 2 ![(0 : ℝ), y, 0] := by
  rcases hout with hx | hy
  · have hc := cos_bdyTwistAngle_eq_one_outside hsgn hx
    have hs := sin_bdyTwistAngle_eq_zero_outside hsgn hx
    ext i; fin_cases i <;> simp [bdyTwistP, hc, hs]
  · have hb1 : bdyTwistB y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hh0 : bdyTwistH y = 0 := by
      unfold bdyTwistH
      rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ (y - 2) / 32), sub_self, mul_zero]
    ext i; fin_cases i <;> simp [bdyTwistP, hb1, hh0]

lemma bdyTwistVel_at_zero (sgn x : ℝ) :
    bdyTwistVel sgn x 0 = WithLp.toLp 2 ![(0 : ℝ), Real.cos (bdyTwistAngle sgn x), Real.sin (bdyTwistAngle sgn x)] := by
  have hb0 : bdyTwistB 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hst0 : Real.smoothTransition ((0 - 1 / 4 : ℝ) / (3 / 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hd0 : deriv Real.smoothTransition ((0 - 1 / 4 : ℝ) / (3 / 2)) = 0 := by
    have hev : Real.smoothTransition =ᶠ[𝓝 ((0 - 1 / 4 : ℝ) / (3 / 2))] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 - 1 / 4 : ℝ) / (3 / 2) < 0)] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [hev.deriv_eq, deriv_const]
  ext i; fin_cases i
  · change (_ * (1 - Real.cos (bdyTwistAngle sgn x))) = 0
    rw [hst0, hd0]; ring
  · change (bdyTwistB 0 + (1 - bdyTwistB 0) * Real.cos (bdyTwistAngle sgn x)) +
      0 * (deriv Real.smoothTransition (0 - 1 / 2) * (1 - Real.cos (bdyTwistAngle sgn x))) =
      Real.cos (bdyTwistAngle sgn x)
    rw [hb0]; ring
  · change ((1 - bdyTwistB 0) - 0 * deriv Real.smoothTransition (0 - 1 / 2)) * Real.sin (bdyTwistAngle sgn x) =
      Real.sin (bdyTwistAngle sgn x)
    rw [hb0]; ring

lemma bdyTwistVel_outside {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {x y : ℝ}
    (hout : (1 / 4 : ℝ) ≤ |x| ∨ 34 < y) :
    bdyTwistVel sgn x y = WithLp.toLp 2 ![(0 : ℝ), 1, 0] := by
  rcases hout with hx | hy
  · have hc := cos_bdyTwistAngle_eq_one_outside hsgn hx
    have hs := sin_bdyTwistAngle_eq_zero_outside hsgn hx
    ext i; fin_cases i <;> simp [bdyTwistVel, hc, hs]
  · have hb1 : bdyTwistB y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hdb0 : deriv Real.smoothTransition (y - 1 / 2) = 0 := by
      have hev : Real.smoothTransition =ᶠ[𝓝 (y - 1 / 2)] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (by linarith : (1 : ℝ) < y - 1 / 2)] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const]
    have hs2 : Real.smoothTransition ((y - 2) / 32) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have hds2 : deriv Real.smoothTransition ((y - 2) / 32) = 0 := by
      have hev : Real.smoothTransition =ᶠ[𝓝 ((y - 2) / 32)] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (by linarith : (1 : ℝ) < (y - 2) / 32)] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const]
    ext i; fin_cases i
    · change _ * (1 - Real.cos (bdyTwistAngle sgn x)) = 0
      rw [hs2, hds2]; ring
    · change (bdyTwistB y + (1 - bdyTwistB y) * Real.cos (bdyTwistAngle sgn x)) +
        y * (deriv Real.smoothTransition (y - 1 / 2) * (1 - Real.cos (bdyTwistAngle sgn x))) = 1
      rw [hb1, hdb0]; ring
    · change ((1 - bdyTwistB y) - y * deriv Real.smoothTransition (y - 1 / 2)) * Real.sin (bdyTwistAngle sgn x) = 0
      rw [hb1, hdb0]; ring

/-- **Core Non-Degeneracy & Hemisphere Bound for `bdyTwistVel`**:
For ALL `x : ℝ` and ALL `y > -1/8`, `bdyTwistVel sgn x y ≠ 0` AND
`‖bdyTwistVel sgn x y‖ + bdyTwistVel sgn x y 0 > 0` (equivalently `u 0 > -1` for the unit tangent `u`)! -/
lemma bdyTwistVel_good (sgn x : ℝ) {y : ℝ} (hy : -(1 / 8 : ℝ) < y) :
    bdyTwistVel sgn x y ≠ 0 ∧ 0 < ‖bdyTwistVel sgn x y‖ + bdyTwistVel sgn x y 0 := by
  have hd_nn : ∀ t : ℝ, 0 ≤ deriv Real.smoothTransition t := fun t => by
    by_cases h0 : t ≤ 0
    · by_cases hlt : t < 0
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hlt] with s hs; exact Real.smoothTransition.zero_of_nonpos hs.le
        rw [hev.deriv_eq, deriv_const]
      · have ht0 : t = 0 := le_antisymm h0 (not_lt.mp hlt); subst ht0
        have hhd := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) 0).hasDerivAt
        have hleft : HasDerivWithinAt Real.smoothTransition 0 (Set.Iic 0) 0 :=
          (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr
            (fun s hs => Real.smoothTransition.zero_of_nonpos hs) (Real.smoothTransition.zero_of_nonpos le_rfl)
        have h0' : deriv Real.smoothTransition 0 = 0 :=
          (hhd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
            (hleft.derivWithin (uniqueDiffWithinAt_Iic 0))
        rw [h0']
    · by_cases h1 : 1 ≤ t
      · by_cases hgt : 1 < t
        · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hgt] with s hs; exact Real.smoothTransition.one_of_one_le hs.le
          rw [hev.deriv_eq, deriv_const]
        · have ht1 : t = 1 := le_antisymm (not_lt.mp hgt) h1; subst ht1
          have hhd := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) 1).hasDerivAt
          have hright : HasDerivWithinAt Real.smoothTransition 0 (Set.Ici 1) 1 :=
            (hasDerivWithinAt_const 1 (Set.Ici 1) (1 : ℝ)).congr
              (fun s hs => Real.smoothTransition.one_of_one_le hs) (Real.smoothTransition.one_of_one_le le_rfl)
          have h1' : deriv Real.smoothTransition 1 = 0 :=
            (hhd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 1)).symm.trans
              (hright.derivWithin (uniqueDiffWithinAt_Ici 1))
          rw [h1']
      · push Not at h0 h1; exact (deriv_smoothTransition_pos h0 h1).le
  set c := Real.cos (bdyTwistAngle sgn x)
  set s := Real.sin (bdyTwistAngle sgn x)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc_le1 : c ≤ 1 := Real.cos_le_one _
  have h1mc_nn : 0 ≤ 1 - c := by linarith
  by_cases hy1 : y < 1 / 2
  · -- Region 1: `y ∈ (-1/8, 1/2)`: `b = 0`, `db = 0`, `v₁ = c`, `v₂ = s`, `v₀ ≥ 0`!
    have hb0 : bdyTwistB y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hdb0 : deriv Real.smoothTransition (y - 1 / 2) = 0 := by
      have hev : Real.smoothTransition =ᶠ[𝓝 (y - 1 / 2)] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (by linarith : y - 1 / 2 < 0)] with t ht
        exact Real.smoothTransition.zero_of_nonpos ht.le
      rw [hev.deriv_eq, deriv_const]
    have hs2 : Real.smoothTransition ((y - 2) / 32) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have hds2 : deriv Real.smoothTransition ((y - 2) / 32) = 0 := by
      have hev : Real.smoothTransition =ᶠ[𝓝 ((y - 2) / 32)] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (by linarith : (y - 2) / 32 < 0)] with t ht
        exact Real.smoothTransition.zero_of_nonpos ht.le
      rw [hev.deriv_eq, deriv_const]
    have hv0_nn : 0 ≤ bdyTwistVel sgn x y 0 := by
      change 0 ≤ _ * (1 - c)
      rw [hs2, hds2]; simp only [sub_zero, mul_one, mul_zero, sub_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (hd_nn _)) h1mc_nn
    have hv1 : bdyTwistVel sgn x y 1 = c := by
      change (bdyTwistB y + (1 - bdyTwistB y) * c) +
        y * (deriv Real.smoothTransition (y - 1 / 2) * (1 - c)) = c
      rw [hb0, hdb0]; ring
    have hv2 : bdyTwistVel sgn x y 2 = s := by
      change ((1 - bdyTwistB y) - y * deriv Real.smoothTransition (y - 1 / 2)) * s = s
      rw [hb0, hdb0]; ring
    have hv_norm : 1 ≤ ‖bdyTwistVel sgn x y‖ := by
      have hsq : 1 ≤ ‖bdyTwistVel sgn x y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        rw [hv1, hv2]
        nlinarith [sq_nonneg (bdyTwistVel sgn x y 0), hcs]
      nlinarith [norm_nonneg (bdyTwistVel sgn x y)]
    exact ⟨norm_pos_iff.mp (by linarith), by linarith⟩
  · push Not at hy1
    by_cases hy2 : y ≤ 3 / 2
    · -- Region 2: `y ∈ [1/2, 3/2]`: `(y - 1/4)/(3/2) ∈ [1/6, 5/6] ⊂ (0, 1)`, so `dh > 0`!
      have hs2 : Real.smoothTransition ((y - 2) / 32) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      have hds2 : deriv Real.smoothTransition ((y - 2) / 32) = 0 := by
        have hev : Real.smoothTransition =ᶠ[𝓝 ((y - 2) / 32)] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds (by linarith : (y - 2) / 32 < 0)] with t ht
          exact Real.smoothTransition.zero_of_nonpos ht.le
        rw [hev.deriv_eq, deriv_const]
      have hdh_pos : 0 < (2 / 3 : ℝ) * deriv Real.smoothTransition ((y - 1 / 4) / (3 / 2)) :=
        mul_pos (by norm_num) (deriv_smoothTransition_pos (by linarith) (by linarith))
      have hv0_eq : bdyTwistVel sgn x y 0 =
          ((2 / 3 : ℝ) * deriv Real.smoothTransition ((y - 1 / 4) / (3 / 2))) * (1 - c) := by
        simp [bdyTwistVel, hs2, hds2, c]
      by_cases hc1 : c < 1
      · have hv0_pos : 0 < bdyTwistVel sgn x y 0 := by rw [hv0_eq]; exact mul_pos hdh_pos (by linarith)
        have hpos : 0 < ‖bdyTwistVel sgn x y‖ := lt_of_lt_of_le hv0_pos
          ((le_abs_self _).trans (PiLp.norm_apply_le (bdyTwistVel sgn x y) (0 : Fin 3)))
        exact ⟨norm_pos_iff.mp hpos, by linarith⟩
      · have hceq : c = 1 := le_antisymm hc_le1 (not_lt.mp hc1)
        have hv0_0 : bdyTwistVel sgn x y 0 = 0 := by rw [hv0_eq, hceq, sub_self, mul_zero]
        have hv1_1 : bdyTwistVel sgn x y 1 = 1 := by simp [bdyTwistVel, c, hceq]
        have h1 : 1 ≤ ‖bdyTwistVel sgn x y‖ := by
          have := PiLp.norm_apply_le (bdyTwistVel sgn x y) (1 : Fin 3)
          rw [hv1_1, Real.norm_eq_abs, abs_one] at this; exact this
        exact ⟨norm_pos_iff.mp (by linarith), by linarith⟩
    · -- Region 3: `y > 3/2`: `b = 1`, `db = 0`, so `v₁ = 1, v₂ = 0`, and `|v₀| ≤ 5/16` (for `y ≥ 2`) or `v₀ ≥ 0` (for `y ≤ 2`)!
      push Not at hy2
      have hb1 : bdyTwistB y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have hdb0 : deriv Real.smoothTransition (y - 1 / 2) = 0 := by
        have hev : Real.smoothTransition =ᶠ[𝓝 (y - 1 / 2)] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (by linarith : (1 : ℝ) < y - 1 / 2)] with t ht
          exact Real.smoothTransition.one_of_one_le ht.le
        rw [hev.deriv_eq, deriv_const]
      have hv1_1 : bdyTwistVel sgn x y 1 = 1 := by
        change (bdyTwistB y + (1 - bdyTwistB y) * c) +
          y * (deriv Real.smoothTransition (y - 1 / 2) * (1 - c)) = 1
        rw [hb1, hdb0]; ring
      have hnorm_ge1 : 1 ≤ ‖bdyTwistVel sgn x y‖ := by
        have := PiLp.norm_apply_le (bdyTwistVel sgn x y) (1 : Fin 3)
        rw [hv1_1, Real.norm_eq_abs, abs_one] at this; exact this
      have hv0_ge : -(1 / 2 : ℝ) ≤ bdyTwistVel sgn x y 0 := by
        have h1_nn : 0 ≤ (2 / 3 : ℝ) * deriv Real.smoothTransition ((y - 1 / 4) / (3 / 2)) *
            (1 - Real.smoothTransition ((y - 2) / 32)) :=
          mul_nonneg (mul_nonneg (by norm_num) (hd_nn _)) (sub_nonneg.mpr (Real.smoothTransition.le_one _))
        have h2_le : Real.smoothTransition ((y - 1 / 4) / (3 / 2)) *
            ((1 / 32 : ℝ) * deriv Real.smoothTransition ((y - 2) / 32)) ≤ 5 / 32 := by
          have ha := Real.smoothTransition.le_one ((y - 1 / 4) / (3 / 2))
          have hb := (abs_le.mp (abs_deriv_smoothTransition_le_five ((y - 2) / 32))).2
          have hnn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32) (hd_nn ((y - 2) / 32))
          calc Real.smoothTransition ((y - 1 / 4) / (3 / 2)) *
                ((1 / 32 : ℝ) * deriv Real.smoothTransition ((y - 2) / 32))
              ≤ 1 * ((1 / 32 : ℝ) * deriv Real.smoothTransition ((y - 2) / 32)) :=
                mul_le_mul_of_nonneg_right ha hnn
            _ ≤ 1 * ((1 / 32 : ℝ) * 5) := by linarith
            _ = 5 / 32 := by ring
        have h1mc_le2 : 1 - c ≤ 2 := by linarith [Real.neg_one_le_cos (bdyTwistAngle sgn x)]
        change (_ - _) * (1 - c) ≥ -(1 / 2 : ℝ)
        nlinarith
      exact ⟨norm_pos_iff.mp (by linarith), by linarith⟩

/-- Explicit smooth orthonormal normal frame `(F₁'(u), F₂(u))` of `u⊥ ⊂ ℝ³` on the hemisphere `1 + u 0 > 0`:
- At `u = (0, 1, 0)`: `F₁' = (1, 0, 0)`, `F₂ = (0, 0, 1)`.
- At `u = (0, cos θ, sin θ)`: `F₁' = cos θ · e₁ + sin θ · v_W`, `F₂ = -sin θ · e₁ + cos θ · v_W`
  where `v_W = (0, -sin θ, cos θ)`! -/
def hemiFrame1 (u : Euc 3) : Euc 3 :=
  WithLp.toLp 2 ![u 1, -(1 - u 1 ^ 2 / (1 + u 0)), (u 1 * u 2) / (1 + u 0)]

def hemiFrame2 (u : Euc 3) : Euc 3 :=
  WithLp.toLp 2 ![-u 2, -(u 1 * u 2) / (1 + u 0), 1 - u 2 ^ 2 / (1 + u 0)]

lemma hemiFrame_orthonormal {u : Euc 3} (hu : ‖u‖ = 1) (hpos : 0 < 1 + u 0) :
    ‖hemiFrame1 u‖ = 1 ∧ ‖hemiFrame2 u‖ = 1 ∧
    ⟪u, hemiFrame1 u⟫ = 0 ∧ ⟪u, hemiFrame2 u⟫ = 0 ∧ ⟪hemiFrame1 u, hemiFrame2 u⟫ = 0 := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hd : 1 + u 0 ≠ 0 := hpos.ne'
  have hnorm1 : ‖hemiFrame1 u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [hemiFrame1, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    field_simp [hd]; nlinarith [hsq]
  have hnorm2 : ‖hemiFrame2 u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [hemiFrame2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    field_simp [hd]; nlinarith [hsq]
  have hu1 : ⟪u, hemiFrame1 u⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [hemiFrame1, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, star_trivial]
    field_simp [hd]; linear_combination u 1 * hsq
  have hu2 : ⟪u, hemiFrame2 u⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [hemiFrame2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, star_trivial]
    field_simp [hd]; linear_combination -u 2 * hsq
  have h12 : ⟪hemiFrame1 u, hemiFrame2 u⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [hemiFrame1, hemiFrame2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, star_trivial]
    field_simp [hd]; linear_combination -(u 1 * u 2) * hsq
  exact ⟨by nlinarith [norm_nonneg (hemiFrame1 u)], by nlinarith [norm_nonneg (hemiFrame2 u)], hu1, hu2, h12⟩

lemma hemiFrame_at_e1 :
    hemiFrame1 (WithLp.toLp 2 ![(0 : ℝ), 1, 0]) = WithLp.toLp 2 ![(1 : ℝ), 0, 0] ∧
    hemiFrame2 (WithLp.toLp 2 ![(0 : ℝ), 1, 0]) = WithLp.toLp 2 ![(0 : ℝ), 0, 1] := by
  constructor <;> (ext i; fin_cases i <;> norm_num [hemiFrame1, hemiFrame2])

/-- **Exact `rotAngle2D(θ)` Boundary Winding Formula (`hemiFrame_on_equator`)**:
At `u = (0, cos θ, sin θ)`, the global disc frame `(hemiFrame1 u, hemiFrame2 u)` rotates by
EXACT angle `θ` relative to the Whitney boundary frame `(e₁, v_W)` where `v_W = (0, -sin θ, cos θ)`! -/
lemma hemiFrame_on_equator (θ : ℝ) :
    let u : Euc 3 := WithLp.toLp 2 ![(0 : ℝ), Real.cos θ, Real.sin θ]
    let e₁ : Euc 3 := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
    let vW : Euc 3 := WithLp.toLp 2 ![(0 : ℝ), -Real.sin θ, Real.cos θ]
    hemiFrame1 u = Real.cos θ • e₁ + Real.sin θ • vW ∧
    hemiFrame2 u = (-Real.sin θ) • e₁ + Real.cos θ • vW := by
  have hcs := Real.cos_sq_add_sin_sq θ
  constructor <;> (ext i; fin_cases i <;> simp [hemiFrame1, hemiFrame2] <;> nlinarith)

/-- Full 4D explicit `Δω = ±1` boundary twist framing map `E_±(x, y, v₀, v₁) ∈ ℝ⁴` on `y > -1/8`! -/
def bdyTwistFramed4D (sgn ρ : ℝ) (z : Euc4) : Euc4 :=
  let v := bdyTwistVel sgn (z 0) (z 1)
  let u := ‖v‖⁻¹ • v
  let f1 := hemiFrame1 u
  let f2 := hemiFrame2 u
  let P := bdyTwistP sgn (z 0) (z 1)
  WithLp.toLp 2 ![
    z 0,
    P 0 + ρ * (z 2 * f1 0 + z 3 * f2 0),
    P 1 + ρ * (z 2 * f1 1 + z 3 * f2 1),
    P 2 + ρ * (z 2 * f1 2 + z 3 * f2 2)
  ]

lemma hemiFrame1_contDiffOn : ContDiffOn ℝ ∞ hemiFrame1 {u : Euc 3 | 1 + u 0 ≠ 0} := by
  let S : Set (Euc 3) := {u : Euc 3 | 1 + u 0 ≠ 0}
  have hu0 : ContDiffOn ℝ ∞ (fun u : Euc 3 => u 0) S := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
  have hu1 : ContDiffOn ℝ ∞ (fun u : Euc 3 => u 1) S := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn
  have hu2 : ContDiffOn ℝ ∞ (fun u : Euc 3 => u 2) S := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn
  have hden : ContDiffOn ℝ ∞ (fun u : Euc 3 => 1 + u 0) S := contDiffOn_const.add hu0
  have hpi : ContDiffOn ℝ ∞ (fun u : Euc 3 => fun i : Fin 3 => hemiFrame1 u i) S := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact hu1
    · exact (contDiffOn_const.sub ((hu1.pow 2).div hden fun _ h => h)).neg
    · exact (hu1.mul hu2).div hden fun _ h => h
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn hpi

lemma hemiFrame2_contDiffOn : ContDiffOn ℝ ∞ hemiFrame2 {u : Euc 3 | 1 + u 0 ≠ 0} := by
  let S : Set (Euc 3) := {u : Euc 3 | 1 + u 0 ≠ 0}
  have hu0 : ContDiffOn ℝ ∞ (fun u : Euc 3 => u 0) S := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
  have hu1 : ContDiffOn ℝ ∞ (fun u : Euc 3 => u 1) S := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn
  have hu2 : ContDiffOn ℝ ∞ (fun u : Euc 3 => u 2) S := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn
  have hden : ContDiffOn ℝ ∞ (fun u : Euc 3 => 1 + u 0) S := contDiffOn_const.add hu0
  have hpi : ContDiffOn ℝ ∞ (fun u : Euc 3 => fun i : Fin 3 => hemiFrame2 u i) S := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact hu2.neg
    · exact ((hu1.mul hu2).neg).div hden fun _ h => h
    · exact contDiffOn_const.sub ((hu2.pow 2).div hden fun _ h => h)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn hpi

private lemma contDiffOn_combine_frame (ρ : ℝ) {S : Set Euc4}
    {P f1 f2 : Euc4 → Euc 3}
    (hP : ContDiffOn ℝ ∞ P S) (hf1 : ContDiffOn ℝ ∞ f1 S) (hf2 : ContDiffOn ℝ ∞ f2 S) :
    ContDiffOn ℝ ∞ (fun z : Euc4 =>
      WithLp.toLp 2 ![z 0,
        P z 0 + ρ * (z 2 * f1 z 0 + z 3 * f2 z 0),
        P z 1 + ρ * (z 2 * f1 z 1 + z 3 * f2 z 1),
        P z 2 + ρ * (z 2 * f1 z 2 + z 3 * f2 z 2)]) S := by
  have hz0 : ContDiffOn ℝ ∞ (fun z : Euc4 => z 0) S := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn
  have hz2 : ContDiffOn ℝ ∞ (fun z : Euc4 => z 2) S := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffOn
  have hz3 : ContDiffOn ℝ ∞ (fun z : Euc4 => z 3) S := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffOn
  have hpi : ContDiffOn ℝ ∞ (fun z : Euc4 => fun i : Fin 4 =>
      (![z 0,
        P z 0 + ρ * (z 2 * f1 z 0 + z 3 * f2 z 0),
        P z 1 + ρ * (z 2 * f1 z 1 + z 3 * f2 z 1),
        P z 2 + ρ * (z 2 * f1 z 2 + z 3 * f2 z 2)] : Fin 4 → ℝ) i) S := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact hz0
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hP).add
        (contDiffOn_const.mul ((hz2.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hf1)).add
          (hz3.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hf2))))
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn hP).add
        (contDiffOn_const.mul ((hz2.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn hf1)).add
          (hz3.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn hf2))))
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hP).add
        (contDiffOn_const.mul ((hz2.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hf1)).add
          (hz3.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hf2))))
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn hpi

private def bdyTwistUnitVel (sgn : ℝ) (z : Euc4) : Euc 3 :=
  ‖bdyTwistVel sgn (z 0) (z 1)‖⁻¹ • bdyTwistVel sgn (z 0) (z 1)

private lemma contDiffOn_unitVec3 {S : Set Euc4} {V : Euc4 → Euc 3}
    (hV : ContDiffOn ℝ ∞ V S) (hV_ne : ∀ z ∈ S, V z ≠ 0) :
    ContDiffOn ℝ ∞ (fun z : Euc4 => ‖V z‖⁻¹ • V z) S := by
  have hv0 : ContDiffOn ℝ ∞ (fun z : Euc4 => V z 0) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hV
  have hv1 : ContDiffOn ℝ ∞ (fun z : Euc4 => V z 1) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn hV
  have hv2 : ContDiffOn ℝ ∞ (fun z : Euc4 => V z 2) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hV
  have hsq_eq : ∀ z : Euc4, ‖V z‖ ^ 2 = V z 0 ^ 2 + V z 1 ^ 2 + V z 2 ^ 2 := fun z => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
  have hnorm_eq : ∀ z ∈ S, ‖V z‖ = Real.sqrt (V z 0 ^ 2 + V z 1 ^ 2 + V z 2 ^ 2) := fun z _ => by
    rw [← hsq_eq z, Real.sqrt_sq (norm_nonneg _)]
  have hsq_ne : ∀ z ∈ S, V z 0 ^ 2 + V z 1 ^ 2 + V z 2 ^ 2 ≠ 0 := fun z hz => by
    rw [← hsq_eq z]; exact (sq_pos_of_pos (norm_pos_iff.mpr (hV_ne z hz))).ne'
  have hnormV : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖V z‖) S :=
    ((((hv0.pow 2).add (hv1.pow 2)).add (hv2.pow 2)).sqrt hsq_ne).congr hnorm_eq
  exact (hnormV.inv fun z hz => (norm_pos_iff.mpr (hV_ne z hz)).ne').smul hV

private lemma contDiffOn_comp_euc4_01 {S : Set Euc4} {F : ℝ × ℝ → Euc 3}
    (hF : ContDiff ℝ ∞ F) :
    ContDiffOn ℝ ∞ (fun z : Euc4 => F (z 0, z 1)) S :=
  hF.comp_contDiffOn (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn))

private lemma bdyTwistUnitVel_contDiffOn (sgn : ℝ) :
    ContDiffOn ℝ ∞ (bdyTwistUnitVel sgn) {z : Euc4 | -(1 / 8 : ℝ) < z 1} := by
  let S : Set Euc4 := {z : Euc4 | -(1 / 8 : ℝ) < z 1}
  have hV : ContDiffOn ℝ ∞ (fun z : Euc4 => bdyTwistVel sgn (z 0) (z 1)) S :=
    contDiffOn_comp_euc4_01 (bdyTwistVel_contDiff sgn)
  have hV_ne : ∀ z ∈ S, bdyTwistVel sgn (z 0) (z 1) ≠ 0 := fun z hz => (bdyTwistVel_good sgn (z 0) hz).1
  exact (contDiffOn_unitVec3 hV hV_ne).congr fun z _ => by unfold bdyTwistUnitVel; rfl

lemma bdyTwistFramed4D_contDiffOn (sgn ρ : ℝ) :
    ContDiffOn ℝ ∞ (bdyTwistFramed4D sgn ρ) {z : Euc4 | -(1 / 8 : ℝ) < z 1} := by
  let S : Set Euc4 := {z : Euc4 | -(1 / 8 : ℝ) < z 1}
  have hP : ContDiffOn ℝ ∞ (fun z : Euc4 => bdyTwistP sgn (z 0) (z 1)) S :=
    contDiffOn_comp_euc4_01 (bdyTwistP_contDiff sgn)
  have hU : ContDiffOn ℝ ∞ (bdyTwistUnitVel sgn) S := bdyTwistUnitVel_contDiffOn sgn
  have hmaps : Set.MapsTo (bdyTwistUnitVel sgn) S {u : Euc 3 | 1 + u 0 ≠ 0} := by
    intro z hz
    obtain ⟨hne, hpos⟩ := bdyTwistVel_good sgn (z 0) hz
    have hn : 0 < ‖bdyTwistVel sgn (z 0) (z 1)‖ := norm_pos_iff.mpr hne
    change 1 + ‖bdyTwistVel sgn (z 0) (z 1)‖⁻¹ * bdyTwistVel sgn (z 0) (z 1) 0 ≠ 0
    have hgt : 0 < 1 + ‖bdyTwistVel sgn (z 0) (z 1)‖⁻¹ * bdyTwistVel sgn (z 0) (z 1) 0 := by
      have := mul_pos (inv_pos.mpr hn) hpos
      rw [mul_add, inv_mul_cancel₀ hn.ne'] at this; exact this
    exact hgt.ne'
  have hf1 : ContDiffOn ℝ ∞ (fun z : Euc4 => hemiFrame1 (bdyTwistUnitVel sgn z)) S :=
    hemiFrame1_contDiffOn.comp hU hmaps
  have hf2 : ContDiffOn ℝ ∞ (fun z : Euc4 => hemiFrame2 (bdyTwistUnitVel sgn z)) S :=
    hemiFrame2_contDiffOn.comp hU hmaps
  exact (contDiffOn_combine_frame ρ hP hf1 hf2).congr fun z _ => by
    unfold bdyTwistFramed4D bdyTwistUnitVel; rfl

lemma bdyTwistFramed4D_outside {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (ρ : ℝ) {z : Euc4}
    (hout : (1 / 4 : ℝ) ≤ |z 0| ∨ 34 < z 1) :
    bdyTwistFramed4D sgn ρ z = WithLp.toLp 2 ![z 0, ρ * z 2, z 1, ρ * z 3] := by
  have hP : bdyTwistP sgn (z 0) (z 1) = WithLp.toLp 2 ![(0 : ℝ), z 1, 0] :=
    bdyTwistP_outside hsgn (hout.imp_right le_of_lt)
  have hV : bdyTwistVel sgn (z 0) (z 1) = WithLp.toLp 2 ![(0 : ℝ), 1, 0] :=
    bdyTwistVel_outside hsgn hout
  have hnorm : ‖(WithLp.toLp 2 ![(0 : ℝ), 1, 0] : Euc 3)‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), 1, 0] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), 1, 0] : Euc 3)]
  have hU : ‖bdyTwistVel sgn (z 0) (z 1)‖⁻¹ • bdyTwistVel sgn (z 0) (z 1) = WithLp.toLp 2 ![(0 : ℝ), 1, 0] := by
    rw [hV, hnorm, inv_one, one_smul]
  ext i; fin_cases i <;>
    simp [bdyTwistFramed4D, hP, hU, hemiFrame_at_e1.1, hemiFrame_at_e1.2]

/-- At EVERY core point `z = (x, y, 0, 0)` with `y > -1/8` and `ρ ≠ 0`, `fderiv ℝ (bdyTwistFramed4D sgn ρ) z`
is **BIJECTIVE** (hence on any compact box in `y ≥ 0`, `bdyTwistFramed4D sgn ρ` is a `C^∞` 4D immersion
for all sufficiently small `ρ > 0`)! -/
lemma bdyTwistFramed4D_bijective_fderiv_core (sgn : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (x y : ℝ) (hy : -(1 / 8 : ℝ) < y) :
    Function.Bijective (fderiv ℝ (bdyTwistFramed4D sgn ρ) (WithLp.toLp 2 ![x, y, (0 : ℝ), 0])) := by
  let z₀ : Euc4 := WithLp.toLp 2 ![x, y, (0 : ℝ), 0]
  have hS_open : IsOpen {z : Euc4 | -(1 / 8 : ℝ) < z 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
  have hz₀_S : z₀ ∈ {z : Euc4 | -(1 / 8 : ℝ) < z 1} := hy
  have hdiff : DifferentiableAt ℝ (bdyTwistFramed4D sgn ρ) z₀ :=
    ((bdyTwistFramed4D_contDiffOn sgn ρ).contDiffAt (hS_open.mem_nhds hz₀_S)).differentiableAt (by simp)
  -- Evaluate directional derivatives on the 4 standard basis vectors `e₀, e₁, e₂, e₃`!
  let e := fun k : Fin 4 => EuclideanSpace.single k (1 : ℝ)
  let v := bdyTwistVel sgn x y
  obtain ⟨hv_ne, hv_pos⟩ := bdyTwistVel_good sgn x hy
  have hv_npos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_npos, inv_mul_cancel₀ hv_npos.ne']
  have hu_pos : 0 < 1 + u 0 := by
    have := mul_pos (inv_pos.mpr hv_npos) hv_pos
    rw [mul_add, inv_mul_cancel₀ hv_npos.ne'] at this; exact this
  obtain ⟨hf1_n, hf2_n, huf1, huf2, hf12⟩ := hemiFrame_orthonormal hu_norm hu_pos
  have hdir : ∀ (k : Fin 4) (w : Euc4),
      HasDerivAt (fun t : ℝ => bdyTwistFramed4D sgn ρ (z₀ + t • e k)) w 0 →
      fderiv ℝ (bdyTwistFramed4D sgn ρ) z₀ (e k) = w := fun k w hd => by
    have hline : HasDerivAt (fun t : ℝ => z₀ + t • e k) (e k) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) z₀).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (e k))
      simpa using h1
    have h0 : z₀ + (0 : ℝ) • e k = z₀ := by simp
    have hdiff' := hdiff.hasFDerivAt
    rw [← h0] at hdiff'
    have hcomp := hdiff'.comp_hasDerivAt 0 hline
    rw [h0] at hcomp
    have hcomp' : HasDerivAt (fun t : ℝ => bdyTwistFramed4D sgn ρ (z₀ + t • e k))
        (fderiv ℝ (bdyTwistFramed4D sgn ρ) z₀ (e k)) 0 :=
      hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    exact hcomp'.unique hd
  have he0_0 : (fderiv ℝ (bdyTwistFramed4D sgn ρ) z₀ (e 0)) 0 = 1 := by
    have hproj : HasDerivAt (fun t : ℝ => bdyTwistFramed4D sgn ρ (z₀ + t • e 0) 0) 1 0 := by
      have hEq : (fun t : ℝ => bdyTwistFramed4D sgn ρ (z₀ + t • e 0) 0) = fun t => x + t := by
        funext t; simp [bdyTwistFramed4D, z₀, e, EuclideanSpace.single]
      rw [hEq]
      have h1 := (hasDerivAt_const (0 : ℝ) x).fun_add (hasDerivAt_id (0 : ℝ))
      simpa using h1
    have hline0 : HasDerivAt (fun t : ℝ => z₀ + t • e 0) (e 0) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) z₀).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (e 0))
      simpa using h1
    have h0 : z₀ + (0 : ℝ) • e 0 = z₀ := by simp
    have hfd0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt).comp z₀ hdiff.hasFDerivAt
    rw [← h0] at hfd0
    have hcomp := hfd0.comp_hasDerivAt 0 hline0
    rw [h0] at hcomp
    have hcomp' : HasDerivAt (fun t : ℝ => bdyTwistFramed4D sgn ρ (z₀ + t • e 0) 0)
        ((fderiv ℝ (bdyTwistFramed4D sgn ρ) z₀ (e 0)) 0) 0 :=
      hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    exact hcomp'.unique hproj
  have he1 : fderiv ℝ (bdyTwistFramed4D sgn ρ) z₀ (e 1) = WithLp.toLp 2 ![(0 : ℝ), v 0, v 1, v 2] := by
    apply hdir 1
    have hEq : (fun t : ℝ => bdyTwistFramed4D sgn ρ (z₀ + t • e 1)) =
        fun t => WithLp.toLp 2 ![x, bdyTwistP sgn x (y + t) 0, bdyTwistP sgn x (y + t) 1, bdyTwistP sgn x (y + t) 2] := by
      funext t; ext i; fin_cases i <;> simp [bdyTwistFramed4D, z₀, e, EuclideanSpace.single]
    rw [hEq]
    have hPy : HasDerivAt (fun t : ℝ => bdyTwistP sgn x (y + t)) v 0 := by
      have hlin : HasDerivAt (fun t : ℝ => y + t) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) y).fun_add (hasDerivAt_id (0 : ℝ))
      have h1 := (hasDerivAt_bdyTwistP_y sgn x (y + 0)).scomp 0 hlin
      simpa [Function.comp_def, v] using h1
    rw [hasDerivAt_iff_hasFDerivAt]
    have hpi : HasFDerivAt (fun t : ℝ => fun i : Fin 4 =>
        (![x, bdyTwistP sgn x (y + t) 0, bdyTwistP sgn x (y + t) 1, bdyTwistP sgn x (y + t) 2] : Fin 4 → ℝ) i)
        (ContinuousLinearMap.pi fun i : Fin 4 =>
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((![(0 : ℝ), v 0, v 1, v 2] : Fin 4 → ℝ) i)) 0 := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact (hasDerivAt_const (0 : ℝ) x).hasFDerivAt
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hPy).hasFDerivAt
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hPy).hasFDerivAt
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hPy).hasFDerivAt
    have hcomp := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp 0 hpi
    convert hcomp using 1
    · funext t; ext i; rfl
    · apply ContinuousLinearMap.ext; intro t; ext i; fin_cases i <;> simp
  have he2 : fderiv ℝ (bdyTwistFramed4D sgn ρ) z₀ (e 2) =
      WithLp.toLp 2 ![(0 : ℝ), ρ * hemiFrame1 u 0, ρ * hemiFrame1 u 1, ρ * hemiFrame1 u 2] := by
    apply hdir 2
    have hEq : (fun t : ℝ => bdyTwistFramed4D sgn ρ (z₀ + t • e 2)) =
        fun t => WithLp.toLp 2 ![x, bdyTwistP sgn x y 0 + ρ * (t * hemiFrame1 u 0),
          bdyTwistP sgn x y 1 + ρ * (t * hemiFrame1 u 1), bdyTwistP sgn x y 2 + ρ * (t * hemiFrame1 u 2)] := by
      funext t; ext i; fin_cases i <;> simp [bdyTwistFramed4D, z₀, e, EuclideanSpace.single, u, v]
    rw [hEq, hasDerivAt_iff_hasFDerivAt]
    have haff : ∀ (a b : ℝ), HasDerivAt (fun t : ℝ => a + ρ * (t * b)) (ρ * b) 0 := fun a b => by
      have h1 := (hasDerivAt_const (0 : ℝ) a).fun_add (((hasDerivAt_id (0 : ℝ)).mul_const b).const_mul ρ)
      simpa [mul_assoc] using h1
    have hpi : HasFDerivAt (fun t : ℝ => fun i : Fin 4 =>
        (![x, bdyTwistP sgn x y 0 + ρ * (t * hemiFrame1 u 0),
          bdyTwistP sgn x y 1 + ρ * (t * hemiFrame1 u 1), bdyTwistP sgn x y 2 + ρ * (t * hemiFrame1 u 2)] : Fin 4 → ℝ) i)
        (ContinuousLinearMap.pi fun i : Fin 4 =>
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            ((![(0 : ℝ), ρ * hemiFrame1 u 0, ρ * hemiFrame1 u 1, ρ * hemiFrame1 u 2] : Fin 4 → ℝ) i)) 0 := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact (hasDerivAt_const (0 : ℝ) x).hasFDerivAt
      · exact (haff (bdyTwistP sgn x y 0) (hemiFrame1 u 0)).hasFDerivAt
      · exact (haff (bdyTwistP sgn x y 1) (hemiFrame1 u 1)).hasFDerivAt
      · exact (haff (bdyTwistP sgn x y 2) (hemiFrame1 u 2)).hasFDerivAt
    have hcomp := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp 0 hpi
    convert hcomp using 1
    · funext t; ext i; rfl
    · apply ContinuousLinearMap.ext; intro t; ext i; fin_cases i <;> simp
  have he3 : fderiv ℝ (bdyTwistFramed4D sgn ρ) z₀ (e 3) =
      WithLp.toLp 2 ![(0 : ℝ), ρ * hemiFrame2 u 0, ρ * hemiFrame2 u 1, ρ * hemiFrame2 u 2] := by
    apply hdir 3
    have hEq : (fun t : ℝ => bdyTwistFramed4D sgn ρ (z₀ + t • e 3)) =
        fun t => WithLp.toLp 2 ![x, bdyTwistP sgn x y 0 + ρ * (t * hemiFrame2 u 0),
          bdyTwistP sgn x y 1 + ρ * (t * hemiFrame2 u 1), bdyTwistP sgn x y 2 + ρ * (t * hemiFrame2 u 2)] := by
      funext t; ext i; fin_cases i <;> simp [bdyTwistFramed4D, z₀, e, EuclideanSpace.single, u, v]
    rw [hEq, hasDerivAt_iff_hasFDerivAt]
    have haff : ∀ (a b : ℝ), HasDerivAt (fun t : ℝ => a + ρ * (t * b)) (ρ * b) 0 := fun a b => by
      have h1 := (hasDerivAt_const (0 : ℝ) a).fun_add (((hasDerivAt_id (0 : ℝ)).mul_const b).const_mul ρ)
      simpa [mul_assoc] using h1
    have hpi : HasFDerivAt (fun t : ℝ => fun i : Fin 4 =>
        (![x, bdyTwistP sgn x y 0 + ρ * (t * hemiFrame2 u 0),
          bdyTwistP sgn x y 1 + ρ * (t * hemiFrame2 u 1), bdyTwistP sgn x y 2 + ρ * (t * hemiFrame2 u 2)] : Fin 4 → ℝ) i)
        (ContinuousLinearMap.pi fun i : Fin 4 =>
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            ((![(0 : ℝ), ρ * hemiFrame2 u 0, ρ * hemiFrame2 u 1, ρ * hemiFrame2 u 2] : Fin 4 → ℝ) i)) 0 := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact (hasDerivAt_const (0 : ℝ) x).hasFDerivAt
      · exact (haff (bdyTwistP sgn x y 0) (hemiFrame2 u 0)).hasFDerivAt
      · exact (haff (bdyTwistP sgn x y 1) (hemiFrame2 u 1)).hasFDerivAt
      · exact (haff (bdyTwistP sgn x y 2) (hemiFrame2 u 2)).hasFDerivAt
    have hcomp := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp 0 hpi
    convert hcomp using 1
    · funext t; ext i; rfl
    · apply ContinuousLinearMap.ext; intro t; ext i; fin_cases i <;> simp
  -- Show injectivity of `fderiv ℝ (bdyTwistFramed4D sgn ρ) z₀` directly!
  have hinj : Function.Injective (fderiv ℝ (bdyTwistFramed4D sgn ρ) z₀) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw_exp : w = w 0 • e 0 + w 1 • e 1 + w 2 • e 2 + w 3 • e 3 := by
      ext i; fin_cases i <;> simp [e, EuclideanSpace.single]
    rw [hw_exp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul] at hw
    have hw0 : w 0 = 0 := by
      have h0 := congrArg (fun a : Euc4 => a 0) hw
      rw [he1, he2, he3] at h0; simpa [he0_0] using h0
    rw [hw0, zero_smul, zero_add, he1, he2, he3] at hw
    -- Extract the 3D linear combination `(w 1 * ‖v‖) • u + (w 2 * ρ) • hemiFrame1 u + (w 3 * ρ) • hemiFrame2 u = 0`!
    have h3 : (w 1 * ‖v‖) • u + (w 2 * ρ) • hemiFrame1 u + (w 3 * ρ) • hemiFrame2 u = 0 := by
      ext i
      have hveq : v = ‖v‖ • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hv_npos.ne', one_smul]
      fin_cases i
      · have h := congrArg (fun a : Euc4 => a 1) hw; simp only [PiLp.add_apply, PiLp.smul_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, PiLp.zero_apply] at h
        have hv0 : v 0 = ‖v‖ * u 0 := congrArg (fun a : Euc 3 => a 0) hveq
        rw [hv0] at h
        change w 1 * ‖v‖ * u 0 + w 2 * ρ * hemiFrame1 u 0 + w 3 * ρ * hemiFrame2 u 0 = 0
        linarith
      · have h := congrArg (fun a : Euc4 => a 2) hw; simp only [PiLp.add_apply, PiLp.smul_apply,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, PiLp.zero_apply] at h
        have hv1 : v 1 = ‖v‖ * u 1 := congrArg (fun a : Euc 3 => a 1) hveq
        rw [hv1] at h
        change w 1 * ‖v‖ * u 1 + w 2 * ρ * hemiFrame1 u 1 + w 3 * ρ * hemiFrame2 u 1 = 0
        linarith
      · have h := congrArg (fun a : Euc4 => a 3) hw; simp only [PiLp.add_apply, PiLp.smul_apply,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, PiLp.zero_apply] at h
        have hv2 : v 2 = ‖v‖ * u 2 := congrArg (fun a : Euc 3 => a 2) hveq
        rw [hv2] at h
        change w 1 * ‖v‖ * u 2 + w 2 * ρ * hemiFrame1 u 2 + w 3 * ρ * hemiFrame2 u 2 = 0
        linarith
    have hw1 : w 1 = 0 := by
      have h := congrArg (fun a : Euc 3 => ⟪u, a⟫) h3
      simp only [inner_zero_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hu_norm, huf1, huf2, one_pow, mul_one, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hv_npos.ne'
    have hw2 : w 2 = 0 := by
      have h := congrArg (fun a : Euc 3 => ⟪hemiFrame1 u, a⟫) h3
      have h1u : ⟪hemiFrame1 u, u⟫ = 0 := by rw [real_inner_comm]; exact huf1
      simp only [inner_zero_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hf1_n, h1u, hf12, one_pow, mul_one, mul_zero, zero_add, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hρ
    have hw3 : w 3 = 0 := by
      have h := congrArg (fun a : Euc 3 => ⟪hemiFrame2 u, a⟫) h3
      have h2u : ⟪hemiFrame2 u, u⟫ = 0 := by rw [real_inner_comm]; exact huf2
      have h21 : ⟪hemiFrame2 u, hemiFrame1 u⟫ = 0 := by rw [real_inner_comm]; exact hf12
      simp only [inner_zero_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hf2_n, h2u, h21, one_pow, mul_one, mul_zero, zero_add, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hρ
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end ExplicitBoundaryTwist4D

/-! ## Part 3.3 — Explicit Compactly Supported 4D Fig. 15.9 Push-Off Diffeomorphism -/

section Fig15_9PushOff4D

/-- Wide smooth cutoff in `z 2`: `= 1` on `|t| ≤ 2`, `= 0` on `|t| ≥ 34`, with `|deriv| ≤ 5 / 32`. -/
def fig15_9Cut2 (t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t ^ 2 - 4) / (34 ^ 2 - 4))

lemma fig15_9Cut2_contDiff : ContDiff ℝ ∞ fig15_9Cut2 :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _))

lemma fig15_9Cut2_one_of_le {t : ℝ} (ht : |t| ≤ 2) : fig15_9Cut2 t = 1 := by
  unfold fig15_9Cut2
  have h1 : t ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), sub_zero]

lemma fig15_9Cut2_zero_of_ge {t : ℝ} (ht : 34 ≤ |t|) : fig15_9Cut2 t = 0 := by
  unfold fig15_9Cut2
  have h1 : 34 ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  rw [Real.smoothTransition.one_of_one_le (by rw [one_le_div (by norm_num)]; linarith), sub_self]

lemma abs_deriv_fig15_9Cut2_le (t : ℝ) : |deriv fig15_9Cut2 t| ≤ 1 / 3 := by
  have hd : HasDerivAt fig15_9Cut2
      (-(deriv Real.smoothTransition ((t ^ 2 - 4) / (34 ^ 2 - 4)) * (2 * t / (34 ^ 2 - 4)))) t := by
    have h1 := (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt).comp t
      (((hasDerivAt_pow 2 t).sub_const 4).div_const (34 ^ 2 - 4 : ℝ))
    have h2 := (hasDerivAt_const t (1 : ℝ)).fun_sub h1
    convert h2 using 1
    · funext s; rfl
    · simp only [Nat.cast_ofNat]; ring
  rw [hd.deriv, abs_neg, abs_mul]
  by_cases ht : 34 < |t|
  · have hgt : 1 < (t ^ 2 - 4) / (34 ^ 2 - 4) := by
      rw [one_lt_div (by norm_num)]; have : 34 ^ 2 < t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      linarith
    have hev : Real.smoothTransition =ᶠ[𝓝 ((t ^ 2 - 4) / (34 ^ 2 - 4))] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs; exact Real.smoothTransition.one_of_one_le hs.le
    rw [hev.deriv_eq, deriv_const, abs_zero, zero_mul]; norm_num
  · push Not at ht
    have h1 : |deriv Real.smoothTransition ((t ^ 2 - 4) / (34 ^ 2 - 4))| ≤ 5 :=
      abs_deriv_smoothTransition_le_five _
    have h2 : |2 * t / (34 ^ 2 - 4)| ≤ 68 / 1152 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 34 ^ 2 - 4)]
      have : 2 * |t| ≤ 68 := by linarith
      have hden : (34 ^ 2 - 4 : ℝ) = 1152 := by norm_num
      rw [hden]; exact div_le_div_of_nonneg_right this (by norm_num)
    calc |deriv Real.smoothTransition ((t ^ 2 - 4) / (34 ^ 2 - 4))| * |2 * t / (34 ^ 2 - 4)|
        ≤ 5 * (68 / 1152) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 3 := by norm_num

/-- **Explicit Smooth 4D Fig. 15.9 Push-Off Shear (`fig15_9Shear4D`)**:
Supported inside `Metric.closedBall 0 36`, pushes the transverse sheet `{z₀ = 0, z₂ = 1}` off
the Whitney disc `{z₁ = 0, z₂ ≥ 0, z₃ = 0}` across `{z₂ = 0, z₃ = 0}` creating EXACTLY TWO
opposite-sign transverse intersections `(0, ±√(1/2), 0, 0)`! -/
def fig15_9Shear4D (z : Euc4) : Euc4 :=
  let amp := Real.smoothTransition (1 - (z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2))
  WithLp.toLp 2 ![z 0, z 1, z 2 - 2 * amp * fig15_9Cut2 (z 2), z 3]

lemma fig15_9Shear4D_contDiff : ContDiff ℝ ∞ fig15_9Shear4D := by
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hamp : ContDiff ℝ ∞ (fun z : Euc4 => Real.smoothTransition (1 - (z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2))) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((((hz 0).pow 2).add ((hz 1).pow 2)).add ((hz 3).pow 2)))
  have hcut : ContDiff ℝ ∞ (fun z : Euc4 => fig15_9Cut2 (z 2)) := fig15_9Cut2_contDiff.comp (hz 2)
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun k : Fin 4 => fig15_9Shear4D z k) := by
    refine contDiff_pi.mpr fun k => ?_
    fin_cases k
    · exact hz 0
    · exact hz 1
    · exact (hz 2).sub ((contDiff_const.mul hamp).mul hcut)
    · exact hz 3
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

lemma fig15_9Shear4D_eq_self_outside {z : Euc4} (hz : z ∉ Metric.closedBall (0 : Euc4) 36) :
    fig15_9Shear4D z = z := by
  rw [mem_closedBall_zero_iff] at hz; push Not at hz
  have hsq : 36 ^ 2 < z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
    have h1 : 36 ^ 2 < ‖z‖ ^ 2 := by nlinarith
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hzero : Real.smoothTransition (1 - (z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2)) * fig15_9Cut2 (z 2) = 0 := by
    by_cases h2 : 34 ≤ |z 2|
    · rw [fig15_9Cut2_zero_of_ge h2, mul_zero]
    · push Not at h2
      have hz2 : z 2 ^ 2 < 34 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2)]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  ext k; fin_cases k <;> simp [fig15_9Shear4D, mul_assoc, hzero]

/-- **Global `C^∞` Compactly Supported Fig. 15.9 Push-Off Diffeomorphism (`fig15_9_diffeo_4d`)**:
Produces `Φ : Euc4 ≃ₜ Euc4` (`ContDiff ℝ ∞` in BOTH directions, `= id` outside `closedBall 0 36`)
pushing `{z₀ = 0, z₂ = 1}` completely off `{z₁ = 0, z₂ ≥ 0, z₃ = 0}` and creating EXACTLY TWO
opposite-sign transverse intersections `(0, ±√(1/2), 0, 0)` with `{z₂ = 0, z₃ = 0}`! -/
theorem fig15_9_diffeo_4d :
    ∃ Φ : Euc4 ≃ₜ Euc4,
      (∀ z, Φ z = fig15_9Shear4D z) ∧
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm ∧
      (∀ z, z ∉ Metric.closedBall (0 : Euc4) 36 → Φ z = z ∧ Φ.symm z = z) ∧
      (∀ (x₁ x₃ : ℝ), Φ (WithLp.toLp 2 ![(0 : ℝ), x₁, 1, x₃]) =
        WithLp.toLp 2 ![(0 : ℝ), x₁, 1 - 2 * Real.smoothTransition (1 - (x₁ ^ 2 + x₃ ^ 2)), x₃]) ∧
      Disjoint (Φ '' {z : Euc4 | z 0 = 0 ∧ z 2 = 1}) {z : Euc4 | z 1 = 0 ∧ 0 ≤ z 2 ∧ z 3 = 0} ∧
      (Φ '' {z : Euc4 | z 0 = 0 ∧ z 2 = 1}) ∩ {z : Euc4 | z 2 = 0 ∧ z 3 = 0} =
        {WithLp.toLp 2 ![(0 : ℝ), fingerRoot, 0, 0], WithLp.toLp 2 ![(0 : ℝ), -fingerRoot, 0, 0]} := by
  have hcut_lip : LipschitzWith (⟨1 / 3, by norm_num⟩ : NNReal) fig15_9Cut2 :=
    lipschitzWith_of_nnnorm_deriv_le (fig15_9Cut2_contDiff.differentiable (by simp))
      (fun t => by change |deriv fig15_9Cut2 t| ≤ 1 / 3; exact abs_deriv_fig15_9Cut2_le t)
  have h1d_bij : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      Function.Bijective (fun t : ℝ => t - 2 * a * fig15_9Cut2 t) := fun a ha0 ha1 => by
    have hcontr : ∀ s t : ℝ, |2 * a * fig15_9Cut2 s - 2 * a * fig15_9Cut2 t| ≤ (2 / 3 : ℝ) * |s - t| := by
      intro s t
      rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
      have h1 : |fig15_9Cut2 s - fig15_9Cut2 t| ≤ (1 / 3 : ℝ) * |s - t| := by
        have h := hcut_lip.dist_le_mul s t
        rw [Real.dist_eq, Real.dist_eq] at h
        exact h
      calc 2 * a * |fig15_9Cut2 s - fig15_9Cut2 t|
          ≤ 2 * 1 * ((1 / 3 : ℝ) * |s - t|) := mul_le_mul (by linarith) h1 (abs_nonneg _) (by norm_num)
        _ = (2 / 3 : ℝ) * |s - t| := by ring
    refine ⟨fun s t hEq => ?_, fun y => ?_⟩
    · have hsub : |s - t| = |2 * a * fig15_9Cut2 s - 2 * a * fig15_9Cut2 t| := by
        congr 1; linarith
      have hle := hcontr s t
      rw [← hsub] at hle
      exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (s - t)]))
    · let T : ℝ → ℝ := fun t => y + 2 * a * fig15_9Cut2 t
      have hTc : ContractingWith (⟨2 / 3, by norm_num⟩ : NNReal) T := by
        refine ⟨NNReal.coe_lt_coe.mp (show (2 / 3 : ℝ) < 1 by norm_num), LipschitzWith.of_dist_le_mul fun s t => ?_⟩
        change |y + 2 * a * fig15_9Cut2 s - (y + 2 * a * fig15_9Cut2 t)| ≤ (2 / 3 : ℝ) * |s - t|
        rw [add_sub_add_left_eq_sub]; exact hcontr s t
      refine ⟨hTc.fixedPoint T, ?_⟩
      have hfp : y + 2 * a * fig15_9Cut2 (hTc.fixedPoint T) = hTc.fixedPoint T := hTc.fixedPoint_isFixedPt
      linarith
  have hbij : Function.Bijective fig15_9Shear4D := by
    refine ⟨fun z₁ z₂ hEq => ?_, fun y => ?_⟩
    · have h0 : z₁ 0 = z₂ 0 := by simpa [fig15_9Shear4D] using congrArg (fun v : Euc4 => v 0) hEq
      have h1 : z₁ 1 = z₂ 1 := by simpa [fig15_9Shear4D] using congrArg (fun v : Euc4 => v 1) hEq
      have h3 : z₁ 3 = z₂ 3 := by simpa [fig15_9Shear4D] using congrArg (fun v : Euc4 => v 3) hEq
      have h2 : z₁ 2 - 2 * Real.smoothTransition (1 - (z₁ 0 ^ 2 + z₁ 1 ^ 2 + z₁ 3 ^ 2)) * fig15_9Cut2 (z₁ 2) =
          z₂ 2 - 2 * Real.smoothTransition (1 - (z₁ 0 ^ 2 + z₁ 1 ^ 2 + z₁ 3 ^ 2)) * fig15_9Cut2 (z₂ 2) := by
        have := congrArg (fun v : Euc4 => v 2) hEq
        simpa [fig15_9Shear4D, h0, h1, h3] using this
      have h2' : z₁ 2 = z₂ 2 :=
        (h1d_bij _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).1 h2
      ext k; fin_cases k <;> assumption
    · obtain ⟨t, ht⟩ := (h1d_bij (Real.smoothTransition (1 - (y 0 ^ 2 + y 1 ^ 2 + y 3 ^ 2)))
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).2 (y 2)
      refine ⟨WithLp.toLp 2 ![y 0, y 1, t, y 3], ?_⟩
      ext k; fin_cases k <;> simp [fig15_9Shear4D, ht]
  have hbij_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ fig15_9Shear4D z) := by
    intro z
    have hdiff := fig15_9Shear4D_contDiff.differentiable (by simp) z
    have hinj : Function.Injective (fderiv ℝ fig15_9Shear4D z) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hproj : ∀ k : Fin 4, k ≠ 2 → (fderiv ℝ fig15_9Shear4D z v) k = v k := fun k hk => by
        have hEq : (fun w : Euc4 => fig15_9Shear4D w k) = fun w => w k := by
          funext w; fin_cases k <;> first | exact False.elim (hk rfl) | rfl
        have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
        have h2 : fderiv ℝ (fun w : Euc4 => fig15_9Shear4D w k) z = EuclideanSpace.proj (𝕜 := ℝ) k := by
          rw [hEq]; exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.fderiv
        have h3 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (h1.symm.trans h2)
        simpa using h3
      have hv0 : v 0 = 0 := by rw [← hproj 0 (by decide), hv]; rfl
      have hv1 : v 1 = 0 := by rw [← hproj 1 (by decide), hv]; rfl
      have hv3 : v 3 = 0 := by rw [← hproj 3 (by decide), hv]; rfl
      have hv_eq : v = v 2 • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
        ext k; fin_cases k <;> simp [EuclideanSpace.single, hv0, hv1, hv3]
      have hd2 : HasDerivAt (fun t : ℝ => fig15_9Shear4D (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2)
          (1 - 2 * Real.smoothTransition (1 - (z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2)) * deriv fig15_9Cut2 (z 2)) 0 := by
        have hEq : (fun t : ℝ => fig15_9Shear4D (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2) =
            fun t => (z 2 + t) - 2 * Real.smoothTransition (1 - (z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2)) * fig15_9Cut2 (z 2 + t) := by
          funext t; simp [fig15_9Shear4D, EuclideanSpace.single]
        rw [hEq]
        have hlin : HasDerivAt (fun t : ℝ => z 2 + t) 1 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (z 2)).fun_add (hasDerivAt_id (0 : ℝ))
        have hcut' := ((fig15_9Cut2_contDiff.differentiable (by simp) (z 2 + 0)).hasDerivAt).comp 0 hlin
        simpa using hlin.fun_sub (hcut'.const_mul (2 * Real.smoothTransition (1 - (z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2))))
      have hline2 : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
          (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)))
      have h0' : z + (0 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) = z := by simp
      have hfd2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt).comp z hdiff.hasFDerivAt
      rw [← h0'] at hfd2
      have hcomp2 := hfd2.comp_hasDerivAt 0 hline2
      rw [h0'] at hcomp2
      have hcomp2' : HasDerivAt (fun t : ℝ => fig15_9Shear4D (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2)
          ((fderiv ℝ fig15_9Shear4D z (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 2) 0 :=
        hcomp2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      have he2_2 : (fderiv ℝ fig15_9Shear4D z (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 2 =
          1 - 2 * Real.smoothTransition (1 - (z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2)) * deriv fig15_9Cut2 (z 2) :=
        hcomp2'.unique hd2
      have hmul0 : v 2 * (1 - 2 * Real.smoothTransition (1 - (z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2)) * deriv fig15_9Cut2 (z 2)) = 0 := by
        have h := congrArg (fun a : Euc4 => a 2) hv
        rw [hv_eq, map_smul] at h
        simpa [he2_2] using h
      have hpos_d : 0 < 1 - 2 * Real.smoothTransition (1 - (z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2)) * deriv fig15_9Cut2 (z 2) := by
        have ha0 := Real.smoothTransition.nonneg (1 - (z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2))
        have ha1 := Real.smoothTransition.le_one (1 - (z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2))
        have hc := abs_le.mp (abs_deriv_fig15_9Cut2_le (z 2))
        nlinarith
      have hv2 : v 2 = 0 := (mul_eq_zero.mp hmul0).resolve_right hpos_d.ne'
      ext k; fin_cases k <;> assumption
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let e : Euc4 ≃ Euc4 := Equiv.ofBijective fig15_9Shear4D hbij
  have he_symm_cd : ContDiff ℝ ∞ e.symm := by
    rw [contDiff_iff_contDiffAt]; intro y
    let z := e.symm y
    have hz_eq : fig15_9Shear4D z = y := e.apply_symm_apply y
    have hcd_z : ContDiffAt ℝ ∞ fig15_9Shear4D z := fig15_9Shear4D_contDiff.contDiffAt
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ fig15_9Shear4D z).toLinearMap (hbij_fd z)).toContinuousLinearEquiv
    have hfd : HasFDerivAt fig15_9Shear4D (L : Euc4 →L[ℝ] Euc4) z := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ fig15_9Shear4D z := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hcd_z.differentiableAt (by simp)).hasFDerivAt
    let ph := hcd_z.toOpenPartialHomeomorph fig15_9Shear4D hfd (by simp)
    have hy_tgt : y ∈ ph.target := by
      rw [← hz_eq]; exact ph.map_source (hcd_z.mem_toOpenPartialHomeomorph_source hfd (by simp))
    have hcd_symm : ContDiffAt ℝ ∞ ph.symm y := by
      have hz_eq' : ph.symm y = z := by
        have hmem := hcd_z.mem_toOpenPartialHomeomorph_source hfd (by simp)
        have h1 : ph z = y := hz_eq; rw [← h1, ph.left_inv hmem]
      exact ph.contDiffAt_symm hy_tgt (by rw [hz_eq']; exact hfd) (by rw [hz_eq']; exact hcd_z)
    have hev : e.symm =ᶠ[𝓝 y] ph.symm := by
      filter_upwards [ph.open_target.mem_nhds hy_tgt] with w hw
      exact e.injective ((e.apply_symm_apply w).trans (ph.right_inv hw).symm)
    exact hcd_symm.congr_of_eventuallyEq hev
  let Φ : Euc4 ≃ₜ Euc4 :=
    { toEquiv := e
      continuous_toFun := fig15_9Shear4D_contDiff.continuous
      continuous_invFun := he_symm_cd.continuous }
  have hΦ_sheet : ∀ (x₁ x₃ : ℝ), Φ (WithLp.toLp 2 ![(0 : ℝ), x₁, 1, x₃]) =
      WithLp.toLp 2 ![(0 : ℝ), x₁, 1 - 2 * Real.smoothTransition (1 - (x₁ ^ 2 + x₃ ^ 2)), x₃] := by
    intro x₁ x₃
    have hc1 : fig15_9Cut2 1 = 1 := fig15_9Cut2_one_of_le (by norm_num)
    change fig15_9Shear4D (WithLp.toLp 2 ![(0 : ℝ), x₁, 1, x₃]) = _
    ext k; fin_cases k <;> simp [fig15_9Shear4D, hc1]
  refine ⟨Φ, fun _ => rfl, fig15_9Shear4D_contDiff, he_symm_cd,
    fun z hz => ⟨fig15_9Shear4D_eq_self_outside hz, by
      calc Φ.symm z = Φ.symm (Φ z) := by rw [show Φ z = z from fig15_9Shear4D_eq_self_outside hz]
        _ = z := Φ.symm_apply_apply z⟩,
    hΦ_sheet, ?_, ?_⟩
  · -- Disjointness from `W = {z 1 = 0 ∧ 0 ≤ z 2 ∧ z 3 = 0}`!
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hz0, hz2⟩, rfl⟩ ⟨hy1, hy2, hy3⟩
    have hz_eq : z = WithLp.toLp 2 ![(0 : ℝ), z 1, 1, z 3] := by
      ext k; fin_cases k <;> simp [hz0, hz2]
    rw [hz_eq, hΦ_sheet] at hy1 hy2 hy3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] at hy1 hy2 hy3
    rw [hy1, hy3] at hy2
    have h1 : (1 : ℝ) - (0 ^ 2 + 0 ^ 2) = 1 := by norm_num
    rw [h1, Real.smoothTransition.one_of_one_le le_rfl] at hy2
    linarith
  · -- Exact intersection with `F = {z 2 = 0 ∧ z 3 = 0}` is `{(0, ±fingerRoot, 0, 0)}`!
    ext y; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨z, ⟨hz0, hz2⟩, rfl⟩, hy2, hy3⟩
      have hz_eq : z = WithLp.toLp 2 ![(0 : ℝ), z 1, 1, z 3] := by
        ext k; fin_cases k <;> simp [hz0, hz2]
      rw [hz_eq, hΦ_sheet] at hy2 hy3 ⊢
      simp only [Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] at hy2 hy3
      rw [hy3] at hy2 ⊢
      have hst : Real.smoothTransition (1 - z 1 ^ 2) = 1 / 2 := by
        have : (1 : ℝ) - (z 1 ^ 2 + 0 ^ 2) = 1 - z 1 ^ 2 := by ring
        rw [this] at hy2; linarith
      have hz1_sq : z 1 ^ 2 = fingerRoot ^ 2 := by
        have := smoothTransition_eq_half_iff.mp hst; rw [fingerRoot_sq]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz1_sq with hpos | hneg
      · left; ext k; fin_cases k
        · rfl
        · exact hpos
        · change 1 - 2 * Real.smoothTransition (1 - (z 1 ^ 2 + 0 ^ 2)) = 0
          rw [hpos, fingerRoot_sq]; norm_num [smoothTransition_half]
        · rfl
      · right; ext k; fin_cases k
        · rfl
        · exact hneg
        · change 1 - 2 * Real.smoothTransition (1 - (z 1 ^ 2 + 0 ^ 2)) = 0
          rw [hneg, neg_sq, fingerRoot_sq]; norm_num [smoothTransition_half]
        · rfl
    · rintro (rfl | rfl)
      · refine ⟨⟨WithLp.toLp 2 ![(0 : ℝ), fingerRoot, 1, 0], ⟨rfl, rfl⟩, ?_⟩, rfl, rfl⟩
        rw [hΦ_sheet]
        have h1 : (1 : ℝ) - (fingerRoot ^ 2 + 0 ^ 2) = 1 / 2 := by rw [fingerRoot_sq]; norm_num
        rw [h1, smoothTransition_half]; ext k; fin_cases k <;> norm_num
      · refine ⟨⟨WithLp.toLp 2 ![(0 : ℝ), -fingerRoot, 1, 0], ⟨rfl, rfl⟩, ?_⟩, rfl, rfl⟩
        rw [hΦ_sheet]
        have h1 : (1 : ℝ) - ((-fingerRoot) ^ 2 + 0 ^ 2) = 1 / 2 := by rw [neg_sq, fingerRoot_sq]; norm_num
        rw [h1, smoothTransition_half]; ext k; fin_cases k <;> norm_num

end Fig15_9PushOff4D

end Poincare4DModern.Core
