import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckDropV2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact disk positioning and exhaustive classification over the corrected dent support.
The combined dent/expansion cutoff is 7/4, not the 99/64 cutoff of its expansion part. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)


section LiftHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (e : OpenPartialHomeomorph M Euc4)
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {U : Set Euc4} (hU : U ⊆ e.target)
    (A : SmoothAmbientIsotopy4D U)

private lemma neckLift_src (p : M) (hp : p ∈ e.source) :
    (A.liftToManifold e he hU).toGlobal.homeo 1 p =
      e.symm (A.toAmbient.homeo 1 (e p)) :=
  DiffTop.extendIsotopyOfChart_apply_source e hU A.toAmbient 1 hp

private lemma neckLift_chart (x : Euc4) (hx : x ∈ e.target) :
    (A.liftToManifold e he hU).toGlobal.homeo 1 (e.symm x) =
      e.symm (A.toAmbient.homeo 1 x) :=
  DiffTop.extendIsotopyOfChart_apply_chart e hU A.toAmbient 1 hx

private lemma neckLift_outside (p : M) (hp : p ∉ e.source) :
    (A.liftToManifold e he hU).toGlobal.homeo 1 p = p :=
  DiffTop.extendIsotopyOfChart_apply_outside e hU A.toAmbient 1
    (fun ⟨x, hx, hxp⟩ => hp (hxp ▸ e.map_target (hU hx)))

private lemma neckLift_fix {K : Set Euc4}
    (hfix : ∀ t x, x ∉ K → A.toAmbient.homeo t x = x)
    (p : M) (hp : p ∉ e.symm '' K) :
    (A.liftToManifold e he hU).toGlobal.homeo 1 p = p := by
  by_cases hps : p ∈ e.source
  · rw [neckLift_src e he hU A p hps, hfix 1 (e p)
      (fun h => hp ⟨e p, h, e.left_inv hps⟩), e.left_inv hps]
  · exact neckLift_outside e he hU A p hps

include hU in
private lemma neckLift_mem_target (x : Euc4) (hx : x ∈ e.target) :
    A.toAmbient.homeo 1 x ∈ e.target := by
  by_contra hn
  have hK := A.toAmbient.exists_compact_support.choose_spec
  have hnotK : A.toAmbient.homeo 1 x ∉ A.toAmbient.exists_compact_support.choose :=
    fun h => hn (hU (hK.1 h))
  have hfx := hK.2.2 1 (A.toAmbient.homeo 1 x) hnotK
  have heq : A.toAmbient.homeo 1 x = x := (A.toAmbient.homeo 1).injective hfx
  exact hn (heq.symm ▸ hx)

private lemma neckLift_comp_one (B : SmoothAmbientIsotopy4D U) (p : M) :
    ((A.comp B).liftToManifold e he hU).toGlobal.homeo 1 p =
      (B.liftToManifold e he hU).toGlobal.homeo 1
        ((A.liftToManifold e he hU).toGlobal.homeo 1 p) := by
  by_cases hp : p ∈ e.source
  · rw [neckLift_src e he hU (A.comp B) p hp,
        neckLift_src e he hU A p hp,
        neckLift_chart e he hU B _ (neckLift_mem_target e hU A _ (e.map_source hp)),
        SmoothAmbientIsotopy4D.comp_apply_one]
  · rw [neckLift_outside e he hU (A.comp B) p hp,
        neckLift_outside e he hU A p hp,
        neckLift_outside e he hU B p hp]

private lemma neckLift_pullback_to_K {K : Set Euc4} (hK : K ⊆ e.target)
    (hfix : ∀ t x, x ∉ K → A.toAmbient.homeo t x = x)
    (p : M) (x : Euc4) (hx : x ∈ K)
    (hEq : (A.liftToManifold e he hU).toGlobal.homeo 1 p = e.symm x) :
    ∃ z ∈ K, e.symm z = p ∧ A.toAmbient.homeo 1 z = x := by
  have hp : p ∈ e.symm '' K := by
    by_contra hnot
    exact hnot ⟨x, hx, hEq.symm.trans (neckLift_fix e he hU A hfix p hnot)⟩
  obtain ⟨z, hz, rfl⟩ := hp
  refine ⟨z, hz, rfl, e.symm.injOn (neckLift_mem_target e hU A z (hK hz)) (hK hx) ?_⟩
  exact (neckLift_chart e he hU A z (hK hz)).symm.trans hEq

end LiftHelpers


/-- A regular local spherical parametrization covers a neighborhood of its central point.
Kept separate from the long isotopy construction to avoid unfolding its concrete
local inverse-function-theorem witness in a large dependent context. -/
private lemma neckLocalParam_inverse_near
    (θ_min : SphereS2) (f : Euc 2 → Euc 2) {r : ℝ} (hr : 0 < r)
    (hf_cd : ContDiffAt ℝ ∞ f 0) (hf_bij : Function.Bijective (fderiv ℝ f 0))
    (hf0 : f 0 = 0) :
    ∃ δ > 0, ∀ θ : SphereS2, dist θ θ_min < δ →
      ∃ u ∈ Metric.closedBall (0 : Euc 2) r,
        sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + f u) = θ.1 := by
  classical
  let L : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ f 0).toLinearMap hf_bij).toContinuousLinearEquiv
  have hfd : HasFDerivAt f (L : Euc 2 →L[ℝ] Euc 2) 0 := by
    have hEq : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ f 0 := ContinuousLinearMap.ext fun _ => rfl
    rw [hEq]
    exact (hf_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hf_cd.toOpenPartialHomeomorph f hfd (by simp)
  have h0_src : (0 : Euc 2) ∈ ph.source := hf_cd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have hph0 : ph (0 : Euc 2) = 0 := hf0
  have h0_tgt : (0 : Euc 2) ∈ ph.target := hph0 ▸ ph.map_source h0_src
  have hphinv0 : ph.symm (0 : Euc 2) = 0 := by
    calc
      ph.symm 0 = ph.symm (ph 0) := congrArg ph.symm hph0.symm
      _ = 0 := ph.left_inv h0_src
  let W_v : Set (Euc 2) := ph.target ∩ ph.symm ⁻¹' Metric.ball 0 r
  have hWv_open : IsOpen W_v :=
    ph.continuousOn_symm.isOpen_inter_preimage ph.open_target Metric.isOpen_ball
  have h0Wv_pre : ph.symm (0 : Euc 2) ∈ Metric.ball 0 r := by
    rw [hphinv0]
    exact Metric.mem_ball_self hr
  have h0_Wv : (0 : Euc 2) ∈ W_v := ⟨h0_tgt, h0Wv_pre⟩
  let H₀ : Set SphereS2 := {θ | if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2}
  let g : SphereS2 → Euc 2 := fun θ => sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min
  have hH₀_open : IsOpen H₀ := by
    dsimp only [H₀]
    split_ifs
    · exact isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
    · exact isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
  have hg : ContinuousOn g H₀ := fun θ hθ => by
    have hθ' : if 0 ≤ θ_min.1 2 then -1 < θ.1 2 else θ.1 2 < 1 := by
      change (if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2) at hθ
      split_ifs at hθ ⊢ <;> linarith
    exact (((contDiffAt_neckSlideSphereLocalInv4D hθ').continuousAt.comp
      continuous_subtype_val.continuousAt).sub continuousAt_const).continuousWithinAt
  let H : Set SphereS2 := H₀ ∩ g ⁻¹' W_v
  have hH_open : IsOpen H := hg.isOpen_inter_preimage hH₀_open hWv_open
  have hθm_H₀ : θ_min ∈ H₀ := by
    change if 0 ≤ θ_min.1 2 then -1 / 2 < θ_min.1 2 else θ_min.1 2 < 1 / 2
    split_ifs <;> linarith
  have hg0 : g θ_min = 0 := by dsimp only [g]; rw [sphereLocalInv4D_self, sub_self]
  have hθm_H : θ_min ∈ H := ⟨hθm_H₀, show g θ_min ∈ W_v by rw [hg0]; exact h0_Wv⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hH_open θ_min hθm_H
  refine ⟨δ, hδ_pos, fun θ hθ => ?_⟩
  have hHt : θ ∈ H₀ ∧ g θ ∈ W_v := hδ_sub hθ
  let v := g θ
  have hv : v ∈ ph.target ∧ ph.symm v ∈ Metric.ball 0 r := hHt.2
  let u := ph.symm v
  refine ⟨u, Metric.ball_subset_closedBall hv.2, ?_⟩
  have hfu : f u = v := ph.right_inv hv.1
  have hh : sphereLocalCoord4D θ_min + f u = sphereLocalInv4D θ_min θ.1 := by
    rw [hfu]
    dsimp only [v, g]
    abel
  rw [hh]
  apply sphereLocalParam4D_sphereLocalInv4D θ_min θ.2
  have hθ0 := hHt.1
  change (if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2) at hθ0
  split_ifs at hθ0 ⊢ <;> linarith

private lemma neck_norm_sq_two (z : Euc 2) : z 0 ^ 2 + z 1 ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

set_option maxHeartbeats 1200000 in
/-- The final classification is purely a pullback through the isolated planar
expansion and bounded coordinate drop. The input maps and support are abstracted
to keep the analytic proof independent of the earlier isotopy construction. -/
private lemma neckDrop_classification
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (e : OpenPartialHomeomorph M Euc4)
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {R_big : ℝ} (he_tgt : e.target = beltAnnDomOf R_big) (hR : 2 < R_big)
    (F : SphereS2 → M) (θ_min : SphereS2) (h_1 : Euc 2 → Euc 2)
    (x_min : Euc4) (hminlo : (111 / 64 : ℝ) < x_min 2) (hminhi : x_min 2 ≤ 7 / 4)
    (r_disc : ℝ) (hdisc_small : r_disc ≤ 1 / 256) {r_disc' r_far6 : ℝ}
    (hr_pos : 0 < r_disc') (hr_le : r_disc' ≤ r_disc) (hr_small : r_disc' ≤ 1 / 256)
    (hr_far : r_disc' ≤ r_far6 / 4) (δ_m : ℝ)
    (hInv : ∀ θ : SphereS2, dist θ θ_min < δ_m →
      ∃ u ∈ Metric.closedBall (0 : Euc 2) r_disc,
        sphereLocalParam4D θ_min (h_1 u) = θ.1)
    (hNear : ∀ (θ : SphereS2) (x : Euc4),
      x ∈ Metric.ball (WithLp.toLp 2 ![0, 0, x_min 2, 0]) r_far6 →
      F θ = e.symm x → dist θ θ_min < δ_m)
    (hDisc : ∀ u ∈ Metric.closedBall (0 : Euc 2) r_disc,
      F ⟨sphereLocalParam4D θ_min (h_1 u), sphereLocalParam4D_mem_sphere θ_min (h_1 u)⟩ =
        e.symm (WithLp.toLp 2 ![u 0, u 1, x_min 2, 0]))
    (hMin : ∀ (θ : SphereS2) (x : Euc4), x ∈ beltAnnDomOf R_big →
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 → F θ = e.symm x → x_min 2 ≤ x 2)
    (K : Set Euc4) (hK : K ⊆ beltAnnDomOf R_big)
    (hKr : ∀ x ∈ K, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4)
    (Φ_exp Φ_drop2 : SmoothAmbientIsotopy4D (beltAnnDomOf R_big))
    (hExp : ∀ (u₀ u₁ a b : ℝ), u₀ ^ 2 + u₁ ^ 2 ≤ r_disc' ^ 2 →
      |a - x_min 2| ≤ r_disc' / 4 → |b| ≤ r_disc' / 4 →
      Φ_exp.toAmbient.homeo 1 (WithLp.toLp 2 ![u₀, u₁, a, b]) =
        WithLp.toLp 2 ![(3 / 32 / r_disc') * u₀, (3 / 32 / r_disc') * u₁, a, b])
    (hExpOther : ∀ x : Euc4, (Φ_exp.toAmbient.homeo 1 x) 2 = x 2 ∧
      (Φ_exp.toAmbient.homeo 1 x) 3 = x 3)
    (H : Euc4 → ℝ)
    (hH_bd : ∀ x, 13 / 8 - x_min 2 ≤ H x ∧ H x ≤ 0)
    (hH_zero01 : ∀ x : Euc4, (3 / 32 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 → H x = 0)
    (hH_zero3 : ∀ x : Euc4, (r_disc' / 4) ^ 2 ≤ x 3 ^ 2 → H x = 0)
    (hH_flat : ∀ x : Euc4, x 3 = 0 → x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 →
      H x = 13 / 8 - x_min 2)
    (hDropPush : ∀ x : Euc4,
      (∀ s ∈ Set.Icc (0 : ℝ) 1, 13 / 8 ≤ x 2 + s * H x ∧ x 2 + s * H x ≤ x_min 2) →
      Φ_drop2.toAmbient.homeo 1 x = x + H x • EuclideanSpace.single (2 : Fin 4) 1)
    (hDropOut : ∀ t (x : Euc4),
      ((1 / 8 : ℝ) ^ 2 < (∑ i : Fin 4, if i = (2 : Fin 4) then 0 else (x i) ^ 2) ∨
        x 2 < 103 / 64 ∨ x_min 2 + r_disc' / 4 < x 2) →
      Φ_drop2.toAmbient.homeo t x = x)
    (hDropOther : ∀ (x : Euc4) (i : Fin 4), i ≠ 2 → (Φ_drop2.toAmbient.homeo 1 x) i = x i)
    (hDropBd : ∀ x : Euc4, x 2 + min 0 (H x) ≤ (Φ_drop2.toAmbient.homeo 1 x) 2 ∧
      (Φ_drop2.toAmbient.homeo 1 x) 2 ≤ x 2 + max 0 (H x))
    (hfix : ∀ t x, x ∉ K → (Φ_exp.comp Φ_drop2).toAmbient.homeo t x = x)
    (θ : SphereS2) (x : Euc4) (hx : x ∈ beltAnnDomOf R_big)
    (hx74 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2)
    (hHit : ((Φ_exp.comp Φ_drop2).liftToManifold e he (by rw [he_tgt])).toGlobal.homeo 1
      (F θ) = e.symm x) :
    (∃ u ∈ Metric.closedBall (0 : Euc 2) (1 / 16),
      θ.1 = sphereLocalParam4D θ_min (h_1 ((r_disc' / (3 / 32)) • u)) ∧
      x = WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) ∨
      ((13 / 8 : ℝ) ≤ x 2 ∧
        ((1 / 16 : ℝ)^2 < x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ∨ 105 / 64 < x 2)) := by
  classical
  let scale : ℝ := r_disc' / (3 / 32)
  let c_sh3 : Euc4 := WithLp.toLp 2 ![0, 0, x_min 2, 0]
  by_cases hxK : x ∈ K
  · obtain ⟨z, hzK, hzF, hImg⟩ := neckLift_pullback_to_K e he
      (by rw [he_tgt]) (Φ_exp.comp Φ_drop2) (by rw [he_tgt]; exact hK)
      hfix (F θ) x hxK hHit
    have hzT : z ∈ e.target := by rw [he_tgt]; exact hK hzK
    have hz_ge : x_min 2 ≤ z 2 := hMin θ z (hK hzK) (hKr z hzK) hzF.symm
    rw [SmoothAmbientIsotopy4D.comp_apply_one] at hImg
    let w := Φ_exp.toAmbient.homeo 1 z
    have hw2 : w 2 = z 2 := (hExpOther z).1
    have hw3 : w 3 = z 3 := (hExpOther z).2
    have hw_ge : x_min 2 ≤ w 2 := hw2 ▸ hz_ge
    have hx0 : x 0 = w 0 := by rw [← hImg]; exact hDropOther w 0 (by decide)
    have hx1 : x 1 = w 1 := by rw [← hImg]; exact hDropOther w 1 (by decide)
    have hx3 : x 3 = w 3 := by rw [← hImg]; exact hDropOther w 3 (by decide)
    have hx2_ge : (13 / 8 : ℝ) ≤ x 2 := by
      have hbd := (hDropBd w).1
      rw [hImg, min_eq_right (hH_bd w).2] at hbd
      linarith [(hH_bd w).1]
    by_cases hact : w 0 ^ 2 + w 1 ^ 2 ≤ (3 / 32 : ℝ)^2 ∧
      |w 3| ≤ r_disc' / 4 ∧ w 2 ≤ x_min 2 + r_disc' / 4
    · let u₀ : ℝ := scale * w 0
      let u₁ : ℝ := scale * w 1
      let pre : Euc4 := WithLp.toLp 2 ![u₀, u₁, w 2, w 3]
      have hpre_sq : u₀ ^ 2 + u₁ ^ 2 ≤ r_disc' ^ 2 := by
        dsimp only [u₀, u₁, scale]
        calc
          (r_disc' / (3 / 32) * w 0)^2 + (r_disc' / (3 / 32) * w 1)^2 =
              (r_disc' / (3 / 32))^2 * (w 0^2 + w 1^2) := by ring
          _ ≤ (r_disc' / (3 / 32))^2 * (3 / 32)^2 :=
              mul_le_mul_of_nonneg_left hact.1 (sq_nonneg _)
          _ = r_disc'^2 := by ring
      have hexp_pre : Φ_exp.toAmbient.homeo 1 pre = w := by
        dsimp only [pre]
        rw [hExp u₀ u₁ (w 2) (w 3) hpre_sq
          (abs_le.mpr ⟨by linarith, by linarith [hact.2.2]⟩) hact.2.1]
        ext i; fin_cases i
        · simp [u₀, scale] <;> field_simp [hr_pos.ne']
        · simp [u₁, scale] <;> field_simp [hr_pos.ne']
        · rfl
        · rfl
      have hz_eq : z = pre := (Φ_exp.toAmbient.homeo 1).injective hexp_pre.symm
      have hz_ball : z ∈ Metric.ball c_sh3 r_far6 := by
        rw [Metric.mem_ball, dist_eq_norm, hz_eq]
        have hsq : ‖pre - c_sh3‖^2 = (u₀^2 + u₁^2) + (w 2 - x_min 2)^2 + w 3^2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp [pre, c_sh3, Real.norm_eq_abs, sq_abs] <;> ring
        have habs2 : |w 2 - x_min 2| ≤ r_disc' / 4 :=
          abs_le.mpr ⟨by linarith, by linarith [hact.2.2]⟩
        have h2s : (w 2 - x_min 2)^2 ≤ (r_disc' / 4)^2 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (w 2 - x_min 2)]
        have h3s : (w 3)^2 ≤ (r_disc' / 4)^2 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (w 3), hact.2.1]
        have hrfar_pos : 0 < r_far6 := by linarith
        have hrsq : r_disc'^2 ≤ (r_far6 / 4)^2 := by nlinarith
        have hlt_sq : ‖pre - c_sh3‖^2 < r_far6^2 := by
          nlinarith [sq_pos_of_pos hrfar_pos]
        nlinarith [norm_nonneg (pre - c_sh3)]
      have hθ_near := hNear θ z hz_ball hzF.symm
      obtain ⟨u, hu, hθu⟩ := hInv θ hθ_near
      have hθ_sub : θ = ⟨sphereLocalParam4D θ_min (h_1 u), sphereLocalParam4D_mem_sphere θ_min (h_1 u)⟩ :=
        Subtype.ext hθu.symm
      -- The isolated point has the exact flat parameter.  The point is in the chart
      -- whenever its coordinates equal the pre-image just computed.
      let p : Euc4 := WithLp.toLp 2 ![u 0, u 1, x_min 2, 0]
      have hF_flat : F θ = e.symm p := by rw [hθ_sub]; exact hDisc u hu
      -- The inverse function theorem produces u in r_disc, which is ≤ 1/256.
      -- This bound is supplied separately below by hdisc_small.
      have hpT : p ∈ e.target := by
        rw [he_tgt]
        have hun : ‖u‖ ≤ (1 / 256 : ℝ) := (mem_closedBall_zero_iff.mp hu).trans hdisc_small
        have hsq := neck_norm_sq_two u
        refine ⟨?_, ?_, ?_⟩
        · change (1 / 4 : ℝ) < u 0^2 + u 1^2 + x_min 2^2
          nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        · change u 0^2 + u 1^2 + x_min 2^2 < R_big^2
          nlinarith [norm_nonneg u]
        · change |(0 : ℝ)| < Real.pi / 2
          rw [abs_zero]
          positivity
      have hz_flat : z = p := e.symm.injOn hzT hpT (hzF.trans hF_flat)
      have hw2eq : w 2 = x_min 2 := by rw [hw2, hz_flat]; rfl
      have hw3eq : w 3 = 0 := by rw [hw3, hz_flat]; rfl
      by_cases h16 : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 16 : ℝ)^2
      · left
        let v : Euc 2 := WithLp.toLp 2 ![x 0, x 1]
        have hv : v ∈ Metric.closedBall (0 : Euc 2) (1 / 16) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hsq := neck_norm_sq_two v
          change x 0 ^ 2 + x 1 ^ 2 = ‖v‖ ^ 2 at hsq
          nlinarith [norm_nonneg v]
        have hu_eq : u = scale • v := by
          ext i; fin_cases i
          · have h0 := congrArg (fun q : Euc4 => q 0) (hz_flat.symm.trans hz_eq)
            simpa [p, pre, u₀, v, hx0, PiLp.smul_apply, smul_eq_mul] using h0
          · have h1 := congrArg (fun q : Euc4 => q 1) (hz_flat.symm.trans hz_eq)
            simpa [p, pre, u₁, v, hx1, PiLp.smul_apply, smul_eq_mul] using h1
        have hH : H w = 13 / 8 - x_min 2 := hH_flat w hw3eq (by rwa [← hx0, ← hx1])
        have hx_eq : x = w + (13 / 8 - x_min 2) • EuclideanSpace.single (2 : Fin 4) 1 := by
          rw [← hImg, ← hH]
          exact hDropPush w (fun s hs => by
            rw [hw2eq, hH]
            constructor <;> nlinarith [hs.1, hs.2])
        refine ⟨v, hv, ?_, ?_⟩
        · rw [← hu_eq, hθu]
        · rw [hx_eq]
          ext i; fin_cases i <;>
            simp [v, hx0, hx1, hw2eq, hw3eq, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
      · push Not at h16
        right
        exact ⟨hx2_ge, Or.inl (by nlinarith [sq_nonneg (x 3)])⟩
    · have hx2eq : x 2 = w 2 := by
        by_cases hhi : x_min 2 + r_disc' / 4 < w 2
        · rw [← hImg, hDropOut 1 w (Or.inr (Or.inr hhi))]
        · push Not at hhi
          have hH_zero : H w = 0 := by
            by_cases h01 : w 0 ^ 2 + w 1 ^ 2 ≤ (3 / 32 : ℝ)^2
            · have h3 : r_disc' / 4 < |w 3| := by
                by_contra h3
                exact hact ⟨h01, le_of_not_gt h3, hhi⟩
              apply hH_zero3
              rw [← sq_abs (w 3)]
              exact (sq_le_sq₀ (by positivity) (abs_nonneg (w 3))).mpr h3.le
            · exact hH_zero01 _ (le_of_not_ge h01)
          have hbd := hDropBd w
          rw [hImg, hH_zero, min_self, max_self, add_zero] at hbd
          linarith
      right
      exact ⟨by linarith, Or.inr (by linarith)⟩
  · have hfix_x : ((Φ_exp.comp Φ_drop2).liftToManifold e he (by rw [he_tgt])).toGlobal.homeo 1
        (e.symm x) = e.symm x := by
      rw [neckLift_chart e he (by rw [he_tgt]) (Φ_exp.comp Φ_drop2) x (by rwa [he_tgt]),
        hfix 1 x hxK]
    have hEq : F θ = e.symm x :=
      (((Φ_exp.comp Φ_drop2).liftToManifold e he (by rw [he_tgt])).toGlobal.homeo 1).injective
        (hHit.trans hfix_x.symm)
    have hx_ge : x_min 2 ≤ x 2 := hMin θ x hx (by nlinarith) hEq
    right
    exact ⟨by linarith, Or.inr (by linarith)⟩

set_option maxHeartbeats 2200000 in
/-- **Theorem B (`exists_push2_in_extendedBelt_4d_v2`)**:
Inside the single extended belt chart `e_big` (`target = beltAnnDomOf R_big`, `2 < y_min < R_big`),
drops `q_min = (0, 0, y_min, 0)` to `(0, 0, 7/4, 0)`, takes the global `x₂`-minimum `x_min`, straightens
while preserving `x_min 2 ≤ x 2`, adjusts orientation via optional `smoothGivensRot4D 0 3 π` (fixing `x 2`),
horizontally centers `(x_min 0, x_min 1, x_min 2, x_min 3) ↦ (0, 0, x_min 2, 0)` (fixing `x 2`),
expands the isolated flat disc radially to `3/32`, and drops `x₀² + x₁² ≤ (1/16)²` down to `x₂ = 13/8` —
supported strictly inside `{x ∈ beltAnnDomOf R_big | x 2 ≥ 5 / 4 ∧ |x 3| ≤ 1 / 4}`! -/
theorem exists_push2_in_extendedBelt_4d_v2
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (att_a : AnnularCInfFramedSphere M ∅)
    (ha_inj : Function.Injective att_a.framing) (ha_reg : att_a.IsRegular)
    (Ψ_1 : ManifoldSmoothIsotopy4D M) (pos : Bool)
    (e_big : OpenPartialHomeomorph M Euc4)
    (he_big : e_big ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {R_big y_min : ℝ} (hy_gt2 : 2 < y_min) (hR_gt : y_min < R_big)
    (he_tgt : e_big.target = beltAnnDomOf R_big)
    (hq_hit : e_big.symm (WithLp.toLp 2 ![0, 0, y_min, 0]) ∈ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
    (hA3_out2 : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 →
      e_big.symm x ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
    (hA3_ray : ∀ y : ℝ, 2 ≤ y → y < y_min →
      e_big.symm (WithLp.toLp 2 ![0, 0, y, 0]) ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core) :
    let sp : SphereS2 := ⟨WithLp.toLp 2 ![0, 0, -1], by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]⟩
    ∃ (Φ_2 : SmoothAmbientIsotopy4D (beltAnnDomOf R_big)) (K_2_euc : Set Euc4)
      (θ_min : SphereS2) (h_cap : Euc 2 → Euc 2),
      IsCompact K_2_euc ∧ K_2_euc ⊆ beltAnnDomOf R_big ∧
      (∀ x ∈ K_2_euc, (5 / 4 : ℝ) ≤ x 2 ∧ |x 3| ≤ 1 / 4) ∧
      (∀ t x, x ∉ K_2_euc → Φ_2.toAmbient.homeo t x = x) ∧
      ContDiffOn ℝ ∞ h_cap (Metric.ball 0 (3 / 32)) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) (1 / 16),
        let p_u := Ψ_1.toGlobal.homeo 1 (att_a.core ⟨sphereLocalParam4D θ_min (h_cap u),
          sphereLocalParam4D_mem_sphere θ_min (h_cap u)⟩)
        (Φ_2.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 p_u =
          e_big.symm (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0])) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), Function.Bijective (fderiv ℝ h_cap u)) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
        (if 0 ≤ θ_min.1 2 then -1 / 2 < sphereLocalParam4D θ_min (h_cap u) 2
         else sphereLocalParam4D θ_min (h_cap u) 2 < 1 / 2) ∧
        sphereLocalInv4D θ_min (sphereLocalParam4D θ_min (h_cap u)) = h_cap u) ∧
      (0 < LinearMap.det (fderiv ℝ (fun v => sphereLocalInv4D sp (capRayMap v)) 0).toLinearMap *
           LinearMap.det (fderiv ℝ h_cap 0).toLinearMap ↔ pos = true) ∧
      (∀ (θ : SphereS2) (x : Euc4), x ∈ beltAnnDomOf R_big →
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 → |x 3| ≤ Real.pi / 4 →
        (Φ_2.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1
          (Ψ_1.toGlobal.homeo 1 (att_a.core θ)) = e_big.symm x →
        (∃ u ∈ Metric.closedBall (0 : Euc 2) (1 / 16),
          θ.1 = sphereLocalParam4D θ_min (h_cap u) ∧ x = WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) ∨
        ((13 / 8 : ℝ) ≤ x 2 ∧ ((1 / 16 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ∨ 105 / 64 < x 2))) := by
  classical
  intro sp
  obtain ⟨Φ_drop1, K_drop1, x_min, θ_min, r_f, r_st,
    hKdrop1_cpt, hKdrop1_sub, hKdrop1_geom, hdrop1_fix,
    hxmin_tr, hxmin_lo, hxmin_hi, hθmin_eq, hA4_min,
    hrf_pos, hrst_pos, hrst_le, hf4_cd, hf4_0, hf4_inj, hf4_min, hf4_horz, hf4_closed,
    hf4_good, hA4_near⟩ :=
    exists_push2_drop1_min_4d att_a ha_inj ha_reg Ψ_1 e_big he_big hy_gt2 hR_gt he_tgt hq_hit hA3_out2 hA3_ray
  let Ψ_drop1 : ManifoldSmoothIsotopy4D M := Φ_drop1.liftToManifold e_big he_big (by rw [he_tgt])
  let A_3 : Set M := Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core
  let A_4 : Set M := Ψ_drop1.toGlobal.homeo 1 '' A_3
  let f_4 : Euc 2 → Euc4 := fun z =>
    e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
      (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))))
  have hxmin_abs0 : |x_min 0| ≤ 1 / 256 := by
    have : x_min 0 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x_min 1), sq_nonneg (x_min 3)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (x_min 0)]
  have hxmin_abs1 : |x_min 1| ≤ 1 / 256 := by
    have : x_min 1 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x_min 0), sq_nonneg (x_min 3)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (x_min 1)]
  have hxmin_abs3 : |x_min 3| ≤ 1 / 256 := by
    have : x_min 3 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x_min 0), sq_nonneg (x_min 1)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (x_min 3)]
  -- Shared compact support box `K_inner` containing Steps 3–7:
  let K_inner : Set Euc4 := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 ∧ 5 / 4 ≤ x 2 ∧ |x 3| ≤ 1 / 4}
  have hKinner_sub : K_inner ⊆ beltAnnDomOf R_big := fun x ⟨h1, h2, h3⟩ =>
    ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)], by nlinarith, by linarith [Real.two_le_pi]⟩
  have hKinner_cpt : IsCompact K_inner := by
    have hcl : IsClosed K_inner :=
      (isClosed_le ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
        ((PiLp.continuous_apply 2 _ 2).pow 2)) continuous_const).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ 3).abs continuous_const))
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun x ⟨h1, _, h3⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + x 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs] <;> ring
    have h3s : x 3 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 3)]
    nlinarith [norm_nonneg x]
  have hball_st_K : Metric.closedBall x_min r_st ⊆ K_inner := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have h0 : |x 0 - x_min 0| ≤ r_st := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - x_min) 0).trans hx
    have h1 : |x 1 - x_min 1| ≤ r_st := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - x_min) 1).trans hx
    have h2 : |x 2 - x_min 2| ≤ r_st := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - x_min) 2).trans hx
    have h3 : |x 3 - x_min 3| ≤ r_st := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - x_min) 3).trans hx
    have hx0 : |x 0| ≤ 9 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp h0).1, (abs_le.mp hxmin_abs0).1], by linarith [(abs_le.mp h0).2, (abs_le.mp hxmin_abs0).2]⟩
    have hx1 : |x 1| ≤ 9 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, (abs_le.mp hxmin_abs1).1], by linarith [(abs_le.mp h1).2, (abs_le.mp hxmin_abs1).2]⟩
    have hx3 : |x 3| ≤ 9 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp h3).1, (abs_le.mp hxmin_abs3).1], by linarith [(abs_le.mp h3).2, (abs_le.mp hxmin_abs3).2]⟩
    have hx2_lo : 5 / 4 ≤ x 2 := by linarith [(abs_le.mp h2).1]
    have hx2_hi : x 2 ≤ 57 / 32 := by linarith [(abs_le.mp h2).2]
    have hx0s : x 0 ^ 2 ≤ (9 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 0)]
    have hx1s : x 1 ^ 2 ≤ (9 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    exact ⟨by nlinarith, hx2_lo, by linarith⟩
  -- Step 3: `x₂`-lower-bound-preserving straightening `Φ_st` at `x_min`!
  obtain ⟨Φ_st, r_fl, r₀, h_st, hr₀_pos, hr₀_lt_fl, hrfl_le_st, hst_out, hhst_cd, hhst0,
    hhst_in, hhst_bij, hst_flat, hst_min⟩ :=
    exists_local_surface_straighten_fix_x2_4d (U := beltAnnDomOf R_big) x_min hrst_pos
      (hball_st_K.trans hKinner_sub) hrf_pos f_4 hf4_cd hf4_0 hf4_inj hf4_min hf4_horz hf4_closed
  have hst_fixK : ∀ t x, x ∉ K_inner → Φ_st.toAmbient.homeo t x = x := fun t x hx =>
    hst_out t x (by by_contra hle; push Not at hle; exact hx (hball_st_K (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))))
  -- Step 4: Optional `smoothGivensRot4D (0 : Fin 4) 3 Real.pi` at `x_min` (radius `r₀ / 2`), FIXING `x 2`!
  let σ : Euc 2 → Euc 2 := fun v => sphereLocalInv4D sp (capRayMap v)
  have hσ_det0_ne : LinearMap.det (fderiv ℝ σ 0).toLinearMap ≠ 0 :=
    (Poincare4DModern.DiffTop.det_ne_zero_iff_bijective _).mpr (capRayMap_coord_smooth_and_bijective.2 0 (Metric.mem_ball_self (by norm_num)))
  have hhst_det0_ne : LinearMap.det (fderiv ℝ h_st 0).toLinearMap ≠ 0 :=
    (Poincare4DModern.DiffTop.det_ne_zero_iff_bijective _).mpr (hhst_bij 0 (Metric.mem_closedBall_self hr₀_pos.le))
  let useFlip : Bool := decide ((0 < LinearMap.det (fderiv ℝ σ 0).toLinearMap *
    LinearMap.det (fderiv ℝ h_st 0).toLinearMap) ≠ (pos = true))
  have hball_fl_sub : Metric.closedBall x_min (r₀ / 2) ⊆ beltAnnDomOf R_big := fun x hx =>
    hKinner_sub (hball_st_K (Metric.mem_closedBall.mpr (le_trans (Metric.mem_closedBall.mp hx) (by linarith))))
  let Φ_flip : SmoothAmbientIsotopy4D (beltAnnDomOf R_big) :=
    if useFlip then smoothGivensRot4D (by decide : (0 : Fin 4) ≠ 3) Real.pi x_min (r := r₀ / 2) (by positivity) hball_fl_sub
    else SmoothAmbientIsotopy4D.refl (beltAnnDomOf R_big)
  have hflip_fixK : ∀ t x, x ∉ K_inner → Φ_flip.toAmbient.homeo t x = x := fun t x hx => by
    dsimp only [Φ_flip]; split_ifs
    · exact smoothGivensRot4D_apply_outer (by decide) Real.pi x_min (by positivity) hball_fl_sub t x (by
        by_contra hlt; push Not at hlt
        exact hx (hball_st_K (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))))
    · rfl
  have hflip_x2 : ∀ x, (Φ_flip.toAmbient.homeo 1 x) 2 = x 2 := fun x => by
    dsimp only [Φ_flip]; split_ifs
    · exact smoothGivensRot4D_apply_other (by decide) Real.pi x_min (by positivity) hball_fl_sub 1 x (by decide) (by decide)
    · rfl
  let flip2 : Euc 2 →L[ℝ] Euc 2 := reflectX0Euc2CLEStep2.toContinuousLinearMap
  have hflip2_det : LinearMap.det flip2.toLinearMap = -1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b]
    have hM : LinearMap.toMatrix b b flip2.toLinearMap = Matrix.diagonal ![(-1 : ℝ), 1] := by
      ext i j
      dsimp only [b]
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      have hkj : (EuclideanSpace.basisFun (Fin 2) ℝ) j = EuclideanSpace.single j (1 : ℝ) := by
        ext k; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      rw [hkj]
      fin_cases i <;> fin_cases j <;> simp [flip2, reflectX0Euc2CLEStep2, EuclideanSpace.single]
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hflip2_norm : ∀ u : Euc 2, ‖flip2 u‖ = ‖u‖ :=
    reflectX0Euc2CLEStep2_norm
  have hflip2_bij : Function.Bijective flip2 := reflectX0Euc2CLEStep2.bijective
  let h_raw : Euc 2 → Euc 2 := fun u => h_st (if useFlip then flip2 u else u)
  let h_1 : Euc 2 → Euc 2 := fun u => sphereLocalCoord4D θ_min + h_raw u
  have hstf_flat : ∀ u ∈ Metric.closedBall (0 : Euc 2) (r₀ / 4),
      (Φ_st.comp Φ_flip).toAmbient.homeo 1 (f_4 (h_raw u)) = x_min + WithLp.toLp 2 ![u 0, u 1, 0, 0] := fun u hu => by
    rw [SmoothAmbientIsotopy4D.comp_apply_one]
    have hnu : ‖u‖ ≤ r₀ / 4 := by simpa using hu
    have hfu_le : ‖(if useFlip then flip2 u else u)‖ ≤ r₀ := by split_ifs; rw [hflip2_norm]; linarith; linarith
    rw [hst_flat _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hfu_le)]
    dsimp only [Φ_flip]; split_ifs with hfl
    · have hnorm_in : ‖(x_min + WithLp.toLp 2 ![(flip2 u) 0, (flip2 u) 1, 0, 0]) - x_min‖ ≤ (r₀ / 2) / 2 := by
        rw [add_sub_cancel_left]
        have hsq : ‖(WithLp.toLp 2 ![(flip2 u) 0, (flip2 u) 1, 0, 0] : Euc4)‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [flip2, reflectX0Euc2CLEStep2, Real.norm_eq_abs, sq_abs]
        have hEq : ‖(WithLp.toLp 2 ![(flip2 u) 0, (flip2 u) 1, 0, 0] : Euc4)‖ = ‖u‖ := by
          nlinarith [norm_nonneg (WithLp.toLp 2 ![(flip2 u) 0, (flip2 u) 1, 0, 0] : Euc4), norm_nonneg u]
        linarith
      rw [smoothGivensRot4D_apply_inner (by decide) Real.pi x_min (by positivity) hball_fl_sub hnorm_in, add_sub_cancel_left]
      congr 1; ext i; fin_cases i <;> simp [givensRot4D, flip2, reflectX0Euc2CLEStep2, Real.cos_pi, Real.sin_pi]
    · rfl
  -- Step 5: 3 horizontal shifts (`dir = 0, 1, 3`) moving `x_min ↦ (0, 0, x_min 2, 0)` while FIXING `x 2`!
  let c_sh0 : Euc4 := WithLp.toLp 2 ![0, x_min 1, x_min 2, x_min 3]
  let c_sh1 : Euc4 := WithLp.toLp 2 ![0, 0, x_min 2, x_min 3]
  let c_sh3 : Euc4 := WithLp.toLp 2 ![0, 0, x_min 2, 0]
  have hsh0_K : {x : Euc4 | (∑ i : Fin 4, if i = (0 : Fin 4) then (0 : ℝ) else (x i - c_sh0 i) ^ 2) ≤ (1 / 16 : ℝ) ^ 2 ∧
      -(1 / 16 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 16} ⊆ K_inner := fun x ⟨htr, hlo, hhi⟩ => by
    rw [Fin.sum_univ_four] at htr; simp [c_sh0] at htr
    have hx1 : |x 1 - x_min 1| ≤ 1 / 16 := by
      have : (x 1 - x_min 1) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 2 - x_min 2), sq_nonneg (x 3 - x_min 3)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 1 - x_min 1)]
    have hx2 : |x 2 - x_min 2| ≤ 1 / 16 := by
      have : (x 2 - x_min 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 1 - x_min 1), sq_nonneg (x 3 - x_min 3)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 2 - x_min 2)]
    have hx3 : |x 3 - x_min 3| ≤ 1 / 16 := by
      have : (x 3 - x_min 3) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 1 - x_min 1), sq_nonneg (x 2 - x_min 2)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 3 - x_min 3)]
    have hx1a : |x 1| ≤ 17 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp hx1).1, (abs_le.mp hxmin_abs1).1], by linarith [(abs_le.mp hx1).2, (abs_le.mp hxmin_abs1).2]⟩
    have hx3a : |x 3| ≤ 17 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp hx3).1, (abs_le.mp hxmin_abs3).1], by linarith [(abs_le.mp hx3).2, (abs_le.mp hxmin_abs3).2]⟩
    have hx0s : x 0 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
    have hx1s : x 1 ^ 2 ≤ (17 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    exact ⟨by nlinarith [(abs_le.mp hx2).1, (abs_le.mp hx2).2], by linarith [(abs_le.mp hx2).1], by linarith⟩
  have hsh1_K : {x : Euc4 | (∑ i : Fin 4, if i = (1 : Fin 4) then (0 : ℝ) else (x i - c_sh1 i) ^ 2) ≤ (1 / 16 : ℝ) ^ 2 ∧
      -(1 / 16 : ℝ) ≤ x 1 ∧ x 1 ≤ 1 / 16} ⊆ K_inner := fun x ⟨htr, hlo, hhi⟩ => by
    rw [Fin.sum_univ_four] at htr; simp [c_sh1] at htr
    have hx2 : |x 2 - x_min 2| ≤ 1 / 16 := by
      have : (x 2 - x_min 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 3 - x_min 3)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 2 - x_min 2)]
    have hx3 : |x 3 - x_min 3| ≤ 1 / 16 := by
      have : (x 3 - x_min 3) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2 - x_min 2)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 3 - x_min 3)]
    have hx3a : |x 3| ≤ 17 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp hx3).1, (abs_le.mp hxmin_abs3).1], by linarith [(abs_le.mp hx3).2, (abs_le.mp hxmin_abs3).2]⟩
    have hx0s : x 0 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 2 - x_min 2), sq_nonneg (x 3 - x_min 3)]
    have hx1s : x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
    exact ⟨by nlinarith [(abs_le.mp hx2).1, (abs_le.mp hx2).2], by linarith [(abs_le.mp hx2).1], by linarith⟩
  have hsh3_K : {x : Euc4 | (∑ i : Fin 4, if i = (3 : Fin 4) then (0 : ℝ) else (x i - c_sh3 i) ^ 2) ≤ (1 / 16 : ℝ) ^ 2 ∧
      -(1 / 16 : ℝ) ≤ x 3 ∧ x 3 ≤ 1 / 16} ⊆ K_inner := fun x ⟨htr, hlo, hhi⟩ => by
    rw [Fin.sum_univ_four] at htr; simp [c_sh3] at htr
    have hx2 : |x 2 - x_min 2| ≤ 1 / 16 := by
      have : (x 2 - x_min 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 2 - x_min 2)]
    have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 2 - x_min 2)]
    exact ⟨by nlinarith [(abs_le.mp hx2).1, (abs_le.mp hx2).2], by linarith [(abs_le.mp hx2).1],
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨Φ_sh0, hsh0_out, hsh0_push, hsh0_bd⟩ :=
    exists_smoothSlabPush4D_verified (U := beltAnnDomOf R_big) c_sh0 (0 : Fin 4)
      (d := -x_min 0) (a_lo := -(1 / 16)) (a_min := -(1 / 32)) (a_max := 1 / 32) (a_hi := 1 / 16) (R_tr := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hsh0_K.trans hKinner_sub)
  obtain ⟨Φ_sh1, hsh1_out, hsh1_push, hsh1_bd⟩ :=
    exists_smoothSlabPush4D_verified (U := beltAnnDomOf R_big) c_sh1 (1 : Fin 4)
      (d := -x_min 1) (a_lo := -(1 / 16)) (a_min := -(1 / 32)) (a_max := 1 / 32) (a_hi := 1 / 16) (R_tr := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hsh1_K.trans hKinner_sub)
  obtain ⟨Φ_sh3, hsh3_out, hsh3_push, hsh3_bd⟩ :=
    exists_smoothSlabPush4D_verified (U := beltAnnDomOf R_big) c_sh3 (3 : Fin 4)
      (d := -x_min 3) (a_lo := -(1 / 16)) (a_min := -(1 / 32)) (a_max := 1 / 32) (a_hi := 1 / 16) (R_tr := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hsh3_K.trans hKinner_sub)
  have hsh0_fixK : ∀ t x, x ∉ K_inner → Φ_sh0.toAmbient.homeo t x = x := fun t x hx =>
    hsh0_out t x (by by_contra h; push Not at h; exact hx (hsh0_K ⟨h.1, h.2.1, h.2.2⟩))
  have hsh1_fixK : ∀ t x, x ∉ K_inner → Φ_sh1.toAmbient.homeo t x = x := fun t x hx =>
    hsh1_out t x (by by_contra h; push Not at h; exact hx (hsh1_K ⟨h.1, h.2.1, h.2.2⟩))
  have hsh3_fixK : ∀ t x, x ∉ K_inner → Φ_sh3.toAmbient.homeo t x = x := fun t x hx =>
    hsh3_out t x (by by_contra h; push Not at h; exact hx (hsh3_K ⟨h.1, h.2.1, h.2.2⟩))
  -- Combine Steps 3–5 into `Φ_mid` (supported in `K_inner`) and `Φ_16 = Φ_drop1.comp Φ_mid`:
  let Φ_mid : SmoothAmbientIsotopy4D (beltAnnDomOf R_big) :=
    (Φ_st.comp Φ_flip).comp (Φ_sh0.comp (Φ_sh1.comp Φ_sh3))
  let Φ_16 : SmoothAmbientIsotopy4D (beltAnnDomOf R_big) := Φ_drop1.comp Φ_mid
  have hcomp_fix : ∀ (S : Set Euc4) (A B : SmoothAmbientIsotopy4D (beltAnnDomOf R_big)),
      (∀ t x, x ∉ S → A.toAmbient.homeo t x = x) →
      (∀ t x, x ∉ S → B.toAmbient.homeo t x = x) →
      ∀ t x, x ∉ S → (A.comp B).toAmbient.homeo t x = x := fun S A B hA hB t x hx => by
    rw [SmoothAmbientIsotopy4D.comp_apply]; split_ifs
    · exact hA _ x hx
    · rw [hA 1 x hx, hB _ x hx]
  have hmid_fixK : ∀ t x, x ∉ K_inner → Φ_mid.toAmbient.homeo t x = x :=
    hcomp_fix K_inner _ _ (hcomp_fix K_inner _ _ hst_fixK hflip_fixK)
      (hcomp_fix K_inner _ _ hsh0_fixK (hcomp_fix K_inner _ _ hsh1_fixK hsh3_fixK))
  let r_disc : ℝ := min (r₀ / 4) (1 / 256)
  have hrdisc_pos : 0 < r_disc := lt_min (by positivity) (by norm_num)
  have hmid_flat : ∀ u ∈ Metric.closedBall (0 : Euc 2) r_disc,
      Φ_mid.toAmbient.homeo 1 (f_4 (h_raw u)) = WithLp.toLp 2 ![u 0, u 1, x_min 2, 0] := fun u hu => by
    have hnu : ‖u‖ ≤ r_disc := by simpa using hu
    have hu0 : |u 0| ≤ 1 / 256 := by
      have : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
      linarith [min_le_right (r₀ / 4) (1 / 256 : ℝ)]
    have hu1 : |u 1| ≤ 1 / 256 := by
      have : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 1
      linarith [min_le_right (r₀ / 4) (1 / 256 : ℝ)]
    have hu0s : u 0 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 0)]
    have hu1s : u 1 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 1)]
    rw [SmoothAmbientIsotopy4D.comp_apply_one, SmoothAmbientIsotopy4D.comp_apply_one, SmoothAmbientIsotopy4D.comp_apply_one]
    rw [hstf_flat u (Metric.closedBall_subset_closedBall (min_le_left _ _) hu)]
    let p0 : Euc4 := x_min + WithLp.toLp 2 ![u 0, u 1, 0, 0]
    let p1 : Euc4 := WithLp.toLp 2 ![u 0, x_min 1 + u 1, x_min 2, x_min 3]
    let p2 : Euc4 := WithLp.toLp 2 ![u 0, u 1, x_min 2, x_min 3]
    have hsh0_eq : Φ_sh0.toAmbient.homeo 1 p0 = p1 := by
      have h1 := hsh0_push p0 (by rw [Fin.sum_univ_four]; simp [p0, c_sh0, PiLp.add_apply] <;> nlinarith)
        (by simp [p0, PiLp.add_apply]; linarith [(abs_le.mp hxmin_abs0).1, (abs_le.mp hu0).1])
        (by simp [p0, PiLp.add_apply]; linarith [(abs_le.mp hxmin_abs0).2, (abs_le.mp hu0).2])
        (by simp [p0, PiLp.add_apply]; linarith [(abs_le.mp hu0).1])
        (by simp [p0, PiLp.add_apply]; linarith [(abs_le.mp hu0).2])
      rw [h1]; ext i; fin_cases i <;> simp [p0, p1, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
    have hsh1_eq : Φ_sh1.toAmbient.homeo 1 p1 = p2 := by
      have h1 := hsh1_push p1 (by rw [Fin.sum_univ_four]; simp [p1, c_sh1] <;> nlinarith)
        (by simp [p1]; linarith [(abs_le.mp hxmin_abs1).1, (abs_le.mp hu1).1])
        (by simp [p1]; linarith [(abs_le.mp hxmin_abs1).2, (abs_le.mp hu1).2])
        (by simp [p1]; linarith [(abs_le.mp hu1).1])
        (by simp [p1]; linarith [(abs_le.mp hu1).2])
      rw [h1]; ext i; fin_cases i <;> simp [p1, p2, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
    have hsh3_eq : Φ_sh3.toAmbient.homeo 1 p2 = WithLp.toLp 2 ![u 0, u 1, x_min 2, 0] := by
      have h1 := hsh3_push p2 (by rw [Fin.sum_univ_four]; simp [p2, c_sh3] <;> nlinarith)
        (by simp [p2]; linarith [(abs_le.mp hxmin_abs3).1])
        (by simp [p2]; linarith [(abs_le.mp hxmin_abs3).2])
        (by simp [p2] <;> norm_num) (by simp [p2] <;> norm_num)
      rw [h1]; ext i; fin_cases i <;> simp [p2, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
    change Φ_sh3.toAmbient.homeo 1 (Φ_sh1.toAmbient.homeo 1 (Φ_sh0.toAmbient.homeo 1 p0)) = _
    rw [hsh0_eq, hsh1_eq, hsh3_eq]
  -- Helper: `Φ_mid` lifts to `M` and preserves `x_min 2 ≤ x 2` on `A_6 ∩ {x₀²+x₁²+x₂² ≤ 4}`!
  let Ψ_16 : ManifoldSmoothIsotopy4D M := Φ_16.liftToManifold e_big he_big (by rw [he_tgt])
  let A_6 : Set M := Ψ_16.toGlobal.homeo 1 '' A_3
  have hΨ16_eq_mid : ∀ p : M, Ψ_16.toGlobal.homeo 1 p =
      (Φ_mid.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 (Ψ_drop1.toGlobal.homeo 1 p) :=
    fun p => neckLift_comp_one e_big he_big (by rw [he_tgt]) Φ_drop1 Φ_mid p
  have hA6_min : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 → e_big.symm x ∈ A_6 →
      x_min 2 ≤ x 2 := fun x hx hx4 ⟨p, hp3, hpEq⟩ => by
    rw [hΨ16_eq_mid] at hpEq
    set q := Ψ_drop1.toGlobal.homeo 1 p
    have hq4 : q ∈ A_4 := ⟨p, hp3, rfl⟩
    by_cases hxK : x ∈ K_inner
    · obtain ⟨x_4, hx4_K, hq_eq, hx_img⟩ := neckLift_pullback_to_K e_big he_big
        (by rw [he_tgt]) Φ_mid (by rw [he_tgt]; exact hKinner_sub)
        hmid_fixK q x hxK hpEq
      have hx4_dom : x_4 ∈ beltAnnDomOf R_big := hKinner_sub hx4_K
      have hx4_A4 : e_big.symm x_4 ∈ A_4 := by rw [hq_eq]; exact hq4
      have hx4_ge : x_min 2 ≤ x_4 2 := hA4_min x_4 hx4_dom hx4_K.1 hx4_A4
      have hst_ge : x_min 2 ≤ (Φ_st.toAmbient.homeo 1 x_4) 2 :=
        hst_min x_4 hx4_ge fun hfl => hA4_near x_4 hx4_dom (by linarith) hx4_A4
      rw [← hx_img]
      simp only [Φ_mid, SmoothAmbientIsotopy4D.comp_apply_one]
      rw [(hsh3_bd _).2.2 2 (by decide), (hsh1_bd _).2.2 2 (by decide),
        (hsh0_bd _).2.2 2 (by decide), hflip_x2]
      exact hst_ge
    · have hfix_x : (Φ_mid.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1
          (e_big.symm x) = e_big.symm x := by
        rw [neckLift_chart e_big he_big (by rw [he_tgt]) Φ_mid x (by rwa [he_tgt]),
            hmid_fixK 1 x hxK]
      have hq_eq : q = e_big.symm x :=
        ((Φ_mid.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1).injective
          (hpEq.trans hfix_x.symm)
      exact hA4_min x hx hx4 (hq_eq ▸ hq4)
  -- Step 6: Isolate the flat disc at `c_sh3 = (0, 0, x_min 2, 0)` and expand from `r_disc'` to `3/32`!
  have hh1_inv : ∃ δ_m > 0, ∀ θ : SphereS2, dist θ θ_min < δ_m →
      ∃ u ∈ Metric.closedBall (0 : Euc 2) r_disc, sphereLocalParam4D θ_min (h_1 u) = θ.1 := by
    have hhraw_cd : ContDiffAt ℝ ∞ h_raw 0 := by
      have h0 : (if useFlip then flip2 0 else (0 : Euc 2)) = 0 := by split_ifs <;> simp
      have hinner : ContDiff ℝ ∞ (fun u : Euc 2 => if useFlip then flip2 u else u) := by
        split_ifs; exact flip2.contDiff; exact contDiff_id
      exact (hhst_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [h0]; exact Metric.mem_ball_self (by positivity)))).comp
        0 hinner.contDiffAt
    have hhraw_bij : Function.Bijective (fderiv ℝ h_raw 0) := by
      have h0 : (if useFlip then flip2 0 else (0 : Euc 2)) = 0 := by split_ifs <;> simp
      have hinner_d : DifferentiableAt ℝ (fun u : Euc 2 => if useFlip then flip2 u else u) 0 := by
        split_ifs; exact flip2.differentiableAt; exact differentiableAt_id
      have hcomp := fderiv_comp (0 : Euc 2)
        ((hhst_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [h0]; exact Metric.mem_ball_self (by positivity)))).differentiableAt (by simp))
        hinner_d
      change Function.Bijective (fderiv ℝ (h_st ∘ fun u => if useFlip then flip2 u else u) 0)
      rw [hcomp, h0]
      have hfbij : Function.Bijective (fderiv ℝ (fun u : Euc 2 => if useFlip then flip2 u else u) 0) := by
        split_ifs
        · rw [flip2.fderiv]
          exact hflip2_bij
        · change Function.Bijective (fderiv ℝ (id : Euc 2 → Euc 2) 0)
          rw [fderiv_id]; exact Function.bijective_id
      exact (hhst_bij 0 (Metric.mem_closedBall_self hr₀_pos.le)).comp hfbij
    have hhraw0 : h_raw 0 = 0 := by dsimp only [h_raw]; split_ifs <;> simp [hhst0]
    exact neckLocalParam_inverse_near θ_min h_raw hrdisc_pos hhraw_cd hhraw_bij hhraw0
  obtain ⟨δ_m, hδm_pos, hδm_spec⟩ := hh1_inv
  have hΨ16_disc : ∀ u ∈ Metric.closedBall (0 : Euc 2) r_disc,
      Ψ_16.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core
        ⟨sphereLocalParam4D θ_min (h_1 u), sphereLocalParam4D_mem_sphere θ_min (h_1 u)⟩)) =
        e_big.symm (WithLp.toLp 2 ![u 0, u 1, x_min 2, 0]) := fun u hu => by
    rw [hΨ16_eq_mid]
    have hfu_le : ‖(if useFlip then flip2 u else u)‖ ≤ r₀ := by
      have hnu : ‖u‖ ≤ r₀ / 4 := (by simpa using hu : ‖u‖ ≤ r_disc).trans (min_le_left _ _)
      split_ifs; rw [hflip2_norm]; linarith; linarith
    have hz_ball : h_raw u ∈ Metric.ball (0 : Euc 2) r_f :=
      hhst_in _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hfu_le)
    have hcore_eq : att_a.core ⟨sphereLocalParam4D θ_min (h_1 u), sphereLocalParam4D_mem_sphere θ_min (h_1 u)⟩ =
        annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + h_raw u) := (att_a.extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩).symm
    rw [hcore_eq]
    have hsrc := (hf4_good (h_raw u) hz_ball).1
    rw [neckLift_src e_big he_big (by rw [he_tgt]) Φ_mid _ hsrc]
    change e_big.symm (Φ_mid.toAmbient.homeo 1 (f_4 (h_raw u))) = _
    rw [hmid_flat u hu]
  have hcsh3_dom : c_sh3 ∈ beltAnnDomOf R_big :=
    hKinner_sub ⟨by simp [c_sh3] <;> nlinarith, by simp [c_sh3] <;> linarith, by simp [c_sh3] <;> norm_num⟩
  have hcsh3_tgt : c_sh3 ∈ e_big.target := by rwa [he_tgt]
  have hcsh3_eq : Ψ_16.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ_min)) = e_big.symm c_sh3 := by
    have h0 := hΨ16_disc 0 (Metric.mem_closedBall_self hrdisc_pos.le)
    have hh10 : h_1 0 = sphereLocalCoord4D θ_min := by
      dsimp only [h_1, h_raw]; split_ifs <;> simp [hhst0]
    have hθ0 : (⟨sphereLocalParam4D θ_min (h_1 0), sphereLocalParam4D_mem_sphere θ_min (h_1 0)⟩ : SphereS2) = θ_min :=
      Subtype.ext (show sphereLocalParam4D θ_min (h_1 0) = θ_min.1 by rw [hh10, sphereLocalParam4D_apply_coord])
    rw [hθ0] at h0; exact h0
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let K_far6 : Set SphereS2 := {θ : SphereS2 | δ_m ≤ dist θ θ_min}
  have hKfar6_cl : IsClosed ((Ψ_16.toGlobal.homeo 1 ∘ Ψ_1.toGlobal.homeo 1 ∘ att_a.core) '' K_far6) :=
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact.image
      ((Ψ_16.toGlobal.homeo 1).continuous.comp ((Ψ_1.toGlobal.homeo 1).continuous.comp att_a.core.continuous))).isClosed
  have hcsh3_notKfar : e_big.symm c_sh3 ∉ (Ψ_16.toGlobal.homeo 1 ∘ Ψ_1.toGlobal.homeo 1 ∘ att_a.core) '' K_far6 := by
    rintro ⟨θ, hθ, hEq⟩
    have hθ_eq : θ = θ_min := congrArg Prod.fst (ha_inj ((Ψ_1.toGlobal.homeo 1).injective
      ((Ψ_16.toGlobal.homeo 1).injective (hEq.trans hcsh3_eq.symm))))
    change δ_m ≤ dist θ θ_min at hθ
    rw [hθ_eq, dist_self] at hθ; linarith
  obtain ⟨r_far6, hrfar6_pos, hrfar6_sub⟩ := Metric.isOpen_iff.mp
    (e_big.continuousOn_symm.isOpen_inter_preimage e_big.open_target hKfar6_cl.isOpen_compl) c_sh3
    ⟨hcsh3_tgt, hcsh3_notKfar⟩
  let r_disc' : ℝ := min r_disc (r_far6 / 4)
  have hrdisc'_pos : 0 < r_disc' := lt_min hrdisc_pos (by positivity)
  have hrdisc'_le_disc : r_disc' ≤ r_disc := min_le_left _ _
  have hrdisc'_le_256 : r_disc' ≤ 1 / 256 := hrdisc'_le_disc.trans (min_le_right _ _)
  have hrdisc'_le_far : r_disc' ≤ r_far6 / 4 := min_le_right _ _
  have hexp_K : {x : Euc4 | (x 0 - c_sh3 0) ^ 2 + (x 1 - c_sh3 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 ∧
      |x 2 - c_sh3 2| ≤ r_disc' / 2 ∧ |x 3 - c_sh3 3| ≤ r_disc' / 2} ⊆ K_inner := fun x ⟨h01, h2, h3⟩ => by
    simp only [c_sh3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at h01 h2 h3
    exact ⟨by nlinarith [(abs_le.mp h2).1, (abs_le.mp h2).2], by linarith [(abs_le.mp h2).1], by linarith⟩
  obtain ⟨Φ_exp, hexp_out, hexp_in, hexp_23⟩ :=
    exists_smoothPlanarExpand4D (U := beltAnnDomOf R_big) c_sh3
      (r₀ := r_disc') (r₁ := 3 / 32) (r_out := 1 / 8) (h_z := r_disc' / 2)
      hrdisc'_pos (by linarith) (by norm_num) (by positivity) (hexp_K.trans hKinner_sub)
  have hexp_fixK : ∀ t x, x ∉ K_inner → Φ_exp.toAmbient.homeo t x = x := fun t x hx =>
    hexp_out t x (by by_contra h; push Not at h; exact hx (hexp_K ⟨h.1, h.2.1, h.2.2⟩))
  -- Step 7: Drop `x₂` from `x_min 2` down to `13/8` on `{x₀² + x₁² ≤ (1/16)², |x₃| ≤ r_disc'/8}` via `Φ_drop2`!
  let d₂ : ℝ := 13 / 8 - x_min 2
  have hd₂_neg : d₂ < 0 := by dsimp only [d₂]; linarith
  have hden3 : 0 < (r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2 := by nlinarith
  have hden01 : (0 : ℝ) < (3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2 := by norm_num
  let χ₃ : ℝ → ℝ := fun s => 1 - Real.smoothTransition ((s - (r_disc' / 8) ^ 2) / ((r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2))
  let χ₀₁ : ℝ → ℝ := fun s => 1 - Real.smoothTransition ((s - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2))
  have hχ₃_cd : ContDiff ℝ ∞ χ₃ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hχ₀₁_cd : ContDiff ℝ ∞ χ₀₁ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hχ₃_mem : ∀ s, 0 ≤ χ₃ s ∧ χ₃ s ≤ 1 := fun s =>
    ⟨by dsimp only [χ₃]; linarith [Real.smoothTransition.le_one ((s - (r_disc' / 8) ^ 2) / ((r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2))],
     by dsimp only [χ₃]; linarith [Real.smoothTransition.nonneg ((s - (r_disc' / 8) ^ 2) / ((r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2))]⟩
  have hχ₀₁_mem : ∀ s, 0 ≤ χ₀₁ s ∧ χ₀₁ s ≤ 1 := fun s =>
    ⟨by dsimp only [χ₀₁]; linarith [Real.smoothTransition.le_one ((s - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2))],
     by dsimp only [χ₀₁]; linarith [Real.smoothTransition.nonneg ((s - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2))]⟩
  let H₂ : Euc4 → ℝ := fun x => d₂ * χ₃ (x 3 ^ 2) * χ₀₁ (x 0 ^ 2 + x 1 ^ 2)
  have hH₂_cd : ContDiff ℝ ∞ H₂ :=
    (contDiff_const.mul (hχ₃_cd.comp ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2))).mul
      (hχ₀₁_cd.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2)))
  have hH₂_indep : ∀ (x : Euc4) (s : ℝ), H₂ (x + s • EuclideanSpace.single (2 : Fin 4) 1) = H₂ x := fun x s => by
    dsimp only [H₂]; simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
  have hH₂_zero_01 : ∀ x : Euc4, (3 / 32 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 → H₂ x = 0 := fun x hx => by
    dsimp only [H₂, χ₀₁]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hden01).mpr (by linarith)), sub_self, mul_zero]
  have hH₂_zero_3 : ∀ x : Euc4, (r_disc' / 4) ^ 2 ≤ x 3 ^ 2 → H₂ x = 0 := fun x hx => by
    dsimp only [H₂, χ₃]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hden3).mpr (by linarith)), sub_self, mul_zero, zero_mul]
  have hH₂_supp : ∀ x : Euc4, (1 / 8 : ℝ) ^ 2 ≤ (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i) ^ 2) →
      H₂ x = 0 := fun x hx => by
    rw [Fin.sum_univ_four] at hx; simp at hx
    by_cases h3 : (r_disc' / 4) ^ 2 ≤ x 3 ^ 2
    · exact hH₂_zero_3 x h3
    · push Not at h3; apply hH₂_zero_01 x; nlinarith
  have hdrop2_K : {x : Euc4 | (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i) ^ 2) ≤ (1 / 8 : ℝ) ^ 2 ∧
      103 / 64 ≤ x 2 ∧ x 2 ≤ x_min 2 + r_disc' / 4} ⊆ K_inner := fun x ⟨htr, hlo, hhi⟩ => by
    rw [Fin.sum_univ_four] at htr; simp at htr
    have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 3)]
    have h3s : x 3 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h3a : |x 3| ≤ 1 / 8 := by rw [← sq_abs] at h3s; nlinarith [abs_nonneg (x 3)]
    exact ⟨by nlinarith, by linarith, by linarith⟩
  obtain ⟨Φ_drop2, hdrop2_push, hdrop2_out, hdrop2_other, hdrop2_bd⟩ :=
    smoothCoordPush4D (U := beltAnnDomOf R_big) (2 : Fin 4)
      (103 / 64) (13 / 8) (x_min 2) (x_min 2 + r_disc' / 4)
      (by norm_num) (by linarith) (by linarith) (1 / 8) (by norm_num)
      (hdrop2_K.trans hKinner_sub) H₂ hH₂_cd hH₂_indep hH₂_supp
  have hdrop2_fixK : ∀ t x, x ∉ K_inner → Φ_drop2.toAmbient.homeo t x = x := fun t x hx =>
    hdrop2_out t x (by by_contra h; push Not at h; exact hx (hdrop2_K ⟨h.1, h.2.1, h.2.2⟩))
  -- Assemble `Φ_2`, `K_2_euc`, and `h_cap`!
  let Φ_2 : SmoothAmbientIsotopy4D (beltAnnDomOf R_big) := Φ_16.comp (Φ_exp.comp Φ_drop2)
  let K_2_euc : Set Euc4 := K_drop1 ∪ K_inner
  let scale : ℝ := r_disc' / (3 / 32)
  have hscale_pos : 0 < scale := by positivity
  let h_cap : Euc 2 → Euc 2 := fun v => h_1 (scale • v)
  have hK2_cpt : IsCompact K_2_euc := hKdrop1_cpt.union hKinner_cpt
  have hK2_sub : K_2_euc ⊆ beltAnnDomOf R_big := Set.union_subset hKdrop1_sub hKinner_sub
  have hK2_geom : ∀ x ∈ K_2_euc, (5 / 4 : ℝ) ≤ x 2 ∧ |x 3| ≤ 1 / 4 := fun x hx =>
    hx.elim (hKdrop1_geom x) (fun h => ⟨h.2.1, h.2.2⟩)
  have hΦ2_fix : ∀ t x, x ∉ K_2_euc → Φ_2.toAmbient.homeo t x = x :=
    hcomp_fix K_2_euc _ _
      (hcomp_fix K_2_euc _ _ (fun t x hx => hdrop1_fix t x fun h => hx (Or.inl h))
        (fun t x hx => hmid_fixK t x fun h => hx (Or.inr h)))
      (hcomp_fix K_2_euc _ _ (fun t x hx => hexp_fixK t x fun h => hx (Or.inr h))
        (fun t x hx => hdrop2_fixK t x fun h => hx (Or.inr h)))
  have hΨ2_eq_comp : ∀ p : M, (Φ_2.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 p =
      ((Φ_exp.comp Φ_drop2).liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1
        (Ψ_16.toGlobal.homeo 1 p) :=
    fun p => neckLift_comp_one e_big he_big (by rw [he_tgt]) Φ_16 (Φ_exp.comp Φ_drop2) p
  have hlin_cd : ContDiff ℝ ∞ (fun v : Euc 2 => if useFlip then flip2 (scale • v) else scale • v) := by
    split_ifs
    · exact flip2.contDiff.comp (contDiff_const_smul scale)
    · exact contDiff_const_smul scale
  have hhcap_cd : ContDiffOn ℝ ∞ h_cap (Metric.ball 0 (3 / 32)) := by
    refine contDiffOn_const.add (hhst_cd.comp hlin_cd.contDiffOn fun v hv => ?_)
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    have hsc : ‖scale • v‖ < r_disc' := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos]
      dsimp only [scale]; calc (r_disc' / (3 / 32)) * ‖v‖ < (r_disc' / (3 / 32)) * (3 / 32) := by nlinarith
        _ = r_disc' := by ring
    have hrdisc'_lt : r_disc' < 2 * r₀ := by
      have : r_disc' ≤ r₀ / 4 := hrdisc'_le_disc.trans (min_le_left _ _); linarith
    split_ifs
    · rw [hflip2_norm]; linarith
    · linarith
  refine ⟨Φ_2, K_2_euc, θ_min, h_cap, hK2_cpt, hK2_sub, hK2_geom, hΦ2_fix, hhcap_cd, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: Flat disc `u ∈ closedBall 0 (1/16)` lands on `(u₀, u₁, 13/8, 0)`!
    intro u hu
    have hnu : ‖u‖ ≤ 1 / 16 := by simpa using hu
    have hscaleu_le : ‖scale • u‖ ≤ r_disc' := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos]
      dsimp only [scale]; nlinarith
    have hscaleu_disc : scale • u ∈ Metric.closedBall (0 : Euc 2) r_disc := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hscaleu_le.trans hrdisc'_le_disc
    dsimp only
    rw [hΨ2_eq_comp, hΨ16_disc (scale • u) hscaleu_disc]
    have hpt_dom : WithLp.toLp 2 ![(scale • u) 0, (scale • u) 1, x_min 2, 0] ∈ beltAnnDomOf R_big :=
      hKinner_sub ⟨by
        have hsq := neck_norm_sq_two (scale • u)
        change ((scale • u) 0) ^ 2 + ((scale • u) 1) ^ 2 + x_min 2 ^ 2 ≤ 4
        nlinarith [norm_nonneg (scale • u)],
        by simp <;> linarith, by simp <;> norm_num⟩
    rw [neckLift_chart e_big he_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2) _
      (by rw [he_tgt]; exact hpt_dom), SmoothAmbientIsotopy4D.comp_apply_one]
    have hexp_pt : Φ_exp.toAmbient.homeo 1 (WithLp.toLp 2 ![(scale • u) 0, (scale • u) 1, x_min 2, 0]) =
        WithLp.toLp 2 ![u 0, u 1, x_min 2, 0] := by
      have hsq : ((scale • u) 0) ^ 2 + ((scale • u) 1) ^ 2 ≤ r_disc' ^ 2 := by
        have h1 := neck_norm_sq_two (scale • u)
        nlinarith [norm_nonneg (scale • u)]
      have h2 := hexp_in ((scale • u) 0) ((scale • u) 1) (x_min 2) 0 hsq
        (by simp [c_sh3] <;> positivity) (by simp [c_sh3] <;> positivity)
      have hlhs : WithLp.toLp 2 ![c_sh3 0 + (scale • u) 0, c_sh3 1 + (scale • u) 1, x_min 2, 0] =
          WithLp.toLp 2 ![(scale • u) 0, (scale • u) 1, x_min 2, 0] := by ext i; fin_cases i <;> simp [c_sh3]
      rw [hlhs] at h2; rw [h2]
      ext i; fin_cases i
      · simp [c_sh3, PiLp.smul_apply, smul_eq_mul, scale] <;> field_simp [hrdisc'_pos.ne']
      · simp [c_sh3, PiLp.smul_apply, smul_eq_mul, scale] <;> field_simp [hrdisc'_pos.ne']
      · simp
      · simp
    rw [hexp_pt]
    let x_u : Euc4 := WithLp.toLp 2 ![u 0, u 1, x_min 2, 0]
    have hH2_u : H₂ x_u = d₂ := by
      dsimp only [H₂, χ₃, χ₀₁, x_u]
      have h3 : ((0 : ℝ) ^ 2 - (r_disc' / 8) ^ 2) / ((r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden3.le
      have h01_sq : u 0 ^ 2 + u 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
        have h1 : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg u]
      have h01 : (u 0 ^ 2 + u 1 ^ 2 - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hden01.le
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [Real.smoothTransition.zero_of_nonpos h3, Real.smoothTransition.zero_of_nonpos h01] <;> ring
    have hdp := hdrop2_push x_u (fun s hs => by
      rw [hH2_u]; change 13 / 8 ≤ x_min 2 + s * d₂ ∧ x_min 2 + s * d₂ ≤ x_min 2
      dsimp only [d₂]; constructor <;> nlinarith [hs.1, hs.2])
    change e_big.symm (Φ_drop2.toAmbient.homeo 1 x_u) = _
    rw [hdp, hH2_u]; congr 1; ext i; fin_cases i <;>
      simp [x_u, d₂, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
  · -- Clause 2: `fderiv ℝ h_cap u` is bijective on `Metric.ball 0 (3 / 256)`!
    intro u hu
    have hnu : ‖u‖ < 3 / 256 := by simpa using hu
    let T_lin : Euc 2 →L[ℝ] Euc 2 :=
      if useFlip then flip2.comp (scale • ContinuousLinearMap.id ℝ (Euc 2))
      else scale • ContinuousLinearMap.id ℝ (Euc 2)
    have hT_bij : Function.Bijective T_lin := by
      have hsc_bij : Function.Bijective (scale • ContinuousLinearMap.id ℝ (Euc 2)) := by
        have hinj : Function.Injective (scale • ContinuousLinearMap.id ℝ (Euc 2)) := fun a b hEq =>
          smul_right_injective (Euc 2) hscale_pos.ne' hEq
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      dsimp only [T_lin]; split_ifs
      · exact hflip2_bij.comp hsc_bij
      · exact hsc_bij
    have hTu_le : ‖T_lin u‖ ≤ r₀ := by
      have hsc : ‖scale • u‖ < r_disc' := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos]; dsimp only [scale]; nlinarith
      have hdisc_r0 : r_disc' ≤ r₀ / 4 := hrdisc'_le_disc.trans (min_le_left _ _)
      dsimp only [T_lin]; split_ifs
      · change ‖flip2 (scale • u)‖ ≤ r₀; rw [hflip2_norm]; linarith
      · change ‖scale • u‖ ≤ r₀; linarith
    have hhcap_eq : h_cap = fun v => sphereLocalCoord4D θ_min + h_st (T_lin v) := by
      ext v i; dsimp only [h_cap, h_1, h_raw, T_lin]; split_ifs <;> rfl
    rw [hhcap_eq]
    have hfd_hst : DifferentiableAt ℝ h_st (T_lin u) :=
      (hhst_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))).differentiableAt (by simp)
    have hfd : HasFDerivAt (fun v => sphereLocalCoord4D θ_min + h_st (T_lin v))
        ((fderiv ℝ h_st (T_lin u)).comp T_lin) u := by
      have h1 : HasFDerivAt (fun v => h_st (T_lin v)) ((fderiv ℝ h_st (T_lin u)).comp T_lin) u :=
        hfd_hst.hasFDerivAt.comp u T_lin.hasFDerivAt
      exact ((hasFDerivAt_const _ u).add h1).congr_fderiv (by simp)
    rw [hfd.fderiv]
    exact (hhst_bij (T_lin u) (by simpa [Metric.mem_closedBall, dist_zero_right] using hTu_le)).comp hT_bij
  · -- Clause 3: hemisphere & inverse check on `Metric.ball 0 (3 / 256)`!
    intro u hu
    have hnu : ‖u‖ < 3 / 256 := by simpa using hu
    have hfu_le : ‖(if useFlip then flip2 (scale • u) else scale • u)‖ ≤ r₀ := by
      have hsc : ‖scale • u‖ < r_disc' := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos]; dsimp only [scale]; nlinarith
      have hdisc_r0 : r_disc' ≤ r₀ / 4 := hrdisc'_le_disc.trans (min_le_left _ _)
      split_ifs; rw [hflip2_norm]; linarith; linarith
    have hz_ball : h_raw (scale • u) ∈ Metric.ball (0 : Euc 2) r_f :=
      hhst_in _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hfu_le)
    exact ⟨(hf4_good (h_raw (scale • u)) hz_ball).2, sphereLocalInv4D_sphereLocalParam4D_self θ_min (h_cap u)⟩
  · -- Clause 4: determinant sign matches `pos : Bool`!
    let T_lin : Euc 2 →L[ℝ] Euc 2 :=
      if useFlip then flip2.comp (scale • ContinuousLinearMap.id ℝ (Euc 2))
      else scale • ContinuousLinearMap.id ℝ (Euc 2)
    have hhcap_eq : h_cap = fun v => sphereLocalCoord4D θ_min + h_st (T_lin v) := by
      ext v i; dsimp only [h_cap, h_1, h_raw, T_lin]; split_ifs <;> rfl
    have hfd_hst0 : DifferentiableAt ℝ h_st 0 :=
      (hhst_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))).differentiableAt (by simp)
    have hfd0 : fderiv ℝ h_cap 0 = (fderiv ℝ h_st 0).comp T_lin := by
      rw [hhcap_eq]
      have h1 : HasFDerivAt (fun v => h_st (T_lin v)) ((fderiv ℝ h_st 0).comp T_lin) 0 := by
        have h0 : T_lin 0 = 0 := map_zero T_lin
        have hfd' : HasFDerivAt h_st (fderiv ℝ h_st 0) (T_lin 0) := by
          rw [h0]
          exact hfd_hst0.hasFDerivAt
        exact hfd'.comp 0 T_lin.hasFDerivAt
      exact ((hasFDerivAt_const _ 0).add h1 |>.congr_fderiv (by simp)).fderiv
    have hdet_sc : LinearMap.det (scale • LinearMap.id (R := ℝ) (M := Euc 2)) = scale ^ 2 := by
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    have hdet_T : LinearMap.det T_lin.toLinearMap = if useFlip then -(scale ^ 2) else scale ^ 2 := by
      dsimp only [T_lin]; split_ifs
      · change LinearMap.det (flip2.toLinearMap.comp (scale • LinearMap.id)) = _
        rw [LinearMap.det_comp, hflip2_det, hdet_sc] <;> ring
      · exact hdet_sc
    have hdet_cap : LinearMap.det (fderiv ℝ h_cap 0).toLinearMap =
        LinearMap.det (fderiv ℝ h_st 0).toLinearMap * (if useFlip then -(scale ^ 2) else scale ^ 2) := by
      rw [hfd0]; change LinearMap.det ((fderiv ℝ h_st 0).toLinearMap.comp T_lin.toLinearMap) = _
      rw [LinearMap.det_comp, hdet_T]
    rw [hdet_cap]
    set D : ℝ := LinearMap.det (fderiv ℝ σ 0).toLinearMap * LinearMap.det (fderiv ℝ h_st 0).toLinearMap
    have hD_ne : D ≠ 0 := mul_ne_zero hσ_det0_ne hhst_det0_ne
    have hscale2_pos : 0 < scale ^ 2 := sq_pos_of_pos hscale_pos
    have hprod_eq : LinearMap.det (fderiv ℝ σ 0).toLinearMap *
        (LinearMap.det (fderiv ℝ h_st 0).toLinearMap * (if useFlip then -(scale ^ 2) else scale ^ 2)) =
        D * (if useFlip then -(scale ^ 2) else scale ^ 2) := by ring
    rw [hprod_eq]
    by_cases hfl : useFlip = true
    · rw [if_pos hfl]
      have hne : (0 < D) ≠ (pos = true) := of_decide_eq_true hfl
      cases pos
      · simp only [Bool.false_eq_true, iff_false, not_lt]
        have hD_pos : 0 < D := by by_contra hle; exact hne (propext ⟨fun h => absurd h hle, fun h => Bool.noConfusion h⟩)
        nlinarith
      · simp only [iff_true]
        have hD_neg : D < 0 := lt_of_le_of_ne (not_lt.mp fun hpos => hne (propext ⟨fun _ => rfl, fun _ => hpos⟩)) hD_ne
        nlinarith
    · rw [if_neg hfl]
      have heq : (0 < D) = (pos = true) := by
        have hnot : ¬((0 < D) ≠ (pos = true)) := of_decide_eq_false (Bool.eq_false_iff.mpr hfl)
        exact not_ne_iff.mp hnot
      rw [← heq]
      exact ⟨fun h => by nlinarith, fun h => mul_pos h hscale2_pos⟩
  · -- Clause 5: exhaustive classification on the corrected support.
    intro θ x hx hrad hx3 hHit
    rw [hΨ2_eq_comp] at hHit
    let F : SphereS2 → M := fun θ =>
      Ψ_16.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ))
    have hA6_min' : ∀ θ x, x ∈ beltAnnDomOf R_big →
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 →
        F θ = e_big.symm x → x_min 2 ≤ x 2 := by
      intro θ' x' hx' hrad' hEq
      apply hA6_min x' hx' hrad'
      exact ⟨Ψ_1.toGlobal.homeo 1 (att_a.core θ'), ⟨_, ⟨θ', rfl⟩, rfl⟩, hEq⟩
    have hNear : ∀ θ x, x ∈ Metric.ball c_sh3 r_far6 →
        F θ = e_big.symm x → dist θ θ_min < δ_m := by
      intro θ' x' hx' hEq
      by_contra hne
      have hN := hrfar6_sub hx'
      exact hN.2 ⟨θ', le_of_not_gt hne, hEq⟩
    have hH2_bounds : ∀ x, d₂ ≤ H₂ x ∧ H₂ x ≤ 0 := by
      intro x'
      dsimp only [H₂]
      have h3 := hχ₃_mem (x' 3 ^ 2)
      have h01 := hχ₀₁_mem (x' 0 ^ 2 + x' 1 ^ 2)
      have hmul : 0 ≤ χ₃ (x' 3 ^ 2) * χ₀₁ (x' 0 ^ 2 + x' 1 ^ 2) ∧
          χ₃ (x' 3 ^ 2) * χ₀₁ (x' 0 ^ 2 + x' 1 ^ 2) ≤ 1 :=
        ⟨mul_nonneg h3.1 h01.1, by nlinarith⟩
      rw [mul_assoc]
      exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonpos_left hmul.2 hd₂_neg.le,
        mul_nonpos_of_nonpos_of_nonneg hd₂_neg.le hmul.1⟩
    have hH2_flat : ∀ x : Euc4, x 3 = 0 → x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 →
        H₂ x = d₂ := by
      intro x' h3 hx'
      dsimp only [H₂, χ₃, χ₀₁]
      rw [h3]
      have hz : ((0 : ℝ)^2 - (r_disc' / 8)^2) /
          ((r_disc' / 4)^2 - (r_disc' / 8)^2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden3.le
      have hq : (x' 0 ^ 2 + x' 1 ^ 2 - (1 / 16 : ℝ) ^ 2) /
          ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hden01.le
      rw [Real.smoothTransition.zero_of_nonpos hz, Real.smoothTransition.zero_of_nonpos hq]
      ring
    have hexp_in' : ∀ (u₀ u₁ a b : ℝ), u₀^2 + u₁^2 ≤ r_disc'^2 →
        |a - x_min 2| ≤ r_disc' / 4 → |b| ≤ r_disc' / 4 →
        Φ_exp.toAmbient.homeo 1 (WithLp.toLp 2 ![u₀, u₁, a, b]) =
          WithLp.toLp 2 ![(3 / 32 / r_disc') * u₀, (3 / 32 / r_disc') * u₁, a, b] := by
      intro u₀ u₁ a b hu ha hb
      have h := hexp_in u₀ u₁ a b hu
        (by simp [c_sh3] <;> linarith) (by simp [c_sh3] <;> linarith)
      simpa [c_sh3] using h
    exact neckDrop_classification e_big he_big he_tgt (lt_trans hy_gt2 hR_gt) F θ_min h_1
      x_min hxmin_lo hxmin_hi r_disc (min_le_right _ _) hrdisc'_pos hrdisc'_le_disc hrdisc'_le_256 hrdisc'_le_far
      δ_m hδm_spec hNear hΨ16_disc hA6_min' K_inner hKinner_sub (fun x hx => hx.1)
      Φ_exp Φ_drop2 hexp_in' hexp_23 H₂ hH2_bounds hH₂_zero_01 hH₂_zero_3 hH2_flat
      hdrop2_push hdrop2_out hdrop2_other hdrop2_bd
      (hcomp_fix K_inner _ _ hexp_fixK hdrop2_fixK) θ x hx hrad hHit

#print axioms exists_push2_in_extendedBelt_4d_v2

end Poincare4DModern.Outer
