import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part2

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 09C (Part 3) — Global Sphere Reparametrization Recovery, Constant-Sign Transfer & Simultaneous Constant-Pushoff Stability

Clean, modular, zero-`sorry` geometric primitives extending untouched `SwarmWhitney09C_Part1` and
`SwarmWhitney09C_Part2`:

1. **Section 1 — Sphere Chart Helpers, Global Reparametrization Recovery & Constant-Sign Transfer**:
   - `swarmW09C_isConnected_sphereS2` & `swarmW09C_isConnected_puncturedBall2`
   - `swarmW09C_sphere_local_chart` & `swarmW09C_sphere_local_framed_chart`
   - `swarmW09C_sphereEqTrans_diff_det_pos`: positive Jacobian determinant `1 / ‖u‖⁴` for the
     holomorphic equatorial inversion `z ↦ 1 / z` between `sphereS2HemispherePlus` and
     `sphereS2HemisphereMinusOriented`.
   - `swarmW09C_sphere_recover_diffeo`: given regular `g_m, g : CInfFramedSphere M K` with equal
     core images, finite off-diagonal self-double points on `g`, and a simple pole `u_g` preserved
     in preimage, recovers a global homeomorphism `φ : SphereS2 ≃ₜ SphereS2` fixing `u_g` with
     `g_m.core = g.core ∘ φ` AND a single constant sign `σ ∈ {1, -1}` multiplying
     `manifoldTransverseSign4D` across ALL `y : SphereS2`!
   - `swarmW09C_hemiMinus_const_orientSign`: constant orientation sign `τ ∈ {1, -1}` for the inner
     dual-cap map `x ↦ sphereReflectTo u₀ (sphereS2HemisphereMinus ((2 * latR)⁻¹ • (ρ₀⁻¹ • (x - x₀))))`
     on `Metric.ball x₀ (1 / 2 * ρ₀)`.
2. **Section 2 — Simultaneous Constant-Pushoff Transverse Stability with Proximity**:
   - `swarmW09C_euc_twoParam_transverse_stability`: unified 8D IFT local unique intersection +
     constant transverse sign + continuous dependence on `(v₁, v₂)`.
   - `swarmW09C_twoSphere_constPushoff_stability_ne`: distinct transverse spheres `G₁, G₂`.
   - `swarmW09C_twoSphere_constPushoff_stability_same`: single self-transverse sphere `G`, covering
     BOTH distinct constant pushoffs (`v₁ ≠ v₂`) AND self-intersections (`v₁ = v₂`) simultaneously!
   - `swarmW09C_disc_constPushoff_stability_prox`: disc `F` vs constant pushoff `G.parallelPushoff v`,
     yielding unique transverse hit with `dist x_end x₀ < δ` and `dist u_g u₀ < δ`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 1: Sphere Chart Helpers, Global Reparametrization Recovery & Constant-Sign Transfer -/

section SphereReparamAndSigns

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Connectedness of `SphereS2` (`Metric.sphere (0 : Euc 3) 1`). -/
lemma swarmW09C_isConnected_sphereS2 : IsConnected (Set.univ : Set SphereS2) := by
  let fP : Euc 2 → SphereS2 := fun u =>
    ⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩
  let fM : Euc 2 → SphereS2 := fun u =>
    ⟨sphereS2HemisphereMinusOriented u, sphereS2HemisphereMinusOriented_mem_sphere u⟩
  have hfP : Continuous fP := contDiff_sphereS2HemispherePlus.continuous.subtype_mk _
  have hfM : Continuous fM := contDiff_sphereS2HemisphereMinusOriented.continuous.subtype_mk _
  have hcov : Set.range fP ∪ Set.range fM = Set.univ := by
    ext y; simp only [mem_union, mem_univ, iff_true]
    by_cases hy : 0 ≤ y.1 2
    · exact Or.inl ⟨sphereUPlus y, Subtype.ext (sphereS2HemispherePlus_uPlus (by linarith))⟩
    · exact Or.inr ⟨sphereUMinus y, Subtype.ext
        (sphereS2HemisphereMinusOriented_uMinus (by linarith [not_le.mp hy]))⟩
  have hmeet : (Set.range fP ∩ Set.range fM).Nonempty := by
    let e1 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    refine ⟨fP e1, ⟨e1, rfl⟩, ⟨e1, Subtype.ext ?_⟩⟩
    ext i; fin_cases i <;>
      simp [fP, fM, e1, sphereS2HemispherePlus, sphereS2HemisphereMinusOriented,
        sphereS2HemisphereMinus, stereoDenom]
  rw [← hcov, ← Set.image_univ (f := fP), ← Set.image_univ (f := fM)]
  have hcP := isConnected_univ.image fP hfP.continuousOn
  have hcM := isConnected_univ.image fM hfM.continuousOn
  exact ⟨hcP.nonempty.mono Set.subset_union_left,
    hcP.isPreconnected.union' (by simpa [Set.image_univ] using hmeet) hcM.isPreconnected⟩

/-- Connectedness of a punctured open 2-ball `Metric.ball u₀ r \ {u₀}` (`r > 0`) in `Euc 2`. -/
lemma swarmW09C_isConnected_puncturedBall2 (u₀ : Euc 2) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball u₀ r \ {u₀}) := by
  have hne : (Metric.ball u₀ r \ {u₀}).Nonempty := by
    let p : Euc 2 := u₀ + WithLp.toLp 2 ![r / 2, 0]
    refine ⟨p, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hsq : ‖(WithLp.toLp 2 ![r / 2, (0 : ℝ)] : Euc 2)‖ ^ 2 = (r / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, abs_of_pos hr]
      have hn : ‖(WithLp.toLp 2 ![r / 2, (0 : ℝ)] : Euc 2)‖ = r / 2 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![r / 2, (0 : ℝ)] : Euc 2)]
      rw [hn]; linarith
    · intro h
      have h0 : (WithLp.toLp 2 ![r / 2, (0 : ℝ)] : Euc 2) = 0 := by
        simpa [p] using sub_eq_zero.mpr h
      have := congrArg (fun v : Euc 2 => v 0) h0
      simp at this; linarith
  have hseg : ∀ a b : Euc 2, a ∈ Metric.ball u₀ r → b ∈ Metric.ball u₀ r →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ≠ u₀) →
      JoinedIn (Metric.ball u₀ r \ {u₀}) a b := by
    intro a b ha hb hmiss
    refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩,
      by simp, by simp⟩, fun t => ?_⟩
    exact ⟨convex_ball u₀ r ha hb (sub_nonneg.mpr t.2.2) t.2.1 (by ring), hmiss t.1 t.2⟩
  have hpc : IsPathConnected (Metric.ball u₀ r \ {u₀}) := by
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨x₀, hx₀, fun y hy => ?_⟩
    by_cases hdir : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x₀ + t • y ≠ u₀
    · exact hseg x₀ y hx₀.1 hy.1 hdir
    · push Not at hdir
      obtain ⟨t₀, ht₀, heq⟩ := hdir
      let a : Euc 2 := x₀ - u₀
      let b : Euc 2 := y - u₀
      have ha_ne : a ≠ 0 := sub_ne_zero.mpr hx₀.2
      have hb_ne : b ≠ 0 := sub_ne_zero.mpr hy.2
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
      let c_dir : Euc 2 := WithLp.toLp 2 ![-a 1, a 0]
      have hc_norm : ‖c_dir‖ = ‖a‖ := by
        have hsq : ‖c_dir‖ ^ 2 = ‖a‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [c_dir, Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg c_dir, norm_nonneg a]
      have hc_orth : inner ℝ a c_dir = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [c_dir]; ring
      let c : Euc 2 := u₀ + (r / (2 * ‖a‖)) • c_dir
      have hc_ball : c ∈ Metric.ball u₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), hc_norm]
        have : r / (2 * ‖a‖) * ‖a‖ = r / 2 := by field_simp [ha_pos.ne']
        rw [this]; linarith
      have hc_miss_a : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x₀ + t • c ≠ u₀ := by
        intro t ht h0
        have hsub : (1 - t) • a + (t * (r / (2 * ‖a‖))) • c_dir = 0 := by
          calc (1 - t) • (x₀ - u₀) + (t * (r / (2 * ‖a‖))) • c_dir
              = (1 - t) • x₀ + t • (u₀ + (r / (2 * ‖a‖)) • c_dir) - u₀ := by module
            _ = 0 := sub_eq_zero.mpr h0
        have hi1 := congrArg (inner ℝ a) hsub
        rw [inner_add_right, inner_smul_right, inner_smul_right, hc_orth, mul_zero, add_zero,
          inner_zero_right, real_inner_self_eq_norm_sq] at hi1
        have ht1 : t = 1 := by
          rcases mul_eq_zero.mp hi1 with h1 | h2
          · linarith
          · exact absurd (sq_eq_zero_iff.mp h2) ha_pos.ne'
        rw [ht1, sub_self, zero_smul, zero_add, one_mul] at hsub
        rcases smul_eq_zero.mp hsub with h1 | h2
        · have : 0 < r / (2 * ‖a‖) := by positivity
          linarith
        · have := congrArg norm h2; rw [hc_norm, norm_zero] at this; linarith
      have ht0_ne0 : t₀ ≠ 0 := by
        intro h; rw [h, sub_zero, one_smul, zero_smul, add_zero] at heq; exact hx₀.2 heq
      have hb_eq : b = -((1 - t₀) / t₀) • a := by
        have h0 : (1 - t₀) • a + t₀ • b = 0 := by
          calc (1 - t₀) • (x₀ - u₀) + t₀ • (y - u₀)
              = (1 - t₀) • x₀ + t₀ • y - u₀ := by module
            _ = 0 := sub_eq_zero.mpr heq
        have h1 : t₀ • b = -((1 - t₀) • a) := eq_neg_of_add_eq_zero_right h0
        have := congrArg (fun v : Euc 2 => t₀⁻¹ • v) h1
        rw [smul_smul, inv_mul_cancel₀ ht0_ne0, one_smul, smul_neg, smul_smul] at this
        simpa [div_eq_inv_mul, neg_smul] using this
      have hc_miss_b : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • c + t • y ≠ u₀ := by
        intro t ht h0
        have hsub : ((1 - t) * (r / (2 * ‖a‖))) • c_dir + t • b = 0 := by
          calc ((1 - t) * (r / (2 * ‖a‖))) • c_dir + t • (y - u₀)
              = (1 - t) • (u₀ + (r / (2 * ‖a‖)) • c_dir) + t • y - u₀ := by module
            _ = 0 := sub_eq_zero.mpr h0
        have hbc : inner ℝ c_dir b = 0 := by
          rw [hb_eq, inner_smul_right, real_inner_comm, hc_orth, mul_zero]
        have hi := congrArg (inner ℝ c_dir) hsub
        rw [inner_add_right, inner_smul_right, inner_smul_right, hbc, mul_zero, add_zero,
          inner_zero_right, real_inner_self_eq_norm_sq, hc_norm] at hi
        have ht1 : t = 1 := by
          rcases mul_eq_zero.mp hi with h1 | h2
          · rcases mul_eq_zero.mp h1 with h1' | h1''
            · linarith
            · have : 0 < r / (2 * ‖a‖) := by positivity
              linarith
          · exact absurd (sq_eq_zero_iff.mp h2) ha_pos.ne'
        rw [ht1, sub_self, zero_mul, zero_smul, zero_add, one_smul] at hsub
        exact hb_ne hsub
      exact (hseg x₀ c hx₀.1 hc_ball hc_miss_a).trans (hseg c y hc_ball hy.1 hc_miss_b)
  exact hpc.isConnected

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Public oriented stereographic hemisphere chart package around any `y₀ : SphereS2`. -/
lemma swarmW09C_sphere_local_chart (y₀ : SphereS2) :
    let hemi : Euc 2 → Euc 3 :=
      if 0 ≤ y₀.1 2 then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
    let invH : SphereS2 → Euc 2 := if 0 ≤ y₀.1 2 then sphereUPlus else sphereUMinus
    let good : Set SphereS2 :=
      if 0 ≤ y₀.1 2 then {y | -(1 / 2 : ℝ) < y.1 2} else {y | y.1 2 < 1 / 2}
    ContDiff ℝ ∞ hemi ∧
    (∀ u : Euc 2, hemi u ∈ SphereS2) ∧
    IsOpen good ∧ y₀ ∈ good ∧
    ContinuousOn invH good ∧
    (∀ y ∈ good, hemi (invH y) = y.1) ∧
    (∀ u : Euc 2, invH ⟨hemi u, by
      dsimp only [hemi]; split_ifs
      · exact sphereS2HemispherePlus_mem_sphere u
      · exact sphereS2HemisphereMinusOriented_mem_sphere u⟩ = u) ∧
    (∀ {N : Type} [MetricSpace N] [ChartedSpace Euc4 N] [IsManifold (𝓘(ℝ, Euc4)) ∞ N]
      (orient : SmoothOrientation4D N) {K : Set N} (G : CInfFramedSphere N K)
      (α : Euc 2 → N) (x : Euc 2) (y : SphereS2), y ∈ good → α x = G.core y →
      manifoldTransverseSign4D orient α (sphereLocalCoreMap4D G y) x (sphereLocalCoord4D y) =
        manifoldTransverseSign4D orient α (fun u => G.extMap (hemi u, 0)) x (invH y)) := by
  intro hemi invH good
  by_cases hz : 0 ≤ y₀.1 2
  · have hgood_open : IsOpen {y : SphereS2 | -(1 / 2 : ℝ) < y.1 2} :=
      isOpen_lt continuous_const ((continuous_apply 2).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val))
    have hinv_cont : ContinuousOn sphereUPlus {y : SphereS2 | -(1 / 2 : ℝ) < y.1 2} := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun i => ?_)
      have hden : ContinuousOn (fun y : SphereS2 => 1 + y.1 2) {y : SphereS2 | -(1 / 2 : ℝ) < y.1 2} :=
        continuousOn_const.add (((continuous_apply 2).comp
          ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val))).continuousOn
      have hne : ∀ y : SphereS2, -(1 / 2 : ℝ) < y.1 2 → (1 + y.1 2 : ℝ) ≠ 0 := fun _ hy => by linarith
      fin_cases i
      · exact ((((continuous_apply 0).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val))).continuousOn).div hden hne
      · exact ((((continuous_apply 1).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val))).continuousOn).div hden hne
    refine ⟨by simpa [hemi, hz] using contDiff_sphereS2HemispherePlus,
      fun u => by simpa [hemi, hz] using sphereS2HemispherePlus_mem_sphere u,
      by simpa [good, hz] using hgood_open,
      by dsimp only [good]; rw [ite_eq_left hz]; change -(1 / 2 : ℝ) < y₀.1 2; linarith,
      by simpa [invH, good, hz] using hinv_cont,
      fun y hy => by
        simp only [hemi, invH, good, hz, ↓reduceIte] at hy ⊢
        exact sphereS2HemispherePlus_uPlus (y := y) (by linarith [show -(1 / 2 : ℝ) < y.1 2 from hy]),
      fun u => by
        dsimp only [hemi, invH]; simp only [hz, ↓reduceIte]
        exact sphereUPlus_sphereS2HemispherePlus u,
      fun {_N} _ _ _ orient {K} G α x y hy hEq => by
        simp only [hemi, invH, good, hz, ↓reduceIte] at hy ⊢
        exact manifoldTransverseSign4D_sphere_right_plus orient G α x y hEq
          (by linarith [show -(1 / 2 : ℝ) < y.1 2 from hy])⟩
  · have hgood_open : IsOpen {y : SphereS2 | y.1 2 < 1 / 2} :=
      isOpen_lt ((continuous_apply 2).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val)) continuous_const
    have hinv_cont : ContinuousOn sphereUMinus {y : SphereS2 | y.1 2 < 1 / 2} := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun i => ?_)
      have hden : ContinuousOn (fun y : SphereS2 => 1 - y.1 2) {y : SphereS2 | y.1 2 < 1 / 2} :=
        continuousOn_const.sub (((continuous_apply 2).comp
          ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val))).continuousOn
      have hne : ∀ y : SphereS2, y.1 2 < 1 / 2 → (1 - y.1 2 : ℝ) ≠ 0 := fun _ hy => by linarith
      fin_cases i
      · exact ((((continuous_apply 0).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val))).continuousOn).div hden hne
      · exact (((((continuous_apply 1).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val))).continuousOn).div hden hne).neg
    refine ⟨by simpa [hemi, hz] using contDiff_sphereS2HemisphereMinusOriented,
      fun u => by simpa [hemi, hz] using sphereS2HemisphereMinusOriented_mem_sphere u,
      by simpa [good, hz] using hgood_open,
      by dsimp only [good]; rw [ite_eq_right hz]; change y₀.1 2 < 1 / 2; linarith [not_le.mp hz],
      by simpa [invH, good, hz] using hinv_cont,
      fun y hy => by
        simp only [hemi, invH, good, hz, ↓reduceIte] at hy ⊢
        exact sphereS2HemisphereMinusOriented_uMinus (y := y)
          (by linarith [show y.1 2 < 1 / 2 from hy]),
      fun u => by
        dsimp only [hemi, invH]; simp only [hz, ↓reduceIte]
        exact sphereUMinus_sphereS2HemisphereMinusOriented u,
      fun {_N} _ _ _ orient {K} G α x y hy hEq => by
        simp only [hemi, invH, good, hz, ↓reduceIte] at hy ⊢
        exact manifoldTransverseSign4D_sphere_right_minus orient G α x y hEq
          (by linarith [show y.1 2 < 1 / 2 from hy])⟩

/-- Right-side diffeomorphism composition rule for `manifoldTransverseSign4D`. -/
lemma swarmW09C_manifoldTransverseSign4D_comp_diffeo_right
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {h : Euc 2 → Euc 2}
    {x y : Euc 2} (hEq : α x = β (h y))
    (hβ_diff : DifferentiableAt ℝ (chartAt Euc4 (β (h y)) ∘ β) (h y))
    (hh_diff : DifferentiableAt ℝ h y)
    (hdet_ne : LinearMap.det (fderiv ℝ h y).toLinearMap ≠ 0) :
    manifoldTransverseSign4D orient α (β ∘ h) x y =
      (if 0 < LinearMap.det (fderiv ℝ h y).toLinearMap then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient α β x (h y) := by
  calc manifoldTransverseSign4D orient α (β ∘ h) x y
      = manifoldTransverseSign4D orient (β ∘ h) α y x :=
        (manifoldTransverseSign4D_swap orient (α := α) (β := β ∘ h) hEq).symm
    _ = (if 0 < LinearMap.det (fderiv ℝ h y).toLinearMap then (1 : ℤ) else -1) *
          manifoldTransverseSign4D orient β α (h y) x :=
        manifoldTransverseSign4D_comp_diffeo_left orient hβ_diff hh_diff hdet_ne
    _ = (if 0 < LinearMap.det (fderiv ℝ h y).toLinearMap then (1 : ℤ) else -1) *
          manifoldTransverseSign4D orient α β x (h y) := by
        rw [manifoldTransverseSign4D_swap orient (α := α) (β := β) hEq]

/-- Holomorphic inversion `z ↦ 1 / z` on `Euc 2 \ {0}` transitioning between `sphereS2HemispherePlus`
and `sphereS2HemisphereMinusOriented` with strictly positive Jacobian determinant `1 / ‖u‖⁴`. -/
def swarmW09CSphereEqTrans (u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![u 0 / (u 0 ^ 2 + u 1 ^ 2), -(u 1 / (u 0 ^ 2 + u 1 ^ 2))]

lemma swarmW09C_sphereEqTrans_eq_plus_of_minus {u : Euc 2} (hu : u ≠ 0) :
    sphereS2HemispherePlus (swarmW09CSphereEqTrans u) = sphereS2HemisphereMinusOriented u := by
  have hr2 : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    have : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [← this]; exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hst : stereoDenom (swarmW09CSphereEqTrans u) = (u 0 ^ 2 + u 1 ^ 2 + 1) / (u 0 ^ 2 + u 1 ^ 2) := by
    unfold stereoDenom swarmW09CSphereEqTrans
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hr2.ne']; ring
  have hden2 : (u 0 ^ 2 + u 1 ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  ext i; fin_cases i
  · change 2 * (u 0 / (u 0 ^ 2 + u 1 ^ 2)) / stereoDenom (swarmW09CSphereEqTrans u) =
      2 * u 0 / stereoDenom (flipEuc2 true u)
    rw [hst]; unfold stereoDenom flipEuc2; simp; field_simp [hr2.ne', hden2]; ring
  · change 2 * (-(u 1 / (u 0 ^ 2 + u 1 ^ 2))) / stereoDenom (swarmW09CSphereEqTrans u) =
      2 * (-u 1) / stereoDenom (flipEuc2 true u)
    rw [hst]; unfold stereoDenom flipEuc2; simp; field_simp [hr2.ne', hden2]; ring
  · change (1 - (u 0 / (u 0 ^ 2 + u 1 ^ 2)) ^ 2 - (-(u 1 / (u 0 ^ 2 + u 1 ^ 2))) ^ 2) /
        stereoDenom (swarmW09CSphereEqTrans u) =
      (u 0 ^ 2 + (-u 1) ^ 2 - 1) / stereoDenom (flipEuc2 true u)
    rw [hst]; unfold stereoDenom flipEuc2; simp; field_simp [hr2.ne', hden2]; ring

lemma swarmW09C_sphereEqTrans_eq_uPlus_minus {u : Euc 2} (hu : u ≠ 0) :
    sphereUPlus ⟨sphereS2HemisphereMinusOriented u, sphereS2HemisphereMinusOriented_mem_sphere u⟩ =
      swarmW09CSphereEqTrans u := by
  have hsub : (⟨sphereS2HemisphereMinusOriented u, sphereS2HemisphereMinusOriented_mem_sphere u⟩ : SphereS2) =
      ⟨sphereS2HemispherePlus (swarmW09CSphereEqTrans u), sphereS2HemispherePlus_mem_sphere _⟩ :=
    Subtype.ext (swarmW09C_sphereEqTrans_eq_plus_of_minus hu).symm
  rw [hsub, sphereUPlus_sphereS2HemispherePlus]

lemma swarmW09C_sphereEqTrans_invol {u : Euc 2} (hu : u ≠ 0) :
    swarmW09CSphereEqTrans (swarmW09CSphereEqTrans u) = u := by
  have hr2 : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    have : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [← this]; exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  ext i; fin_cases i
  · change (u 0 / (u 0 ^ 2 + u 1 ^ 2)) /
      ((u 0 / (u 0 ^ 2 + u 1 ^ 2)) ^ 2 + (-(u 1 / (u 0 ^ 2 + u 1 ^ 2))) ^ 2) = u 0
    field_simp [hr2.ne']
  · change -(-(u 1 / (u 0 ^ 2 + u 1 ^ 2)) /
      ((u 0 / (u 0 ^ 2 + u 1 ^ 2)) ^ 2 + (-(u 1 / (u 0 ^ 2 + u 1 ^ 2))) ^ 2)) = u 1
    field_simp [hr2.ne']

lemma swarmW09C_sphereEqTrans_eq_uMinus_plus {u : Euc 2} (hu : u ≠ 0) :
    sphereUMinus ⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩ =
      swarmW09CSphereEqTrans u := by
  have hne : swarmW09CSphereEqTrans u ≠ 0 := by
    intro h0
    have := swarmW09C_sphereEqTrans_invol hu
    rw [h0] at this; apply hu; rw [← this]
    ext i; fin_cases i <;> simp [swarmW09CSphereEqTrans]
  have h := swarmW09C_sphereEqTrans_eq_plus_of_minus hne
  rw [swarmW09C_sphereEqTrans_invol hu] at h
  have hsub : (⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩ : SphereS2) =
      ⟨sphereS2HemisphereMinusOriented (swarmW09CSphereEqTrans u),
        sphereS2HemisphereMinusOriented_mem_sphere _⟩ := Subtype.ext h
  rw [hsub, sphereUMinus_sphereS2HemisphereMinusOriented]

lemma swarmW09C_sphereEqTrans_diff_det_pos {u : Euc 2} (hu : u ≠ 0) :
    DifferentiableAt ℝ swarmW09CSphereEqTrans u ∧
    0 < LinearMap.det (fderiv ℝ swarmW09CSphereEqTrans u).toLinearMap := by
  let x : ℝ := u 0
  let y : ℝ := u 1
  let r2 : ℝ := x ^ 2 + y ^ 2
  have hr2 : 0 < r2 := by
    have : ‖u‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, y, Real.norm_eq_abs, sq_abs]
    dsimp only [r2]; rw [← this]; exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hd_r2 : HasFDerivAt (fun v : Euc 2 => p0 v ^ 2 + p1 v ^ 2)
      ((2 * x) • p0 + (2 * y) • p1) u := by
    have h0 : HasFDerivAt (fun v : Euc 2 => p0 v ^ 2) ((2 * x) • p0) u := by
      have hp := HasFDerivAt.pow (p0.hasFDerivAt (x := u)) 2
      simpa [p0, x, pow_one, mul_comm] using hp
    have h1 : HasFDerivAt (fun v : Euc 2 => p1 v ^ 2) ((2 * y) • p1) u := by
      have hp := HasFDerivAt.pow (p1.hasFDerivAt (x := u)) 2
      simpa [p1, y, pow_one, mul_comm] using hp
    exact h0.add h1
  let L0 : Euc 2 →L[ℝ] ℝ := ((y ^ 2 - x ^ 2) / r2 ^ 2) • p0 + (-(2 * x * y) / r2 ^ 2) • p1
  let L1 : Euc 2 →L[ℝ] ℝ := ((2 * x * y) / r2 ^ 2) • p0 + ((y ^ 2 - x ^ 2) / r2 ^ 2) • p1
  have hfd_inv : HasFDerivAt (fun v : Euc 2 => (p0 v ^ 2 + p1 v ^ 2)⁻¹)
      ((-(r2 ^ 2)⁻¹) • ((2 * x) • p0 + (2 * y) • p1)) u := by
    have hinv_d : HasDerivAt Inv.inv (-(r2 ^ 2)⁻¹) (p0 u ^ 2 + p1 u ^ 2) := by
      simpa [p0, p1, x, y, r2] using hasDerivAt_inv hr2.ne'
    exact hinv_d.comp_hasFDerivAt u hd_r2
  have hfd0 : HasFDerivAt (fun v : Euc 2 => v 0 / (v 0 ^ 2 + v 1 ^ 2)) L0 u := by
    have h := (p0.hasFDerivAt (x := u)).mul hfd_inv
    convert h using 1
    · ext v; simp [p0, p1, div_eq_mul_inv]
    · ext v
      simp only [L0, p0, p1, add_apply, smul_apply, smul_eq_mul]
      change ((y ^ 2 - x ^ 2) / r2 ^ 2) * v 0 + (-(2 * x * y) / r2 ^ 2) * v 1 =
        x * (-(r2 ^ 2)⁻¹ * (2 * x * v 0 + 2 * y * v 1)) + (x ^ 2 + y ^ 2)⁻¹ * v 0
      dsimp only [r2]; field_simp [hr2.ne']; ring
  have hfd1 : HasFDerivAt (fun v : Euc 2 => -(v 1 / (v 0 ^ 2 + v 1 ^ 2))) L1 u := by
    have h := ((p1.hasFDerivAt (x := u)).mul hfd_inv).neg
    convert h using 1
    · ext v; simp [p0, p1, div_eq_mul_inv]
    · ext v
      simp only [L1, p0, p1, add_apply, smul_apply, neg_apply, smul_eq_mul]
      change ((2 * x * y) / r2 ^ 2) * v 0 + ((y ^ 2 - x ^ 2) / r2 ^ 2) * v 1 =
        -(y * (-(r2 ^ 2)⁻¹ * (2 * x * v 0 + 2 * y * v 1)) + (x ^ 2 + y ^ 2)⁻¹ * v 1)
      dsimp only [r2]; field_simp [hr2.ne']; ring
  let L : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => match i with | ⟨0, _⟩ => L0 | ⟨1, _⟩ => L1)
  have hfd : HasFDerivAt swarmW09CSphereEqTrans L u := by
    have hpi : HasFDerivAt (fun v : Euc 2 => fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => v 0 / (v 0 ^ 2 + v 1 ^ 2)
        | ⟨1, _⟩ => -(v 1 / (v 0 ^ 2 + v 1 ^ 2)))
        (ContinuousLinearMap.pi fun i => match i with | ⟨0, _⟩ => L0 | ⟨1, _⟩ => L1) u :=
      hasFDerivAt_pi.mpr fun i => by fin_cases i <;> assumption
    have hcomp := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp u hpi
    convert hcomp using 1; ext v i; fin_cases i <;> rfl
  refine ⟨hfd.differentiableAt, ?_⟩
  rw [hfd.fderiv]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hm00 : LinearMap.toMatrix b b L.toLinearMap 0 0 = (y ^ 2 - x ^ 2) / r2 ^ 2 := by
    simp [LinearMap.toMatrix_apply, b, L, L0, p0, p1]
  have hm01 : LinearMap.toMatrix b b L.toLinearMap 0 1 = -(2 * x * y) / r2 ^ 2 := by
    simp [LinearMap.toMatrix_apply, b, L, L0, p0, p1]
  have hm10 : LinearMap.toMatrix b b L.toLinearMap 1 0 = (2 * x * y) / r2 ^ 2 := by
    simp [LinearMap.toMatrix_apply, b, L, L1, p0, p1]
  have hm11 : LinearMap.toMatrix b b L.toLinearMap 1 1 = (y ^ 2 - x ^ 2) / r2 ^ 2 := by
    simp [LinearMap.toMatrix_apply, b, L, L1, p0, p1]
  rw [hm00, hm01, hm10, hm11]
  have hval : ((y ^ 2 - x ^ 2) / r2 ^ 2) * ((y ^ 2 - x ^ 2) / r2 ^ 2) -
      (-(2 * x * y) / r2 ^ 2) * ((2 * x * y) / r2 ^ 2) = 1 / r2 ^ 2 := by
    have hr2_ne : r2 ≠ 0 := hr2.ne'
    have hnum : (y ^ 2 - x ^ 2) ^ 2 + (2 * x * y) ^ 2 = r2 ^ 2 := by dsimp only [r2]; ring
    field_simp [hr2_ne]
    nlinarith [hnum]
  rw [hval]; positivity

/-- Local framed 4D chart around `g.core a` built from `sphere_hemi_framed_bijective_fderiv`. -/
lemma swarmW09C_sphere_local_framed_chart {K : Set M} (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (a : SphereS2) :
    let hemi : Euc 2 → Euc 3 :=
      if 0 ≤ a.1 2 then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
    let invH : SphereS2 → Euc 2 := if 0 ≤ a.1 2 then sphereUPlus else sphereUMinus
    ∃ (r_u r_v : ℝ) (ψ_inv : Euc4 → Euc4),
      0 < r_u ∧ 0 < r_v ∧ r_v ≤ 1 ∧
      let V : Set M := (fun p : Euc 2 × Euc 2 => g.extMap (hemi p.1, p.2)) ''
        (Metric.ball (invH a) r_u ×ˢ Metric.ball (0 : Euc 2) r_v)
      IsOpen V ∧ g.core a ∈ V ∧
      V ⊆ (chartAt Euc4 (g.core a)).source ∧
      ContDiffOn ℝ 2 ψ_inv ((chartAt Euc4 (g.core a)) '' V) ∧
      (∀ u ∈ Metric.ball (invH a) r_u, ∀ v ∈ Metric.ball (0 : Euc 2) r_v,
        ψ_inv (chartAt Euc4 (g.core a) (g.extMap (hemi u, v))) = euc2ProdToEuc4 (u, v)) ∧
      Set.InjOn (fun p : Euc 2 × Euc 2 => g.extMap (hemi p.1, p.2))
        (Metric.ball (invH a) r_u ×ˢ Metric.ball (0 : Euc 2) r_v) := by
  intro hemi invH
  obtain ⟨hhemi_cd, _, _, ha_good, _, hhemi_inv, _, _⟩ := swarmW09C_sphere_local_chart a
  let e := chartAt Euc4 (g.core a)
  let F : Euc4 → M := fun z => g.extMap (hemi (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let z₀ : Euc4 := euc2ProdToEuc4 (invH a, 0)
  have hFz0 : F z₀ = g.core a := by
    dsimp only [F, z₀, hemi, invH]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only
    rw [hhemi_inv a ha_good]
    exact g.extMap_eq a ⟨0, mem_closedBall_self zero_le_one⟩
  have hF_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F :=
    g.contMDiff_extMap.comp
      ((hhemi_cd.comp contDiff_euc4ToEuc2Prod.fst).prodMk contDiff_euc4ToEuc2Prod.snd).contMDiff
  have hbij_z0 : Function.Bijective (fderiv ℝ (e ∘ F) z₀) := by
    have ⟨hP, hM⟩ := sphere_hemi_framed_bijective_fderiv g hg_bij
    by_cases hz : 0 ≤ a.1 2
    · have h1 := hP (sphereUPlus a)
      have heq : g.extMap (sphereS2HemispherePlus (sphereUPlus a), 0) = g.core a := by
        simpa [F, z₀, hemi, invH, hz] using hFz0
      simpa [e, F, z₀, hemi, invH, hz, heq] using h1
    · have h1 := hM (sphereUMinus a)
      have heq : g.extMap (sphereS2HemisphereMinusOriented (sphereUMinus a), 0) = g.core a := by
        simpa [F, z₀, hemi, invH, hz] using hFz0
      simpa [e, F, z₀, hemi, invH, hz, heq] using h1
  have hcd_at : ContDiffAt ℝ ∞ (e ∘ F) z₀ := by
    have h1 := hF_sm.contMDiffAt (x := z₀)
    rw [contMDiffAt_iff] at h1
    rw [← contDiffWithinAt_univ]
    simpa [e, hFz0, modelWithCornersSelf_coe, Function.comp_def] using h1.2
  let f' : Euc4 ≃L[ℝ] Euc4 :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ F) z₀)
      (LinearMap.ker_eq_bot.mpr hbij_z0.1) (LinearMap.range_eq_top.mpr hbij_z0.2)
  have hstrict : HasStrictFDerivAt (e ∘ F) (f' : Euc4 →L[ℝ] Euc4) z₀ :=
    hcd_at.hasStrictFDerivAt_fderiv (by simp)
  let hloc := hstrict.toOpenPartialHomeomorph (e ∘ F)
  have hz0_src : z₀ ∈ hloc.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hF_src_nhds : F ⁻¹' e.source ∈ 𝓝 z₀ :=
    hF_sm.continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (hFz0.symm ▸ mem_chart_source Euc4 (g.core a)))
  have hcd_inv_at : ContDiffAt ℝ 2 hloc.symm (hloc z₀) := by
    have hcd2 : ContDiffAt ℝ 2 (e ∘ F) z₀ := hcd_at.of_le (by simp)
    exact hcd2.to_localInverse hstrict.hasFDerivAt (by simp)
  obtain ⟨U_inv, hU_inv_nhds, hU_inv_cd⟩ := hcd_inv_at.contDiffOn (m := 2) le_rfl (by simp)
  have hpre_inv : hloc ⁻¹' (U_inv ∩ hloc.target) ∈ 𝓝 z₀ :=
    (hloc.continuousOn.continuousAt (hloc.open_source.mem_nhds hz0_src)).preimage_mem_nhds
      (Filter.inter_mem hU_inv_nhds (hloc.open_target.mem_nhds (hloc.map_source hz0_src)))
  have hcomb : hloc.source ∩ (F ⁻¹' e.source) ∩ (hloc ⁻¹' (U_inv ∩ hloc.target)) ∈ 𝓝 z₀ :=
    Filter.inter_mem (Filter.inter_mem (hloc.open_source.mem_nhds hz0_src) hF_src_nhds) hpre_inv
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hcomb
  set r : ℝ := min (ρ / 2) 1
  have hr_pos : 0 < r := lt_min (by positivity) zero_lt_one
  have hbox_sub : euc2ProdToEuc4 '' (Metric.ball (invH a) r ×ˢ Metric.ball (0 : Euc 2) r) ⊆
      Metric.ball z₀ ρ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hu hv ⊢
    rw [sub_zero] at hv
    have hdiff : euc2ProdToEuc4 (u, v) - z₀ = euc2ProdToEuc4 (u - invH a, v) := by
      ext i; fin_cases i <;> simp [z₀, euc2ProdToEuc4]
    rw [hdiff]
    have hsq : ‖euc2ProdToEuc4 (u - invH a, v)‖ ^ 2 = ‖u - invH a‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    have hr_le : r ≤ ρ / 2 := min_le_left _ _
    have h1 : ‖u - invH a‖ < ρ / 2 := hu.trans_le hr_le
    have h2 : ‖v‖ < ρ / 2 := hv.trans_le hr_le
    nlinarith [norm_nonneg (euc2ProdToEuc4 (u - invH a, v)), norm_nonneg (u - invH a), norm_nonneg v]
  let B4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.ball (invH a) r ×ˢ Metric.ball (0 : Euc 2) r)
  have hB4_open : IsOpen B4 := by
    have heq : B4 = euc4ToEuc2Prod ⁻¹' (Metric.ball (invH a) r ×ˢ Metric.ball (0 : Euc 2) r) := by
      ext z; constructor
      · rintro ⟨p, hp, rfl⟩; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hp
      · intro hz; exact ⟨euc4ToEuc2Prod z, hz, by ext i; fin_cases i <;> rfl⟩
    rw [heq]
    exact (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage contDiff_euc4ToEuc2Prod.continuous
  have hB4_sub : B4 ⊆ hloc.source ∩ (F ⁻¹' e.source) ∩ (hloc ⁻¹' (U_inv ∩ hloc.target)) :=
    hbox_sub.trans hρ_sub
  let V : Set M := (fun p : Euc 2 × Euc 2 => g.extMap (hemi p.1, p.2)) ''
    (Metric.ball (invH a) r ×ˢ Metric.ball (0 : Euc 2) r)
  have hV_eq : V = F '' B4 := by
    ext m; constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨euc2ProdToEuc4 p, ⟨p, hp, rfl⟩, by simp [F, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, by simp [F, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
  have hV_src : V ⊆ e.source := by
    rw [hV_eq]; rintro _ ⟨z, hz, rfl⟩; exact (hB4_sub hz).1.2
  have heV_eq : e '' V = hloc '' B4 := by
    rw [hV_eq]; ext w; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨F z, ⟨z, hz, rfl⟩, rfl⟩
  have heV_open : IsOpen (e '' V) := by
    rw [heV_eq]
    exact hloc.isOpen_image_of_subset_source hB4_open (fun z hz => (hB4_sub hz).1.1)
  have hV_open : IsOpen V := by
    have heq : V = e.source ∩ e ⁻¹' (e '' V) := by
      ext m; constructor
      · intro hm; exact ⟨hV_src hm, m, hm, rfl⟩
      · rintro ⟨hm_s, m', hm', hEq⟩
        rwa [← e.left_inv hm_s, ← hEq, e.left_inv (hV_src hm')]
    rw [heq]; exact e.continuousOn.isOpen_inter_preimage e.open_source heV_open
  refine ⟨r, r, hloc.symm, hr_pos, hr_pos, min_le_right _ _, hV_open,
    ⟨(invH a, 0), ⟨Metric.mem_ball_self hr_pos, Metric.mem_ball_self hr_pos⟩,
      by simpa [F, z₀, euc4ToEuc2Prod_euc2ProdToEuc4] using hFz0⟩,
    hV_src, ?_, ?_, ?_⟩
  · refine hU_inv_cd.mono ?_
    rw [heV_eq]; rintro _ ⟨z, hz, rfl⟩; exact (hB4_sub hz).2.1
  · intro u hu v hv
    have h1 := hloc.left_inv (hB4_sub ⟨(u, v), ⟨hu, hv⟩, rfl⟩).1.1
    simpa [hloc, e, F, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
  · intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := hloc.left_inv (hB4_sub ⟨p₁, hp₁, rfl⟩).1.1
    have h2 := hloc.left_inv (hB4_sub ⟨p₂, hp₂, rfl⟩).1.1
    have h1' : hloc.symm (e (g.extMap (hemi p₁.1, p₁.2))) = euc2ProdToEuc4 p₁ := by
      simpa [hloc, e, F, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
    have h2' : hloc.symm (e (g.extMap (hemi p₂.1, p₂.2))) = euc2ProdToEuc4 p₂ := by
      simpa [hloc, e, F, euc4ToEuc2Prod_euc2ProdToEuc4] using h2
    have hz : euc2ProdToEuc4 p₁ = euc2ProdToEuc4 p₂ := by
      rw [← h1', ← h2']; exact congrArg (fun m => hloc.symm (e m)) hEq
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4ToEuc2Prod hz

/-- A continuous map from a compact T2 space to a connected T2 space that is locally open and
injective on arbitrarily small neighborhoods, and has a point with unique preimage, is bijective. -/
private lemma swarmW09C_bijective_of_local_open_inj_unique_fiber
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y]
    (hY_conn : IsConnected (Set.univ : Set Y))
    (φ : X → Y) (hφ_cont : Continuous φ)
    (hloc : ∀ (x : X) (V : Set X), IsOpen V → x ∈ V →
      ∃ U ⊆ V, IsOpen U ∧ x ∈ U ∧ IsOpen (φ '' U) ∧ Set.InjOn φ U)
    (x₀ : X) (huniq : ∀ x : X, φ x = φ x₀ → x = x₀) :
    Function.Bijective φ := by
  let G : Set Y := {y : Y | ∃! x : X, φ x = y}
  have hG_open : IsOpen G := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨x, hx, hxu⟩
    obtain ⟨U, _, hU_o, hxU, hφU_o, hU_inj⟩ := hloc x Set.univ isOpen_univ (mem_univ x)
    let W : Set Y := (φ '' U) \ (φ '' Uᶜ)
    have hW_o : IsOpen W := hφU_o.sdiff (hU_o.isClosed_compl.isCompact.image hφ_cont).isClosed
    refine ⟨W, ?_, hW_o, ⟨x, hxU, hx⟩, ?_⟩
    · rintro z ⟨⟨x', hx'U, hx'z⟩, hnot⟩
      refine ⟨x', hx'z, fun x'' hx''z => ?_⟩
      have hx''U : x'' ∈ U := by
        by_contra hc; exact hnot ⟨x'', hc, hx''z⟩
      exact hU_inj hx''U hx'U (hx''z.trans hx'z.symm)
    · rintro ⟨x', hx'c, hx'y⟩; exact hx'c (hxu x' hx'y ▸ hxU)
  have hGc_open : IsOpen Gᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    by_cases hne : (φ ⁻¹' {y}).Nonempty
    · obtain ⟨x₁, hx₁⟩ := hne
      have hx₁' : φ x₁ = y := hx₁
      have hx₂_ex : ∃ x₂, x₂ ≠ x₁ ∧ φ x₂ = y := by
        by_contra h; push Not at h
        exact hy ⟨x₁, hx₁', fun x hx => by by_contra hne'; exact h x hne' hx⟩
      obtain ⟨x₂, hne12, hx₂⟩ := hx₂_ex
      obtain ⟨A₁, A₂, hA₁, hA₂, hx₁A, hx₂A, hdisj⟩ := t2_separation hne12.symm
      obtain ⟨U₁, hU₁_sub, _, hx₁U, hφU₁_o, _⟩ := hloc x₁ A₁ hA₁ hx₁A
      obtain ⟨U₂, hU₂_sub, _, hx₂U, hφU₂_o, _⟩ := hloc x₂ A₂ hA₂ hx₂A
      refine ⟨(φ '' U₁) ∩ (φ '' U₂), ?_, hφU₁_o.inter hφU₂_o, ⟨x₁, hx₁U, hx₁'⟩, ⟨x₂, hx₂U, hx₂⟩⟩
      rintro z ⟨⟨a₁, ha₁, hza₁⟩, ⟨a₂, ha₂, hza₂⟩⟩ ⟨_, _, ha_u⟩
      have ha_eq : a₁ = a₂ := (ha_u a₁ hza₁).trans (ha_u a₂ hza₂).symm
      exact Set.disjoint_left.mp hdisj (hU₁_sub ha₁) (ha_eq ▸ hU₂_sub ha₂)
    · refine ⟨(Set.range φ)ᶜ, fun z hz ⟨x, hxz, _⟩ => hz ⟨x, hxz⟩,
        (isCompact_range hφ_cont).isClosed.isOpen_compl, fun ⟨x, hx⟩ => hne ⟨x, hx⟩⟩
  have hG_clopen : IsClopen G := ⟨isOpen_compl_iff.mp hGc_open, hG_open⟩
  have hx₀G : φ x₀ ∈ G := ⟨x₀, rfl, huniq⟩
  have hG_univ : G = Set.univ := by
    have hsub := hY_conn.isPreconnected.subset_isClopen hG_clopen ⟨φ x₀, mem_univ _, hx₀G⟩
    exact Set.eq_univ_iff_forall.mpr fun y => hsub (mem_univ y)
  refine ⟨fun x₁ x₂ hEq => ?_, fun y => ?_⟩
  · have hy : φ x₁ ∈ G := hG_univ ▸ mem_univ _
    obtain ⟨_, _, hxu⟩ := hy
    exact (hxu x₁ rfl).trans (hxu x₂ hEq.symm).symm
  · have hy : y ∈ G := hG_univ ▸ mem_univ _
    obtain ⟨x, hx, _⟩ := hy
    exact ⟨x, hx⟩

private lemma swarmW09C_sphereLocalCoreMap4D_apply_coord
    {K : Set M} (G : CInfFramedSphere M K) (y : SphereS2) :
    sphereLocalCoreMap4D G y (sphereLocalCoord4D y) = G.core y := by
  unfold sphereLocalCoreMap4D sphereLocalParam4D sphereLocalCoord4D
  by_cases h : 0 ≤ y.1 2
  · simp only [h, ↓reduceIte]
    change G.extMap (sphereS2HemispherePlus (sphereUPlus y), 0) = G.core y
    rw [sphereS2HemispherePlus_uPlus (by linarith)]
    exact G.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
  · simp only [h, ↓reduceIte]
    change G.extMap (sphereS2HemisphereMinusOriented (sphereUMinus y), 0) = G.core y
    rw [sphereS2HemisphereMinusOriented_uMinus (by linarith [not_le.mp h])]
    exact G.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩

/-- Local equality of two smooth maps gives equal `manifoldTransverseSign4D`. -/
private lemma swarmW09C_manifoldTransverseSign4D_congr_right
    (orient : SmoothOrientation4D M) {α β₁ β₂ : Euc 2 → M} {x y : Euc 2}
    (hev : β₁ =ᶠ[𝓝 y] β₂) :
    manifoldTransverseSign4D orient α β₁ x y = manifoldTransverseSign4D orient α β₂ x y := by
  have hfd : fderiv ℝ (chartAt Euc4 (α x) ∘ β₁) y = fderiv ℝ (chartAt Euc4 (α x) ∘ β₂) y :=
    Filter.EventuallyEq.fderiv_eq (hev.mono fun u hu => congrArg (chartAt Euc4 (α x)) hu)
  unfold manifoldTransverseSign4D transverseSign transverseDiffMap
  dsimp only
  rw [hfd]

/-- Every locally constant function on a connected space is globally constant. -/
private lemma swarmW09C_locallyConstant_eq_const
    {X α : Type*} [TopologicalSpace X] (hX : IsConnected (Set.univ : Set X))
    (f : X → α) (hloc : ∀ x : X, ∀ᶠ y in 𝓝 x, f y = f x) (x₀ : X) :
    ∀ x : X, f x = f x₀ := by
  let S : Set X := {x | f x = f x₀}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact (hloc x).mono fun y hy => hy.trans hx
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact (hloc x).mono fun y hy hEq => hx (hy.symm.trans hEq)
  have hsub := hX.isPreconnected.subset_isClopen ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
    ⟨x₀, mem_univ _, rfl⟩
  exact fun x => hsub (mem_univ x)

set_option maxHeartbeats 800000 in
/-- Recover a global homeomorphism `φ : SphereS2 ≃ₜ SphereS2` fixing `u_g` with `g_m.core = g.core ∘ φ`
AND a single constant orientation sign `σ ∈ {1, -1}` multiplying `manifoldTransverseSign4D` across
ALL `y : SphereS2`, from any black-box reparametrized regular sphere `g_m` with equal core range! -/
theorem swarmW09C_sphere_recover_diffeo {K : Set M}
    (g_m g : CInfFramedSphere M K)
    (hg_m_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g_m.framing (y, v)) ∘ sphereLocalFramedMap4D g_m y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (hrange : Set.range g_m.core = Set.range g.core)
    (hfin_dp : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g.core p.1 = g.core p.2}.Finite)
    (u_g : SphereS2)
    (hu_g_simple : ∀ y : SphereS2, g.core y = g.core u_g → y = u_g)
    (hu_g_pre : ∀ y : SphereS2, g_m.core y = g.core u_g ↔ y = u_g) :
    ∃ (φ : SphereS2 ≃ₜ SphereS2) (σ : ℤ),
      (σ = 1 ∨ σ = -1) ∧
      φ u_g = u_g ∧
      (∀ y : SphereS2, g_m.core y = g.core (φ y)) ∧
      (∀ (orient : SmoothOrientation4D M) (α : Euc 2 → M) (x : Euc 2) (y : SphereS2),
        α x = g_m.core y →
        manifoldTransverseSign4D orient α (sphereLocalCoreMap4D g_m y) x (sphereLocalCoord4D y) =
          σ * manifoldTransverseSign4D orient α (sphereLocalCoreMap4D g (φ y)) x
            (sphereLocalCoord4D (φ y))) := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let hemiOf : SphereS2 → Euc 2 → Euc 3 := fun y =>
    if 0 ≤ y.1 2 then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
  let invOf : SphereS2 → SphereS2 → Euc 2 := fun y =>
    if 0 ≤ y.1 2 then sphereUPlus else sphereUMinus
  let goodOf : SphereS2 → Set SphereS2 := fun y =>
    if 0 ≤ y.1 2 then {z | -(1 / 2 : ℝ) < z.1 2} else {z | z.1 2 < 1 / 2}
  have hhemi_mem : ∀ (y : SphereS2) (u : Euc 2), hemiOf y u ∈ SphereS2 := fun y u =>
    (swarmW09C_sphere_local_chart y).2.1 u
  have hfib_fin : ∀ (f : CInfFramedSphere M K) (m : M), (f.core ⁻¹' {m}).Finite := fun f m => by
    have hcpt : IsCompact (f.core ⁻¹' {m}) :=
      (isClosed_singleton.preimage f.core.continuous).isCompact
    have hloc : ∀ y : SphereS2, ∃ U : Set SphereS2, IsOpen U ∧ y ∈ U ∧ Set.InjOn f.core U := fun y => by
      obtain ⟨W, hW_nhds, hW_inj⟩ := f.locally_injective (y, ⟨0, mem_closedBall_self zero_le_one⟩)
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hW_nhds
      refine ⟨Metric.ball y ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ_pos, fun a ha b hb hEq => ?_⟩
      have hpa : (a, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ W :=
        hρ_sub (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨ha, by simpa using hρ_pos⟩)
      have hpb : (b, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ W :=
        hρ_sub (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hb, by simpa using hρ_pos⟩)
      exact congrArg Prod.fst (hW_inj hpa hpb hEq)
    choose U hU_o hyU hU_inj using hloc
    obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover U hU_o fun y _ => mem_iUnion.mpr ⟨y, hyU y⟩
    let S := t.biUnion fun a =>
      if h : (U a ∩ f.core ⁻¹' {m}).Nonempty then {h.choose} else (∅ : Finset SphereS2)
    refine S.finite_toSet.subset fun y hy => ?_
    obtain ⟨a, hat, hya⟩ := mem_iUnion₂.mp (ht hy)
    have hne : (U a ∩ f.core ⁻¹' {m}).Nonempty := ⟨y, hya, hy⟩
    have heq : y = hne.choose := hU_inj a hya hne.choose_spec.1
      ((mem_singleton_iff.mp hy).trans (mem_singleton_iff.mp hne.choose_spec.2).symm)
    rw [heq]; exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, hat, by simp [hne]⟩)
  let DP_g : Set SphereS2 := Prod.fst '' {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g.core p.1 = g.core p.2}
  have hDP_fin : DP_g.Finite := hfin_dp.image Prod.fst
  let M_bad : Set M := g.core '' DP_g
  have hMbad_fin : M_bad.Finite := hDP_fin.image g.core
  let Y_bad : Set SphereS2 := g_m.core ⁻¹' M_bad
  have hYbad_fin : Y_bad.Finite := by
    have heq : Y_bad = ⋃ m ∈ M_bad, g_m.core ⁻¹' {m} := by ext y; simp [Y_bad]
    rw [heq]; exact hMbad_fin.biUnion fun m _ => hfib_fin g_m m
  have hbranch : ∀ y : SphereS2, ∃ (a₀ : SphereS2) (ρ : ℝ) (h : Euc 2 → Euc 2),
      0 < ρ ∧ g.core a₀ = g_m.core y ∧
      h (invOf y y) = invOf a₀ a₀ ∧
      ContDiffOn ℝ 2 h (Metric.ball (invOf y y) ρ) ∧
      DifferentiableAt ℝ h (invOf y y) ∧
      LinearMap.det (fderiv ℝ h (invOf y y)).toLinearMap ≠ 0 ∧
      (∀ u ∈ Metric.ball (invOf y y) ρ,
        g_m.extMap (hemiOf y u, 0) = g.extMap (hemiOf a₀ (h u), 0)) ∧
      (∀ u ∈ Metric.ball (invOf y y) ρ, u ≠ invOf y y →
        (⟨hemiOf y u, hhemi_mem y u⟩ : SphereS2) ∉ Y_bad) := by
    intro y
    let Fy : Set SphereS2 := g.core ⁻¹' {g_m.core y}
    have hFy_fin : Fy.Finite := hfib_fin g (g_m.core y)
    have hFy_ne : Fy.Nonempty := by
      have : g_m.core y ∈ Set.range g.core := hrange ▸ ⟨y, rfl⟩
      obtain ⟨a, ha⟩ := this; exact ⟨a, ha⟩
    have hchart_a : ∀ a : SphereS2, ∃ (r_u r_v : ℝ) (ψ_inv : Euc4 → Euc4) (r_s : ℝ),
        0 < r_u ∧ 0 < r_v ∧ r_v ≤ 1 ∧ 0 < r_s ∧
        (∀ x ∈ Metric.closedBall a r_s, x ∈ goodOf a ∧ invOf a x ∈ Metric.ball (invOf a a) r_u) ∧
        let V : Set M := (fun p : Euc 2 × Euc 2 => g.extMap (hemiOf a p.1, p.2)) ''
          (Metric.ball (invOf a a) r_u ×ˢ Metric.ball (0 : Euc 2) r_v)
        IsOpen V ∧ g.core a ∈ V ∧ V ⊆ (chartAt Euc4 (g.core a)).source ∧
        ContDiffOn ℝ 2 ψ_inv ((chartAt Euc4 (g.core a)) '' V) ∧
        (∀ u ∈ Metric.ball (invOf a a) r_u, ∀ v ∈ Metric.ball (0 : Euc 2) r_v,
          ψ_inv (chartAt Euc4 (g.core a) (g.extMap (hemiOf a u, v))) = euc2ProdToEuc4 (u, v)) := fun a => by
      obtain ⟨r_u, r_v, ψ_inv, hru, hrv, hrv1, hVo, hmemV, hVsrc, hψcd, hψinv, _⟩ :=
        swarmW09C_sphere_local_framed_chart g hg_bij a
      obtain ⟨_, _, hgo, hago, hinv_c, _, _, _⟩ := swarmW09C_sphere_local_chart a
      obtain ⟨r1, hr1, hsub1⟩ := Metric.isOpen_iff.mp hgo a hago
      obtain ⟨r2, hr2, hsub2⟩ := Metric.continuousAt_iff.mp
        (hinv_c.continuousAt (hgo.mem_nhds hago)) r_u hru
      set rs := min (r1 / 2) (r2 / 2)
      refine ⟨r_u, r_v, ψ_inv, rs, hru, hrv, hrv1, lt_min (by positivity) (by positivity), ?_,
        hVo, hmemV, hVsrc, hψcd, hψinv⟩
      intro x hx
      rw [Metric.mem_closedBall] at hx
      exact ⟨hsub1 (Metric.mem_ball.mpr (by dsimp only [rs] at hx; linarith [min_le_left (r1 / 2) (r2 / 2)])),
        Metric.mem_ball.mpr (hsub2 (by dsimp only [rs] at hx; linarith [min_le_right (r1 / 2) (r2 / 2)]))⟩
    choose r_u r_v ψ_inv r_s hru hrv _ hrs hsub_a hVo hmemV hVsrc hψcd hψinv using hchart_a
    let Fy_fs : Finset SphereS2 := hFy_fin.toFinset
    let pairs := (Fy_fs ×ˢ Fy_fs).filter fun p : SphereS2 × SphereS2 => p.1 ≠ p.2
    have hFy_fs_ne : Fy_fs.Nonempty := by
      obtain ⟨a, ha⟩ := hFy_ne; exact ⟨a, hFy_fin.mem_toFinset.mpr ha⟩
    let r_min_s : ℝ := Fy_fs.inf' hFy_fs_ne r_s
    have hr_min_s : 0 < r_min_s := (Finset.lt_inf'_iff hFy_fs_ne).mpr fun a _ => hrs a
    let r_d : ℝ := if hp : pairs.Nonempty
      then min r_min_s ((pairs.inf' hp fun p => dist p.1 p.2) / 3)
      else r_min_s
    have hrd_pos : 0 < r_d := by
      dsimp only [r_d]; split_ifs with hp
      · refine lt_min hr_min_s (div_pos ((Finset.lt_inf'_iff hp).mpr fun p hp' => ?_) (by norm_num))
        exact dist_pos.mpr (Finset.mem_filter.mp hp').2
      · exact hr_min_s
    have hrd_le_s : ∀ a ∈ Fy_fs, r_d ≤ r_s a := fun a ha => by
      have h1 : r_d ≤ r_min_s := by dsimp only [r_d]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
      exact h1.trans (Finset.inf'_le r_s ha)
    have hrd_disj : ∀ a ∈ Fy_fs, ∀ b ∈ Fy_fs, a ≠ b →
        Disjoint (Metric.closedBall a r_d) (Metric.closedBall b r_d) := fun a ha b hb hab => by
      have hp_mem : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
      have hp_ne : pairs.Nonempty := ⟨(a, b), hp_mem⟩
      have hrd_le_d : r_d ≤ dist a b / 3 := by
        dsimp only [r_d]; rw [dite_eq_left hp_ne]
        exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
          (Finset.inf'_le (fun p : SphereS2 × SphereS2 => dist p.1 p.2) hp_mem) (by norm_num))
      refine Set.disjoint_left.mpr fun x hxa hxb => ?_
      rw [Metric.mem_closedBall] at hxa hxb
      have htri : dist a b ≤ dist x a + dist x b := by
        rw [dist_comm x a]; exact dist_triangle a x b
      have hpos : 0 < dist a b := dist_pos.mpr hab
      linarith
    let Vof : SphereS2 → Set M := fun a =>
      (fun p : Euc 2 × Euc 2 => g.extMap (hemiOf a p.1, p.2)) ''
        (Metric.ball (invOf a a) (r_u a) ×ˢ Metric.ball (0 : Euc 2) (r_v a))
    let U_cov : Set SphereS2 := ⋃ a ∈ Fy_fs, Metric.ball a r_d
    have hUcov_open : IsOpen U_cov := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    let K_out : Set M := g.core '' U_covᶜ
    have hKout_cl : IsClosed K_out := (hUcov_open.isClosed_compl.isCompact.image g.core.continuous).isClosed
    have hnot_out : g_m.core y ∉ K_out := by
      rintro ⟨x, hxc, hxEq⟩
      have hxFy : x ∈ Fy_fs := hFy_fin.mem_toFinset.mpr hxEq
      exact hxc (mem_biUnion hxFy (Metric.mem_ball_self hrd_pos))
    let O : Set M := (⋂ a ∈ Fy_fs, Vof a) ∩ K_outᶜ
    have hO_open : IsOpen O :=
      (Fy_fs.finite_toSet.isOpen_biInter fun a _ => hVo a).inter hKout_cl.isOpen_compl
    have hyO : g_m.core y ∈ O := by
      refine ⟨mem_iInter₂.mpr fun a ha => ?_, hnot_out⟩
      have hga : g.core a = g_m.core y := hFy_fin.mem_toFinset.mp ha
      rw [← hga]; exact hmemV a
    obtain ⟨hhy_cd, _, _, hy_gy, _, hhy_inv, hiny_h, _⟩ := swarmW09C_sphere_local_chart y
    let γ_y : Euc 2 → M := fun u => g_m.extMap (hemiOf y u, 0)
    have hγy_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ γ_y :=
      g_m.contMDiff_extMap.comp (hhy_cd.prodMk contDiff_const).contMDiff
    have hγy_core : ∀ u : Euc 2, γ_y u = g_m.core ⟨hemiOf y u, hhemi_mem y u⟩ := fun u =>
      g_m.extMap_eq ⟨hemiOf y u, hhemi_mem y u⟩ ⟨0, mem_closedBall_self zero_le_one⟩
    have hγy_0 : γ_y (invOf y y) = g_m.core y := by
      rw [hγy_core]; congr 1; exact Subtype.ext (hhy_inv y hy_gy)
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp
      (hO_open.preimage hγy_sm.continuous) (invOf y y) (by simpa [hγy_0] using hyO)
    let bad_u : Set (Euc 2) := (fun u => (⟨hemiOf y u, hhemi_mem y u⟩ : SphereS2)) ⁻¹' (Y_bad \ {y})
    have hbad_cl : IsClosed bad_u :=
      hYbad_fin.sdiff.isClosed.preimage (hhy_cd.continuous.subtype_mk _)
    have hu0_nbad : invOf y y ∉ bad_u := fun hc => by
      have : (⟨hemiOf y (invOf y y), hhemi_mem y (invOf y y)⟩ : SphereS2) = y :=
        Subtype.ext (hhy_inv y hy_gy)
      exact hc.2 this
    obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ := Metric.isOpen_iff.mp hbad_cl.isOpen_compl (invOf y y) hu0_nbad
    let ρ : ℝ := min ρ₁ ρ₂
    have hρ_pos : 0 < ρ := lt_min hρ₁_pos hρ₂_pos
    let P : Set (Euc 2) := Metric.ball (invOf y y) ρ \ {invOf y y}
    have hP_conn : IsConnected P := swarmW09C_isConnected_puncturedBall2 (invOf y y) hρ_pos
    have hP_nbad : ∀ u ∈ P, (⟨hemiOf y u, hhemi_mem y u⟩ : SphereS2) ∉ Y_bad := fun u hu hmem => by
      have hu2 : u ∈ Metric.ball (invOf y y) ρ₂ :=
        Metric.ball_subset_ball (min_le_right _ _) hu.1
      have hne_y : (⟨hemiOf y u, hhemi_mem y u⟩ : SphereS2) ≠ y := fun hEq => by
        apply hu.2
        have h1 := congrArg (invOf y) hEq
        dsimp only [invOf, hemiOf] at h1
        rw [hiny_h u] at h1
        exact h1
      exact hρ₂_sub hu2 ⟨hmem, hne_y⟩
    let C : SphereS2 → Set (Euc 2) := fun a => γ_y ⁻¹' (g.core '' Metric.closedBall a r_d)
    have hC_cl : ∀ a, IsClosed (C a) := fun a =>
      ((isClosed_closedBall.isCompact.image g.core.continuous).isClosed).preimage hγy_sm.continuous
    have hP_cov : P ⊆ ⋃ a ∈ Fy_fs, C a := fun u hu => by
      have huO : γ_y u ∈ O := hρ₁_sub (Metric.ball_subset_ball (min_le_left _ _) hu.1)
      have hmem_rg : γ_y u ∈ Set.range g.core := by
        rw [hγy_core, ← hrange]; exact ⟨_, rfl⟩
      obtain ⟨x, hxEq⟩ := hmem_rg
      have hxU : x ∈ U_cov := by
        by_contra hc; exact huO.2 ⟨x, hc, hxEq⟩
      obtain ⟨a, haFy, hxa⟩ := mem_iUnion₂.mp hxU
      exact mem_biUnion haFy ⟨x, Metric.ball_subset_closedBall hxa, hxEq⟩
    have hC_disj : ∀ a ∈ Fy_fs, ∀ b ∈ Fy_fs, a ≠ b → Disjoint (P ∩ C a) (P ∩ C b) :=
      fun a ha b hb hab => Set.disjoint_left.mpr fun u ⟨huP, ⟨xa, hxa, hEqa⟩⟩ ⟨_, ⟨xb, hxb, hEqb⟩⟩ => by
        have hxne : xa ≠ xb := fun h => Set.disjoint_left.mp (hrd_disj a ha b hb hab) hxa (h ▸ hxb)
        have hxa_dp : xa ∈ DP_g := ⟨(xa, xb), ⟨hxne, hEqa.trans hEqb.symm⟩, rfl⟩
        exact hP_nbad u huP (show g_m.core ⟨hemiOf y u, hhemi_mem y u⟩ ∈ M_bad by
          rw [← hγy_core u, ← hEqa]; exact ⟨xa, hxa_dp, rfl⟩)
    obtain ⟨u_wit, hu_witP⟩ := hP_conn.nonempty
    obtain ⟨a₀, ha₀Fy, hu_witC⟩ := mem_iUnion₂.mp (hP_cov hu_witP)
    have hP_sub_a₀ : P ⊆ C a₀ := by
      let B_oth : Set (Euc 2) := ⋃ b ∈ Fy_fs.erase a₀, C b
      have hBoth_cl : IsClosed B_oth :=
        (Fy_fs.erase a₀).finite_toSet.isClosed_biUnion fun b _ => hC_cl b
      have hcov2 : P ⊆ C a₀ ∪ B_oth := fun u hu => by
        obtain ⟨b, hbFy, hub⟩ := mem_iUnion₂.mp (hP_cov hu)
        by_cases hba : b = a₀
        · exact Or.inl (hba ▸ hub)
        · exact Or.inr (mem_biUnion (Finset.mem_erase.mpr ⟨hba, hbFy⟩) hub)
      have hdisj2 : P ∩ (C a₀ ∩ B_oth) = ∅ := by
        ext u; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro huP hua hub
        obtain ⟨b, hbEr, hub'⟩ := mem_iUnion₂.mp hub
        exact Set.disjoint_left.mp
          (hC_disj a₀ ha₀Fy b (Finset.mem_of_mem_erase hbEr) (Finset.ne_of_mem_erase hbEr).symm)
          ⟨huP, hua⟩ ⟨huP, hub'⟩
      by_contra hnot
      obtain ⟨u2, hu2P, hu2n⟩ := Set.not_subset.mp hnot
      have huwit_nB : u_wit ∈ B_othᶜ := fun hB => by
        have : u_wit ∈ P ∩ (C a₀ ∩ B_oth) := ⟨hu_witP, hu_witC, hB⟩
        rw [hdisj2] at this; exact this
      have hopen_cov : P ⊆ B_othᶜ ∪ (C a₀)ᶜ := fun u hu => by
        by_cases hCa : u ∈ C a₀
        · exact Or.inl fun hB => by
            have : u ∈ P ∩ (C a₀ ∩ B_oth) := ⟨hu, hCa, hB⟩
            rw [hdisj2] at this; exact this
        · exact Or.inr hCa
      obtain ⟨w, hwP, hw_nB, hw_nC⟩ := hP_conn.isPreconnected B_othᶜ (C a₀)ᶜ
        hBoth_cl.isOpen_compl (hC_cl a₀).isOpen_compl hopen_cov
        ⟨u_wit, hu_witP, huwit_nB⟩ ⟨u2, hu2P, hu2n⟩
      rcases hcov2 hwP with hC | hB
      · exact hw_nC hC
      · exact hw_nB hB
    have hga₀ : g.core a₀ = g_m.core y := hFy_fin.mem_toFinset.mp ha₀Fy
    have hB_sub_a₀ : ∀ u ∈ Metric.ball (invOf y y) ρ, γ_y u ∈ g.core '' Metric.closedBall a₀ r_d := by
      intro u hu
      by_cases hu0 : u = invOf y y
      · rw [hu0, hγy_0]; exact ⟨a₀, Metric.mem_closedBall_self hrd_pos.le, hga₀⟩
      · exact hP_sub_a₀ ⟨hu, hu0⟩
    let e_a := chartAt Euc4 (g.core a₀)
    let h : Euc 2 → Euc 2 := fun u => (euc4ToEuc2Prod (ψ_inv a₀ (e_a (γ_y u)))).1
    have hB_V : ∀ u ∈ Metric.ball (invOf y y) ρ, γ_y u ∈ Vof a₀ := fun u hu =>
      mem_iInter₂.mp (hρ₁_sub (Metric.ball_subset_ball (min_le_left _ _) hu)).1 a₀ ha₀Fy
    have h_eq : ∀ u ∈ Metric.ball (invOf y y) ρ,
        γ_y u = g.extMap (hemiOf a₀ (h u), 0) := fun u hu => by
      obtain ⟨x, hx_cb, hx_eq⟩ := hB_sub_a₀ u hu
      have hx_s : x ∈ Metric.closedBall a₀ (r_s a₀) :=
        Metric.closedBall_subset_closedBall (hrd_le_s a₀ ha₀Fy) hx_cb
      obtain ⟨hx_g, hx_iu⟩ := hsub_a a₀ x hx_s
      have hgx : g.core x = g.extMap (hemiOf a₀ (invOf a₀ x), 0) := by
        dsimp only [hemiOf, invOf]
        rw [(swarmW09C_sphere_local_chart a₀).2.2.2.2.2.1 x hx_g]
        exact (g.extMap_eq x ⟨0, mem_closedBall_self zero_le_one⟩).symm
      have hhu : h u = invOf a₀ x := by
        dsimp only [h]
        rw [← hx_eq, hgx, hψinv a₀ (invOf a₀ x) hx_iu 0 (Metric.mem_ball_self (hrv a₀)),
          euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hhu, ← hgx, hx_eq]
    have h_0 : h (invOf y y) = invOf a₀ a₀ := by
      dsimp only [h]
      have hga_ext : g.core a₀ = g.extMap (hemiOf a₀ (invOf a₀ a₀), 0) := by
        have hgood := (swarmW09C_sphere_local_chart a₀).2.2.2.1
        dsimp only [hemiOf, invOf]
        rw [(swarmW09C_sphere_local_chart a₀).2.2.2.2.2.1 a₀ hgood]
        exact (g.extMap_eq a₀ ⟨0, mem_closedBall_self zero_le_one⟩).symm
      rw [hγy_0, ← hga₀, hga_ext,
        hψinv a₀ (invOf a₀ a₀) (Metric.mem_ball_self (hru a₀)) 0 (Metric.mem_ball_self (hrv a₀)),
        euc4ToEuc2Prod_euc2ProdToEuc4]
    have h_cd : ContDiffOn ℝ 2 h (Metric.ball (invOf y y) ρ) := by
      have heγ_cd : ContDiffOn ℝ 2 (e_a ∘ γ_y) (Metric.ball (invOf y y) ρ) := fun u hu => by
        have hmem_s : γ_y u ∈ e_a.source := hVsrc a₀ (hB_V u hu)
        have h1 := ((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (g.core a₀))).contMDiffAt
          (e_a.open_source.mem_nhds hmem_s)).comp u (hγy_sm.contMDiffAt (x := u))
        exact ((contMDiffAt_iff_contDiffAt.mp h1).of_le (by simp)).contDiffWithinAt
      exact (contDiff_euc4ToEuc2Prod.fst.of_le (by simp)).comp_contDiffOn
        ((hψcd a₀).comp heγ_cd fun u hu => ⟨γ_y u, hB_V u hu, rfl⟩)
    have h_diff : DifferentiableAt ℝ h (invOf y y) :=
      (h_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))).differentiableAt (by simp)
    have hdet_ne : LinearMap.det (fderiv ℝ h (invOf y y)).toLinearMap ≠ 0 := by
      let β_a : Euc 2 → M := fun w => g.extMap (hemiOf a₀ w, 0)
      have hβ_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β_a :=
        g.contMDiff_extMap.comp ((swarmW09C_sphere_local_chart a₀).1.prodMk contDiff_const).contMDiff
      have hβ_0 : β_a (h (invOf y y)) = g.core a₀ := by
        rw [h_0]; have hgood := (swarmW09C_sphere_local_chart a₀).2.2.2.1
        dsimp only [β_a, hemiOf, invOf]
        rw [(swarmW09C_sphere_local_chart a₀).2.2.2.2.2.1 a₀ hgood]
        exact g.extMap_eq a₀ ⟨0, mem_closedBall_self zero_le_one⟩
      have hβ_diff : DifferentiableAt ℝ (e_a ∘ β_a) (h (invOf y y)) := by
        have h1 := ((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (g.core a₀))).contMDiffAt
          (e_a.open_source.mem_nhds (hβ_0.symm ▸ mem_chart_source Euc4 (g.core a₀)))).comp _
          (hβ_sm.contMDiffAt (x := h (invOf y y)))
        exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
      have hev_eq : (e_a ∘ γ_y) =ᶠ[𝓝 (invOf y y)] (e_a ∘ β_a) ∘ h :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))
          fun u hu => congrArg e_a (h_eq u hu)
      have hchain : fderiv ℝ (e_a ∘ γ_y) (invOf y y) =
          (fderiv ℝ (e_a ∘ β_a) (h (invOf y y))).comp (fderiv ℝ h (invOf y y)) := by
        rw [hev_eq.fderiv_eq]
        exact fderiv_comp (invOf y y) hβ_diff h_diff
      have hinj_γ : Function.Injective (fderiv ℝ (e_a ∘ γ_y) (invOf y y)) := by
        let Fm : Euc4 → M := fun z =>
          g_m.extMap (hemiOf y (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
        have hFm_bij : Function.Bijective (fderiv ℝ (e_a ∘ Fm) (euc2ProdToEuc4 (invOf y y, 0))) := by
          have ⟨hP, hM⟩ := sphere_hemi_framed_bijective_fderiv g_m hg_m_bij
          by_cases hz : 0 ≤ y.1 2
          · have h1 := hP (sphereUPlus y)
            have heq0 : g_m.extMap (sphereS2HemispherePlus (sphereUPlus y), 0) = g.core a₀ := by
              rw [hga₀]; simpa [γ_y, hemiOf, invOf, hz] using hγy_0
            simpa [e_a, Fm, hemiOf, invOf, hz, heq0] using h1
          · have h1 := hM (sphereUMinus y)
            have heq0 : g_m.extMap (sphereS2HemisphereMinusOriented (sphereUMinus y), 0) = g.core a₀ := by
              rw [hga₀]; simpa [γ_y, hemiOf, invOf, hz] using hγy_0
            simpa [e_a, Fm, hemiOf, invOf, hz, heq0] using h1
        let incl : Euc 2 →L[ℝ] Euc4 :=
          { toLinearMap :=
              { toFun := fun u => euc2ProdToEuc4 (u, 0)
                map_add' := fun a b => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
                map_smul' := fun c a => by ext i; fin_cases i <;> simp [euc2ProdToEuc4] }
            cont := contDiff_euc2ProdToEuc4.continuous.comp (continuous_id.prodMk continuous_const) }
        have hFm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Fm :=
          g_m.contMDiff_extMap.comp
            ((hhy_cd.comp contDiff_euc4ToEuc2Prod.fst).prodMk contDiff_euc4ToEuc2Prod.snd).contMDiff
        have hFm_diff : DifferentiableAt ℝ (e_a ∘ Fm) (euc2ProdToEuc4 (invOf y y, 0)) := by
          have h0 : Fm (euc2ProdToEuc4 (invOf y y, 0)) = g.core a₀ := by
            rw [hga₀]; simpa [Fm, γ_y, euc4ToEuc2Prod_euc2ProdToEuc4] using hγy_0
          have h1 := ((contMDiffOn_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas (g.core a₀))).contMDiffAt
            (e_a.open_source.mem_nhds (h0.symm ▸ mem_chart_source Euc4 (g.core a₀)))).comp _
            (hFm_sm.contMDiffAt (x := euc2ProdToEuc4 (invOf y y, 0)))
          exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
        have hcomp_eq : e_a ∘ γ_y = (e_a ∘ Fm) ∘ incl := by
          funext u; simp [γ_y, Fm, incl, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hfd_eq : fderiv ℝ (e_a ∘ γ_y) (invOf y y) =
            (fderiv ℝ (e_a ∘ Fm) (euc2ProdToEuc4 (invOf y y, 0))).comp incl := by
          rw [hcomp_eq,
            fderiv_comp (invOf y y) (by simpa [incl] using hFm_diff) incl.differentiableAt,
            incl.fderiv]
          rfl
        rw [hfd_eq]
        intro u₁ u₂ hEq
        have h1 := hFm_bij.1 hEq
        have := congrArg (fun z => (euc4ToEuc2Prod z).1) h1
        simpa [incl, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hinj_h : Function.Injective (fderiv ℝ h (invOf y y)) := fun u₁ u₂ hEq =>
        hinj_γ (by rw [hchain]; simp [hEq])
      have hbij_h : Function.Bijective (fderiv ℝ h (invOf y y)).toLinearMap :=
        ⟨hinj_h, LinearMap.injective_iff_surjective.mp hinj_h⟩
      intro h0
      let hinv := LinearEquiv.ofBijective (fderiv ℝ h (invOf y y)).toLinearMap hbij_h
      have hprod : LinearMap.det (hinv.symm.toLinearMap.comp (fderiv ℝ h (invOf y y)).toLinearMap) = 1 := by
        rw [show hinv.symm.toLinearMap.comp (fderiv ℝ h (invOf y y)).toLinearMap = LinearMap.id by
          apply LinearMap.ext; intro v
          simpa [LinearMap.comp_apply, hinv] using hinv.symm_apply_apply v, LinearMap.det_id]
      rw [LinearMap.det_comp, h0, mul_zero] at hprod; norm_num at hprod
    refine ⟨a₀, ρ, h, hρ_pos, hga₀, h_0, h_cd, h_diff, hdet_ne, h_eq, fun u hu hne => hP_nbad u ⟨hu, hne⟩⟩
  have hbranch_ex : ∃ (φ_fn : SphereS2 → SphereS2) (ρ_fn : SphereS2 → ℝ) (h_fn : SphereS2 → Euc 2 → Euc 2),
      (∀ y, 0 < ρ_fn y) ∧ (∀ y, g.core (φ_fn y) = g_m.core y) ∧
      (∀ y, h_fn y (invOf y y) = invOf (φ_fn y) (φ_fn y)) ∧
      (∀ y, ContDiffOn ℝ 2 (h_fn y) (Metric.ball (invOf y y) (ρ_fn y))) ∧
      (∀ y, DifferentiableAt ℝ (h_fn y) (invOf y y)) ∧
      (∀ y, LinearMap.det (fderiv ℝ (h_fn y) (invOf y y)).toLinearMap ≠ 0) ∧
      (∀ y, ∀ u ∈ Metric.ball (invOf y y) (ρ_fn y),
        g_m.extMap (hemiOf y u, 0) = g.extMap (hemiOf (φ_fn y) (h_fn y u), 0)) ∧
      (∀ y, ∀ u ∈ Metric.ball (invOf y y) (ρ_fn y), u ≠ invOf y y →
        (⟨hemiOf y u, hhemi_mem y u⟩ : SphereS2) ∉ Y_bad) := by
    choose φ_fn ρ_fn h_fn h1 h2 h3 h4 h5 h6 h7 h8 using hbranch
    exact ⟨φ_fn, ρ_fn, h_fn, h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨φ_fn, ρ_fn, h_fn, hρ_fn_pos, hφ_eq, hh_0, hh_cd, hh_diff, hh_det, hh_eq, hh_nbad⟩ := hbranch_ex
  have hφ_local : ∀ (y : SphereS2) (u : Euc 2), u ∈ Metric.ball (invOf y y) (ρ_fn y) →
      φ_fn ⟨hemiOf y u, hhemi_mem y u⟩ =
        ⟨hemiOf (φ_fn y) (h_fn y u), hhemi_mem (φ_fn y) (h_fn y u)⟩ := by
    intro y u hu
    by_cases hu0 : u = invOf y y
    · subst hu0
      have h1 : (⟨hemiOf y (invOf y y), hhemi_mem y (invOf y y)⟩ : SphereS2) = y :=
        Subtype.ext ((swarmW09C_sphere_local_chart y).2.2.2.2.2.1 y
          (swarmW09C_sphere_local_chart y).2.2.2.1)
      have h2 : (⟨hemiOf (φ_fn y) (invOf (φ_fn y) (φ_fn y)),
          hhemi_mem (φ_fn y) (invOf (φ_fn y) (φ_fn y))⟩ : SphereS2) = φ_fn y :=
        Subtype.ext ((swarmW09C_sphere_local_chart (φ_fn y)).2.2.2.2.2.1 (φ_fn y)
          (swarmW09C_sphere_local_chart (φ_fn y)).2.2.2.1)
      rw [h1, hh_0 y, h2]
    · have hnb : (⟨hemiOf y u, hhemi_mem y u⟩ : SphereS2) ∉ Y_bad := hh_nbad y u hu hu0
      have hEq1 : g.core (φ_fn ⟨hemiOf y u, hhemi_mem y u⟩) =
          g_m.core ⟨hemiOf y u, hhemi_mem y u⟩ := hφ_eq _
      have hEq2 : g.core ⟨hemiOf (φ_fn y) (h_fn y u), hhemi_mem (φ_fn y) (h_fn y u)⟩ =
          g_m.core ⟨hemiOf y u, hhemi_mem y u⟩ :=
        (g.extMap_eq ⟨hemiOf (φ_fn y) (h_fn y u), hhemi_mem (φ_fn y) (h_fn y u)⟩
          ⟨0, mem_closedBall_self zero_le_one⟩).symm.trans
          ((hh_eq y u hu).symm.trans
            (g_m.extMap_eq ⟨hemiOf y u, hhemi_mem y u⟩ ⟨0, mem_closedBall_self zero_le_one⟩))
      by_contra hne
      have hdp : φ_fn ⟨hemiOf y u, hhemi_mem y u⟩ ∈ DP_g :=
        ⟨(_, _), ⟨hne, hEq1.trans hEq2.symm⟩, rfl⟩
      exact hnb ⟨φ_fn ⟨hemiOf y u, hhemi_mem y u⟩, hdp, hEq1⟩
  have hφ_cont : Continuous φ_fn := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨_, _, hgy_o, hy_gy, hinv_c, hhy_inv, _, _⟩ := swarmW09C_sphere_local_chart y
    let U : Set SphereS2 := goodOf y ∩ invOf y ⁻¹' Metric.ball (invOf y y) (ρ_fn y)
    have hU_o : IsOpen U := hinv_c.isOpen_inter_preimage hgy_o Metric.isOpen_ball
    have hyU : y ∈ U := by
      refine ⟨hy_gy, ?_⟩
      show invOf y y ∈ Metric.ball (invOf y y) (ρ_fn y)
      rw [Metric.mem_ball, dist_self]
      exact hρ_fn_pos y
    have hev : φ_fn =ᶠ[𝓝 y] fun z =>
        ⟨hemiOf (φ_fn y) (h_fn y (invOf y z)), hhemi_mem (φ_fn y) (h_fn y (invOf y z))⟩ :=
      Filter.eventually_of_mem (hU_o.mem_nhds hyU) fun z hz => by
        have hze : z = ⟨hemiOf y (invOf y z), hhemi_mem y (invOf y z)⟩ :=
          Subtype.ext (hhy_inv z hz.1).symm
        conv_lhs => rw [hze]
        exact hφ_local y (invOf y z) hz.2
    refine ContinuousAt.congr ?_ hev.symm
    have h1 : ContinuousAt (invOf y) y := hinv_c.continuousAt (hgy_o.mem_nhds hy_gy)
    have h2 : ContinuousAt (h_fn y) (invOf y y) := (hh_diff y).continuousAt
    have h3 : Continuous (fun w : Euc 2 =>
        (⟨hemiOf (φ_fn y) w, hhemi_mem (φ_fn y) w⟩ : SphereS2)) :=
      (swarmW09C_sphere_local_chart (φ_fn y)).1.continuous.subtype_mk _
    exact h3.continuousAt.comp (h2.comp h1)
  have hφ_loc : ∀ (y : SphereS2) (V : Set SphereS2), IsOpen V → y ∈ V →
      ∃ U ⊆ V, IsOpen U ∧ y ∈ U ∧ IsOpen (φ_fn '' U) ∧ Set.InjOn φ_fn U := by
    intro y V hVo hyV
    obtain ⟨hhy_cd, _, hgy_o, hy_gy, hinv_c, hhy_inv, hiny_h, _⟩ := swarmW09C_sphere_local_chart y
    obtain ⟨hha_cd, _, hga_o, ha_ga, hinva_c, hha_inv, hinva_h, _⟩ :=
      swarmW09C_sphere_local_chart (φ_fn y)
    have hbij_h : Function.Bijective (fderiv ℝ (h_fn y) (invOf y y)) :=
      (LinearMap.equivOfDetNeZero (fderiv ℝ (h_fn y) (invOf y y)).toLinearMap (hh_det y)).bijective
    let f' : Euc 2 ≃L[ℝ] Euc 2 :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ (h_fn y) (invOf y y))
        (LinearMap.ker_eq_bot.mpr hbij_h.1) (LinearMap.range_eq_top.mpr hbij_h.2)
    have hcd_at : ContDiffAt ℝ 2 (h_fn y) (invOf y y) :=
      (hh_cd y).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hρ_fn_pos y)))
    have hstrict : HasStrictFDerivAt (h_fn y) (f' : Euc 2 →L[ℝ] Euc 2) (invOf y y) :=
      hcd_at.hasStrictFDerivAt_fderiv (by simp)
    let hloc := hstrict.toOpenPartialHomeomorph (h_fn y)
    let fH : Euc 2 → SphereS2 := fun u => ⟨hemiOf y u, hhemi_mem y u⟩
    let fA : Euc 2 → SphereS2 := fun w => ⟨hemiOf (φ_fn y) w, hhemi_mem (φ_fn y) w⟩
    have hfH_0 : fH (invOf y y) = y := Subtype.ext (hhy_inv y hy_gy)
    let B_u : Set (Euc 2) :=
      Metric.ball (invOf y y) (ρ_fn y) ∩ hloc.source ∩ (fH ⁻¹' (V ∩ goodOf y))
    have hBu_o : IsOpen B_u :=
      (Metric.isOpen_ball.inter hloc.open_source).inter
        ((hVo.inter hgy_o).preimage (hhy_cd.continuous.subtype_mk _))
    have hu0_Bu : invOf y y ∈ B_u :=
      ⟨⟨Metric.mem_ball_self (hρ_fn_pos y), hstrict.mem_toOpenPartialHomeomorph_source⟩,
        by change fH (invOf y y) ∈ V ∩ goodOf y; rw [hfH_0]; exact ⟨hyV, hy_gy⟩⟩
    have hfA_0 : fA (h_fn y (invOf y y)) = φ_fn y := by
      rw [hh_0 y]; exact Subtype.ext (hha_inv (φ_fn y) ha_ga)
    let B_u' : Set (Euc 2) := B_u ∩ ((fA ∘ h_fn y) ⁻¹' goodOf (φ_fn y))
    have hcont_Bu : ContinuousOn (fA ∘ h_fn y) B_u :=
      (hha_cd.continuous.subtype_mk _).comp_continuousOn
        ((hh_cd y).continuousOn.mono (by exact fun u hu => hu.1.1))
    have hBu'_o : IsOpen B_u' := hcont_Bu.isOpen_inter_preimage hBu_o hga_o
    have hu0_Bu' : invOf y y ∈ B_u' :=
      ⟨hu0_Bu, by change fA (h_fn y (invOf y y)) ∈ goodOf (φ_fn y); rw [hfA_0]; exact ha_ga⟩
    let U : Set SphereS2 := fH '' B_u'
    have hU_eq : U = goodOf y ∩ invOf y ⁻¹' B_u' := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨hu.1.2.2, ?_⟩
        change invOf y (fH u) ∈ B_u'
        dsimp only [fH, invOf, hemiOf]
        rwa [hiny_h u]
      · rintro ⟨hzg, hzi⟩
        exact ⟨invOf y z, hzi, Subtype.ext (hhy_inv z hzg)⟩
    have hU_o : IsOpen U := by rw [hU_eq]; exact hinv_c.isOpen_inter_preimage hgy_o hBu'_o
    have hW_o : IsOpen (h_fn y '' B_u') :=
      hloc.isOpen_image_of_subset_source hBu'_o fun u hu => hu.1.1.2
    have hφU_eq : φ_fn '' U = goodOf (φ_fn y) ∩ invOf (φ_fn y) ⁻¹' (h_fn y '' B_u') := by
      ext q; constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rw [hφ_local y u hu.1.1.1]
        refine ⟨hu.2, u, hu, ?_⟩
        dsimp only [invOf, hemiOf]
        exact (hinva_h (h_fn y u)).symm
      · rintro ⟨hqg, u, hu, hEq⟩
        refine ⟨fH u, ⟨u, hu, rfl⟩, ?_⟩
        rw [hφ_local y u hu.1.1.1]
        apply Subtype.ext
        change hemiOf (φ_fn y) (h_fn y u) = q.1
        rw [hEq]
        dsimp only [hemiOf, invOf]
        exact hha_inv q hqg
    have hφU_o : IsOpen (φ_fn '' U) := by
      rw [hφU_eq]; exact hinva_c.isOpen_inter_preimage hga_o hW_o
    refine ⟨U, ?_, hU_o, ⟨invOf y y, hu0_Bu', hfH_0⟩, hφU_o, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩; exact hu.1.2.1
    · rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hEq
      rw [hφ_local y u₁ hu₁.1.1.1, hφ_local y u₂ hu₂.1.1.1] at hEq
      have h1 := congrArg (invOf (φ_fn y)) hEq
      dsimp only [invOf, hemiOf] at h1
      rw [hinva_h, hinva_h] at h1
      have h2 : u₁ = u₂ := hloc.injOn hu₁.1.1.2 hu₂.1.1.2 h1
      rw [h2]
  have hφ_ug : φ_fn u_g = u_g := hu_g_simple _ ((hφ_eq u_g).trans ((hu_g_pre u_g).mpr rfl))
  have hφ_uniq : ∀ y : SphereS2, φ_fn y = φ_fn u_g → y = u_g := fun y hy => by
    rw [hφ_ug] at hy
    exact (hu_g_pre y).mp ((hφ_eq y).symm.trans (by rw [hy]))
  have hφ_bij : Function.Bijective φ_fn :=
    swarmW09C_bijective_of_local_open_inj_unique_fiber swarmW09C_isConnected_sphereS2
      φ_fn hφ_cont hφ_loc u_g hφ_uniq
  let φ : SphereS2 ≃ₜ SphereS2 :=
    hφ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ_fn hφ_bij)
  let sgnFn : SphereS2 → ℤ := fun y =>
    if 0 < LinearMap.det (fderiv ℝ (h_fn y) (invOf y y)).toLinearMap then 1 else -1
  have hsgn_loc : ∀ y : SphereS2, ∀ᶠ z in 𝓝 y, sgnFn z = sgnFn y := by
    intro y
    let a := φ_fn y
    have hdet_cont : ContinuousOn
        (fun u => LinearMap.det (fderiv ℝ (h_fn y) u).toLinearMap)
        (Metric.ball (invOf y y) (ρ_fn y)) := by
      have hfd_c : ContinuousOn (fderiv ℝ (h_fn y)) (Metric.ball (invOf y y) (ρ_fn y)) :=
        (hh_cd y).continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
      let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      have hmat : Continuous (fun L : Euc 2 →L[ℝ] Euc 2 =>
          LinearMap.det L.toLinearMap) := by
        have heq : (fun L : Euc 2 →L[ℝ] Euc 2 => LinearMap.det L.toLinearMap) =
            fun L => Matrix.det (LinearMap.toMatrix b b L.toLinearMap) := by
          funext L; exact (LinearMap.det_toMatrix b L.toLinearMap).symm
        rw [heq]
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        have : (fun L : Euc 2 →L[ℝ] Euc 2 => LinearMap.toMatrix b b L.toLinearMap i j) =
            fun L => L (b j) i := by
          funext L; simp [LinearMap.toMatrix_apply, b]
        rw [this]
        exact ((continuous_apply i).comp ((EuclideanSpace.equiv (Fin 2) ℝ).continuous)).comp
          (ContinuousLinearMap.apply ℝ (Euc 2) (b j)).continuous
      exact hmat.comp_continuousOn hfd_c
    have hdet_sgn_ev : ∀ᶠ u in 𝓝 (invOf y y),
        (0 < LinearMap.det (fderiv ℝ (h_fn y) u).toLinearMap) ↔
        (0 < LinearMap.det (fderiv ℝ (h_fn y) (invOf y y)).toLinearMap) := by
      have hc := hdet_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hρ_fn_pos y)))
      rcases lt_or_gt_of_ne (hh_det y) with hneg | hpos
      · exact (hc.eventually (gt_mem_nhds hneg)).mono fun u hu =>
          ⟨fun h => absurd h (not_lt.mpr hu.le), fun h => absurd h (not_lt.mpr hneg.le)⟩
      · exact (hc.eventually (lt_mem_nhds hpos)).mono fun u hu =>
          ⟨fun _ => hpos, fun _ => hu⟩
    obtain ⟨_, _, hgy_o, hy_gy, hinvy_c, hhy_inv, _, _⟩ := swarmW09C_sphere_local_chart y
    obtain ⟨_, _, hga_o, ha_ga, _, _, hinva_h, _⟩ := swarmW09C_sphere_local_chart a
    have hU1 : ∀ᶠ z in 𝓝 y, z ∈ goodOf y ∧ invOf y z ∈ Metric.ball (invOf y y) (ρ_fn y) ∧
        ((0 < LinearMap.det (fderiv ℝ (h_fn y) (invOf y z)).toLinearMap) ↔
          (0 < LinearMap.det (fderiv ℝ (h_fn y) (invOf y y)).toLinearMap)) := by
      have hinvy_at : ContinuousAt (invOf y) y := hinvy_c.continuousAt (hgy_o.mem_nhds hy_gy)
      filter_upwards [hgy_o.mem_nhds hy_gy,
        hinvy_at.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hρ_fn_pos y))),
        hinvy_at.preimage_mem_nhds hdet_sgn_ev] with z h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hU2 : ∀ᶠ z in 𝓝 y, φ_fn z ∈ goodOf a :=
      hφ_cont.continuousAt.preimage_mem_nhds (hga_o.mem_nhds ha_ga)
    filter_upwards [hU1, hU2] with z ⟨hz_gy, hz_ball, hz_det_iff⟩ hφz_ga
    have htrans_lemma : ∀ (p q : SphereS2), q ∈ goodOf p →
        ∃ (t : Euc 2 → Euc 2),
          DifferentiableAt ℝ t (invOf q q) ∧
          0 < LinearMap.det (fderiv ℝ t (invOf q q)).toLinearMap ∧
          t (invOf q q) = invOf p q ∧
          (∀ᶠ u in 𝓝 (invOf q q), hemiOf p (t u) = hemiOf q u) := fun p q hqp => by
      by_cases hp : 0 ≤ p.1 2 <;> by_cases hq : 0 ≤ q.1 2
      · refine ⟨id, differentiableAt_id, by rw [fderiv_id]; simp,
          by simp [invOf, hp, hq], Filter.Eventually.of_forall fun u => by simp [hemiOf, hp, hq]⟩
      · have hq_gt : -(1 / 2 : ℝ) < q.1 2 := by simpa [goodOf, hp] using hqp
        have hq_lt : q.1 2 < 0 := not_le.mp hq
        have hu_ne : sphereUMinus q ≠ 0 := fun h0 => by
          have := sphereS2HemisphereMinusOriented_uMinus (y := q) (by linarith)
          rw [h0] at this
          have h2 := congrArg (fun v : Euc 3 => v 2) this
          simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom] at h2
          linarith
        obtain ⟨hd, hdp⟩ := swarmW09C_sphereEqTrans_diff_det_pos hu_ne
        refine ⟨swarmW09CSphereEqTrans, by simpa [invOf, hq] using hd, by simpa [invOf, hq] using hdp, ?_, ?_⟩
        · simp only [invOf, hp, hq, ↓reduceIte]
          have h1 := swarmW09C_sphereEqTrans_eq_uPlus_minus hu_ne
          have h2 : (⟨sphereS2HemisphereMinusOriented (sphereUMinus q),
              sphereS2HemisphereMinusOriented_mem_sphere _⟩ : SphereS2) = q :=
            Subtype.ext (sphereS2HemisphereMinusOriented_uMinus (by linarith))
          rw [h2] at h1; exact h1.symm
        · filter_upwards [isOpen_ne.mem_nhds (by simpa [invOf, hq] using hu_ne)] with u hu
          simp only [hemiOf, hp, hq, ↓reduceIte]
          exact swarmW09C_sphereEqTrans_eq_plus_of_minus hu
      · have hq_lt : q.1 2 < 1 / 2 := by simpa [goodOf, hp] using hqp
        have hu_ne : sphereUPlus q ≠ 0 := fun h0 => by
          have := sphereS2HemispherePlus_uPlus (y := q) (by linarith)
          rw [h0] at this
          have h2 := congrArg (fun v : Euc 3 => v 2) this
          simp [sphereS2HemispherePlus, stereoDenom] at h2
          linarith
        obtain ⟨hd, hdp⟩ := swarmW09C_sphereEqTrans_diff_det_pos hu_ne
        refine ⟨swarmW09CSphereEqTrans, by simpa [invOf, hq] using hd, by simpa [invOf, hq] using hdp, ?_, ?_⟩
        · simp only [invOf, hp, hq, ↓reduceIte]
          have h1 := swarmW09C_sphereEqTrans_eq_uMinus_plus hu_ne
          have h2 : (⟨sphereS2HemispherePlus (sphereUPlus q),
              sphereS2HemispherePlus_mem_sphere _⟩ : SphereS2) = q :=
            Subtype.ext (sphereS2HemispherePlus_uPlus (by linarith))
          rw [h2] at h1; exact h1.symm
        · filter_upwards [isOpen_ne.mem_nhds (by simpa [invOf, hq] using hu_ne)] with u hu
          simp only [hemiOf, hp, hq, ↓reduceIte]
          have htne : swarmW09CSphereEqTrans u ≠ 0 := fun h0 => by
            have := swarmW09C_sphereEqTrans_invol hu; rw [h0] at this; apply hu; rw [← this]
            ext i; fin_cases i <;> simp [swarmW09CSphereEqTrans]
          have h1 := swarmW09C_sphereEqTrans_eq_plus_of_minus htne
          rw [swarmW09C_sphereEqTrans_invol hu] at h1; exact h1.symm
      · refine ⟨id, differentiableAt_id, by rw [fderiv_id]; simp,
          by simp [invOf, hp, hq], Filter.Eventually.of_forall fun u => by simp [hemiOf, hp, hq]⟩
    have htrans_out : ∀ (p q : SphereS2), q ∈ goodOf p →
        ∃ (t : Euc 2 → Euc 2),
          DifferentiableAt ℝ t (invOf p q) ∧
          0 < LinearMap.det (fderiv ℝ t (invOf p q)).toLinearMap ∧
          (∀ᶠ w in 𝓝 (invOf p q), t w = invOf q ⟨hemiOf p w, hhemi_mem p w⟩) := fun p q hqp => by
      by_cases hp : 0 ≤ p.1 2 <;> by_cases hq : 0 ≤ q.1 2
      · refine ⟨id, differentiableAt_id, by rw [fderiv_id]; simp,
          Filter.Eventually.of_forall fun w => by
            simp only [id_eq, invOf, hemiOf, hp, hq, ↓reduceIte]
            exact (sphereUPlus_sphereS2HemispherePlus w).symm⟩
      · have hq_gt : -(1 / 2 : ℝ) < q.1 2 := by simpa [goodOf, hp] using hqp
        have hq_lt : q.1 2 < 0 := not_le.mp hq
        have hw_ne : sphereUPlus q ≠ 0 := fun h0 => by
          have := sphereS2HemispherePlus_uPlus (y := q) (by linarith)
          rw [h0] at this
          have h2 := congrArg (fun v : Euc 3 => v 2) this
          simp [sphereS2HemispherePlus, stereoDenom] at h2
          linarith
        obtain ⟨hd, hdp⟩ := swarmW09C_sphereEqTrans_diff_det_pos hw_ne
        refine ⟨swarmW09CSphereEqTrans, by simpa [invOf, hp] using hd, by simpa [invOf, hp] using hdp, ?_⟩
        filter_upwards [isOpen_ne.mem_nhds (by simpa [invOf, hp] using hw_ne)] with w hw
        simp only [invOf, hemiOf, hp, hq, ↓reduceIte]
        exact (swarmW09C_sphereEqTrans_eq_uMinus_plus hw).symm
      · have hq_lt : q.1 2 < 1 / 2 := by simpa [goodOf, hp] using hqp
        have hw_ne : sphereUMinus q ≠ 0 := fun h0 => by
          have := sphereS2HemisphereMinusOriented_uMinus (y := q) (by linarith)
          rw [h0] at this
          have h2 := congrArg (fun v : Euc 3 => v 2) this
          simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom] at h2
          linarith
        obtain ⟨hd, hdp⟩ := swarmW09C_sphereEqTrans_diff_det_pos hw_ne
        refine ⟨swarmW09CSphereEqTrans, by simpa [invOf, hp] using hd, by simpa [invOf, hp] using hdp, ?_⟩
        filter_upwards [isOpen_ne.mem_nhds (by simpa [invOf, hp] using hw_ne)] with w hw
        simp only [invOf, hemiOf, hp, hq, ↓reduceIte]
        exact (swarmW09C_sphereEqTrans_eq_uPlus_minus hw).symm
      · refine ⟨id, differentiableAt_id, by rw [fderiv_id]; simp,
          Filter.Eventually.of_forall fun w => by
            simp only [id_eq, invOf, hemiOf, hp, hq, ↓reduceIte]
            exact (sphereUMinus_sphereS2HemisphereMinusOriented w).symm⟩
    obtain ⟨t_in, htin_d, htin_pos, htin_0, htin_ev⟩ := htrans_lemma y z hz_gy
    obtain ⟨t_out, htout_d, htout_pos, htout_ev⟩ := htrans_out a (φ_fn z) hφz_ga
    have hhy_val : h_fn y (invOf y z) = invOf a (φ_fn z) := by
      have h1 := hφ_local y (invOf y z) hz_ball
      have h2 : (⟨hemiOf y (invOf y z), hhemi_mem y (invOf y z)⟩ : SphereS2) = z :=
        Subtype.ext (hhy_inv z hz_gy)
      rw [h2] at h1
      have h3 := congrArg (invOf a) h1
      dsimp only [a, invOf, hemiOf] at h3 ⊢
      rw [hinva_h] at h3
      exact h3.symm
    have hhy_diff_z : DifferentiableAt ℝ (h_fn y) (invOf y z) :=
      ((hh_cd y).contDiffAt (Metric.isOpen_ball.mem_nhds hz_ball)).differentiableAt (by simp)
    have hcomp_ev : h_fn z =ᶠ[𝓝 (invOf z z)] t_out ∘ h_fn y ∘ t_in := by
      have ht1 : ∀ᶠ u in 𝓝 (invOf z z), t_in u ∈ Metric.ball (invOf y y) (ρ_fn y) :=
        htin_d.continuousAt.preimage_mem_nhds (by rw [htin_0]; exact Metric.isOpen_ball.mem_nhds hz_ball)
      have ht2 : ∀ᶠ u in 𝓝 (invOf z z),
          t_out (h_fn y (t_in u)) =
            invOf (φ_fn z) ⟨hemiOf a (h_fn y (t_in u)), hhemi_mem a (h_fn y (t_in u))⟩ := by
        have hca : ContinuousAt (h_fn y) (t_in (invOf z z)) := by
          rw [htin_0]; exact hhy_diff_z.continuousAt
        have hc' : ContinuousAt (fun u => h_fn y (t_in u)) (invOf z z) :=
          hca.comp htin_d.continuousAt
        exact hc'.preimage_mem_nhds (by rw [htin_0, hhy_val]; exact htout_ev)
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hρ_fn_pos z)),
        htin_ev, ht1, ht2] with u hu_z hu_hemi hu_b hu_out
      have hl1 := hφ_local z u hu_z
      have hl2 := hφ_local y (t_in u) hu_b
      have hsub : (⟨hemiOf z u, hhemi_mem z u⟩ : SphereS2) =
          ⟨hemiOf y (t_in u), hhemi_mem y (t_in u)⟩ := Subtype.ext hu_hemi.symm
      rw [hsub, hl2] at hl1
      have h3 := congrArg (invOf (φ_fn z)) hl1
      dsimp only [invOf, hemiOf] at h3
      rw [(swarmW09C_sphere_local_chart (φ_fn z)).2.2.2.2.2.2.1 (h_fn z u)] at h3
      exact h3.symm.trans hu_out.symm
    have hfd_comp : fderiv ℝ (h_fn z) (invOf z z) =
        ((fderiv ℝ t_out (invOf a (φ_fn z))).comp (fderiv ℝ (h_fn y) (invOf y z))).comp
          (fderiv ℝ t_in (invOf z z)) := by
      rw [hcomp_ev.fderiv_eq]
      have h1 : DifferentiableAt ℝ (t_out ∘ h_fn y) (t_in (invOf z z)) := by
        rw [htin_0]; exact (hhy_val.symm ▸ htout_d).comp (invOf y z) hhy_diff_z
      have hstep1 := fderiv_comp (invOf z z) h1 htin_d
      have hstep2 := fderiv_comp (invOf y z) (hhy_val.symm ▸ htout_d) hhy_diff_z
      rw [show t_out ∘ h_fn y ∘ t_in = (t_out ∘ h_fn y) ∘ t_in from rfl,
        hstep1, htin_0, hstep2, hhy_val]
    have hdet_eq : LinearMap.det (fderiv ℝ (h_fn z) (invOf z z)).toLinearMap =
        LinearMap.det (fderiv ℝ t_out (invOf a (φ_fn z))).toLinearMap *
        LinearMap.det (fderiv ℝ (h_fn y) (invOf y z)).toLinearMap *
        LinearMap.det (fderiv ℝ t_in (invOf z z)).toLinearMap := by
      rw [hfd_comp]; simp [LinearMap.det_comp]
    have hiff : (0 < LinearMap.det (fderiv ℝ (h_fn z) (invOf z z)).toLinearMap) ↔
        (0 < LinearMap.det (fderiv ℝ (h_fn y) (invOf y y)).toLinearMap) := by
      rw [hdet_eq, ← hz_det_iff]
      constructor
      · intro hpos
        by_contra hle; push Not at hle
        have : LinearMap.det (fderiv ℝ t_out (invOf a (φ_fn z))).toLinearMap *
            LinearMap.det (fderiv ℝ (h_fn y) (invOf y z)).toLinearMap *
            LinearMap.det (fderiv ℝ t_in (invOf z z)).toLinearMap ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos htout_pos.le hle) htin_pos.le
        linarith
      · intro hpos; exact mul_pos (mul_pos htout_pos hpos) htin_pos
    dsimp only [sgnFn]; simp only [hiff]
  let σ : ℤ := sgnFn u_g
  have hσ_pm : σ = 1 ∨ σ = -1 := by
    dsimp only [σ, sgnFn]; split_ifs <;> simp
  have hsgn_all : ∀ y : SphereS2, sgnFn y = σ :=
    swarmW09C_locallyConstant_eq_const swarmW09C_isConnected_sphereS2 sgnFn hsgn_loc u_g
  refine ⟨φ, σ, hσ_pm, hφ_ug, fun y => (hφ_eq y).symm, fun orient α x y hEq => ?_⟩
  have hφy : φ y = φ_fn y := rfl
  rw [hφy]
  have hy_good := (swarmW09C_sphere_local_chart y).2.2.2.1
  have ha_good := (swarmW09C_sphere_local_chart (φ_fn y)).2.2.2.1
  rw [(swarmW09C_sphere_local_chart y).2.2.2.2.2.2.2 orient g_m α x y hy_good hEq]
  have hev : (fun u => g_m.extMap (hemiOf y u, 0)) =ᶠ[𝓝 (invOf y y)]
      (fun w => g.extMap (hemiOf (φ_fn y) w, 0)) ∘ h_fn y :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hρ_fn_pos y)))
      (hh_eq y)
  rw [swarmW09C_manifoldTransverseSign4D_congr_right orient hev]
  have hEq' : α x = g.extMap (hemiOf (φ_fn y) (h_fn y (invOf y y)), 0) := by
    rw [hh_0 y]
    dsimp only [hemiOf, invOf]
    rw [(swarmW09C_sphere_local_chart (φ_fn y)).2.2.2.2.2.1 (φ_fn y) ha_good]
    exact hEq.trans ((hφ_eq y).symm.trans (g.extMap_eq (φ_fn y) ⟨0, mem_closedBall_self zero_le_one⟩).symm)
  have hβ_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun w => g.extMap (hemiOf (φ_fn y) w, 0)) :=
    g.contMDiff_extMap.comp ((swarmW09C_sphere_local_chart (φ_fn y)).1.prodMk contDiff_const).contMDiff
  have hβ_diff : DifferentiableAt ℝ
      (chartAt Euc4 (g.extMap (hemiOf (φ_fn y) (h_fn y (invOf y y)), 0)) ∘
        fun w => g.extMap (hemiOf (φ_fn y) w, 0)) (h_fn y (invOf y y)) := by
    have h1 := hβ_sm.contMDiffAt (x := h_fn y (invOf y y))
    rw [contMDiffAt_iff] at h1
    have hcd : ContDiffAt ℝ ∞
        (chartAt Euc4 (g.extMap (hemiOf (φ_fn y) (h_fn y (invOf y y)), 0)) ∘
          fun w => g.extMap (hemiOf (φ_fn y) w, 0)) (h_fn y (invOf y y)) := by
      rw [← contDiffWithinAt_univ]
      simpa [modelWithCornersSelf_coe, Function.comp_def] using h1.2
    exact hcd.differentiableAt (by simp)
  rw [swarmW09C_manifoldTransverseSign4D_comp_diffeo_right orient hEq' hβ_diff (hh_diff y) (hh_det y),
    show (if 0 < LinearMap.det (fderiv ℝ (h_fn y) (invOf y y)).toLinearMap then (1 : ℤ) else -1) = σ
      from hsgn_all y,
    hh_0 y]
  congr 1
  exact ((swarmW09C_sphere_local_chart (φ_fn y)).2.2.2.2.2.2.2 orient g α x (φ_fn y) ha_good
    (hEq.trans (hφ_eq y).symm)).symm

/-- Right-side wrapper around `sphere_punctured_param_constant_sign` for inner dual-cap maps. -/
lemma swarmW09C_hemiMinus_const_orientSign (u₀ : SphereS2) (x₀ : Euc 2) {c : ℝ} (hc : 0 < c) :
    ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧
      ∀ (orient : SmoothOrientation4D M) {K : Set M} (G : CInfFramedSphere M K)
        (α : Euc 2 → M) (z x : Euc 2),
        let y : SphereS2 := ⟨sphereReflectTo u₀ (sphereS2HemisphereMinus (c • (x - x₀))),
          sphereReflectTo_mem_sphere u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
        α z = G.core y →
        manifoldTransverseSign4D orient α
            (fun u => G.extMap (sphereReflectTo u₀ (sphereS2HemisphereMinus (c • (u - x₀))), 0)) z x =
          τ * manifoldTransverseSign4D orient α (sphereLocalCoreMap4D G y) z (sphereLocalCoord4D y) := by
  obtain ⟨τ, hτ, hspec⟩ := sphere_punctured_param_constant_sign u₀ x₀ hc
  refine ⟨τ, hτ, fun orient {K} G α z x hEq => ?_⟩
  let y : SphereS2 := ⟨sphereReflectTo u₀ (sphereS2HemisphereMinus (c • (x - x₀))),
    sphereReflectTo_mem_sphere u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
  have h0 : α z = G.extMap (sphereReflectTo u₀ (sphereS2HemisphereMinus (c • (x - x₀))), 0) :=
    hEq.trans (G.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩).symm
  have h1 : α z = sphereLocalCoreMap4D G y (sphereLocalCoord4D y) :=
    hEq.trans (swarmW09C_sphereLocalCoreMap4D_apply_coord G y).symm
  calc manifoldTransverseSign4D orient α
          (fun u => G.extMap (sphereReflectTo u₀ (sphereS2HemisphereMinus (c • (u - x₀))), 0)) z x
      = manifoldTransverseSign4D orient
          (fun u => G.extMap (sphereReflectTo u₀ (sphereS2HemisphereMinus (c • (u - x₀))), 0)) α x z :=
        (manifoldTransverseSign4D_swap orient h0).symm
    _ = τ * manifoldTransverseSign4D orient (sphereLocalCoreMap4D G y) α (sphereLocalCoord4D y) z :=
        hspec orient G α x z hEq.symm
    _ = τ * manifoldTransverseSign4D orient α (sphereLocalCoreMap4D G y) z (sphereLocalCoord4D y) := by
        rw [manifoldTransverseSign4D_swap orient h1]

end SphereReparamAndSigns

/-! ## Section 2: Simultaneous Constant-Pushoff Transverse Stability with Explicit Proximity -/

section ConstantPushoffStability

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Compact non-intersection persists under small uniform normal shifts `(v₁, v₂)`. -/
private lemma swarmW09C_compact_compl_disjoint_of_c0_small
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F₁ : X × Euc 2 → M} {F₂ : Y × Euc 2 → M}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {C : Set (X × Y)} (hC_cpt : IsCompact C)
    (hC_ne : ∀ z ∈ C, F₁ (z.1, 0) ≠ F₂ (z.2, 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ C, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < ε → ‖v₂‖ < ε →
      F₁ (z.1, v₁) ≠ F₂ (z.2, v₂) := by
  by_cases hCe : C = ∅
  · exact ⟨1, zero_lt_one, fun z hz => (hCe ▸ hz).elim⟩
  let g : (X × Y) × (Euc 2 × Euc 2) → ℝ := fun p => dist (F₁ (p.1.1, p.2.1)) (F₂ (p.1.2, p.2.2))
  have hg : Continuous g :=
    (hF₁.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).dist
      (hF₂.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
  have hopen : IsOpen {p : (X × Y) × (Euc 2 × Euc 2) | 0 < g p} := isOpen_lt continuous_const hg
  have hsub : C ×ˢ ({((0 : Euc 2), (0 : Euc 2))} : Set (Euc 2 × Euc 2)) ⊆ {p | 0 < g p} := by
    rintro ⟨z, ⟨v₁, v₂⟩⟩ ⟨hz, hv⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp hv)
    exact dist_pos.mpr (hC_ne z hz)
  obtain ⟨U, V, _, hVo, hCU, h0V, hUV⟩ :=
    generalized_tube_lemma hC_cpt isCompact_singleton hopen hsub
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hVo (0, 0) (h0V rfl)
  refine ⟨ε, hε_pos, fun z hz v₁ v₂ hv₁ hv₂ hEq => ?_⟩
  have hmem : (z, (v₁, v₂)) ∈ U ×ˢ V := ⟨hCU hz, hε_sub (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simpa [dist_eq_norm] using And.intro hv₁ hv₂)⟩
  have hpos : 0 < dist (F₁ (z.1, v₁)) (F₂ (z.2, v₂)) := hUV hmem
  rw [hEq, dist_self] at hpos; exact lt_irrefl _ hpos

/-- Pairwise disjoint ball radii around a finite subset of a metric space, bounded by `δ`. -/
private lemma swarmW09C_exists_disjoint_ball_radii {X : Type*} [MetricSpace X]
    {S : Set X} (hS : S.Finite) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (Metric.ball a r) (Metric.ball b r) := by
  classical
  let fs := hS.toFinset
  let pairs := (fs ×ˢ fs).filter fun p : X × X => p.1 ≠ p.2
  by_cases hp : pairs.Nonempty
  · let d := pairs.inf' hp fun p => dist p.1 p.2
    have hd : 0 < d := (Finset.lt_inf'_iff hp).mpr fun p hp' =>
      dist_pos.mpr (Finset.mem_filter.mp hp').2
    refine ⟨min δ (d / 3), lt_min hδ (by positivity), min_le_left _ _, fun a ha b hb hab => ?_⟩
    have hmem : (a, b) ∈ pairs := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hS.mem_toFinset.mpr ha, hS.mem_toFinset.mpr hb⟩, hab⟩
    have hle : min δ (d / 3) ≤ dist a b / 3 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right
        (Finset.inf'_le (fun p : X × X => dist p.1 p.2) hmem) (by norm_num))
    refine Set.disjoint_left.mpr fun x hxa hxb => ?_
    rw [Metric.mem_ball] at hxa hxb
    have htri : dist a b ≤ dist x a + dist x b := by rw [dist_comm x a]; exact dist_triangle a x b
    linarith [dist_pos.mpr hab]
  · refine ⟨δ, hδ, le_rfl, fun a ha b hb hab => ?_⟩
    exfalso; exact hp ⟨(a, b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hS.mem_toFinset.mpr ha, hS.mem_toFinset.mpr hb⟩, hab⟩⟩

/-- Assemble a bijection `S ≃ T` from pairwise-disjoint boxes around `p ∈ S` each containing a
unique element of `T`, with `T` covered by the boxes. -/
private lemma swarmW09C_equiv_of_local_unique_boxes {X : Type*} {S T : Set X}
    {B : S → Set X}
    (hdisj : Pairwise fun a b : S => Disjoint (B a) (B b))
    (huniq : ∀ p : S, ∃ q : T, q.1 ∈ B p ∧ ∀ q' : T, q'.1 ∈ B p → q' = q)
    (hcov : T ⊆ ⋃ p : S, B p) :
    ∃ e : S ≃ T, ∀ p : S, (e p).1 ∈ B p := by
  classical
  choose f hf_mem hf_uniq using huniq
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hEq => ?_, fun q => ?_⟩
    · by_contra hab
      exact Set.disjoint_left.mp (hdisj hab) (hf_mem a) (hEq ▸ hf_mem b)
    · obtain ⟨p, hp⟩ := mem_iUnion.mp (hcov q.2)
      exact ⟨p, (hf_uniq p q hp).symm⟩
  exact ⟨Equiv.ofBijective f hbij, fun p => hf_mem p⟩

/-- Local two-sphere constant-pushoff stability box around a single transverse intersection `(y₁, y₂)`. -/
private lemma swarmW09C_sphere_local_twoParam_box
    (orient : SmoothOrientation4D M)
    (horient_loc : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M, ∀ p ∈ e.source,
      ∀ᶠ q in 𝓝 p, orient.chartSign e q = orient.chartSign e p)
    {K : Set M} (G₁ G₂ : CInfFramedSphere M K)
    (hG₁_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G₁.framing (x, v)) ∘ sphereLocalFramedMap4D G₁ x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (hG₂_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G₂.framing (x, v)) ∘ sphereLocalFramedMap4D G₂ x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (y₁ y₂ : SphereS2) (hEq : G₁.core y₁ = G₂.core y₂)
    (htr : manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ y₁) (sphereLocalCoreMap4D G₂ y₂)
      (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r_box ε_p : ℝ) (_ : 0 < r_box) (_ : r_box ≤ δ) (_ : 0 < ε_p) (hε_le : ε_p ≤ 1 / 4),
      ∀ (v₁ v₂ : Euc 2) (_ : ‖v₁‖ < ε_p) (_ : ‖v₂‖ < ε_p),
        let H₁ := normalShearSphere G₁ (fun _ => v₁) contDiff_const (fun _ => by linarith [hε_le]) hG₁_bij
        let H₂ := normalShearSphere G₂ (fun _ => v₂) contDiff_const (fun _ => by linarith [hε_le]) hG₂_bij
        ∃ q : SphereS2 × SphereS2,
          q ∈ Metric.ball (y₁, y₂) r_box ∧ H₁.core q.1 = H₂.core q.2 ∧
          manifoldTransverseSign4D orient (sphereLocalCoreMap4D H₁ q.1) (sphereLocalCoreMap4D H₂ q.2)
            (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) =
          manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ y₁) (sphereLocalCoreMap4D G₂ y₂)
            (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ∧
          ∀ q' ∈ Metric.ball (y₁, y₂) r_box, H₁.core q'.1 = H₂.core q'.2 → q' = q := by
  classical
  obtain ⟨hhemi1_cd, hhemi1_S2, hgood1_open, hp1_good, hinv1_cont, hhemi1_inv, hinv1_hemi, hsgn1_hemi⟩ :=
    swarmW09C_sphere_local_chart y₁
  set hemi₁ : Euc 2 → Euc 3 :=
    if 0 ≤ y₁.1 2 then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
  set invH₁ : SphereS2 → Euc 2 := if 0 ≤ y₁.1 2 then sphereUPlus else sphereUMinus
  set good₁ : Set SphereS2 :=
    if 0 ≤ y₁.1 2 then {y | -(1 / 2 : ℝ) < y.1 2} else {y | y.1 2 < 1 / 2}
  obtain ⟨hhemi2_cd, hhemi2_S2, hgood2_open, hp2_good, hinv2_cont, hhemi2_inv, hinv2_hemi, hsgn2_hemi⟩ :=
    swarmW09C_sphere_local_chart y₂
  set hemi₂ : Euc 2 → Euc 3 :=
    if 0 ≤ y₂.1 2 then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
  set invH₂ : SphereS2 → Euc 2 := if 0 ≤ y₂.1 2 then sphereUPlus else sphereUMinus
  set good₂ : Set SphereS2 :=
    if 0 ≤ y₂.1 2 then {y | -(1 / 2 : ℝ) < y.1 2} else {y | y.1 2 < 1 / 2}
  let F₁ : Euc4 → M := fun z => G₁.extMap (hemi₁ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let F₂ : Euc4 → M := fun z => G₂.extMap (hemi₂ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hF₁ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₁ :=
    G₁.contMDiff_extMap.comp
      ((hhemi1_cd.comp contDiff_euc4ToEuc2Prod.fst).prodMk contDiff_euc4ToEuc2Prod.snd).contMDiff
  have hF₂ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₂ :=
    G₂.contMDiff_extMap.comp
      ((hhemi2_cd.comp contDiff_euc4ToEuc2Prod.fst).prodMk contDiff_euc4ToEuc2Prod.snd).contMDiff
  have hF₁_core : (fun u => F₁ (euc2ProdToEuc4 (u, 0))) = fun u => G₁.extMap (hemi₁ u, 0) := by
    funext u; simp [F₁, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hF₂_core : (fun v => F₂ (euc2ProdToEuc4 (v, 0))) = fun v => G₂.extMap (hemi₂ v, 0) := by
    funext v; simp [F₂, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEq0 : F₁ (euc2ProdToEuc4 (invH₁ y₁, 0)) = F₂ (euc2ProdToEuc4 (invH₂ y₂, 0)) := by
    rw [congrFun hF₁_core (invH₁ y₁), congrFun hF₂_core (invH₂ y₂),
      hhemi1_inv y₁ hp1_good, hhemi2_inv y₂ hp2_good,
      G₁.extMap_eq y₁ ⟨0, mem_closedBall_self zero_le_one⟩,
      G₂.extMap_eq y₂ ⟨0, mem_closedBall_self zero_le_one⟩]; exact hEq
  have hsgn_pair : ∀ (Ga Gb : CInfFramedSphere M K) (a b : SphereS2),
      a ∈ good₁ → b ∈ good₂ → Ga.core a = Gb.core b →
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D Ga a) (sphereLocalCoreMap4D Gb b)
        (sphereLocalCoord4D a) (sphereLocalCoord4D b) =
      manifoldTransverseSign4D orient (fun u => Ga.extMap (hemi₁ u, 0)) (fun v => Gb.extMap (hemi₂ v, 0))
        (invH₁ a) (invH₂ b) := fun Ga Gb a b ha hb hE => by
    have hGa_loc : sphereLocalCoreMap4D Ga a (sphereLocalCoord4D a) = Ga.core a :=
      swarmW09C_sphereLocalCoreMap4D_apply_coord Ga a
    rw [hsgn2_hemi orient Gb (sphereLocalCoreMap4D Ga a) (sphereLocalCoord4D a) b hb (hGa_loc.trans hE)]
    have hGb_h2 : Gb.extMap (hemi₂ (invH₂ b), 0) = Gb.core b := by
      rw [hhemi2_inv b hb]; exact Gb.extMap_eq b ⟨0, mem_closedBall_self zero_le_one⟩
    rw [← manifoldTransverseSign4D_swap orient (hGa_loc.trans (hE.trans hGb_h2.symm)),
      hsgn1_hemi orient Ga (fun v => Gb.extMap (hemi₂ v, 0)) (invH₂ b) a ha (hGb_h2.trans hE.symm)]
    have hGa_h1 : Ga.extMap (hemi₁ (invH₁ a), 0) = Ga.core a := by
      rw [hhemi1_inv a ha]; exact Ga.extMap_eq a ⟨0, mem_closedBall_self zero_le_one⟩
    exact manifoldTransverseSign4D_swap orient (hGa_h1.trans (hE.trans hGb_h2.symm))
  have hsgn0_eq : manifoldTransverseSign4D orient
        (fun u => F₁ (euc2ProdToEuc4 (u, 0))) (fun v => F₂ (euc2ProdToEuc4 (v, 0)))
        (invH₁ y₁) (invH₂ y₂) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ y₁) (sphereLocalCoreMap4D G₂ y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) := by
    rw [hF₁_core, hF₂_core]; exact (hsgn_pair G₁ G₂ y₁ y₂ hp1_good hp2_good hEq).symm
  obtain ⟨ρ_st, ε_st, hρ_st, hε_st, hstab⟩ :=
    local_manifold_transverse_stability_normal_pert orient horient_loc hF₁ hF₂ hEq0
      (by rw [hsgn0_eq]; exact htr)
  obtain ⟨r_g1, hr_g1, hrg1_sub⟩ := Metric.isOpen_iff.mp hgood1_open y₁ hp1_good
  obtain ⟨r_g2, hr_g2, hrg2_sub⟩ := Metric.isOpen_iff.mp hgood2_open y₂ hp2_good
  obtain ⟨r_i1, hr_i1, hri1_sub⟩ := Metric.continuousAt_iff.mp
    (hinv1_cont.continuousAt (hgood1_open.mem_nhds hp1_good)) ρ_st hρ_st
  obtain ⟨r_i2, hr_i2, hri2_sub⟩ := Metric.continuousAt_iff.mp
    (hinv2_cont.continuousAt (hgood2_open.mem_nhds hp2_good)) ρ_st hρ_st
  let r_box : ℝ := min δ (min (min r_g1 r_g2) (min r_i1 r_i2))
  have hr_box_pos : 0 < r_box := lt_min hδ (lt_min (lt_min hr_g1 hr_g2) (lt_min hr_i1 hr_i2))
  have hle_rg1 : r_box ≤ r_g1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle_rg2 : r_box ≤ r_g2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle_ri1 : r_box ≤ r_i1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle_ri2 : r_box ≤ r_i2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let W_euc : Set (Euc 2 × Euc 2) :=
    {u : Euc 2 | ‖hemi₁ u - y₁.1‖ < r_box} ×ˢ {v : Euc 2 | ‖hemi₂ v - y₂.1‖ < r_box}
  have hW_open : IsOpen W_euc :=
    (isOpen_lt ((hhemi1_cd.continuous.sub continuous_const).norm) continuous_const).prod
      (isOpen_lt ((hhemi2_cd.continuous.sub continuous_const).norm) continuous_const)
  let K_ann : Set (Euc 2 × Euc 2) :=
    (Metric.closedBall (invH₁ y₁) ρ_st ×ˢ Metric.closedBall (invH₂ y₂) ρ_st) \ W_euc
  have hK_ann_cpt : IsCompact K_ann :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff hW_open
  have hK_ann_ne : ∀ z ∈ K_ann, F₁ (euc2ProdToEuc4 (z.1, 0)) ≠ F₂ (euc2ProdToEuc4 (z.2, 0)) := by
    intro z hz hEqz
    obtain ⟨_, _, _, _, _, huniq0⟩ := hstab (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
      (fun _ _ => by simp [hε_st]) (fun _ _ => by simp [hε_st])
    have hzp : z = (invH₁ y₁, invH₂ y₂) :=
      (huniq0 z hz.1.1 hz.1.2 hEqz).trans
        (huniq0 (invH₁ y₁, invH₂ y₂) (mem_closedBall_self hρ_st.le)
          (mem_closedBall_self hρ_st.le) hEq0).symm
    apply hz.2; rw [hzp]
    exact ⟨by change ‖hemi₁ (invH₁ y₁) - y₁.1‖ < r_box; rw [hhemi1_inv y₁ hp1_good, sub_self, norm_zero]; exact hr_box_pos,
      by change ‖hemi₂ (invH₂ y₂) - y₂.1‖ < r_box; rw [hhemi2_inv y₂ hp2_good, sub_self, norm_zero]; exact hr_box_pos⟩
  obtain ⟨ε_ann, hε_ann_pos, hε_ann_spec⟩ := swarmW09C_compact_compl_disjoint_of_c0_small
    (F₁ := fun zv : Euc 2 × Euc 2 => F₁ (euc2ProdToEuc4 zv))
    (F₂ := fun zv : Euc 2 × Euc 2 => F₂ (euc2ProdToEuc4 zv))
    (hF₁.continuous.comp contDiff_euc2ProdToEuc4.continuous)
    (hF₂.continuous.comp contDiff_euc2ProdToEuc4.continuous)
    hK_ann_cpt hK_ann_ne
  let ε_p : ℝ := min (1 / 4) (min ε_st ε_ann)
  refine ⟨r_box, ε_p, hr_box_pos, min_le_left _ _, lt_min (by norm_num) (lt_min hε_st hε_ann_pos),
    min_le_left _ _, fun v₁ v₂ hv₁ hv₂ => ?_⟩
  intro H₁ H₂
  have hv₁_st : ‖v₁‖ < ε_st := lt_of_lt_of_le hv₁ ((min_le_right _ _).trans (min_le_left _ _))
  have hv₂_st : ‖v₂‖ < ε_st := lt_of_lt_of_le hv₂ ((min_le_right _ _).trans (min_le_left _ _))
  have hv₁_ann : ‖v₁‖ < ε_ann := lt_of_lt_of_le hv₁ ((min_le_right _ _).trans (min_le_right _ _))
  have hv₂_ann : ‖v₂‖ < ε_ann := lt_of_lt_of_le hv₂ ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨uv, huv1_b, huv2_b, huv_Eq, huv_sgn, huv_uniq⟩ :=
    hstab (fun _ => v₁) (fun _ => v₂) contDiff_const contDiff_const
      (fun _ _ => by rw [fderiv_const_apply, norm_zero]; exact ⟨hv₁_st, hε_st⟩)
      (fun _ _ => by rw [fderiv_const_apply, norm_zero]; exact ⟨hv₂_st, hε_st⟩)
  have huv_W : uv ∈ W_euc := by
    by_contra hnotW
    exact hε_ann_spec uv ⟨⟨Metric.ball_subset_closedBall huv1_b, Metric.ball_subset_closedBall huv2_b⟩, hnotW⟩
      v₁ v₂ hv₁_ann hv₂_ann huv_Eq
  let q : SphereS2 × SphereS2 := (⟨hemi₁ uv.1, hhemi1_S2 uv.1⟩, ⟨hemi₂ uv.2, hhemi2_S2 uv.2⟩)
  have hq_ball : q ∈ Metric.ball (y₁, y₂) r_box := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Subtype.dist_eq, dist_eq_norm] using huv_W.1,
      by simpa [Subtype.dist_eq, dist_eq_norm] using huv_W.2⟩
  have hH₁_core : ∀ y : SphereS2, H₁.core y = G₁.extMap (y.1, v₁) := fun y =>
    normalShearSphere_core G₁ (fun _ => v₁) _ _ hG₁_bij y
  have hH₂_core : ∀ y : SphereS2, H₂.core y = G₂.extMap (y.1, v₂) := fun y =>
    normalShearSphere_core G₂ (fun _ => v₂) _ _ hG₂_bij y
  have hH₁_hemi : (fun u => H₁.extMap (hemi₁ u, 0)) = fun u => F₁ (euc2ProdToEuc4 (u, v₁)) := by
    funext u; simp [H₁, normalShearSphere, F₁, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hH₂_hemi : (fun v => H₂.extMap (hemi₂ v, 0)) = fun v => F₂ (euc2ProdToEuc4 (v, v₂)) := by
    funext v; simp [H₂, normalShearSphere, F₂, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hq_Eq : H₁.core q.1 = H₂.core q.2 := by
    rw [hH₁_core q.1, hH₂_core q.2]; simpa [F₁, F₂, euc4ToEuc2Prod_euc2ProdToEuc4] using huv_Eq
  have hq1_g : q.1 ∈ good₁ :=
    hrg1_sub (lt_of_lt_of_le (by simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using huv_W.1) hle_rg1)
  have hq2_g : q.2 ∈ good₂ :=
    hrg2_sub (lt_of_lt_of_le (by simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using huv_W.2) hle_rg2)
  have hq_sgn : manifoldTransverseSign4D orient (sphereLocalCoreMap4D H₁ q.1) (sphereLocalCoreMap4D H₂ q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ y₁) (sphereLocalCoreMap4D G₂ y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) := by
    rw [hsgn_pair H₁ H₂ q.1 q.2 hq1_g hq2_g hq_Eq, hinv1_hemi uv.1, hinv2_hemi uv.2,
      hH₁_hemi, hH₂_hemi, ← hsgn0_eq]; exact huv_sgn
  refine ⟨q, hq_ball, hq_Eq, hq_sgn, fun q' hq'_b hq'_Eq => ?_⟩
  have hd1 : dist q'.1 y₁ < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_b)).1
  have hd2 : dist q'.2 y₂ < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_b)).2
  have hq'1_g : q'.1 ∈ good₁ := hrg1_sub (lt_of_lt_of_le hd1 hle_rg1)
  have hq'2_g : q'.2 ∈ good₂ := hrg2_sub (lt_of_lt_of_le hd2 hle_rg2)
  have hpair_eq := huv_uniq (invH₁ q'.1, invH₂ q'.2)
    (Metric.ball_subset_closedBall (hri1_sub (lt_of_lt_of_le hd1 hle_ri1)))
    (Metric.ball_subset_closedBall (hri2_sub (lt_of_lt_of_le hd2 hle_ri2)))
    (by
      simp only [F₁, F₂, euc4ToEuc2Prod_euc2ProdToEuc4, hhemi1_inv q'.1 hq'1_g, hhemi2_inv q'.2 hq'2_g]
      rw [← hH₁_core q'.1, ← hH₂_core q'.2]; exact hq'_Eq)
  exact Prod.ext
    (Subtype.ext (by change q'.1.1 = hemi₁ uv.1; rw [← congrArg Prod.fst hpair_eq, hhemi1_inv q'.1 hq'1_g]))
    (Subtype.ext (by change q'.2.1 = hemi₂ uv.2; rw [← congrArg Prod.snd hpair_eq, hhemi2_inv q'.2 hq'2_g]))

/-- **Simultaneous Constant-Pushoff Stability with Explicit Proximity (Distinct Spheres)**:
Given two transverse spheres `G₁, G₂` and ANY tolerance `δ > 0`, there exists `ε ∈ (0, 1/4]` such
that for ALL `‖v₁‖ < ε`, `‖v₂‖ < ε`, the constant pushoffs `H₁ = normalShearSphere G₁ (const v₁)`
and `H₂ = normalShearSphere G₂ (const v₂)` admit a sign-preserving bijection of intersections
staying strictly within `δ` of every original intersection `(y₁, y₂)`! -/
theorem swarmW09C_twoSphere_constPushoff_stability_ne
    (orient : SmoothOrientation4D M)
    (horient_loc : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M, ∀ p ∈ e.source,
      ∀ᶠ q in 𝓝 p, orient.chartSign e q = orient.chartSign e p)
    {K : Set M} (G₁ G₂ : CInfFramedSphere M K)
    (hG₁_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G₁.framing (x, v)) ∘ sphereLocalFramedMap4D G₁ x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (hG₂_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G₂.framing (x, v)) ∘ sphereLocalFramedMap4D G₂ x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (htr : ∀ y₁ y₂ : SphereS2, G₁.core y₁ = G₂.core y₂ →
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ y₁) (sphereLocalCoreMap4D G₂ y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (_ : 0 < ε) (hε_le : ε ≤ 1 / 4),
      ∀ (v₁ v₂ : Euc 2) (_ : ‖v₁‖ < ε) (_ : ‖v₂‖ < ε),
        let H₁ := normalShearSphere G₁ (fun _ => v₁) contDiff_const (fun _ => by linarith [hε_le]) hG₁_bij
        let H₂ := normalShearSphere G₂ (fun _ => v₂) contDiff_const (fun _ => by linarith [hε_le]) hG₂_bij
        ∃ e : {p : SphereS2 × SphereS2 | G₁.core p.1 = G₂.core p.2} ≃
              {p : SphereS2 × SphereS2 | H₁.core p.1 = H₂.core p.2},
          ∀ p, dist (e p).1.1 p.1.1 < δ ∧ dist (e p).1.2 p.1.2 < δ ∧
            manifoldTransverseSign4D orient
              (sphereLocalCoreMap4D H₁ (e p).1.1) (sphereLocalCoreMap4D H₂ (e p).1.2)
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D orient
              (sphereLocalCoreMap4D G₁ p.1.1) (sphereLocalCoreMap4D G₂ p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let S : Set (SphereS2 × SphereS2) := {p | G₁.core p.1 = G₂.core p.2}
  have hS_fin : S.Finite := (sphere_pert_transverse_stability_sphere orient horient_loc G₁ G₂ hG₁_bij htr).1
  obtain ⟨r_sep, hr_sep_pos, hr_sep_le, hr_sep_disj⟩ := swarmW09C_exists_disjoint_ball_radii hS_fin hδ
  choose r_b ε_p hrb_pos hrb_le hεp_pos _ hloc using fun p : S =>
    swarmW09C_sphere_local_twoParam_box orient horient_loc G₁ G₂ hG₁_bij hG₂_bij
      p.1.1 p.1.2 p.2 (htr p.1.1 p.1.2 p.2) hr_sep_pos
  let K_rest : Set (SphereS2 × SphereS2) := (⋃ p : S, Metric.ball p.1 (r_b p))ᶜ
  have hK_cpt : IsCompact K_rest := (isOpen_iUnion fun _ => Metric.isOpen_ball).isClosed_compl.isCompact
  have hK_ne : ∀ z ∈ K_rest, G₁.extMap (z.1.1, 0) ≠ G₂.extMap (z.2.1, 0) := fun z hz hEq => by
    have hmem : z ∈ S := by
      rwa [G₁.extMap_eq z.1 ⟨0, mem_closedBall_self zero_le_one⟩,
        G₂.extMap_eq z.2 ⟨0, mem_closedBall_self zero_le_one⟩] at hEq
    exact hz (mem_iUnion.mpr ⟨⟨z, hmem⟩, Metric.mem_ball_self (hrb_pos ⟨z, hmem⟩)⟩)
  obtain ⟨ε_rest, hεr_pos, hεr_spec⟩ := swarmW09C_compact_compl_disjoint_of_c0_small
    (F₁ := fun p : SphereS2 × Euc 2 => G₁.extMap (p.1.1, p.2))
    (F₂ := fun p : SphereS2 × Euc 2 => G₂.extMap (p.1.1, p.2))
    (G₁.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (G₂.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    hK_cpt hK_ne
  let _instFinS : Fintype S := hS_fin.fintype
  let ε : ℝ := if hne : (Finset.univ : Finset S).Nonempty
    then min (1 / 4) (min ε_rest (Finset.univ.inf' hne ε_p))
    else min (1 / 4) ε_rest
  have hε_pos : 0 < ε := by
    dsimp only [ε]; split_ifs with hne
    · exact lt_min (by norm_num) (lt_min hεr_pos ((Finset.lt_inf'_iff hne).mpr fun p _ => hεp_pos p))
    · exact lt_min (by norm_num) hεr_pos
  have hε_le : ε ≤ 1 / 4 := by
    dsimp only [ε]; split_ifs <;> exact min_le_left _ _
  have hε_le_r : ε ≤ ε_rest := by
    dsimp only [ε]; split_ifs
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact min_le_right _ _
  have hε_le_p : ∀ p : S, ε ≤ ε_p p := fun p => by
    have hne : (Finset.univ : Finset S).Nonempty := ⟨p, Finset.mem_univ p⟩
    dsimp only [ε]; rw [dite_eq_left hne]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le ε_p (Finset.mem_univ p)))
  refine ⟨ε, hε_pos, hε_le, fun v₁ v₂ hv₁ hv₂ => ?_⟩
  intro H₁ H₂
  have hdisj : Pairwise fun a b : S => Disjoint (Metric.ball a.1 (r_b a)) (Metric.ball b.1 (r_b b)) :=
    fun a b hab => (hr_sep_disj a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))).mono
      (Metric.ball_subset_ball (hrb_le a)) (Metric.ball_subset_ball (hrb_le b))
  have hloc' : ∀ p : S, ∃ q : {q : SphereS2 × SphereS2 | H₁.core q.1 = H₂.core q.2},
      q.1 ∈ Metric.ball p.1 (r_b p) ∧
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D H₁ q.1.1) (sphereLocalCoreMap4D H₂ q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ p.1.1) (sphereLocalCoreMap4D G₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) ∧
      ∀ q' : {q : SphereS2 × SphereS2 | H₁.core q.1 = H₂.core q.2},
        q'.1 ∈ Metric.ball p.1 (r_b p) → q' = q := fun p => by
    obtain ⟨q, hqb, hqEq, hqsgn, hquniq⟩ :=
      hloc p v₁ v₂ (hv₁.trans_le (hε_le_p p)) (hv₂.trans_le (hε_le_p p))
    exact ⟨⟨q, hqEq⟩, hqb, hqsgn, fun q' hq'b => Subtype.ext (hquniq q'.1 hq'b q'.2)⟩
  have hcov : {q : SphereS2 × SphereS2 | H₁.core q.1 = H₂.core q.2} ⊆
      ⋃ p : S, Metric.ball p.1 (r_b p) := fun z hz => by
    by_contra hnot
    have hEq : G₁.extMap (z.1.1, v₁) = G₂.extMap (z.2.1, v₂) := by
      rw [← normalShearSphere_core G₁ (fun _ => v₁) _ _ hG₁_bij z.1,
        ← normalShearSphere_core G₂ (fun _ => v₂) _ _ hG₂_bij z.2]; exact hz
    exact hεr_spec z hnot v₁ v₂ (hv₁.trans_le hε_le_r) (hv₂.trans_le hε_le_r) hEq
  obtain ⟨e, he_mem⟩ := swarmW09C_equiv_of_local_unique_boxes hdisj
    (fun p => let ⟨q, hb, _, hu⟩ := hloc' p; ⟨q, hb, hu⟩) hcov
  refine ⟨e, fun p => ?_⟩
  obtain ⟨q, _, hqsgn, hquniq⟩ := hloc' p
  have hep : e p = q := hquniq (e p) (he_mem p)
  have hlt : dist (e p).1 p.1 < δ :=
    (Metric.mem_ball.mp (he_mem p)).trans_le ((hrb_le p).trans hr_sep_le)
  rw [Prod.dist_eq, max_lt_iff] at hlt
  exact ⟨hlt.1, hlt.2, hep ▸ hqsgn⟩

/-- **Simultaneous Constant-Pushoff Stability with Explicit Proximity (Single Self-Transverse Sphere)**:
Given a self-transverse sphere `G` and ANY tolerance `δ > 0`, returns `ε ∈ (0, 1/4]` simultaneously
covering BOTH distinct constant pushoffs (`v₁ ≠ v₂`) AND self-intersections (`v₁ = v₂`) via
sign-preserving bijections staying strictly within `δ` of every original off-diagonal double point! -/
theorem swarmW09C_twoSphere_constPushoff_stability_same
    (orient : SmoothOrientation4D M)
    (horient_loc : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M, ∀ p ∈ e.source,
      ∀ᶠ q in 𝓝 p, orient.chartSign e q = orient.chartSign e p)
    {K : Set M} (G : CInfFramedSphere M K)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ sphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (htr : ∀ y₁ y₂ : SphereS2, y₁ ≠ y₂ → G.core y₁ = G.core y₂ →
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G y₁) (sphereLocalCoreMap4D G y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (_ : 0 < ε) (hε_le : ε ≤ 1 / 4),
      ∀ (v₁ v₂ : Euc 2) (_ : ‖v₁‖ < ε) (_ : ‖v₂‖ < ε),
        let H₁ := normalShearSphere G (fun _ => v₁) contDiff_const (fun _ => by linarith [hε_le]) hG_bij
        let H₂ := normalShearSphere G (fun _ => v₂) contDiff_const (fun _ => by linarith [hε_le]) hG_bij
        ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G.core p.1 = G.core p.2} ≃
              {p : SphereS2 × SphereS2 | (p.1 ≠ p.2 ∨ v₁ ≠ v₂) ∧ H₁.core p.1 = H₂.core p.2},
          ∀ p, dist (e p).1.1 p.1.1 < δ ∧ dist (e p).1.2 p.1.2 < δ ∧
            manifoldTransverseSign4D orient
              (sphereLocalCoreMap4D H₁ (e p).1.1) (sphereLocalCoreMap4D H₂ (e p).1.2)
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D orient
              (sphereLocalCoreMap4D G p.1.1) (sphereLocalCoreMap4D G p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let S : Set (SphereS2 × SphereS2) := {p | p.1 ≠ p.2 ∧ G.core p.1 = G.core p.2}
  have hS_fin : S.Finite := (sphere_pert_transverse_stability_self orient horient_loc G hG_bij htr).1
  obtain ⟨δ_inj, ε_inj, hδ_inj, hε_inj, _, hinj⟩ := sphere_framing_uniform_local_inj G
  have hδ' : 0 < min δ (δ_inj / 3) := lt_min hδ (by positivity)
  obtain ⟨r_sep, hr_sep_pos, hr_sep_le, hr_sep_disj⟩ := swarmW09C_exists_disjoint_ball_radii hS_fin hδ'
  choose r_b ε_p hrb_pos hrb_le hεp_pos _ hloc using fun p : S =>
    swarmW09C_sphere_local_twoParam_box orient horient_loc G G hG_bij hG_bij
      p.1.1 p.1.2 p.2.2 (htr p.1.1 p.1.2 p.2.1 p.2.2) hr_sep_pos
  have hS_sep : ∀ p : S, δ_inj ≤ ‖(p.1.1 : Euc 3) - (p.1.2 : Euc 3)‖ := fun p => by
    by_contra hlt
    have hEq : G.extMap (p.1.1.1, 0) = G.extMap (p.1.2.1, 0) := by
      rw [G.extMap_eq p.1.1 ⟨0, mem_closedBall_self zero_le_one⟩,
        G.extMap_eq p.1.2 ⟨0, mem_closedBall_self zero_le_one⟩]; exact p.2.2
    exact hinj p.1.1 p.1.2 0 0 (not_le.mp hlt) (by simpa using hε_inj) (by simpa using hε_inj)
      (Or.inl p.2.1) hEq
  let K_rest : Set (SphereS2 × SphereS2) :=
    {z : SphereS2 × SphereS2 | δ_inj ≤ ‖(z.1 : Euc 3) - (z.2 : Euc 3)‖} \
      ⋃ p : S, Metric.ball p.1 (r_b p)
  have hK_cpt : IsCompact K_rest :=
    ((isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm).isCompact).diff
      (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hK_ne : ∀ z ∈ K_rest, G.extMap (z.1.1, 0) ≠ G.extMap (z.2.1, 0) := fun z hz hEq => by
    have hne : z.1 ≠ z.2 := fun h => by
      have hge : δ_inj ≤ ‖(z.1 : Euc 3) - (z.2 : Euc 3)‖ := hz.1
      rw [h, sub_self, norm_zero] at hge; linarith
    have hmem : z ∈ S := ⟨hne, by
      rwa [G.extMap_eq z.1 ⟨0, mem_closedBall_self zero_le_one⟩,
        G.extMap_eq z.2 ⟨0, mem_closedBall_self zero_le_one⟩] at hEq⟩
    exact hz.2 (mem_iUnion.mpr ⟨⟨z, hmem⟩, Metric.mem_ball_self (hrb_pos ⟨z, hmem⟩)⟩)
  obtain ⟨ε_rest, hεr_pos, hεr_spec⟩ := swarmW09C_compact_compl_disjoint_of_c0_small
    (F₁ := fun p : SphereS2 × Euc 2 => G.extMap (p.1.1, p.2))
    (F₂ := fun p : SphereS2 × Euc 2 => G.extMap (p.1.1, p.2))
    (G.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (G.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    hK_cpt hK_ne
  let _instFinS : Fintype S := hS_fin.fintype
  let base : ℝ := min (1 / 4) (min ε_inj ε_rest)
  have hbase_pos : 0 < base := lt_min (by norm_num) (lt_min hε_inj hεr_pos)
  let ε : ℝ := if hne : (Finset.univ : Finset S).Nonempty
    then min base (Finset.univ.inf' hne ε_p)
    else base
  have hε_pos : 0 < ε := by
    dsimp only [ε]; split_ifs with hne
    · exact lt_min hbase_pos ((Finset.lt_inf'_iff hne).mpr fun p _ => hεp_pos p)
    · exact hbase_pos
  have hε_base : ε ≤ base := by dsimp only [ε]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hε_le : ε ≤ 1 / 4 := hε_base.trans (min_le_left _ _)
  have hε_le_inj : ε ≤ ε_inj := hε_base.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le_r : ε ≤ ε_rest := hε_base.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_le_p : ∀ p : S, ε ≤ ε_p p := fun p => by
    have hne : (Finset.univ : Finset S).Nonempty := ⟨p, Finset.mem_univ p⟩
    dsimp only [ε]; rw [dite_eq_left hne]
    exact (min_le_right _ _).trans (Finset.inf'_le ε_p (Finset.mem_univ p))
  refine ⟨ε, hε_pos, hε_le, fun v₁ v₂ hv₁ hv₂ => ?_⟩
  intro H₁ H₂
  let T : Set (SphereS2 × SphereS2) := {p | (p.1 ≠ p.2 ∨ v₁ ≠ v₂) ∧ H₁.core p.1 = H₂.core p.2}
  have hball_ne : ∀ (p : S) (q : SphereS2 × SphereS2), q ∈ Metric.ball p.1 (r_b p) → q.1 ≠ q.2 :=
    fun p q hqb hEq => by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hqb
      have hrb_inj : r_b p ≤ δ_inj / 3 := (hrb_le p).trans (hr_sep_le.trans (min_le_right _ _))
      have h1 : dist p.1.1 p.1.2 ≤ dist q.1 p.1.1 + dist q.2 p.1.2 := by
        rw [hEq, dist_comm q.2 p.1.1]; exact dist_triangle p.1.1 q.2 p.1.2
      have h2 : δ_inj ≤ dist p.1.1 p.1.2 := by
        simpa [Subtype.dist_eq, dist_eq_norm] using hS_sep p
      linarith
  have hdisj : Pairwise fun a b : S => Disjoint (Metric.ball a.1 (r_b a)) (Metric.ball b.1 (r_b b)) :=
    fun a b hab => (hr_sep_disj a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))).mono
      (Metric.ball_subset_ball (hrb_le a)) (Metric.ball_subset_ball (hrb_le b))
  have hloc' : ∀ p : S, ∃ q : T,
      q.1 ∈ Metric.ball p.1 (r_b p) ∧
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D H₁ q.1.1) (sphereLocalCoreMap4D H₂ q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G p.1.1) (sphereLocalCoreMap4D G p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) ∧
      ∀ q' : T, q'.1 ∈ Metric.ball p.1 (r_b p) → q' = q := fun p => by
    obtain ⟨q, hqb, hqEq, hqsgn, hquniq⟩ :=
      hloc p v₁ v₂ (hv₁.trans_le (hε_le_p p)) (hv₂.trans_le (hε_le_p p))
    exact ⟨⟨q, Or.inl (hball_ne p q hqb), hqEq⟩, hqb, hqsgn,
      fun q' hq'b => Subtype.ext (hquniq q'.1 hq'b q'.2.2)⟩
  have hcov : T ⊆ ⋃ p : S, Metric.ball p.1 (r_b p) := fun z hz => by
    by_contra hnot
    have hEq : G.extMap (z.1.1, v₁) = G.extMap (z.2.1, v₂) := by
      rw [← normalShearSphere_core G (fun _ => v₁) _ _ hG_bij z.1,
        ← normalShearSphere_core G (fun _ => v₂) _ _ hG_bij z.2]; exact hz.2
    have hge : δ_inj ≤ ‖(z.1 : Euc 3) - (z.2 : Euc 3)‖ := by
      by_contra hlt
      exact hinj z.1 z.2 v₁ v₂ (not_le.mp hlt) (hv₁.trans_le hε_le_inj) (hv₂.trans_le hε_le_inj)
        hz.1 hEq
    exact hεr_spec z ⟨hge, hnot⟩ v₁ v₂ (hv₁.trans_le hε_le_r) (hv₂.trans_le hε_le_r) hEq
  obtain ⟨e, he_mem⟩ := swarmW09C_equiv_of_local_unique_boxes hdisj
    (fun p => let ⟨q, hb, _, hu⟩ := hloc' p; ⟨q, hb, hu⟩) hcov
  refine ⟨e, fun p => ?_⟩
  obtain ⟨q, _, hqsgn, hquniq⟩ := hloc' p
  have hep : e p = q := hquniq (e p) (he_mem p)
  have hlt : dist (e p).1 p.1 < δ :=
    (Metric.mem_ball.mp (he_mem p)).trans_le ((hrb_le p).trans (hr_sep_le.trans (min_le_left _ _)))
  rw [Prod.dist_eq, max_lt_iff] at hlt
  exact ⟨hlt.1, hlt.2, hep ▸ hqsgn⟩

/-- **Unique Disc–Sphere Constant-Pushoff Stability with Explicit Proximity**:
If a framed disc `D` meets a regular sphere `G` in a UNIQUE transverse interior point `(x₀, u₀)`,
then for ANY `δ > 0` there exists `ε ∈ (0, 1/4]` such that for every `v : Euc 2` with `‖v‖ < ε`,
`H = normalShearSphere G (const v)` meets `D` in a UNIQUE interior point `(x_end, u_g)`, transverse
with the same sign, with `dist x_end x₀ < δ` and `dist u_g u₀ < δ`! -/
theorem swarmW09C_disc_constPushoff_stability_prox
    (orient : SmoothOrientation4D M)
    (horient_loc : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M, ∀ p ∈ e.source,
      ∀ᶠ q in 𝓝 p, orient.chartSign e q = orient.chartSign e p)
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (G : CInfFramedSphere M K)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ sphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (x₀ : ClosedD2) (hx₀_int : ‖(x₀ : Euc 2)‖ < 1) (u₀ : SphereS2)
    (hEq0 : D.core x₀ = G.core u₀)
    (huniq0 : ∀ (x : ClosedD2) (u : SphereS2), D.core x = G.core u → x = x₀ ∧ u = u₀)
    (htr0 : manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D G u₀)
      x₀.1 (sphereLocalCoord4D u₀) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (_ : 0 < ε) (hε_le : ε ≤ 1 / 4),
      ∀ (v : Euc 2) (_ : ‖v‖ < ε),
        let H := normalShearSphere G (fun _ => v) contDiff_const (fun _ => by linarith [hε_le]) hG_bij
        ∃ (x_end : ClosedD2) (u_g : SphereS2),
          ‖(x_end : Euc 2)‖ < 1 ∧
          dist x_end x₀ < δ ∧ dist u_g u₀ < δ ∧
          D.core x_end = H.core u_g ∧
          manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D H u_g)
            x_end.1 (sphereLocalCoord4D u_g) =
          manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D G u₀)
            x₀.1 (sphereLocalCoord4D u₀) ∧
          (∀ (x : ClosedD2) (u : SphereS2), D.core x = H.core u → x = x_end ∧ u = u_g) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨hhemi_cd, hhemi_S2, hgood_open, hu₀_good, hinv_cont, hhemi_inv, hinv_hemi, hsgn_hemi⟩ :=
    swarmW09C_sphere_local_chart u₀
  set hemi : Euc 2 → Euc 3 :=
    if 0 ≤ u₀.1 2 then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
  set invH : SphereS2 → Euc 2 := if 0 ≤ u₀.1 2 then sphereUPlus else sphereUMinus
  set good : Set SphereS2 :=
    if 0 ≤ u₀.1 2 then {y | -(1 / 2 : ℝ) < y.1 2} else {y | y.1 2 < 1 / 2}
  let F₂ : Euc4 → M := fun z => G.extMap (hemi (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hF₂ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₂ :=
    G.contMDiff_extMap.comp
      ((hhemi_cd.comp contDiff_euc4ToEuc2Prod.fst).prodMk contDiff_euc4ToEuc2Prod.snd).contMDiff
  have hF₁_core : (fun u => D.extMap (euc2ProdToEuc4 (u, 0))) = discCoreMap4D D := rfl
  have hF₂_core : (fun w => F₂ (euc2ProdToEuc4 (w, 0))) = fun w => G.extMap (hemi w, 0) := by
    funext w; simp [F₂, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hD_0 : discCoreMap4D D x₀.1 = D.core x₀ :=
    D.extMap_eq (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hEq_euc : D.extMap (euc2ProdToEuc4 (x₀.1, 0)) = F₂ (euc2ProdToEuc4 (invH u₀, 0)) := by
    rw [congrFun hF₁_core x₀.1, congrFun hF₂_core (invH u₀), hD_0, hhemi_inv u₀ hu₀_good,
      G.extMap_eq u₀ ⟨0, mem_closedBall_self zero_le_one⟩]; exact hEq0
  have hsgn0_eq : manifoldTransverseSign4D orient
        (fun u => D.extMap (euc2ProdToEuc4 (u, 0))) (fun w => F₂ (euc2ProdToEuc4 (w, 0)))
        x₀.1 (invH u₀) =
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D G u₀)
        x₀.1 (sphereLocalCoord4D u₀) := by
    rw [hF₁_core, hF₂_core]
    exact (hsgn_hemi orient G (discCoreMap4D D) x₀.1 u₀ hu₀_good (hD_0.trans hEq0)).symm
  obtain ⟨ρ_st, ε_st, hρ_st, hε_st, hstab⟩ :=
    local_manifold_transverse_stability_normal_pert orient horient_loc D.contMDiff_extMap hF₂
      hEq_euc (by rw [hsgn0_eq]; exact htr0)
  obtain ⟨r_g, hr_g, hrg_sub⟩ := Metric.isOpen_iff.mp hgood_open u₀ hu₀_good
  obtain ⟨r_i, hr_i, hri_sub⟩ := Metric.continuousAt_iff.mp
    (hinv_cont.continuousAt (hgood_open.mem_nhds hu₀_good)) ρ_st hρ_st
  let r_box : ℝ := min (min δ (1 - ‖(x₀ : Euc 2)‖)) (min ρ_st (min r_g r_i))
  have hr_box_pos : 0 < r_box :=
    lt_min (lt_min hδ (by linarith)) (lt_min hρ_st (lt_min hr_g hr_i))
  have hle_δ : r_box ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hle_int : r_box ≤ 1 - ‖(x₀ : Euc 2)‖ := (min_le_left _ _).trans (min_le_right _ _)
  have hle_ρ : r_box ≤ ρ_st := (min_le_right _ _).trans (min_le_left _ _)
  have hle_rg : r_box ≤ r_g := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle_ri : r_box ≤ r_i := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let W_euc : Set (Euc 2 × Euc 2) :=
    Metric.ball x₀.1 r_box ×ˢ {w : Euc 2 | ‖hemi w - u₀.1‖ < r_box}
  have hW_open : IsOpen W_euc :=
    Metric.isOpen_ball.prod (isOpen_lt ((hhemi_cd.continuous.sub continuous_const).norm) continuous_const)
  let K_ann : Set (Euc 2 × Euc 2) :=
    (Metric.closedBall x₀.1 ρ_st ×ˢ Metric.closedBall (invH u₀) ρ_st) \ W_euc
  have hK_ann_ne : ∀ z ∈ K_ann, D.extMap (euc2ProdToEuc4 (z.1, 0)) ≠ F₂ (euc2ProdToEuc4 (z.2, 0)) := by
    intro z hz hEqz
    obtain ⟨_, _, _, _, _, huniq⟩ := hstab (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
      (fun _ _ => by simp [hε_st]) (fun _ _ => by simp [hε_st])
    have hzp : z = (x₀.1, invH u₀) :=
      (huniq z hz.1.1 hz.1.2 hEqz).trans
        (huniq (x₀.1, invH u₀) (mem_closedBall_self hρ_st.le)
          (mem_closedBall_self hρ_st.le) hEq_euc).symm
    apply hz.2; rw [hzp]
    exact ⟨Metric.mem_ball_self hr_box_pos,
      by change ‖hemi (invH u₀) - u₀.1‖ < r_box; rw [hhemi_inv u₀ hu₀_good, sub_self, norm_zero]; exact hr_box_pos⟩
  obtain ⟨ε_ann, hε_ann_pos, hε_ann_spec⟩ := swarmW09C_compact_compl_disjoint_of_c0_small
    (F₁ := fun zv : Euc 2 × Euc 2 => D.extMap (euc2ProdToEuc4 zv))
    (F₂ := fun zv : Euc 2 × Euc 2 => F₂ (euc2ProdToEuc4 zv))
    (D.contMDiff_extMap.continuous.comp contDiff_euc2ProdToEuc4.continuous)
    (hF₂.continuous.comp contDiff_euc2ProdToEuc4.continuous)
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff hW_open) hK_ann_ne
  let K_rest : Set (ClosedD2 × SphereS2) := (Metric.ball (x₀, u₀) r_box)ᶜ
  have hK_rest_ne : ∀ z ∈ K_rest, D.core z.1 ≠ G.extMap (z.2.1, 0) := fun z hz hEq => by
    rw [G.extMap_eq z.2 ⟨0, mem_closedBall_self zero_le_one⟩] at hEq
    obtain ⟨rfl, rfl⟩ := huniq0 z.1 z.2 hEq
    exact hz (Metric.mem_ball_self hr_box_pos)
  obtain ⟨ε_rest, hε_rest_pos, hε_rest_spec⟩ := swarmW09C_compact_compl_disjoint_of_c0_small
    (F₁ := fun p : ClosedD2 × Euc 2 => D.core p.1)
    (F₂ := fun p : SphereS2 × Euc 2 => G.extMap (p.1.1, p.2))
    (D.core.continuous.comp continuous_fst)
    (G.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    Metric.isOpen_ball.isClosed_compl.isCompact hK_rest_ne
  let ε : ℝ := min (1 / 4) (min ε_st (min ε_ann ε_rest))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min hε_st (lt_min hε_ann_pos hε_rest_pos))
  refine ⟨ε, hε_pos, min_le_left _ _, fun v hv => ?_⟩
  intro H
  have hv_st : ‖v‖ < ε_st := hv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hv_ann : ‖v‖ < ε_ann := hv.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hv_rest : ‖v‖ < ε_rest := hv.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨uw, huw1, huw2, huw_Eq, huw_sgn, huw_uniq⟩ :=
    hstab (fun _ => 0) (fun _ => v) contDiff_const contDiff_const
      (fun _ _ => by simp [hε_st])
      (fun _ _ => by rw [fderiv_const_apply, norm_zero]; exact ⟨hv_st, hε_st⟩)
  have huw_W : uw ∈ W_euc := by
    by_contra hnotW
    exact hε_ann_spec uw ⟨⟨Metric.ball_subset_closedBall huw1, Metric.ball_subset_closedBall huw2⟩, hnotW⟩
      0 v (by simpa using hε_ann_pos) hv_ann huw_Eq
  have hx_lt1 : ‖uw.1‖ < 1 := by
    have hd : ‖uw.1 - x₀.1‖ < r_box := by simpa [Metric.mem_ball, dist_eq_norm] using huw_W.1
    have htri : ‖uw.1‖ ≤ ‖uw.1 - x₀.1‖ + ‖(x₀ : Euc 2)‖ := by
      simpa [sub_add_cancel] using norm_add_le (uw.1 - x₀.1) x₀.1
    linarith
  let x_end : ClosedD2 := ⟨uw.1, mem_closedBall_zero_iff.mpr hx_lt1.le⟩
  let u_g : SphereS2 := ⟨hemi uw.2, hhemi_S2 uw.2⟩
  have hH_core : ∀ y : SphereS2, H.core y = G.extMap (y.1, v) := fun y =>
    normalShearSphere_core G (fun _ => v) _ _ hG_bij y
  have hH_hemi : (fun w => H.extMap (hemi w, 0)) = fun w => F₂ (euc2ProdToEuc4 (w, v)) := by
    funext w; simp [H, normalShearSphere, F₂, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEq_end : D.core x_end = H.core u_g := by
    refine (D.extMap_eq (x_end, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans ?_
    rw [hH_core u_g]
    simpa [F₂, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using huw_Eq
  have hug_good : u_g ∈ good :=
    hrg_sub (lt_of_lt_of_le (by simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using huw_W.2) hle_rg)
  refine ⟨x_end, u_g, hx_lt1, (Metric.mem_ball.mp huw_W.1).trans_le hle_δ,
    (by simpa [Subtype.dist_eq, dist_eq_norm] using huw_W.2 : dist u_g u₀ < r_box).trans_le hle_δ,
    hEq_end, ?_, fun x u hEq => ?_⟩
  · have hDx : discCoreMap4D D x_end.1 = D.core x_end :=
      D.extMap_eq (x_end, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hsgn_hemi orient H (discCoreMap4D D) x_end.1 u_g hug_good (hDx.trans hEq_end),
      hinv_hemi uw.2, hH_hemi, ← hsgn0_eq]
    exact huw_sgn
  · have hmem_b : (x, u) ∈ Metric.ball (x₀, u₀) r_box := by
      by_contra hnot
      exact hε_rest_spec (x, u) hnot 0 v (by simpa using hε_rest_pos) hv_rest
        (by rw [← hH_core u]; exact hEq)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hmem_b
    have hu_g : u ∈ good := hrg_sub (hmem_b.2.trans_le hle_rg)
    have hpair := huw_uniq (x.1, invH u)
      (Metric.ball_subset_closedBall (hmem_b.1.trans_le hle_ρ))
      (Metric.ball_subset_closedBall (hri_sub (hmem_b.2.trans_le hle_ri)))
      (by
        simp only [F₂, euc4ToEuc2Prod_euc2ProdToEuc4, hhemi_inv u hu_g]
        rw [← hH_core u]
        exact (D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans hEq)
    exact ⟨Subtype.ext (congrArg Prod.fst hpair),
      Subtype.ext (by change u.1 = hemi uw.2; rw [← congrArg Prod.snd hpair, hhemi_inv u hu_g])⟩

end ConstantPushoffStability

#print axioms swarmW09C_sphere_recover_diffeo
#print axioms swarmW09C_hemiMinus_const_orientSign
#print axioms swarmW09C_twoSphere_constPushoff_stability_ne
#print axioms swarmW09C_twoSphere_constPushoff_stability_same
#print axioms swarmW09C_disc_constPushoff_stability_prox

end Poincare4DModern.Core
