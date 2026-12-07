-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade02B_HeightShift5D.lean (sha256 120ccb54adb92ec84d1f92f97cac16bec407aeca23557c6f06a62abf8476f8bd), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_01A_SmoothProj
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeBirthHeightShift5D
import Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCancel5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeBirthMorseSphereTransits5D

/-!
# Step 1B Swarm Trade 02B — Trajectory-Invariant Tube Bumps & Simultaneous Height Shifts

Provides the two height-shifting engines reused across Stages 3, 4, and 5a:
1. `w2_swarm_exists_invariant_tube_bump_5d`: around any index-2 Morse critical point `q` with an
   exact `morseGrad2 2` chart `φ` on `closedBall 0 r_m` whose local attaching circle flows backward
   cleanly past `a_ext < a` inside a regular flow corridor `Ω`, builds a globally `C^∞` compactly
   supported bump `ρ : M → [0, 1]` using the exact `morseGrad2 2` invariant `P(z) = (z₀² + z₁²)(z₂² + z₃² + z₄²)`
   near `q` glued smoothly along the regular flow overlap to the flow-invariant pullback down to `a_ext`!
2. `w2_swarm_simultaneous_height_shift_5d`: simultaneous locally finite pairwise-disjoint wrapper
   around `w2_raw_trade_shift_height_5d`, preserving the vector field `X` identically everywhere
   (hence preserving global bounded spread automatically!).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer.Close6

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 1 — Exact `morseGrad2 2` Invariant `P(z) = u(z) * v(z)` & Tube Bump Construction -/

section InvariantTubeBump

private def morseU2 (z : Euc5) : ℝ := z 0 ^ 2 + z 1 ^ 2
private def morseV2 (z : Euc5) : ℝ := z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2
private def morseP2 (z : Euc5) : ℝ := morseU2 z * morseV2 z

private lemma contDiff_morseU2 : ContDiff ℝ ∞ morseU2 := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun z : Euc5 => z i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  exact ((hc 0).pow 2).add ((hc 1).pow 2)

private lemma contDiff_morseV2 : ContDiff ℝ ∞ morseV2 := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun z : Euc5 => z i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  exact (((hc 2).pow 2).add ((hc 3).pow 2)).add ((hc 4).pow 2)

private lemma contDiff_morseP2 : ContDiff ℝ ∞ morseP2 :=
  contDiff_morseU2.mul contDiff_morseV2

private lemma morseQuad2_eq_sub (z : Euc5) : morseQuad 2 5 z = morseV2 z - morseU2 z := by
  unfold morseQuad morseU2 morseV2
  simp only [Finset.sum_filter, Fin.sum_univ_five]
  norm_num; ring

private lemma norm_sq_eq_morseU2_add_V2 (z : Euc5) : ‖z‖ ^ 2 = morseU2 z + morseV2 z := by
  rw [norm_sq_euc5]; unfold morseU2 morseV2; ring

private lemma fderiv_morseP2_morseGrad2 (z : Euc5) :
    fderiv ℝ morseP2 z (morseGrad2 2 z) = 0 := by
  have hp : ∀ i : Fin 5, HasFDerivAt (fun w : Euc5 => w i) (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) z :=
    fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt
  have hsq : ∀ i : Fin 5, HasFDerivAt (fun w : Euc5 => w i ^ 2)
      ((2 * z i) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ)) z := fun i => by
    have h := (hp i).pow 2
    have hle : ((2 : ℕ) • z i ^ (2 - 1)) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) =
        (2 * z i) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) := by simp [nsmul_eq_mul, pow_one]
    rwa [hle] at h
  have hu : HasFDerivAt morseU2
      ((2 * z 0) • (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ) +
       (2 * z 1) • (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ)) z := (hsq 0).add (hsq 1)
  have hv : HasFDerivAt morseV2
      (((2 * z 2) • (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ) +
        (2 * z 3) • (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ)) +
       (2 * z 4) • (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ)) z := ((hsq 2).add (hsq 3)).add (hsq 4)
  have hP : HasFDerivAt morseP2 _ z := hu.mul hv
  rw [hP.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    EuclideanSpace.proj, morseU2, morseV2, morseGrad2, morseGradVec]
  norm_num; ring

private def morseFlow2 (t : ℝ) (z : Euc5) : Euc5 :=
  mkEuc5 (z 0 * Real.exp (-2 * t)) (z 1 * Real.exp (-2 * t))
    (z 2 * Real.exp (2 * t)) (z 3 * Real.exp (2 * t)) (z 4 * Real.exp (2 * t))

private lemma morseFlow2_zero (z : Euc5) : morseFlow2 0 z = z := by
  apply euc5_ext <;> simp [morseFlow2]

private lemma morseU2_morseFlow2 (t : ℝ) (z : Euc5) :
    morseU2 (morseFlow2 t z) = morseU2 z * Real.exp (-4 * t) := by
  simp only [morseU2, morseFlow2, mkEuc5_zero, mkEuc5_one, mul_pow, ← Real.exp_nat_mul]
  have h4 : (2 : ℕ) * (-2 * t) = -4 * t := by ring
  rw [h4]; ring

private lemma morseV2_morseFlow2 (t : ℝ) (z : Euc5) :
    morseV2 (morseFlow2 t z) = morseV2 z * Real.exp (4 * t) := by
  simp only [morseV2, morseFlow2, mkEuc5_two, mkEuc5_three, mkEuc5_four, mul_pow, ← Real.exp_nat_mul]
  have h4 : (2 : ℕ) * (2 * t) = 4 * t := by ring
  rw [h4]; ring

private lemma morseP2_morseFlow2 (t : ℝ) (z : Euc5) :
    morseP2 (morseFlow2 t z) = morseP2 z := by
  unfold morseP2
  rw [morseU2_morseFlow2, morseV2_morseFlow2]
  have hexp : Real.exp (-4 * t) * Real.exp (4 * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc morseU2 z * Real.exp (-4 * t) * (morseV2 z * Real.exp (4 * t))
      = morseU2 z * morseV2 z * (Real.exp (-4 * t) * Real.exp (4 * t)) := by ring
    _ = morseU2 z * morseV2 z := by rw [hexp, mul_one]

private lemma hasDerivAt_morseFlow2 (t : ℝ) (z : Euc5) :
    HasDerivAt (fun s => morseFlow2 s z) (morseGrad2 2 (morseFlow2 t z)) t := by
  have hneg : ∀ c : ℝ, HasDerivAt (fun s => c * Real.exp (-2 * s)) (-2 * (c * Real.exp (-2 * t))) t := fun c => by
    have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
    have h2 := ((Real.hasDerivAt_exp (-2 * t)).comp t h1).const_mul c
    have hval : c * (Real.exp (-2 * t) * -2) = -2 * (c * Real.exp (-2 * t)) := by ring
    rwa [hval] at h2
  have hpos : ∀ c : ℝ, HasDerivAt (fun s => c * Real.exp (2 * s)) (2 * (c * Real.exp (2 * t))) t := fun c => by
    have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have h2 := ((Real.hasDerivAt_exp (2 * t)).comp t h1).const_mul c
    have hval : c * (Real.exp (2 * t) * 2) = 2 * (c * Real.exp (2 * t)) := by ring
    rwa [hval] at h2
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : HasDerivAt (fun s => ![z 0 * Real.exp (-2 * s), z 1 * Real.exp (-2 * s),
      z 2 * Real.exp (2 * s), z 3 * Real.exp (2 * s), z 4 * Real.exp (2 * s)])
      ![-2 * (z 0 * Real.exp (-2 * t)), -2 * (z 1 * Real.exp (-2 * t)),
        2 * (z 2 * Real.exp (2 * t)), 2 * (z 3 * Real.exp (2 * t)),
        2 * (z 4 * Real.exp (2 * t))] t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hneg (z 0)
    · exact hneg (z 1)
    · exact hpos (z 2)
    · exact hpos (z 3)
    · exact hpos (z 4)
  have hcomp : HasDerivAt (fun s => morseFlow2 s z)
      (toEuc ![-2 * (z 0 * Real.exp (-2 * t)), -2 * (z 1 * Real.exp (-2 * t)),
        2 * (z 2 * Real.exp (2 * t)), 2 * (z 3 * Real.exp (2 * t)),
        2 * (z 4 * Real.exp (2 * t))]) t := toEuc.hasFDerivAt.comp_hasDerivAt t hpi
  have hveq : toEuc ![-2 * (z 0 * Real.exp (-2 * t)), -2 * (z 1 * Real.exp (-2 * t)),
      2 * (z 2 * Real.exp (2 * t)), 2 * (z 3 * Real.exp (2 * t)),
      2 * (z 4 * Real.exp (2 * t))] = morseGrad2 2 (morseFlow2 t z) := by
    apply euc5_ext <;> simp [toEuc, morseGrad2, morseGradVec, morseFlow2]
  rwa [hveq] at hcomp

set_option maxHeartbeats 1200000 in
/-- **Trajectory-Invariant Tube Bump Builder (`w2_swarm_exists_invariant_tube_bump_5d`)**:
Around any index-2 critical point `q` with exact `morseGrad2 2` chart `φ` on `closedBall 0 r_m`,
if the local attaching circle `S_loc = {φ.symm (√η cos θ, √η sin θ, 0, 0, 0)}` flows backward under
a complete cutoff flow `(Y, Φ)` agreeing with `X` on a regular open corridor `Ω` down to `a_ext < a`,
constructs a compact tube `T ⊆ Ω ∪ φ.symm '' ball 0 (r_m / 2)` and a globally `C^∞` bump
`ρ : M → [0, 1]` equal to `1` near `q`, `0` outside `T`, and `X`-invariant on `T ∩ {a < F < F q + η}`! -/
theorem w2_swarm_exists_invariant_tube_bump_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x : M, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {q : M} (hq : IsCriticalPt 5 F q)
    {φ : OpenPartialHomeomorph M Euc5}
    (hφ_ma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hq_src : q ∈ φ.source) (hq_0 : φ q = 0)
    {r_m : ℝ} (hrm_pos : 0 < r_m)
    (hcb_rm : Metric.closedBall (0 : Euc5) r_m ⊆ φ.target)
    (hφ_F : ∀ z ∈ Metric.closedBall (0 : Euc5) r_m, F (φ.symm z) = F q + morseQuad 2 5 z)
    (hφ_X : ∀ z ∈ Metric.closedBall (0 : Euc5) r_m, chartVec φ X.toFun z = morseGrad2 2 z)
    {a a_ext η : ℝ} (ha_ext : a_ext < a) (hη_pos : 0 < η)
    (hη_small : 4 * η < r_m ^ 2 / 4) (ha_lo : a < F q - 2 * η)
    {Y : SmoothVectorField 5 M} {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ))
    (hΦcurve : ∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (hmono : ∀ x, Monotone (fun t => F (Φ t x)))
    {Ω : Set M} (hΩ_open : IsOpen Ω)
    (hΩ_eq : ∀ x ∈ Ω, Y.toFun x = X.toFun x)
    (hΩ_pos : ∀ x ∈ Ω, 0 < X.lieDeriv F x)
    (hS_down : ∀ θ : ℝ, ∃ T < 0,
      F (Φ T (φ.symm (mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0))) = a_ext ∧
      ∀ t ∈ Set.Icc T 0,
        Φ t (φ.symm (mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0)) ∈ Ω) :
    ∃ (T : Set M) (ρ : M → ℝ),
      IsCompact T ∧ q ∈ T ∧
      T ⊆ Ω ∪ φ.symm '' Metric.ball (0 : Euc5) (r_m / 2) ∧
      T ⊆ {w : M | a_ext ≤ F w ∧ F w ≤ F q + 2 * η} ∧
      (∀ w ∈ T, IsCriticalPt 5 F w → w = q) ∧
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∉ T, ρ w = 0) ∧
      (ρ =ᶠ[𝓝 q] fun _ => 1) ∧
      (∀ w ∈ T, F w ∈ Set.Ioo a (F q + η) → X.lieDeriv ρ w = 0) := by
  classical
  have hφ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source :=
    contMDiffOn_of_mem_maximalAtlas hφ_ma
  have hφs_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hφ_ma
  have hY_lie_Ω : ∀ x ∈ Ω, Y.lieDeriv F x = X.lieDeriv F x := fun x hx => by
    unfold SmoothVectorField.lieDeriv; rw [hΩ_eq x hx]
  let c_loc : ℝ := F q - η
  -- Smooth regular hitting times at `c_loc` and `a_ext`:
  obtain ⟨hGloc_open, τ_loc, hτloc_sm, hτloc_hit, hτloc_uniq, hτloc_shift⟩ :=
    w2_swarm_regular_hit_time_smooth_5d Y Φ hΦ0 hΦadd hΦsm hΦcurve F hF hmono c_loc
  obtain ⟨hGa_open, τ_a, hτa_sm, hτa_hit, hτa_uniq, _⟩ :=
    w2_swarm_regular_hit_time_smooth_5d Y Φ hΦ0 hΦadd hΦsm hΦcurve F hF hmono a_ext
  let G_loc : Set M := {x : M | ∃ t : ℝ, F (Φ t x) = c_loc ∧ 0 < Y.lieDeriv F (Φ t x)}
  let G_a : Set M := {x : M | ∃ t : ℝ, F (Φ t x) = a_ext ∧ 0 < Y.lieDeriv F (Φ t x)}
  -- Local attaching circle `S_loc_z` in `closedBall 0 (r_m / 2)`:
  let S_loc_z : Set Euc5 := {z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) |
    morseV2 z - morseU2 z = -η ∧ morseP2 z = 0}
  have hSloc_param : ∀ z ∈ S_loc_z, ∃ θ : ℝ,
      z = mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0 := fun z hz => by
    have hu_nn : 0 ≤ morseU2 z := by unfold morseU2; positivity
    have hv_nn : 0 ≤ morseV2 z := by unfold morseV2; positivity
    have hv0 : morseV2 z = 0 := by
      rcases mul_eq_zero.mp hz.2.2 with hu0 | hv0
      · linarith [hz.2.1]
      · exact hv0
    have huη : morseU2 z = η := by linarith [hz.2.1]
    have hz2 : z 2 = 0 := by unfold morseV2 at hv0; nlinarith [sq_nonneg (z 3), sq_nonneg (z 4)]
    have hz3 : z 3 = 0 := by unfold morseV2 at hv0; nlinarith [sq_nonneg (z 2), sq_nonneg (z 4)]
    have hz4 : z 4 = 0 := by unfold morseV2 at hv0; nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
    have hsq : z 0 ^ 2 + z 1 ^ 2 = (Real.sqrt η) ^ 2 := by rw [Real.sq_sqrt hη_pos.le]; exact huη
    have hr : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
    have hle1 : -1 ≤ z 0 / Real.sqrt η := by rw [le_div_iff₀ hr]; nlinarith [sq_nonneg (z 1)]
    have hge1 : z 0 / Real.sqrt η ≤ 1 := by rw [div_le_iff₀ hr]; nlinarith [sq_nonneg (z 1)]
    have hcos : Real.cos (Real.arccos (z 0 / Real.sqrt η)) = z 0 / Real.sqrt η := Real.cos_arccos hle1 hge1
    have hsin : Real.sin (Real.arccos (z 0 / Real.sqrt η)) = |z 1| / Real.sqrt η := by
      rw [Real.sin_arccos]
      have h1 : 1 - (z 0 / Real.sqrt η) ^ 2 = (z 1 / Real.sqrt η) ^ 2 := by field_simp [hr.ne']; linarith
      rw [h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr]
    by_cases h1 : 0 ≤ z 1
    · refine ⟨Real.arccos (z 0 / Real.sqrt η), euc5_ext ?_ ?_ hz2 hz3 hz4⟩
      · simp only [mkEuc5_zero, hcos, mul_div_cancel₀ _ hr.ne']
      · simp only [mkEuc5_one, hsin, abs_of_nonneg h1, mul_div_cancel₀ _ hr.ne']
    · refine ⟨-Real.arccos (z 0 / Real.sqrt η), euc5_ext ?_ ?_ hz2 hz3 hz4⟩
      · simp only [mkEuc5_zero, Real.cos_neg, hcos, mul_div_cancel₀ _ hr.ne']
      · simp only [mkEuc5_one, Real.sin_neg, hsin, abs_of_neg (lt_of_not_ge h1)]; field_simp [hr.ne']
  -- Build open neighborhood `W_loc ⊆ G_loc ∩ G_a ∩ Ω ∩ φ.symm '' ball 0 (r_m / 2)` where backward flow stays in `Ω`:
  let U_half : Set M := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc5) (r_m / 2)
  have hUhalf_open : IsOpen U_half :=
    φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have hUhalf_eq : U_half = φ.symm '' Metric.ball (0 : Euc5) (r_m / 2) := by
    ext x; constructor
    · rintro ⟨hxs, hxb⟩; exact ⟨φ x, hxb, φ.left_inv hxs⟩
    · rintro ⟨z, hz, rfl⟩
      have hzt := hcb_rm (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))
      exact ⟨φ.map_target hzt, by simpa [φ.right_inv hzt] using hz⟩
  have hSloc_good : ∀ z ∈ S_loc_z, ∃ V_x : Set M, IsOpen V_x ∧ φ.symm z ∈ V_x ∧
      V_x ⊆ G_loc ∩ G_a ∩ Ω ∩ U_half ∧
      ∀ x ∈ V_x, τ_a x < 0 ∧ ∀ t ∈ Set.Icc (τ_a x) 0, Φ t x ∈ Ω := by
    intro z hz
    obtain ⟨θ, rfl⟩ := hSloc_param z hz
    set x₀ := φ.symm (mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0)
    obtain ⟨T₀, hT₀_neg, hT₀_F, hT₀_Ω⟩ := hS_down θ
    have hx₀_Ω : x₀ ∈ Ω := by simpa [hΦ0] using hT₀_Ω 0 ⟨hT₀_neg.le, le_rfl⟩
    have hz_ball : mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0 ∈
        Metric.ball (0 : Euc5) (r_m / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0‖ ^ 2 = η := by
        rw [norm_sq_euc5]; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
        have hcs := Real.sin_sq_add_cos_sq θ; nlinarith [Real.sq_sqrt hη_pos.le]
      nlinarith [norm_nonneg (mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0)]
    have hx₀_Uhalf : x₀ ∈ U_half := by rw [hUhalf_eq]; exact ⟨_, hz_ball, rfl⟩
    have hx₀_F : F x₀ = c_loc := by
      rw [hφ_F _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz_ball)),
        morseQuad2_eq_sub, hz.2.1]; dsimp [c_loc]; ring
    have hx₀_Gloc : x₀ ∈ G_loc := ⟨0, by rw [hΦ0, hx₀_F], by rw [hΦ0, hY_lie_Ω x₀ hx₀_Ω]; exact hΩ_pos x₀ hx₀_Ω⟩
    have hx₀_Ga : x₀ ∈ G_a := ⟨T₀, hT₀_F, by rw [hY_lie_Ω _ (hT₀_Ω T₀ ⟨le_rfl, hT₀_neg.le⟩)]; exact hΩ_pos _ (hT₀_Ω T₀ ⟨le_rfl, hT₀_neg.le⟩)⟩
    have hτa_x₀ : τ_a x₀ = T₀ := (hτa_uniq x₀ hx₀_Ga T₀ hT₀_F).symm
    -- By tube lemma on compact `[T₀ - ε_t, 0]` (actually `[T₀, 0]` enlarged slightly since `Φ T₀ x₀ ∈ Ω`!):
    have hΦ_cont : Continuous (Function.uncurry Φ) := hΦsm.continuous
    have hT₀_ext : ∃ ε_t > 0, ∀ t ∈ Set.Icc (T₀ - ε_t) 0, Φ t x₀ ∈ Ω := by
      have hcont0 : Continuous (fun t => Φ t x₀) := hΦ_cont.comp (continuous_id.prodMk continuous_const)
      obtain ⟨ε_t, hεt_pos, hεt_sub⟩ := Metric.isOpen_iff.mp (hΩ_open.preimage hcont0) T₀ (hT₀_Ω T₀ ⟨le_rfl, hT₀_neg.le⟩)
      refine ⟨ε_t / 2, by positivity, fun t ht => ?_⟩
      by_cases hle : T₀ ≤ t
      · exact hT₀_Ω t ⟨hle, ht.2⟩
      · exact hεt_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith [ht.1])
    obtain ⟨ε_t, hεt_pos, hεt_Ω⟩ := hT₀_ext
    have htube : Set.Icc (T₀ - ε_t) 0 ×ˢ {x₀} ⊆ (Function.uncurry Φ) ⁻¹' Ω := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      change Φ t x ∈ Ω
      have hx' : x = x₀ := Set.mem_singleton_iff.mp hx
      rw [hx']; exact hεt_Ω t ht
    obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hIcc_U₁, hx₀_U₂, hprod_sub⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton (hΩ_open.preimage hΦ_cont) htube
    have hτa_cont : ContinuousAt τ_a x₀ := (hτa_sm.continuousOn.continuousAt (hGa_open.mem_nhds hx₀_Ga))
    have hτa_near : ∀ᶠ x in 𝓝 x₀, T₀ - ε_t < τ_a x ∧ τ_a x < 0 :=
      hτa_cont.eventually (Ioo_mem_nhds (by linarith [hτa_x₀]) (by linarith [hτa_x₀]))
    obtain ⟨U₃, hU₃_sub, hU₃_open, hx₀_U₃⟩ := _root_.mem_nhds_iff.mp hτa_near
    let V_x : Set M := G_loc ∩ G_a ∩ Ω ∩ U_half ∩ U₂ ∩ U₃
    refine ⟨V_x, ((((hGloc_open.inter hGa_open).inter hΩ_open).inter hUhalf_open).inter hU₂_open).inter hU₃_open,
      ⟨⟨⟨⟨⟨hx₀_Gloc, hx₀_Ga⟩, hx₀_Ω⟩, hx₀_Uhalf⟩, hx₀_U₂ (Set.mem_singleton x₀)⟩, hx₀_U₃⟩,
      fun _ hx => hx.1.1, fun x hx => ?_⟩
    have hτb := hU₃_sub hx.2
    refine ⟨hτb.2, fun t ht => ?_⟩
    have ht' : t ∈ Set.Icc (T₀ - ε_t) 0 := ⟨le_trans hτb.1.le ht.1, ht.2⟩
    exact hprod_sub (show (t, x) ∈ U₁ ×ˢ U₂ from ⟨hIcc_U₁ ht', hx.1.2⟩)
  let W_loc : Set M := ⋃ (z : Euc5) (hz : z ∈ S_loc_z), (hSloc_good z hz).choose
  have hWloc_open : IsOpen W_loc :=
    isOpen_iUnion fun z => isOpen_iUnion fun hz => (hSloc_good z hz).choose_spec.1
  have hWloc_sub : W_loc ⊆ G_loc ∩ G_a ∩ Ω ∩ U_half := by
    intro x hx; simp only [W_loc, Set.mem_iUnion] at hx
    rcases hx with ⟨z, hz, hxV⟩; exact (hSloc_good z hz).choose_spec.2.2.1 hxV
  have hWloc_down : ∀ x ∈ W_loc, τ_a x < 0 ∧ ∀ t ∈ Set.Icc (τ_a x) 0, Φ t x ∈ Ω := by
    intro x hx; simp only [W_loc, Set.mem_iUnion] at hx
    rcases hx with ⟨z, hz, hxV⟩; exact (hSloc_good z hz).choose_spec.2.2.2 x hxV
  have hSloc_W : ∀ z ∈ S_loc_z, φ.symm z ∈ W_loc := fun z hz => by
    simp only [W_loc, Set.mem_iUnion]; exact ⟨z, hz, (hSloc_good z hz).choose_spec.2.1⟩
  -- Shrink `(δ_h, ε_P)` so the compact band `C_band` around `S_loc_z` lies inside `φ.symm ⁻¹' W_loc`!
  have hex_band : ∃ δ_h ε_P : ℝ, 0 < δ_h ∧ δ_h < η / 4 ∧ 0 < ε_P ∧ 2 * ε_P < η ^ 2 / 16 ∧
      (4 * ε_P / η + η + δ_h) * Real.exp (-1) < η ∧
      4 * ε_P / η - (η - δ_h) * Real.exp 1 < -η ∧
      ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m / 2),
        |morseV2 z - morseU2 z + η| ≤ δ_h → morseP2 z ≤ 2 * ε_P → φ.symm z ∈ W_loc := by
    -- First show by compactness of `closedBall 0 (r_m / 2)` that `∃ ρ₀ > 0` works for membership in `W_loc`:
    have hex_ρ0 : ∃ ρ₀ > 0, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m / 2),
        |morseV2 z - morseU2 z + η| ≤ ρ₀ → morseP2 z ≤ ρ₀ → φ.symm z ∈ W_loc := by
      by_contra hall; push Not at hall
      have hseq : ∀ n : ℕ, ∃ z ∈ Metric.closedBall (0 : Euc5) (r_m / 2),
          |morseV2 z - morseU2 z + η| ≤ (1 : ℝ) / (n + 1) ∧ morseP2 z ≤ (1 : ℝ) / (n + 1) ∧ φ.symm z ∉ W_loc :=
        fun n => hall (1 / (n + 1)) (by positivity)
      choose zn hzn_cb hzn_h hzn_P hzn_out using hseq
      obtain ⟨z₀, hz₀_cb, ns, hns_mono, hzn_lim⟩ :=
        (isCompact_closedBall (0 : Euc5) (r_m / 2)).tendsto_subseq hzn_cb
      have hinv_0 : Tendsto (fun n : ℕ => (1 : ℝ) / (ns n + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hns_mono.tendsto_atTop
      have hh_lim : Tendsto (fun n => |morseV2 (zn (ns n)) - morseU2 (zn (ns n)) + η|) atTop
          (𝓝 |morseV2 z₀ - morseU2 z₀ + η|) :=
        (continuous_abs.comp ((contDiff_morseV2.continuous.sub contDiff_morseU2.continuous).add
          continuous_const)).continuousAt.tendsto.comp hzn_lim
      have hP_lim : Tendsto (fun n => morseP2 (zn (ns n))) atTop (𝓝 (morseP2 z₀)) :=
        contDiff_morseP2.continuous.continuousAt.tendsto.comp hzn_lim
      have hh0 : |morseV2 z₀ - morseU2 z₀ + η| = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto hh_lim hinv_0 (Filter.Eventually.of_forall fun n => hzn_h (ns n)))
          (abs_nonneg _)
      have hP0 : morseP2 z₀ = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto hP_lim hinv_0 (Filter.Eventually.of_forall fun n => hzn_P (ns n)))
          (mul_nonneg (by unfold morseU2; positivity) (by unfold morseV2; positivity))
      have hz₀_S : z₀ ∈ S_loc_z := ⟨hz₀_cb, by linarith [abs_eq_zero.mp hh0], hP0⟩
      have hW_in : φ.symm z₀ ∈ W_loc := hSloc_W z₀ hz₀_S
      have hcont_symm : ContinuousAt φ.symm z₀ :=
        φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds
          (hcb_rm (Metric.closedBall_subset_closedBall (by linarith) hz₀_cb)))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((hcont_symm.tendsto.comp hzn_lim).eventually (hWloc_open.mem_nhds hW_in))
      exact hzn_out (ns N) (hN N le_rfl)
    obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := hex_ρ0
    have hexp_gt : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    have hexp_lt : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    let δ_h : ℝ := min (min (η / 8) ρ₀) (η / 8)
    let ε_P : ℝ := min (min (η ^ 2 / 64) (ρ₀ / 2)) (η ^ 2 / 64)
    have hδh_pos : 0 < δ_h := by dsimp [δ_h]; positivity
    have hεP_pos : 0 < ε_P := by dsimp [ε_P]; positivity
    have hδh_le1 : δ_h ≤ η / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδh_leρ : δ_h ≤ ρ₀ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hεP_le1 : ε_P ≤ η ^ 2 / 64 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hεP_leρ : 2 * ε_P ≤ ρ₀ := by have := le_trans (min_le_left _ _) (min_le_right _ _) (a := ε_P); dsimp [ε_P] at this; linarith
    have h4ε : 4 * ε_P / η ≤ η / 16 := by rw [div_le_iff₀ hη_pos]; nlinarith
    refine ⟨δ_h, ε_P, hδh_pos, by linarith, hεP_pos, by nlinarith, ?_, ?_,
      fun z hz h1 h2 => hρ₀ z hz (le_trans h1 hδh_leρ) (le_trans h2 hεP_leρ)⟩
    · have hpos1 : 0 < 4 * ε_P / η + η + δ_h := by positivity
      calc (4 * ε_P / η + η + δ_h) * Real.exp (-1)
          < (4 * ε_P / η + η + δ_h) * (1 / 2) := mul_lt_mul_of_pos_left hexp_lt hpos1
        _ ≤ (η / 16 + η + η / 8) * (1 / 2) := by linarith
        _ < η := by linarith
    · have hpos2 : 0 < η - δ_h := by linarith
      calc 4 * ε_P / η - (η - δ_h) * Real.exp 1
          < 4 * ε_P / η - (η - δ_h) * 2 := by nlinarith
        _ ≤ η / 16 - (η - η / 8) * 2 := by linarith
        _ < -η := by linarith
  obtain ⟨δ_h, ε_P, hδh_pos, hδh_lt, hεP_pos, hεP_lt, hexp_hi, hexp_lo, hband_W⟩ := hex_band
  -- Overlap theorem: for EVERY `z ∈ ball 0 (r_m / 2)` with `|morseV2 z - morseU2 z + η| ≤ δ_h` and `morseP2 z ≤ 2 * ε_P`,
  -- `φ.symm z ∈ G_loc`, `Φ (τ_loc (φ.symm z)) (φ.symm z) ∈ W_loc`, and `morseP2 (φ (Φ (τ_loc (φ.symm z)) (φ.symm z))) = morseP2 z`!
  have hoverlap : ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m / 2),
      |morseV2 z - morseU2 z + η| ≤ δ_h → morseP2 z ≤ 2 * ε_P →
      let x := φ.symm z
      x ∈ G_loc ∧ Φ (τ_loc x) x ∈ W_loc ∧ Φ (τ_loc x) x ∈ φ.source ∧
        morseP2 (φ (Φ (τ_loc x) x)) = morseP2 z ∧
        φ (Φ (τ_loc x) x) ∈ Metric.closedBall (0 : Euc5) (r_m / 2) ∧
        morseV2 (φ (Φ (τ_loc x) x)) - morseU2 (φ (Φ (τ_loc x) x)) = -η := by
    intro z hz hh hP x
    have hu_nn : 0 ≤ morseU2 z := by unfold morseU2; positivity
    have hv_nn : 0 ≤ morseV2 z := by unfold morseV2; positivity
    have habs := abs_le.mp hh
    have hu_ge : η - δ_h ≤ morseU2 z := by linarith
    have hv_le : morseV2 z ≤ 4 * ε_P / η := by
      rw [le_div_iff₀ hη_pos]
      have h1 : morseU2 z * morseV2 z ≤ 2 * ε_P := hP
      nlinarith
    have hu_le : morseU2 z ≤ 4 * ε_P / η + η + δ_h := by linarith
    let hfun : ℝ → ℝ := fun t => morseV2 z * Real.exp (4 * t) - morseU2 z * Real.exp (-4 * t)
    have hh_cont : Continuous hfun :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have hh_lo : hfun (-(1 / 4)) < -η := by
      dsimp only [hfun]
      rw [show (4 : ℝ) * -(1 / 4) = -1 by ring, show -(4 : ℝ) * -(1 / 4) = 1 by ring]
      have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have h2 : morseV2 z * Real.exp (-1) ≤ 4 * ε_P / η := by nlinarith
      have h3 : (η - δ_h) * Real.exp 1 ≤ morseU2 z * Real.exp 1 := by nlinarith [Real.exp_pos 1]
      linarith
    have hh_hi : -η < hfun (1 / 4) := by
      dsimp only [hfun]
      rw [show (4 : ℝ) * (1 / 4) = 1 by ring, show -(4 : ℝ) * (1 / 4) = -1 by ring]
      have h1 : 0 ≤ morseV2 z * Real.exp 1 := by positivity
      have h2 : morseU2 z * Real.exp (-1) ≤ (4 * ε_P / η + η + δ_h) * Real.exp (-1) := by nlinarith [Real.exp_pos (-1)]
      linarith
    obtain ⟨t₀, _, ht₀_eq⟩ := intermediate_value_Icc (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4) hh_cont.continuousOn
      ⟨hh_lo.le, hh_hi.le⟩
    have hh_strict : StrictMono hfun := fun s₁ s₂ hlt => by
      dsimp only [hfun]
      have h1 : morseV2 z * Real.exp (4 * s₁) ≤ morseV2 z * Real.exp (4 * s₂) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hv_nn
      have h2 : morseU2 z * Real.exp (-4 * s₂) < morseU2 z * Real.exp (-4 * s₁) :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by linarith)
      linarith
    -- On `s ∈ uIcc 0 t₀`, `hfun s` lies between `hfun 0` and `-η`, so `|hfun s + η| ≤ δ_h`,
    -- `morseP2 (morseFlow2 s z) = morseP2 z ≤ 2 * ε_P`, and `‖morseFlow2 s z‖ < r_m / 2`!
    have hflow_cb : ∀ s ∈ Set.uIcc 0 t₀,
        morseFlow2 s z ∈ Metric.ball (0 : Euc5) (r_m / 2) ∧
        |morseV2 (morseFlow2 s z) - morseU2 (morseFlow2 s z) + η| ≤ δ_h ∧
        morseP2 (morseFlow2 s z) ≤ 2 * ε_P := fun s hs => by
      have hh_s : |hfun s + η| ≤ δ_h := by
        rcases le_total 0 t₀ with h0t | ht0
        · rw [Set.uIcc_of_le h0t] at hs
          have hlo := hh_strict.monotone hs.1
          have hhi := hh_strict.monotone hs.2
          rw [ht₀_eq] at hhi
          have h0_eq : hfun 0 = morseV2 z - morseU2 z := by simp [hfun]
          rw [h0_eq] at hlo; rw [abs_le]; exact ⟨by linarith, by linarith⟩
        · rw [Set.uIcc_of_ge ht0] at hs
          have hlo := hh_strict.monotone hs.1
          have hhi := hh_strict.monotone hs.2
          rw [ht₀_eq] at hlo
          have h0_eq : hfun 0 = morseV2 z - morseU2 z := by simp [hfun]
          rw [h0_eq] at hhi; rw [abs_le]; exact ⟨by linarith, by linarith⟩
      have hdiff_eq : morseV2 (morseFlow2 s z) - morseU2 (morseFlow2 s z) = hfun s := by
        rw [morseV2_morseFlow2, morseU2_morseFlow2]
      have hPs : morseP2 (morseFlow2 s z) = morseP2 z := morseP2_morseFlow2 s z
      have hnorm_lt : ‖morseFlow2 s z‖ < r_m / 2 := by
        have hsq : (morseU2 (morseFlow2 s z) + morseV2 (morseFlow2 s z)) ^ 2 =
            (morseV2 (morseFlow2 s z) - morseU2 (morseFlow2 s z)) ^ 2 + 4 * morseP2 (morseFlow2 s z) := by
          unfold morseP2; ring
        have hdiff_bd : |morseV2 (morseFlow2 s z) - morseU2 (morseFlow2 s z)| ≤ 2 * η := by
          rw [hdiff_eq]; have := abs_le.mp hh_s; rw [abs_le]; exact ⟨by linarith, by linarith⟩
        have hsum_sq : (‖morseFlow2 s z‖ ^ 2) ^ 2 < (3 * η) ^ 2 := by
          rw [norm_sq_eq_morseU2_add_V2, hsq, hPs]
          have h1 : (morseV2 (morseFlow2 s z) - morseU2 (morseFlow2 s z)) ^ 2 ≤ (2 * η) ^ 2 := by
            have := abs_le.mp hdiff_bd; nlinarith
          nlinarith
        have hsum_lt : ‖morseFlow2 s z‖ ^ 2 < 3 * η := by nlinarith [sq_nonneg (‖morseFlow2 s z‖ ^ 2)]
        nlinarith [norm_nonneg (morseFlow2 s z)]
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt, by rwa [hdiff_eq], by rwa [hPs]⟩
    -- Open interval around `uIcc 0 t₀` staying inside `ball 0 (r_m / 2)` for `IsIntegralCurve`:
    let I_fl : Set ℝ := {s : ℝ | morseFlow2 s z ∈ Metric.ball (0 : Euc5) (r_m / 2)}
    have hfl_cont : Continuous (fun s => morseFlow2 s z) := by
      have hcd : ContDiff ℝ ∞ (fun s => morseFlow2 s z) := by
        let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
          (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
        refine toEuc.contDiff.comp (contDiff_pi.mpr fun i => ?_)
        fin_cases i
        · exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
        · exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
        · exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
        · exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
        · exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
      exact hcd.continuous
    have hIfl_open : IsOpen I_fl := Metric.isOpen_ball.preimage hfl_cont
    have huIcc_sub : Set.uIcc 0 t₀ ⊆ I_fl := fun s hs => (hflow_cb s hs).1
    have hcurve_X : X.IsIntegralCurve (fun s => φ.symm (morseFlow2 s z)) I_fl := by
      have hcontM : ContinuousOn (fun s => φ.symm (morseFlow2 s z)) I_fl :=
        φ.continuousOn_symm.comp hfl_cont.continuousOn fun s hs =>
          hcb_rm (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hs))
      refine ⟨hcontM, fun s hs e he hmem => ?_⟩
      have hcb_s : morseFlow2 s z ∈ Metric.closedBall (0 : Euc5) r_m :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hs)
      have hd_φ : HasDerivAt (fun u => φ (φ.symm (morseFlow2 u z)))
          (chartVec φ X.toFun (φ (φ.symm (morseFlow2 s z)))) s := by
        have hev : (fun u => φ (φ.symm (morseFlow2 u z))) =ᶠ[𝓝 s] fun u => morseFlow2 u z :=
          Filter.eventually_of_mem (hIfl_open.mem_nhds hs) fun u hu =>
            φ.right_inv (hcb_rm (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu)))
        rw [φ.right_inv (hcb_rm hcb_s), hφ_X _ hcb_s]
        exact (hasDerivAt_morseFlow2 s z).congr_of_eventuallyEq hev
      exact X.hasDerivAt_chart_of_chart hφ_ma he (hcontM.continuousAt (hIfl_open.mem_nhds hs))
        (φ.map_target (hcb_rm hcb_s)) hmem hd_φ
    have hseg_Ω : ∀ s ∈ Set.uIcc 0 t₀, φ.symm (morseFlow2 s z) ∈ Ω := fun s hs =>
      (hWloc_sub (hband_W _ (Metric.ball_subset_closedBall (hflow_cb s hs).1) (hflow_cb s hs).2.1 (hflow_cb s hs).2.2)).1.2
    have hΦ_eq_t0 : Φ t₀ x = φ.symm (morseFlow2 t₀ z) := by
      have h := w2_flow_agrees_on_segment_5d (X := X) (Y := Y) hΩ_open hΩ_eq
        Φ hΦ0 hΦcurve hIfl_open hcurve_X huIcc_sub hseg_Ω t₀ Set.right_mem_uIcc
      rw [morseFlow2_zero] at h; exact h
    have hhit_cb : morseFlow2 t₀ z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) :=
      Metric.ball_subset_closedBall (hflow_cb t₀ Set.right_mem_uIcc).1
    have ht₀_eq' : morseV2 z * Real.exp (4 * t₀) - morseU2 z * Real.exp (-4 * t₀) = -η := ht₀_eq
    have hhit_F : F (Φ t₀ x) = c_loc := by
      rw [hΦ_eq_t0, hφ_F _ (Metric.closedBall_subset_closedBall (by linarith) hhit_cb),
        morseQuad2_eq_sub, morseV2_morseFlow2, morseU2_morseFlow2, ht₀_eq']
      dsimp [c_loc]; ring
    have hhit_W : Φ t₀ x ∈ W_loc := by
      rw [hΦ_eq_t0]
      exact hband_W _ hhit_cb (hflow_cb t₀ Set.right_mem_uIcc).2.1 (hflow_cb t₀ Set.right_mem_uIcc).2.2
    have hx_Gloc : x ∈ G_loc :=
      ⟨t₀, hhit_F, by rw [hY_lie_Ω _ (hWloc_sub hhit_W).1.2]; exact hΩ_pos _ (hWloc_sub hhit_W).1.2⟩
    have hτ_eq : τ_loc x = t₀ := (hτloc_uniq x hx_Gloc t₀ hhit_F).symm
    have hhit_tgt : morseFlow2 t₀ z ∈ φ.target := hcb_rm (Metric.closedBall_subset_closedBall (by linarith) hhit_cb)
    rw [hτ_eq]
    refine ⟨hx_Gloc, hhit_W, by rw [hΦ_eq_t0]; exact φ.map_target hhit_tgt, ?_, ?_, ?_⟩
    · rw [hΦ_eq_t0, φ.right_inv hhit_tgt, morseP2_morseFlow2]
    · rw [hΦ_eq_t0, φ.right_inv hhit_tgt]; exact hhit_cb
    · rw [hΦ_eq_t0, φ.right_inv hhit_tgt, morseV2_morseFlow2, morseU2_morseFlow2]; exact ht₀_eq
  -- Compact cross-section `C_ε`, bottom flow tube `T_bot`, top chart piece `T_top`, and `T := T_bot ∪ T_top`:
  let C_ε : Set M := φ.symm '' {z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) |
    morseV2 z - morseU2 z = -η ∧ morseP2 z ≤ ε_P}
  have hCε_cpt : IsCompact C_ε := by
    have hcl : IsClosed {z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) |
        morseV2 z - morseU2 z = -η ∧ morseP2 z ≤ ε_P} :=
      Metric.isClosed_closedBall.inter
        ((isClosed_eq (contDiff_morseV2.continuous.sub contDiff_morseU2.continuous) continuous_const).inter
          (isClosed_le contDiff_morseP2.continuous continuous_const))
    have hsub_cb : {z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) |
        morseV2 z - morseU2 z = -η ∧ morseP2 z ≤ ε_P} ⊆ φ.target := fun z hz =>
      hcb_rm (Metric.closedBall_subset_closedBall (by linarith : r_m / 2 ≤ r_m) hz.1)
    exact ((isCompact_closedBall (0 : Euc5) (r_m / 2)).of_isClosed_subset hcl fun _ hz => hz.1).image_of_continuousOn
      (φ.continuousOn_symm.mono hsub_cb)
  have hCε_W : C_ε ⊆ W_loc := by
    rintro _ ⟨z, hz, rfl⟩
    exact hband_W z hz.1 (by rw [hz.2.1]; simp [hδh_pos.le]) (by linarith [hz.2.2])
  let T_bot : Set M := (Function.uncurry Φ) '' {p : ℝ × M | p.2 ∈ C_ε ∧ p.1 ∈ Set.Icc (τ_a p.2) 0}
  have hTbot_cpt : IsCompact T_bot := by
    have hτa_contC : ContinuousOn τ_a C_ε := hτa_sm.continuousOn.mono fun x hx => (hWloc_sub (hCε_W hx)).1.1.2
    have hS_ne_or : C_ε = ∅ ∨ C_ε.Nonempty := C_ε.eq_empty_or_nonempty
    rcases hS_ne_or with hemp | hne
    · have : T_bot = ∅ := by ext x; simp [T_bot, hemp]
      rw [this]; exact isCompact_empty
    · obtain ⟨x_m, hx_m, hmin⟩ := hCε_cpt.exists_isMinOn hne hτa_contC
      let M_t : ℝ := τ_a x_m
      have hsub : {p : ℝ × M | p.2 ∈ C_ε ∧ p.1 ∈ Set.Icc (τ_a p.2) 0} ⊆ Set.Icc M_t 0 ×ˢ C_ε :=
        fun p hp => ⟨⟨le_trans (hmin hp.1) hp.2.1, hp.2.2⟩, hp.1⟩
      have hcl : IsClosed {p : ℝ × M | p.2 ∈ C_ε ∧ p.1 ∈ Set.Icc (τ_a p.2) 0} := by
        have hcont_sub : ContinuousOn (fun p : ℝ × M => τ_a p.2 - p.1) (Set.Icc M_t 0 ×ˢ C_ε) :=
          (hτa_contC.comp continuousOn_snd fun _ hp => hp.2).sub continuousOn_fst
        have hEq : {p : ℝ × M | p.2 ∈ C_ε ∧ p.1 ∈ Set.Icc (τ_a p.2) 0} =
            (Set.Icc M_t 0 ×ˢ C_ε) ∩ (fun p : ℝ × M => τ_a p.2 - p.1) ⁻¹' Set.Iic 0 := by
          ext p; constructor
          · intro hp; exact ⟨hsub hp, by show τ_a p.2 - p.1 ≤ 0; linarith [hp.2.1]⟩
          · rintro ⟨hp, hle⟩; exact ⟨hp.2, by show τ_a p.2 ≤ p.1; linarith [show τ_a p.2 - p.1 ≤ 0 from hle], hp.1.2⟩
        rw [hEq]
        exact hcont_sub.preimage_isClosed_of_isClosed (isClosed_Icc.prod hCε_cpt.isClosed) isClosed_Iic
      exact ((isCompact_Icc.prod hCε_cpt).of_isClosed_subset hcl hsub).image hΦsm.continuous
  have hTbot_Ω : T_bot ⊆ Ω := by
    rintro _ ⟨⟨t, y⟩, ⟨hyC, ht⟩, rfl⟩
    exact (hWloc_down y (hCε_W hyC)).2 t ht
  have hTbot_F : ∀ w ∈ T_bot, a_ext ≤ F w ∧ F w ≤ c_loc := by
    rintro _ ⟨⟨t, y⟩, ⟨hyC, ht⟩, rfl⟩
    dsimp only [Function.uncurry]
    have hyW := hCε_W hyC
    have hyF : F y = c_loc := by
      rcases hyC with ⟨z, hz, rfl⟩
      rw [hφ_F z (Metric.closedBall_subset_closedBall (by linarith) hz.1), morseQuad2_eq_sub, hz.2.1]
      dsimp [c_loc]; ring
    exact ⟨by rw [← (hτa_hit y (hWloc_sub hyW).1.1.2).1]; exact hmono y ht.1,
           by have h1 : F (Φ t y) ≤ F (Φ 0 y) := hmono y ht.2; rwa [hΦ0, hyF] at h1⟩
  have hTbot_Gloc : ∀ w ∈ T_bot, w ∈ G_loc ∧ Φ (τ_loc w) w ∈ C_ε := by
    rintro _ ⟨⟨t, y⟩, ⟨hyC, ht⟩, rfl⟩
    dsimp only [Function.uncurry]
    have hyW := hCε_W hyC
    have hyF : F y = c_loc := by
      rcases hyC with ⟨z, hz, rfl⟩
      rw [hφ_F z (Metric.closedBall_subset_closedBall (by linarith) hz.1), morseQuad2_eq_sub, hz.2.1]
      dsimp [c_loc]; ring
    have hτy0 : τ_loc y = 0 := (hτloc_uniq y (hWloc_sub hyW).1.1.1 0 (by rw [hΦ0, hyF])).symm
    have hsh := hτloc_shift y (hWloc_sub hyW).1.1.1 t
    refine ⟨hsh.1, ?_⟩
    rw [hsh.2, hτy0, zero_sub, hΦadd, neg_add_cancel, hΦ0]; exact hyC
  let T_top : Set M := φ.symm '' {z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) |
    -η - δ_h ≤ morseV2 z - morseU2 z ∧ morseV2 z - morseU2 z ≤ 2 * η ∧ morseP2 z ≤ ε_P}
  have hTtop_ball : T_top ⊆ φ.symm '' Metric.ball (0 : Euc5) (r_m / 2) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : (morseU2 z + morseV2 z) ^ 2 = (morseV2 z - morseU2 z) ^ 2 + 4 * morseP2 z := by
      unfold morseP2; ring
    have hdiff_sq : (morseV2 z - morseU2 z) ^ 2 ≤ (2 * η) ^ 2 := by nlinarith [hz.2.1, hz.2.2.1]
    have hsum_sq : (‖z‖ ^ 2) ^ 2 < (3 * η) ^ 2 := by
      rw [norm_sq_eq_morseU2_add_V2, hsq]; nlinarith [hz.2.2.2]
    have hsum_lt : ‖z‖ ^ 2 < 3 * η := by nlinarith [sq_nonneg (‖z‖ ^ 2)]
    nlinarith [norm_nonneg z]
  have hTtop_cpt : IsCompact T_top := by
    have hcl : IsClosed {z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) |
        -η - δ_h ≤ morseV2 z - morseU2 z ∧ morseV2 z - morseU2 z ≤ 2 * η ∧ morseP2 z ≤ ε_P} :=
      Metric.isClosed_closedBall.inter
        ((isClosed_le continuous_const (contDiff_morseV2.continuous.sub contDiff_morseU2.continuous)).inter
          ((isClosed_le (contDiff_morseV2.continuous.sub contDiff_morseU2.continuous) continuous_const).inter
            (isClosed_le contDiff_morseP2.continuous continuous_const)))
    have hsub_cb : {z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) |
        -η - δ_h ≤ morseV2 z - morseU2 z ∧ morseV2 z - morseU2 z ≤ 2 * η ∧ morseP2 z ≤ ε_P} ⊆ φ.target :=
      fun z hz => hcb_rm (Metric.closedBall_subset_closedBall (by linarith : r_m / 2 ≤ r_m) hz.1)
    exact ((isCompact_closedBall (0 : Euc5) (r_m / 2)).of_isClosed_subset hcl fun _ hz => hz.1).image_of_continuousOn
      (φ.continuousOn_symm.mono hsub_cb)
  have hTtop_F : ∀ w ∈ T_top, a_ext ≤ F w ∧ F w ≤ F q + 2 * η := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hφ_F z (Metric.closedBall_subset_closedBall (by linarith) hz.1), morseQuad2_eq_sub]
    exact ⟨by linarith [hz.2.1], by linarith [hz.2.2.1]⟩
  let T : Set M := T_bot ∪ T_top
  have hT_cpt : IsCompact T := hTbot_cpt.union hTtop_cpt
  have hq_Ttop : q ∈ T_top := by
    refine ⟨0, ⟨Metric.mem_closedBall_self (by positivity), ?_, ?_, ?_⟩, ?_⟩
    · simp [morseU2, morseV2]; linarith
    · simp [morseU2, morseV2]; linarith
    · simp [morseP2, morseU2, morseV2]; linarith
    · rw [← hq_0, φ.left_inv hq_src]
  have hT_crit : ∀ w ∈ T, IsCriticalPt 5 F w → w = q := by
    intro w hw hcrit
    rcases hw with hbot | htop
    · exact absurd (hΩ_pos w (hTbot_Ω hbot)) (by rw [hX_pos]; exact not_not.mpr hcrit)
    · rcases hTtop_ball htop with ⟨z, hz, rfl⟩
      have hcb_z : z ∈ Metric.closedBall (0 : Euc5) r_m :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz)
      have hX0 : X.lieDeriv F (φ.symm z) = 0 :=
        le_antisymm (not_lt.mp (by rw [hX_pos]; exact not_not.mpr hcrit)) (hX_nn _)
      have hchart := X.lieDeriv_chart hF hφ_ma (hcb_rm hcb_z)
      have hev : (F ∘ φ.symm) =ᶠ[𝓝 z] fun u => F q + morseQuad 2 5 u :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hz))
          fun u hu => hφ_F u (Metric.ball_subset_closedBall hu)
      rw [hev.fderiv_eq, hφ_X z hcb_z] at hchart
      have hmq_cd : ContDiff ℝ ∞ (morseQuad 2 5) := by
        have hEq : morseQuad 2 5 = fun u => morseV2 u - morseU2 u := funext morseQuad2_eq_sub
        rw [hEq]; exact contDiff_morseV2.sub contDiff_morseU2
      have hfd_add : fderiv ℝ (fun u => F q + morseQuad 2 5 u) z = fderiv ℝ (morseQuad 2 5) z := by
        have h1 := ((hasFDerivAt_const (F q) z).add (hmq_cd.differentiable (by simp) z).hasFDerivAt).fderiv
        simp [h1]
      rw [hfd_add, fderiv_morseQuad_morseGrad2] at hchart
      have hz0 : z = 0 := norm_eq_zero.mp (by nlinarith)
      rw [hz0, ← hq_0, φ.left_inv hq_src]
  -- Smooth height cutoff `χ_h` and raw invariant bump `ρ_in`, `ρ`:
  let χ_h : ℝ → ℝ := fun h =>
    Real.smoothTransition ((h - a_ext) / (a - a_ext)) *
    Real.smoothTransition ((F q + 2 * η - h) / η)
  have hχh_cd : ContDiff ℝ ∞ χ_h :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hχh_Icc : ∀ h, χ_h h ∈ Set.Icc (0 : ℝ) 1 := fun h =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
     by nlinarith [Real.smoothTransition.nonneg ((h - a_ext) / (a - a_ext)),
       Real.smoothTransition.le_one ((h - a_ext) / (a - a_ext)),
       Real.smoothTransition.nonneg ((F q + 2 * η - h) / η),
       Real.smoothTransition.le_one ((F q + 2 * η - h) / η)]⟩
  have hχh_one : ∀ h ∈ Set.Icc a (F q + η), χ_h h = 1 := fun h hh => by
    dsimp only [χ_h]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith [hh.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div hη_pos).mpr (by linarith [hh.2])), mul_one]
  have hχh_zero_lo : ∀ h ≤ a_ext, χ_h h = 0 := fun h hh => by
    dsimp only [χ_h]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
  have hχh_zero_hi : ∀ h, F q + 2 * η ≤ h → χ_h h = 0 := fun h hh => by
    dsimp only [χ_h]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη_pos.le), mul_zero]
  let ρ_in : M → ℝ := fun w =>
    if w ∈ φ.source then Real.smoothTransition ((ε_P - morseP2 (φ w)) / (ε_P / 2)) else 0
  have hρin_Icc : ∀ w, ρ_in w ∈ Set.Icc (0 : ℝ) 1 := fun w => by
    dsimp only [ρ_in]; split_ifs
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hρin_sm : ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ ρ_in φ.source := fun w hw => by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞
        (fun x => Real.smoothTransition ((ε_P - morseP2 (φ x)) / (ε_P / 2))) w :=
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_morseP2).div_const _)).contMDiff.contMDiffAt.comp w
        (hφ_sm.contMDiffAt (φ.open_source.mem_nhds hw))
    exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (φ.open_source.mem_nhds hw) fun x hx => by
      simp [ρ_in, hx])).contMDiffWithinAt
  let ρ_raw : M → ℝ := fun w =>
    if w ∈ T_bot then ρ_in (Φ (τ_loc w) w)
    else if w ∈ T_top then ρ_in w
    else 0
  let ρ : M → ℝ := fun w => χ_h (F w) * ρ_raw w
  -- Helper: local characterization of `ρ` in Case B (`x ∈ T, F x < c_loc`) and Case C (`x ∈ T, F x ≥ c_loc`)!
  have hρ_ev_bot : ∀ x ∈ T, F x < c_loc →
      ρ =ᶠ[𝓝 x] fun y => χ_h (F y) * ρ_in (Φ (τ_loc y) y) := by
    intro x hx hFx
    have hx_bot : x ∈ T_bot := by
      rcases hx with hbot | htop
      · exact hbot
      · rcases htop with ⟨z, hz, rfl⟩
        have hFz : F (φ.symm z) = F q + (morseV2 z - morseU2 z) := by
          rw [hφ_F z (Metric.closedBall_subset_closedBall (by linarith) hz.1), morseQuad2_eq_sub]
        have habs : |morseV2 z - morseU2 z + η| ≤ δ_h := by
          rw [abs_le]; exact ⟨by linarith [hz.2.1], by linarith⟩
        have hov := hoverlap z hz.1 habs (by linarith [hz.2.2.2])
        have hhit_C : Φ (τ_loc (φ.symm z)) (φ.symm z) ∈ C_ε :=
          ⟨φ (Φ (τ_loc (φ.symm z)) (φ.symm z)),
           ⟨hov.2.2.2.2.1, hov.2.2.2.2.2, by rw [hov.2.2.2.1]; exact hz.2.2.2⟩,
           φ.left_inv hov.2.2.1⟩
        have ht_in : -τ_loc (φ.symm z) ∈ Set.Icc (τ_a (Φ (τ_loc (φ.symm z)) (φ.symm z))) 0 := by
          set y_h := Φ (τ_loc (φ.symm z)) (φ.symm z)
          have hy_eq : Φ (-τ_loc (φ.symm z)) y_h = φ.symm z := by
            dsimp [y_h]; rw [hΦadd, neg_add_cancel, hΦ0]
          constructor
          · by_contra hlt; push Not at hlt
            have h1 : F (Φ (-τ_loc (φ.symm z)) y_h) ≤ F (Φ (τ_a y_h) y_h) := hmono y_h hlt.le
            rw [hy_eq, (hτa_hit y_h (hWloc_sub hov.2.1).1.1.2).1] at h1
            linarith [hFz, hz.2.1, ha_ext, ha_lo, hδh_lt]
          · by_contra hgt; push Not at hgt
            have h1 : F (Φ 0 y_h) ≤ F (Φ (-τ_loc (φ.symm z)) y_h) := hmono y_h hgt.le
            rw [hy_eq, hΦ0, (hτloc_hit _ hov.1).1] at h1
            linarith
        exact ⟨(-τ_loc (φ.symm z), Φ (τ_loc (φ.symm z)) (φ.symm z)), ⟨hhit_C, ht_in⟩,
          by dsimp only [Function.uncurry]; rw [hΦadd, neg_add_cancel, hΦ0]⟩
    have hx_G := hTbot_Gloc x hx_bot
    let U_B : Set M := {y : M | F y < c_loc} ∩ (G_loc ∩ (fun y => Φ (τ_loc y) y) ⁻¹' W_loc)
    have hUB_open : IsOpen U_B := by
      have hmap_cont : ContinuousOn (fun y => Φ (τ_loc y) y) G_loc :=
        hΦsm.continuous.comp_continuousOn (hτloc_sm.continuousOn.prodMk continuousOn_id)
      exact (isOpen_lt hF.continuous continuous_const).inter
        (hmap_cont.isOpen_inter_preimage hGloc_open hWloc_open)
    have hx_UB : x ∈ U_B := ⟨hFx, hx_G.1, hCε_W hx_G.2⟩
    filter_upwards [hUB_open.mem_nhds hx_UB] with y hy
    dsimp only [ρ, ρ_raw]
    by_cases hyb : y ∈ T_bot
    · simp only [hyb, ↓reduceIte]
    · simp only [hyb, ↓reduceIte]
      by_cases hlo : F y ≤ a_ext
      · simp only [hχh_zero_lo _ hlo, zero_mul]
      · push Not at hlo
        set z_h := Φ (τ_loc y) y
        have hzh_W : z_h ∈ W_loc := hy.2.2
        have hzh_Uhalf : z_h ∈ U_half := (hWloc_sub hzh_W).2
        have hzh_F : F z_h = c_loc := (hτloc_hit y hy.2.1).1
        have hzh_src : z_h ∈ φ.source := hzh_Uhalf.1
        have hzh_cb : φ z_h ∈ Metric.closedBall (0 : Euc5) (r_m / 2) := Metric.ball_subset_closedBall hzh_Uhalf.2
        have hzh_diff : morseV2 (φ z_h) - morseU2 (φ z_h) = -η := by
          have h1 := hφ_F (φ z_h) (Metric.closedBall_subset_closedBall (by linarith) hzh_cb)
          rw [φ.left_inv hzh_src, hzh_F, morseQuad2_eq_sub] at h1; dsimp [c_loc] at h1; linarith
        have hP_gt : ε_P < morseP2 (φ z_h) := by
          by_contra hle; push Not at hle
          have hzh_C : z_h ∈ C_ε := ⟨φ z_h, ⟨hzh_cb, hzh_diff, hle⟩, φ.left_inv hzh_src⟩
          have ht_in : -τ_loc y ∈ Set.Icc (τ_a z_h) 0 := by
            have hy_eq : Φ (-τ_loc y) z_h = y := by dsimp [z_h]; rw [hΦadd, neg_add_cancel, hΦ0]
            constructor
            · by_contra hlt; push Not at hlt
              have h1 : F (Φ (-τ_loc y) z_h) ≤ F (Φ (τ_a z_h) z_h) := hmono z_h hlt.le
              rw [hy_eq, (hτa_hit z_h (hWloc_sub hzh_W).1.1.2).1] at h1; linarith
            · by_contra hgt; push Not at hgt
              have h1 : F (Φ 0 z_h) ≤ F (Φ (-τ_loc y) z_h) := hmono z_h hgt.le
              rw [hy_eq, hΦ0, hzh_F] at h1; linarith [show F y < c_loc from hy.1]
          exact hyb ⟨(-τ_loc y, z_h), ⟨hzh_C, ht_in⟩, by dsimp only [Function.uncurry, z_h]; rw [hΦadd, neg_add_cancel, hΦ0]⟩
        have hρin_0 : ρ_in z_h = 0 := by
          dsimp only [ρ_in]; simp only [hzh_src, ↓reduceIte]
          exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        have hy_not_top : y ∉ T_top := by
          rintro ⟨z, hz, rfl⟩
          have hFy_eq : F (φ.symm z) = F q + (morseV2 z - morseU2 z) := by
            rw [hφ_F z (Metric.closedBall_subset_closedBall (by linarith) hz.1), morseQuad2_eq_sub]
          have habs : |morseV2 z - morseU2 z + η| ≤ δ_h := by
            rw [abs_le]; exact ⟨by linarith [hz.2.1], by linarith [show F (φ.symm z) < c_loc from hy.1]⟩
          have hov := hoverlap z hz.1 habs (by linarith [hz.2.2.2])
          have : morseP2 (φ z_h) = morseP2 z := hov.2.2.2.1
          linarith [hz.2.2.2]
        simp only [hy_not_top, ↓reduceIte, hρin_0, mul_zero]
  have hρ_ev_top : ∀ x ∈ T, c_loc ≤ F x →
      ρ =ᶠ[𝓝 x] fun y => χ_h (F y) * ρ_in y := by
    intro x hx hFx
    have hx_top : x ∈ T_top := by
      rcases hx with hbot | htop
      · have hG := hTbot_Gloc x hbot
        have hF_le : F x ≤ c_loc := (hTbot_F x hbot).2
        have hF_eq : F x = c_loc := le_antisymm hF_le hFx
        have hτ0 : τ_loc x = 0 := (hτloc_uniq x hG.1 0 (by rw [hΦ0, hF_eq])).symm
        have hx_C : x ∈ C_ε := by simpa [hτ0, hΦ0] using hG.2
        rcases hx_C with ⟨z, hz, rfl⟩
        exact ⟨z, ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.1], hz.2.2⟩, rfl⟩
      · exact htop
    rcases hx_top with ⟨z₀, hz₀, rfl⟩
    have hz₀_ball : z₀ ∈ Metric.ball (0 : Euc5) (r_m / 2) := by
      rcases hTtop_ball ⟨z₀, hz₀, rfl⟩ with ⟨z', hz', hEq⟩
      have hEqz := φ.symm.injOn (hcb_rm (Metric.closedBall_subset_closedBall (by linarith) hz₀.1))
        (hcb_rm (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz'))) hEq.symm
      rwa [hEqz]
    let U_C : Set M := φ.source ∩ φ ⁻¹' {z ∈ Metric.ball (0 : Euc5) (r_m / 2) |
      -η - δ_h < morseV2 z - morseU2 z ∧ morseP2 z < 2 * ε_P}
    have hUC_open : IsOpen U_C :=
      φ.continuousOn.isOpen_inter_preimage φ.open_source
        (Metric.isOpen_ball.inter ((isOpen_lt continuous_const (contDiff_morseV2.continuous.sub contDiff_morseU2.continuous)).inter
          (isOpen_lt contDiff_morseP2.continuous continuous_const)))
    have hx_UC : φ.symm z₀ ∈ U_C := by
      have hzt := hcb_rm (Metric.closedBall_subset_closedBall (by linarith) hz₀.1)
      refine ⟨φ.map_target hzt, ?_⟩
      rw [Set.mem_preimage, φ.right_inv hzt]
      have hFz0 : F (φ.symm z₀) = F q + (morseV2 z₀ - morseU2 z₀) := by
        rw [hφ_F z₀ (Metric.closedBall_subset_closedBall (by linarith) hz₀.1), morseQuad2_eq_sub]
      exact ⟨hz₀_ball, by linarith, by linarith [hz₀.2.2.2]⟩
    filter_upwards [hUC_open.mem_nhds hx_UC] with y hy
    dsimp only [ρ, ρ_raw]
    by_cases hhi : F q + 2 * η ≤ F y
    · simp only [hχh_zero_hi _ hhi, zero_mul]
    · push Not at hhi
      have hy_cb : φ y ∈ Metric.closedBall (0 : Euc5) (r_m / 2) := Metric.ball_subset_closedBall hy.2.1
      have hFy_eq : F y = F q + (morseV2 (φ y) - morseU2 (φ y)) := by
        have := hφ_F (φ y) (Metric.closedBall_subset_closedBall (by linarith) hy_cb)
        rwa [φ.left_inv hy.1, morseQuad2_eq_sub] at this
      by_cases hP_le : morseP2 (φ y) ≤ ε_P
      · by_cases hyb : y ∈ T_bot
        · simp only [hyb, ↓reduceIte]
          have hFy_le : F y ≤ c_loc := (hTbot_F y hyb).2
          have habs : |morseV2 (φ y) - morseU2 (φ y) + η| ≤ δ_h := by
            rw [abs_le]; exact ⟨by linarith [hy.2.2.1], by linarith⟩
          have hov := hoverlap (φ y) hy_cb habs (by linarith [hy.2.2.2])
          rw [φ.left_inv hy.1] at hov
          have hρeq : ρ_in (Φ (τ_loc y) y) = ρ_in y := by
            dsimp only [ρ_in]; simp only [hov.2.2.1, hy.1, ↓reduceIte, hov.2.2.2.1]
          rw [hρeq]
        · have hy_top : y ∈ T_top :=
            ⟨φ y, ⟨hy_cb, hy.2.2.1.le, by linarith, hP_le⟩, φ.left_inv hy.1⟩
          simp only [hyb, hy_top, ↓reduceIte]
      · push Not at hP_le
        have hρin_0 : ρ_in y = 0 := by
          dsimp only [ρ_in]; simp only [hy.1, ↓reduceIte]
          exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        have hy_not_top : y ∉ T_top := by
          rintro ⟨z, hz, hEq⟩
          have hz_eq : φ y = z := by
            rw [← hEq, φ.right_inv (hcb_rm (Metric.closedBall_subset_closedBall (by linarith) hz.1))]
          linarith [hz_eq ▸ hz.2.2.2]
        have hy_not_bot : y ∉ T_bot := by
          intro hyb
          have hFy_le : F y ≤ c_loc := (hTbot_F y hyb).2
          have habs : |morseV2 (φ y) - morseU2 (φ y) + η| ≤ δ_h := by
            rw [abs_le]; exact ⟨by linarith [hy.2.2.1], by linarith⟩
          have hov := hoverlap (φ y) hy_cb habs (by linarith [hy.2.2.2])
          rw [φ.left_inv hy.1] at hov
          rcases (hTbot_Gloc y hyb).2 with ⟨z, hz, hEq⟩
          have hz_eq : φ (Φ (τ_loc y) y) = z := by
            rw [← hEq, φ.right_inv (hcb_rm (Metric.closedBall_subset_closedBall (by linarith) hz.1))]
          dsimp only at hov; rw [hz_eq] at hov; linarith [hz.2.2]
        simp only [hy_not_bot, hy_not_top, ↓reduceIte, hρin_0, mul_zero]
  -- Smoothness of `ρ`:
  have hρ_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ ρ := by
    intro x
    by_cases hxT : x ∈ T
    · by_cases hFx : F x < c_loc
      · refine ContMDiffAt.congr_of_eventuallyEq ?_ (hρ_ev_bot x hxT hFx)
        have hx_bot : x ∈ T_bot := by
          rcases hxT with hbot | htop
          · exact hbot
          · rcases htop with ⟨z, hz, rfl⟩
            have hFz : F (φ.symm z) = F q + (morseV2 z - morseU2 z) := by
              rw [hφ_F z (Metric.closedBall_subset_closedBall (by linarith) hz.1), morseQuad2_eq_sub]
            have habs : |morseV2 z - morseU2 z + η| ≤ δ_h := by
              rw [abs_le]; exact ⟨by linarith [hz.2.1], by linarith⟩
            have hov := hoverlap z hz.1 habs (by linarith [hz.2.2.2])
            have hhit_C : Φ (τ_loc (φ.symm z)) (φ.symm z) ∈ C_ε :=
              ⟨φ (Φ (τ_loc (φ.symm z)) (φ.symm z)),
               ⟨hov.2.2.2.2.1, hov.2.2.2.2.2, by rw [hov.2.2.2.1]; exact hz.2.2.2⟩,
               φ.left_inv hov.2.2.1⟩
            have ht_in : -τ_loc (φ.symm z) ∈ Set.Icc (τ_a (Φ (τ_loc (φ.symm z)) (φ.symm z))) 0 := by
              set y_h := Φ (τ_loc (φ.symm z)) (φ.symm z)
              have hy_eq : Φ (-τ_loc (φ.symm z)) y_h = φ.symm z := by dsimp [y_h]; rw [hΦadd, neg_add_cancel, hΦ0]
              constructor
              · by_contra hlt; push Not at hlt
                have h1 : F (Φ (-τ_loc (φ.symm z)) y_h) ≤ F (Φ (τ_a y_h) y_h) := hmono y_h hlt.le
                rw [hy_eq, (hτa_hit y_h (hWloc_sub hov.2.1).1.1.2).1] at h1
                linarith [hFz, hz.2.1, ha_ext, ha_lo, hδh_lt]
              · by_contra hgt; push Not at hgt
                have h1 : F (Φ 0 y_h) ≤ F (Φ (-τ_loc (φ.symm z)) y_h) := hmono y_h hgt.le
                rw [hy_eq, hΦ0, (hτloc_hit _ hov.1).1] at h1; linarith
            exact ⟨(-τ_loc (φ.symm z), Φ (τ_loc (φ.symm z)) (φ.symm z)), ⟨hhit_C, ht_in⟩,
              by dsimp only [Function.uncurry]; rw [hΦadd, neg_add_cancel, hΦ0]⟩
        have hx_G := hTbot_Gloc x hx_bot
        have hhit_src : Φ (τ_loc x) x ∈ φ.source := (hWloc_sub (hCε_W hx_G.2)).2.1
        have hmap_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (fun y => Φ (τ_loc y) y) x :=
          ContMDiffAt.comp x (g := Function.uncurry Φ) (f := fun y => (τ_loc y, y))
            (hΦsm (τ_loc x, x)) ((hτloc_sm.contMDiffAt (hGloc_open.mem_nhds hx_G.1)).prodMk contMDiffAt_id)
        exact ((hχh_cd.contMDiff.comp hF) x).mul
          (ContMDiffAt.comp x (g := ρ_in) (f := fun y => Φ (τ_loc y) y)
            (hρin_sm.contMDiffAt (φ.open_source.mem_nhds hhit_src)) hmap_at)
      · push Not at hFx
        refine ContMDiffAt.congr_of_eventuallyEq ?_ (hρ_ev_top x hxT hFx)
        have hx_top : x ∈ T_top := by
          rcases hxT with hbot | htop
          · have hG := hTbot_Gloc x hbot
            have hF_eq : F x = c_loc := le_antisymm (hTbot_F x hbot).2 hFx
            have hτ0 : τ_loc x = 0 := (hτloc_uniq x hG.1 0 (by rw [hΦ0, hF_eq])).symm
            rcases (show x ∈ C_ε by simpa [hτ0, hΦ0] using hG.2) with ⟨z, hz, rfl⟩
            exact ⟨z, ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.1], hz.2.2⟩, rfl⟩
          · exact htop
        have hx_src : x ∈ φ.source := by
          rcases hTtop_ball hx_top with ⟨z, hz, rfl⟩
          exact φ.map_target (hcb_rm (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz)))
        exact ((hχh_cd.contMDiff.comp hF) x).mul (hρin_sm.contMDiffAt (φ.open_source.mem_nhds hx_src))
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hT_cpt.isClosed.isOpen_compl.mem_nhds hxT] with y hy
      have hnb : y ∉ T_bot := fun h => hy (Or.inl h)
      have hnt : y ∉ T_top := fun h => hy (Or.inr h)
      simp [ρ, ρ_raw, hnb, hnt]
  -- Assemble all conclusions:
  refine ⟨T, ρ, hT_cpt, Or.inr hq_Ttop,
    Set.union_subset (hTbot_Ω.trans Set.subset_union_left) (hTtop_ball.trans Set.subset_union_right),
    fun w hw => hw.elim (fun hb => ⟨(hTbot_F w hb).1, by linarith [(hTbot_F w hb).2]⟩) (hTtop_F w),
    hT_crit, hρ_sm, ?_, ?_, ?_, ?_⟩
  · intro w
    have h1 := hχh_Icc (F w)
    have h2 : ρ_raw w ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [ρ_raw]; split_ifs
      · exact hρin_Icc _
      · exact hρin_Icc _
      · exact ⟨le_rfl, zero_le_one⟩
    exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
  · intro w hw
    have hnb : w ∉ T_bot := fun h => hw (Or.inl h)
    have hnt : w ∉ T_top := fun h => hw (Or.inr h)
    simp [ρ, ρ_raw, hnb, hnt]
  · -- `ρ =ᶠ[𝓝 q] 1`:
    have hev_top := hρ_ev_top q (Or.inr hq_Ttop) (by dsimp [c_loc]; linarith)
    have hF_near : ∀ᶠ y in 𝓝 q, F y ∈ Set.Ioo a (F q + η) :=
      hF.continuous.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    have hP_near : ∀ᶠ y in 𝓝 q, y ∈ φ.source ∧ morseP2 (φ y) < ε_P / 2 := by
      let U_q := φ.source ∩ φ ⁻¹' {z : Euc5 | morseP2 z < ε_P / 2}
      have hUq_open : IsOpen U_q :=
        φ.continuousOn.isOpen_inter_preimage φ.open_source (isOpen_lt contDiff_morseP2.continuous continuous_const)
      have hq_Uq : q ∈ U_q := ⟨hq_src, by change morseP2 (φ q) < ε_P / 2; rw [hq_0]; simp [morseP2, morseU2, morseV2]; positivity⟩
      exact hUq_open.mem_nhds hq_Uq
    filter_upwards [hev_top, hF_near, hP_near] with y hy1 hyF hyP
    rw [hy1, hχh_one (F y) ⟨hyF.1.le, hyF.2.le⟩, one_mul]
    dsimp only [ρ_in]; simp only [hyP.1, ↓reduceIte]
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith [hyP.2]))
  · -- `X.lieDeriv ρ w = 0` on `w ∈ T` with `F w ∈ Ioo a (F q + η)`:
    intro w hw hFw
    have hχ_ev : (fun y => χ_h (F y)) =ᶠ[𝓝 w] fun _ => (1 : ℝ) := by
      filter_upwards [hF.continuous.continuousAt.eventually (Ioo_mem_nhds hFw.1 hFw.2)] with y hy
      exact hχh_one (F y) ⟨hy.1.le, hy.2.le⟩
    by_cases hFw_lt : F w < c_loc
    · have hw_bot : w ∈ T_bot := by
        rcases hw with hb | ht
        · exact hb
        · rcases ht with ⟨z, hz, rfl⟩
          have hFz : F (φ.symm z) = F q + (morseV2 z - morseU2 z) := by
            rw [hφ_F z (Metric.closedBall_subset_closedBall (by linarith) hz.1), morseQuad2_eq_sub]
          have habs : |morseV2 z - morseU2 z + η| ≤ δ_h := by
            rw [abs_le]; exact ⟨by linarith [hz.2.1], by linarith⟩
          have hov := hoverlap z hz.1 habs (by linarith [hz.2.2.2])
          have hhit_C : Φ (τ_loc (φ.symm z)) (φ.symm z) ∈ C_ε :=
            ⟨φ (Φ (τ_loc (φ.symm z)) (φ.symm z)),
             ⟨hov.2.2.2.2.1, hov.2.2.2.2.2, by rw [hov.2.2.2.1]; exact hz.2.2.2⟩,
             φ.left_inv hov.2.2.1⟩
          have ht_in : -τ_loc (φ.symm z) ∈ Set.Icc (τ_a (Φ (τ_loc (φ.symm z)) (φ.symm z))) 0 := by
            set y_h := Φ (τ_loc (φ.symm z)) (φ.symm z)
            have hy_eq : Φ (-τ_loc (φ.symm z)) y_h = φ.symm z := by dsimp [y_h]; rw [hΦadd, neg_add_cancel, hΦ0]
            constructor
            · by_contra hlt; push Not at hlt
              have h1 : F (Φ (-τ_loc (φ.symm z)) y_h) ≤ F (Φ (τ_a y_h) y_h) := hmono y_h hlt.le
              rw [hy_eq, (hτa_hit y_h (hWloc_sub hov.2.1).1.1.2).1] at h1
              linarith [hFz, hz.2.1, ha_ext, ha_lo, hδh_lt]
            · by_contra hgt; push Not at hgt
              have h1 : F (Φ 0 y_h) ≤ F (Φ (-τ_loc (φ.symm z)) y_h) := hmono y_h hgt.le
              rw [hy_eq, hΦ0, (hτloc_hit _ hov.1).1] at h1; linarith
          exact ⟨(-τ_loc (φ.symm z), Φ (τ_loc (φ.symm z)) (φ.symm z)), ⟨hhit_C, ht_in⟩,
            by dsimp only [Function.uncurry]; rw [hΦadd, neg_add_cancel, hΦ0]⟩
      have hev_ρ : ρ =ᶠ[𝓝 w] fun y => ρ_in (Φ (τ_loc y) y) := by
        filter_upwards [hρ_ev_bot w hw hFw_lt, hχ_ev] with y hy1 hy2
        rw [hy1, hy2, one_mul]
      have hw_Ω : w ∈ Ω := hTbot_Ω hw_bot
      have hw_G : w ∈ G_loc := (hTbot_Gloc w hw_bot).1
      -- `X.toFun w = Y.toFun w`, and `ρ (Φ t w)` is constant near `t = 0`:
      have hlie_Y : X.lieDeriv ρ w = Y.lieDeriv ρ w := by
        unfold SmoothVectorField.lieDeriv; rw [hΩ_eq w hw_Ω]
      rw [hlie_Y]
      have hd_flow := (hΦcurve w).hasDerivAt_comp isOpen_univ hρ_sm (Set.mem_univ (0 : ℝ))
      rw [hΦ0] at hd_flow
      have hev_t : (fun t => ρ (Φ t w)) =ᶠ[𝓝 (0 : ℝ)] fun _ => ρ_in (Φ (τ_loc w) w) := by
        have hcont0 : ContinuousAt (fun t => Φ t w) 0 :=
          (hΦsm.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
        have hev_ρ' : ∀ᶠ y in 𝓝 (Φ 0 w), ρ y = ρ_in (Φ (τ_loc y) y) := by rw [hΦ0]; exact hev_ρ
        filter_upwards [hcont0.eventually hev_ρ'] with t ht
        rw [ht]
        have hsh := hτloc_shift w hw_G t
        rw [hsh.2, hΦadd, sub_add_cancel]
      have hd_zero : HasDerivAt (fun t => ρ (Φ t w)) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (ρ_in (Φ (τ_loc w) w))).congr_of_eventuallyEq hev_t
      exact hd_flow.unique hd_zero
    · push Not at hFw_lt
      have hev_ρ : ρ =ᶠ[𝓝 w] ρ_in := by
        filter_upwards [hρ_ev_top w hw hFw_lt, hχ_ev] with y hy1 hy2
        rw [hy1, hy2, one_mul]
      have hw_top : w ∈ T_top := by
        rcases hw with hbot | htop
        · have hG := hTbot_Gloc w hbot
          have hF_eq : F w = c_loc := le_antisymm (hTbot_F w hbot).2 hFw_lt
          have hτ0 : τ_loc w = 0 := (hτloc_uniq w hG.1 0 (by rw [hΦ0, hF_eq])).symm
          rcases (show w ∈ C_ε by simpa [hτ0, hΦ0] using hG.2) with ⟨z, hz, rfl⟩
          exact ⟨z, ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.1], hz.2.2⟩, rfl⟩
        · exact htop
      rcases hTtop_ball hw_top with ⟨z, hz, rfl⟩
      have hcb_z : z ∈ Metric.closedBall (0 : Euc5) r_m :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz)
      have hchart := X.lieDeriv_chart hρ_sm hφ_ma (hcb_rm hcb_z)
      rw [hchart, hφ_X z hcb_z]
      have hev_z : (ρ ∘ φ.symm) =ᶠ[𝓝 z] fun u => Real.smoothTransition ((ε_P - morseP2 u) / (ε_P / 2)) := by
        have hcont : ContinuousAt φ.symm z := φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds (hcb_rm hcb_z))
        filter_upwards [hcont.eventually hev_ρ, φ.open_target.mem_nhds (hcb_rm hcb_z)] with u hu1 hu2
        change ρ (φ.symm u) = _
        rw [hu1]; dsimp only [ρ_in]; simp only [φ.map_target hu2, ↓reduceIte, φ.right_inv hu2]
      rw [hev_z.fderiv_eq]
      have hd_st : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition ((ε_P - morseP2 z) / (ε_P / 2))) ((ε_P - morseP2 z) / (ε_P / 2)) :=
        ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by decide) _).hasDerivAt
      have hd_P : HasFDerivAt morseP2 (fderiv ℝ morseP2 z) z :=
        (contDiff_morseP2.differentiable (by simp) z).hasFDerivAt
      have hd_in : HasFDerivAt (fun u => (ε_P - morseP2 u) / (ε_P / 2))
          ((-(ε_P / 2)⁻¹) • fderiv ℝ morseP2 z) z := by
        have h1 : HasFDerivAt (fun u => (ε_P / 2)⁻¹ * (ε_P - morseP2 u))
            ((ε_P / 2)⁻¹ • (0 - fderiv ℝ morseP2 z)) z :=
          ((hasFDerivAt_const ε_P z).sub hd_P).const_mul (ε_P / 2)⁻¹
        refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by ring)).congr_fderiv ?_
        ext v; simp
      have hcomp := hd_st.comp_hasFDerivAt z hd_in
      rw [show (fun u => Real.smoothTransition ((ε_P - morseP2 u) / (ε_P / 2))) =
          Real.smoothTransition ∘ (fun u => (ε_P - morseP2 u) / (ε_P / 2)) from rfl, hcomp.fderiv]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, fderiv_morseP2_morseGrad2, mul_zero]

end InvariantTubeBump

/-! ## Part 2 — Simultaneous Locally Finite Height Shift (Preserving `X` Identically!) -/

section SimultaneousHeightShift

/-- **Simultaneous Locally Finite Height Shift (`w2_swarm_simultaneous_height_shift_5d`)**:
Given a pairwise-disjoint locally finite family of compact trajectory-invariant tubes `(T i, ρ i)`
around critical points `p i` with target heights `c i ∈ Ioo (a i) (b i)`, shifts EVERY `p i`
simultaneously to exact height `c i` while keeping the vector field `X` **IDENTICALLY UNCHANGED**
(hence preserving bounded spread automatically)! -/
theorem w2_swarm_simultaneous_height_shift_5d
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ f)
    (hMorse : IsMorse 5 f)
    (X : SmoothVectorField 5 M)
    (hXnn : ∀ w, 0 ≤ X.lieDeriv f w)
    (hXpos : ∀ w, 0 < X.lieDeriv f w ↔ ¬ IsCriticalPt 5 f w)
    (p : ι → M) (hp : ∀ i, IsCriticalPt 5 f (p i))
    (a b c : ι → ℝ) (hfp : ∀ i, f (p i) ∈ Set.Ioo (a i) (b i))
    (hc : ∀ i, c i ∈ Set.Ioo (a i) (b i))
    (T : ι → Set M) (hT : ∀ i, IsCompact (T i)) (hpT : ∀ i, p i ∈ T i)
    (hT_pw : Pairwise (Disjoint on T)) (hT_lf : LocallyFinite T)
    (hcritT : ∀ i, ∀ w ∈ T i, IsCriticalPt 5 f w → w = p i)
    (ρ : ι → M → ℝ) (hρ : ∀ i, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (ρ i))
    (hρmem : ∀ i w, ρ i w ∈ Set.Icc (0 : ℝ) 1)
    (hρvan : ∀ i, ∀ w ∉ T i, ρ i w = 0)
    (hρone : ∀ i, ρ i =ᶠ[𝓝 (p i)] fun _ => 1)
    (hρinv : ∀ i, ∀ w ∈ T i, f w ∈ Set.Ioo (a i) (b i) → X.lieDeriv (ρ i) w = 0) :
    ∃ g : M → ℝ,
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g ∧ IsMorse 5 g ∧
      (∀ w, (∀ i, w ∉ T i) → g w = f w) ∧
      (∀ i, g (p i) = c i) ∧
      (∀ i, g =ᶠ[𝓝 (p i)] fun w => f w + (c i - f (p i))) ∧
      (∀ w, IsCriticalPt 5 g w ↔ IsCriticalPt 5 f w) ∧
      (∀ w, IsCriticalPt 5 f w → (∀ i, w ≠ p i) → g =ᶠ[𝓝 w] f) ∧
      (∀ w, 0 ≤ X.lieDeriv g w) ∧
      (∀ w, 0 < X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) ∧
      (∀ w, (∀ i, w ∈ T i → f w ∉ Set.Ioo (a i) (b i)) → g w = f w) := by
  classical
  have hsingle := fun i : ι => w2_raw_trade_shift_height_5d hf hMorse X hXnn hXpos
    (p i) (hp i) (hfp i) (hc i) (hT i) (hpT i) (hcritT i) (ρ i) (hρ i)
    (hρmem i) (hρvan i) (hρone i) (hρinv i)
  choose gi hgi_sm hgi_morse hgi_out hgi_p hgi_evp hgi_crit hgi_evother hgi_nn hgi_pos hgi_outIoo using hsingle
  have hT_union_cl : IsClosed (⋃ i, T i) := hT_lf.isClosed_iUnion fun i => (hT i).isClosed
  have hT_other_cl : ∀ i : ι, IsClosed (⋃ (j : {j : ι // j ≠ i}), T j.1) := fun i =>
    (hT_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hT j.1).isClosed
  let g : M → ℝ := fun w => if hw : ∃ i, w ∈ T i then gi hw.choose w else f w
  have hg_out : ∀ w, (∀ i, w ∉ T i) → g w = f w := fun w hw => by
    have hne : ¬ ∃ i, w ∈ T i := by push Not; exact hw
    simp [g, hne]
  have hg_on_Ti : ∀ i, ∀ w, (∀ j, j ≠ i → w ∉ T j) → g w = gi i w := fun i w hnot => by
    by_cases hw : w ∈ T i
    · have hex : ∃ j, w ∈ T j := ⟨i, hw⟩
      dsimp only [g]; simp only [hex, ↓reduceDIte]
      have heq : hex.choose = i := by by_contra hne; exact hnot hex.choose hne hex.choose_spec
      subst heq; rfl
    · have hall : ∀ j, w ∉ T j := fun j => by
        by_cases hji : j = i
        · rwa [hji]
        · exact hnot j hji
      rw [hg_out w hall, hgi_out i w hw]
  have hg_ev_out : ∀ w, (∀ i, w ∉ T i) → g =ᶠ[𝓝 w] f := fun w hw =>
    Filter.eventually_of_mem (hT_union_cl.isOpen_compl.mem_nhds (by simpa using hw)) fun z hz =>
      hg_out z (by simpa using hz)
  have hg_ev_Ti : ∀ i, ∀ w ∈ T i, g =ᶠ[𝓝 w] gi i := fun i w hw => by
    have hnot : w ∉ ⋃ (j : {j : ι // j ≠ i}), T j.1 := by
      simp only [Set.mem_iUnion, not_exists]
      rintro ⟨j, hji⟩ hjw; exact Set.disjoint_left.mp (hT_pw hji) hjw hw
    exact Filter.eventually_of_mem ((hT_other_cl i).isOpen_compl.mem_nhds hnot) fun z hz =>
      hg_on_Ti i z fun j hji hjz => hz (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hjz⟩)
  have hg_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g := fun w => by
    by_cases hex : ∃ i, w ∈ T i
    · rcases hex with ⟨i, hwi⟩; exact (hgi_sm i w).congr_of_eventuallyEq (hg_ev_Ti i w hwi)
    · push Not at hex; exact (hf w).congr_of_eventuallyEq (hg_ev_out w hex)
  have hg_crit : ∀ w, IsCriticalPt 5 g w ↔ IsCriticalPt 5 f w := fun w => by
    by_cases hex : ∃ i, w ∈ T i
    · rcases hex with ⟨i, hwi⟩
      rw [isCriticalPt_congr_of_eventuallyEq (hg_ev_Ti i w hwi)]; exact hgi_crit i w
    · push Not at hex
      rw [isCriticalPt_congr_of_eventuallyEq (hg_ev_out w hex)]
  refine ⟨g, hg_sm, ?_, hg_out, ?_, ?_, hg_crit, ?_, ?_, ?_, ?_⟩
  · intro w _ hwc
    by_cases hex : ∃ i, w ∈ T i
    · rcases hex with ⟨i, hwi⟩
      have hev := hg_ev_Ti i w hwi
      exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
        (hgi_morse i w (Set.mem_univ w) ((isCriticalPt_congr_of_eventuallyEq hev).mp hwc))
    · push Not at hex
      have hev := hg_ev_out w hex
      exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
        (hMorse w (Set.mem_univ w) ((isCriticalPt_congr_of_eventuallyEq hev).mp hwc))
  · intro i
    rw [(hg_ev_Ti i (p i) (hpT i)).eq_of_nhds]; exact hgi_p i
  · intro i
    exact (hg_ev_Ti i (p i) (hpT i)).trans (hgi_evp i)
  · intro w hwc hne
    have hnot : ∀ i, w ∉ T i := fun i hwi => hne i (hcritT i w hwi hwc)
    exact hg_ev_out w hnot
  · intro w
    by_cases hex : ∃ i, w ∈ T i
    · rcases hex with ⟨i, hwi⟩
      unfold SmoothVectorField.lieDeriv
      rw [mfderivReal_congr_of_eventuallyEq (hg_ev_Ti i w hwi)]; exact hgi_nn i w
    · push Not at hex
      unfold SmoothVectorField.lieDeriv
      rw [mfderivReal_congr_of_eventuallyEq (hg_ev_out w hex)]; exact hXnn w
  · intro w
    by_cases hex : ∃ i, w ∈ T i
    · rcases hex with ⟨i, hwi⟩
      have hev := hg_ev_Ti i w hwi
      unfold SmoothVectorField.lieDeriv
      rw [mfderivReal_congr_of_eventuallyEq hev, isCriticalPt_congr_of_eventuallyEq hev]
      exact hgi_pos i w
    · push Not at hex
      have hev := hg_ev_out w hex
      unfold SmoothVectorField.lieDeriv
      rw [mfderivReal_congr_of_eventuallyEq hev, isCriticalPt_congr_of_eventuallyEq hev]
      exact hXpos w
  · intro w hnot
    by_cases hex : ∃ i, w ∈ T i
    · rcases hex with ⟨i, hwi⟩
      rw [(hg_ev_Ti i w hwi).eq_of_nhds, hgi_outIoo i w (hnot i hwi)]
    · push Not at hex; exact hg_out w hex

end SimultaneousHeightShift

#print axioms w2_swarm_exists_invariant_tube_bump_5d
#print axioms w2_swarm_simultaneous_height_shift_5d

end Poincare4DModern.Outer.Close6
