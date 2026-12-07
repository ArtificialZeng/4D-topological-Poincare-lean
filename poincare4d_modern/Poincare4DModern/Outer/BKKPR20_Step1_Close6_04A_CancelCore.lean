-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade04A_CancelCore.lean (sha256 4d3b0d902b523fb0788af7fc8c60d17ef662d1ede3893bdf5efcfa8d5d8640ba), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_02B_HeightShift5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2WallSafeCancelRotated5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeDiscCrossingArc5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeBirthMorseSphereTransits5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalFlow5D

/-!
# Step 1B Swarm Trade 04A — Core Building Blocks for Directed Lower-and-Cancel

Provides the four modular core theorems feeding `SwarmTrade04B_DirectedCancel`:
1. `w2_swarm_exists_invariant_tube_bump_idx1_5d`: exact index-1 twin of
   `w2_swarm_exists_invariant_tube_bump_5d` (using `P₁(z) = z₀² (z₁² + z₂² + z₃² + z₄²)`
   and the 2-point local attaching 0-sphere `{(±√η, 0, 0, 0, 0)}`), for simultaneously lowering
   all index-1 critical points into their private height boxes.
2. Topological & height-trapping utilities:
   - `w2_swarm_locallyFinite_of_radial_bound`: radial local finiteness from finite anchor sublevels.
   - `w2_swarm_disjoint_open_nhds_of_compact_lf`: 1/3-ball metric thickening turning any locally
     finite pairwise-disjoint compact family into pairwise-disjoint open neighborhoods inside
     prescribed open domains.
   - `w2_swarm_compact_tube_height_bounds`: proves `a_lo ≤ g w ≤ b_hi` on any compact edit support
     `T` with at most one critical point (handles `F₁`, `F₂`, AND `F_canc`!).
3. `w2_swarm_transversality_idx12_5d`: exact crossing-arc transversality proof (`htrans` for
   `k = 1`, `v_p = insertCoord 0 (v_p4, 0)`, `v_q = e₁`) via exact `morseFlow1`/`morseFlow2`
   conjugation and the `Δt = 0` argument (no `ContinuousAt τ 0` hypothesis required!).
4. `w2_swarm_single_pair_cancel_5d`: cancels a single already-lowered adjacent pair `(p, q)` inside
   its private open box `W₀` via `w2_raw_adjacent_pair_sphere_transits_5d` +
   `w2_swarm_transversality_idx12_5d` + `w2_exists_local_milnor_cancellation_rotated_preserving_field_5d`,
   and certifies `a < F_new x < b` on `K_supp`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer.Close6

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

private abbrev Euc4 := Poincare4DModern.DiffTop.Euc 4
private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Exact Index-1 & Index-2 Morse Flows in `Euc5` -/

section ExactMorseFlows

private def morseU1 (z : Euc5) : ℝ := z 0 ^ 2
private def morseV1 (z : Euc5) : ℝ := z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2
private def morseP1 (z : Euc5) : ℝ := morseU1 z * morseV1 z

private def morseU2c (z : Euc5) : ℝ := z 0 ^ 2 + z 1 ^ 2
private def morseV2c (z : Euc5) : ℝ := z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2

private lemma contDiff_morseU1 : ContDiff ℝ ∞ morseU1 :=
  ((EuclideanSpace.proj (0 : Fin 5) : Euc5 →L[ℝ] ℝ).contDiff).pow 2

private lemma contDiff_morseV1 : ContDiff ℝ ∞ morseV1 := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun z : Euc5 => z i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  exact ((((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)

private lemma contDiff_morseP1 : ContDiff ℝ ∞ morseP1 :=
  contDiff_morseU1.mul contDiff_morseV1

private lemma morseQuad1_eq_sub (z : Euc5) : morseQuad 1 5 z = morseV1 z - morseU1 z := by
  unfold morseQuad morseU1 morseV1
  simp only [Finset.sum_filter, Fin.sum_univ_five]
  norm_num; ring

private lemma norm_sq_eq_morseU1_add_V1 (z : Euc5) : ‖z‖ ^ 2 = morseU1 z + morseV1 z := by
  rw [norm_sq_euc5]; unfold morseU1 morseV1; ring

private lemma morseQuad2c_eq_sub (z : Euc5) : morseQuad 2 5 z = morseV2c z - morseU2c z := by
  unfold morseQuad morseU2c morseV2c
  simp only [Finset.sum_filter, Fin.sum_univ_five]
  norm_num; ring

private lemma norm_sq_eq_morseU2c_add_V2c (z : Euc5) : ‖z‖ ^ 2 = morseU2c z + morseV2c z := by
  rw [norm_sq_euc5]; unfold morseU2c morseV2c; ring

private lemma fderiv_morseP1_morseGrad2 (z : Euc5) :
    fderiv ℝ morseP1 z (morseGrad2 1 z) = 0 := by
  have hp : ∀ i : Fin 5, HasFDerivAt (fun w : Euc5 => w i) (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) z :=
    fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt
  have hsq : ∀ i : Fin 5, HasFDerivAt (fun w : Euc5 => w i ^ 2)
      ((2 * z i) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ)) z := fun i => by
    have h := (hp i).pow 2
    have hle : ((2 : ℕ) • z i ^ (2 - 1)) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) =
        (2 * z i) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) := by simp [nsmul_eq_mul, pow_one]
    rwa [hle] at h
  have hu : HasFDerivAt morseU1 ((2 * z 0) • (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ)) z := hsq 0
  have hv : HasFDerivAt morseV1
      ((((2 * z 1) • (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ) +
         (2 * z 2) • (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ)) +
        (2 * z 3) • (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ)) +
       (2 * z 4) • (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ)) z :=
    (((hsq 1).add (hsq 2)).add (hsq 3)).add (hsq 4)
  have hP : HasFDerivAt morseP1 _ z := hu.mul hv
  rw [hP.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, EuclideanSpace.proj, morseU1, morseV1, morseGrad2, morseGradVec]
  norm_num; ring

private def morseFlow1 (t : ℝ) (z : Euc5) : Euc5 :=
  mkEuc5 (z 0 * Real.exp (-2 * t)) (z 1 * Real.exp (2 * t))
    (z 2 * Real.exp (2 * t)) (z 3 * Real.exp (2 * t)) (z 4 * Real.exp (2 * t))

private def morseFlow2c (t : ℝ) (z : Euc5) : Euc5 :=
  mkEuc5 (z 0 * Real.exp (-2 * t)) (z 1 * Real.exp (-2 * t))
    (z 2 * Real.exp (2 * t)) (z 3 * Real.exp (2 * t)) (z 4 * Real.exp (2 * t))

private lemma morseFlow1_zero (z : Euc5) : morseFlow1 0 z = z := by
  apply euc5_ext <;> simp [morseFlow1]

private lemma morseFlow2c_zero (z : Euc5) : morseFlow2c 0 z = z := by
  apply euc5_ext <;> simp [morseFlow2c]

private lemma morseU1_morseFlow1 (t : ℝ) (z : Euc5) :
    morseU1 (morseFlow1 t z) = morseU1 z * Real.exp (-4 * t) := by
  simp only [morseU1, morseFlow1, mkEuc5_zero, mul_pow, ← Real.exp_nat_mul]
  have h4 : (2 : ℕ) * (-2 * t) = -4 * t := by ring
  rw [h4]

private lemma morseV1_morseFlow1 (t : ℝ) (z : Euc5) :
    morseV1 (morseFlow1 t z) = morseV1 z * Real.exp (4 * t) := by
  simp only [morseV1, morseFlow1, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four, mul_pow, ← Real.exp_nat_mul]
  have h4 : (2 : ℕ) * (2 * t) = 4 * t := by ring
  rw [h4]; ring

private lemma morseP1_morseFlow1 (t : ℝ) (z : Euc5) :
    morseP1 (morseFlow1 t z) = morseP1 z := by
  unfold morseP1
  rw [morseU1_morseFlow1, morseV1_morseFlow1]
  have hexp : Real.exp (-4 * t) * Real.exp (4 * t) = 1 := by rw [← Real.exp_add]; simp
  calc morseU1 z * Real.exp (-4 * t) * (morseV1 z * Real.exp (4 * t))
      = morseU1 z * morseV1 z * (Real.exp (-4 * t) * Real.exp (4 * t)) := by ring
    _ = morseU1 z * morseV1 z := by rw [hexp, mul_one]

private lemma morseU2c_morseFlow2c (t : ℝ) (z : Euc5) :
    morseU2c (morseFlow2c t z) = morseU2c z * Real.exp (-4 * t) := by
  simp only [morseU2c, morseFlow2c, mkEuc5_zero, mkEuc5_one, mul_pow, ← Real.exp_nat_mul]
  have h4 : (2 : ℕ) * (-2 * t) = -4 * t := by ring
  rw [h4]; ring

private lemma morseV2c_morseFlow2c (t : ℝ) (z : Euc5) :
    morseV2c (morseFlow2c t z) = morseV2c z * Real.exp (4 * t) := by
  simp only [morseV2c, morseFlow2c, mkEuc5_two, mkEuc5_three, mkEuc5_four, mul_pow, ← Real.exp_nat_mul]
  have h4 : (2 : ℕ) * (2 * t) = 4 * t := by ring
  rw [h4]; ring

private lemma hasDerivAt_morseFlow1 (t : ℝ) (z : Euc5) :
    HasDerivAt (fun s => morseFlow1 s z) (morseGrad2 1 (morseFlow1 t z)) t := by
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
  have hpi : HasDerivAt (fun s => ![z 0 * Real.exp (-2 * s), z 1 * Real.exp (2 * s),
      z 2 * Real.exp (2 * s), z 3 * Real.exp (2 * s), z 4 * Real.exp (2 * s)])
      ![-2 * (z 0 * Real.exp (-2 * t)), 2 * (z 1 * Real.exp (2 * t)),
        2 * (z 2 * Real.exp (2 * t)), 2 * (z 3 * Real.exp (2 * t)),
        2 * (z 4 * Real.exp (2 * t))] t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hneg (z 0)
    · exact hpos (z 1)
    · exact hpos (z 2)
    · exact hpos (z 3)
    · exact hpos (z 4)
  have hcomp : HasDerivAt (fun s => morseFlow1 s z)
      (toEuc ![-2 * (z 0 * Real.exp (-2 * t)), 2 * (z 1 * Real.exp (2 * t)),
        2 * (z 2 * Real.exp (2 * t)), 2 * (z 3 * Real.exp (2 * t)),
        2 * (z 4 * Real.exp (2 * t))]) t := toEuc.hasFDerivAt.comp_hasDerivAt t hpi
  have hveq : toEuc ![-2 * (z 0 * Real.exp (-2 * t)), 2 * (z 1 * Real.exp (2 * t)),
      2 * (z 2 * Real.exp (2 * t)), 2 * (z 3 * Real.exp (2 * t)),
      2 * (z 4 * Real.exp (2 * t))] = morseGrad2 1 (morseFlow1 t z) := by
    apply euc5_ext <;> simp [toEuc, morseGrad2, morseGradVec, morseFlow1]
  rwa [hveq] at hcomp

private lemma hasDerivAt_morseFlow2c (t : ℝ) (z : Euc5) :
    HasDerivAt (fun s => morseFlow2c s z) (morseGrad2 2 (morseFlow2c t z)) t := by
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
  have hcomp : HasDerivAt (fun s => morseFlow2c s z)
      (toEuc ![-2 * (z 0 * Real.exp (-2 * t)), -2 * (z 1 * Real.exp (-2 * t)),
        2 * (z 2 * Real.exp (2 * t)), 2 * (z 3 * Real.exp (2 * t)),
        2 * (z 4 * Real.exp (2 * t))]) t := toEuc.hasFDerivAt.comp_hasDerivAt t hpi
  have hveq : toEuc ![-2 * (z 0 * Real.exp (-2 * t)), -2 * (z 1 * Real.exp (-2 * t)),
      2 * (z 2 * Real.exp (2 * t)), 2 * (z 3 * Real.exp (2 * t)),
      2 * (z 4 * Real.exp (2 * t))] = morseGrad2 2 (morseFlow2c t z) := by
    apply euc5_ext <;> simp [toEuc, morseGrad2, morseGradVec, morseFlow2c]
  rwa [hveq] at hcomp

private lemma continuous_morseFlow1 (z : Euc5) : Continuous (fun s => morseFlow1 s z) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_morseFlow1 s z).continuousAt

private lemma continuous_morseFlow2c (z : Euc5) : Continuous (fun s => morseFlow2c s z) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_morseFlow2c s z).continuousAt

end ExactMorseFlows

/-! ## Part 1 — Index-1 Trajectory-Invariant Tube Bump (`w2_swarm_exists_invariant_tube_bump_idx1_5d`) -/

section InvariantTubeBumpIdx1

set_option maxHeartbeats 1200000 in
/-- **Exact Index-1 Trajectory-Invariant Tube Bump (`w2_swarm_exists_invariant_tube_bump_idx1_5d`)**:
Around any index-1 critical point `p` with exact `morseGrad2 1` chart `φ` on `closedBall 0 r_m`,
if both points of the local attaching 0-sphere `{φ.symm (±√η, 0, 0, 0, 0)}` flow backward under
a complete cutoff flow `(Y, Φ)` agreeing with `X` on a regular open corridor `Ω` down to `a_ext < a`,
constructs a compact tube `T ⊆ Ω ∪ φ.symm '' ball 0 (r_m / 2)` and a globally `C^∞` bump
`ρ : M → [0, 1]` equal to `1` near `p`, `0` outside `T`, and `X`-invariant on `T ∩ {a < F < F p + η}`! -/
theorem w2_swarm_exists_invariant_tube_bump_idx1_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x : M, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {p : M} (_hp : IsCriticalPt 5 F p)
    {φ : OpenPartialHomeomorph M Euc5}
    (hφ_ma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hp_src : p ∈ φ.source) (hp_0 : φ p = 0)
    {r_m : ℝ} (hrm_pos : 0 < r_m)
    (hcb_rm : Metric.closedBall (0 : Euc5) r_m ⊆ φ.target)
    (hφ_F : ∀ z ∈ Metric.closedBall (0 : Euc5) r_m, F (φ.symm z) = F p + morseQuad 1 5 z)
    (hφ_X : ∀ z ∈ Metric.closedBall (0 : Euc5) r_m, chartVec φ X.toFun z = morseGrad2 1 z)
    {a a_ext η : ℝ} (ha_ext : a_ext < a) (hη_pos : 0 < η)
    (hη_small : 4 * η < r_m ^ 2 / 4) (ha_lo : a < F p - 2 * η)
    {Y : SmoothVectorField 5 M} {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ))
    (hΦcurve : ∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (hmono : ∀ x, Monotone (fun t => F (Φ t x)))
    {Ω : Set M} (hΩ_open : IsOpen Ω)
    (hΩ_eq : ∀ x ∈ Ω, Y.toFun x = X.toFun x)
    (hΩ_pos : ∀ x ∈ Ω, 0 < X.lieDeriv F x)
    (hS_down : ∀ b : Bool, ∃ T < 0,
      F (Φ T (φ.symm (mkEuc5 (if b then Real.sqrt η else -Real.sqrt η) 0 0 0 0))) = a_ext ∧
      ∀ t ∈ Set.Icc T 0,
        Φ t (φ.symm (mkEuc5 (if b then Real.sqrt η else -Real.sqrt η) 0 0 0 0)) ∈ Ω) :
    ∃ (T : Set M) (ρ : M → ℝ),
      IsCompact T ∧ p ∈ T ∧
      T ⊆ Ω ∪ φ.symm '' Metric.ball (0 : Euc5) (r_m / 2) ∧
      T ⊆ {w : M | a_ext ≤ F w ∧ F w ≤ F p + 2 * η} ∧
      (∀ w ∈ T, IsCriticalPt 5 F w → w = p) ∧
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∉ T, ρ w = 0) ∧
      (ρ =ᶠ[𝓝 p] fun _ => 1) ∧
      (∀ w ∈ T, F w ∈ Set.Ioo a (F p + η) → X.lieDeriv ρ w = 0) := by
  classical
  have hφ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source :=
    contMDiffOn_of_mem_maximalAtlas hφ_ma
  have hY_lie_Ω : ∀ x ∈ Ω, Y.lieDeriv F x = X.lieDeriv F x := fun x hx => by
    unfold SmoothVectorField.lieDeriv; rw [hΩ_eq x hx]
  let c_loc : ℝ := F p - η
  obtain ⟨hGloc_open, τ_loc, hτloc_sm, hτloc_hit, hτloc_uniq, hτloc_shift⟩ :=
    w2_swarm_regular_hit_time_smooth_5d Y Φ hΦ0 hΦadd hΦsm hΦcurve F hF hmono c_loc
  obtain ⟨hGa_open, τ_a, hτa_sm, hτa_hit, hτa_uniq, _⟩ :=
    w2_swarm_regular_hit_time_smooth_5d Y Φ hΦ0 hΦadd hΦsm hΦcurve F hF hmono a_ext
  let G_loc : Set M := {x : M | ∃ t : ℝ, F (Φ t x) = c_loc ∧ 0 < Y.lieDeriv F (Φ t x)}
  let G_a : Set M := {x : M | ∃ t : ℝ, F (Φ t x) = a_ext ∧ 0 < Y.lieDeriv F (Φ t x)}
  let S_loc_z : Set Euc5 := {z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) |
    morseV1 z - morseU1 z = -η ∧ morseP1 z = 0}
  have hSloc_param : ∀ z ∈ S_loc_z, ∃ b : Bool,
      z = mkEuc5 (if b then Real.sqrt η else -Real.sqrt η) 0 0 0 0 := fun z hz => by
    have hu_nn : 0 ≤ morseU1 z := by unfold morseU1; positivity
    have hv_nn : 0 ≤ morseV1 z := by unfold morseV1; positivity
    have hv0 : morseV1 z = 0 := by
      rcases mul_eq_zero.mp hz.2.2 with hu0 | hv0
      · linarith [hz.2.1]
      · exact hv0
    have huη : z 0 ^ 2 = η := by
      have hdiff : morseV1 z - morseU1 z = -η := hz.2.1
      unfold morseU1 at hdiff; linarith
    have hz1 : z 1 = 0 := by unfold morseV1 at hv0; nlinarith [sq_nonneg (z 2), sq_nonneg (z 3), sq_nonneg (z 4)]
    have hz2 : z 2 = 0 := by unfold morseV1 at hv0; nlinarith [sq_nonneg (z 1), sq_nonneg (z 3), sq_nonneg (z 4)]
    have hz3 : z 3 = 0 := by unfold morseV1 at hv0; nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 4)]
    have hz4 : z 4 = 0 := by unfold morseV1 at hv0; nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
    have hsq : z 0 ^ 2 = (Real.sqrt η) ^ 2 := by rw [Real.sq_sqrt hη_pos.le]; exact huη
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact ⟨true, euc5_ext (by simpa using hpos) hz1 hz2 hz3 hz4⟩
    · exact ⟨false, euc5_ext (by simpa using hneg) hz1 hz2 hz3 hz4⟩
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
    obtain ⟨b, rfl⟩ := hSloc_param z hz
    set z₀ := mkEuc5 (if b then Real.sqrt η else -Real.sqrt η) 0 0 0 0
    set x₀ := φ.symm z₀
    obtain ⟨T₀, hT₀_neg, hT₀_F, hT₀_Ω⟩ := hS_down b
    have hx₀_Ω : x₀ ∈ Ω := by simpa [hΦ0] using hT₀_Ω 0 ⟨hT₀_neg.le, le_rfl⟩
    have hz_ball : z₀ ∈ Metric.ball (0 : Euc5) (r_m / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖z₀‖ ^ 2 = η := by
        rw [norm_sq_euc5]; dsimp only [z₀]
        simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
        cases b <;> simp [Real.sq_sqrt hη_pos.le]
      nlinarith [norm_nonneg z₀]
    have hx₀_Uhalf : x₀ ∈ U_half := by rw [hUhalf_eq]; exact ⟨z₀, hz_ball, rfl⟩
    have hx₀_F : F x₀ = c_loc := by
      rw [hφ_F _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz_ball)),
        morseQuad1_eq_sub, hz.2.1]; dsimp [c_loc]; ring
    have hx₀_Gloc : x₀ ∈ G_loc := ⟨0, by rw [hΦ0, hx₀_F], by rw [hΦ0, hY_lie_Ω x₀ hx₀_Ω]; exact hΩ_pos x₀ hx₀_Ω⟩
    have hx₀_Ga : x₀ ∈ G_a :=
      ⟨T₀, hT₀_F, by rw [hY_lie_Ω _ (hT₀_Ω T₀ ⟨le_rfl, hT₀_neg.le⟩)]; exact hΩ_pos _ (hT₀_Ω T₀ ⟨le_rfl, hT₀_neg.le⟩)⟩
    have hτa_x₀ : τ_a x₀ = T₀ := (hτa_uniq x₀ hx₀_Ga T₀ hT₀_F).symm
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
    have hτa_cont : ContinuousAt τ_a x₀ := hτa_sm.continuousOn.continuousAt (hGa_open.mem_nhds hx₀_Ga)
    have hτa_near : ∀ᶠ x in 𝓝 x₀, T₀ - ε_t < τ_a x ∧ τ_a x < 0 :=
      hτa_cont.eventually (Ioo_mem_nhds (by linarith [hτa_x₀]) (by linarith [hτa_x₀]))
    obtain ⟨U₃, hU₃_sub, hU₃_open, hx₀_U₃⟩ := _root_.mem_nhds_iff.mp hτa_near
    let V_x : Set M := G_loc ∩ G_a ∩ Ω ∩ U_half ∩ U₂ ∩ U₃
    refine ⟨V_x, ((((hGloc_open.inter hGa_open).inter hΩ_open).inter hUhalf_open).inter hU₂_open).inter hU₃_open,
      ⟨⟨⟨⟨⟨hx₀_Gloc, hx₀_Ga⟩, hx₀_Ω⟩, hx₀_Uhalf⟩, hx₀_U₂ (Set.mem_singleton x₀)⟩, hx₀_U₃⟩,
      fun _ hx => hx.1.1, fun x hx => ?_⟩
    have hτb := hU₃_sub hx.2
    refine ⟨hτb.2, fun t ht => ?_⟩
    exact hprod_sub (show (t, x) ∈ U₁ ×ˢ U₂ from ⟨hIcc_U₁ ⟨le_trans hτb.1.le ht.1, ht.2⟩, hx.1.2⟩)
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
  have hex_band : ∃ δ_h ε_P : ℝ, 0 < δ_h ∧ δ_h < η / 4 ∧ 0 < ε_P ∧ 2 * ε_P < η ^ 2 / 16 ∧
      (4 * ε_P / η + η + δ_h) * Real.exp (-1) < η ∧
      4 * ε_P / η - (η - δ_h) * Real.exp 1 < -η ∧
      ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m / 2),
        |morseV1 z - morseU1 z + η| ≤ δ_h → morseP1 z ≤ 2 * ε_P → φ.symm z ∈ W_loc := by
    have hex_ρ0 : ∃ ρ₀ > 0, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m / 2),
        |morseV1 z - morseU1 z + η| ≤ ρ₀ → morseP1 z ≤ ρ₀ → φ.symm z ∈ W_loc := by
      by_contra hall; push Not at hall
      have hseq : ∀ n : ℕ, ∃ z ∈ Metric.closedBall (0 : Euc5) (r_m / 2),
          |morseV1 z - morseU1 z + η| ≤ (1 : ℝ) / (n + 1) ∧ morseP1 z ≤ (1 : ℝ) / (n + 1) ∧ φ.symm z ∉ W_loc :=
        fun n => hall (1 / (n + 1)) (by positivity)
      choose zn hzn_cb hzn_h hzn_P hzn_out using hseq
      obtain ⟨z₀, hz₀_cb, ns, hns_mono, hzn_lim⟩ :=
        (isCompact_closedBall (0 : Euc5) (r_m / 2)).tendsto_subseq hzn_cb
      have hinv_0 : Tendsto (fun n : ℕ => (1 : ℝ) / (ns n + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hns_mono.tendsto_atTop
      have hh_lim : Tendsto (fun n => |morseV1 (zn (ns n)) - morseU1 (zn (ns n)) + η|) atTop
          (𝓝 |morseV1 z₀ - morseU1 z₀ + η|) :=
        (continuous_abs.comp ((contDiff_morseV1.continuous.sub contDiff_morseU1.continuous).add
          continuous_const)).continuousAt.tendsto.comp hzn_lim
      have hP_lim : Tendsto (fun n => morseP1 (zn (ns n))) atTop (𝓝 (morseP1 z₀)) :=
        contDiff_morseP1.continuous.continuousAt.tendsto.comp hzn_lim
      have hh0 : |morseV1 z₀ - morseU1 z₀ + η| = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto hh_lim hinv_0 (Filter.Eventually.of_forall fun n => hzn_h (ns n)))
          (abs_nonneg _)
      have hP0 : morseP1 z₀ = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto hP_lim hinv_0 (Filter.Eventually.of_forall fun n => hzn_P (ns n)))
          (mul_nonneg (by unfold morseU1; positivity) (by unfold morseV1; positivity))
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
    have hεP_leρ : 2 * ε_P ≤ ρ₀ := by
      have := le_trans (min_le_left _ _) (min_le_right _ _) (a := ε_P); dsimp [ε_P] at this; linarith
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
  have hoverlap : ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m / 2),
      |morseV1 z - morseU1 z + η| ≤ δ_h → morseP1 z ≤ 2 * ε_P →
      let x := φ.symm z
      x ∈ G_loc ∧ Φ (τ_loc x) x ∈ W_loc ∧ Φ (τ_loc x) x ∈ φ.source ∧
        morseP1 (φ (Φ (τ_loc x) x)) = morseP1 z ∧
        φ (Φ (τ_loc x) x) ∈ Metric.closedBall (0 : Euc5) (r_m / 2) ∧
        morseV1 (φ (Φ (τ_loc x) x)) - morseU1 (φ (Φ (τ_loc x) x)) = -η := by
    intro z hz hh hP x
    have hu_nn : 0 ≤ morseU1 z := by unfold morseU1; positivity
    have hv_nn : 0 ≤ morseV1 z := by unfold morseV1; positivity
    have habs := abs_le.mp hh
    have hu_ge : η - δ_h ≤ morseU1 z := by linarith
    have hv_le : morseV1 z ≤ 4 * ε_P / η := by
      rw [le_div_iff₀ hη_pos]; have h1 : morseU1 z * morseV1 z ≤ 2 * ε_P := hP; nlinarith
    have hu_le : morseU1 z ≤ 4 * ε_P / η + η + δ_h := by linarith
    let hfun : ℝ → ℝ := fun t => morseV1 z * Real.exp (4 * t) - morseU1 z * Real.exp (-4 * t)
    have hh_cont : Continuous hfun :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have hh_lo : hfun (-(1 / 4)) < -η := by
      dsimp only [hfun]
      rw [show (4 : ℝ) * -(1 / 4) = -1 by ring, show -(4 : ℝ) * -(1 / 4) = 1 by ring]
      have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have h2 : morseV1 z * Real.exp (-1) ≤ 4 * ε_P / η := by nlinarith
      have h3 : (η - δ_h) * Real.exp 1 ≤ morseU1 z * Real.exp 1 := by nlinarith [Real.exp_pos 1]
      linarith
    have hh_hi : -η < hfun (1 / 4) := by
      dsimp only [hfun]
      rw [show (4 : ℝ) * (1 / 4) = 1 by ring, show -(4 : ℝ) * (1 / 4) = -1 by ring]
      have h1 : 0 ≤ morseV1 z * Real.exp 1 := by positivity
      have h2 : morseU1 z * Real.exp (-1) ≤ (4 * ε_P / η + η + δ_h) * Real.exp (-1) := by nlinarith [Real.exp_pos (-1)]
      linarith
    obtain ⟨t₀, _, ht₀_eq⟩ := intermediate_value_Icc (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4) hh_cont.continuousOn
      ⟨hh_lo.le, hh_hi.le⟩
    have hh_strict : StrictMono hfun := fun s₁ s₂ hlt => by
      dsimp only [hfun]
      have h1 : morseV1 z * Real.exp (4 * s₁) ≤ morseV1 z * Real.exp (4 * s₂) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hv_nn
      have h2 : morseU1 z * Real.exp (-4 * s₂) < morseU1 z * Real.exp (-4 * s₁) :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by linarith)
      linarith
    have hflow_cb : ∀ s ∈ Set.uIcc 0 t₀,
        morseFlow1 s z ∈ Metric.ball (0 : Euc5) (r_m / 2) ∧
        |morseV1 (morseFlow1 s z) - morseU1 (morseFlow1 s z) + η| ≤ δ_h ∧
        morseP1 (morseFlow1 s z) ≤ 2 * ε_P := fun s hs => by
      have hh_s : |hfun s + η| ≤ δ_h := by
        rcases le_total 0 t₀ with h0t | ht0
        · rw [Set.uIcc_of_le h0t] at hs
          have hlo := hh_strict.monotone hs.1; have hhi := hh_strict.monotone hs.2
          rw [ht₀_eq] at hhi
          have h0_eq : hfun 0 = morseV1 z - morseU1 z := by simp [hfun]
          rw [h0_eq] at hlo; rw [abs_le]; exact ⟨by linarith, by linarith⟩
        · rw [Set.uIcc_of_ge ht0] at hs
          have hlo := hh_strict.monotone hs.1; have hhi := hh_strict.monotone hs.2
          rw [ht₀_eq] at hlo
          have h0_eq : hfun 0 = morseV1 z - morseU1 z := by simp [hfun]
          rw [h0_eq] at hhi; rw [abs_le]; exact ⟨by linarith, by linarith⟩
      have hdiff_eq : morseV1 (morseFlow1 s z) - morseU1 (morseFlow1 s z) = hfun s := by
        rw [morseV1_morseFlow1, morseU1_morseFlow1]
      have hPs : morseP1 (morseFlow1 s z) = morseP1 z := morseP1_morseFlow1 s z
      have hnorm_lt : ‖morseFlow1 s z‖ < r_m / 2 := by
        have hsq : (morseU1 (morseFlow1 s z) + morseV1 (morseFlow1 s z)) ^ 2 =
            (morseV1 (morseFlow1 s z) - morseU1 (morseFlow1 s z)) ^ 2 + 4 * morseP1 (morseFlow1 s z) := by
          unfold morseP1; ring
        have hdiff_bd : |morseV1 (morseFlow1 s z) - morseU1 (morseFlow1 s z)| ≤ 2 * η := by
          rw [hdiff_eq]; have := abs_le.mp hh_s; rw [abs_le]; exact ⟨by linarith, by linarith⟩
        have hsum_sq : (‖morseFlow1 s z‖ ^ 2) ^ 2 < (3 * η) ^ 2 := by
          rw [norm_sq_eq_morseU1_add_V1, hsq, hPs]
          have h1 : (morseV1 (morseFlow1 s z) - morseU1 (morseFlow1 s z)) ^ 2 ≤ (2 * η) ^ 2 := by
            have := abs_le.mp hdiff_bd; nlinarith
          nlinarith
        have hsum_lt : ‖morseFlow1 s z‖ ^ 2 < 3 * η := by nlinarith [sq_nonneg (‖morseFlow1 s z‖ ^ 2)]
        nlinarith [norm_nonneg (morseFlow1 s z)]
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt, by rwa [hdiff_eq], by rwa [hPs]⟩
    let I_fl : Set ℝ := {s : ℝ | morseFlow1 s z ∈ Metric.ball (0 : Euc5) (r_m / 2)}
    have hfl_cont : Continuous (fun s => morseFlow1 s z) := continuous_morseFlow1 z
    have hIfl_open : IsOpen I_fl := Metric.isOpen_ball.preimage hfl_cont
    have huIcc_sub : Set.uIcc 0 t₀ ⊆ I_fl := fun s hs => (hflow_cb s hs).1
    have hcurve_X : X.IsIntegralCurve (fun s => φ.symm (morseFlow1 s z)) I_fl := by
      have hcontM : ContinuousOn (fun s => φ.symm (morseFlow1 s z)) I_fl :=
        φ.continuousOn_symm.comp hfl_cont.continuousOn fun s hs =>
          hcb_rm (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hs))
      refine ⟨hcontM, fun s hs e he hmem => ?_⟩
      have hcb_s : morseFlow1 s z ∈ Metric.closedBall (0 : Euc5) r_m :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hs)
      have hd_φ : HasDerivAt (fun u => φ (φ.symm (morseFlow1 u z)))
          (chartVec φ X.toFun (φ (φ.symm (morseFlow1 s z)))) s := by
        have hev : (fun u => φ (φ.symm (morseFlow1 u z))) =ᶠ[𝓝 s] fun u => morseFlow1 u z :=
          Filter.eventually_of_mem (hIfl_open.mem_nhds hs) fun u hu =>
            φ.right_inv (hcb_rm (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu)))
        rw [φ.right_inv (hcb_rm hcb_s), hφ_X _ hcb_s]
        exact (hasDerivAt_morseFlow1 s z).congr_of_eventuallyEq hev
      exact X.hasDerivAt_chart_of_chart hφ_ma he (hcontM.continuousAt (hIfl_open.mem_nhds hs))
        (φ.map_target (hcb_rm hcb_s)) hmem hd_φ
    have hseg_Ω : ∀ s ∈ Set.uIcc 0 t₀, φ.symm (morseFlow1 s z) ∈ Ω := fun s hs =>
      (hWloc_sub (hband_W _ (Metric.ball_subset_closedBall (hflow_cb s hs).1) (hflow_cb s hs).2.1 (hflow_cb s hs).2.2)).1.2
    have hΦ_eq_t0 : Φ t₀ x = φ.symm (morseFlow1 t₀ z) := by
      have h := w2_flow_agrees_on_segment_5d (X := X) (Y := Y) hΩ_open hΩ_eq
        Φ hΦ0 hΦcurve hIfl_open hcurve_X huIcc_sub hseg_Ω t₀ Set.right_mem_uIcc
      rw [morseFlow1_zero] at h; exact h
    have hhit_cb : morseFlow1 t₀ z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) :=
      Metric.ball_subset_closedBall (hflow_cb t₀ Set.right_mem_uIcc).1
    have ht₀_eq' : morseV1 z * Real.exp (4 * t₀) - morseU1 z * Real.exp (-4 * t₀) = -η := ht₀_eq
    have hhit_F : F (Φ t₀ x) = c_loc := by
      rw [hΦ_eq_t0, hφ_F _ (Metric.closedBall_subset_closedBall (by linarith) hhit_cb),
        morseQuad1_eq_sub, morseV1_morseFlow1, morseU1_morseFlow1, ht₀_eq']
      dsimp [c_loc]; ring
    have hhit_W : Φ t₀ x ∈ W_loc := by
      rw [hΦ_eq_t0]
      exact hband_W _ hhit_cb (hflow_cb t₀ Set.right_mem_uIcc).2.1 (hflow_cb t₀ Set.right_mem_uIcc).2.2
    have hx_Gloc : x ∈ G_loc :=
      ⟨t₀, hhit_F, by rw [hY_lie_Ω _ (hWloc_sub hhit_W).1.2]; exact hΩ_pos _ (hWloc_sub hhit_W).1.2⟩
    have hτ_eq : τ_loc x = t₀ := (hτloc_uniq x hx_Gloc t₀ hhit_F).symm
    have hhit_tgt : morseFlow1 t₀ z ∈ φ.target := hcb_rm (Metric.closedBall_subset_closedBall (by linarith) hhit_cb)
    rw [hτ_eq]
    refine ⟨hx_Gloc, hhit_W, by rw [hΦ_eq_t0]; exact φ.map_target hhit_tgt, ?_, ?_, ?_⟩
    · rw [hΦ_eq_t0, φ.right_inv hhit_tgt, morseP1_morseFlow1]
    · rw [hΦ_eq_t0, φ.right_inv hhit_tgt]; exact hhit_cb
    · rw [hΦ_eq_t0, φ.right_inv hhit_tgt, morseV1_morseFlow1, morseU1_morseFlow1]; exact ht₀_eq
  let C_ε : Set M := φ.symm '' {z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) |
    morseV1 z - morseU1 z = -η ∧ morseP1 z ≤ ε_P}
  have hCε_cpt : IsCompact C_ε := by
    have hcl : IsClosed {z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) |
        morseV1 z - morseU1 z = -η ∧ morseP1 z ≤ ε_P} :=
      Metric.isClosed_closedBall.inter
        ((isClosed_eq (contDiff_morseV1.continuous.sub contDiff_morseU1.continuous) continuous_const).inter
          (isClosed_le contDiff_morseP1.continuous continuous_const))
    have hsub_cb : {z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) |
        morseV1 z - morseU1 z = -η ∧ morseP1 z ≤ ε_P} ⊆ φ.target := fun z hz =>
      hcb_rm (Metric.closedBall_subset_closedBall (by linarith : r_m / 2 ≤ r_m) hz.1)
    exact ((isCompact_closedBall (0 : Euc5) (r_m / 2)).of_isClosed_subset hcl fun _ hz => hz.1).image_of_continuousOn
      (φ.continuousOn_symm.mono hsub_cb)
  have hCε_W : C_ε ⊆ W_loc := by
    rintro _ ⟨z, hz, rfl⟩
    exact hband_W z hz.1 (by rw [hz.2.1]; simp [hδh_pos.le]) (by linarith [hz.2.2])
  let T_bot : Set M := (Function.uncurry Φ) '' {p : ℝ × M | p.2 ∈ C_ε ∧ p.1 ∈ Set.Icc (τ_a p.2) 0}
  have hTbot_cpt : IsCompact T_bot := by
    have hτa_contC : ContinuousOn τ_a C_ε := hτa_sm.continuousOn.mono fun x hx => (hWloc_sub (hCε_W hx)).1.1.2
    rcases C_ε.eq_empty_or_nonempty with hemp | hne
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
    rintro _ ⟨⟨t, y⟩, ⟨hyC, ht⟩, rfl⟩; exact (hWloc_down y (hCε_W hyC)).2 t ht
  have hTbot_F : ∀ w ∈ T_bot, a_ext ≤ F w ∧ F w ≤ c_loc := by
    rintro _ ⟨⟨t, y⟩, ⟨hyC, ht⟩, rfl⟩
    dsimp only [Function.uncurry]
    have hyW := hCε_W hyC
    have hyF : F y = c_loc := by
      rcases hyC with ⟨z, hz, rfl⟩
      rw [hφ_F z (Metric.closedBall_subset_closedBall (by linarith) hz.1), morseQuad1_eq_sub, hz.2.1]; dsimp [c_loc]; ring
    exact ⟨by rw [← (hτa_hit y (hWloc_sub hyW).1.1.2).1]; exact hmono y ht.1,
           by have h1 : F (Φ t y) ≤ F (Φ 0 y) := hmono y ht.2; rwa [hΦ0, hyF] at h1⟩
  have hTbot_Gloc : ∀ w ∈ T_bot, w ∈ G_loc ∧ Φ (τ_loc w) w ∈ C_ε := by
    rintro _ ⟨⟨t, y⟩, ⟨hyC, ht⟩, rfl⟩
    dsimp only [Function.uncurry]
    have hyW := hCε_W hyC
    have hyF : F y = c_loc := by
      rcases hyC with ⟨z, hz, rfl⟩
      rw [hφ_F z (Metric.closedBall_subset_closedBall (by linarith) hz.1), morseQuad1_eq_sub, hz.2.1]; dsimp [c_loc]; ring
    have hτy0 : τ_loc y = 0 := (hτloc_uniq y (hWloc_sub hyW).1.1.1 0 (by rw [hΦ0, hyF])).symm
    have hsh := hτloc_shift y (hWloc_sub hyW).1.1.1 t
    refine ⟨hsh.1, ?_⟩; rw [hsh.2, hτy0, zero_sub, hΦadd, neg_add_cancel, hΦ0]; exact hyC
  let T_top : Set M := φ.symm '' {z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) |
    -η - δ_h ≤ morseV1 z - morseU1 z ∧ morseV1 z - morseU1 z ≤ 2 * η ∧ morseP1 z ≤ ε_P}
  have hTtop_ball : T_top ⊆ φ.symm '' Metric.ball (0 : Euc5) (r_m / 2) := by
    rintro _ ⟨z, hz, rfl⟩; refine ⟨z, ?_, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : (morseU1 z + morseV1 z) ^ 2 = (morseV1 z - morseU1 z) ^ 2 + 4 * morseP1 z := by unfold morseP1; ring
    have hdiff_sq : (morseV1 z - morseU1 z) ^ 2 ≤ (2 * η) ^ 2 := by nlinarith [hz.2.1, hz.2.2.1]
    have hsum_sq : (‖z‖ ^ 2) ^ 2 < (3 * η) ^ 2 := by rw [norm_sq_eq_morseU1_add_V1, hsq]; nlinarith [hz.2.2.2]
    have hsum_lt : ‖z‖ ^ 2 < 3 * η := by nlinarith [sq_nonneg (‖z‖ ^ 2)]
    nlinarith [norm_nonneg z]
  have hTtop_cpt : IsCompact T_top := by
    have hcl : IsClosed {z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) |
        -η - δ_h ≤ morseV1 z - morseU1 z ∧ morseV1 z - morseU1 z ≤ 2 * η ∧ morseP1 z ≤ ε_P} :=
      Metric.isClosed_closedBall.inter
        ((isClosed_le continuous_const (contDiff_morseV1.continuous.sub contDiff_morseU1.continuous)).inter
          ((isClosed_le (contDiff_morseV1.continuous.sub contDiff_morseU1.continuous) continuous_const).inter
            (isClosed_le contDiff_morseP1.continuous continuous_const)))
    have hsub_cb : {z ∈ Metric.closedBall (0 : Euc5) (r_m / 2) |
        -η - δ_h ≤ morseV1 z - morseU1 z ∧ morseV1 z - morseU1 z ≤ 2 * η ∧ morseP1 z ≤ ε_P} ⊆ φ.target :=
      fun z hz => hcb_rm (Metric.closedBall_subset_closedBall (by linarith : r_m / 2 ≤ r_m) hz.1)
    exact ((isCompact_closedBall (0 : Euc5) (r_m / 2)).of_isClosed_subset hcl fun _ hz => hz.1).image_of_continuousOn
      (φ.continuousOn_symm.mono hsub_cb)
  have hTtop_F : ∀ w ∈ T_top, a_ext ≤ F w ∧ F w ≤ F p + 2 * η := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hφ_F z (Metric.closedBall_subset_closedBall (by linarith) hz.1), morseQuad1_eq_sub]
    exact ⟨by linarith [hz.2.1], by linarith [hz.2.2.1]⟩
  let T : Set M := T_bot ∪ T_top
  have hT_cpt : IsCompact T := hTbot_cpt.union hTtop_cpt
  have hp_Ttop : p ∈ T_top := by
    refine ⟨0, ⟨Metric.mem_closedBall_self (by positivity), ?_, ?_, ?_⟩, ?_⟩
    · simp [morseU1, morseV1]; linarith
    · simp [morseU1, morseV1]; linarith
    · simp [morseP1, morseU1, morseV1]; linarith
    · rw [← hp_0, φ.left_inv hp_src]
  have hT_crit : ∀ w ∈ T, IsCriticalPt 5 F w → w = p := by
    intro w hw hcrit
    rcases hw with hbot | htop
    · exact absurd (hΩ_pos w (hTbot_Ω hbot)) (by rw [hX_pos]; exact not_not.mpr hcrit)
    · rcases hTtop_ball htop with ⟨z, hz, rfl⟩
      have hcb_z : z ∈ Metric.closedBall (0 : Euc5) r_m :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz)
      have hX0 : X.lieDeriv F (φ.symm z) = 0 :=
        le_antisymm (not_lt.mp (by rw [hX_pos]; exact not_not.mpr hcrit)) (hX_nn _)
      have hchart := X.lieDeriv_chart hF hφ_ma (hcb_rm hcb_z)
      have hev : (F ∘ φ.symm) =ᶠ[𝓝 z] fun u => F p + morseQuad 1 5 u :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hz))
          fun u hu => hφ_F u (Metric.ball_subset_closedBall hu)
      rw [hev.fderiv_eq, fderiv_const_add, hφ_X z hcb_z, fderiv_morseQuad_morseGrad2] at hchart
      have hz0 : z = 0 := norm_eq_zero.mp (by nlinarith)
      rw [hz0, ← hp_0, φ.left_inv hp_src]
  let χ_h : ℝ → ℝ := fun h =>
    Real.smoothTransition ((h - a_ext) / (a - a_ext)) *
    Real.smoothTransition ((F p + 2 * η - h) / η)
  have hχh_cd : ContDiff ℝ ∞ χ_h :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hχh_Icc : ∀ h, χ_h h ∈ Set.Icc (0 : ℝ) 1 := fun h =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
     by nlinarith [Real.smoothTransition.nonneg ((h - a_ext) / (a - a_ext)),
       Real.smoothTransition.le_one ((h - a_ext) / (a - a_ext)),
       Real.smoothTransition.nonneg ((F p + 2 * η - h) / η),
       Real.smoothTransition.le_one ((F p + 2 * η - h) / η)]⟩
  have hχh_one : ∀ h ∈ Set.Icc a (F p + η), χ_h h = 1 := fun h hh => by
    dsimp only [χ_h]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith [hh.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div hη_pos).mpr (by linarith [hh.2])), mul_one]
  have hχh_zero_lo : ∀ h ≤ a_ext, χ_h h = 0 := fun h hh => by
    dsimp only [χ_h]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
  have hχh_zero_hi : ∀ h, F p + 2 * η ≤ h → χ_h h = 0 := fun h hh => by
    dsimp only [χ_h]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη_pos.le), mul_zero]
  let ρ_in : M → ℝ := fun w =>
    if w ∈ φ.source then Real.smoothTransition ((ε_P - morseP1 (φ w)) / (ε_P / 2)) else 0
  have hρin_Icc : ∀ w, ρ_in w ∈ Set.Icc (0 : ℝ) 1 := fun w => by
    dsimp only [ρ_in]; split_ifs
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hρin_sm : ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ ρ_in φ.source := fun w hw => by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞
        (fun x => Real.smoothTransition ((ε_P - morseP1 (φ x)) / (ε_P / 2))) w :=
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_morseP1).div_const _)).contMDiff.contMDiffAt.comp w
        (hφ_sm.contMDiffAt (φ.open_source.mem_nhds hw))
    exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (φ.open_source.mem_nhds hw) fun x hx => by
      simp [ρ_in, hx])).contMDiffWithinAt
  let ρ_raw : M → ℝ := fun w =>
    if w ∈ T_bot then ρ_in (Φ (τ_loc w) w)
    else if w ∈ T_top then ρ_in w
    else 0
  let ρ : M → ℝ := fun w => χ_h (F w) * ρ_raw w
  have hmem_Tbot_of_lt : ∀ x ∈ T, F x < c_loc → x ∈ T_bot := fun x hx hFx => by
    rcases hx with hbot | htop
    · exact hbot
    · rcases htop with ⟨z, hz, rfl⟩
      have hFz : F (φ.symm z) = F p + (morseV1 z - morseU1 z) := by
        rw [hφ_F z (Metric.closedBall_subset_closedBall (by linarith) hz.1), morseQuad1_eq_sub]
      have habs : |morseV1 z - morseU1 z + η| ≤ δ_h := by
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
  have hmem_Ttop_of_ge : ∀ x ∈ T, c_loc ≤ F x → x ∈ T_top := fun x hx hFx => by
    rcases hx with hbot | htop
    · have hG := hTbot_Gloc x hbot
      have hF_eq : F x = c_loc := le_antisymm (hTbot_F x hbot).2 hFx
      have hτ0 : τ_loc x = 0 := (hτloc_uniq x hG.1 0 (by rw [hΦ0, hF_eq])).symm
      rcases (show x ∈ C_ε by simpa [hτ0, hΦ0] using hG.2) with ⟨z, hz, rfl⟩
      exact ⟨z, ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.1], hz.2.2⟩, rfl⟩
    · exact htop
  have hρ_ev_bot : ∀ x ∈ T, F x < c_loc →
      ρ =ᶠ[𝓝 x] fun y => χ_h (F y) * ρ_in (Φ (τ_loc y) y) := by
    intro x hx hFx
    have hx_bot := hmem_Tbot_of_lt x hx hFx
    have hx_G := hTbot_Gloc x hx_bot
    let U_B : Set M := {y : M | F y < c_loc} ∩ (G_loc ∩ (fun y => Φ (τ_loc y) y) ⁻¹' W_loc)
    have hUB_open : IsOpen U_B := by
      have hmap_cont : ContinuousOn (fun y => Φ (τ_loc y) y) G_loc :=
        hΦsm.continuous.comp_continuousOn (hτloc_sm.continuousOn.prodMk continuousOn_id)
      exact (isOpen_lt hF.continuous continuous_const).inter
        (hmap_cont.isOpen_inter_preimage hGloc_open hWloc_open)
    filter_upwards [hUB_open.mem_nhds ⟨hFx, hx_G.1, hCε_W hx_G.2⟩] with y hy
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
        have hzh_diff : morseV1 (φ z_h) - morseU1 (φ z_h) = -η := by
          have h1 := hφ_F (φ z_h) (Metric.closedBall_subset_closedBall (by linarith) hzh_cb)
          rw [φ.left_inv hzh_src, hzh_F, morseQuad1_eq_sub] at h1; dsimp [c_loc] at h1; linarith
        have hP_gt : ε_P < morseP1 (φ z_h) := by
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
          exact hyb ⟨(-τ_loc y, z_h), ⟨hzh_C, ht_in⟩,
            by dsimp only [Function.uncurry, z_h]; rw [hΦadd, neg_add_cancel, hΦ0]⟩
        have hρin_0 : ρ_in z_h = 0 := by
          dsimp only [ρ_in]; simp only [hzh_src, ↓reduceIte]
          exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        have hy_not_top : y ∉ T_top := by
          rintro ⟨z, hz, rfl⟩
          have hFy_eq : F (φ.symm z) = F p + (morseV1 z - morseU1 z) := by
            rw [hφ_F z (Metric.closedBall_subset_closedBall (by linarith) hz.1), morseQuad1_eq_sub]
          have habs : |morseV1 z - morseU1 z + η| ≤ δ_h := by
            rw [abs_le]; exact ⟨by linarith [hz.2.1], by linarith [show F (φ.symm z) < c_loc from hy.1]⟩
          have hov := hoverlap z hz.1 habs (by linarith [hz.2.2.2])
          have : morseP1 (φ z_h) = morseP1 z := hov.2.2.2.1
          linarith [hz.2.2.2]
        simp only [hy_not_top, ↓reduceIte, hρin_0, mul_zero]
  have hρ_ev_top : ∀ x ∈ T, c_loc ≤ F x →
      ρ =ᶠ[𝓝 x] fun y => χ_h (F y) * ρ_in y := by
    intro x hx hFx
    rcases hmem_Ttop_of_ge x hx hFx with ⟨z₀, hz₀, rfl⟩
    have hz₀_ball : z₀ ∈ Metric.ball (0 : Euc5) (r_m / 2) := by
      rcases hTtop_ball ⟨z₀, hz₀, rfl⟩ with ⟨z', hz', hEq⟩
      have hEqz := φ.symm.injOn (hcb_rm (Metric.closedBall_subset_closedBall (by linarith) hz₀.1))
        (hcb_rm (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz'))) hEq.symm
      rwa [hEqz]
    let U_C : Set M := φ.source ∩ φ ⁻¹' {z ∈ Metric.ball (0 : Euc5) (r_m / 2) |
      -η - δ_h < morseV1 z - morseU1 z ∧ morseP1 z < 2 * ε_P}
    have hUC_open : IsOpen U_C :=
      φ.continuousOn.isOpen_inter_preimage φ.open_source
        (Metric.isOpen_ball.inter ((isOpen_lt continuous_const (contDiff_morseV1.continuous.sub contDiff_morseU1.continuous)).inter
          (isOpen_lt contDiff_morseP1.continuous continuous_const)))
    have hx_UC : φ.symm z₀ ∈ U_C := by
      have hzt := hcb_rm (Metric.closedBall_subset_closedBall (by linarith) hz₀.1)
      refine ⟨φ.map_target hzt, ?_⟩
      rw [Set.mem_preimage, φ.right_inv hzt]
      have hFz0 : F (φ.symm z₀) = F p + (morseV1 z₀ - morseU1 z₀) := by
        rw [hφ_F z₀ (Metric.closedBall_subset_closedBall (by linarith) hz₀.1), morseQuad1_eq_sub]
      exact ⟨hz₀_ball, by linarith, by linarith [hz₀.2.2.2]⟩
    filter_upwards [hUC_open.mem_nhds hx_UC] with y hy
    dsimp only [ρ, ρ_raw]
    by_cases hhi : F p + 2 * η ≤ F y
    · simp only [hχh_zero_hi _ hhi, zero_mul]
    · push Not at hhi
      have hy_cb : φ y ∈ Metric.closedBall (0 : Euc5) (r_m / 2) := Metric.ball_subset_closedBall hy.2.1
      have hFy_eq : F y = F p + (morseV1 (φ y) - morseU1 (φ y)) := by
        have := hφ_F (φ y) (Metric.closedBall_subset_closedBall (by linarith) hy_cb)
        rwa [φ.left_inv hy.1, morseQuad1_eq_sub] at this
      by_cases hP_le : morseP1 (φ y) ≤ ε_P
      · by_cases hyb : y ∈ T_bot
        · simp only [hyb, ↓reduceIte]
          have hFy_le : F y ≤ c_loc := (hTbot_F y hyb).2
          have habs : |morseV1 (φ y) - morseU1 (φ y) + η| ≤ δ_h := by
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
          have habs : |morseV1 (φ y) - morseU1 (φ y) + η| ≤ δ_h := by
            rw [abs_le]; exact ⟨by linarith [hy.2.2.1], by linarith⟩
          have hov := hoverlap (φ y) hy_cb habs (by linarith [hy.2.2.2])
          rw [φ.left_inv hy.1] at hov
          rcases (hTbot_Gloc y hyb).2 with ⟨z, hz, hEq⟩
          have hz_eq : φ (Φ (τ_loc y) y) = z := by
            rw [← hEq, φ.right_inv (hcb_rm (Metric.closedBall_subset_closedBall (by linarith) hz.1))]
          dsimp only at hov; rw [hz_eq] at hov; linarith [hz.2.2]
        simp only [hy_not_bot, hy_not_top, ↓reduceIte, hρin_0, mul_zero]
  have hρ_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ ρ := by
    intro x
    by_cases hxT : x ∈ T
    · by_cases hFx : F x < c_loc
      · refine ContMDiffAt.congr_of_eventuallyEq ?_ (hρ_ev_bot x hxT hFx)
        have hx_G := hTbot_Gloc x (hmem_Tbot_of_lt x hxT hFx)
        have hhit_src : Φ (τ_loc x) x ∈ φ.source := (hWloc_sub (hCε_W hx_G.2)).2.1
        have hmap_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (fun y => Φ (τ_loc y) y) x :=
          ContMDiffAt.comp x (g := Function.uncurry Φ) (f := fun y => (τ_loc y, y))
            (hΦsm (τ_loc x, x)) ((hτloc_sm.contMDiffAt (hGloc_open.mem_nhds hx_G.1)).prodMk contMDiffAt_id)
        exact ((hχh_cd.contMDiff.comp hF) x).mul
          (ContMDiffAt.comp x (g := ρ_in) (f := fun y => Φ (τ_loc y) y)
            (hρin_sm.contMDiffAt (φ.open_source.mem_nhds hhit_src)) hmap_at)
      · push Not at hFx
        refine ContMDiffAt.congr_of_eventuallyEq ?_ (hρ_ev_top x hxT hFx)
        have hx_src : x ∈ φ.source := by
          rcases hTtop_ball (hmem_Ttop_of_ge x hxT hFx) with ⟨z, hz, rfl⟩
          exact φ.map_target (hcb_rm (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz)))
        exact ((hχh_cd.contMDiff.comp hF) x).mul (hρin_sm.contMDiffAt (φ.open_source.mem_nhds hx_src))
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hT_cpt.isClosed.isOpen_compl.mem_nhds hxT] with y hy
      have hnb : y ∉ T_bot := fun h => hy (Or.inl h)
      have hnt : y ∉ T_top := fun h => hy (Or.inr h)
      simp [ρ, ρ_raw, hnb, hnt]
  refine ⟨T, ρ, hT_cpt, Or.inr hp_Ttop,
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
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
  · intro w hw
    have hnb : w ∉ T_bot := fun h => hw (Or.inl h)
    have hnt : w ∉ T_top := fun h => hw (Or.inr h)
    simp [ρ, ρ_raw, hnb, hnt]
  · have hev_top := hρ_ev_top p (Or.inr hp_Ttop) (by dsimp [c_loc]; linarith)
    have hF_near : ∀ᶠ y in 𝓝 p, F y ∈ Set.Ioo a (F p + η) :=
      hF.continuous.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    have hP_near : ∀ᶠ y in 𝓝 p, y ∈ φ.source ∧ morseP1 (φ y) < ε_P / 2 := by
      let U_p := φ.source ∩ φ ⁻¹' {z : Euc5 | morseP1 z < ε_P / 2}
      have hUp_open : IsOpen U_p :=
        φ.continuousOn.isOpen_inter_preimage φ.open_source (isOpen_lt contDiff_morseP1.continuous continuous_const)
      have hp_Up : p ∈ U_p :=
        ⟨hp_src, by change morseP1 (φ p) < ε_P / 2; rw [hp_0]; simp [morseP1, morseU1, morseV1]; positivity⟩
      exact hUp_open.mem_nhds hp_Up
    filter_upwards [hev_top, hF_near, hP_near] with y hy1 hyF hyP
    rw [hy1, hχh_one (F y) ⟨hyF.1.le, hyF.2.le⟩, one_mul]
    dsimp only [ρ_in]; simp only [hyP.1, ↓reduceIte]
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith [hyP.2]))
  · intro w hw hFw
    have hχ_ev : (fun y => χ_h (F y)) =ᶠ[𝓝 w] fun _ => (1 : ℝ) := by
      filter_upwards [hF.continuous.continuousAt.eventually (Ioo_mem_nhds hFw.1 hFw.2)] with y hy
      exact hχh_one (F y) ⟨hy.1.le, hy.2.le⟩
    by_cases hFw_lt : F w < c_loc
    · have hw_bot := hmem_Tbot_of_lt w hw hFw_lt
      have hev_ρ : ρ =ᶠ[𝓝 w] fun y => ρ_in (Φ (τ_loc y) y) := by
        filter_upwards [hρ_ev_bot w hw hFw_lt, hχ_ev] with y hy1 hy2; rw [hy1, hy2, one_mul]
      have hw_Ω : w ∈ Ω := hTbot_Ω hw_bot
      have hw_G : w ∈ G_loc := (hTbot_Gloc w hw_bot).1
      have hlie_Y : X.lieDeriv ρ w = Y.lieDeriv ρ w := by unfold SmoothVectorField.lieDeriv; rw [hΩ_eq w hw_Ω]
      rw [hlie_Y]
      have hd_flow := (hΦcurve w).hasDerivAt_comp isOpen_univ hρ_sm (Set.mem_univ (0 : ℝ))
      rw [hΦ0] at hd_flow
      have hev_t : (fun t => ρ (Φ t w)) =ᶠ[𝓝 (0 : ℝ)] fun _ => ρ_in (Φ (τ_loc w) w) := by
        have hcont0 : ContinuousAt (fun t => Φ t w) 0 :=
          (hΦsm.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
        have hev_ρ' : ∀ᶠ y in 𝓝 (Φ 0 w), ρ y = ρ_in (Φ (τ_loc y) y) := by rw [hΦ0]; exact hev_ρ
        filter_upwards [hcont0.eventually hev_ρ'] with t ht
        rw [ht]; have hsh := hτloc_shift w hw_G t; rw [hsh.2, hΦadd, sub_add_cancel]
      exact hd_flow.unique ((hasDerivAt_const (0 : ℝ) (ρ_in (Φ (τ_loc w) w))).congr_of_eventuallyEq hev_t)
    · push Not at hFw_lt
      have hev_ρ : ρ =ᶠ[𝓝 w] ρ_in := by
        filter_upwards [hρ_ev_top w hw hFw_lt, hχ_ev] with y hy1 hy2; rw [hy1, hy2, one_mul]
      rcases hTtop_ball (hmem_Ttop_of_ge w hw hFw_lt) with ⟨z, hz, rfl⟩
      have hcb_z : z ∈ Metric.closedBall (0 : Euc5) r_m :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz)
      have hchart := X.lieDeriv_chart hρ_sm hφ_ma (hcb_rm hcb_z)
      rw [hchart, hφ_X z hcb_z]
      have hev_z : (ρ ∘ φ.symm) =ᶠ[𝓝 z] fun u => Real.smoothTransition ((ε_P - morseP1 u) / (ε_P / 2)) := by
        have hcont : ContinuousAt φ.symm z := φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds (hcb_rm hcb_z))
        filter_upwards [hcont.eventually hev_ρ, φ.open_target.mem_nhds (hcb_rm hcb_z)] with u hu1 hu2
        change ρ (φ.symm u) = _; rw [hu1]; dsimp only [ρ_in]; simp only [φ.map_target hu2, ↓reduceIte, φ.right_inv hu2]
      rw [hev_z.fderiv_eq]
      have hd_st : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition ((ε_P - morseP1 z) / (ε_P / 2))) ((ε_P - morseP1 z) / (ε_P / 2)) :=
        ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by decide) _).hasDerivAt
      have hd_P : HasFDerivAt morseP1 (fderiv ℝ morseP1 z) z :=
        (contDiff_morseP1.differentiable (by simp) z).hasFDerivAt
      have hd_in : HasFDerivAt (fun u => (ε_P - morseP1 u) / (ε_P / 2))
          ((-(ε_P / 2)⁻¹) • fderiv ℝ morseP1 z) z := by
        have h1 : HasFDerivAt (fun u => (ε_P / 2)⁻¹ * (ε_P - morseP1 u))
            ((ε_P / 2)⁻¹ • (0 - fderiv ℝ morseP1 z)) z :=
          ((hasFDerivAt_const ε_P z).sub hd_P).const_mul (ε_P / 2)⁻¹
        refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by ring)).congr_fderiv ?_
        ext v; simp
      have hcomp := hd_st.comp_hasFDerivAt z hd_in
      rw [show (fun u => Real.smoothTransition ((ε_P - morseP1 u) / (ε_P / 2))) =
          Real.smoothTransition ∘ (fun u => (ε_P - morseP1 u) / (ε_P / 2)) from rfl, hcomp.fderiv]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, fderiv_morseP1_morseGrad2, mul_zero]

end InvariantTubeBumpIdx1

/-! ## Part 2 — Radial Local Finiteness, Metric 1/3-Ball Disjoint Thickening & Compact Tube Height Bounds -/

section CoreUtilities

/-- Any family `S : ι → Set M` bounded within radius `D` of anchors `a : ι → ℝ` having finite
sublevel sets `{i | a i ≤ s}.Finite` is `LocallyFinite`. -/
theorem w2_swarm_locallyFinite_of_radial_bound
    {M ι : Type*} [TopologicalSpace M]
    {r_sm : M → ℝ} (hr_cont : Continuous r_sm)
    {a : ι → ℝ} (ha_fin : ∀ s : ℝ, {i : ι | a i ≤ s}.Finite)
    {D : ℝ} {S : ι → Set M} (hS_rad : ∀ i, ∀ x ∈ S i, |r_sm x - a i| ≤ D) :
    LocallyFinite S := by
  intro x
  let V : Set M := {y : M | r_sm y < r_sm x + 1}
  have hV : V ∈ 𝓝 x := (isOpen_lt hr_cont continuous_const).mem_nhds (show r_sm x < r_sm x + 1 by linarith)
  refine ⟨V, hV, (ha_fin (r_sm x + 1 + D)).subset ?_⟩
  rintro i ⟨y, hyS, hyV⟩
  have h1 := (abs_le.mp (hS_rad i y hyS)).1
  have h2 : r_sm y < r_sm x + 1 := hyV
  change a i ≤ r_sm x + 1 + D; linarith

/-- In a metric space `M`, any locally finite pairwise-disjoint family of compact sets `K i`
contained in open sets `U i` admits pairwise-disjoint open neighborhoods `Ω i` with
`K i ⊆ Ω i ⊆ U i` (constructed by the 1/3-ball metric thickening trick). -/
theorem w2_swarm_disjoint_open_nhds_of_compact_lf
    {M ι : Type*} [MetricSpace M]
    {K U : ι → Set M}
    (hK_cpt : ∀ i, IsCompact (K i))
    (hK_pw : Pairwise (Disjoint on K))
    (hK_lf : LocallyFinite K)
    (hU_open : ∀ i, IsOpen (U i))
    (hKU : ∀ i, K i ⊆ U i) :
    ∃ Ω : ι → Set M,
      (∀ i, IsOpen (Ω i)) ∧
      (∀ i, K i ⊆ Ω i) ∧
      (∀ i, Ω i ⊆ U i) ∧
      Pairwise (Disjoint on Ω) := by
  classical
  have hC_cl : ∀ i : ι, IsClosed (⋃ (j : {j : ι // j ≠ i}), K j.1) := fun i =>
    (hK_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hK_cpt j.1).isClosed
  have hex_r : ∀ (i : ι) (x : M), x ∈ K i → ∃ r > 0,
      Metric.ball x r ⊆ U i ∧ Metric.ball x (3 * r) ⊆ (⋃ (j : {j : ι // j ≠ i}), K j.1)ᶜ := by
    intro i x hx
    have hx_not : x ∉ ⋃ (j : {j : ι // j ≠ i}), K j.1 := by
      simp only [Set.mem_iUnion, not_exists]
      rintro ⟨j, hji⟩ hxj; exact Set.disjoint_left.mp (hK_pw hji) hxj hx
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp (hU_open i) x (hKU i hx)
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp (hC_cl i).isOpen_compl x hx_not
    let r : ℝ := min r₁ (r₂ / 4)
    refine ⟨r, by dsimp [r]; positivity,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub,
      (Metric.ball_subset_ball (by dsimp [r]; have := min_le_right r₁ (r₂ / 4); linarith)).trans hr₂_sub⟩
  let Ω : ι → Set M := fun i => ⋃ (x : M) (hx : x ∈ K i), Metric.ball x (hex_r i x hx).choose
  refine ⟨Ω,
    fun i => isOpen_iUnion fun x => isOpen_iUnion fun _ => Metric.isOpen_ball,
    fun i x hx => by
      simp only [Ω, Set.mem_iUnion]
      exact ⟨x, hx, Metric.mem_ball_self (hex_r i x hx).choose_spec.1⟩,
    fun i z hz => by
      simp only [Ω, Set.mem_iUnion] at hz
      rcases hz with ⟨x, hx, hzx⟩; exact (hex_r i x hx).choose_spec.2.1 hzx,
    fun i j hij => Set.disjoint_left.mpr fun z hzi hzj => by
      simp only [Ω, Set.mem_iUnion] at hzi hzj
      rcases hzi with ⟨x, hx, hzx⟩
      rcases hzj with ⟨y, hy, hzy⟩
      set rx := (hex_r i x hx).choose
      set ry := (hex_r j y hy).choose
      have hy_Ci : y ∈ ⋃ (k : {k : ι // k ≠ i}), K k.1 := Set.mem_iUnion.mpr ⟨⟨j, hij.symm⟩, hy⟩
      have hx_Cj : x ∈ ⋃ (k : {k : ι // k ≠ j}), K k.1 := Set.mem_iUnion.mpr ⟨⟨i, hij⟩, hx⟩
      have h3rx : 3 * rx ≤ dist x y := by
        by_contra hlt; push Not at hlt
        exact (hex_r i x hx).choose_spec.2.2 (by rw [Metric.mem_ball, dist_comm]; exact hlt) hy_Ci
      have h3ry : 3 * ry ≤ dist x y := by
        by_contra hlt; push Not at hlt
        exact (hex_r j y hy).choose_spec.2.2 (by rw [Metric.mem_ball]; exact hlt) hx_Cj
      have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      rw [Metric.mem_ball, dist_comm] at hzx
      rw [Metric.mem_ball] at hzy
      linarith [dist_nonneg (x := x) (y := y)]⟩

/-- **Compact Edit-Support Height Trapping (`w2_swarm_compact_tube_height_bounds`)**:
If `g : M → ℝ` agrees with `f` outside a compact set `K`, satisfies `0 ≤ X.lieDeriv g` everywhere
and `0 < X.lieDeriv g` on `K` away from an optional single critical point `p?`, `f '' K ⊆ [a_lo, b_hi]`,
and (when `p? = some p`) `g p ∈ [a_lo, b_hi]`, then `g '' K ⊆ [a_lo, b_hi]`!
Applies uniformly to Step 4A (`F₁` on `T_p`), Step 4B (`F₂` on `T_q`), AND Step 4C (`F_canc` on `K_supp`
with `p? = none`)! -/
theorem w2_swarm_compact_tube_height_bounds
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {f g : M → ℝ} (hf : Continuous f) (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x : M, 0 ≤ X.lieDeriv g x)
    {K : Set M} (hK_cpt : IsCompact K)
    {a_lo b_hi : ℝ}
    (hf_K : ∀ x ∈ K, a_lo ≤ f x ∧ f x ≤ b_hi)
    (hg_out : ∀ x ∉ K, g x = f x)
    (p? : Option M)
    (hp_bd : ∀ p : M, p? = some p → a_lo ≤ g p ∧ g p ≤ b_hi)
    (hX_pos : ∀ x ∈ K, (∀ p : M, p? = some p → x ≠ p) → 0 < X.lieDeriv g x) :
    ∀ x ∈ K, a_lo ≤ g x ∧ g x ≤ b_hi := by
  classical
  obtain ⟨Y, W, K_cut, Φ, hW_open, hKW, _, _, _, hY_eq, _, ⟨η, _, hη_Icc, hY_smul⟩,
    hΦ0, hΦadd, hΦsm, hΦcurve⟩ :=
    exists_w2_compact_cutoff_flow_5d X hK_cpt isOpen_univ (Set.subset_univ K)
  have hY_nn : ∀ z : M, 0 ≤ Y.lieDeriv g z := fun z => by
    unfold SmoothVectorField.lieDeriv; rw [hY_smul z, map_smul, smul_eq_mul]
    exact mul_nonneg (hη_Icc z).1 (hX_nn z)
  have hY_eq_K : ∀ z ∈ K, Y.lieDeriv g z = X.lieDeriv g z := fun z hz => by
    unfold SmoothVectorField.lieDeriv; rw [hY_eq z (hKW hz)]
  have hmono : ∀ z : M, Monotone (fun t => g (Φ t z)) := fun z =>
    monotone_of_deriv_nonneg
      (fun t => ((hΦcurve z).hasDerivAt_comp isOpen_univ hg (Set.mem_univ t)).differentiableAt)
      (fun t => by
        rw [((hΦcurve z).hasDerivAt_comp isOpen_univ hg (Set.mem_univ t)).deriv]
        exact hY_nn (Φ t z))
  have hlie_cont : Continuous (X.lieDeriv g) := (X.contMDiff_lieDeriv hg).continuous
  have hΦ_cont : ∀ z : M, Continuous (fun t => Φ t z) := fun z =>
    hΦsm.continuous.comp (continuous_id.prodMk continuous_const)
  have hbdry_eq : ∀ z ∈ K, z ∈ closure Kᶜ → g z = f z := fun z _ hzcl => by
    have hcont : Continuous (fun w => g w - f w) := hg.continuous.sub hf
    have h0 : g z - f z = 0 := by
      have hmem : z ∈ (fun w => g w - f w) ⁻¹' {(0 : ℝ)} :=
        (isClosed_singleton.preimage hcont).closure_subset_iff.mpr
          (fun w hw => by show g w - f w = 0; rw [hg_out w hw, sub_self]) hzcl
      exact hmem
    linarith
  intro x hxK
  constructor
  · -- Lower bound `a_lo ≤ g x`:
    by_contra hlt; push Not at hlt
    let K' : Set M := K ∩ {z : M | g z ≤ g x}
    have hK'_cpt : IsCompact K' := hK_cpt.inter_right (isClosed_le hg.continuous continuous_const)
    have hK'_pos : ∀ z ∈ K', 0 < X.lieDeriv g z := fun z hz =>
      hX_pos z hz.1 fun p hp hzp => by
        subst hzp; have hz2 : g z ≤ g x := hz.2; linarith [(hp_bd z hp).1]
    obtain ⟨z_m, hz_m, hmin⟩ := hK'_cpt.exists_isMinOn ⟨x, hxK, show g x ≤ g x from le_rfl⟩ hlie_cont.continuousOn
    set m₀ := X.lieDeriv g z_m
    have hm₀_pos : 0 < m₀ := hK'_pos z_m hz_m
    obtain ⟨z_lo, _, hglo⟩ := hK'_cpt.exists_isMinOn ⟨x, hxK, show g x ≤ g x from le_rfl⟩ hg.continuous.continuousOn
    -- Show `∃ t₁ < 0, Φ t₁ x ∉ K`:
    have hex_out : ∃ t₁ ≤ (0 : ℝ), Φ t₁ x ∉ K := by
      by_contra hall; push Not at hall
      let T : ℝ := (g x - g z_lo) / m₀ + 1
      have hT_pos : 0 < T := by
        have hgx : g z_lo ≤ g x := hglo ⟨hxK, show g x ≤ g x from le_rfl⟩
        have h1 : 0 ≤ (g x - g z_lo) / m₀ := div_nonneg (by linarith) hm₀_pos.le
        dsimp [T]; linarith
      have hmv : ∃ c ∈ Set.Ioo (-T) (0 : ℝ),
          deriv (fun t => g (Φ t x)) c = (g (Φ 0 x) - g (Φ (-T) x)) / (0 - (-T)) :=
        exists_deriv_eq_slope (fun t => g (Φ t x)) (by linarith)
          (hg.continuous.comp (hΦ_cont x)).continuousOn
          (fun t _ => ((hΦcurve x).hasDerivAt_comp isOpen_univ hg (Set.mem_univ t)).differentiableAt.differentiableWithinAt)
      rcases hmv with ⟨c, hc, hslope⟩
      have hΦc_K' : Φ c x ∈ K' := ⟨hall c hc.2.le, by
        have h1 : g (Φ c x) ≤ g (Φ 0 x) := hmono x hc.2.le
        rwa [hΦ0] at h1⟩
      have hΦT_K' : Φ (-T) x ∈ K' := ⟨hall (-T) (by linarith), by
        have h1 : g (Φ (-T) x) ≤ g (Φ 0 x) := hmono x (by linarith : -T ≤ 0)
        rwa [hΦ0] at h1⟩
      have hder_ge : m₀ ≤ deriv (fun t => g (Φ t x)) c := by
        rw [((hΦcurve x).hasDerivAt_comp isOpen_univ hg (Set.mem_univ c)).deriv, hY_eq_K _ hΦc_K'.1]
        exact hmin hΦc_K'
      rw [hslope, hΦ0, sub_neg_eq_add, zero_add, le_div_iff₀ hT_pos] at hder_ge
      have hlo_bd : g z_lo ≤ g (Φ (-T) x) := hglo hΦT_K'
      have hTm : m₀ * T = g x - g z_lo + m₀ := by dsimp [T]; field_simp [hm₀_pos.ne']
      linarith
    let S_out : Set ℝ := {t : ℝ | t ≤ 0 ∧ Φ t x ∉ K}
    have hS_ne : S_out.Nonempty := hex_out
    have hS_bdd : BddAbove S_out := ⟨0, fun _ ht => ht.1⟩
    let t_s : ℝ := sSup S_out
    have hts_le0 : t_s ≤ 0 := csSup_le hS_ne fun _ ht => ht.1
    have hΦts_cl : Φ t_s x ∈ closure Kᶜ := by
      rw [_root_.mem_closure_iff]
      intro O hO htsO
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp (hO.preimage (hΦ_cont x)) t_s htsO
      obtain ⟨t', ht'S, ht'_gt⟩ := exists_lt_of_lt_csSup hS_ne (show t_s - ε < t_s by linarith)
      have ht'_le : t' ≤ t_s := le_csSup hS_bdd ht'S
      have ht'_ball : t' ∈ Metric.ball t_s ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
      exact ⟨Φ t' x, hε_sub ht'_ball, ht'S.2⟩
    have hΦts_K : Φ t_s x ∈ K := by
      by_cases h0 : t_s = 0
      · rw [h0, hΦ0]; exact hxK
      · have hts_lt0 : t_s < 0 := lt_of_le_of_ne hts_le0 h0
        have hseq : ∀ n : ℕ, Φ (t_s + (0 - t_s) / (n + 1)) x ∈ K := fun n => by
          by_contra hnot
          have hle1 : t_s + (0 - t_s) / (n + 1) ≤ 0 := by
            have h1 : (0 - t_s) / ((n : ℝ) + 1) ≤ 0 - t_s :=
              div_le_self (by linarith) (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
            linarith
          have hle_sup := le_csSup hS_bdd ⟨hle1, hnot⟩
          have hpos : 0 < (0 - t_s) / ((n : ℝ) + 1) := div_pos (by linarith) (by positivity)
          linarith
        have hlim_t : Tendsto (fun n : ℕ => t_s + (0 - t_s) / ((n : ℝ) + 1)) atTop (𝓝 t_s) := by
          have h1 : Tendsto (fun n : ℕ => (0 - t_s) * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 ((0 - t_s) * 0)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (0 - t_s)
          have h2 : Tendsto (fun n : ℕ => t_s + (0 - t_s) * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (t_s + 0)) := by
            simpa only [mul_zero] using h1.const_add t_s
          simpa only [add_zero, mul_one_div] using h2
        exact hK_cpt.isClosed.mem_of_tendsto ((hΦ_cont x).continuousAt.tendsto.comp hlim_t)
          (Filter.Eventually.of_forall hseq)
    have hge_a : a_lo ≤ g (Φ t_s x) := by rw [hbdry_eq _ hΦts_K hΦts_cl]; exact (hf_K _ hΦts_K).1
    have hle_x : g (Φ t_s x) ≤ g x := by
      have h1 : g (Φ t_s x) ≤ g (Φ 0 x) := hmono x hts_le0
      rwa [hΦ0] at h1
    linarith
  · -- Upper bound `g x ≤ b_hi`:
    by_contra hgt; push Not at hgt
    let K' : Set M := K ∩ {z : M | g x ≤ g z}
    have hK'_cpt : IsCompact K' := hK_cpt.inter_right (isClosed_le continuous_const hg.continuous)
    have hK'_pos : ∀ z ∈ K', 0 < X.lieDeriv g z := fun z hz =>
      hX_pos z hz.1 fun p hp hzp => by
        subst hzp; have hz2 : g x ≤ g z := hz.2; linarith [(hp_bd z hp).2]
    obtain ⟨z_m, hz_m, hmin⟩ := hK'_cpt.exists_isMinOn ⟨x, hxK, show g x ≤ g x from le_rfl⟩ hlie_cont.continuousOn
    set m₀ := X.lieDeriv g z_m
    have hm₀_pos : 0 < m₀ := hK'_pos z_m hz_m
    obtain ⟨z_hi, _, hghi⟩ := hK'_cpt.exists_isMaxOn ⟨x, hxK, show g x ≤ g x from le_rfl⟩ hg.continuous.continuousOn
    have hex_out : ∃ t₁ ≥ (0 : ℝ), Φ t₁ x ∉ K := by
      by_contra hall; push Not at hall
      let T : ℝ := (g z_hi - g x) / m₀ + 1
      have hT_pos : 0 < T := by
        have hgx : g x ≤ g z_hi := hghi ⟨hxK, show g x ≤ g x from le_rfl⟩
        have h1 : 0 ≤ (g z_hi - g x) / m₀ := div_nonneg (by linarith) hm₀_pos.le
        dsimp [T]; linarith
      have hmv : ∃ c ∈ Set.Ioo (0 : ℝ) T,
          deriv (fun t => g (Φ t x)) c = (g (Φ T x) - g (Φ 0 x)) / (T - 0) :=
        exists_deriv_eq_slope (fun t => g (Φ t x)) hT_pos
          (hg.continuous.comp (hΦ_cont x)).continuousOn
          (fun t _ => ((hΦcurve x).hasDerivAt_comp isOpen_univ hg (Set.mem_univ t)).differentiableAt.differentiableWithinAt)
      rcases hmv with ⟨c, hc, hslope⟩
      have hΦc_K' : Φ c x ∈ K' := ⟨hall c hc.1.le, by
        have h1 : g (Φ 0 x) ≤ g (Φ c x) := hmono x hc.1.le
        rwa [hΦ0] at h1⟩
      have hΦT_K' : Φ T x ∈ K' := ⟨hall T hT_pos.le, by
        have h1 : g (Φ 0 x) ≤ g (Φ T x) := hmono x hT_pos.le
        rwa [hΦ0] at h1⟩
      have hder_ge : m₀ ≤ deriv (fun t => g (Φ t x)) c := by
        rw [((hΦcurve x).hasDerivAt_comp isOpen_univ hg (Set.mem_univ c)).deriv, hY_eq_K _ hΦc_K'.1]
        exact hmin hΦc_K'
      rw [hslope, hΦ0, sub_zero, le_div_iff₀ hT_pos] at hder_ge
      have hhi_bd : g (Φ T x) ≤ g z_hi := hghi hΦT_K'
      have hTm : m₀ * T = g z_hi - g x + m₀ := by dsimp [T]; field_simp [hm₀_pos.ne']
      linarith
    let S_out : Set ℝ := {t : ℝ | 0 ≤ t ∧ Φ t x ∉ K}
    have hS_ne : S_out.Nonempty := hex_out
    have hS_bdd : BddBelow S_out := ⟨0, fun _ ht => ht.1⟩
    let t_i : ℝ := sInf S_out
    have hti_ge0 : 0 ≤ t_i := le_csInf hS_ne fun _ ht => ht.1
    have hΦti_cl : Φ t_i x ∈ closure Kᶜ := by
      rw [_root_.mem_closure_iff]
      intro O hO htiO
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp (hO.preimage (hΦ_cont x)) t_i htiO
      obtain ⟨t', ht'S, ht'_lt⟩ := exists_lt_of_csInf_lt hS_ne (show t_i < t_i + ε by linarith)
      have ht'_ge : t_i ≤ t' := csInf_le hS_bdd ht'S
      have ht'_ball : t' ∈ Metric.ball t_i ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      exact ⟨Φ t' x, hε_sub ht'_ball, ht'S.2⟩
    have hΦti_K : Φ t_i x ∈ K := by
      by_cases h0 : t_i = 0
      · rw [h0, hΦ0]; exact hxK
      · have hti_pos : 0 < t_i := lt_of_le_of_ne hti_ge0 (Ne.symm h0)
        have hseq : ∀ n : ℕ, Φ (t_i - t_i / (n + 1)) x ∈ K := fun n => by
          by_contra hnot
          have hge0 : 0 ≤ t_i - t_i / ((n : ℝ) + 1) := by
            have h1 : t_i / ((n : ℝ) + 1) ≤ t_i := div_le_self hti_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
            linarith
          have hge_inf := csInf_le hS_bdd ⟨hge0, hnot⟩
          have hpos : 0 < t_i / ((n : ℝ) + 1) := div_pos hti_pos (by positivity)
          linarith
        have hlim_t : Tendsto (fun n : ℕ => t_i - t_i / ((n : ℝ) + 1)) atTop (𝓝 t_i) := by
          have h1 : Tendsto (fun n : ℕ => t_i * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (t_i * 0)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t_i
          have h2 : Tendsto (fun n : ℕ => t_i - t_i * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (t_i - 0)) := by
            simpa only [mul_zero] using tendsto_const_nhds.sub h1
          simpa only [sub_zero, mul_one_div] using h2
        exact hK_cpt.isClosed.mem_of_tendsto ((hΦ_cont x).continuousAt.tendsto.comp hlim_t)
          (Filter.Eventually.of_forall hseq)
    have hle_b : g (Φ t_i x) ≤ b_hi := by rw [hbdry_eq _ hΦti_K hΦti_cl]; exact (hf_K _ hΦti_K).2
    have hge_x : g x ≤ g (Φ t_i x) := by
      have h1 : g (Φ 0 x) ≤ g (Φ t_i x) := hmono x hti_ge0
      rwa [hΦ0] at h1
    linarith

end CoreUtilities

/-! ## Part 3 — Exact Crossing-Arc Transversality (`w2_swarm_transversality_idx12_5d`) -/

section CrossingArcTransversality

/-- `orthoAlignRay5 1 v_p` fixes `e₀ = (1, 0, 0, 0, 0)` whenever `v_p 0 = 0`. -/
private lemma orthoAlignRay5_idx1_fix_e0 {v_p : Euc5} (hv0 : v_p 0 = 0) :
    (orthoAlignRay5 (1 : Fin 5) v_p).symm (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 5) (1 : ℝ) := by
  let e₀ : Euc5 := EuclideanSpace.single (0 : Fin 5) (1 : ℝ)
  let e₁ : Euc5 := EuclideanSpace.single (1 : Fin 5) (1 : ℝ)
  let w : Euc5 := v_p - e₁
  have hw0 : w 0 = 0 := by
    change v_p 0 - e₁ 0 = 0
    have he1 : e₁ 0 = 0 := by simp [e₁, EuclideanSpace.single]
    rw [hv0, he1, sub_zero]
  have hinner : inner ℝ w e₀ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_five]
    have h0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
    have h1 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.single]
    have h2 : e₀ 2 = 0 := by simp [e₀, EuclideanSpace.single]
    have h3 : e₀ 3 = 0 := by simp [e₀, EuclideanSpace.single]
    have h4 : e₀ 4 = 0 := by simp [e₀, EuclideanSpace.single]
    simp [hw0, h0, h1, h2, h3, h4]
  have hfwd : orthoAlignRay5 (1 : Fin 5) v_p e₀ = e₀ := by
    dsimp only [orthoAlignRay5]
    by_cases hw : ‖v_p - EuclideanSpace.single (1 : Fin 5) (1 : ℝ)‖ = 0
    · simp only [hw, ↓reduceDIte]; rfl
    · simp only [hw, ↓reduceDIte]
      change e₀ - ((2 / ‖w‖ ^ 2) • ((innerSL ℝ w).smulRight w) e₀) = e₀
      have hterm : ((innerSL ℝ w).smulRight w) e₀ = 0 := by
        change (inner ℝ w e₀) • w = 0; rw [hinner, zero_smul]
      rw [hterm, smul_zero, sub_zero]
  change (orthoAlignRay5 (1 : Fin 5) v_p).symm e₀ = e₀
  conv_lhs => rw [← hfwd]
  exact (orthoAlignRay5 (1 : Fin 5) v_p).symm_apply_apply e₀

/-- `orthoAlignRay5 1 e₁ = refl`. -/
private lemma orthoAlignRay5_idx1_e1 :
    orthoAlignRay5 (1 : Fin 5) (EuclideanSpace.single (1 : Fin 5) (1 : ℝ)) =
      ContinuousLinearEquiv.refl ℝ Euc5 := by
  dsimp only [orthoAlignRay5]
  have h0 : ‖EuclideanSpace.single (1 : Fin 5) (1 : ℝ) - EuclideanSpace.single (1 : Fin 5) (1 : ℝ)‖ = 0 := by
    simp
  simp only [h0, ↓reduceDIte]

/-- Exact formula `w2TradeCrossVec d v_p4 s = s • e₀ + √(d² + s²) • insertCoord 0 (v_p4, 0)`. -/
private lemma w2TradeCrossVec_eq_decomp (d : ℝ) (v_p4 : Euc4) (s : ℝ) :
    w2TradeCrossVec d v_p4 s =
      s • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
      Real.sqrt (d ^ 2 + s ^ 2) • insertCoord (0 : Fin 5) (v_p4, 0) := by
  ext i
  refine Fin.succAboveCases (0 : Fin 5) ?_ ?_ i
  · simp [w2TradeCrossVec, insertCoord_apply_same, EuclideanSpace.single]
  · intro j
    have hne : (0 : Fin 5).succAbove j ≠ 0 := (0 : Fin 5).succAbove_ne j
    rw [w2TradeCrossVec, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      insertCoord_apply_succAbove, insertCoord_apply_succAbove]
    have h0 : (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) ((0 : Fin 5).succAbove j) = 0 := by
      simp [EuclideanSpace.single]
    rw [h0]; simp [PiLp.smul_apply]

set_option maxHeartbeats 1200000 in
/-- **Exact Crossing-Arc Transversality (`w2_swarm_transversality_idx12_5d`)**:
Proves the `htrans` hypothesis of `w2_exists_local_milnor_cancellation_rotated_preserving_field_5d`
for `k = 1`, `v_p = insertCoord 0 (v_p4, 0)`, and `v_q = e₁`, given exact `morseGrad2` flow
charts `φ_p` (on `closedBall 0 R_p`), `φ_q` (on `closedBall 0 R_q`), and a small-`|s|` family of
connecting `Φ₀`-times sending `φ_p.symm (w2TradeCrossVec d_arc v_p4 s)` to
`φ_q.symm (-r_0 sin s, r_0 cos s, 0, 0, 0)`. Does NOT assume `ContinuousAt τ 0`! -/
theorem w2_swarm_transversality_idx12_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X_cut₀ : SmoothVectorField 5 M} {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x)
    (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    (hmono : ∀ x, Monotone (fun t => F (Φ₀ t x)))
    {q : M} {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R_p R_q r_q s_p s_q d_arc r_0 δ_arc T₀ : ℝ}
    (hRp_pos : 0 < R_p) (hRq_pos : 0 < R_q) (hrq_pos : 0 < r_q) (hrq_le : r_q ≤ R_q)
    (hsp_pos : 0 < s_p) (hsp_lt : s_p < R_p / 2)
    (hsq_pos : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    (hd_pos : 0 < d_arc) (hd_lt : (11 / 5 : ℝ) * d_arc ≤ R_p)
    (hr0_pos : 0 < r_0) (hr0_lt : r_0 < R_q / 2)
    (hδ_pos : 0 < δ_arc) (hδ_le : δ_arc ≤ min (d_arc / 2) (Real.pi / 4))
    (hcb_p : Metric.closedBall (0 : Euc5) R_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) R_q ⊆ φ_q.target)
    (hφq_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q.symm y) = F q + morseQuad 2 5 y)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) R_p, chartVec φ_p X_cut₀.toFun y = morseGrad2 1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) R_q, chartVec φ_q X_cut₀.toFun y = morseGrad2 2 y)
    {v_p4 : Euc4} (hvp4_norm : ‖v_p4‖ = 1)
    (hconn : ∀ s ∈ Set.Ioo (-δ_arc) δ_arc, ∃ T_hit : ℝ,
      Φ₀ T_hit (φ_p.symm (w2TradeCrossVec d_arc v_p4 s)) =
        φ_q.symm (mkEuc5 (-r_0 * Real.sin s) (r_0 * Real.cos s) 0 0 0)) :
    let v_p : Euc5 := insertCoord (0 : Fin 5) (v_p4, 0)
    let v_q : Euc5 := EuclideanSpace.single (1 : Fin 5) (1 : ℝ)
    ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P 0 = 0 → τ 0 = T₀ → HasFDerivAt P L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ (τ w) (φ_p.symm ((orthoAlignRay5 (1 : Fin 5) v_p).symm (insertCoord (1 : Fin 5) (w, s_p)))) =
          φ_q.symm ((orthoAlignRay5 (1 : Fin 5) v_q).symm (insertCoord (1 : Fin 5) (P w, s_q)))) →
      ∀ w : Euc4, projU4 (1 : Fin 5) w = 0 → projV4 (1 : Fin 5) (L_P w) = 0 → w = 0 := by
  intro v_p v_q P τ L_P r_P hrP hP0 _hτ0 hP_fd hPhit
  have hvp_norm : ‖v_p‖ = 1 := by
    have hsq : ‖v_p‖ ^ 2 = ‖v_p4‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [Fin.sum_univ_succ]
      have h0 : v_p 0 = 0 := insertCoord_apply_same (0 : Fin 5) v_p4 0
      simp only [h0, norm_zero, sq, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : v_p (Fin.succ j) = v_p4 j := insertCoord_apply_succAbove (0 : Fin 5) v_p4 0 j
      rw [hj]
    rw [hvp4_norm] at hsq; nlinarith [norm_nonneg v_p]
  have hvp_block : ∀ i : Fin 5, i.1 < 1 → v_p i = 0 := fun i hi => by
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0; exact insertCoord_apply_same (0 : Fin 5) v_p4 0
  let O_p := orthoAlignRay5 (1 : Fin 5) v_p
  have hOp_vp : O_p.symm (EuclideanSpace.single (1 : Fin 5) (1 : ℝ)) = v_p := by
    have h1 := (orthoAlignRay5_props (1 : Fin 5) true hvp_norm (by simpa using hvp_block)).2.1
    rw [← h1, O_p.symm_apply_apply]
  have hOp_e0 : O_p.symm (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) = EuclideanSpace.single (0 : Fin 5) (1 : ℝ) :=
    orthoAlignRay5_idx1_fix_e0 (insertCoord_apply_same (0 : Fin 5) v_p4 0)
  -- Helper: agreement of `Φ₀` with `morseFlow1` inside `φ_p` and `morseFlow2c` inside `φ_q`:
  have hflow1_agree : ∀ (z : Euc5) (T : ℝ),
      (∀ t ∈ Set.uIcc 0 T, morseFlow1 t z ∈ Metric.ball (0 : Euc5) R_p) →
      Φ₀ T (φ_p.symm z) = φ_p.symm (morseFlow1 T z) := by
    intro z T hball
    let I : Set ℝ := {t : ℝ | morseFlow1 t z ∈ Metric.ball (0 : Euc5) R_p}
    have hI_open : IsOpen I := Metric.isOpen_ball.preimage (continuous_morseFlow1 z)
    have hcurve : X_cut₀.IsIntegralCurve (fun t => φ_p.symm (morseFlow1 t z)) I := by
      have hcont : ContinuousOn (fun t => φ_p.symm (morseFlow1 t z)) I :=
        φ_p.continuousOn_symm.comp (continuous_morseFlow1 z).continuousOn fun t ht =>
          hcb_p (Metric.ball_subset_closedBall ht)
      refine ⟨hcont, fun t ht e he hmem => ?_⟩
      have hcb_t : morseFlow1 t z ∈ Metric.closedBall (0 : Euc5) R_p := Metric.ball_subset_closedBall ht
      have hd_φ : HasDerivAt (fun u => φ_p (φ_p.symm (morseFlow1 u z)))
          (chartVec φ_p X_cut₀.toFun (φ_p (φ_p.symm (morseFlow1 t z)))) t := by
        have hev : (fun u => φ_p (φ_p.symm (morseFlow1 u z))) =ᶠ[𝓝 t] fun u => morseFlow1 u z :=
          Filter.eventually_of_mem (hI_open.mem_nhds ht) fun u hu => φ_p.right_inv (hcb_p (Metric.ball_subset_closedBall hu))
        rw [φ_p.right_inv (hcb_p hcb_t), hφp_X _ hcb_t]
        exact (hasDerivAt_morseFlow1 t z).congr_of_eventuallyEq hev
      exact X_cut₀.hasDerivAt_chart_of_chart hφp_ma he (hcont.continuousAt (hI_open.mem_nhds ht))
        (φ_p.map_target (hcb_p hcb_t)) hmem hd_φ
    have h := w2_flow_agrees_on_segment_5d (X := X_cut₀) (Y := X_cut₀) isOpen_univ (fun _ _ => rfl)
      Φ₀ hΦ₀0 hΦ₀_curve hI_open hcurve hball (fun _ _ => Set.mem_univ _) T Set.right_mem_uIcc
    rwa [morseFlow1_zero] at h
  have hflow2_agree : ∀ (z : Euc5) (T : ℝ),
      (∀ t ∈ Set.uIcc 0 T, morseFlow2c t z ∈ Metric.ball (0 : Euc5) R_q) →
      Φ₀ T (φ_q.symm z) = φ_q.symm (morseFlow2c T z) := by
    intro z T hball
    let I : Set ℝ := {t : ℝ | morseFlow2c t z ∈ Metric.ball (0 : Euc5) R_q}
    have hI_open : IsOpen I := Metric.isOpen_ball.preimage (continuous_morseFlow2c z)
    have hcurve : X_cut₀.IsIntegralCurve (fun t => φ_q.symm (morseFlow2c t z)) I := by
      have hcont : ContinuousOn (fun t => φ_q.symm (morseFlow2c t z)) I :=
        φ_q.continuousOn_symm.comp (continuous_morseFlow2c z).continuousOn fun t ht =>
          hcb_q (Metric.ball_subset_closedBall ht)
      refine ⟨hcont, fun t ht e he hmem => ?_⟩
      have hcb_t : morseFlow2c t z ∈ Metric.closedBall (0 : Euc5) R_q := Metric.ball_subset_closedBall ht
      have hd_φ : HasDerivAt (fun u => φ_q (φ_q.symm (morseFlow2c u z)))
          (chartVec φ_q X_cut₀.toFun (φ_q (φ_q.symm (morseFlow2c t z)))) t := by
        have hev : (fun u => φ_q (φ_q.symm (morseFlow2c u z))) =ᶠ[𝓝 t] fun u => morseFlow2c u z :=
          Filter.eventually_of_mem (hI_open.mem_nhds ht) fun u hu => φ_q.right_inv (hcb_q (Metric.ball_subset_closedBall hu))
        rw [φ_q.right_inv (hcb_q hcb_t), hφq_X _ hcb_t]
        exact (hasDerivAt_morseFlow2c t z).congr_of_eventuallyEq hev
      exact X_cut₀.hasDerivAt_chart_of_chart hφq_ma he (hcont.continuousAt (hI_open.mem_nhds ht))
        (φ_q.map_target (hcb_q hcb_t)) hmem hd_φ
    have h := w2_flow_agrees_on_segment_5d (X := X_cut₀) (Y := X_cut₀) isOpen_univ (fun _ _ => rfl)
      Φ₀ hΦ₀0 hΦ₀_curve hI_open hcurve hball (fun _ _ => Set.mem_univ _) T Set.right_mem_uIcc
    rwa [morseFlow2c_zero] at h
  -- Define the exact arcs `w_arc, p_arc : ℝ → Euc4`:
  let e0_4 : Euc4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  let w_arc : ℝ → Euc4 := fun s => ((s * Real.sqrt (d_arc ^ 2 + s ^ 2)) / s_p) • e0_4
  let p_arc : ℝ → Euc4 := fun s => (-s_q * Real.tan s) • e0_4
  have he04_norm : ‖e0_4‖ = 1 := by simp [e0_4]
  have hw_cont : Continuous w_arc :=
    (((continuous_id.mul (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))).div_const s_p)).smul
      continuous_const
  have hw_0 : w_arc 0 = 0 := by simp [w_arc]
  have hP_cont0 : ContinuousAt P 0 := hP_fd.continuousAt
  -- For all sufficiently small `s`, `P (w_arc s) = p_arc s`!
  have hPw_eq : (P ∘ w_arc) =ᶠ[𝓝 (0 : ℝ)] p_arc := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Set.Ioo (-δ_arc) δ_arc := Ioo_mem_nhds (by linarith) hδ_pos
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), w_arc s ∈ Metric.ball (0 : Euc4) r_P :=
      hw_cont.continuousAt.eventually (by rw [hw_0]; exact Metric.ball_mem_nhds 0 hrP)
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), ‖P (w_arc s)‖ < s_q := by
      have hc : ContinuousAt (fun s => ‖P (w_arc s)‖) 0 :=
        continuous_norm.continuousAt.comp ((by rw [hw_0]; exact hP_cont0 : ContinuousAt P (w_arc 0)).comp hw_cont.continuousAt)
      exact hc.eventually (Iio_mem_nhds (by simp [hw_0, hP0, hsq_pos]))
    have h4 : ∀ᶠ s in 𝓝 (0 : ℝ), |s| * (Real.sqrt (d_arc ^ 2 + s ^ 2) / s_p) < R_p / 4 := by
      have hc : Continuous (fun s : ℝ => |s| * (Real.sqrt (d_arc ^ 2 + s ^ 2) / s_p)) :=
        continuous_abs.mul ((Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).div_const s_p)
      exact hc.continuousAt.eventually (Iio_mem_nhds (by simp; positivity))
    have h5 : ∀ᶠ s in 𝓝 (0 : ℝ), Real.sqrt (d_arc ^ 2 + s ^ 2) < R_p / 2 := by
      have hc : Continuous (fun s : ℝ => Real.sqrt (d_arc ^ 2 + s ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
      have h0 : Real.sqrt (d_arc ^ 2 + 0 ^ 2) < R_p / 2 := by
        rw [zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq hd_pos.le]; linarith
      exact hc.continuousAt.eventually (Iio_mem_nhds h0)
    have h6 : ∀ᶠ s in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < Real.cos s :=
      Real.continuous_cos.continuousAt.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [h1, h2, h3, h4, h5, h6] with s hs_δ hs_rP hs_Pq hs_wp hs_rad hs_cos
    have hcos_pos : 0 < Real.cos s := by linarith
    have hsq_rad_pos : 0 < Real.sqrt (d_arc ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
    -- Step A: `morseFlow1 (t_p s) (w2TradeCrossVec d_arc v_p4 s) = O_p.symm (insertCoord 1 (w_arc s, s_p))`!
    let t_p : ℝ := (1 / 2 : ℝ) * Real.log (s_p / Real.sqrt (d_arc ^ 2 + s ^ 2))
    have hexp_p : Real.exp (2 * t_p) = s_p / Real.sqrt (d_arc ^ 2 + s ^ 2) := by
      dsimp only [t_p]; rw [show 2 * ((1 / 2 : ℝ) * Real.log _) = Real.log _ by ring]
      exact Real.exp_log (div_pos hsp_pos hsq_rad_pos)
    have hexp_pm : Real.exp (-2 * t_p) = Real.sqrt (d_arc ^ 2 + s ^ 2) / s_p := by
      rw [show -2 * t_p = -(2 * t_p) by ring, Real.exp_neg, hexp_p, inv_div]
    have hmf1_eq : ∀ t : ℝ, morseFlow1 t (w2TradeCrossVec d_arc v_p4 s) =
        (s * Real.exp (-2 * t)) • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
        (Real.sqrt (d_arc ^ 2 + s ^ 2) * Real.exp (2 * t)) • v_p := fun t => by
      have hdecomp := w2TradeCrossVec_eq_decomp d_arc v_p4 s
      have h0 : v_p 0 = 0 := insertCoord_apply_same (0 : Fin 5) v_p4 0
      apply euc5_ext <;> simp [morseFlow1, hdecomp, h0, insertCoord_apply_same, EuclideanSpace.single]
      all_goals ring
    have hmf1_tp : morseFlow1 t_p (w2TradeCrossVec d_arc v_p4 s) =
        O_p.symm (insertCoord (1 : Fin 5) (w_arc s, s_p)) := by
      rw [hmf1_eq t_p, hexp_p, hexp_pm, mul_div_cancel₀ _ hsq_rad_pos.ne']
      have hins : insertCoord (1 : Fin 5) (w_arc s, s_p) =
          ((s * Real.sqrt (d_arc ^ 2 + s ^ 2)) / s_p) • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
          s_p • EuclideanSpace.single (1 : Fin 5) (1 : ℝ) := by
        apply euc5_ext
        · have hsucc : (0 : Fin 5) = (1 : Fin 5).succAbove (0 : Fin 4) := by decide
          conv_lhs => rw [hsucc, insertCoord_apply_succAbove]
          simp [w_arc, e0_4, EuclideanSpace.single]
        · rw [insertCoord_apply_same]; simp [EuclideanSpace.single]
        · have hsucc : (2 : Fin 5) = (1 : Fin 5).succAbove (1 : Fin 4) := by decide
          conv_lhs => rw [hsucc, insertCoord_apply_succAbove]
          simp [w_arc, e0_4, EuclideanSpace.single]
        · have hsucc : (3 : Fin 5) = (1 : Fin 5).succAbove (2 : Fin 4) := by decide
          conv_lhs => rw [hsucc, insertCoord_apply_succAbove]
          simp [w_arc, e0_4, EuclideanSpace.single]
        · have hsucc : (4 : Fin 5) = (1 : Fin 5).succAbove (3 : Fin 4) := by decide
          conv_lhs => rw [hsucc, insertCoord_apply_succAbove]
          simp [w_arc, e0_4, EuclideanSpace.single]
      rw [hins, map_add, map_smul, map_smul, hOp_e0, hOp_vp, mul_div_assoc]
    have hmf1_ball : ∀ t ∈ Set.uIcc 0 t_p, morseFlow1 t (w2TradeCrossVec d_arc v_p4 s) ∈ Metric.ball (0 : Euc5) R_p := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right, hmf1_eq t]
      have he1_le : Real.exp (2 * t) ≤ max 1 (s_p / Real.sqrt (d_arc ^ 2 + s ^ 2)) := by
        rcases le_total 0 t_p with hle | hge
        · rw [Set.uIcc_of_le hle] at ht
          exact le_trans (Real.exp_le_exp.mpr (show 2 * t ≤ 2 * t_p by linarith [ht.2]))
            (by rw [hexp_p]; exact le_max_right _ _)
        · rw [Set.uIcc_of_ge hge] at ht
          exact le_trans (Real.exp_le_exp.mpr (show 2 * t ≤ 0 by linarith [ht.2]))
            (by rw [Real.exp_zero]; exact le_max_left _ _)
      have hem1_le : Real.exp (-2 * t) ≤ max 1 (Real.sqrt (d_arc ^ 2 + s ^ 2) / s_p) := by
        rcases le_total 0 t_p with hle | hge
        · rw [Set.uIcc_of_le hle] at ht
          exact le_trans (Real.exp_le_exp.mpr (show -2 * t ≤ 0 by linarith [ht.1]))
            (by rw [Real.exp_zero]; exact le_max_left _ _)
        · rw [Set.uIcc_of_ge hge] at ht
          exact le_trans (Real.exp_le_exp.mpr (show -2 * t ≤ -2 * t_p by linarith [ht.1]))
            (by rw [hexp_pm]; exact le_max_right _ _)
      have hterm1 : |s| * Real.exp (-2 * t) < R_p / 4 := by
        have hle1 : |s| * Real.exp (-2 * t) ≤ |s| * max 1 (Real.sqrt (d_arc ^ 2 + s ^ 2) / s_p) :=
          mul_le_mul_of_nonneg_left hem1_le (abs_nonneg s)
        have hmax : |s| * max 1 (Real.sqrt (d_arc ^ 2 + s ^ 2) / s_p) < R_p / 4 := by
          rcases le_total 1 (Real.sqrt (d_arc ^ 2 + s ^ 2) / s_p) with h1 | h1
          · rw [max_eq_right h1]; exact hs_wp
          · rw [max_eq_left h1, mul_one]
            have habs_s : |s| < δ_arc := abs_lt.mpr hs_δ
            have : δ_arc ≤ d_arc / 2 := le_trans hδ_le (min_le_left _ _)
            linarith
        linarith
      have hterm2 : Real.sqrt (d_arc ^ 2 + s ^ 2) * Real.exp (2 * t) < R_p / 2 := by
        have hle2 : Real.sqrt (d_arc ^ 2 + s ^ 2) * Real.exp (2 * t) ≤
            Real.sqrt (d_arc ^ 2 + s ^ 2) * max 1 (s_p / Real.sqrt (d_arc ^ 2 + s ^ 2)) :=
          mul_le_mul_of_nonneg_left he1_le hsq_rad_pos.le
        rcases le_total 1 (s_p / Real.sqrt (d_arc ^ 2 + s ^ 2)) with h1 | h1
        · rw [max_eq_right h1, mul_div_cancel₀ _ hsq_rad_pos.ne'] at hle2; linarith
        · rw [max_eq_left h1, mul_one] at hle2; linarith
      calc ‖(s * Real.exp (-2 * t)) • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
              (Real.sqrt (d_arc ^ 2 + s ^ 2) * Real.exp (2 * t)) • v_p‖
          ≤ ‖(s * Real.exp (-2 * t)) • EuclideanSpace.single (0 : Fin 5) (1 : ℝ)‖ +
              ‖(Real.sqrt (d_arc ^ 2 + s ^ 2) * Real.exp (2 * t)) • v_p‖ := norm_add_le _ _
        _ = |s| * Real.exp (-2 * t) + Real.sqrt (d_arc ^ 2 + s ^ 2) * Real.exp (2 * t) := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
                abs_of_pos (Real.exp_pos _), abs_of_pos (mul_pos hsq_rad_pos (Real.exp_pos _)),
                hvp_norm, mul_one]
              simp
        _ < R_p := by linarith
    have hΦ_tp : Φ₀ t_p (φ_p.symm (w2TradeCrossVec d_arc v_p4 s)) =
        φ_p.symm (O_p.symm (insertCoord (1 : Fin 5) (w_arc s, s_p))) := by
      rw [hflow1_agree _ t_p hmf1_ball, hmf1_tp]
    -- Step B: `morseFlow2c t_q (-r_0 sin s, r_0 cos s, 0, 0, 0) = insertCoord 1 (p_arc s, s_q)`!
    let z_r0 : Euc5 := mkEuc5 (-r_0 * Real.sin s) (r_0 * Real.cos s) 0 0 0
    let t_q : ℝ := (1 / 2 : ℝ) * Real.log (r_0 * Real.cos s / s_q)
    have hexp_qm : Real.exp (-2 * t_q) = s_q / (r_0 * Real.cos s) := by
      dsimp only [t_q]
      rw [show -2 * ((1 / 2 : ℝ) * Real.log _) = -Real.log _ by ring, Real.exp_neg,
        Real.exp_log (div_pos (mul_pos hr0_pos hcos_pos) hsq_pos), inv_div]
    have hmf2_tq : morseFlow2c t_q z_r0 = insertCoord (1 : Fin 5) (p_arc s, s_q) := by
      apply euc5_ext
      · change (-r_0 * Real.sin s) * Real.exp (-2 * t_q) = _
        have hsucc : (0 : Fin 5) = (1 : Fin 5).succAbove (0 : Fin 4) := by decide
        conv_rhs => rw [hsucc, insertCoord_apply_succAbove]
        have he0 : e0_4 0 = 1 := by simp [e0_4, EuclideanSpace.single]
        rw [hexp_qm]
        simp only [p_arc, PiLp.smul_apply, smul_eq_mul, he0, mul_one, Real.tan_eq_sin_div_cos]
        field_simp [hr0_pos.ne', hcos_pos.ne']
      · change (r_0 * Real.cos s) * Real.exp (-2 * t_q) = _
        rw [insertCoord_apply_same, hexp_qm, mul_div_cancel₀ _ (mul_pos hr0_pos hcos_pos).ne']
      · have hsucc : (2 : Fin 5) = (1 : Fin 5).succAbove (1 : Fin 4) := by decide
        conv_rhs => rw [hsucc, insertCoord_apply_succAbove]
        simp [morseFlow2c, z_r0, p_arc, e0_4, EuclideanSpace.single]
      · have hsucc : (3 : Fin 5) = (1 : Fin 5).succAbove (2 : Fin 4) := by decide
        conv_rhs => rw [hsucc, insertCoord_apply_succAbove]
        simp [morseFlow2c, z_r0, p_arc, e0_4, EuclideanSpace.single]
      · have hsucc : (4 : Fin 5) = (1 : Fin 5).succAbove (3 : Fin 4) := by decide
        conv_rhs => rw [hsucc, insertCoord_apply_succAbove]
        simp [morseFlow2c, z_r0, p_arc, e0_4, EuclideanSpace.single]
    have hmf2_ball : ∀ t ∈ Set.uIcc 0 t_q, morseFlow2c t z_r0 ∈ Metric.ball (0 : Euc5) R_q := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm_sq : ‖morseFlow2c t z_r0‖ ^ 2 = (r_0 * Real.exp (-2 * t)) ^ 2 := by
        rw [norm_sq_euc5]; simp only [morseFlow2c, z_r0, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
        have hcs := Real.sin_sq_add_cos_sq s; nlinarith only [hcs]
      have hnorm_eq : ‖morseFlow2c t z_r0‖ = r_0 * Real.exp (-2 * t) := by
        nlinarith only [hnorm_sq, norm_nonneg (morseFlow2c t z_r0), mul_pos hr0_pos (Real.exp_pos (-2 * t))]
      rw [hnorm_eq]
      have hexp_le : Real.exp (-2 * t) ≤ max 1 (s_q / (r_0 * Real.cos s)) := by
        rcases le_total 0 t_q with hle | hge
        · rw [Set.uIcc_of_le hle] at ht
          exact le_trans (Real.exp_le_exp.mpr (show -2 * t ≤ 0 by linarith [ht.1]))
            (by rw [Real.exp_zero]; exact le_max_left _ _)
        · rw [Set.uIcc_of_ge hge] at ht
          exact le_trans (Real.exp_le_exp.mpr (show -2 * t ≤ -2 * t_q by linarith [ht.1]))
            (by rw [hexp_qm]; exact le_max_right _ _)
      have h1 : r_0 * max 1 (s_q / (r_0 * Real.cos s)) < R_q := by
        rcases le_total 1 (s_q / (r_0 * Real.cos s)) with h | h
        · rw [max_eq_right h, show r_0 * (s_q / (r_0 * Real.cos s)) = s_q / Real.cos s by field_simp [hr0_pos.ne']]
          rw [div_lt_iff₀ hcos_pos]; nlinarith
        · rw [max_eq_left h, mul_one]; linarith
      linarith [mul_le_mul_of_nonneg_left hexp_le hr0_pos.le]
    have hΦ_tq : Φ₀ t_q (φ_q.symm z_r0) = φ_q.symm (insertCoord (1 : Fin 5) (p_arc s, s_q)) := by
      rw [hflow2_agree z_r0 t_q hmf2_ball, hmf2_tq]
    -- Step C: Combine with `hconn s hs_δ` and `hPhit (w_arc s) hs_rP`, then prove `Δ = 0`!
    obtain ⟨T_hit, hThit⟩ := hconn s hs_δ
    let T_arc : ℝ := t_q + T_hit - t_p
    let z₁ : Euc5 := insertCoord (1 : Fin 5) (p_arc s, s_q)
    let z₂ : Euc5 := insertCoord (1 : Fin 5) (P (w_arc s), s_q)
    have hΦ_arc : Φ₀ T_arc (φ_p.symm (O_p.symm (insertCoord (1 : Fin 5) (w_arc s, s_p)))) = φ_q.symm z₁ := by
      rw [← hΦ_tp, hΦ₀_add, show T_arc + t_p = t_q + T_hit by dsimp [T_arc]; ring, ← hΦ₀_add, hThit, hΦ_tq]
    have hΦ_P : Φ₀ (τ (w_arc s)) (φ_p.symm (O_p.symm (insertCoord (1 : Fin 5) (w_arc s, s_p)))) = φ_q.symm z₂ := by
      have h := hPhit (w_arc s) hs_rP
      dsimp only [v_q] at h
      rw [orthoAlignRay5_idx1_e1] at h
      exact h
    let Δ : ℝ := τ (w_arc s) - T_arc
    have hΦ_Δ : Φ₀ Δ (φ_q.symm z₁) = φ_q.symm z₂ := by
      rw [← hΦ_arc, hΦ₀_add, show Δ + T_arc = τ (w_arc s) by dsimp [Δ]; ring, hΦ_P]
    have hz1_norm : ‖z₁‖ < r_q / 2 := by
      have hsq : ‖z₁‖ ^ 2 = (s_q / Real.cos s) ^ 2 := by
        rw [norm_sq_euc5]
        have h0 : z₁ 0 = -s_q * Real.tan s := by
          have hsucc : (0 : Fin 5) = (1 : Fin 5).succAbove (0 : Fin 4) := by decide
          dsimp only [z₁]; rw [hsucc, insertCoord_apply_succAbove]; simp [p_arc, e0_4, EuclideanSpace.single]
        have h1 : z₁ 1 = s_q := insertCoord_apply_same (1 : Fin 5) (p_arc s) s_q
        have h2 : z₁ 2 = 0 := by
          have hsucc : (2 : Fin 5) = (1 : Fin 5).succAbove (1 : Fin 4) := by decide
          dsimp only [z₁]; rw [hsucc, insertCoord_apply_succAbove]; simp [p_arc, e0_4, EuclideanSpace.single]
        have h3 : z₁ 3 = 0 := by
          have hsucc : (3 : Fin 5) = (1 : Fin 5).succAbove (2 : Fin 4) := by decide
          dsimp only [z₁]; rw [hsucc, insertCoord_apply_succAbove]; simp [p_arc, e0_4, EuclideanSpace.single]
        have h4 : z₁ 4 = 0 := by
          have hsucc : (4 : Fin 5) = (1 : Fin 5).succAbove (3 : Fin 4) := by decide
          dsimp only [z₁]; rw [hsucc, insertCoord_apply_succAbove]; simp [p_arc, e0_4, EuclideanSpace.single]
        rw [h0, h1, h2, h3, h4, Real.tan_eq_sin_div_cos]
        have hcs := Real.sin_sq_add_cos_sq s
        field_simp [hcos_pos.ne']; nlinarith
      have hlt : s_q / Real.cos s < r_q / 2 := by rw [div_lt_iff₀ hcos_pos]; nlinarith
      nlinarith [norm_nonneg z₁, div_pos hsq_pos hcos_pos]
    have hz2_norm : ‖z₂‖ < r_q / 2 := by
      have h1 : ‖z₂‖ ≤ ‖P (w_arc s)‖ + |s_q| := norm_insertCoord_le (1 : Fin 5) (P (w_arc s)) s_q
      rw [abs_of_pos hsq_pos] at h1; linarith
    have hz1_stable : ∀ i : Fin 5, 2 ≤ i.1 → z₁ i = 0 := fun i hi => by
      fin_cases i
      · simp at hi
      · simp at hi
      · change z₁ (2 : Fin 5) = 0
        have hsucc : (2 : Fin 5) = (1 : Fin 5).succAbove (1 : Fin 4) := by decide
        dsimp only [z₁]; rw [hsucc, insertCoord_apply_succAbove]; simp [p_arc, e0_4, EuclideanSpace.single]
      · change z₁ (3 : Fin 5) = 0
        have hsucc : (3 : Fin 5) = (1 : Fin 5).succAbove (2 : Fin 4) := by decide
        dsimp only [z₁]; rw [hsucc, insertCoord_apply_succAbove]; simp [p_arc, e0_4, EuclideanSpace.single]
      · change z₁ (4 : Fin 5) = 0
        have hsucc : (4 : Fin 5) = (1 : Fin 5).succAbove (3 : Fin 4) := by decide
        dsimp only [z₁]; rw [hsucc, insertCoord_apply_succAbove]; simp [p_arc, e0_4, EuclideanSpace.single]
    have hΔ0 : Δ = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hΔ_neg | hΔ_pos
      · -- Case `Δ < 0`: set `T := -Δ > 0`, so `Φ₀ T (φ_q.symm z₂) = φ_q.symm z₁`.
        -- Prove `∀ t ∈ [0, T], ‖morseFlow2c t z₂‖ < 3 * r_q / 4` by contradiction on the first hitting time!
        let T : ℝ := -Δ
        have hT_pos : 0 < T := by dsimp [T]; linarith
        have hΦT : Φ₀ T (φ_q.symm z₂) = φ_q.symm z₁ := by
          rw [← hΦ_Δ, hΦ₀_add, show T + Δ = 0 by dsimp [T]; ring, hΦ₀0]
        have hFz1_lt : F (φ_q.symm z₁) < F q := by
          have hz1_cb : z₁ ∈ Metric.closedBall (0 : Euc5) r_q := by
            rw [Metric.mem_closedBall, dist_zero_right]; linarith
          rw [hφq_F z₁ hz1_cb, morseQuad2c_eq_sub]
          have hv0 : morseV2c z₁ = 0 := by
            unfold morseV2c; rw [hz1_stable 2 (by decide), hz1_stable 3 (by decide), hz1_stable 4 (by decide)]; ring
          have hu_pos : 0 < morseU2c z₁ := by
            unfold morseU2c; have h1 : z₁ 1 = s_q := insertCoord_apply_same (1 : Fin 5) (p_arc s) s_q
            rw [h1]; nlinarith [sq_nonneg (z₁ 0)]
          linarith
        have hstay : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖morseFlow2c t z₂‖ < 3 * r_q / 4 := by
          by_contra hnot; push Not at hnot
          let S_bad : Set ℝ := Set.Icc 0 T ∩ {t : ℝ | 3 * r_q / 4 ≤ ‖morseFlow2c t z₂‖}
          have hSbad_cpt : IsCompact S_bad :=
            isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_norm.comp (continuous_morseFlow2c z₂)))
          obtain ⟨t₀, ht₀S, ht₀_min⟩ := hSbad_cpt.exists_isMinOn hnot continuousOn_id
          have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀S.1.1 fun h0 => by
            have hge : 3 * r_q / 4 ≤ ‖morseFlow2c t₀ z₂‖ := ht₀S.2
            rw [← h0, morseFlow2c_zero] at hge; linarith
          have ht₀_eq : ‖morseFlow2c t₀ z₂‖ = 3 * r_q / 4 := by
            refine le_antisymm ?_ ht₀S.2
            have hseq : ∀ n : ℕ, ‖morseFlow2c (t₀ - t₀ / ((n : ℝ) + 1)) z₂‖ < 3 * r_q / 4 := fun n => by
              by_contra hge; push Not at hge
              have hge0 : 0 ≤ t₀ - t₀ / ((n : ℝ) + 1) := by
                have := div_le_self ht₀_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1); linarith
              have hleT : t₀ - t₀ / ((n : ℝ) + 1) ≤ T := by
                have : 0 < t₀ / ((n : ℝ) + 1) := div_pos ht₀_pos (by positivity); linarith [ht₀S.1.2]
              have hle_min : t₀ ≤ t₀ - t₀ / ((n : ℝ) + 1) := ht₀_min ⟨⟨hge0, hleT⟩, hge⟩
              have hpos : 0 < t₀ / ((n : ℝ) + 1) := div_pos ht₀_pos (by positivity)
              linarith
            have hlim : Tendsto (fun n : ℕ => ‖morseFlow2c (t₀ - t₀ / ((n : ℝ) + 1)) z₂‖) atTop
                (𝓝 ‖morseFlow2c t₀ z₂‖) := by
              have hlt : Tendsto (fun n : ℕ => t₀ - t₀ / ((n : ℝ) + 1)) atTop (𝓝 t₀) := by
                have h1 : Tendsto (fun n : ℕ => t₀ * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (t₀ * 0)) :=
                  tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t₀
                simpa only [mul_zero, sub_zero, mul_one_div] using tendsto_const_nhds.sub h1
              exact (continuous_norm.comp (continuous_morseFlow2c z₂)).continuousAt.tendsto.comp hlt
            exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n => (hseq n).le)
          have hball_t0 : ∀ t ∈ Set.uIcc 0 t₀, morseFlow2c t z₂ ∈ Metric.ball (0 : Euc5) R_q := fun t ht => by
            rw [Set.uIcc_of_le ht₀_pos.le] at ht
            rw [Metric.mem_ball, dist_zero_right]
            by_cases hteq : t = t₀
            · rw [hteq, ht₀_eq]; linarith
            · have hlt : ‖morseFlow2c t z₂‖ < 3 * r_q / 4 := by
                by_contra hge; push Not at hge
                have := ht₀_min ⟨⟨ht.1, le_trans ht.2 ht₀S.1.2⟩, hge⟩
                exact hteq (le_antisymm ht.2 this)
              linarith
          have hΦt0 : Φ₀ t₀ (φ_q.symm z₂) = φ_q.symm (morseFlow2c t₀ z₂) := hflow2_agree z₂ t₀ hball_t0
          have hFt0_lt : F (φ_q.symm (morseFlow2c t₀ z₂)) < F q := by
            rw [← hΦt0]
            calc F (Φ₀ t₀ (φ_q.symm z₂)) ≤ F (Φ₀ T (φ_q.symm z₂)) := hmono _ ht₀S.1.2
              _ = F (φ_q.symm z₁) := by rw [hΦT]
              _ < F q := hFz1_lt
          have ht0_cb : morseFlow2c t₀ z₂ ∈ Metric.closedBall (0 : Euc5) r_q := by
            rw [Metric.mem_closedBall, dist_zero_right, ht₀_eq]; linarith
          rw [hφq_F _ ht0_cb, morseQuad2c_eq_sub] at hFt0_lt
          have hV_lt_U : morseV2c (morseFlow2c t₀ z₂) < morseU2c (morseFlow2c t₀ z₂) := by linarith
          have hU_le : morseU2c (morseFlow2c t₀ z₂) ≤ r_q ^ 2 / 4 := by
            rw [morseU2c_morseFlow2c]
            have hexp1 : Real.exp (-4 * t₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hUz2 : morseU2c z₂ ≤ ‖z₂‖ ^ 2 := by
              rw [norm_sq_eq_morseU2c_add_V2c]; unfold morseV2c; linarith [sq_nonneg (z₂ 2), sq_nonneg (z₂ 3), sq_nonneg (z₂ 4)]
            have hUz2_nn : 0 ≤ morseU2c z₂ := by unfold morseU2c; positivity
            nlinarith [norm_nonneg z₂]
          have hsq := norm_sq_eq_morseU2c_add_V2c (morseFlow2c t₀ z₂)
          rw [ht₀_eq] at hsq; nlinarith
        have hΦT_eq : Φ₀ T (φ_q.symm z₂) = φ_q.symm (morseFlow2c T z₂) :=
          hflow2_agree z₂ T fun t ht => by
            rw [Set.uIcc_of_le hT_pos.le] at ht
            rw [Metric.mem_ball, dist_zero_right]; linarith [hstay t ht]
        rw [hΦT] at hΦT_eq
        have hzinj : z₁ = morseFlow2c T z₂ :=
          φ_q.symm.injOn (hcb_q (by rw [Metric.mem_closedBall, dist_zero_right]; linarith))
            (hcb_q (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hstay T ⟨hT_pos.le, le_rfl⟩])) hΦT_eq
        have h1_eq := congrArg (fun u : Euc5 => u 1) hzinj
        have hz1_1 : z₁ 1 = s_q := insertCoord_apply_same (1 : Fin 5) (p_arc s) s_q
        have hz2_1 : z₂ 1 = s_q := insertCoord_apply_same (1 : Fin 5) (P (w_arc s)) s_q
        change z₁ 1 = z₂ 1 * Real.exp (-2 * T) at h1_eq
        rw [hz1_1, hz2_1] at h1_eq
        have hexp_lt : Real.exp (-2 * T) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        nlinarith
      · -- Case `Δ > 0`: `z₁` is in the exact stable subspace, so `morseFlow2c t z₁ = e^{-2t} • z₁` stays in `ball 0 R_q`!
        have hball_Δ : ∀ t ∈ Set.uIcc 0 Δ, morseFlow2c t z₁ ∈ Metric.ball (0 : Euc5) R_q := fun t ht => by
          rw [Set.uIcc_of_le hΔ_pos.le] at ht
          have heq : morseFlow2c t z₁ = Real.exp (-2 * t) • z₁ := by
            apply euc5_ext
            · simp [morseFlow2c, mul_comm]
            · simp [morseFlow2c, mul_comm]
            · simp [morseFlow2c, hz1_stable 2 (by decide)]
            · simp [morseFlow2c, hz1_stable 3 (by decide)]
            · simp [morseFlow2c, hz1_stable 4 (by decide)]
          rw [heq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
          nlinarith [norm_nonneg z₁]
        have hΦΔ_eq : Φ₀ Δ (φ_q.symm z₁) = φ_q.symm (morseFlow2c Δ z₁) := hflow2_agree z₁ Δ hball_Δ
        rw [hΦ_Δ] at hΦΔ_eq
        have hzinj : z₂ = morseFlow2c Δ z₁ :=
          φ_q.symm.injOn (hcb_q (by rw [Metric.mem_closedBall, dist_zero_right]; linarith))
            (hcb_q (Metric.ball_subset_closedBall (hball_Δ Δ Set.right_mem_uIcc))) hΦΔ_eq
        have h1_eq := congrArg (fun u : Euc5 => u 1) hzinj
        have hz1_1 : z₁ 1 = s_q := insertCoord_apply_same (1 : Fin 5) (p_arc s) s_q
        have hz2_1 : z₂ 1 = s_q := insertCoord_apply_same (1 : Fin 5) (P (w_arc s)) s_q
        change z₂ 1 = z₁ 1 * Real.exp (-2 * Δ) at h1_eq
        rw [hz1_1, hz2_1] at h1_eq
        have hexp_lt : Real.exp (-2 * Δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        nlinarith
    rw [hΔ0, hΦ₀0] at hΦ_Δ
    have hzinj : z₁ = z₂ :=
      φ_q.symm.injOn (hcb_q (by rw [Metric.mem_closedBall, dist_zero_right]; linarith))
        (hcb_q (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)) hΦ_Δ
    have hdrop := congrArg (dropCoord (1 : Fin 5)) hzinj
    change (P (w_arc s)) = p_arc s
    simpa only [z₁, z₂, dropCoord_insertCoord] using hdrop.symm
  -- Step D: Differentiate `P ∘ w_arc =ᶠ[𝓝 0] p_arc` at `0`!
  have hd_w : HasDerivAt w_arc ((d_arc / s_p) • e0_4) 0 := by
    have hsqrt_diff : DifferentiableAt ℝ (fun s : ℝ => Real.sqrt (d_arc ^ 2 + s ^ 2)) 0 :=
      (Real.hasDerivAt_sqrt (by positivity)).differentiableAt.comp 0
        ((differentiableAt_const _).add ((differentiableAt_id).pow 2))
    have hmul := (hasDerivAt_id (0 : ℝ)).mul hsqrt_diff.hasDerivAt
    have hdiv := hmul.div_const s_p
    dsimp only [id_eq] at hdiv
    have hval : (1 * Real.sqrt (d_arc ^ 2 + 0 ^ 2) + 0 * deriv (fun s : ℝ => Real.sqrt (d_arc ^ 2 + s ^ 2)) 0) / s_p =
        d_arc / s_p := by
      rw [zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_mul, add_zero, one_mul, Real.sqrt_sq hd_pos.le]
    rw [hval] at hdiv
    simpa only [w_arc, Pi.mul_apply, id_eq] using hdiv.smul_const e0_4
  have hd_p : HasDerivAt p_arc ((-s_q) • e0_4) 0 := by
    have htan : HasDerivAt Real.tan (1 / Real.cos 0 ^ 2) 0 := Real.hasDerivAt_tan (by simp)
    have hmul := htan.const_mul (-s_q)
    have hval : (-s_q) * (1 / Real.cos 0 ^ 2) = -s_q := by simp
    rw [hval] at hmul
    exact hmul.smul_const e0_4
  have hd_comp : HasDerivAt (P ∘ w_arc) (L_P ((d_arc / s_p) • e0_4)) 0 := by
    have hP_at : HasFDerivAt P L_P.toContinuousLinearMap (w_arc 0) := by rwa [hw_0]
    exact hP_at.comp_hasDerivAt 0 hd_w
  have hLP_eq : L_P ((d_arc / s_p) • e0_4) = (-s_q) • e0_4 :=
    (hd_comp.congr_of_eventuallyEq hPw_eq.symm).unique hd_p
  -- Step E: Conclude `projU4 1 w = 0 ∧ projV4 1 (L_P w) = 0 → w = 0`!
  intro w hwU hwV
  have hw0 : w 0 = 0 := by
    have h := congrArg (fun u : Euc4 => u 0) hwU
    simpa [projU4_apply] using h
  have hLP_col : L_P w = (L_P w 0) • e0_4 := by
    ext i; fin_cases i
    · simp [e0_4, EuclideanSpace.single]
    · have h := congrArg (fun u : Euc4 => u 1) hwV; simpa [projV4_apply, e0_4, EuclideanSpace.single] using h
    · have h := congrArg (fun u : Euc4 => u 2) hwV; simpa [projV4_apply, e0_4, EuclideanSpace.single] using h
    · have h := congrArg (fun u : Euc4 => u 3) hwV; simpa [projV4_apply, e0_4, EuclideanSpace.single] using h
  let a : ℝ := -(L_P w 0) / s_q
  have hker : L_P (w - a • ((d_arc / s_p) • e0_4)) = 0 := by
    rw [map_sub, map_smul, hLP_eq, hLP_col, smul_smul]
    have hcoeff : a * (-s_q) = L_P w 0 := by dsimp [a]; field_simp [hsq_pos.ne']
    rw [hcoeff, sub_self]
  have hw_eq : w = a • ((d_arc / s_p) • e0_4) := sub_eq_zero.mp (L_P.injective (by rw [hker, map_zero]))
  have ha0 : a = 0 := by
    have h0 := congrArg (fun u : Euc4 => u 0) hw_eq
    have he0 : e0_4 0 = 1 := by simp [e0_4, EuclideanSpace.single]
    rw [hw0] at h0
    simp only [PiLp.smul_apply, smul_eq_mul, he0, mul_one] at h0
    have hpos : 0 < d_arc / s_p := div_pos hd_pos hsp_pos
    rcases mul_eq_zero.mp h0.symm with ha | hd0
    · exact ha
    · exact absurd hd0 hpos.ne'
  rw [hw_eq, ha0, zero_smul]

end CrossingArcTransversality

/-! ## Part 4 — Single Already-Lowered Pair Cancellation Inside Its Private Box (`w2_swarm_single_pair_cancel_5d`) -/

section SinglePairCancel

set_option maxHeartbeats 3000000 in
/-- **Single Already-Lowered Pair Cancellation (`w2_swarm_single_pair_cancel_5d`)**:
Given an already-lowered adjacent pair `(p, q)` (`k = 1`, `a_box < F₂ p < F₂ q < b_box`) sitting
alone inside its private open box `W₀ := {a_box - δ_b < F₂ < b_box + δ_b ∧ A_c < r_sm < B_c}`,
with a compact cutoff flow `(X_cut₀, Φ₀)` agreeing with `X` on a large box containing `W₀` and the
connecting trajectories:
1. certifies all four Morse sphere transits via `w2_raw_adjacent_pair_sphere_transits_5d`,
2. certifies transversality via `w2_swarm_transversality_idx12_5d`,
3. runs `w2_exists_local_milnor_cancellation_rotated_preserving_field_5d`, and
4. certifies `a_box ≤ F_new x ≤ b_box` on `K_supp` via `w2_swarm_compact_tube_height_bounds`! -/
theorem w2_swarm_single_pair_cancel_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F F₂ r_sm : M → ℝ} (_hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hF₂ : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F₂)
    (hF₂_morse : IsMorse 5 F₂)
    (hr_sm : Continuous r_sm)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x, 0 ≤ X.lieDeriv F₂ x)
    (hX_pos : ∀ x, 0 < X.lieDeriv F₂ x ↔ ¬ IsCriticalPt 5 F₂ x)
    {R_old D_q a_anc A_c B_c a_box b_box δ_b : ℝ}
    (hRold_nn : 0 ≤ R_old) (_hDq_nn : 0 ≤ D_q)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R_old)
    (hAc_lt : A_c + 1 < a_anc - (D_q + R_old + 1))
    (hBc_gt : a_anc + (D_q + R_old + 1) < B_c - 1)
    (hBc_le : B_c ≤ a_anc + D_q + R_old + 6)
    (hδb_pos : 0 < δ_b)
    (hF₂_lo_eq : ∀ x, F x ≤ 0.45 → F₂ x = F x)
    (_hF₂_hi_eq : ∀ x, 2.50 ≤ F x → F₂ x = F x)
    (hF₂_box_in_F : ∀ x, a_box - δ_b ≤ F₂ x → F₂ x ≤ b_box + δ_b → 0.45 ≤ F x ∧ F x ≤ 2.50)
    (hK_slab_cpt : IsCompact {x : M | 0.35 ≤ F x ∧ F x ≤ 2.65 ∧ r_sm x ≤ a_anc + D_q + R_old + 6})
    (hU_slab_open : IsOpen {x : M | 0.30 < F x ∧ F x < 2.70 ∧ r_sm x < a_anc + D_q + R_old + 7})
    (hF₂_box_ge : 0.48 < a_box - δ_b)
    (hF₂_box_le : b_box + δ_b < 1.00)
    {p q : M} (_hp_crit : IsCriticalPt 5 F₂ p) (_hq_crit : IsCriticalPt 5 F₂ q) (hpq_ne : p ≠ q)
    (hp_F₂ : a_box < F₂ p) (hF₂_pq : F₂ p < F₂ q) (hq_F₂ : F₂ q < b_box)
    (hp_rad : r_sm p = a_anc) (hq_rad : |r_sm q - a_anc| ≤ D_q)
    (honly_crit : ∀ z : M, a_box - δ_b < F₂ z → F₂ z < b_box + δ_b →
      A_c < r_sm z → r_sm z < B_c → IsCriticalPt 5 F₂ z → z = p ∨ z = q)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R_p R_q d_arc r_0 δ_arc : ℝ}
    (hRp_pos : 0 < R_p) (hRq_pos : 0 < R_q)
    (hd_pos : 0 < d_arc) (hd_lt : (11 / 5 : ℝ) * d_arc ≤ R_p)
    (hr0_pos : 0 < r_0) (hr0_lt : 4 * r_0 < R_q)
    (hδ_pos : 0 < δ_arc) (hδ_le : δ_arc ≤ min (d_arc / 2) (Real.pi / 4))
    (hcb_p : Metric.closedBall (0 : Euc5) R_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) R_q ⊆ φ_q.target)
    (hp_zero : φ_p.symm 0 = p) (hq_zero : φ_q.symm 0 = q)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) R_p, chartVec φ_p X.toFun y = morseGrad2 1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) R_q, chartVec φ_q X.toFun y = morseGrad2 2 y)
    (hφp_F_orig : ∀ y ∈ Metric.closedBall (0 : Euc5) R_p, F (φ_p.symm y) = F p + morseQuad 1 5 y)
    (hφq_F_orig : ∀ y ∈ Metric.closedBall (0 : Euc5) R_q, F (φ_q.symm y) = F q + morseQuad 2 5 y)
    (_hp_F_orig : F p = 1) (_hq_F_orig : F q ∈ Set.Ioo (2.35 : ℝ) (2.49 : ℝ))
    (hF₂_ev_p : F₂ =ᶠ[𝓝 p] fun w => F w + (F₂ p - F p))
    (hF₂_ev_q : F₂ =ᶠ[𝓝 q] fun w => F w + (F₂ q - F q))
    (hφp_rad : ∀ y ∈ Metric.closedBall (0 : Euc5) R_p, |r_sm (φ_p.symm y) - a_anc| ≤ D_q + 1 / 2)
    (hφq_rad : ∀ y ∈ Metric.closedBall (0 : Euc5) R_q, |r_sm (φ_q.symm y) - a_anc| ≤ D_q + 1 / 2)
    (hφp_F_slab : ∀ y ∈ Metric.closedBall (0 : Euc5) R_p, 0.40 ≤ F (φ_p.symm y) ∧ F (φ_p.symm y) ≤ 2.60)
    (hφq_F_slab : ∀ y ∈ Metric.closedBall (0 : Euc5) R_q, 0.40 ≤ F (φ_q.symm y) ∧ F (φ_q.symm y) ≤ 2.60)
    {v_p4 : Euc4} (hvp4_norm : ‖v_p4‖ = 1)
    (hconn_arc : ∀ s ∈ Set.Ioo (-δ_arc) δ_arc, ∃ (T_hit : ℝ) (α : ℝ → M) (I : Set ℝ),
      0 < T_hit ∧ IsOpen I ∧ Set.Icc 0 T_hit ⊆ I ∧ X.IsIntegralCurve α I ∧
      α 0 = φ_p.symm (w2TradeCrossVec d_arc v_p4 s) ∧
      α T_hit = φ_q.symm (mkEuc5 (-r_0 * Real.sin s) (r_0 * Real.cos s) 0 0 0) ∧
      ∀ t ∈ Set.Icc 0 T_hit, 0.40 ≤ F (α t) ∧ F (α t) ≤ 2.60)
    (hcirc_esc : ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), ∃ (T_esc : ℝ) (β : ℝ → M) (I : Set ℝ),
      0 < T_esc ∧ IsOpen I ∧ Set.Icc (-T_esc) 0 ⊆ I ∧ X.IsIntegralCurve β I ∧
      β 0 = φ_q.symm (mkEuc5 (-r_0 * Real.sin θ) (r_0 * Real.cos θ) 0 0 0) ∧
      F (β (-T_esc)) = 0.40 ∧
      ∀ t ∈ Set.Icc (-T_esc) 0, 0.40 ≤ F (β t) ∧ F (β t) ≤ 2.60) :
    let W₀ : Set M := {x : M | a_box - δ_b < F₂ x ∧ F₂ x < b_box + δ_b ∧ A_c < r_sm x ∧ r_sm x < B_c}
    ∃ (F_new : M → ℝ) (X_new : SmoothVectorField 5 M) (K_supp : Set M),
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new ∧
      IsCompact K_supp ∧
      K_supp ⊆ W₀ ∧
      K_supp ⊆ {x : M | a_box < F₂ x ∧ F₂ x < b_box} ∧
      (∀ x ∈ K_supp, a_box ≤ F_new x ∧ F_new x ≤ b_box) ∧
      (∀ x ∉ K_supp, F_new x = F₂ x) ∧
      (∀ x ∉ K_supp, X_new.toFun x = X.toFun x) ∧
      (∀ x ∈ W₀, 0 < X_new.lieDeriv F_new x) ∧
      (∀ x ∈ W₀, ¬ IsCriticalPt 5 F_new x) ∧
      (∀ x ∉ K_supp, X_new.lieDeriv F_new x = X.lieDeriv F₂ x) ∧
      (∀ x : M, 0 ≤ X_new.lieDeriv F_new x) ∧
      (∀ x : M, 0 < X_new.lieDeriv F_new x ↔ ¬ IsCriticalPt 5 F_new x) ∧
      IsMorse 5 F_new := by
  classical
  intro W₀
  have hW₀_open : IsOpen W₀ :=
    (isOpen_lt continuous_const hF₂.continuous).inter
      ((isOpen_lt hF₂.continuous continuous_const).inter
        ((isOpen_lt continuous_const hr_sm).inter (isOpen_lt hr_sm continuous_const)))
  -- Build a single compact cutoff flow `(X_cut₀, Φ₀)` agreeing with `X` on the whole slab `K_slab`!
  let K_slab : Set M := {x : M | 0.35 ≤ F x ∧ F x ≤ 2.65 ∧ r_sm x ≤ a_anc + D_q + R_old + 6}
  let U_slab : Set M := {x : M | 0.30 < F x ∧ F x < 2.70 ∧ r_sm x < a_anc + D_q + R_old + 7}
  have hKslab_sub : K_slab ⊆ U_slab := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2]⟩
  obtain ⟨X_cut₀, W_cut, K_cut₀, Φ₀, hWcut_open, hKslab_Wcut, _, hKcut₀_cpt, _, hXcut_Wcut, hXcut_van,
    ⟨η_c, _, hηc_Icc, hXcut_smul⟩, hΦ₀0, hΦ₀_add, hΦ₀_sm, hΦ₀_curve⟩ :=
    exists_w2_compact_cutoff_flow_5d X hK_slab_cpt hU_slab_open hKslab_sub
  have hXcut_nn : ∀ x, 0 ≤ X_cut₀.lieDeriv F₂ x := fun x => by
    unfold SmoothVectorField.lieDeriv; rw [hXcut_smul x, map_smul, smul_eq_mul]
    exact mul_nonneg (hηc_Icc x).1 (hX_nn x)
  have hmono : ∀ x, Monotone (fun t => F₂ (Φ₀ t x)) := fun x =>
    monotone_of_deriv_nonneg
      (fun t => ((hΦ₀_curve x).hasDerivAt_comp isOpen_univ hF₂ (Set.mem_univ t)).differentiableAt)
      (fun t => by
        rw [((hΦ₀_curve x).hasDerivAt_comp isOpen_univ hF₂ (Set.mem_univ t)).deriv]
        exact hXcut_nn (Φ₀ t x))
  have hW₀_Kslab : W₀ ⊆ K_slab := fun x hx => by
    have hF_in := hF₂_box_in_F x hx.1.le hx.2.1.le
    refine ⟨by linarith [hF_in.1], by linarith [hF_in.2], by linarith [hx.2.2.2, hBc_le]⟩
  have hXcut_W₀ : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x := fun x hx => hXcut_Wcut x (hKslab_Wcut (hW₀_Kslab hx))
  have hφp_Kslab : ∀ y ∈ Metric.closedBall (0 : Euc5) R_p, φ_p.symm y ∈ K_slab := fun y hy =>
    ⟨by linarith [(hφp_F_slab y hy).1], by linarith [(hφp_F_slab y hy).2],
     by have := (abs_le.mp (hφp_rad y hy)).2; linarith⟩
  have hφq_Kslab : ∀ y ∈ Metric.closedBall (0 : Euc5) R_q, φ_q.symm y ∈ K_slab := fun y hy =>
    ⟨by linarith [(hφq_F_slab y hy).1], by linarith [(hφq_F_slab y hy).2],
     by have := (abs_le.mp (hφq_rad y hy)).2; linarith⟩
  have hφp_Xcut : ∀ y ∈ Metric.closedBall (0 : Euc5) R_p, chartVec φ_p X_cut₀.toFun y = morseGrad2 1 y := fun y hy => by
    unfold chartVec
    rw [hXcut_Wcut (φ_p.symm y) (hKslab_Wcut (hφp_Kslab y hy))]
    exact hφp_X y hy
  have hφq_Xcut : ∀ y ∈ Metric.closedBall (0 : Euc5) R_q, chartVec φ_q X_cut₀.toFun y = morseGrad2 2 y := fun y hy => by
    unfold chartVec
    rw [hXcut_Wcut (φ_q.symm y) (hKslab_Wcut (hφq_Kslab y hy))]
    exact hφq_X y hy
  -- Shrink radii `r_p ≤ R_p`, `r_q ≤ R_q` so Morse balls sit inside `W₀`, are disjoint, and satisfy exact `F₂` formula!
  have hp_W₀ : p ∈ W₀ := ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hq_W₀ : q ∈ W₀ := by
    have hq_r := abs_le.mp hq_rad
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hcont_p : ContinuousAt φ_p.symm 0 :=
    φ_p.continuousOn_symm.continuousAt (φ_p.open_target.mem_nhds (hcb_p (Metric.mem_closedBall_self hRp_pos.le)))
  have hcont_q : ContinuousAt φ_q.symm 0 :=
    φ_q.continuousOn_symm.continuousAt (φ_q.open_target.mem_nhds (hcb_q (Metric.mem_closedBall_self hRq_pos.le)))
  have hev_p : ∀ᶠ y in 𝓝 (0 : Euc5), φ_p.symm y ∈ W₀ ∧ F₂ (φ_p.symm y) = F (φ_p.symm y) + (F₂ p - F p) := by
    have h1 : ∀ᶠ w in 𝓝 (φ_p.symm 0), w ∈ W₀ ∧ F₂ w = F w + (F₂ p - F p) := by
      rw [hp_zero]; exact Filter.inter_mem (hW₀_open.mem_nhds hp_W₀) hF₂_ev_p
    exact hcont_p.eventually h1
  have hev_q : ∀ᶠ y in 𝓝 (0 : Euc5), φ_q.symm y ∈ W₀ ∧ F₂ (φ_q.symm y) = F (φ_q.symm y) + (F₂ q - F q) := by
    have h1 : ∀ᶠ w in 𝓝 (φ_q.symm 0), w ∈ W₀ ∧ F₂ w = F w + (F₂ q - F q) := by
      rw [hq_zero]; exact Filter.inter_mem (hW₀_open.mem_nhds hq_W₀) hF₂_ev_q
    exact hcont_q.eventually h1
  obtain ⟨ρ_p, hρp_pos, hρp_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev_p
  obtain ⟨ρ_q, hρq_pos, hρq_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev_q
  let gap_F : ℝ := min (min (F₂ p - a_box) (b_box - F₂ q)) ((F₂ q - F₂ p) / 3)
  have hgapF_pos : 0 < gap_F := by dsimp [gap_F]; positivity
  let r_p : ℝ := min (min (R_p / 2) (ρ_p / 2)) (Real.sqrt (gap_F / 2))
  let r_q : ℝ := min (min (R_q / 2) (ρ_q / 2)) (Real.sqrt (gap_F / 2))
  have hrp_pos : 0 < r_p := by dsimp [r_p]; positivity
  have hrq_pos : 0 < r_q := by dsimp [r_q]; positivity
  have hrp_le_Rp : r_p ≤ R_p := le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hrq_le_Rq : r_q ≤ R_q := le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hrp_lt_ρp : r_p < ρ_p := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hrq_lt_ρq : r_q < ρ_q := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hrp_sq : r_p ^ 2 ≤ gap_F / 2 := by
    have hle : r_p ≤ Real.sqrt (gap_F / 2) := min_le_right _ _
    have hsq := mul_self_le_mul_self hrp_pos.le hle
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at hsq
  have hrq_sq : r_q ^ 2 ≤ gap_F / 2 := by
    have hle : r_q ≤ Real.sqrt (gap_F / 2) := min_le_right _ _
    have hsq := mul_self_le_mul_self hrq_pos.le hle
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at hsq
  have hFa_p : a_box < F₂ p - r_p ^ 2 := by
    have : gap_F ≤ F₂ p - a_box := le_trans (min_le_left _ _) (min_le_left _ _); linarith
  have hFpq_lt : F₂ p + r_p ^ 2 < F₂ q - r_q ^ 2 := by
    have : gap_F ≤ (F₂ q - F₂ p) / 3 := min_le_right _ _; linarith
  have hFq_b : F₂ q + r_q ^ 2 < b_box := by
    have : gap_F ≤ b_box - F₂ q := le_trans (min_le_left _ _) (min_le_right _ _); linarith
  have hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀ := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hρp_sub y (Metric.closedBall_subset_ball hrp_lt_ρp hy)).1
  have hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀ := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hρq_sub y (Metric.closedBall_subset_ball hrq_lt_ρq hy)).1
  have hφp_F₂ : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, F₂ (φ_p.symm y) = F₂ p + morseQuad 1 5 y := fun y hy => by
    rw [(hρp_sub y (Metric.closedBall_subset_ball hrp_lt_ρp hy)).2,
      hφp_F_orig y (Metric.closedBall_subset_closedBall hrp_le_Rp hy)]; ring
  have hφq_F₂ : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F₂ (φ_q.symm y) = F₂ q + morseQuad 2 5 y := fun y hy => by
    rw [(hρq_sub y (Metric.closedBall_subset_ball hrq_lt_ρq hy)).2,
      hφq_F_orig y (Metric.closedBall_subset_closedBall hrq_le_Rq hy)]; ring
  have hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q) := by
    rw [Set.disjoint_left]
    rintro x ⟨yp, hyp, rfl⟩ ⟨yq, hyq, hEq⟩
    have h1 := hφp_F₂ yp hyp
    have h2 := hφq_F₂ yq hyq
    have hmq1 : morseQuad 1 5 yp ≤ r_p ^ 2 := by
      rw [morseQuad1_eq_sub]; unfold morseU1 morseV1
      have hsq : ‖yp‖ ^ 2 ≤ r_p ^ 2 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hyp; nlinarith [norm_nonneg yp]
      rw [norm_sq_euc5] at hsq; nlinarith [sq_nonneg (yp 0)]
    have hmq2 : -(r_q ^ 2) ≤ morseQuad 2 5 yq := by
      rw [morseQuad2c_eq_sub]; unfold morseU2c morseV2c
      have hsq : ‖yq‖ ^ 2 ≤ r_q ^ 2 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hyq; nlinarith [norm_nonneg yq]
      rw [norm_sq_euc5] at hsq; nlinarith [sq_nonneg (yq 2), sq_nonneg (yq 3), sq_nonneg (yq 4)]
    rw [← hEq] at h1; linarith
  -- Choose `s_p < min (r_p / 4) d_arc` and `s_q < min (r_q / 5) r_0`, define `v_p, v_q`!
  let s_p : ℝ := min (r_p / 8) (d_arc / 2)
  let s_q : ℝ := min (r_q / 10) (r_0 / 2)
  have hsp_pos : 0 < s_p := by dsimp [s_p]; positivity
  have hsq_pos : 0 < s_q := by dsimp [s_q]; positivity
  have hsp_lt : s_p < r_p / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsq_lt : s_q < r_q / 5 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsp_lt_d : s_p < d_arc := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsq_lt_r0 : s_q < r_0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let v_p : Euc5 := insertCoord (0 : Fin 5) (v_p4, 0)
  let v_q : Euc5 := EuclideanSpace.single (1 : Fin 5) (1 : ℝ)
  have hvp_norm : ‖v_p‖ = 1 := by
    have hsq : ‖v_p‖ ^ 2 = ‖v_p4‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      have h0 : v_p 0 = 0 := insertCoord_apply_same (0 : Fin 5) v_p4 0
      simp only [h0, norm_zero, sq, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun j _ => by
        have hj : v_p (Fin.succ j) = v_p4 j := insertCoord_apply_succAbove (0 : Fin 5) v_p4 0 j
        rw [hj]
    rw [hvp4_norm] at hsq; nlinarith [norm_nonneg v_p]
  have hvq_norm : ‖v_q‖ = 1 := by simp [v_q]
  have hvp_block : ∀ i : Fin 5, i.1 < 1 → v_p i = 0 := fun i hi => by
    have : i = 0 := Fin.ext (by omega); subst this; exact insertCoord_apply_same (0 : Fin 5) v_p4 0
  have hvq_block : ∀ i : Fin 5, 1 < i.1 → v_q i = 0 := fun i hi => by
    have hne : i ≠ 1 := Fin.ne_of_gt hi; simp [v_q, EuclideanSpace.single, hne]
  -- Convert `hconn_arc` and `hcirc_esc` into exact `Φ₀` statements (all stay inside `K_slab ⊆ W_cut`)!
  have hconn_Φ₀ : ∀ s ∈ Set.Ioo (-δ_arc) δ_arc, ∃ T_hit > 0,
      Φ₀ T_hit (φ_p.symm (w2TradeCrossVec d_arc v_p4 s)) =
        φ_q.symm (mkEuc5 (-r_0 * Real.sin s) (r_0 * Real.cos s) 0 0 0) := by
    intro s hs
    obtain ⟨T_hit, α, I, hT_pos, hI_open, hIcc_I, hα_curv, hα0, hαT, hαF⟩ := hconn_arc s hs
    have hα_end_rad : |r_sm (α T_hit) - a_anc| ≤ D_q + 1 / 2 := by
      rw [hαT]; apply hφq_rad
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖mkEuc5 (-r_0 * Real.sin s) (r_0 * Real.cos s) 0 0 0‖ ^ 2 = r_0 ^ 2 := by
        rw [norm_sq_euc5]; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
        have hcs := Real.sin_sq_add_cos_sq s; nlinarith
      nlinarith [norm_nonneg (mkEuc5 (-r_0 * Real.sin s) (r_0 * Real.cos s) 0 0 0)]
    have hα_Wcut : ∀ t ∈ Set.uIcc 0 T_hit, α t ∈ W_cut := fun t ht => by
      rw [Set.uIcc_of_le hT_pos.le] at ht
      apply hKslab_Wcut
      have hpos_col : IsPosCollinearCurve X α t T_hit :=
        isPosCollinearCurve_of_isIntegralCurve (hα_curv.1.mono ((Set.Icc_subset_Icc ht.1 le_rfl).trans hIcc_I))
          ⟨hα_curv.1.mono (Set.Ioo_subset_Icc_self.trans ((Set.Icc_subset_Icc ht.1 le_rfl).trans hIcc_I)),
           fun u hu => hα_curv.2 u (hIcc_I ⟨le_trans ht.1 hu.1.le, hu.2.le⟩)⟩
      have hsp := hX_spread t T_hit ht.2 α hpos_col
      have h1 := (abs_le.mp hsp).1; have h2 := (abs_le.mp hα_end_rad).2
      exact ⟨by linarith [(hαF t ht).1], by linarith [(hαF t ht).2], by linarith⟩
    have hΦ_eq := w2_flow_agrees_on_segment_5d (X := X) (Y := X_cut₀) hWcut_open hXcut_Wcut
      Φ₀ hΦ₀0 hΦ₀_curve hI_open hα_curv (by rwa [Set.uIcc_of_le hT_pos.le]) hα_Wcut T_hit Set.right_mem_uIcc
    rw [hα0, hαT] at hΦ_eq; exact ⟨T_hit, hT_pos, hΦ_eq⟩
  have hcirc_esc_Φ₀ : ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), ∃ T_esc > 0,
      F (Φ₀ (-T_esc) (φ_q.symm (mkEuc5 (-r_0 * Real.sin θ) (r_0 * Real.cos θ) 0 0 0))) = 0.40 := by
    intro θ hθ
    obtain ⟨T_esc, β, I, hT_pos, hI_open, hIcc_I, hβ_curv, hβ0, hβT, hβF⟩ := hcirc_esc θ hθ
    have hβ_end_rad : |r_sm (β 0) - a_anc| ≤ D_q + 1 / 2 := by
      rw [hβ0]; apply hφq_rad
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖mkEuc5 (-r_0 * Real.sin θ) (r_0 * Real.cos θ) 0 0 0‖ ^ 2 = r_0 ^ 2 := by
        rw [norm_sq_euc5]; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
        have hcs := Real.sin_sq_add_cos_sq θ; nlinarith
      nlinarith [norm_nonneg (mkEuc5 (-r_0 * Real.sin θ) (r_0 * Real.cos θ) 0 0 0)]
    have hβ_Wcut : ∀ t ∈ Set.uIcc 0 (-T_esc), β t ∈ W_cut := fun t ht => by
      rw [Set.uIcc_of_ge (by linarith : -T_esc ≤ 0)] at ht
      apply hKslab_Wcut
      have hpos_col : IsPosCollinearCurve X β t 0 :=
        isPosCollinearCurve_of_isIntegralCurve (hβ_curv.1.mono ((Set.Icc_subset_Icc ht.1 le_rfl).trans hIcc_I))
          ⟨hβ_curv.1.mono (Set.Ioo_subset_Icc_self.trans ((Set.Icc_subset_Icc ht.1 le_rfl).trans hIcc_I)),
           fun u hu => hβ_curv.2 u (hIcc_I ⟨le_trans ht.1 hu.1.le, hu.2.le⟩)⟩
      have hsp := hX_spread t 0 ht.2 β hpos_col
      have h1 := (abs_le.mp hsp).1; have h2 := (abs_le.mp hβ_end_rad).2
      exact ⟨by linarith [(hβF t ht).1], by linarith [(hβF t ht).2], by linarith⟩
    have hΦ_eq := w2_flow_agrees_on_segment_5d (X := X) (Y := X_cut₀) hWcut_open hXcut_Wcut
      Φ₀ hΦ₀0 hΦ₀_curve hI_open hβ_curv (by rwa [Set.uIcc_of_ge (by linarith : -T_esc ≤ 0)])
      hβ_Wcut (-T_esc) Set.right_mem_uIcc
    rw [hβ0] at hΦ_eq; exact ⟨T_esc, hT_pos, by rw [hΦ_eq]; exact hβT⟩
  -- Build the exact connecting time `T₀ > 0` from `φ_p.symm (s_p • v_p)` to `φ_q.symm (s_q • v_q)`!
  obtain ⟨T_hit0, hThit0_pos, hThit0_eq⟩ := hconn_Φ₀ 0 ⟨by linarith, hδ_pos⟩
  have hcross0 : w2TradeCrossVec d_arc v_p4 0 = d_arc • v_p := by
    rw [w2TradeCrossVec_eq_decomp, zero_smul, zero_add, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq hd_pos.le]
  have hq0_eq : mkEuc5 (-r_0 * Real.sin 0) (r_0 * Real.cos 0) 0 0 0 = r_0 • v_q := by
    apply euc5_ext <;> simp [v_q, EuclideanSpace.single]
  rw [hcross0, hq0_eq] at hThit0_eq
  -- Inside `φ_p`: `Φ₀ t_p0 (φ_p.symm (s_p • v_p)) = φ_p.symm (d_arc • v_p)` with `t_p0 = (1/2) * log (d_arc / s_p) > 0`!
  let t_p0 : ℝ := (1 / 2 : ℝ) * Real.log (d_arc / s_p)
  have htp0_pos : 0 < t_p0 := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hsp_pos).mpr hsp_lt_d))
  have hΦ_tp0 : Φ₀ t_p0 (φ_p.symm (s_p • v_p)) = φ_p.symm (d_arc • v_p) := by
    have h1 := w2_exact_morse_unstable_ray_flow_5d X_cut₀ Φ₀ hΦ₀0 hΦ₀_curve hφp_ma hRp_pos hcb_p 1 hφp_Xcut
      (d_arc • v_p)
      (by rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos, hvp_norm, mul_one]; linarith)
      (fun i hi => by simp [PiLp.smul_apply, hvp_block i hi]) (-t_p0) (by linarith)
    have hexp : Real.exp (2 * -t_p0) = s_p / d_arc := by
      dsimp only [t_p0]; rw [show 2 * -((1 / 2 : ℝ) * Real.log (d_arc / s_p)) = -Real.log (d_arc / s_p) by ring,
        Real.exp_neg, Real.exp_log (div_pos hd_pos hsp_pos), inv_div]
    rw [hexp, smul_smul, div_mul_cancel₀ _ hd_pos.ne'] at h1
    rw [← h1, hΦ₀_add, add_neg_cancel, hΦ₀0]
  -- Inside `φ_q`: `Φ₀ t_q0 (φ_q.symm (r_0 • v_q)) = φ_q.symm (s_q • v_q)` with `t_q0 = (1/2) * log (r_0 / s_q) > 0`!
  let t_q0 : ℝ := (1 / 2 : ℝ) * Real.log (r_0 / s_q)
  have htq0_pos : 0 < t_q0 := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hsq_pos).mpr hsq_lt_r0))
  have hΦ_tq0 : Φ₀ t_q0 (φ_q.symm (r_0 • v_q)) = φ_q.symm (s_q • v_q) := by
    have h1 := w2_exact_morse_stable_ray_flow_5d X_cut₀ Φ₀ hΦ₀0 hΦ₀_curve hφq_ma hRq_pos hcb_q 2 hφq_Xcut
      (r_0 • v_q)
      (by rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos, hvq_norm, mul_one]; linarith)
      (fun i hi => by simp [PiLp.smul_apply, hvq_block i (by omega)]) t_q0 htq0_pos.le
    have hexp : Real.exp (-2 * t_q0) = s_q / r_0 := by
      dsimp only [t_q0]; rw [show -2 * ((1 / 2 : ℝ) * Real.log (r_0 / s_q)) = -Real.log (r_0 / s_q) by ring,
        Real.exp_neg, Real.exp_log (div_pos hr0_pos hsq_pos), inv_div]
    rw [hexp, smul_smul, div_mul_cancel₀ _ hr0_pos.ne'] at h1; exact h1
  let T₀ : ℝ := t_q0 + T_hit0 + t_p0
  have hT₀_pos : 0 < T₀ := by dsimp [T₀]; linarith
  have hγ₀_end : Φ₀ T₀ (φ_p.symm (s_p • v_p)) = φ_q.symm (s_q • v_q) := by
    dsimp only [T₀]; rw [← hΦ₀_add, ← hΦ₀_add, hΦ_tp0, hThit0_eq, hΦ_tq0]
  -- Radial trapping along `Φ₀` for ANY starting point in `B_p ∪ B_q` whenever `F₂ ∈ [A, B]`!
  let A_tr : ℝ := a_box - δ_b / 2
  let B_tr : ℝ := b_box + δ_b / 2
  let K_tr : Set M := {x : M | A_tr ≤ F₂ x ∧ F₂ x ≤ B_tr ∧ A_c + 1 / 4 ≤ r_sm x ∧ r_sm x ≤ B_c - 1 / 4}
  have hKtr_sub_W₀ : K_tr ⊆ W₀ := fun x hx =>
    ⟨by have h1 : a_box - δ_b / 2 ≤ F₂ x := hx.1; linarith,
     by have h2 : F₂ x ≤ b_box + δ_b / 2 := hx.2.1; linarith,
     by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
  have hKtr_cpt : IsCompact K_tr := by
    have hcl : IsClosed K_tr :=
      (isClosed_le continuous_const hF₂.continuous).inter
        ((isClosed_le hF₂.continuous continuous_const).inter
          ((isClosed_le continuous_const hr_sm).inter (isClosed_le hr_sm continuous_const)))
    have hsub : K_tr ⊆ K_slab := fun x hx => hW₀_Kslab (hKtr_sub_W₀ hx)
    exact hK_slab_cpt.of_isClosed_subset hcl hsub
  have htrap : ∀ z ∈ (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p) ∪
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q),
      ∀ t, A_tr ≤ F₂ (Φ₀ t z) → F₂ (Φ₀ t z) ≤ B_tr → Φ₀ t z ∈ K_tr := by
    intro z hz t hAt hBt
    have hz_rad : |r_sm z - a_anc| ≤ D_q + 1 / 2 := by
      rcases hz with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact hφp_rad y (Metric.closedBall_subset_closedBall hrp_le_Rp hy)
      · exact hφq_rad y (Metric.closedBall_subset_closedBall hrq_le_Rq hy)
    have hz_F₂ : A_tr ≤ F₂ z ∧ F₂ z ≤ B_tr := by
      rcases hz with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · rw [hφp_F₂ y hy]
        have hsq : ‖y‖ ^ 2 ≤ r_p ^ 2 := by rw [Metric.mem_closedBall, dist_zero_right] at hy; nlinarith only [hy, norm_nonneg y]
        have hu_nn : 0 ≤ morseU1 y := by unfold morseU1; positivity
        have hv_nn : 0 ≤ morseV1 y := by unfold morseV1; positivity
        have hsum := norm_sq_eq_morseU1_add_V1 y
        rw [morseQuad1_eq_sub]; dsimp [A_tr, B_tr]
        have hrq2 : 0 ≤ r_q ^ 2 := sq_nonneg r_q
        constructor <;> linarith only [hFa_p, hFpq_lt, hFq_b, hδb_pos, hsq, hu_nn, hv_nn, hsum, hrq2]
      · rw [hφq_F₂ y hy]
        have hsq : ‖y‖ ^ 2 ≤ r_q ^ 2 := by rw [Metric.mem_closedBall, dist_zero_right] at hy; nlinarith only [hy, norm_nonneg y]
        have hu_nn : 0 ≤ morseU2c y := by unfold morseU2c; positivity
        have hv_nn : 0 ≤ morseV2c y := by unfold morseV2c; positivity
        have hsum := norm_sq_eq_morseU2c_add_V2c y
        rw [morseQuad2c_eq_sub]; dsimp [A_tr, B_tr]
        have hrp2 : 0 ≤ r_p ^ 2 := sq_nonneg r_p
        constructor <;> linarith only [hFa_p, hFpq_lt, hFq_b, hδb_pos, hsq, hu_nn, hv_nn, hsum, hrp2]
    have hF_seg : ∀ u ∈ Set.uIcc 0 t, 0.45 ≤ F (Φ₀ u z) ∧ F (Φ₀ u z) ≤ 2.50 := fun u hu => by
      have hF₂_u : A_tr ≤ F₂ (Φ₀ u z) ∧ F₂ (Φ₀ u z) ≤ B_tr := by
        rcases le_total 0 t with hle | hge
        · rw [Set.uIcc_of_le hle] at hu
          exact ⟨le_trans hz_F₂.1 (by have h1 : F₂ (Φ₀ 0 z) ≤ F₂ (Φ₀ u z) := hmono z hu.1; rwa [hΦ₀0] at h1),
                 le_trans (hmono z hu.2) hBt⟩
        · rw [Set.uIcc_of_ge hge] at hu
          exact ⟨le_trans hAt (hmono z hu.1),
                 le_trans (by have h1 : F₂ (Φ₀ u z) ≤ F₂ (Φ₀ 0 z) := hmono z hu.2; rwa [hΦ₀0] at h1) hz_F₂.2⟩
      exact hF₂_box_in_F _ (by dsimp [A_tr] at hF₂_u; linarith [hF₂_u.1]) (by dsimp [B_tr] at hF₂_u; linarith [hF₂_u.2])
    -- Show `|r_sm (Φ₀ u z) - a_anc| < D_q + R_old + 1` on `uIcc 0 t` by first-exit contradiction!
    have hrad_seg : ∀ u ∈ Set.uIcc 0 t, |r_sm (Φ₀ u z) - a_anc| < D_q + R_old + 1 := by
      by_contra hnot; push Not at hnot
      have hcont_r : Continuous (fun u => |r_sm (Φ₀ u z) - a_anc|) :=
        continuous_abs.comp ((hr_sm.comp (hΦ₀_sm.continuous.comp (continuous_id.prodMk continuous_const))).sub continuous_const)
      let S_bad : Set ℝ := Set.uIcc 0 t ∩ {u : ℝ | D_q + R_old + 1 ≤ |r_sm (Φ₀ u z) - a_anc|}
      have hSbad_cpt : IsCompact S_bad := isCompact_uIcc.inter_right (isClosed_le continuous_const hcont_r)
      obtain ⟨u₀, hu₀S, hu₀_min⟩ := hSbad_cpt.exists_isMinOn hnot (continuous_abs.continuousOn)
      -- Every `u` strictly between `0` and `u₀` has `|r_sm (Φ₀ u z) - a_anc| < D_q + R_old + 1`!
      have hseg_Wcut : ∀ u ∈ Set.uIcc 0 u₀, Φ₀ u z ∈ W_cut := fun u hu => by
        apply hKslab_Wcut
        have hu_t : u ∈ Set.uIcc 0 t := Set.uIcc_subset_uIcc Set.left_mem_uIcc hu₀S.1 hu
        have hFu := hF_seg u hu_t
        have hru : |r_sm (Φ₀ u z) - a_anc| ≤ D_q + R_old + 2 := by
          by_cases hueq : u = u₀
          · -- Even at `u = u₀`, `u` is approached from the inside (or `u₀ = 0`, impossible since `hz_rad`), so `= D_q + R_old + 1`!
            subst hueq
            have hu0_ne0 : u ≠ 0 := by
              intro h0
              have hge : D_q + R_old + 1 ≤ |r_sm (Φ₀ u z) - a_anc| := hu₀S.2
              rw [h0, hΦ₀0] at hge; linarith [hz_rad]
            have hseq_lt : ∀ n : ℕ, |r_sm (Φ₀ (u - u / ((n : ℝ) + 2)) z) - a_anc| < D_q + R_old + 1 := fun n => by
              by_contra hge; push Not at hge
              have hfac : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
                have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith
                have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr h2; linarith
              have hfac_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
                have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
                linarith
              have heq_u : u - u / ((n : ℝ) + 2) = (1 - 1 / ((n : ℝ) + 2)) * u := by ring
              have hmem_uIcc : u - u / ((n : ℝ) + 2) ∈ Set.uIcc 0 u := by
                rw [heq_u]
                rcases le_total 0 u with h0u | hu0
                · rw [Set.uIcc_of_le h0u]; exact ⟨by nlinarith, by nlinarith⟩
                · rw [Set.uIcc_of_ge hu0]; exact ⟨by nlinarith, by nlinarith⟩
              have hmem_t : u - u / ((n : ℝ) + 2) ∈ Set.uIcc 0 t :=
                Set.uIcc_subset_uIcc Set.left_mem_uIcc hu₀S.1 hmem_uIcc
              have habs_lt : |u - u / ((n : ℝ) + 2)| < |u| := by
                rw [heq_u, abs_mul, abs_of_pos hfac]
                exact mul_lt_of_lt_one_left (abs_pos.mpr hu0_ne0) hfac_lt
              have hmin_n : |u| ≤ |u - u / ((n : ℝ) + 2)| := hu₀_min ⟨hmem_t, hge⟩
              linarith only [habs_lt, hmin_n]
            have hlim : Tendsto (fun n : ℕ => |r_sm (Φ₀ (u - u / ((n : ℝ) + 2)) z) - a_anc|) atTop
                (𝓝 |r_sm (Φ₀ u z) - a_anc|) := by
              have hlt : Tendsto (fun n : ℕ => u - u / ((n : ℝ) + 2)) atTop (𝓝 u) := by
                have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
                  tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
                have h2 : Tendsto (fun n : ℕ => u * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 (u * 0)) :=
                  h1.const_mul u
                have h3 : Tendsto (fun n : ℕ => u - u * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 u) := by
                  simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub h2
                refine h3.congr' (Filter.Eventually.of_forall fun n => ?_)
                push_cast; ring
              exact hcont_r.continuousAt.tendsto.comp hlt
            have hle1 : |r_sm (Φ₀ u z) - a_anc| ≤ D_q + R_old + 1 :=
              le_of_tendsto hlim (Filter.Eventually.of_forall fun n => (hseq_lt n).le)
            linarith
          · have habs_lt : |u| < |u₀| := by
              rcases le_total 0 u₀ with h0u | hu0
              · rw [Set.uIcc_of_le h0u] at hu
                rw [abs_of_nonneg hu.1, abs_of_nonneg h0u]; exact lt_of_le_of_ne hu.2 hueq
              · rw [Set.uIcc_of_ge hu0] at hu
                rw [abs_of_nonpos hu.2, abs_of_nonpos hu0]; linarith [lt_of_le_of_ne hu.1 (Ne.symm hueq)]
            have hlt : |r_sm (Φ₀ u z) - a_anc| < D_q + R_old + 1 := by
              by_contra hge; push Not at hge
              have hmin_u : |u₀| ≤ |u| := hu₀_min ⟨hu_t, hge⟩
              linarith only [habs_lt, hmin_u]
            linarith
        exact ⟨by linarith [hFu.1], by linarith [hFu.2], by linarith [(abs_le.mp hru).2]⟩
      have hsp_u0 : |r_sm (Φ₀ u₀ z) - r_sm z| ≤ R_old := by
        rcases le_total 0 u₀ with h0u | hu0
        · have hcol : IsPosCollinearCurve X (fun u => Φ₀ u z) 0 u₀ :=
            isPosCollinearCurve_congr_eq (isPosCollinearCurve_of_isIntegralCurve_univ (hΦ₀_curve z))
              fun u hu => hXcut_Wcut _ (hseg_Wcut u (by rw [Set.uIcc_of_le h0u]; exact ⟨hu.1.le, hu.2.le⟩))
          simpa only [hΦ₀0] using hX_spread 0 u₀ h0u (fun u => Φ₀ u z) hcol
        · have hcol : IsPosCollinearCurve X (fun u => Φ₀ u z) u₀ 0 :=
            isPosCollinearCurve_congr_eq (isPosCollinearCurve_of_isIntegralCurve_univ (hΦ₀_curve z))
              fun u hu => hXcut_Wcut _ (hseg_Wcut u (by rw [Set.uIcc_of_ge hu0]; exact ⟨hu.1.le, hu.2.le⟩))
          have h := hX_spread u₀ 0 hu0 (fun u => Φ₀ u z) hcol
          rw [hΦ₀0, abs_sub_comm] at h; exact h
      have htri : |r_sm (Φ₀ u₀ z) - a_anc| ≤ |r_sm (Φ₀ u₀ z) - r_sm z| + |r_sm z - a_anc| := by
        rw [show r_sm (Φ₀ u₀ z) - a_anc = (r_sm (Φ₀ u₀ z) - r_sm z) + (r_sm z - a_anc) by ring]
        exact abs_add_le _ _
      have hu₀_ge : D_q + R_old + 1 ≤ |r_sm (Φ₀ u₀ z) - a_anc| := hu₀S.2
      linarith only [hu₀_ge, htri, hsp_u0, hz_rad]
    have hrt := abs_le.mp (hrad_seg t Set.right_mem_uIcc).le
    exact ⟨hAt, hBt, by linarith, by linarith⟩
  have hγ₀_W₀ : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (s_p • v_p)) ∈ W₀ := fun t ht => by
    have hsp_cb : s_p • v_p ∈ Metric.closedBall (0 : Euc5) r_p := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hsp_pos, hvp_norm, mul_one]; linarith
    have hsq_cb : s_q • v_q ∈ Metric.closedBall (0 : Euc5) r_q := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hsq_pos, hvq_norm, mul_one]; linarith
    have hlo : A_tr ≤ F₂ (Φ₀ t (φ_p.symm (s_p • v_p))) := by
      have h1 : F₂ (Φ₀ 0 (φ_p.symm (s_p • v_p))) ≤ F₂ (Φ₀ t (φ_p.symm (s_p • v_p))) := hmono (φ_p.symm (s_p • v_p)) ht.1
      rw [hΦ₀0, hφp_F₂ _ hsp_cb, w2_morseQuad_eq_norm_sq_on_unstable 1 _ (fun i hi => by simp [PiLp.smul_apply, hvp_block i hi])] at h1
      dsimp [A_tr]; nlinarith only [h1, hFa_p, hδb_pos, norm_nonneg (s_p • v_p), sq_nonneg ‖s_p • v_p‖]
    have hhi : F₂ (Φ₀ t (φ_p.symm (s_p • v_p))) ≤ B_tr := by
      have h1 : F₂ (Φ₀ t (φ_p.symm (s_p • v_p))) ≤ F₂ (Φ₀ T₀ (φ_p.symm (s_p • v_p))) := hmono (φ_p.symm (s_p • v_p)) ht.2
      rw [hγ₀_end, hφq_F₂ _ hsq_cb, w2_morseQuad_eq_neg_norm_sq_on_stable 2 _ (fun i hi => by simp [PiLp.smul_apply, hvq_block i (by omega)])] at h1
      dsimp [B_tr]; nlinarith only [h1, hFq_b, hδb_pos, norm_nonneg (s_q • v_q), sq_nonneg ‖s_q • v_q‖]
    exact hKtr_sub_W₀ (htrap _ (Or.inl ⟨s_p • v_p, hsp_cb, rfl⟩) t hlo hhi)
  have hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F₂ (Φ₀ t (φ_p.symm (s_p • v_p))) := fun t ht => by
    rw [hX_pos]; intro hcrit
    have hmemW := hγ₀_W₀ t ht
    have hsp_cb : s_p • v_p ∈ Metric.closedBall (0 : Euc5) r_p := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hsp_pos, hvp_norm, mul_one]; linarith
    have hsq_cb : s_q • v_q ∈ Metric.closedBall (0 : Euc5) r_q := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hsq_pos, hvq_norm, mul_one]; linarith
    have hF_lo : F₂ p < F₂ (Φ₀ t (φ_p.symm (s_p • v_p))) := by
      have h1 : F₂ (Φ₀ 0 (φ_p.symm (s_p • v_p))) ≤ F₂ (Φ₀ t (φ_p.symm (s_p • v_p))) := hmono _ ht.1
      rw [hΦ₀0, hφp_F₂ _ hsp_cb, w2_morseQuad_eq_norm_sq_on_unstable 1 _ (fun i hi => by simp [PiLp.smul_apply, hvp_block i hi]),
        norm_smul, Real.norm_eq_abs, abs_of_pos hsp_pos, hvp_norm, mul_one] at h1
      nlinarith only [h1, hsp_pos]
    have hF_hi : F₂ (Φ₀ t (φ_p.symm (s_p • v_p))) < F₂ q := by
      have h1 : F₂ (Φ₀ t (φ_p.symm (s_p • v_p))) ≤ F₂ (Φ₀ T₀ (φ_p.symm (s_p • v_p))) := hmono _ ht.2
      rw [hγ₀_end, hφq_F₂ _ hsq_cb, w2_morseQuad_eq_neg_norm_sq_on_stable 2 _ (fun i hi => by simp [PiLp.smul_apply, hvq_block i (by omega)]),
        norm_smul, Real.norm_eq_abs, abs_of_pos hsq_pos, hvq_norm, mul_one] at h1
      nlinarith only [h1, hsq_pos]
    rcases honly_crit _ hmemW.1 hmemW.2.1 hmemW.2.2.1 hmemW.2.2.2 hcrit with hEq | hEq <;> rw [hEq] at hF_lo hF_hi <;> linarith
  -- Uniqueness of the connecting orbit (`hunique` for `w2_raw_adjacent_pair_sphere_transits_5d`)!
  have hunique : ∀ x, Tendsto (fun t => Φ₀ (-t) x) atTop (𝓝 p) →
      Tendsto (fun t => Φ₀ t x) atTop (𝓝 q) → ∃ t, x = Φ₀ t (φ_p.symm (s_p • v_p)) := by
    intro x hlim_p hlim_q
    have hU_open : IsOpen (φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2)) := by
      have hEq : φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2) = φ_q.source ∩ φ_q ⁻¹' Metric.ball (0 : Euc5) (r_q / 2) := by
        ext w; constructor
        · rintro ⟨z, hz, rfl⟩
          have hzt := hcb_q (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))
          exact ⟨φ_q.map_target hzt, by simpa [φ_q.right_inv hzt] using hz⟩
        · rintro ⟨hws, hwb⟩; exact ⟨φ_q w, hwb, φ_q.left_inv hws⟩
      rw [hEq]; exact φ_q.continuousOn.isOpen_inter_preimage φ_q.open_source Metric.isOpen_ball
    have hq_U : q ∈ φ_q.symm '' Metric.ball (0 : Euc5) (r_q / 2) :=
      ⟨0, Metric.mem_ball_self (by positivity), hq_zero⟩
    obtain ⟨t₁, ht₁_mem⟩ := (Filter.eventually_atTop.mp (hlim_q.eventually (hU_open.mem_nhds hq_U)))
    rcases ht₁_mem t₁ le_rfl with ⟨z, hz_ball, hΦt1_eq⟩
    have hz_norm : ‖z‖ < r_q / 2 := by rwa [Metric.mem_ball, dist_zero_right] at hz_ball
    -- Prove `morseV2c z = 0` (otherwise `morseFlow2c s z` exits `ball 0 (3*r_q/4)` with `F₂ > F₂ q`, contradicting `Φ₀ t x → q`!)
    have hVz0 : morseV2c z = 0 := by
      by_contra hne
      have hVpos : 0 < morseV2c z := lt_of_le_of_ne (by unfold morseV2c; positivity) (Ne.symm hne)
      have hF_lim : Tendsto (fun t => F₂ (Φ₀ t x)) atTop (𝓝 (F₂ q)) := hF₂.continuous.continuousAt.tendsto.comp hlim_q
      have hF_le_q : ∀ t : ℝ, F₂ (Φ₀ t x) ≤ F₂ q := fun t =>
        ge_of_tendsto hF_lim (Filter.eventually_atTop.mpr ⟨t, fun s hs => hmono x hs⟩)
      -- Choose `T_big > 0` where `morseV2c z * exp (4 * T_big) ≥ r_q ^ 2`:
      let T_big : ℝ := max 1 ((1 / 4 : ℝ) * Real.log (r_q ^ 2 / morseV2c z))
      have hTbig_pos : 0 < T_big := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hTbig_ge : (3 * r_q / 4) ≤ ‖morseFlow2c T_big z‖ := by
        have h1 : r_q ^ 2 ≤ morseV2c (morseFlow2c T_big z) := by
          rw [morseV2c_morseFlow2c]
          have hle : (1 / 4 : ℝ) * Real.log (r_q ^ 2 / morseV2c z) ≤ T_big := le_max_right _ _
          have hexp : r_q ^ 2 / morseV2c z ≤ Real.exp (4 * T_big) := by
            calc r_q ^ 2 / morseV2c z = Real.exp (Real.log (r_q ^ 2 / morseV2c z)) :=
                  (Real.exp_log (div_pos (sq_pos_of_pos hrq_pos) hVpos)).symm
              _ ≤ Real.exp (4 * T_big) := Real.exp_le_exp.mpr (by linarith)
          calc r_q ^ 2 = morseV2c z * (r_q ^ 2 / morseV2c z) := by field_simp [hVpos.ne']
            _ ≤ morseV2c z * Real.exp (4 * T_big) := mul_le_mul_of_nonneg_left hexp hVpos.le
        have hsq : r_q ^ 2 ≤ ‖morseFlow2c T_big z‖ ^ 2 := by
          rw [norm_sq_eq_morseU2c_add_V2c]; unfold morseU2c; linarith [sq_nonneg (morseFlow2c T_big z 0), sq_nonneg (morseFlow2c T_big z 1)]
        nlinarith [norm_nonneg (morseFlow2c T_big z)]
      let S_bad : Set ℝ := Set.Icc 0 T_big ∩ {s : ℝ | 3 * r_q / 4 ≤ ‖morseFlow2c s z‖}
      have hSbad_cpt : IsCompact S_bad :=
        isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_norm.comp (continuous_morseFlow2c z)))
      obtain ⟨s₀, hs₀S, hs₀_min⟩ := hSbad_cpt.exists_isMinOn ⟨T_big, ⟨hTbig_pos.le, le_rfl⟩, hTbig_ge⟩ continuousOn_id
      have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀S.1.1 fun h0 => by
        have hge : 3 * r_q / 4 ≤ ‖morseFlow2c s₀ z‖ := hs₀S.2
        rw [← h0, morseFlow2c_zero] at hge; linarith
      have hs₀_eq : ‖morseFlow2c s₀ z‖ = 3 * r_q / 4 := by
        refine le_antisymm ?_ hs₀S.2
        have hseq : ∀ n : ℕ, ‖morseFlow2c (s₀ - s₀ / ((n : ℝ) + 1)) z‖ < 3 * r_q / 4 := fun n => by
          by_contra hge; push Not at hge
          have hge0 : 0 ≤ s₀ - s₀ / ((n : ℝ) + 1) := by
            have := div_le_self hs₀_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1); linarith
          have hleT : s₀ - s₀ / ((n : ℝ) + 1) ≤ T_big := by
            have : 0 < s₀ / ((n : ℝ) + 1) := div_pos hs₀_pos (by positivity); linarith [hs₀S.1.2]
          have hle_min : s₀ ≤ s₀ - s₀ / ((n : ℝ) + 1) := hs₀_min ⟨⟨hge0, hleT⟩, hge⟩
          have hpos : 0 < s₀ / ((n : ℝ) + 1) := div_pos hs₀_pos (by positivity)
          linarith
        have hlim : Tendsto (fun n : ℕ => ‖morseFlow2c (s₀ - s₀ / ((n : ℝ) + 1)) z‖) atTop
            (𝓝 ‖morseFlow2c s₀ z‖) := by
          have hlt : Tendsto (fun n : ℕ => s₀ - s₀ / ((n : ℝ) + 1)) atTop (𝓝 s₀) := by
            have h1 : Tendsto (fun n : ℕ => s₀ * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (s₀ * 0)) :=
              tendsto_one_div_add_atTop_nhds_zero_nat.const_mul s₀
            simpa only [mul_zero, sub_zero, mul_one_div] using tendsto_const_nhds.sub h1
          exact (continuous_norm.comp (continuous_morseFlow2c z)).continuousAt.tendsto.comp hlt
        exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n => (hseq n).le)
      -- Agree on `[0, s₀]`:
      have hI_open : IsOpen {s : ℝ | morseFlow2c s z ∈ Metric.ball (0 : Euc5) R_q} :=
        Metric.isOpen_ball.preimage (continuous_morseFlow2c z)
      have hball_s0 : ∀ s ∈ Set.uIcc 0 s₀, morseFlow2c s z ∈ Metric.ball (0 : Euc5) R_q := fun s hs => by
        rw [Set.uIcc_of_le hs₀_pos.le] at hs; rw [Metric.mem_ball, dist_zero_right]
        by_cases hseq : s = s₀
        · rw [hseq, hs₀_eq]; linarith
        · have hlt : ‖morseFlow2c s z‖ < 3 * r_q / 4 := by
            by_contra hge; push Not at hge
            have hle_min : s₀ ≤ s := hs₀_min ⟨⟨hs.1, le_trans hs.2 hs₀S.1.2⟩, hge⟩
            exact hseq (le_antisymm hs.2 hle_min)
          linarith
      have hcurv : X_cut₀.IsIntegralCurve (fun s => φ_q.symm (morseFlow2c s z))
          {s : ℝ | morseFlow2c s z ∈ Metric.ball (0 : Euc5) R_q} := by
        have hcont : ContinuousOn (fun s => φ_q.symm (morseFlow2c s z))
            {s : ℝ | morseFlow2c s z ∈ Metric.ball (0 : Euc5) R_q} :=
          φ_q.continuousOn_symm.comp (continuous_morseFlow2c z).continuousOn fun s hs => hcb_q (Metric.ball_subset_closedBall hs)
        refine ⟨hcont, fun s hs e he hmem => ?_⟩
        have hcb_s : morseFlow2c s z ∈ Metric.closedBall (0 : Euc5) R_q := Metric.ball_subset_closedBall hs
        have hd_φ : HasDerivAt (fun u => φ_q (φ_q.symm (morseFlow2c u z)))
            (chartVec φ_q X_cut₀.toFun (φ_q (φ_q.symm (morseFlow2c s z)))) s := by
          have hev : (fun u => φ_q (φ_q.symm (morseFlow2c u z))) =ᶠ[𝓝 s] fun u => morseFlow2c u z :=
            Filter.eventually_of_mem (hI_open.mem_nhds hs) fun u hu => φ_q.right_inv (hcb_q (Metric.ball_subset_closedBall hu))
          rw [φ_q.right_inv (hcb_q hcb_s), hφq_Xcut _ hcb_s]
          exact (hasDerivAt_morseFlow2c s z).congr_of_eventuallyEq hev
        exact X_cut₀.hasDerivAt_chart_of_chart hφq_ma he (hcont.continuousAt (hI_open.mem_nhds hs))
          (φ_q.map_target (hcb_q hcb_s)) hmem hd_φ
      have hΦs0 := w2_flow_agrees_on_segment_5d (X := X_cut₀) (Y := X_cut₀) isOpen_univ (fun _ _ => rfl)
        Φ₀ hΦ₀0 hΦ₀_curve hI_open hcurv hball_s0 (fun _ _ => Set.mem_univ _) s₀ Set.right_mem_uIcc
      rw [morseFlow2c_zero, hΦt1_eq, hΦ₀_add] at hΦs0
      have hFs0_le : F₂ (φ_q.symm (morseFlow2c s₀ z)) ≤ F₂ q := by rw [← hΦs0]; exact hF_le_q (s₀ + t₁)
      have hs0_cb : morseFlow2c s₀ z ∈ Metric.closedBall (0 : Euc5) r_q := by
        rw [Metric.mem_closedBall, dist_zero_right, hs₀_eq]; linarith
      rw [hφq_F₂ _ hs0_cb, morseQuad2c_eq_sub] at hFs0_le
      have hU_le : morseU2c (morseFlow2c s₀ z) ≤ r_q ^ 2 / 4 := by
        rw [morseU2c_morseFlow2c]
        have hexp1 : Real.exp (-4 * s₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs₀_pos])
        have hUz : morseU2c z ≤ ‖z‖ ^ 2 := by
          rw [norm_sq_eq_morseU2c_add_V2c]; unfold morseV2c
          linarith only [sq_nonneg (z 2), sq_nonneg (z 3), sq_nonneg (z 4)]
        have hUz_nn : 0 ≤ morseU2c z := by unfold morseU2c; positivity
        nlinarith only [hz_norm, norm_nonneg z, hexp1, hUz, hUz_nn]
      have hsq := norm_sq_eq_morseU2c_add_V2c (morseFlow2c s₀ z)
      rw [hs₀_eq] at hsq; nlinarith only [hFs0_le, hU_le, hsq, hrq_pos]
    -- Also `z ≠ 0` (otherwise `Φ₀ t₁ x = q`, so `Φ₀ (-t) x = q`, contradicting `Φ₀ (-t) x → p ≠ q`!)
    have hz_ne0 : z ≠ 0 := by
      intro h0; subst h0; rw [hq_zero] at hΦt1_eq
      have hq_stat : ∀ t : ℝ, Φ₀ t q = q := fun t => by
        have h1 := w2_exact_morse_stable_ray_flow_5d X_cut₀ Φ₀ hΦ₀0 hΦ₀_curve hφq_ma hRq_pos hcb_q 2 hφq_Xcut 0
          (Metric.mem_ball_self hRq_pos) (fun _ _ => rfl)
        rcases le_total 0 t with ht | ht
        · simpa [hq_zero] using h1 t ht
        · have hpos := h1 (-t) (by linarith); simp only [hq_zero, smul_zero] at hpos
          calc Φ₀ t q = Φ₀ t (Φ₀ (-t) q) := by rw [hpos]
            _ = q := by rw [hΦ₀_add, add_neg_cancel, hΦ₀0]
      have hx_q : x = q := by
        calc x = Φ₀ (-t₁) (Φ₀ t₁ x) := by rw [hΦ₀_add, neg_add_cancel, hΦ₀0]
          _ = Φ₀ (-t₁) q := by rw [← hΦt1_eq]
          _ = q := hq_stat (-t₁)
      have hconst : Tendsto (fun t : ℝ => Φ₀ (-t) x) atTop (𝓝 q) := by
        simpa only [hx_q, hq_stat] using (tendsto_const_nhds (x := q) (f := atTop))
      exact hpq_ne (tendsto_nhds_unique hlim_p hconst)
    have hz_stable : ∀ i : Fin 5, 2 ≤ i.1 → z i = 0 := fun i hi => by
      unfold morseV2c at hVz0
      fin_cases i
      · simp at hi
      · simp at hi
      · change z (2 : Fin 5) = 0
        exact sq_eq_zero_iff.mp (by linarith only [hVz0, sq_nonneg (z 2), sq_nonneg (z 3), sq_nonneg (z 4)])
      · change z (3 : Fin 5) = 0
        exact sq_eq_zero_iff.mp (by linarith only [hVz0, sq_nonneg (z 2), sq_nonneg (z 3), sq_nonneg (z 4)])
      · change z (4 : Fin 5) = 0
        exact sq_eq_zero_iff.mp (by linarith only [hVz0, sq_nonneg (z 2), sq_nonneg (z 3), sq_nonneg (z 4)])
    have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne0
    -- Flow `z` inside `φ_q` to radius `r_0`: `s₁ = (1/2) * log (‖z‖ / r_0)` gives `morseFlow2c s₁ z = (r_0 / ‖z‖) • z`!
    let s₁ : ℝ := (1 / 2 : ℝ) * Real.log (‖z‖ / r_0)
    have hexp_s1 : Real.exp (-2 * s₁) = r_0 / ‖z‖ := by
      dsimp only [s₁]; rw [show -2 * ((1 / 2 : ℝ) * Real.log (‖z‖ / r_0)) = -Real.log (‖z‖ / r_0) by ring,
        Real.exp_neg, Real.exp_log (div_pos hzn_pos hr0_pos), inv_div]
    let z_r : Euc5 := (r_0 / ‖z‖) • z
    have hzr_norm : ‖z_r‖ = r_0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr0_pos hzn_pos), div_mul_cancel₀ _ hzn_pos.ne']
    have hΦ_s1 : Φ₀ s₁ (φ_q.symm z) = φ_q.symm z_r := by
      have hmf_eq : ∀ s : ℝ, morseFlow2c s z = Real.exp (-2 * s) • z := fun s => by
        apply euc5_ext
        · simp [morseFlow2c, mul_comm]
        · simp [morseFlow2c, mul_comm]
        · simp [morseFlow2c, hz_stable 2 (by decide)]
        · simp [morseFlow2c, hz_stable 3 (by decide)]
        · simp [morseFlow2c, hz_stable 4 (by decide)]
      have hI_open : IsOpen {s : ℝ | morseFlow2c s z ∈ Metric.ball (0 : Euc5) R_q} :=
        Metric.isOpen_ball.preimage (continuous_morseFlow2c z)
      have hball_s1 : ∀ s ∈ Set.uIcc 0 s₁, morseFlow2c s z ∈ Metric.ball (0 : Euc5) R_q := fun s hs => by
        rw [hmf_eq s, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-2 * s) ≤ max 1 (r_0 / ‖z‖) := by
          rcases le_total 0 s₁ with hle | hge
          · rw [Set.uIcc_of_le hle] at hs
            calc Real.exp (-2 * s) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith [hs.1])
              _ = 1 := Real.exp_zero
              _ ≤ max 1 (r_0 / ‖z‖) := le_max_left _ _
          · rw [Set.uIcc_of_ge hge] at hs
            calc Real.exp (-2 * s) ≤ Real.exp (-2 * s₁) := Real.exp_le_exp.mpr (by linarith [hs.1])
              _ = r_0 / ‖z‖ := hexp_s1
              _ ≤ max 1 (r_0 / ‖z‖) := le_max_right _ _
        rcases le_total 1 (r_0 / ‖z‖) with h1 | h1
        · rw [max_eq_right h1] at hexp_le
          have := mul_le_mul_of_nonneg_right hexp_le hzn_pos.le
          rw [div_mul_cancel₀ _ hzn_pos.ne'] at this; linarith
        · rw [max_eq_left h1] at hexp_le
          have := mul_le_mul_of_nonneg_right hexp_le hzn_pos.le; linarith
      have hcurv : X_cut₀.IsIntegralCurve (fun s => φ_q.symm (morseFlow2c s z))
          {s : ℝ | morseFlow2c s z ∈ Metric.ball (0 : Euc5) R_q} := by
        have hcont : ContinuousOn (fun s => φ_q.symm (morseFlow2c s z))
            {s : ℝ | morseFlow2c s z ∈ Metric.ball (0 : Euc5) R_q} :=
          φ_q.continuousOn_symm.comp (continuous_morseFlow2c z).continuousOn fun s hs => hcb_q (Metric.ball_subset_closedBall hs)
        refine ⟨hcont, fun s hs e he hmem => ?_⟩
        have hcb_s : morseFlow2c s z ∈ Metric.closedBall (0 : Euc5) R_q := Metric.ball_subset_closedBall hs
        have hd_φ : HasDerivAt (fun u => φ_q (φ_q.symm (morseFlow2c u z)))
            (chartVec φ_q X_cut₀.toFun (φ_q (φ_q.symm (morseFlow2c s z)))) s := by
          have hev : (fun u => φ_q (φ_q.symm (morseFlow2c u z))) =ᶠ[𝓝 s] fun u => morseFlow2c u z :=
            Filter.eventually_of_mem (hI_open.mem_nhds hs) fun u hu => φ_q.right_inv (hcb_q (Metric.ball_subset_closedBall hu))
          rw [φ_q.right_inv (hcb_q hcb_s), hφq_Xcut _ hcb_s]
          exact (hasDerivAt_morseFlow2c s z).congr_of_eventuallyEq hev
        exact X_cut₀.hasDerivAt_chart_of_chart hφq_ma he (hcont.continuousAt (hI_open.mem_nhds hs))
          (φ_q.map_target (hcb_q hcb_s)) hmem hd_φ
      have h := w2_flow_agrees_on_segment_5d (X := X_cut₀) (Y := X_cut₀) isOpen_univ (fun _ _ => rfl)
        Φ₀ hΦ₀0 hΦ₀_curve hI_open hcurv hball_s1 (fun _ _ => Set.mem_univ _) s₁ Set.right_mem_uIcc
      rw [morseFlow2c_zero, hmf_eq s₁, hexp_s1] at h; exact h
    -- Express `z_r = mkEuc5 (-r_0 * sin θ) (r_0 * cos θ) 0 0 0` for some `θ ∈ [0, 2π)`:
    have hzr_sq : (z_r 1 / r_0) ^ 2 + (-z_r 0 / r_0) ^ 2 = 1 := by
      have hsq : z_r 0 ^ 2 + z_r 1 ^ 2 = r_0 ^ 2 := by
        have h1 := norm_sq_euc5 z_r
        rw [hzr_norm] at h1
        have h2 : z_r 2 = 0 := by simp [z_r, hz_stable 2 (by decide)]
        have h3 : z_r 3 = 0 := by simp [z_r, hz_stable 3 (by decide)]
        have h4 : z_r 4 = 0 := by simp [z_r, hz_stable 4 (by decide)]
        rw [h2, h3, h4] at h1; linarith
      field_simp [hr0_pos.ne']; linarith
    have hex_θ : ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        z_r = mkEuc5 (-r_0 * Real.sin θ) (r_0 * Real.cos θ) 0 0 0 := by
      have hle1 : -1 ≤ z_r 1 / r_0 := by nlinarith only [hzr_sq, sq_nonneg (-z_r 0 / r_0)]
      have hge1 : z_r 1 / r_0 ≤ 1 := by nlinarith only [hzr_sq, sq_nonneg (-z_r 0 / r_0)]
      let α : ℝ := Real.arccos (z_r 1 / r_0)
      have hα_ge : 0 ≤ α := Real.arccos_nonneg _
      have hα_le : α ≤ Real.pi := Real.arccos_le_pi _
      have hcos_α : Real.cos α = z_r 1 / r_0 := Real.cos_arccos hle1 hge1
      have hsin_α : Real.sin α = |-z_r 0 / r_0| := by
        rw [Real.sin_arccos, show 1 - (z_r 1 / r_0) ^ 2 = (-z_r 0 / r_0) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      have h2 : z_r 2 = 0 := by simp [z_r, hz_stable 2 (by decide)]
      have h3 : z_r 3 = 0 := by simp [z_r, hz_stable 3 (by decide)]
      have h4 : z_r 4 = 0 := by simp [z_r, hz_stable 4 (by decide)]
      by_cases hneg : 0 ≤ -z_r 0 / r_0
      · refine ⟨α, ⟨hα_ge, lt_of_le_of_lt hα_le (by linarith [Real.pi_pos])⟩, euc5_ext ?_ ?_ h2 h3 h4⟩
        · simp only [mkEuc5_zero, hsin_α, abs_of_nonneg hneg]; field_simp [hr0_pos.ne']
        · simp only [mkEuc5_one, hcos_α]; field_simp [hr0_pos.ne']
      · have hα_pos : 0 < α := by
          by_contra hle; push Not at hle
          have hα0 : α = 0 := le_antisymm hle hα_ge
          have h0 : Real.sin α = 0 := by rw [hα0, Real.sin_zero]
          rw [hsin_α, abs_eq_zero] at h0; linarith
        refine ⟨2 * Real.pi - α, ⟨by linarith, by linarith⟩, euc5_ext ?_ ?_ h2 h3 h4⟩
        · simp only [mkEuc5_zero, Real.sin_two_pi_sub, hsin_α, abs_of_neg (lt_of_not_ge hneg)]; field_simp [hr0_pos.ne']
        · simp only [mkEuc5_one, Real.cos_two_pi_sub, hcos_α]; field_simp [hr0_pos.ne']
    obtain ⟨θ, hθ_Ico, hzr_eq⟩ := hex_θ
    have hθ0 : θ = 0 := by
      by_contra hθ_ne0
      have hθ_Ioo : θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := ⟨lt_of_le_of_ne hθ_Ico.1 (Ne.symm hθ_ne0), hθ_Ico.2⟩
      obtain ⟨T_esc, hTesc_pos, hTesc_F⟩ := hcirc_esc_Φ₀ θ hθ_Ioo
      have hΦ_esc_eq : Φ₀ (-T_esc + s₁ + t₁) x = Φ₀ (-T_esc) (φ_q.symm z_r) := by
        rw [show -T_esc + s₁ + t₁ = -T_esc + (s₁ + t₁) by ring, ← hΦ₀_add, ← hΦ₀_add, ← hΦt1_eq, hΦ_s1]
      have hF_esc : F (Φ₀ (-T_esc + s₁ + t₁) x) = 0.40 := by rw [hΦ_esc_eq, hzr_eq]; exact hTesc_F
      have hF₂_esc : F₂ (Φ₀ (-T_esc + s₁ + t₁) x) = 0.40 := by
        rw [hF₂_lo_eq _ (by linarith [hF_esc]), hF_esc]
      have hF₂_lim_p : Tendsto (fun t => F₂ (Φ₀ (-t) x)) atTop (𝓝 (F₂ p)) :=
        hF₂.continuous.continuousAt.tendsto.comp hlim_p
      have hF₂_p_le : F₂ p ≤ 0.40 :=
        le_of_tendsto hF₂_lim_p (Filter.eventually_atTop.mpr ⟨-(-T_esc + s₁ + t₁), fun t ht => by
          rw [← hF₂_esc]; exact hmono x (by linarith)⟩)
      linarith
    subst hθ0
    have hzr_vq : z_r = r_0 • v_q := by rw [hzr_eq]; exact hq0_eq
    have hΦ_end : Φ₀ (t_q0 + s₁ + t₁) x = φ_q.symm (s_q • v_q) := by
      rw [show t_q0 + s₁ + t₁ = t_q0 + (s₁ + t₁) by ring, ← hΦ₀_add, ← hΦ₀_add, ← hΦt1_eq, hΦ_s1, hzr_vq, hΦ_tq0]
    refine ⟨T₀ - (t_q0 + s₁ + t₁), ?_⟩
    calc x = Φ₀ (-(t_q0 + s₁ + t₁)) (Φ₀ (t_q0 + s₁ + t₁) x) := by rw [hΦ₀_add, neg_add_cancel, hΦ₀0]
      _ = Φ₀ (-(t_q0 + s₁ + t₁)) (Φ₀ T₀ (φ_p.symm (s_p • v_p))) := by rw [hΦ_end, ← hγ₀_end]
      _ = Φ₀ (T₀ - (t_q0 + s₁ + t₁)) (φ_p.symm (s_p • v_p)) := by rw [hΦ₀_add, neg_add_eq_sub]
  -- Apply `w2_raw_adjacent_pair_sphere_transits_5d`!
  obtain ⟨hSu_p, hSu_q, hSs_q, hSs_p⟩ := w2_raw_adjacent_pair_sphere_transits_5d
    X_cut₀ F₂ hF₂ hXcut_nn Φ₀ hΦ₀0 hΦ₀_add (fun t => hΦ₀_sm.continuous.comp (continuous_const.prodMk continuous_id))
    hΦ₀_curve hKtr_cpt hKtr_sub_W₀
    (fun z hz hnc => by rw [show X_cut₀.lieDeriv F₂ z = X.lieDeriv F₂ z by unfold SmoothVectorField.lieDeriv; rw [hXcut_W₀ z (hKtr_sub_W₀ hz)]]; exact (hX_pos z).mpr hnc)
    (1 : Fin 5) p q
    (fun z hz hc => honly_crit z (hKtr_sub_W₀ hz).1 (hKtr_sub_W₀ hz).2.1 (hKtr_sub_W₀ hz).2.2.1 (hKtr_sub_W₀ hz).2.2.2 hc)
    hφp_ma hφq_ma hrp_pos hrq_pos hsp_pos hsp_lt hsq_pos hsq_lt
    (show A_tr < a_box by dsimp [A_tr]; linarith) (show b_box < B_tr by dsimp [B_tr]; linarith)
    hFa_p hFpq_lt hFq_b
    ((Metric.closedBall_subset_closedBall hrp_le_Rp).trans hcb_p)
    ((Metric.closedBall_subset_closedBall hrq_le_Rq).trans hcb_q)
    hp_zero hq_zero hφp_F₂ hφq_F₂
    (fun y hy => hφp_Xcut y (Metric.closedBall_subset_closedBall hrp_le_Rp hy))
    (fun y hy => hφq_Xcut y (Metric.closedBall_subset_closedBall hrq_le_Rq hy))
    v_p v_q hvp_norm hvq_norm hvp_block hvq_block hγ₀_end hunique htrap
  -- Apply `w2_swarm_transversality_idx12_5d`!
  have htrans : ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P 0 = 0 → τ 0 = T₀ → HasFDerivAt P L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ (τ w) (φ_p.symm ((orthoAlignRay5 (1 : Fin 5) v_p).symm (insertCoord (1 : Fin 5) (w, s_p)))) =
          φ_q.symm ((orthoAlignRay5 (1 : Fin 5) v_q).symm (insertCoord (1 : Fin 5) (P w, s_q)))) →
      ∀ w : Euc4, projU4 (1 : Fin 5) w = 0 → projV4 (1 : Fin 5) (L_P w) = 0 → w = 0 :=
    w2_swarm_transversality_idx12_5d (T₀ := T₀)
      hΦ₀0 hΦ₀_add hΦ₀_curve hmono hφp_ma hφq_ma
      hRp_pos hRq_pos hrq_pos hrq_le_Rq hsp_pos (by linarith only [hsp_lt, hrp_le_Rp, hrp_pos])
      hsq_pos hsq_lt hd_pos hd_lt hr0_pos (by linarith only [hr0_pos, hr0_lt])
      hδ_pos hδ_le hcb_p hcb_q hφq_F₂ hφp_Xcut hφq_Xcut hvp4_norm
      (fun s hs => by obtain ⟨T_hit, _, hEq⟩ := hconn_Φ₀ s hs; exact ⟨T_hit, hEq⟩)
  -- Apply `w2_exists_local_milnor_cancellation_rotated_preserving_field_5d`!
  obtain ⟨F_new, X_new, K_supp, hFnew_sm, hKsupp_cpt, hKsupp_W₀, hKsupp_ab, hFnew_out, hXnew_out,
    hXnew_pos_W₀, hFnew_nocrit_W₀, hXnew_lie_out, hXnew_nn_imp, hXnew_pos_imp, hFnew_morse_imp, _⟩ :=
    w2_exists_local_milnor_cancellation_rotated_preserving_field_5d (k := (1 : Fin 5))
      hF₂ hW₀_open hKcut₀_cpt hXcut_W₀ hXcut_van
      hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp_pos hrq_pos hsp_pos hsp_lt hsq_pos hsq_lt hT₀_pos
      hFa_p hFpq_lt hFq_b (fun x _ => hX_nn x)
      (fun x hx hxp hxq => (hX_pos x).mpr fun hc => (honly_crit x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hc).elim hxp hxq)
      hφp_ma hφq_ma
      ((Metric.closedBall_subset_closedBall hrp_le_Rp).trans hcb_p)
      ((Metric.closedBall_subset_closedBall hrq_le_Rq).trans hcb_q)
      hp_zero hq_zero hφp_W₀ hφq_W₀ hφpq_disj hφp_F₂ hφq_F₂
      (fun y hy => hφp_X y (Metric.closedBall_subset_closedBall hrp_le_Rp hy))
      (fun y hy => hφq_X y (Metric.closedBall_subset_closedBall hrq_le_Rq hy))
      hvp_norm hvq_norm hvp_block hvq_block hγ₀_W₀ hγ₀_end hγ₀_pos
      htrans hSu_p hSu_q hSs_q hSs_p W₀ hW₀_open hφp_W₀ hφq_W₀ hγ₀_W₀
  have hFnew_K_bd : ∀ x ∈ K_supp, a_box ≤ F_new x ∧ F_new x ≤ b_box :=
    w2_swarm_compact_tube_height_bounds hF₂.continuous hFnew_sm
      (fun x => hXnew_nn_imp x (hX_nn x)) hKsupp_cpt
      (fun x hx => ⟨(hKsupp_ab hx).1.le, (hKsupp_ab hx).2.le⟩)
      hFnew_out none (fun _ h => by cases h)
      (fun x hx _ => hXnew_pos_W₀ x (hKsupp_W₀ hx))
  exact ⟨F_new, X_new, K_supp, hFnew_sm, hKsupp_cpt, hKsupp_W₀, hKsupp_ab, hFnew_K_bd,
    hFnew_out, hXnew_out, hXnew_pos_W₀, hFnew_nocrit_W₀, hXnew_lie_out,
    fun x => hXnew_nn_imp x (hX_nn x), fun x => hXnew_pos_imp x hX_pos, hFnew_morse_imp hF₂_morse⟩

end SinglePairCancel

#print axioms w2_swarm_exists_invariant_tube_bump_idx1_5d
#print axioms w2_swarm_disjoint_open_nhds_of_compact_lf
#print axioms w2_swarm_compact_tube_height_bounds
#print axioms w2_swarm_transversality_idx12_5d
#print axioms w2_swarm_single_pair_cancel_5d

end Poincare4DModern.Outer.Close6
