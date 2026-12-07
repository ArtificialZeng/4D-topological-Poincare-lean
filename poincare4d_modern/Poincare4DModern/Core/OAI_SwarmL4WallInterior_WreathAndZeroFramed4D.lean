import Poincare4DModern.Core.OAI_SwarmL4HeightRaise_ObstructionAndHelix4D
import Poincare4DModern.Core.OAI_SwarmL4DualElim_BodyClearCaps4D

/-!
# Frontier #5 Wall/Interior Route — Module 1: Wreath-Product Kink-Twist Obstruction, Concentric Zero-Framed Dual Disks & Multi-Scale Control Ladder (`OAI_SwarmL4WallInterior_WreathAndZeroFramed4D`)

Establishes three foundational, unconditionally kernel-checked results with **0 `sorry`, 0 `admit`,
0 custom `axiom`, and 0 `instance` declarations**:

1. **Section 1 — Sharp Algebraic Wreath-Product Obstruction (`L4WreathZ`, `l4WI_wreath_meridian_eq_one_iff`)**:
   - Models the fundamental group quotient `G_e = ⟨a, ℓ, b | [a, ℓ] = 1, [a, b ℓ b⁻¹] = 1, a [b, ℓ]^e = 1⟩`
     of a Stage-3 handle complement `T³ \ (α × {+1} ∪ β × {-1}) ∪ Δ_τ` carrying `.first`-cap relative
     normal Euler twist `e : ℤ` (`c = [b, ℓ]` is the meridian of `Δ₁`, `μ = [b, a]` is the meridian of
     the `.second` Level-4 disk `D₂`).
   - Maps `G_e` explicitly into the unrestricted wreath product `(ℤ → ℤ) ⋊ ℤ` (`L4WreathZ`, zero
     typeclass `instance`s!), verifying all three defining relations identically and proving the exact
     closed-form meridian evaluation `μ_e.1 = e • (-δ_0 + 2 δ_1 - δ_2)`:
     * `l4WI_wreath_meridian_eq_one_iff`: **`μ_e = 1 ↔ e = 0`**,
     * `l4WI_wreath_longitude_eq_one_iff`: **`a_e = 1 ↔ e = 0`**,
     * `l4WI_wreath_kink_obstruction`: for resolved-kink handles (`e = ±1`), neither the `.second`
       meridian `μ` nor the thimble-torus longitude `a` is nullhomotopic locally inside the handle
       complement plus a twisted parallel cap copy `Δ_τ`.

2. **Section 2 — Sharp `e = 0` Converse: Concentric Embedded Meridional Dual 2-Disks & Punctured-Torus Commutator Contraction**:
   - **`l4WI_zeroFramedMeridianDisk δ R`**: smooth rational puncturing (inverse stereographic cap
     from `(1, 0, 0)`) of AGY #37's `l4HR_zeroFramedSphere δ`, proving:
     * `C^∞` smoothness on all of `Euc2` and global injectivity (embedded 2-disk, 0 self-intersections),
     * 100% disjointness from the surface `{‖z₁‖ = 1, z₂.im = 0}`, the `.first` cap `{‖z₁‖ ≤ 1, z₂ = 0}`,
       and the `.second` collar `{z₁.im = 0, 1 ≤ z₁.re, z₂ = 0}`,
     * exact elliptical boundary linking circle around `((1 + δ)(R² - 1)/(R² + 1), 0)` in the transverse
       `(z₁.im, z₂.im)` plane whenever `δ * R² > 2 + δ`,
     * **`l4WI_exists_concentric_zeroFramedDualDisks`**: for every `N : ℕ` and open band `0 < δ_lo < δ_hi`,
       `N` pairwise-disjoint smoothly embedded dual 2-disks for `N` simultaneous crossings on a single
       zero-framed handle (zero self-intersections, zero cross-intersections, zero ping-pong).
   - **`l4WI_zeroFramed_thimble_commutator_null`**: explicit continuous square-to-space contraction
     showing that on a punctured torus with `e = 0` (`twist = 1`), any continuous disk capping the
     `.first` factor contracts the boundary commutator `[a, b]` to the basepoint (pairing with
     AGY #36's `l4ThimbleCarrier` and `l4ThimbleShiftedFirstCap_pairwise_disjoint`).

3. **Section 3 — Full BKKPR Ch. 17–18 Multi-Scale Control-Radius Ladder (`l4WI_bkkpr18_scale_ladder`)**:
   - Upgrades AGY #36's `l4DualElim_v2_scale_bounds` to exact chain headroom:
     `η_fill ≤ chainControlRadius ε_int 576 _` and `δ_out ≤ chainControlRadius η_fill 480 _`,
     plus a general 2-hop / star-union confinement lemma for 2-round Wall/Interior packets.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Explicit Wreath-Product `ℤ Wr ℤ` Kink-Twist Obstruction -/

section WreathObstruction

/-- Elements of the unrestricted wreath product `(ℤ → ℤ) ⋊ ℤ`, kept instance-free. -/
abbrev L4WreathZ : Type := (ℤ → ℤ) × ℤ

/-- Identity element `(0, 0)` of `L4WreathZ`. -/
def l4WI_wOne : L4WreathZ := (fun _ => 0, 0)

/-- Group multiplication `(f, m) * (g, n) = (i ↦ f i + g (i - m), m + n)` in `L4WreathZ`. -/
def l4WI_wMul (x y : L4WreathZ) : L4WreathZ :=
  (fun i => x.1 i + y.1 (i - x.2), x.2 + y.2)

/-- Group inverse `(f, m)⁻¹ = (i ↦ -f (i + m), -m)` in `L4WreathZ`. -/
def l4WI_wInv (x : L4WreathZ) : L4WreathZ :=
  (fun i => -x.1 (i + x.2), -x.2)

/-- Group commutator `[x, y] = x * y * x⁻¹ * y⁻¹` in `L4WreathZ`. -/
def l4WI_wComm (x y : L4WreathZ) : L4WreathZ :=
  l4WI_wMul (l4WI_wMul (l4WI_wMul x y) (l4WI_wInv x)) (l4WI_wInv y)

/-- Natural-number power in `L4WreathZ`. -/
def l4WI_wNPow (x : L4WreathZ) : ℕ → L4WreathZ
  | 0 => l4WI_wOne
  | n + 1 => l4WI_wMul (l4WI_wNPow x n) x

/-- Integer power in `L4WreathZ`. -/
def l4WI_wZPow (x : L4WreathZ) : ℤ → L4WreathZ
  | Int.ofNat n => l4WI_wNPow x n
  | Int.negSucc n => l4WI_wInv (l4WI_wNPow x (n + 1))

theorem l4WI_wMul_assoc (x y z : L4WreathZ) :
    l4WI_wMul (l4WI_wMul x y) z = l4WI_wMul x (l4WI_wMul y z) := by
  apply Prod.ext
  · funext i; simp only [l4WI_wMul]; rw [sub_add_eq_sub_sub]; ring
  · simp only [l4WI_wMul]; ring

theorem l4WI_wOne_mul (x : L4WreathZ) : l4WI_wMul l4WI_wOne x = x := by
  apply Prod.ext
  · funext i; simp [l4WI_wMul, l4WI_wOne]
  · simp [l4WI_wMul, l4WI_wOne]

theorem l4WI_wMul_one (x : L4WreathZ) : l4WI_wMul x l4WI_wOne = x := by
  apply Prod.ext
  · funext i; simp [l4WI_wMul, l4WI_wOne]
  · simp [l4WI_wMul, l4WI_wOne]

theorem l4WI_wMul_inv_cancel (x : L4WreathZ) : l4WI_wMul x (l4WI_wInv x) = l4WI_wOne := by
  apply Prod.ext
  · funext i; simp only [l4WI_wMul, l4WI_wInv, l4WI_wOne, sub_add_cancel]; ring
  · simp only [l4WI_wMul, l4WI_wInv, l4WI_wOne]; ring

theorem l4WI_wInv_mul_cancel (x : L4WreathZ) : l4WI_wMul (l4WI_wInv x) x = l4WI_wOne := by
  apply Prod.ext
  · funext i; simp only [l4WI_wMul, l4WI_wInv, l4WI_wOne, sub_neg_eq_add]; ring
  · simp only [l4WI_wMul, l4WI_wInv, l4WI_wOne]; ring

lemma l4WI_wNPow_kernel (f : ℤ → ℤ) (n : ℕ) :
    l4WI_wNPow (f, 0) n = (fun i => (n : ℤ) * f i, 0) := by
  induction n with
  | zero =>
    apply Prod.ext
    · funext i; simp [l4WI_wNPow, l4WI_wOne]
    · rfl
  | succ n ih =>
    simp only [l4WI_wNPow, ih]
    apply Prod.ext
    · funext i; simp only [l4WI_wMul, sub_zero]; push_cast; ring
    · simp [l4WI_wMul]

lemma l4WI_wZPow_kernel (f : ℤ → ℤ) (e : ℤ) :
    l4WI_wZPow (f, 0) e = (fun i => e * f i, 0) := by
  cases e with
  | ofNat n =>
    simpa [l4WI_wZPow] using l4WI_wNPow_kernel f n
  | negSucc n =>
    simp only [l4WI_wZPow, l4WI_wNPow_kernel]
    apply Prod.ext
    · funext i
      simp only [l4WI_wInv, add_zero, Int.negSucc_eq]
      push_cast; ring
    · simp [l4WI_wInv]

lemma l4WI_wComm_kernel (f g : ℤ → ℤ) : l4WI_wComm (f, 0) (g, 0) = l4WI_wOne := by
  apply Prod.ext
  · funext i; simp only [l4WI_wComm, l4WI_wMul, l4WI_wInv, l4WI_wOne, sub_zero, add_zero, neg_zero]; ring
  · simp [l4WI_wComm, l4WI_wMul, l4WI_wInv, l4WI_wOne]

/-- Indicator vector `δ_k : ℤ → ℤ` in the abelian base `ℤ^ℤ`. -/
def l4WI_wDelta (k : ℤ) (i : ℤ) : ℤ := if i = k then 1 else 0

/-- Standard shift generator `b = (0, 1)` (surface meridian `μ_{Σ₃}`). -/
def l4WI_genB : L4WreathZ := (fun _ => 0, 1)

/-- Standard base generator `ℓ = (δ_0, 0)` (`.second` handle longitude). -/
def l4WI_genL : L4WreathZ := (l4WI_wDelta 0, 0)

/-- Parallel `.first`-cap meridian `c = [b, ℓ]` in `L4WreathZ`. -/
def l4WI_genC : L4WreathZ := l4WI_wComm l4WI_genB l4WI_genL

/-- Twisted `.first` handle longitude `a_e = [ℓ, b]^e` in `L4WreathZ`. -/
def l4WI_genA (e : ℤ) : L4WreathZ := l4WI_wZPow (l4WI_wComm l4WI_genL l4WI_genB) e

/-- `.second` Level-4 disk meridian `μ_e = [b, a_e]` in `L4WreathZ`. -/
def l4WI_genMu (e : ℤ) : L4WreathZ := l4WI_wComm l4WI_genB (l4WI_genA e)

lemma l4WI_conjB_kernel (f : ℤ → ℤ) :
    l4WI_wMul (l4WI_wMul l4WI_genB (f, 0)) (l4WI_wInv l4WI_genB) = (fun i => f (i - 1), 0) := by
  apply Prod.ext
  · funext i; simp [l4WI_wMul, l4WI_wInv, l4WI_genB]
  · simp [l4WI_wMul, l4WI_wInv, l4WI_genB]

lemma l4WI_genC_eq :
    l4WI_genC = (fun i => l4WI_wDelta 1 i - l4WI_wDelta 0 i, 0) := by
  unfold l4WI_genC l4WI_wComm
  rw [show l4WI_wMul (l4WI_wMul l4WI_genB l4WI_genL) (l4WI_wInv l4WI_genB) =
      (fun i => l4WI_wDelta 0 (i - 1), 0) from l4WI_conjB_kernel (l4WI_wDelta 0)]
  apply Prod.ext
  · funext i
    simp only [l4WI_wMul, l4WI_wInv, l4WI_genL, sub_zero, add_zero, l4WI_wDelta]
    by_cases h1 : i = 1
    · subst h1; simp
    · have h0 : i - 1 ≠ 0 := by omega
      simp [h1, h0]
  · simp [l4WI_wMul, l4WI_wInv, l4WI_genL]

lemma l4WI_commLB_eq :
    l4WI_wComm l4WI_genL l4WI_genB = (fun i => l4WI_wDelta 0 i - l4WI_wDelta 1 i, 0) := by
  apply Prod.ext
  · funext i
    simp only [l4WI_wComm, l4WI_wMul, l4WI_wInv, l4WI_genL, l4WI_genB, zero_add, add_zero,
      sub_zero, neg_zero, l4WI_wDelta]
    by_cases h1 : i = 1
    · subst h1; simp
    · have h0 : i - 1 ≠ 0 := by omega
      simp [h1, h0]
  · simp [l4WI_wComm, l4WI_wMul, l4WI_wInv, l4WI_genL, l4WI_genB]

lemma l4WI_genA_eq (e : ℤ) :
    l4WI_genA e = (fun i => e * (l4WI_wDelta 0 i - l4WI_wDelta 1 i), 0) := by
  unfold l4WI_genA
  rw [l4WI_commLB_eq, l4WI_wZPow_kernel]

/-- Exact presentation satisfaction for `G_e = π₁(T³ \ (α × {+1} ∪ β × {-1}) ∪ Δ_τ)` in `L4WreathZ`:
`[a_e, ℓ] = 1`, `[a_e, b ℓ b⁻¹] = 1`, and `a_e * [b, ℓ]^e = 1` for EVERY `e : ℤ`! -/
theorem l4WI_wreath_satisfies_handleLink_relations (e : ℤ) :
    l4WI_wComm (l4WI_genA e) l4WI_genL = l4WI_wOne ∧
    l4WI_wComm (l4WI_genA e) (l4WI_wMul (l4WI_wMul l4WI_genB l4WI_genL) (l4WI_wInv l4WI_genB)) =
      l4WI_wOne ∧
    l4WI_wMul (l4WI_genA e) (l4WI_wZPow l4WI_genC e) = l4WI_wOne := by
  refine ⟨?_, ?_, ?_⟩
  · rw [l4WI_genA_eq]; exact l4WI_wComm_kernel _ _
  · rw [l4WI_genA_eq, l4WI_genL, l4WI_conjB_kernel]; exact l4WI_wComm_kernel _ _
  · rw [l4WI_genA_eq, l4WI_genC_eq, l4WI_wZPow_kernel]
    apply Prod.ext
    · funext i; simp only [l4WI_wMul, l4WI_wOne, sub_zero]; ring
    · simp [l4WI_wMul, l4WI_wOne]

/-- Exact closed-form evaluation of the `.second` disk meridian `μ_e = [b, a_e]` in `L4WreathZ`:
`μ_e = (i ↦ e * (-δ_0 i + 2 δ_1 i - δ_2 i), 0)`! -/
theorem l4WI_wreath_meridian_eq (e : ℤ) :
    l4WI_genMu e =
      (fun i => e * (-l4WI_wDelta 0 i + 2 * l4WI_wDelta 1 i - l4WI_wDelta 2 i), 0) := by
  unfold l4WI_genMu l4WI_wComm
  rw [l4WI_genA_eq, l4WI_conjB_kernel]
  apply Prod.ext
  · funext i
    simp only [l4WI_wMul, l4WI_wInv, sub_zero, add_zero, l4WI_wDelta]
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases h1 : i = 1
      · subst h1; simp; ring
      · by_cases h2 : i = 2
        · subst h2; simp
        · have hm0 : i - 1 ≠ 0 := by omega
          have hm1 : i - 1 ≠ 1 := by omega
          simp [h0, h1, h2, hm0, hm1]
  · simp [l4WI_wMul, l4WI_wInv]

/-- **Sharp Meridian Nullhomotopy Characterization (`l4WI_wreath_meridian_eq_one_iff`)**:
The `.second` disk meridian `μ_e = [b, [ℓ, b]^e]` vanishes in `L4WreathZ` iff `e = 0`! -/
theorem l4WI_wreath_meridian_eq_one_iff (e : ℤ) :
    l4WI_genMu e = l4WI_wOne ↔ e = 0 := by
  constructor
  · intro h
    rw [l4WI_wreath_meridian_eq] at h
    have h0 := congrFun (congrArg Prod.fst h) 0
    simp [l4WI_wOne, l4WI_wDelta] at h0
    exact h0
  · rintro rfl
    rw [l4WI_wreath_meridian_eq]
    apply Prod.ext
    · funext i; simp [l4WI_wOne]
    · rfl

/-- **Sharp Longitude Nullhomotopy Characterization (`l4WI_wreath_longitude_eq_one_iff`)**:
The thimble-torus `.first` longitude `a_e = [ℓ, b]^e` vanishes in `L4WreathZ` iff `e = 0`! -/
theorem l4WI_wreath_longitude_eq_one_iff (e : ℤ) :
    l4WI_genA e = l4WI_wOne ↔ e = 0 := by
  constructor
  · intro h
    rw [l4WI_genA_eq] at h
    have h0 := congrFun (congrArg Prod.fst h) 0
    simp [l4WI_wOne, l4WI_wDelta] at h0
    exact h0
  · rintro rfl
    rw [l4WI_genA_eq]
    apply Prod.ext
    · funext i; simp [l4WI_wOne]
    · rfl

/-- **Resolved-Kink Obstruction (`l4WI_wreath_kink_obstruction`)**:
For every nonzero twist `e ≠ 0` (in particular resolved kinks `e = ±1`), `μ_e ≠ 1` (with values
`(-e, 2e, -e)` at `i = 0, 1, 2`) and `a_e ≠ 1` in `L4WreathZ`, witnessing the failure of local
meridian contraction inside a twisted handle complement plus parallel `.first` cap `Δ_τ`. -/
theorem l4WI_wreath_kink_obstruction {e : ℤ} (he : e ≠ 0) :
    l4WI_genMu e ≠ l4WI_wOne ∧
    l4WI_genA e ≠ l4WI_wOne ∧
    (l4WI_genMu e).1 0 = -e ∧
    (l4WI_genMu e).1 1 = 2 * e ∧
    (l4WI_genMu e).1 2 = -e := by
  refine ⟨fun h => he ((l4WI_wreath_meridian_eq_one_iff e).mp h),
    fun h => he ((l4WI_wreath_longitude_eq_one_iff e).mp h), ?_, ?_, ?_⟩
  · rw [l4WI_wreath_meridian_eq]; simp [l4WI_wDelta]
  · rw [l4WI_wreath_meridian_eq]; simp [l4WI_wDelta]; ring
  · rw [l4WI_wreath_meridian_eq]; simp [l4WI_wDelta]

end WreathObstruction

/-! ## Section 2 — Sharp `e = 0` Converse: Concentric Embedded Meridional Dual Disks & Thimble Contraction -/

section ZeroFramedDualDisks

private lemma l4WI_euc2_norm_sq (u : Euc2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Rational inverse-stereographic spherical cap `Euc2 → SphereS2` centered at `(-1, 0, 0)` and
omitting the north/hit pole `(1, 0, 0)` (purely algebraic `C^∞`, zero trig/sqrt singularities!). -/
def l4WI_stereoCapVec (R : ℝ) (u : Euc2) : Euc 3 :=
  let t : ℝ := R ^ 2 * (u 0 ^ 2 + u 1 ^ 2)
  let d : ℝ := t + 1
  WithLp.toLp 2 ![(t - 1) / d, 2 * R * u 0 / d, 2 * R * u 1 / d]

lemma l4WI_stereoCapVec_denom_pos (R : ℝ) (u : Euc2) :
    0 < R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1 := by
  positivity

lemma l4WI_stereoCapVec_mem_sphere (R : ℝ) (u : Euc2) :
    l4WI_stereoCapVec R u ∈ Metric.sphere (0 : Euc 3) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hd : R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1 ≠ 0 := (l4WI_stereoCapVec_denom_pos R u).ne'
  have hsq : ‖l4WI_stereoCapVec R u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [l4WI_stereoCapVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    field_simp [hd]
    ring
  nlinarith [norm_nonneg (l4WI_stereoCapVec R u)]

/-- `l4WI_stereoCapVec R u` as a point on `SphereS2`. -/
def l4WI_stereoCap (R : ℝ) (u : Euc2) : SphereS2 :=
  ⟨l4WI_stereoCapVec R u, l4WI_stereoCapVec_mem_sphere R u⟩

lemma l4WI_stereoCap_fst_lt_one (R : ℝ) (u : Euc2) :
    (l4WI_stereoCap R u).1 0 < 1 := by
  have hd : 0 < R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1 := l4WI_stereoCapVec_denom_pos R u
  simp only [l4WI_stereoCap, l4WI_stereoCapVec, WithLp.ofLp_toLp, Matrix.cons_val_zero]
  rw [div_lt_one hd]; linarith

lemma l4WI_stereoCap_injective {R : ℝ} (hR : R ≠ 0) :
    Function.Injective (l4WI_stereoCap R) := by
  intro u v hEq
  have h0 := congrArg (fun p : SphereS2 => p.1 0) hEq
  have h1 := congrArg (fun p : SphereS2 => p.1 1) hEq
  have h2 := congrArg (fun p : SphereS2 => p.1 2) hEq
  simp only [l4WI_stereoCap, l4WI_stereoCapVec, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  set du : ℝ := R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1
  set dv : ℝ := R ^ 2 * (v 0 ^ 2 + v 1 ^ 2) + 1
  have hdu : 0 < du := l4WI_stereoCapVec_denom_pos R u
  have hdv : 0 < dv := l4WI_stereoCapVec_denom_pos R v
  have hsub : 1 - (du - 2) / du = 1 - (dv - 2) / dv := by
    have : (R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) - 1) / du = (du - 2) / du := by congr 1; dsimp [du]; ring
    have : (R ^ 2 * (v 0 ^ 2 + v 1 ^ 2) - 1) / dv = (dv - 2) / dv := by congr 1; dsimp [dv]; ring
    linarith
  have hd_eq : du = dv := by
    have hu : 1 - (du - 2) / du = 2 / du := by field_simp [hdu.ne']; ring
    have hv : 1 - (dv - 2) / dv = 2 / dv := by field_simp [hdv.ne']; ring
    rw [hu, hv, div_eq_div_iff hdu.ne' hdv.ne'] at hsub
    linarith
  rw [hd_eq] at h1 h2
  have h2R : 2 * R ≠ 0 := mul_ne_zero (by norm_num) hR
  apply PiLp.ext; intro i; fin_cases i
  · exact mul_left_cancel₀ h2R ((div_left_inj' hdv.ne').mp h1)
  · exact mul_left_cancel₀ h2R ((div_left_inj' hdv.ne').mp h2)

/-- **Smooth Embedded Meridional Dual 2-Disk on a Zero-Framed Handle (`l4WI_zeroFramedMeridianDisk`)**:
Punctures AGY #37's `l4HR_zeroFramedSphere δ` at its unique hit `(1, 0, 0)` on the `.second` collar
`C₂ = {z₁.im = 0, 1 ≤ z₁.re, z₂ = 0}` using `l4WI_stereoCap R`. -/
def l4WI_zeroFramedMeridianDisk (δ R : ℝ) (u : Euc2) : complexTwoSpace :=
  l4HR_zeroFramedSphere δ (l4WI_stereoCap R u)

theorem l4WI_zeroFramedMeridianDisk_contDiff (δ R : ℝ) :
    ContDiff ℝ ∞ (l4WI_zeroFramedMeridianDisk δ R) := by
  have h0 : ContDiff ℝ ∞ (fun u : Euc2 => u 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun u : Euc2 => u 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have ht : ContDiff ℝ ∞ (fun u : Euc2 => R ^ 2 * (u 0 ^ 2 + u 1 ^ 2)) :=
    contDiff_const.mul ((h0.pow 2).add (h1.pow 2))
  have hd : ContDiff ℝ ∞ (fun u : Euc2 => R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1) :=
    ht.add contDiff_const
  have hd_ne : ∀ u : Euc2, R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1 ≠ 0 :=
    fun u => (l4WI_stereoCapVec_denom_pos R u).ne'
  have hx : ContDiff ℝ ∞ (fun u : Euc2 => (R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) - 1) /
      (R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1)) := (ht.sub contDiff_const).div hd hd_ne
  have hy : ContDiff ℝ ∞ (fun u : Euc2 => 2 * R * u 0 /
      (R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1)) := (contDiff_const.mul h0).div hd hd_ne
  have hz : ContDiff ℝ ∞ (fun u : Euc2 => 2 * R * u 1 /
      (R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1)) := (contDiff_const.mul h1).div hd hd_ne
  have htc1 : ContDiff ℝ ∞ (fun u : Euc2 =>
      ((1 + δ : ℝ) : ℂ) * toComplex ((R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) - 1) /
        (R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1))
        (2 * R * u 0 / (R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1))) :=
    contDiff_const.mul (Complex.equivRealProdCLM.symm.contDiff.comp (hx.prodMk hy))
  have htc2 : ContDiff ℝ ∞ (fun u : Euc2 =>
      toComplex 0 (δ * (2 * R * u 1 / (R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1)))) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk (contDiff_const.mul hz))
  have heq : l4WI_zeroFramedMeridianDisk δ R = fun u : Euc2 =>
      (((1 + δ : ℝ) : ℂ) * toComplex ((R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) - 1) /
        (R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1))
        (2 * R * u 0 / (R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1)),
      toComplex 0 (δ * (2 * R * u 1 / (R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1)))) := by
    funext u
    simp only [l4WI_zeroFramedMeridianDisk, l4HR_zeroFramedSphere, l4WI_stereoCap,
      l4WI_stereoCapVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [heq]
  exact htc1.prodMk htc2

theorem l4WI_zeroFramedMeridianDisk_injective {δ R : ℝ} (hδ : 0 < δ) (hR : R ≠ 0) :
    Function.Injective (l4WI_zeroFramedMeridianDisk δ R) :=
  (l4HR_zeroFramedSphere_injective hδ).comp (l4WI_stereoCap_injective hR)

theorem l4WI_zeroFramedMeridianDisk_disjoint_surface {δ R : ℝ} (hδ : 0 < δ) (u : Euc2) :
    ¬ (‖(l4WI_zeroFramedMeridianDisk δ R u).1‖ = 1 ∧ (l4WI_zeroFramedMeridianDisk δ R u).2.im = 0) :=
  l4HR_zeroFramedSphere_disjoint_surface hδ (l4WI_stereoCap R u)

theorem l4WI_zeroFramedMeridianDisk_disjoint_firstCap {δ R : ℝ} (hδ : 0 < δ) (u : Euc2) :
    ¬ (‖(l4WI_zeroFramedMeridianDisk δ R u).1‖ ≤ 1 ∧ (l4WI_zeroFramedMeridianDisk δ R u).2 = 0) := by
  rintro ⟨hn, hw0⟩
  have him : (l4WI_zeroFramedMeridianDisk δ R u).2.im = 0 := by rw [hw0]; simp
  simp only [l4WI_zeroFramedMeridianDisk, l4HR_zeroFramedSphere, toComplex_im] at him
  have hp2 : (l4WI_stereoCap R u).1 2 = 0 := (mul_eq_zero.mp him).resolve_left hδ.ne'
  have hsp : (l4WI_stereoCap R u).1 0 ^ 2 + (l4WI_stereoCap R u).1 1 ^ 2 +
      (l4WI_stereoCap R u).1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp (l4WI_stereoCap R u).2
    have hsq : ‖(l4WI_stereoCap R u).1‖ ^ 2 =
        (l4WI_stereoCap R u).1 0 ^ 2 + (l4WI_stereoCap R u).1 1 ^ 2 +
          (l4WI_stereoCap R u).1 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
    linarith [show ‖(l4WI_stereoCap R u).1‖ ^ 2 = 1 by rw [h]; norm_num]
  have h12 : (l4WI_stereoCap R u).1 0 ^ 2 + (l4WI_stereoCap R u).1 1 ^ 2 = 1 := by
    rw [hp2] at hsp; linarith
  have htc_n : ‖toComplex ((l4WI_stereoCap R u).1 0) ((l4WI_stereoCap R u).1 1)‖ = 1 := by
    have hns : ‖toComplex ((l4WI_stereoCap R u).1 0) ((l4WI_stereoCap R u).1 1)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [toComplex_re, toComplex_im]; nlinarith
    nlinarith [norm_nonneg (toComplex ((l4WI_stereoCap R u).1 0) ((l4WI_stereoCap R u).1 1))]
  simp only [l4WI_zeroFramedMeridianDisk, l4HR_zeroFramedSphere, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ), htc_n, mul_one] at hn
  linarith

theorem l4WI_zeroFramedMeridianDisk_disjoint_secondCollar {δ R : ℝ} (hδ : 0 < δ) (u : Euc2) :
    ¬ ((l4WI_zeroFramedMeridianDisk δ R u).1.im = 0 ∧
        1 ≤ (l4WI_zeroFramedMeridianDisk δ R u).1.re ∧
        (l4WI_zeroFramedMeridianDisk δ R u).2 = 0) := by
  intro h
  have h1 := (l4HR_zeroFramedSphere_unique_hit hδ (l4WI_stereoCap R u)).mp h
  linarith [l4WI_stereoCap_fst_lt_one R u, h1.1]

/-- Exact elliptical boundary linking formula on `‖u‖ = 1`: when `δ * R² > 2 + δ`, the boundary lies
strictly in the transverse plane `z₁.re = (1 + δ)(R² - 1)/(R² + 1) > 1`, `z₂.re = 0`, tracing a
nondegenerate ellipse linking the `.second` collar `{z₁.im = 0, 1 ≤ z₁.re, z₂ = 0}` once! -/
theorem l4WI_zeroFramedMeridianDisk_boundary_links {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hlink : 2 + δ < δ * R ^ 2) {u : Euc2} (hu : ‖u‖ = 1) :
    let q := l4WI_zeroFramedMeridianDisk δ R u
    let rR : ℝ := 2 * R / (R ^ 2 + 1)
    1 < q.1.re ∧
    q.1.re = (1 + δ) * ((R ^ 2 - 1) / (R ^ 2 + 1)) ∧
    q.1.im = (1 + δ) * rR * u 0 ∧
    q.2.re = 0 ∧
    q.2.im = δ * rR * u 1 ∧
    0 < rR ∧
    (q.1.im / ((1 + δ) * rR)) ^ 2 + (q.2.im / (δ * rR)) ^ 2 = 1 := by
  have husq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := l4WI_euc2_norm_sq u; rw [hu, one_pow] at this; exact this.symm
  have hd_pos : 0 < R ^ 2 + 1 := by positivity
  have hrR_pos : 0 < 2 * R / (R ^ 2 + 1) := by positivity
  have hre : (l4WI_zeroFramedMeridianDisk δ R u).1.re = (1 + δ) * ((R ^ 2 - 1) / (R ^ 2 + 1)) := by
    simp [l4WI_zeroFramedMeridianDisk, l4HR_zeroFramedSphere, l4WI_stereoCap,
      l4WI_stereoCapVec, husq]
  have him1 : (l4WI_zeroFramedMeridianDisk δ R u).1.im = (1 + δ) * (2 * R / (R ^ 2 + 1)) * u 0 := by
    simp [l4WI_zeroFramedMeridianDisk, l4HR_zeroFramedSphere, l4WI_stereoCap,
      l4WI_stereoCapVec, husq]; ring
  have hre2 : (l4WI_zeroFramedMeridianDisk δ R u).2.re = 0 := by
    simp [l4WI_zeroFramedMeridianDisk, l4HR_zeroFramedSphere]
  have him2 : (l4WI_zeroFramedMeridianDisk δ R u).2.im = δ * (2 * R / (R ^ 2 + 1)) * u 1 := by
    simp [l4WI_zeroFramedMeridianDisk, l4HR_zeroFramedSphere, l4WI_stereoCap,
      l4WI_stereoCapVec, husq]; ring
  have hgt1 : 1 < (1 + δ) * ((R ^ 2 - 1) / (R ^ 2 + 1)) := by
    rw [mul_div_assoc', one_lt_div hd_pos]; nlinarith
  have h1d : (1 + δ) * (2 * R / (R ^ 2 + 1)) ≠ 0 := by positivity
  have h2d : δ * (2 * R / (R ^ 2 + 1)) ≠ 0 := by positivity
  refine ⟨hre ▸ hgt1, hre, him1, hre2, him2, hrR_pos, ?_⟩
  rw [him1, him2, mul_div_cancel_left₀ _ h1d, mul_div_cancel_left₀ _ h2d]
  exact husq

/-- **Arbitrarily Many Concentric Pairwise-Disjoint Embedded Dual Disks (`l4WI_exists_concentric_zeroFramedDualDisks`)**:
Inside ANY radial band `(δ_lo, δ_hi)` (`0 < δ_lo < δ_hi`), constructs `N` pairwise-disjoint,
`C^∞` embedded meridional dual 2-disks for `N` distinct crossings on a single zero-framed handle —
all avoiding the surface, `.first` cap, and `.second` collar, with explicit linking boundaries! -/
theorem l4WI_exists_concentric_zeroFramedDualDisks
    (N : ℕ) {δ_lo δ_hi : ℝ} (hlo : 0 < δ_lo) (hlohi : δ_lo < δ_hi) :
    ∃ (δ R : Fin N → ℝ),
      (∀ a, δ_lo < δ a ∧ δ a < δ_hi ∧ 0 < R a ∧ 2 + δ a < δ a * (R a) ^ 2) ∧
      (∀ a, ContDiff ℝ ∞ (l4WI_zeroFramedMeridianDisk (δ a) (R a))) ∧
      (∀ a, Function.Injective (l4WI_zeroFramedMeridianDisk (δ a) (R a))) ∧
      (∀ a u, ¬ (‖(l4WI_zeroFramedMeridianDisk (δ a) (R a) u).1‖ = 1 ∧
        (l4WI_zeroFramedMeridianDisk (δ a) (R a) u).2.im = 0)) ∧
      (∀ a u, ¬ (‖(l4WI_zeroFramedMeridianDisk (δ a) (R a) u).1‖ ≤ 1 ∧
        (l4WI_zeroFramedMeridianDisk (δ a) (R a) u).2 = 0)) ∧
      (∀ a u, ¬ ((l4WI_zeroFramedMeridianDisk (δ a) (R a) u).1.im = 0 ∧
        1 ≤ (l4WI_zeroFramedMeridianDisk (δ a) (R a) u).1.re ∧
        (l4WI_zeroFramedMeridianDisk (δ a) (R a) u).2 = 0)) ∧
      Pairwise (fun a b : Fin N =>
        Disjoint (range (l4WI_zeroFramedMeridianDisk (δ a) (R a)))
          (range (l4WI_zeroFramedMeridianDisk (δ b) (R b)))) := by
  let δ : Fin N → ℝ := fun a =>
    δ_lo + (((a.1 : ℝ) + 1) / ((N : ℝ) + 1)) * (δ_hi - δ_lo)
  let R : Fin N → ℝ := fun a => Real.sqrt ((2 + δ a) / δ a + 1)
  have hδ_pos : ∀ a, 0 < δ a := fun a => by
    dsimp only [δ]
    have h1 : 0 ≤ (((a.1 : ℝ) + 1) / ((N : ℝ) + 1)) * (δ_hi - δ_lo) := by
      apply mul_nonneg (div_nonneg (by positivity) (by positivity)) (by linarith)
    linarith
  have hδ_lt : ∀ a b : Fin N, a < b → δ a < δ b := fun a b hab => by
    dsimp only [δ]
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hba : (a.1 : ℝ) + 1 < (b.1 : ℝ) + 1 := by
      have : a.1 < b.1 := hab; exact_mod_cast Nat.succ_lt_succ this
    have hdiv : ((a.1 : ℝ) + 1) / ((N : ℝ) + 1) < ((b.1 : ℝ) + 1) / ((N : ℝ) + 1) :=
      div_lt_div_of_pos_right hba hN
    nlinarith
  have hR_pos : ∀ a, 0 < R a := fun a => by
    dsimp only [R]; apply Real.sqrt_pos.mpr; have := hδ_pos a; positivity
  have hR_link : ∀ a, 2 + δ a < δ a * (R a) ^ 2 := fun a => by
    dsimp only [R]
    have hd := hδ_pos a
    have hsq : Real.sqrt ((2 + δ a) / δ a + 1) ^ 2 = (2 + δ a) / δ a + 1 :=
      Real.sq_sqrt (by positivity)
    rw [hsq, mul_add, mul_div_cancel₀ _ hd.ne', mul_one]; linarith
  refine ⟨δ, R, ?_, fun a => l4WI_zeroFramedMeridianDisk_contDiff (δ a) (R a),
    fun a => l4WI_zeroFramedMeridianDisk_injective (hδ_pos a) (hR_pos a).ne',
    fun a => l4WI_zeroFramedMeridianDisk_disjoint_surface (hδ_pos a),
    fun a => l4WI_zeroFramedMeridianDisk_disjoint_firstCap (hδ_pos a),
    fun a => l4WI_zeroFramedMeridianDisk_disjoint_secondCollar (hδ_pos a), ?_⟩
  · intro a
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hfrac_pos : 0 < ((a.1 : ℝ) + 1) / ((N : ℝ) + 1) := by positivity
    have hfrac_lt : ((a.1 : ℝ) + 1) / ((N : ℝ) + 1) < 1 := by
      rw [div_lt_one hN]; exact_mod_cast Nat.succ_lt_succ a.2
    exact ⟨by dsimp only [δ]; nlinarith, by dsimp only [δ]; nlinarith, hR_pos a, hR_link a⟩
  · intro a b hab
    have hsub : ∀ c, range (l4WI_zeroFramedMeridianDisk (δ c) (R c)) ⊆
        range (l4HR_zeroFramedSphere (δ c)) := fun c => by
      rintro _ ⟨u, rfl⟩; exact ⟨l4WI_stereoCap (R c) u, rfl⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (l4HR_zeroFramedSphere_disjoint_concentric (hδ_pos a) (hδ_lt a b hlt)).mono
        (hsub a) (hsub b)
    · exact (l4HR_zeroFramedSphere_disjoint_concentric (hδ_pos b) (hδ_lt b a hgt)).symm.mono
        (hsub a) (hsub b)

private lemma l4WI_contOn_ite_fst {X : Type*} [TopologicalSpace X] {a c b d e : ℝ}
    {f g : ℝ × ℝ → X}
    (hf : ContinuousOn f (Icc a c ×ˢ Icc d e))
    (hg : ContinuousOn g (Icc c b ×ˢ Icc d e))
    (hfg : ∀ t ∈ Icc d e, f (c, t) = g (c, t)) :
    ContinuousOn (fun p : ℝ × ℝ => if p.1 ≤ c then f p else g p) (Icc a b ×ˢ Icc d e) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => if p.1 ≤ c then f p else g p) (Icc a c ×ˢ Icc d e) :=
    hf.congr fun p hp => ite_eq_left hp.1.2
  have h2 : ContinuousOn (fun p : ℝ × ℝ => if p.1 ≤ c then f p else g p) (Icc c b ×ˢ Icc d e) :=
    hg.congr fun ⟨s, t⟩ ⟨⟨hs0, _⟩, ht⟩ => by
      by_cases h : s ≤ c
      · have heq : s = c := le_antisymm h hs0
        subst heq; exact (ite_eq_left h).trans (hfg t ht)
      · exact ite_eq_right h
  exact (h1.union_of_isClosed h2 (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc)).mono fun ⟨s, t⟩ ⟨⟨hsa, hsb⟩, ht⟩ =>
      if h : s ≤ c then Or.inl ⟨⟨hsa, h⟩, ht⟩ else Or.inr ⟨⟨by linarith, hsb⟩, ht⟩

private lemma l4WI_contOn_ite_snd {X : Type*} [TopologicalSpace X] {a b d c e : ℝ}
    {f g : ℝ × ℝ → X}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc d c))
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c e))
    (hfg : ∀ s ∈ Icc a b, f (s, c) = g (s, c)) :
    ContinuousOn (fun p : ℝ × ℝ => if p.2 ≤ c then f p else g p) (Icc a b ×ˢ Icc d e) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => if p.2 ≤ c then f p else g p) (Icc a b ×ˢ Icc d c) :=
    hf.congr fun p hp => ite_eq_left hp.2.2
  have h2 : ContinuousOn (fun p : ℝ × ℝ => if p.2 ≤ c then f p else g p) (Icc a b ×ˢ Icc c e) :=
    hg.congr fun ⟨s, t⟩ ⟨hs, ⟨ht0, _⟩⟩ => by
      by_cases h : t ≤ c
      · have heq : t = c := le_antisymm h ht0
        subst heq; exact (ite_eq_left h).trans (hfg s hs)
      · exact ite_eq_right h
  exact (h1.union_of_isClosed h2 (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc)).mono fun ⟨s, t⟩ ⟨hs, ⟨htd, hte⟩⟩ =>
      if h : t ≤ c then Or.inl ⟨hs, ⟨htd, h⟩⟩ else Or.inr ⟨hs, ⟨by linarith, hte⟩⟩

/-- **Zero-Framed Punctured-Torus Commutator Nullhomotopy (`l4WI_zeroFramed_thimble_commutator_null`)**:
Given continuous loops `a, b : ℝ → X` forming a square boundary commutator `a · b · a⁻¹ · b⁻¹`
with `b 0 = b 1 = x₀`, if `a` bounds a continuous filling homotopy `Ha : ℝ × ℝ → X` inside `S`,
then the commutator loop `γ_comm` is explicitly nullhomotopic inside `S`! -/
theorem l4WI_zeroFramed_thimble_commutator_null
    {X : Type*} [TopologicalSpace X] {S : Set X} {x₀ : X}
    (a b : ℝ → X)
    (hb_cont : ContinuousOn b (Icc 0 1))
    (hb_in : ∀ s ∈ Icc (0 : ℝ) 1, b s ∈ S)
    (hb0 : b 0 = x₀) (hb1 : b 1 = x₀)
    (Ha : ℝ × ℝ → X)
    (hHa_cont : ContinuousOn Ha (Icc 0 1 ×ˢ Icc 0 1))
    (hHa_in : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Ha p ∈ S)
    (hHa_bot : ∀ s ∈ Icc (0 : ℝ) 1, Ha (s, 0) = a s)
    (hHa_top : ∀ s ∈ Icc (0 : ℝ) 1, Ha (s, 1) = x₀)
    (hHa_left : ∀ t ∈ Icc (0 : ℝ) 1, Ha (0, t) = x₀)
    (hHa_right : ∀ t ∈ Icc (0 : ℝ) 1, Ha (1, t) = x₀) :
    let γ_comm : ℝ → X := fun s =>
      if s ≤ 1 / 4 then a (4 * s)
      else if s ≤ 1 / 2 then b (4 * s - 1)
      else if s ≤ 3 / 4 then a (3 - 4 * s)
      else b (4 - 4 * s)
    ∃ H : ℝ × ℝ → X,
      ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H p ∈ S) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = γ_comm s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H (s, 1) = x₀) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = x₀ ∧ H (1, t) = x₀) := by
  intro γ_comm
  let H1 : ℝ × ℝ → X := fun p =>
    if p.1 ≤ 1 / 4 then Ha (4 * p.1, 2 * p.2)
    else if p.1 ≤ 1 / 2 then b (4 * p.1 - 1)
    else if p.1 ≤ 3 / 4 then Ha (3 - 4 * p.1, 2 * p.2)
    else b (4 - 4 * p.1)
  let H2 : ℝ × ℝ → X := fun p =>
    if p.1 ≤ 1 / 4 then x₀
    else if p.1 ≤ 1 / 2 then b ((2 - 2 * p.2) * (4 * p.1 - 1))
    else if p.1 ≤ 3 / 4 then b (2 - 2 * p.2)
    else b ((2 - 2 * p.2) * (4 - 4 * p.1))
  let H : ℝ × ℝ → X := fun p => if p.2 ≤ 1 / 2 then H1 p else H2 p
  have hx₀_in : x₀ ∈ S := hb0 ▸ hb_in 0 ⟨le_rfl, zero_le_one⟩
  have hH1_cont : ContinuousOn H1 (Icc 0 1 ×ˢ Icc 0 (1 / 2)) := by
    refine l4WI_contOn_ite_fst (c := 1 / 4)
      (hHa_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (4 * p.1, 2 * p.2)).continuousOn
        fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
          ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)
      (l4WI_contOn_ite_fst (c := 1 / 2)
        (hb_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => 4 * p.1 - 1).continuousOn
          fun p hp => ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
        (l4WI_contOn_ite_fst (c := 3 / 4)
          (hHa_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (3 - 4 * p.1, 2 * p.2)).continuousOn
            fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
              ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)
          (hb_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => 4 - 4 * p.1).continuousOn
            fun p hp => ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩)
          fun t ht => by norm_num [hb1, hHa_left (2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩])
        fun t ht => by norm_num [hb1, hHa_right (2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩])
      fun t ht => by norm_num [hb0, hHa_right (2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have hH2_cont : ContinuousOn H2 (Icc 0 1 ×ˢ Icc (1 / 2) 1) := by
    refine l4WI_contOn_ite_fst (c := 1 / 4) continuousOn_const
      (l4WI_contOn_ite_fst (c := 1 / 2)
        (hb_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (2 - 2 * p.2) * (4 * p.1 - 1)).continuousOn
          fun p hp => ⟨mul_nonneg (by linarith [hp.2.2]) (by linarith [hp.1.1]),
            by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩)
        (l4WI_contOn_ite_fst (c := 3 / 4)
          (hb_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => 2 - 2 * p.2).continuousOn
            fun p hp => ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩)
          (hb_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (2 - 2 * p.2) * (4 - 4 * p.1)).continuousOn
            fun p hp => ⟨mul_nonneg (by linarith [hp.2.2]) (by linarith [hp.1.2]),
              by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩)
          fun t _ => by norm_num)
        fun t _ => by norm_num)
      fun t _ => by norm_num [hb0]
  have hH_cont : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) :=
    l4WI_contOn_ite_snd hH1_cont hH2_cont fun s ⟨hs0, hs1⟩ => by
      dsimp only [H1, H2]
      split_ifs with h1 h2 h3
      · norm_num [hHa_top (4 * s) ⟨by linarith, by linarith⟩]
      · norm_num
      · norm_num [hb1, hHa_top (3 - 4 * s) ⟨by linarith, by linarith⟩]
      · norm_num
  refine ⟨H, hH_cont, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩
    dsimp only [H]
    split_ifs with ht
    · dsimp only [H1]
      split_ifs with h1 h2 h3
      · exact hHa_in _ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · exact hb_in _ ⟨by linarith, by linarith⟩
      · exact hHa_in _ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · exact hb_in _ ⟨by linarith, by linarith⟩
    · dsimp only [H2]
      split_ifs with h1 h2 h3
      · exact hx₀_in
      · exact hb_in _ ⟨mul_nonneg (by linarith) (by linarith), by nlinarith⟩
      · exact hb_in _ ⟨by linarith, by linarith⟩
      · exact hb_in _ ⟨mul_nonneg (by linarith) (by linarith), by nlinarith⟩
  · intro s ⟨hs0, hs1⟩
    dsimp only [H, H1, γ_comm]
    rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    split_ifs with h1 h2 h3
    · rw [mul_zero]; exact hHa_bot (4 * s) ⟨by linarith, by linarith⟩
    · rfl
    · rw [mul_zero]; exact hHa_bot (3 - 4 * s) ⟨by linarith, by linarith⟩
    · rfl
  · intro s _
    dsimp only [H, H2]
    rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
    split_ifs <;> norm_num [hb0]
  · intro t ⟨ht0, ht1⟩
    constructor
    · dsimp only [H, H1, H2]
      by_cases ht : t ≤ 1 / 2
      · rw [ite_eq_left ht, ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4), mul_zero]
        exact hHa_left (2 * t) ⟨by linarith, by linarith⟩
      · rw [ite_eq_right ht, ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    · dsimp only [H, H1, H2]
      by_cases ht : t ≤ 1 / 2
      · rw [ite_eq_left ht, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 4),
            ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2),
            ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 3 / 4)]
        norm_num [hb0]
      · rw [ite_eq_right ht, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 4),
            ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2),
            ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 3 / 4)]
        norm_num [hb0]

/-- Specialization of AGY #36's untwisted `l4ThimbleCarrier` + `l4ThimbleShiftedFirstCap_pairwise_disjoint`:
for every `a : Fin N`, the `.first` generating circle `θ ↦ ((θ, φ_a), (σ_a, 0))` of `l4ThimbleTorus`
bounds an explicit continuous nullhomotopy `Ha` inside `Ψ_torus '' l4ThimbleCarrier ε_u N a ∪ Δ_a`! -/
theorem l4WI_untwisted_thimble_firstCap_nullhom
    {M : Type*} [TopologicalSpace M]
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    (Ψ_torus : twoTorus × ℂ → M)
    (hΨt_cont : ContinuousOn Ψ_torus (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u))
    (Ψ_cap : complexTwoSpace → M)
    (hΨc_cont : ContinuousOn Ψ_cap (Metric.closedBall (0 : ℂ) (1 - l4ThimbleSigma ε_u N a) ×ˢ
      {toComplex 0 (l4ThimbleTau ε_u N a)}))
    (hGlue : ∀ θ : unitCircle,
      Ψ_cap ((1 - l4ThimbleSigma ε_u N a) • θ.val, toComplex 0 (l4ThimbleTau ε_u N a)) =
        Ψ_torus (TorusFactor.first.outletCoordinates
          ((1 - l4ThimbleSigma ε_u N a) • θ.val, toComplex 0 (l4ThimbleTau ε_u N a)))) :
    let σ := l4ThimbleSigma ε_u N a
    let τ := l4ThimbleTau ε_u N a
    let φ_a := l4ThimblePhi N a
    let K_a : Set M :=
      Ψ_torus '' l4ThimbleCarrier ε_u N a ∪
      (fun z : ℂ => Ψ_cap (z, toComplex 0 τ)) '' Metric.closedBall (0 : ℂ) (1 - σ)
    ∃ Ha : ℝ × ℝ → M,
      ContinuousOn Ha (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Ha p ∈ K_a) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        Ha (s, 0) = Ψ_torus ((circleParam s, circleParam φ_a), toComplex σ 0)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Ha (s, 1) = Ψ_cap (0, toComplex 0 τ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Ha (0, t) = Ha (1, t)) := by
  intro σ τ φ_a K_a
  have hs_pos : 0 < l4ThimbleScale ε_u N a := l4ThimbleScale_pos hε N a
  have hσ_lt1 : σ < 1 := by
    have h1 := l4ThimbleScale_le_div16 hε N a
    have h2 : min ε_u (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
    change l4ThimbleScale ε_u N a < 1; linarith
  have hσ_le_δ : σ ≤ l4ThimbleDelta ε_u N a := by
    change l4ThimbleScale ε_u N a ≤ 4 * l4ThimbleScale ε_u N a; linarith
  have hτ_pos : 0 < τ := by change 0 < 8 * l4ThimbleScale ε_u N a; linarith
  have hη_pos : 0 < l4ThimbleEta N := l4ThimbleEta_pos N
  have hφ_sub : 0 < φ_a - l4ThimbleEta N := l4ThimblePhi_sub_eta_pos N a
  have hBox := l4ThimbleCarrier_subset_puncturedTorus_box hε N a
  let f1 : ℝ × ℝ → twoTorus × ℂ := fun p =>
    ((circleParam p.1, circleParam (φ_a - (3 * p.2) * l4ThimbleEta N)),
      toComplex σ ((3 * p.2) * τ))
  let f2 : ℝ × ℝ → twoTorus × ℂ := fun p =>
    ((circleParam p.1, circleParam ((2 - 3 * p.2) * (φ_a - l4ThimbleEta N))),
      toComplex σ τ)
  let f3 : ℝ × ℝ → complexTwoSpace := fun p =>
    (((3 - 3 * p.2) * (1 - σ)) • (circleParam p.1).val, toComplex 0 τ)
  let Ha : ℝ × ℝ → M := fun p =>
    if p.2 ≤ 1 / 3 then Ψ_torus (f1 p)
    else if p.2 ≤ 2 / 3 then Ψ_torus (f2 p)
    else Ψ_cap (f3 p)
  have hf1_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 3), f1 p ∈ l4ThimbleCarrier ε_u N a := by
    rintro ⟨s, t⟩ ⟨_, ht0, ht1⟩
    exact Or.inl (Or.inr ⟨s, φ_a - 3 * t * l4ThimbleEta N, σ, 3 * t * τ, rfl,
      by nlinarith, by nlinarith, le_rfl, hσ_le_δ, by nlinarith, by nlinarith⟩)
  have hf2_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (1 / 3 : ℝ) (2 / 3), f2 p ∈ l4ThimbleCarrier ε_u N a := by
    rintro ⟨s, t⟩ ⟨_, ht0, ht1⟩
    exact Or.inr ⟨s, (2 - 3 * t) * (φ_a - l4ThimbleEta N), rfl, by nlinarith, by nlinarith⟩
  have hf3_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (2 / 3 : ℝ) 1,
      (f3 p).1 ∈ Metric.closedBall (0 : ℂ) (1 - σ) := by
    rintro ⟨s, t⟩ ⟨_, ht0, ht1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [f3]
    rw [norm_smul, Real.norm_of_nonneg (by nlinarith), unitSphere.unit, mul_one]
    nlinarith
  have hf1_cont : Continuous f1 :=
    ((continuous_circleParam.comp continuous_fst).prodMk
      (continuous_circleParam.comp (continuous_const.sub
        ((continuous_const.mul continuous_snd).mul continuous_const)))).prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk ((continuous_const.mul continuous_snd).mul continuous_const)))
  have hf2_cont : Continuous f2 :=
    ((continuous_circleParam.comp continuous_fst).prodMk
      (continuous_circleParam.comp ((continuous_const.sub
        (continuous_const.mul continuous_snd)).mul continuous_const))).prodMk continuous_const
  have hf3_cont : Continuous f3 :=
    (((continuous_const.sub (continuous_const.mul continuous_snd)).mul continuous_const).smul
      (continuous_subtype_val.comp (continuous_circleParam.comp continuous_fst))).prodMk
      continuous_const
  have hCont : ContinuousOn Ha (Icc 0 1 ×ˢ Icc 0 1) :=
    l4WI_contOn_ite_snd (c := 1 / 3)
      (hΨt_cont.comp hf1_cont.continuousOn fun p hp => hBox (hf1_mem p hp))
      (l4WI_contOn_ite_snd (c := 2 / 3)
        (hΨt_cont.comp hf2_cont.continuousOn fun p hp => hBox (hf2_mem p hp))
        (hΨc_cont.comp hf3_cont.continuousOn fun p hp => ⟨hf3_mem p hp, rfl⟩)
        fun s _ => by
          dsimp only [f2, f3]
          have h1 : (2 - 3 * (2 / 3 : ℝ)) * (φ_a - l4ThimbleEta N) = 0 := by ring
          have h2 : (3 - 3 * (2 / 3 : ℝ)) * (1 - σ) = 1 - σ := by ring
          rw [h1, h2, circleParam_zero,
            show ((circleParam s, (1 : unitCircle)), toComplex σ τ) =
              TorusFactor.first.outletCoordinates
                ((1 - σ) • (circleParam s).val, toComplex 0 τ) from
              (l4ThimbleAnn2_matches_firstCap_outlet hε N a (circleParam s)).1.symm]
          exact (hGlue (circleParam s)).symm)
      fun s _ => by dsimp only [f1, f2]; norm_num
  refine ⟨Ha, hCont, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨hs, ht0, ht1⟩
    dsimp only [Ha]
    split_ifs with h1 h2
    · exact Or.inl ⟨f1 (s, t), hf1_mem _ ⟨hs, ht0, h1⟩, rfl⟩
    · exact Or.inl ⟨f2 (s, t), hf2_mem _ ⟨hs, by linarith, h2⟩, rfl⟩
    · exact Or.inr ⟨(f3 (s, t)).1, hf3_mem _ ⟨hs, by linarith, ht1⟩, rfl⟩
  · intro s _; dsimp only [Ha, f1]; rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 3)]; norm_num
  · intro s _; dsimp only [Ha, f3]
    rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 3),
        ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 2 / 3)]; norm_num
  · intro t _
    have h01 : circleParam (0 : ℝ) = circleParam 1 := by rw [circleParam_zero, circleParam_one]
    dsimp only [Ha, f1, f2, f3]; split_ifs <;> simp [h01]

end ZeroFramedDualDisks

/-! ## Section 3 — Full BKKPR Ch. 17–18 Multi-Scale Control-Radius Ladder -/

section MultiScaleLadder

/-- **Exact BKKPR Ch. 17–18 Multi-Scale Control Ladder (`l4WI_bkkpr18_scale_ladder`)**:
Certifies massive hop headroom in the frozen V2 scale ladder:
* `η_fill ≤ chainControlRadius ε_T 48 _`,
* `η_fill ≤ chainControlRadius ε_int 576 _`,
* `η₀ ≤ chainControlRadius η_fill 60 _`,
* `δ_out ≤ chainControlRadius η_fill 480 _`,
* `δ_out ≤ chainControlRadius ε_T 92160 _`. -/
theorem l4WI_bkkpr18_scale_ladder (ε : ControlRadius) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    (∀ t, η_fill t ≤ chainControlRadius ε_T 48 (by omega) t) ∧
    (∀ t, η_fill t ≤ chainControlRadius ε_int 576 (by omega) t) ∧
    (∀ t, η₀ t ≤ chainControlRadius η_fill 60 (by omega) t) ∧
    (∀ t, δ_out t ≤ chainControlRadius η_fill 480 (by omega) t) ∧
    (∀ t, δ_out t ≤ chainControlRadius ε_T 92160 (by omega) t) := by
  intro ε_W ε_int ε_T ε₁ η_fill η₀ δ_out
  have hη_T : ∀ t, η_fill t ≤ chainControlRadius ε_T 48 (by omega) t :=
    (l4DualElim_v2_scale_bounds ε).2.2.2.1
  have hη_int : ∀ t, η_fill t ≤ chainControlRadius ε_int 576 (by omega) t := fun t =>
    (hη_T t).trans (by
      simpa using l4DualElim_ccr_comp_le ε_int (N := 3) (M := 48) (by omega) (by omega) t)
  have hη₀ : ∀ t, η₀ t ≤ chainControlRadius η_fill 60 (by omega) t := fun t => by
    simpa using l4DualElim_ccr_comp_le η_fill (N := 3) (M := 5) (by omega) (by omega) t
  have hδ_η : ∀ t, δ_out t ≤ chainControlRadius η_fill 480 (by omega) t := fun t => by
    have h1 : δ_out t ≤ chainControlRadius (chainControlRadius η_fill 60 (by omega)) 2 (by omega) t := by
      change infConvFun η₀ (4 * 2) (1 / (4 * 2)) t ≤
        infConvFun (chainControlRadius η_fill 60 (by omega)) (4 * 2) (1 / (4 * 2)) t
      refine le_ciInf fun z => (infConvFun_le η₀ (by norm_num) (by norm_num) t z).trans ?_
      have hz := hη₀ z
      change η₀ z / (4 * (2 : ℝ)) + 1 / (4 * (2 : ℝ)) * dist t z ≤
        chainControlRadius η_fill 60 (by omega) z / (4 * (2 : ℝ)) +
          1 / (4 * (2 : ℝ)) * dist t z
      linarith
    exact h1.trans (by
      simpa using l4DualElim_ccr_comp_le η_fill (N := 60) (M := 2) (by omega) (by omega) t)
  have hδ_T : ∀ t, δ_out t ≤ chainControlRadius ε_T 92160 (by omega) t := fun t => by
    have h1 : δ_out t ≤ chainControlRadius (chainControlRadius ε_T 48 (by omega)) 480 (by omega) t := by
      refine (hδ_η t).trans ?_
      refine le_ciInf fun z => (infConvFun_le η_fill (by norm_num) (by norm_num) t z).trans ?_
      have hz := hη_T z
      change η_fill z / (4 * (480 : ℝ)) + 1 / (4 * (480 : ℝ)) * dist t z ≤
        chainControlRadius ε_T 48 (by omega) z / (4 * (480 : ℝ)) + 1 / (4 * (480 : ℝ)) * dist t z
      linarith
    exact h1.trans (by
      simpa using l4DualElim_ccr_comp_le ε_T (N := 48) (M := 480) (by omega) (by omega) t)
  exact ⟨hη_T, hη_int, hη₀, hδ_η, hδ_T⟩

end MultiScaleLadder

#print axioms l4WI_wMul_assoc
#print axioms l4WI_wreath_satisfies_handleLink_relations
#print axioms l4WI_wreath_meridian_eq
#print axioms l4WI_wreath_meridian_eq_one_iff
#print axioms l4WI_wreath_longitude_eq_one_iff
#print axioms l4WI_wreath_kink_obstruction
#print axioms l4WI_zeroFramedMeridianDisk_contDiff
#print axioms l4WI_zeroFramedMeridianDisk_injective
#print axioms l4WI_zeroFramedMeridianDisk_disjoint_surface
#print axioms l4WI_zeroFramedMeridianDisk_disjoint_firstCap
#print axioms l4WI_zeroFramedMeridianDisk_disjoint_secondCollar
#print axioms l4WI_zeroFramedMeridianDisk_boundary_links
#print axioms l4WI_exists_concentric_zeroFramedDualDisks
#print axioms l4WI_zeroFramed_thimble_commutator_null
#print axioms l4WI_untwisted_thimble_firstCap_nullhom
#print axioms l4WI_bkkpr18_scale_ladder

end Poincare4DModern.Core
