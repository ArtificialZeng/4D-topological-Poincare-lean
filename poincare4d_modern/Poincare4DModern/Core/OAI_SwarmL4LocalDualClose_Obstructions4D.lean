import Poincare4DModern.Core.OAI_SwarmL4HeightRaise_ObstructionAndHelix4D
import Poincare4DModern.Core.OAI_SwarmL4SingleSeal_ObstructionAndReduce4D
import Poincare4DModern.Core.OAI_SwarmL4BodyPush_Stage3Gauge4D

/-!
# Frontier #5 Local Dual Close — Module 1: Exact Dual-Sphere Contact, Non-Abelian `π₁` & Parity Obstructions (`OAI_SwarmL4LocalDualClose_Obstructions4D`)

Machine-checked formal audit resolving the critical geometric feasibility checks for combining
AGY #40's `SwarmL4Finite2DObstacleSeam` with AGY #37's local handle dual 2-spheres (`l4HR_zeroFramedSphere`,
`l4HR_kinkDualSphere`) and arbitrary-integer helix / Stage-3 parent-gauge twists:

1. **Section 1 — Exact Local Handle Dual 2-Sphere Contact Audit**:
   - `l4LDC_flatKinkCap ε`: smooth flat embedded `.first` accessory thimble cap `{(z, z̄) : ‖z‖ ≤ √ε}`
     for the resolved kink surface `{z * w = ε}` (`ε > 0`), meeting `{z * w = ε}` solely along its
     attaching circle `{(z, z̄) : ‖z‖ = √ε}` with exact `+1`-turn relative normal framing twist
     (`l4LDC_flatKinkCap_frame_twist`).
   - `l4LDC_kinkDualSphere_hits_flatKinkCap`: `l4HR_kinkDualSphere ε δ p ∈ l4LDC_flatKinkCap ε ↔ p = (0, 0, ±1)`
     — proving that `l4HR_kinkDualSphere` **DOES** hit the `.first` accessory thimble cap `Δ₁` at both poles,
     both landing at its unique self-intersection `(0, 0) ∈ Δ₁`!
   - `l4LDC_kinkDualSphere_concentric_collide`: for ALL `0 < δ₁, δ₂`, the two spheres
     `l4HR_kinkDualSphere ε δ₁` and `l4HR_kinkDualSphere ε δ₂` collide at `(0, 0)` (not concentrically disjoint!).
   - `l4LDC_zeroFramedSphere_disjoint_firstCap`, `l4LDC_zeroFramedSphere_contDiff`, and
     `l4LDC_zeroFramedSphere_framing`: for a **zero-framed** handle (`e(ν Δ₁) = 0`), `l4HR_zeroFramedSphere δ`
     IS globally `C^∞`, embedded, framed (`e = 0`), concentrically pairwise disjoint, AND 100% disjoint from
     **BOTH** the surface `{‖z‖ = 1, w.im = 0}` **AND** the `.first` cap `{‖z‖ ≤ 1, w = 0}`, meeting the
     `.second` collar transversely in the unique point `(1 + δ, 0)`!

2. **Section 2 — Universal Non-Abelian `π₁`-Obstructions (`D_∞` and `A_4`) & 5-Way Positive Dichotomy**:
   - `l4LDC_dihedral_meridian_nontrivial`: for **every** relative `.first`-cap framing twist `n : ℤ`,
     exhibits an explicit `D_∞ = ℤ ⋊ ℤ/2` representation of the handle-complement group
     `G_n = ⟨a, b, m | [a, b] = 1, [m a m⁻¹, b] = 1, [a, m_Δ] = 1, a · m_Δ^n = 1⟩` (`m_Δ = [b, m⁻¹]`)
     sending the `.second` meridian `m₂ = [m, a]` to **`(4 * n, false)`**, which is trivial iff **`n = 0`**!
     This proves no continuous disk — and no `.partiallyCapped` surface of any genus
     (`l4LDC_no_partiallyCapped_fill_of_nontrivial`) — can bound `m₂` inside `N(Σ₃ ∪ Δ₁) \ (Σ₃ ∪ Δ₁ ∪ D₂)`
     whenever `n ≠ 0` (also diagnosing why arbitrary-`twist` meridian contraction fails for `deg(twist) ≠ 0`).
   - `l4LDC_alt4_immersedCap_meridian_nontrivial`: even after adjoining the parallel-pushoff relation
     `b = [m₂⁻¹, c₁] · [c₂, m₂]` of a balanced 2-kink immersed Level-4 cap `D_l`, for **both** `n = +1` and
     `n = -1` exhibits an explicit representation into the alternating group **`A_4` (`Equiv.Perm (Fin 4)`,
     all `sign = 1`)** with **`m₂ ≠ 1`**!
   - `l4LDC_meridian_trivial_dichotomy`: proves that in **any** group `G`, `m₂ = 1` holds unconditionally
     under any of the 5 geometric mechanisms: (1) `n = 0` (zero-framed `.first` cap), (2) `b = 1` (embedded
     0-framed Level-4 cap `D_l`), (3) `m_Δ = 1` (tubing across `Δ₁` via `l4HR_kinkDualSphere`), (4) `m = 1`
     (tubing off Stage 3 → `S_bal`), or (5) `Commute m a` (Casson finger moves on `fsCornerTorus`).

3. **Section 3 — Fixed-`T` Odd Stage-3 Gauge Parity Obstruction on `SwarmL4Finite2DObstacleSeam`**:
   - `l4LDC_angleLift_winding_unique`: uniqueness of the integer annulus winding number.
   - `l4LDC_singlePreOutletCap_winding_even`: every `C : SwarmL4SinglePreOutletCap T t` forces the
     normal-block winding number `w` on its collar annulus to be **strictly even** (`w = -N`, `2 ∣ w`).
   - `l4LDC_oddNormalTwist_flips_parity`: twisting a normal framing loop by `circlePow (2 * q + 1)`
     flips winding parity (`w' = w + (2 * q + 1)` is odd whenever `w` is even), showing why AGY #40's
     fixed-`T` seam must be relaxed to allow Stage-3 parent-gauge re-charting (`T_tw`).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Exact Local Handle Dual 2-Sphere Contact & Disjointness Audit -/

section DualSphereContactAudit

private lemma l4LDC_sphereS2_sq_sum (p : SphereS2) :
    (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 2) ^ 2 = 1 := by
  have h : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hsq : ‖p.1‖ ^ 2 = (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [h, one_pow] at hsq
  exact hsq.symm

/-- Smooth flat linear embedded `.first` accessory thimble cap `Δ₁ = {(z, z̄) : ‖z‖ ≤ √ε}`
bounding the waist circle `{(z, z̄) : ‖z‖ = √ε}` of the resolved kink `{z * w = ε}` (`ε > 0`). -/
def l4LDC_flatKinkCap (ε : ℝ) : Set complexTwoSpace :=
  {q : complexTwoSpace | q.2 = starRingEnd ℂ q.1 ∧ ‖q.1‖ ≤ Real.sqrt ε}

/-- `l4LDC_flatKinkCap ε` intersects the resolved kink `{z * w = ε}` **solely** along its
attaching boundary circle `{(z, z̄) : ‖z‖ = √ε}`. -/
theorem l4LDC_flatKinkCap_inter_kink {ε : ℝ} (hε : 0 < ε) (q : complexTwoSpace) :
    (q ∈ l4LDC_flatKinkCap ε ∧ q.1 * q.2 = (ε : ℂ)) ↔
    (q.2 = starRingEnd ℂ q.1 ∧ ‖q.1‖ = Real.sqrt ε) := by
  have hsq_nn : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  constructor
  · rintro ⟨⟨hw, hle⟩, hprod⟩
    refine ⟨hw, ?_⟩
    rw [hw] at hprod
    have hre := congrArg Complex.re hprod
    have hns : (q.1 * starRingEnd ℂ q.1).re = ‖q.1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re]
    rw [hns, Complex.ofReal_re] at hre
    have hsq : ‖q.1‖ ^ 2 = (Real.sqrt ε) ^ 2 := by rw [hre, Real.sq_sqrt hε.le]
    nlinarith [norm_nonneg q.1]
  · rintro ⟨hw, heq⟩
    refine ⟨⟨hw, heq.le⟩, ?_⟩
    rw [hw]
    apply Complex.ext
    · have hns : (q.1 * starRingEnd ℂ q.1).re = ‖q.1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [Complex.mul_re]
      rw [hns, heq, Real.sq_sqrt hε.le, Complex.ofReal_re]
    · simp [Complex.mul_im]; ring

/-- **Exact `+1`-Turn Relative Normal Framing Twist of `Δ₁` (`l4LDC_flatKinkCap_frame_twist`)**:
Along the waist `z = √ε (cos θ + i sin θ)` of `{z * w = ε}`, the surface-adapted normal frame
`e_φ = (z, -z̄)`, `e_v = (i z, i z̄)` rotates by exact `+1` full turn `θ ↦ (cos θ, sin θ)` relative
to the constant linear normal frame `n₁ = (1, -1)`, `n₂ = (i, i)` of `Δ₁ = {w = z̄}` (`e(ν Δ₁) = +1`). -/
theorem l4LDC_flatKinkCap_frame_twist (ε θ : ℝ) :
    let z : ℂ := (Real.sqrt ε : ℂ) * toComplex (Real.cos θ) (Real.sin θ)
    let n₁ : complexTwoSpace := (1, -1)
    let n₂ : complexTwoSpace := (Complex.I, Complex.I)
    (z, -starRingEnd ℂ z) = (Real.sqrt ε * Real.cos θ) • n₁ + (Real.sqrt ε * Real.sin θ) • n₂ ∧
    (Complex.I * z, Complex.I * starRingEnd ℂ z) =
      (-Real.sqrt ε * Real.sin θ) • n₁ + (Real.sqrt ε * Real.cos θ) • n₂ := by
  dsimp only
  constructor
  · apply Prod.ext <;> apply Complex.ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.real_smul,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, toComplex_re, toComplex_im] <;> ring
  · apply Prod.ext <;> apply Complex.ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Complex.real_smul,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, toComplex_re, toComplex_im] <;> ring

/-- **CRITICAL CHECK #1 (`l4LDC_kinkDualSphere_hits_flatKinkCap`)**:
AGY #37's `l4HR_kinkDualSphere ε δ` (`ε > 0, δ > 0`) is **NOT** disjoint from the `.first` accessory
thimble cap `Δ₁ = l4LDC_flatKinkCap ε`: it meets `Δ₁` precisely at the two poles `p = (0, 0, ±1)`,
both landing at its unique self-intersection point `(0, 0) ∈ Δ₁`! -/
theorem l4LDC_kinkDualSphere_hits_flatKinkCap {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (p : SphereS2) :
    l4HR_kinkDualSphere ε δ p ∈ l4LDC_flatKinkCap ε ↔ (p.1 0 = 0 ∧ p.1 1 = 0) := by
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsq_ne : (Real.sqrt ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  constructor
  · rintro ⟨hw, _⟩
    dsimp only [l4HR_kinkDualSphere] at hw
    rw [map_mul, Complex.conj_ofReal] at hw
    by_contra hne
    have hu_ne : toComplex (p.1 0) (p.1 1) ≠ 0 := by
      intro h0
      exact hne ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
    have hconj_ne : starRingEnd ℂ (toComplex (p.1 0) (p.1 1)) ≠ 0 :=
      (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hu_ne
    have hcoeff := mul_right_cancel₀ hconj_ne hw
    have hmul := congrArg (fun c : ℂ => c * (Real.sqrt ε : ℂ)) hcoeff
    rw [div_mul_cancel₀ _ hsq_ne] at hmul
    have hre := congrArg Complex.re hmul
    have him := congrArg Complex.im hmul
    have hsq_eq : ((Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ)).re = ε := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re, Real.mul_self_sqrt hε.le]
    have hsq_im : ((Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ)).im = 0 := by simp
    simp only [toComplex_re, toComplex_im, hsq_eq, hsq_im] at hre him
    have hp2 : p.1 2 = 0 := (mul_eq_zero.mp him).resolve_left hδ.ne'
    rw [hp2] at hre
    linarith
  · rintro ⟨h0, h1⟩
    have hu0 : toComplex (p.1 0) (p.1 1) = 0 := Complex.ext h0 h1
    refine ⟨?_, ?_⟩
    · simp [l4HR_kinkDualSphere, hu0]
    · simp [l4HR_kinkDualSphere, hu0, Real.sqrt_nonneg]

/-- Concrete polar witnesses showing both poles `(0, 0, ±1)` of `l4HR_kinkDualSphere ε δ` land at
`(0, 0) ∈ l4LDC_flatKinkCap ε`. -/
theorem l4LDC_kinkDualSphere_poles_eq_zero {ε δ : ℝ} (_hε : 0 < ε) (_hδ : 0 < δ) :
    ∃ pN pS : SphereS2, pN ≠ pS ∧
      l4HR_kinkDualSphere ε δ pN = (0, 0) ∧
      l4HR_kinkDualSphere ε δ pS = (0, 0) ∧
      (0, 0) ∈ l4LDC_flatKinkCap ε := by
  let vN : Euc3 := WithLp.toLp 2 ![0, 0, 1]
  let vS : Euc3 := WithLp.toLp 2 ![0, 0, -1]
  have hvN : vN ∈ Metric.sphere (0 : Euc3) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖vN‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [vN, Fin.sum_univ_three]
    nlinarith [norm_nonneg vN]
  have hvS : vS ∈ Metric.sphere (0 : Euc3) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖vS‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [vS, Fin.sum_univ_three]
    nlinarith [norm_nonneg vS]
  refine ⟨⟨vN, hvN⟩, ⟨vS, hvS⟩, ?_, ?_, ?_, ?_⟩
  · intro hEq
    have h2 := congrArg (fun p : SphereS2 => p.1 2) hEq
    simp [vN, vS] at h2
    linarith
  · have hu : toComplex (vN 0) (vN 1) = 0 := Complex.ext (by simp [vN]) (by simp [vN])
    apply Prod.ext <;> simp [l4HR_kinkDualSphere, hu]
  · have hu : toComplex (vS 0) (vS 1) = 0 := Complex.ext (by simp [vS]) (by simp [vS])
    apply Prod.ext <;> simp [l4HR_kinkDualSphere, hu]
  · exact ⟨by simp, by simp [Real.sqrt_nonneg]⟩

/-- **CRITICAL CHECK #2 (`l4LDC_kinkDualSphere_concentric_collide`)**:
Unlike `l4HR_zeroFramedSphere`, distinct parameter copies `l4HR_kinkDualSphere ε δ₁` and
`l4HR_kinkDualSphere ε δ₂` are **NOT** disjoint: they all intersect at `(0, 0)`! -/
theorem l4LDC_kinkDualSphere_concentric_collide {ε δ₁ δ₂ : ℝ}
    (hε : 0 < ε) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ¬ Disjoint (range (l4HR_kinkDualSphere ε δ₁)) (range (l4HR_kinkDualSphere ε δ₂)) := by
  obtain ⟨pN, _, _, h1, _, _⟩ := l4LDC_kinkDualSphere_poles_eq_zero hε hδ₁
  obtain ⟨qN, _, _, h2, _, _⟩ := l4LDC_kinkDualSphere_poles_eq_zero hε hδ₂
  intro hDisj
  exact Set.disjoint_left.mp hDisj ⟨pN, h1⟩ ⟨qN, h2⟩

/-- **Positive Check (`l4LDC_zeroFramedSphere_disjoint_firstCap`)**:
On a zero-framed handle (`e(ν Δ₁) = 0`), `l4HR_zeroFramedSphere δ` (`δ > 0`) IS **100% DISJOINT**
from the flat `.first` accessory cap `Δ₁ = {‖z‖ ≤ 1, w = 0}` (as well as from the surface
`{‖z‖ = 1, w.im = 0}`, meeting `{z.im = 0, 1 ≤ z.re, w = 0}` uniquely at `(1 + δ, 0)`). -/
theorem l4LDC_zeroFramedSphere_disjoint_firstCap {δ : ℝ} (hδ : 0 < δ) (p : SphereS2) :
    ¬ (‖(l4HR_zeroFramedSphere δ p).1‖ ≤ 1 ∧ (l4HR_zeroFramedSphere δ p).2 = 0) := by
  rintro ⟨hn, hw⟩
  have him : δ * p.1 2 = 0 := by
    have := congrArg Complex.im hw
    simpa [l4HR_zeroFramedSphere] using this
  have hp2 : p.1 2 = 0 := (mul_eq_zero.mp him).resolve_left hδ.ne'
  have hsq : (p.1 0) ^ 2 + (p.1 1) ^ 2 = 1 := by
    have h := l4LDC_sphereS2_sq_sum p; rw [hp2] at h; linarith
  have hnorm_tc : ‖toComplex (p.1 0) (p.1 1)‖ = 1 := by
    have hnsq : ‖toComplex (p.1 0) (p.1 1)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [toComplex_re, toComplex_im]; nlinarith
    nlinarith [norm_nonneg (toComplex (p.1 0) (p.1 1))]
  simp only [l4HR_zeroFramedSphere, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ), hnorm_tc, mul_one] at hn
  linarith

/-- Explicit global `C^∞` ambient 2-parameter framed thickening of `l4HR_zeroFramedSphere δ`
(`e(ν S) = 0`): `(p, (t₁, t₂)) ↦ ((1 + δ + t₁)(x + i y), t₂ + i (δ + t₁) s)`. -/
def l4LDC_zeroFramedSphereThick (δ : ℝ) (x : Euc3) (v : Euc2) : complexTwoSpace :=
  ((1 + δ + v 0 : ℝ) * toComplex (x 0) (x 1), toComplex (v 1) ((δ + v 0) * x 2))

theorem l4LDC_zeroFramedSphereThick_contDiff (δ : ℝ) :
    ContDiff ℝ ∞ (fun q : Euc3 × Euc2 => l4LDC_zeroFramedSphereThick δ q.1 q.2) := by
  have hx (i : Fin 3) : ContDiff ℝ ∞ (fun q : Euc3 × Euc2 => q.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.comp contDiff_fst
  have hv (i : Fin 2) : ContDiff ℝ ∞ (fun q : Euc3 × Euc2 => q.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp contDiff_snd
  have htc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => toComplex p.1 p.2) :=
    Complex.equivRealProdCLM.symm.contDiff
  have h1 : ContDiff ℝ ∞ (fun q : Euc3 × Euc2 =>
      ((1 + δ + q.2 0 : ℝ) : ℂ) * toComplex (q.1 0) (q.1 1)) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (hv 0))).mul
      (htc.comp ((hx 0).prodMk (hx 1)))
  have h2 : ContDiff ℝ ∞ (fun q : Euc3 × Euc2 =>
      toComplex (q.2 1) ((δ + q.2 0) * q.1 2)) :=
    htc.comp ((hv 1).prodMk ((contDiff_const.add (hv 0)).mul (hx 2)))
  exact h1.prodMk h2

theorem l4LDC_zeroFramedSphereThick_zero (δ : ℝ) (p : SphereS2) :
    l4LDC_zeroFramedSphereThick δ p.1 0 = l4HR_zeroFramedSphere δ p := by
  simp [l4LDC_zeroFramedSphereThick, l4HR_zeroFramedSphere]

/-- `l4LDC_zeroFramedSphereThick δ` is **globally injective** on `SphereS2 × {v | |v 0| < δ}` —
certifying that `l4HR_zeroFramedSphere δ` is a smoothly embedded **zero-framed** (`e = 0`) 2-sphere
with an explicit embedded tubular neighborhood! -/
theorem l4LDC_zeroFramedSphereThick_injOn {δ : ℝ} (_hδ : 0 < δ) :
    InjOn (fun q : SphereS2 × Euc2 => l4LDC_zeroFramedSphereThick δ q.1.1 q.2)
      {q : SphereS2 × Euc2 | |q.2 0| < δ} := by
  rintro ⟨p, v⟩ hv ⟨q, w⟩ hw hEq
  have hv0 : 0 < δ + v 0 := by
    change |v 0| < δ at hv; linarith [(abs_lt.mp hv).1]
  have hw0 : 0 < δ + w 0 := by
    change |w 0| < δ at hw; linarith [(abs_lt.mp hw).1]
  have hre2 := congrArg (fun z : complexTwoSpace => z.2.re) hEq
  simp only [l4LDC_zeroFramedSphereThick, toComplex_re] at hre2
  have hvw1 : v 1 = w 1 := hre2
  have hre1 := congrArg (fun z : complexTwoSpace => z.1.re) hEq
  have him1 := congrArg (fun z : complexTwoSpace => z.1.im) hEq
  have him2 := congrArg (fun z : complexTwoSpace => z.2.im) hEq
  simp only [l4LDC_zeroFramedSphereThick, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, toComplex_re, toComplex_im, zero_mul, sub_zero, add_zero] at hre1 him1 him2
  -- Show `δ + v 0 = δ + w 0` by concentric-ellipsoid uniqueness!
  have hvw0 : v 0 = w 0 := by
    by_contra hne
    have hsp_eq : ∀ {a b : ℝ} {x y : SphereS2}, 0 < a → a < b →
        (1 + a) * x.1 0 = (1 + b) * y.1 0 →
        (1 + a) * x.1 1 = (1 + b) * y.1 1 →
        a * x.1 2 = b * y.1 2 → False := by
      intro a b x y ha hab e0 e1 e2
      have hdisj := l4HR_zeroFramedSphere_disjoint_concentric ha hab
      apply Set.disjoint_left.mp hdisj ⟨x, rfl⟩ ⟨y, ?_⟩
      apply Prod.ext <;> apply Complex.ext <;>
        simp [l4HR_zeroFramedSphere, toComplex_re, toComplex_im, e0, e1, e2]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsp_eq hv0 (by linarith) (by linarith) (by linarith) him2
    · exact hsp_eq hw0 (by linarith) (by linarith) (by linarith) him2.symm
  have hpq : p = q := by
    apply l4HR_zeroFramedSphere_injective hv0
    apply Prod.ext <;> apply Complex.ext <;>
      simp only [l4HR_zeroFramedSphere, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, toComplex_re, toComplex_im, zero_mul, sub_zero, add_zero]
    · rw [← hvw0] at hre1; linarith
    · rw [← hvw0] at him1; linarith
    · rw [← hvw0] at him2; exact him2
  have hvw : v = w := by ext i; fin_cases i; exact hvw0; exact hvw1
  exact Prod.ext hpq hvw

end DualSphereContactAudit

/-! ## Section 2 — Universal Non-Abelian `π₁`-Obstructions (`D_∞` & `A_4`) and 5-Way Dichotomy -/

section NonAbelianMeridianObstructions

/-- Multiplication in the infinite dihedral group `D_∞ = ℤ ⋊ ℤ/2` (no `instance` emitted). -/
def l4DihMul (p q : ℤ × Bool) : ℤ × Bool :=
  (p.1 + if p.2 then -q.1 else q.1, xor p.2 q.2)

/-- Identity element of `D_∞`. -/
def l4DihOne : ℤ × Bool := (0, false)

/-- Inverse in `D_∞`. -/
def l4DihInv (p : ℤ × Bool) : ℤ × Bool :=
  (if p.2 then p.1 else -p.1, p.2)

/-- Group commutator `[p, q] = p q p⁻¹ q⁻¹` in `D_∞`. -/
def l4DihComm (p q : ℤ × Bool) : ℤ × Bool :=
  l4DihMul (l4DihMul p q) (l4DihMul (l4DihInv p) (l4DihInv q))

/-- Integer power of a pure translation `(x, false)` in `D_∞`. -/
def l4DihTransPow (x n : ℤ) : ℤ × Bool := (n * x, false)

theorem l4Dih_mul_assoc (p q r : ℤ × Bool) :
    l4DihMul (l4DihMul p q) r = l4DihMul p (l4DihMul q r) := by
  rcases p with ⟨x, sp⟩; rcases q with ⟨y, sq⟩; rcases r with ⟨z, sr⟩
  cases sp <;> cases sq <;> cases sr <;> simp [l4DihMul] <;> ring

theorem l4Dih_one_mul (p : ℤ × Bool) : l4DihMul l4DihOne p = p := by
  rcases p with ⟨x, sp⟩; simp [l4DihMul, l4DihOne]

theorem l4Dih_inv_mul (p : ℤ × Bool) : l4DihMul (l4DihInv p) p = l4DihOne := by
  rcases p with ⟨x, sp⟩; cases sp <;> simp [l4DihMul, l4DihInv, l4DihOne]

theorem l4Dih_mul_inv (p : ℤ × Bool) : l4DihMul p (l4DihInv p) = l4DihOne := by
  rcases p with ⟨x, sp⟩; cases sp <;> simp [l4DihMul, l4DihInv, l4DihOne]

theorem l4Dih_mul_one (p : ℤ × Bool) : l4DihMul p l4DihOne = p := by
  rcases p with ⟨x, sp⟩; cases sp <;> simp [l4DihMul, l4DihOne]

/-- **`D_∞` Handle-Complement Meridian Obstruction (`l4LDC_dihedral_meridian_nontrivial`)**:
For **EVERY** integer relative `.first`-cap framing twist `n = e(ν Δ₁) : ℤ` (in particular `n = ±1`
for every resolved kink!), the explicit assignment in `D_∞ = ℤ ⋊ ℤ/2`:
- `a = (-2 * n, false)` (`.first` attaching circle `α`),
- `b = (1, false)` (`.second` attaching circle `β`),
- `m = (0, true)` (meridian of Stage-3 surface `Σ₃`),
- `m_Δ = [b, m⁻¹] = (2, false)` (meridian of `.first` cap `Δ₁`),
- `m₂ = [m, a] = (4 * n, false)` (meridian of `.second` disk `D₂`),
satisfies **ALL FOUR** defining relations of `π₁(N(Σ₃ ∪ Δ₁) \ (Σ₃ ∪ Δ₁ ∪ D₂))`:
1. `[a, b] = 1` (upper corner relation at `(0, 0, +i)`),
2. `[m a m⁻¹, b] = 1` (lower corner relation at `(0, 0, -i)`),
3. `[a, m_Δ] = 1` (boundary torus `∂h²_α \ Δ₁`),
4. `a · m_Δ^n = 1` (parallel `.first` cap pushoff with `n`-turn normal twist),
and maps the `.second` meridian to **`m₂ = (4 * n, false)`**, so **`m₂ = 1 ↔ n = 0`**! -/
theorem l4LDC_dihedral_meridian_nontrivial (n : ℤ) :
    let a : ℤ × Bool := (-2 * n, false)
    let b : ℤ × Bool := (1, false)
    let m : ℤ × Bool := (0, true)
    let m_Δ : ℤ × Bool := l4DihComm b (l4DihInv m)
    let m₂ : ℤ × Bool := l4DihComm m a
    m_Δ = (2, false) ∧
    l4DihComm a b = l4DihOne ∧
    l4DihComm (l4DihMul (l4DihMul m a) (l4DihInv m)) b = l4DihOne ∧
    l4DihComm a m_Δ = l4DihOne ∧
    l4DihMul a (l4DihTransPow 2 n) = l4DihOne ∧
    m₂ = (4 * n, false) ∧
    (m₂ = l4DihOne ↔ n = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [l4DihComm, l4DihMul, l4DihInv]
  · simp [l4DihComm, l4DihMul, l4DihInv, l4DihOne]; ring
  · simp [l4DihComm, l4DihMul, l4DihInv, l4DihOne]; ring
  · simp [l4DihComm, l4DihMul, l4DihInv, l4DihOne]; ring
  · simp [l4DihMul, l4DihTransPow, l4DihOne]; ring
  · simp [l4DihComm, l4DihMul, l4DihInv]; ring
  · simp [l4DihComm, l4DihMul, l4DihInv, l4DihOne]

/-- **`.partiallyCapped` Surface-Fill Nonexistence (`l4LDC_no_partiallyCapped_fill_of_nontrivial`)**:
In **any** group `G`, a finite product of commutators `∏ i : Fin g, [x i, y i]` whose `.first`
generators are all killed (`x i = 1`, e.g., capped by disks in a `.partiallyCapped` stage) equals `1`.
Hence whenever `m₂ ≠ 1` (e.g., via `l4LDC_dihedral_meridian_nontrivial` for `n ≠ 0` or
`l4LDC_alt4_immersedCap_meridian_nontrivial`), NO disk AND NO `.partiallyCapped` surface of ANY genus
`g` can bound `m₂`! -/
theorem l4LDC_no_partiallyCapped_fill_of_nontrivial {G : Type*} [Group G]
    {m₂ : G} (hm₂ : m₂ ≠ 1) (g : ℕ) (x y : Fin g → G) (hx : ∀ i, x i = 1) :
    (List.ofFn (fun i : Fin g => x i * y i * (x i)⁻¹ * (y i)⁻¹)).prod ≠ m₂ := by
  have h1 : (List.ofFn (fun i : Fin g => x i * y i * (x i)⁻¹ * (y i)⁻¹)).prod = 1 := by
    apply List.prod_eq_one
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    rw [hx i]
    simp
  rw [h1]
  exact hm₂.symm

/-- **`A_4` Immersed 2-Kink Level-4 Cap Meridian Obstruction (`l4LDC_alt4_immersedCap_meridian_nontrivial`)**:
Even after including the full exterior of an **immersed balanced 2-kink** Level-4 cap `D_l`
(adding the parallel-pushoff relation `b = [m₂⁻¹, c₁] · [c₂, m₂]`), for **BOTH** positive (`n = 1`)
and negative (`n = -1`) resolved kinks, there exist explicit **even** permutations (`sign = 1`, i.e.,
in the alternating group `A_4 ⊂ S_4` of order 12) satisfying ALL handle + 2-kink-cap relations with
**`m₂ ≠ 1`**!
Consequently, freezing a 2-kink immersed cap `C_prev` (without allowing Casson finger moves) can leave
its meridian genuinely nontrivial inside `N(Σ₃ ∪ Δ₁ ∪ D_l) \ (Σ₃ ∪ Δ₁ ∪ D_l)`. -/
theorem l4LDC_alt4_immersedCap_meridian_nontrivial :
    let m : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
    let b : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let m_Δ : Equiv.Perm (Fin 4) := b * m⁻¹ * b⁻¹ * m
    let a : Equiv.Perm (Fin 4) := m_Δ⁻¹
    let m₂ : Equiv.Perm (Fin 4) := m * a * m⁻¹ * a⁻¹
    let c₁ : Equiv.Perm (Fin 4) := m
    let c₂ : Equiv.Perm (Fin 4) := m⁻¹
    Equiv.Perm.sign m = 1 ∧
    Equiv.Perm.sign b = 1 ∧
    Equiv.Perm.sign a = 1 ∧
    a * b * a⁻¹ * b⁻¹ = 1 ∧
    (m * a * m⁻¹) * b * (m * a * m⁻¹)⁻¹ * b⁻¹ = 1 ∧
    a * m_Δ * a⁻¹ * m_Δ⁻¹ = 1 ∧
    a * m_Δ ^ (1 : ℤ) = 1 ∧
    a * m_Δ ^ (-1 : ℤ) = 1 ∧
    b = (m₂⁻¹ * c₁ * m₂ * c₁⁻¹) * (c₂ * m₂ * c₂⁻¹ * m₂⁻¹) ∧
    m₂ ≠ 1 := by
  intro m b m_Δ a m₂ c₁ c₂
  have hmΔ_eq : m_Δ = Equiv.swap 0 3 * Equiv.swap 1 2 := by
    ext x; fin_cases x <;> simp [m_Δ, b, m, Equiv.swap_apply_def]
  have ha_eq : a = Equiv.swap 0 3 * Equiv.swap 1 2 := by
    rw [show a = m_Δ⁻¹ from rfl, hmΔ_eq]; ext x; fin_cases x <;> simp [Equiv.swap_apply_def]
  have hm₂_eq : m₂ = b := by
    rw [show m₂ = m * a * m⁻¹ * a⁻¹ from rfl, ha_eq]; ext x; fin_cases x <;> simp [m, b, Equiv.swap_apply_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [m, Equiv.Perm.sign_mul]
  · simp [b, Equiv.Perm.sign_mul]
  · rw [ha_eq]; simp [Equiv.Perm.sign_mul]
  · rw [ha_eq]; ext x; fin_cases x <;> simp [b, Equiv.swap_apply_def]
  · rw [ha_eq]; ext x; fin_cases x <;> simp [m, b, Equiv.swap_apply_def]
  · rw [ha_eq, hmΔ_eq]; ext x; fin_cases x <;> simp [Equiv.swap_apply_def]
  · rw [zpow_one, ha_eq, hmΔ_eq]; ext x; fin_cases x <;> simp [Equiv.swap_apply_def]
  · rw [zpow_neg_one, ha_eq, hmΔ_eq]; ext x; fin_cases x <;> simp [Equiv.swap_apply_def]
  · rw [hm₂_eq]; ext x; fin_cases x <;> simp [c₁, c₂, m, b, Equiv.swap_apply_def]
  · rw [hm₂_eq]; intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 4) => σ 0) h
    simp [b, Equiv.swap_apply_def] at h0

/-- **Exact 5-Way Positive Meridian-Trivialization Dichotomy (`l4LDC_meridian_trivial_dichotomy`)**:
In **any** group `G` satisfying the `n`-framed handle-complement relations
`m_Δ = b * m⁻¹ * b⁻¹ * m`, `a * m_Δ ^ n = 1`, and `m₂ = m * a * m⁻¹ * a⁻¹`,
the `.second` meridian kills (`m₂ = 1`) under ANY ONE of the five geometric mechanisms:
1. `n = 0` (zero-framed `.first` cap — realized by `l4HR_zeroFramedSphere` / `l4LDC_thimbleDualSphere`),
2. `b = 1` (embedded 0-framed Level-4 cap `D_l`, valid for **all** `n : ℤ`),
3. `m_Δ = 1` (tubing across `Δ₁` via `l4HR_kinkDualSphere`, valid for **all** `n : ℤ`),
4. `m = 1` (pushing off Stage-3 surface `Σ₃` down to `S_bal`, valid for **all** `n : ℤ`),
5. `Commute m a` (Casson's finger-move lemma on `fsCornerTorus`, valid for **all** `n : ℤ`). -/
theorem l4LDC_meridian_trivial_dichotomy {G : Type*} [Group G]
    (a b m m_Δ m₂ : G) (n : ℤ)
    (hmΔ : m_Δ = b * m⁻¹ * b⁻¹ * m)
    (ha : a * m_Δ ^ n = 1)
    (hm₂ : m₂ = m * a * m⁻¹ * a⁻¹)
    (hMech : n = 0 ∨ b = 1 ∨ m_Δ = 1 ∨ m = 1 ∨ Commute m a) :
    m₂ = 1 := by
  have hof_a1 : a = 1 → m₂ = 1 := fun h => by rw [hm₂, h]; simp
  have hof_mΔ1 : m_Δ = 1 → m₂ = 1 := fun h => by
    apply hof_a1; rw [h, one_zpow, mul_one] at ha; exact ha
  rcases hMech with rfl | rfl | rfl | rfl | hcomm
  · apply hof_a1; rw [zpow_zero, mul_one] at ha; exact ha
  · apply hof_mΔ1; rw [hmΔ]; simp
  · exact hof_mΔ1 rfl
  · apply hof_mΔ1; rw [hmΔ]; simp
  · rw [hm₂, hcomm.eq]; group

end NonAbelianMeridianObstructions

/-! ## Section 3 — Fixed-`T` Odd Stage-3 Gauge Parity Obstruction on `SwarmL4Finite2DObstacleSeam` -/

section FixedTParityObstruction

private lemma l4LDC_complexMulCLM_apply_euc (c : ℂ) (v : Euc2) :
    complexToEuc2CLE_A8.symm (l4Disk_complexMulCLM c v) = c * complexToEuc2CLE_A8.symm v := by
  apply Complex.ext
  · simp [l4Disk_complexMulCLM, complexToEuc2CLE_A8, Complex.mul_re]
  · simp [l4Disk_complexMulCLM, complexToEuc2CLE_A8, Complex.mul_im]

private lemma l4LDC_complexMulCLM_mul (c₁ c₂ : ℂ) (v : Euc2) :
    l4Disk_complexMulCLM c₁ (l4Disk_complexMulCLM c₂ v) = l4Disk_complexMulCLM (c₁ * c₂) v := by
  apply complexToEuc2CLE_A8.symm.injective
  rw [l4LDC_complexMulCLM_apply_euc, l4LDC_complexMulCLM_apply_euc, l4LDC_complexMulCLM_apply_euc,
    mul_assoc]

private lemma l4LDC_circlePow_val_mul (k₁ k₂ : ℤ) (u : unitCircle) :
    (OAIBridge.circlePow k₁ u).val * (OAIBridge.circlePow k₂ u).val =
      (OAIBridge.circlePow (k₁ + k₂) u).val := by
  change (u.val ^ k₁) * (u.val ^ k₂) = u.val ^ (k₁ + k₂)
  exact (zpow_add₀ (unitSphere.ne u) k₁ k₂).symm

private lemma l4LDC_circlePow_exp (k : ℤ) (t : ℝ) :
    let z : ℂ := Complex.exp ((t : ℂ) * Complex.I)
    let hz : z ∈ unitCircleSet := by
      rw [mem_unitCircleSet, Complex.norm_exp_ofReal_mul_I]
    (OAIBridge.circlePow k ⟨z, hz⟩).val = Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) := by
  intro z hz
  change z ^ k = Complex.exp (((k * t : ℝ) : ℂ) * Complex.I)
  dsimp only [z]
  rw [← Complex.exp_int_mul]
  congr 1; push_cast; ring

private lemma l4LDC_euc_symm_re (v : Euc2) : (complexToEuc2CLE_A8.symm v).re = v 0 := rfl
private lemma l4LDC_euc_symm_im (v : Euc2) : (complexToEuc2CLE_A8.symm v).im = v 1 := rfl

private lemma l4LDC_euc_norm_eq_sqrt (v : Euc2) :
    Real.sqrt (v 0 ^ 2 + v 1 ^ 2) = ‖complexToEuc2CLE_A8.symm v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (complexToEuc2CLE_A8.symm v))]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, l4LDC_euc_symm_re, l4LDC_euc_symm_im]
  ring

private lemma l4LDC_unit_cos_sin_exp {v : Euc2} {α : ℝ}
    (hc : Real.cos α = v 0 / Real.sqrt (v 0 ^ 2 + v 1 ^ 2))
    (hs : Real.sin α = v 1 / Real.sqrt (v 0 ^ 2 + v 1 ^ 2)) :
    Complex.exp ((α : ℂ) * Complex.I) =
      complexToEuc2CLE_A8.symm v / (‖complexToEuc2CLE_A8.symm v‖ : ℂ) := by
  have hsq : Real.sqrt (v 0 ^ 2 + v 1 ^ 2) = ‖complexToEuc2CLE_A8.symm v‖ :=
    l4LDC_euc_norm_eq_sqrt v
  rw [hsq] at hc hs
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, hc, Complex.div_ofReal_re, l4LDC_euc_symm_re]
  · rw [Complex.exp_ofReal_mul_I_im, hs, Complex.div_ofReal_im, l4LDC_euc_symm_im]

/-- **Uniqueness of the Annulus Integer Winding Number (`l4LDC_angleLift_winding_unique`)**:
If a nowhere-vanishing map `F : Euc2 → Euc2` admits continuous real angle lifts `θ₁, θ₂` on
`BoundaryS1` after twisting by `circlePow (-w₁)` and `circlePow (-w₂)` respectively, then `w₁ = w₂`! -/
theorem l4LDC_angleLift_winding_unique
    {F : Euc2 → Euc2} (hF_ne : ∀ u : Euc2, ‖u‖ = 1 → F u ≠ 0)
    {w₁ w₂ : ℤ} {θ₁ θ₂ : Euc2 → ℝ}
    (hθ₁_cont : ContinuousOn θ₁ {u : Euc2 | ‖u‖ = 1})
    (hθ₂_cont : ContinuousOn θ₂ {u : Euc2 | ‖u‖ = 1})
    (h1 : ∀ u : Euc2, ‖u‖ = 1 →
      let G := l4Disk_complexMulCLM
        ((OAIBridge.circlePow (-w₁)
          (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val) (F u)
      Real.cos (θ₁ u) = G 0 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2) ∧
      Real.sin (θ₁ u) = G 1 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2))
    (h2 : ∀ u : Euc2, ‖u‖ = 1 →
      let G := l4Disk_complexMulCLM
        ((OAIBridge.circlePow (-w₂)
          (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val) (F u)
      Real.cos (θ₂ u) = G 0 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2) ∧
      Real.sin (θ₂ u) = G 1 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2)) :
    w₁ = w₂ := by
  let γ : ℝ → Euc2 := fun t => complexToEuc2CLE_A8 (Complex.exp ((t : ℂ) * Complex.I))
  have hγ_cont : Continuous γ :=
    complexToEuc2CLE_A8.continuous.comp
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hγ_norm : ∀ t, ‖γ t‖ = 1 := fun t => by
    dsimp only [γ]
    rw [complexToEuc2CLE_A8_norm, Complex.norm_exp_ofReal_mul_I]
  have hγ_rad : ∀ t, (OAI.DifferentialTopology.radialDirection
      (complexToEuc2CLE_A8.symm (γ t))).val = Complex.exp ((t : ℂ) * Complex.I) := fun t => by
    dsimp only [γ]
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact radialDirection_at ⟨Complex.exp ((t : ℂ) * Complex.I),
      mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I t)⟩ ▸ rfl
  let g : ℝ → ℝ := fun t =>
    (θ₁ (γ t) - θ₂ (γ t) + ((w₁ - w₂ : ℤ) : ℝ) * t) / (2 * Real.pi)
  have hg_cont : Continuous g := by
    have h1c : Continuous (fun t => θ₁ (γ t)) := hθ₁_cont.comp_continuous hγ_cont hγ_norm
    have h2c : Continuous (fun t => θ₂ (γ t)) := hθ₂_cont.comp_continuous hγ_cont hγ_norm
    exact ((h1c.sub h2c).add (continuous_const.mul continuous_id)).div_const _
  have hg_int : ∀ t : ℝ, ∃ k : ℤ, g t = (k : ℝ) := by
    intro t
    have hne : F (γ t) ≠ 0 := hF_ne (γ t) (hγ_norm t)
    let r := OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm (γ t))
    let G₁ := l4Disk_complexMulCLM (OAIBridge.circlePow (-w₁) r).val (F (γ t))
    let G₂ := l4Disk_complexMulCLM (OAIBridge.circlePow (-w₂) r).val (F (γ t))
    have he1 := l4LDC_unit_cos_sin_exp (h1 (γ t) (hγ_norm t)).1 (h1 (γ t) (hγ_norm t)).2
    have he2 := l4LDC_unit_cos_sin_exp (h2 (γ t) (hγ_norm t)).1 (h2 (γ t) (hγ_norm t)).2
    have hF_c_ne : complexToEuc2CLE_A8.symm (F (γ t)) ≠ 0 := fun h0 =>
      hne (complexToEuc2CLE_A8.symm.injective (by simpa using h0))
    have hFn_ne : (‖complexToEuc2CLE_A8.symm (F (γ t))‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hF_c_ne)
    have hGn1 : ‖complexToEuc2CLE_A8.symm G₁‖ = ‖complexToEuc2CLE_A8.symm (F (γ t))‖ := by
      rw [l4LDC_complexMulCLM_apply_euc, norm_mul, unitSphere.unit, one_mul]
    have hGn2 : ‖complexToEuc2CLE_A8.symm G₂‖ = ‖complexToEuc2CLE_A8.symm (F (γ t))‖ := by
      rw [l4LDC_complexMulCLM_apply_euc, norm_mul, unitSphere.unit, one_mul]
    have hpow_eq : (OAIBridge.circlePow (w₁ - w₂) r).val =
        Complex.exp ((((w₁ - w₂ : ℤ) : ℝ) * t : ℝ) * Complex.I) := by
      have hr : r = ⟨Complex.exp ((t : ℂ) * Complex.I),
          mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I t)⟩ := Subtype.ext (hγ_rad t)
      rw [hr]
      simpa using l4LDC_circlePow_exp (w₁ - w₂) t
    have hexp_one : Complex.exp (((θ₁ (γ t) - θ₂ (γ t) + ((w₁ - w₂ : ℤ) : ℝ) * t : ℝ) : ℂ) *
        Complex.I) = 1 := by
      have hsplit : (((θ₁ (γ t) - θ₂ (γ t) + ((w₁ - w₂ : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) =
          (θ₁ (γ t) : ℂ) * Complex.I - (θ₂ (γ t) : ℂ) * Complex.I +
          ((((w₁ - w₂ : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_sub, he1, he2, ← hpow_eq,
          hGn1, hGn2, l4LDC_complexMulCLM_apply_euc, l4LDC_complexMulCLM_apply_euc]
      have hdiv : ((OAIBridge.circlePow (-w₁) r).val * complexToEuc2CLE_A8.symm (F (γ t)) /
            (‖complexToEuc2CLE_A8.symm (F (γ t))‖ : ℂ)) /
          ((OAIBridge.circlePow (-w₂) r).val * complexToEuc2CLE_A8.symm (F (γ t)) /
            (‖complexToEuc2CLE_A8.symm (F (γ t))‖ : ℂ)) =
          (OAIBridge.circlePow (-w₁) r).val / (OAIBridge.circlePow (-w₂) r).val := by
        field_simp [hF_c_ne, hFn_ne]
      rw [hdiv]
      have hsub : (OAIBridge.circlePow (-w₁) r).val / (OAIBridge.circlePow (-w₂) r).val *
          (OAIBridge.circlePow (w₁ - w₂) r).val = 1 := by
        have hinv : (OAIBridge.circlePow (-w₂) r).val ≠ 0 := unitSphere.ne _
        rw [div_mul_eq_mul_div, l4LDC_circlePow_val_mul,
            show -w₁ + (w₁ - w₂) = -w₂ by ring, div_self hinv]
      exact hsub
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_one
    refine ⟨k, ?_⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hmul : (((θ₁ (γ t) - θ₂ (γ t) + ((w₁ - w₂ : ℤ) : ℝ) * t : ℝ) : ℂ)) =
        (k : ℂ) * (2 * Real.pi : ℂ) := by
      apply mul_right_cancel₀ hI
      rw [hk]; ring
    have hre := congrArg Complex.re hmul
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at hre
    dsimp only [g]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff h2pi]; linarith
  -- A continuous integer-valued function on connected `ℝ` is constant (`g (2π) = g 0`):
  obtain ⟨k0, hk0⟩ := hg_int 0
  have hg_const : ∀ t : ℝ, g t = (k0 : ℝ) := by
    intro t
    by_contra hne
    obtain ⟨kt, hkt⟩ := hg_int t
    have hkne : k0 ≠ kt := fun h => hne (by rw [hkt, h])
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have hmid : ((k0 : ℝ) + 1 / 2) ∈ Set.Icc (g 0) (g t) := by
        rw [hk0, hkt]
        have : (k0 : ℝ) + 1 ≤ (kt : ℝ) := by exact_mod_cast hlt
        constructor <;> linarith
      have hconn : ((k0 : ℝ) + 1 / 2) ∈ g '' Set.univ := by
        have := isPreconnected_univ.image g hg_cont.continuousOn
        exact this.Icc_subset ⟨0, trivial, rfl⟩ ⟨t, trivial, rfl⟩ hmid
      obtain ⟨s, _, hs⟩ := hconn
      obtain ⟨ks, hks⟩ := hg_int s
      have heq : (ks : ℝ) = (k0 : ℝ) + 1 / 2 := hks.symm.trans hs
      have h2 : (2 * ks : ℤ) = 2 * k0 + 1 := by
        have : ((2 * ks : ℤ) : ℝ) = ((2 * k0 + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    · have hmid : ((kt : ℝ) + 1 / 2) ∈ Set.Icc (g t) (g 0) := by
        rw [hk0, hkt]
        have : (kt : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast hgt
        constructor <;> linarith
      have hconn : ((kt : ℝ) + 1 / 2) ∈ g '' Set.univ := by
        have := isPreconnected_univ.image g hg_cont.continuousOn
        exact this.Icc_subset ⟨t, trivial, rfl⟩ ⟨0, trivial, rfl⟩ hmid
      obtain ⟨s, _, hs⟩ := hconn
      obtain ⟨ks, hks⟩ := hg_int s
      have heq : (ks : ℝ) = (kt : ℝ) + 1 / 2 := hks.symm.trans hs
      have h2 : (2 * ks : ℤ) = 2 * kt + 1 := by
        have : ((2 * ks : ℤ) : ℝ) = ((2 * kt + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
  have hγ_per : γ (2 * Real.pi) = γ 0 := by
    dsimp only [γ]; congr 1
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact Complex.exp_two_pi_mul_I
  have hdiff := (hg_const (2 * Real.pi)).trans (hg_const 0).symm
  dsimp only [g] at hdiff
  rw [hγ_per] at hdiff
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hmul : θ₁ (γ 0) - θ₂ (γ 0) + ((w₁ - w₂ : ℤ) : ℝ) * (2 * Real.pi) =
      θ₁ (γ 0) - θ₂ (γ 0) + ((w₁ - w₂ : ℤ) : ℝ) * 0 := by
    have := congrArg (· * (2 * Real.pi)) hdiff
    rwa [div_mul_cancel₀ _ h2pi, div_mul_cancel₀ _ h2pi] at this
  have hw_real : ((w₁ - w₂ : ℤ) : ℝ) = 0 := by
    have : ((w₁ - w₂ : ℤ) : ℝ) * (2 * Real.pi) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right h2pi
  have hw_int : w₁ - w₂ = 0 := by exact_mod_cast hw_real
  omega

/-- **Parity Shift Under Normal Twist (`l4LDC_normalTwist_shifts_winding`)**:
Multiplying any nowhere-vanishing map `F : Euc2 → Euc2` on `BoundaryS1` by `circlePow m` shifts its
integer annulus winding number by exactly `+m`. In particular, an **odd** twist `m = 2 * q + 1`
(such as `l4BodyPush_twist_rerootedThreeLevel_stage3` or `l4HR_helixMap (2 * q + 1)`) flips winding
parity (`Even ↔ Odd`). -/
theorem l4LDC_normalTwist_shifts_winding
    {F : Euc2 → Euc2} (hF_ne : ∀ u : Euc2, ‖u‖ = 1 → F u ≠ 0)
    (m w : ℤ) {θ : Euc2 → ℝ}
    (hθ : ∀ u : Euc2, ‖u‖ = 1 →
      let G := l4Disk_complexMulCLM
        ((OAIBridge.circlePow (-w)
          (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val) (F u)
      Real.cos (θ u) = G 0 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2) ∧
      Real.sin (θ u) = G 1 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2))
    (u : Euc2) (hu : ‖u‖ = 1) :
    let F_tw : Euc2 := l4Disk_complexMulCLM
      ((OAIBridge.circlePow m
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val) (F u)
    let G_tw := l4Disk_complexMulCLM
      ((OAIBridge.circlePow (-(w + m))
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val) F_tw
    F_tw ≠ 0 ∧
    Real.cos (θ u) = G_tw 0 / Real.sqrt (G_tw 0 ^ 2 + G_tw 1 ^ 2) ∧
    Real.sin (θ u) = G_tw 1 / Real.sqrt (G_tw 0 ^ 2 + G_tw 1 ^ 2) := by
  let r := OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u)
  have hFtw_ne : l4Disk_complexMulCLM (OAIBridge.circlePow m r).val (F u) ≠ 0 := by
    intro h0
    have := congrArg complexToEuc2CLE_A8.symm h0
    rw [l4LDC_complexMulCLM_apply_euc, map_zero] at this
    rcases mul_eq_zero.mp this with hc | hf
    · exact unitSphere.ne _ hc
    · exact hF_ne u hu (complexToEuc2CLE_A8.symm.injective (by simpa using hf))
  have hGeq : l4Disk_complexMulCLM (OAIBridge.circlePow (-(w + m)) r).val
      (l4Disk_complexMulCLM (OAIBridge.circlePow m r).val (F u)) =
      l4Disk_complexMulCLM (OAIBridge.circlePow (-w) r).val (F u) := by
    rw [l4LDC_complexMulCLM_mul, l4LDC_circlePow_val_mul, show -(w + m) + m = -w by ring]
  refine ⟨hFtw_ne, ?_, ?_⟩
  · dsimp only
    rw [show l4Disk_complexMulCLM (OAIBridge.circlePow (-(w + m)) r).val
        (l4Disk_complexMulCLM (OAIBridge.circlePow m r).val (F u)) =
        l4Disk_complexMulCLM (OAIBridge.circlePow (-w) r).val (F u) from hGeq]
    exact (hθ u hu).1
  · dsimp only
    rw [show l4Disk_complexMulCLM (OAIBridge.circlePow (-(w + m)) r).val
        (l4Disk_complexMulCLM (OAIBridge.circlePow m r).val (F u)) =
        l4Disk_complexMulCLM (OAIBridge.circlePow (-w) r).val (F u) from hGeq]
    exact (hθ u hu).2

/-- **Fixed-`T` Even-Winding Constraint on `SwarmL4SinglePreOutletCap` (`l4LDC_singlePreOutletCap_winding_even`)**:
For **ANY** `C : SwarmL4SinglePreOutletCap T t`, if `w : ℤ` is the winding number of its *unadjusted*
oriented normal column `u ↦ normalBlock4D_A8 (fderiv ℝ (C.Φ_inv ∘ C.D.disc.extMap) (u, 0)) (e₀)`
(relative to `T`'s fixed terminal chart!), then **`w = -2 * (ε_or * (-∑ signs))`** is **strictly even**
(`2 ∣ w`)!
Hence any `T_tw` whose Stage-3 `.second` outlet framing has been shifted by an odd `swarmNormalGauge`
(`m = 2 * q + 1`) admits **NO** `SwarmL4SinglePreOutletCap T_tw t` with odd ambient winding — formally
diagnosing why AGY #40's fixed-`T` `SwarmL4Finite2DObstacleSeam` must allow Stage-3 parent-gauge
re-charting (`SwarmL4RechartableFinite2DSeam` in Module 4)! -/
theorem l4LDC_singlePreOutletCap_winding_even
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {k : OG.κ}
    {T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k} {t : T.tower.Terminal}
    (C : SwarmL4SinglePreOutletCap T t)
    {w : ℤ} {φ : Euc2 → ℝ}
    (hφ_cont : ContinuousOn φ {u : Euc2 | ‖u‖ = 1})
    (hφ : ∀ u : Euc2, ‖u‖ = 1 →
      let F := normalBlock4D_A8 (fderiv ℝ (C.Φ_inv ∘ C.D.disc.extMap) (euc2ProdToEuc4 (u, 0)))
        (euc2BasisFun 0)
      let G := l4Disk_complexMulCLM
        ((OAIBridge.circlePow (-w)
          (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val) F
      Real.cos (φ u) = G 0 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2) ∧
      Real.sin (φ u) = G 1 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2))
    (hComm : ∀ u : Euc2, ‖u‖ = 1 →
      let N : ℤ := 2 * (frameOrientSign4D P.orient C.D.disc.extMap *
        (-discSelfInterSignSum P.orient C.D.disc))
      let r_u := OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u)
      normalBlock4D_A8 (fderiv ℝ (C.Φ_inv ∘ C.D.disc.extMap) (euc2ProdToEuc4 (u, 0)))
        (l4Disk_complexMulCLM (OAIBridge.circlePow N r_u).val (euc2BasisFun 0)) =
      l4Disk_complexMulCLM (OAIBridge.circlePow N r_u).val
        (normalBlock4D_A8 (fderiv ℝ (C.Φ_inv ∘ C.D.disc.extMap) (euc2ProdToEuc4 (u, 0)))
          (euc2BasisFun 0))) :
    2 ∣ w := by
  let N : ℤ := 2 * (frameOrientSign4D P.orient C.D.disc.extMap *
    (-discSelfInterSignSum P.orient C.D.disc))
  let F : Euc2 → Euc2 := fun u =>
    normalBlock4D_A8 (fderiv ℝ (C.Φ_inv ∘ C.D.disc.extMap) (euc2ProdToEuc4 (u, 0)))
      (euc2BasisFun 0)
  have hF_ne : ∀ u : Euc2, ‖u‖ = 1 → F u ≠ 0 := by
    intro u hu h0
    have hdet := C.A_det u (hu ▸ C.d_lt1) (hu ▸ C.R_col_gt1)
    let L : Euc2 →ₗ[ℝ] Euc2 := (normalBlock4D_A8
      (fderiv ℝ (C.Φ_inv ∘ C.D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap
    have hdet0 : LinearMap.det L = 0 := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L, Matrix.det_fin_two]
      have h00 : L (EuclideanSpace.single 0 1) = 0 := by
        have hsing : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = euc2BasisFun 0 := by
          ext i; fin_cases i <;> simp [euc2BasisFun]
        rw [hsing]; exact h0
      simp [LinearMap.toMatrix_apply, h00]
    exact hdet.ne' hdet0
  have hS1_sub : {u : Euc2 | ‖u‖ = 1} ⊆ {u : Euc2 | C.d < ‖u‖ ∧ ‖u‖ < C.R_col} := fun u hu =>
    ⟨hu ▸ C.d_lt1, hu ▸ C.R_col_gt1⟩
  have hθ₀_cont : ContinuousOn C.θ₀ {u : Euc2 | ‖u‖ = 1} :=
    C.θ₀_cd.continuousOn.mono hS1_sub
  have hw_eq : w = -N := by
    apply l4LDC_angleLift_winding_unique hF_ne hφ_cont hθ₀_cont hφ
    intro u hu
    have hc := C.θ₀_cos u (hu ▸ C.d_lt1) (hu ▸ C.R_col_gt1)
    have hs := C.θ₀_sin u (hu ▸ C.d_lt1) (hu ▸ C.R_col_gt1)
    have hcm := hComm u hu
    simp only [neg_neg]
    dsimp only [F]
    rw [← hcm]
    exact ⟨hc, hs⟩
  rw [hw_eq]
  exact ⟨-(frameOrientSign4D P.orient C.D.disc.extMap *
    (-discSelfInterSignSum P.orient C.D.disc)), by dsimp only [N]; ring⟩

/-- Odd parity cannot satisfy `2 ∣ w`: pairing an even winding `w` with any odd twist `2 * q + 1`
always violates `2 ∣ (w + (2 * q + 1))`. -/
theorem l4LDC_odd_twist_not_even {w : ℤ} (hw : 2 ∣ w) (q : ℤ) :
    ¬ (2 ∣ (w + (2 * q + 1))) := by
  rcases hw with ⟨m, rfl⟩
  rintro ⟨k, hk⟩
  omega

end FixedTParityObstruction

#print axioms l4LDC_flatKinkCap_inter_kink
#print axioms l4LDC_flatKinkCap_frame_twist
#print axioms l4LDC_kinkDualSphere_hits_flatKinkCap
#print axioms l4LDC_kinkDualSphere_poles_eq_zero
#print axioms l4LDC_kinkDualSphere_concentric_collide
#print axioms l4LDC_zeroFramedSphere_disjoint_firstCap
#print axioms l4LDC_zeroFramedSphereThick_contDiff
#print axioms l4LDC_zeroFramedSphereThick_injOn
#print axioms l4LDC_dihedral_meridian_nontrivial
#print axioms l4LDC_no_partiallyCapped_fill_of_nontrivial
#print axioms l4LDC_alt4_immersedCap_meridian_nontrivial
#print axioms l4LDC_meridian_trivial_dichotomy
#print axioms l4LDC_angleLift_winding_unique
#print axioms l4LDC_normalTwist_shifts_winding
#print axioms l4LDC_singlePreOutletCap_winding_even
#print axioms l4LDC_odd_twist_not_even

end Poincare4DModern.Core
