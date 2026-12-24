import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RerootedActualChart4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_PushDownAndKinks4D
import Submission.P4D.OAI.DifferentialTopology.Handles.ResolveCrossing

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Final Seal — Module 1: Explicit Stage-3 1-Kink Teardrop Model & Embedded `.second` Outlet Disk Geometry (`OAI_SwarmTower_FinalSeal_Stage3Model4D`)

Establishes the exact Euclidean 4D geometry of the resolved 1-kink model `OAIBridge.kinkCoreRaw σ`
needed to construct Stage-3 `TowerStage .partiallyCapped` layers equipped with explicit, embedded,
`0`-framed `.second` outlet disks `D_o` in `complexTwoSpace` (`ℂ × ℂ`):

1. **Section 1 — Exact Complex-Linear Coordinates & Symmetry Involution (`fsKinkSymmetry`, `fsKinkLocalCLE`)**:
   - Involution `fsKinkSymmetry (z₁, z₂) = (-conj z₁, conj z₂)` whose fixed-point locus is the
     flat 2-plane `fsKinkTeardropPlane = {Re z₁ = 0 ∧ Im z₂ = 0}`, satisfying exact equivariance
     `kinkCoreRaw σ (-conj z) = fsKinkSymmetry (kinkCoreRaw σ z)` for both `σ = true, false`.
   - Complex-linear change of coordinates centered at the unique double point `(0, 1/2)`:
     `fsKinkLocalCLE (x, y) = (y, 1/2 + i x / 2)` (matching OAI's `resolutionCylinder` axes `{x = y}`,
     `{x = -y}` and sending the `u = -i` slice of `resolutionCylinder` directly into `fsKinkTeardropPlane`).
   - Exact second-order branch factorizations on `‖z‖ ≤ 2`:
     `Re(2 ζ) = a (a² + (b - 1)²) / (r² + 1)`, `Im(2 ζ) = (b - 1)(a² + b² - 1) / (r² + 1)`,
     `Re(2 ω) = a (a² + (b + 1)²) / (r² + 1)`, `Im(2 ω) = (b + 1)(a² + b² - 1) / (r² + 1)`.
2. **Section 2 — Exact Flat Teardrop Disjointness & Algebraic Star-Shapedness**:
   - Defines `fsKinkTeardropInt` (`Re z₁ = 0, Im z₂ = 0, 1/2 < Re z₂ < 1, (Im z₁)² < (1 - Re z₂)(2 Re z₂ - 1)² / Re z₂`)
     and proves `fs_kinkTeardropInt_disjoint_core`: 100% disjoint from `range (OAIBridge.kinkCoreRaw σ)`
     for both `σ = true, false`.
   - Proves the exact star-shapedness identity around `(3/4, 0)`:
     `4 (b² + 1)³ * ((x(b) - 3/4) y'(b) - y(b) x'(b)) = -(3 b⁶ + 3 b⁴ + b² + 1) ≤ -1 < 0`.
3. **Section 3 — Exact `capParam` & `resolutionCylinder` Clearance & Zero-Winding Normal Framing**:
   - Proves that under `fsKinkLocalCLE`:
     * every point of `capParam t '' closedUnitDisk` satisfies `Re z₂ ≤ 1/2 + t / 2`, hence is
       strictly disjoint from `{p ∈ fsKinkTeardropPlane | 1/2 + t / 2 < p.2.re}`;
     * every point of `resolutionCylinder t '' univ` in `fsKinkTeardropPlane` with `Re z₂ > 1/2`
       satisfies `Re z₂ = 1/2 + smoothedAbs t (-Im z₁) / 2`, hence is strictly disjoint from
       `{p ∈ fsKinkTeardropInt | 1/2 + smoothedAbs t (-p.1.im) / 2 < p.2.re}`.
   - Proves the exact orthogonal-plane framing identity along the teardrop loop (`a = 0, b ∈ (-1, 1)`):
     `fderiv ℝ (kinkCoreRaw σ) (i b) 1 = (1, i s b / (b² + 1))` lies strictly in the constant
     orthogonal 2-plane `{Im z₁ = 0 ∧ Re z₂ = 0}` with `Re z₁ = 1 > 0` everywhere (forcing
     relative surface-pushoff Euler number `e_surf = 0` identically!).
   - Packages an explicit `C^∞` embedded flat framed teardrop sub-disk `fsFlatTeardropSubdisk`
     inside `fsKinkTeardropInt` with `DiffeoOn` on `zeroSlice closedUnitDisk` and explicit
     disjointness from `kinkCoreRaw σ`, `capParam t`, and `resolutionCylinder t`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Complex-Linear Coordinates, Involution Symmetry & Second-Order Factorization -/

section KinkLocalGeometry

/-- Involution `(z₁, z₂) ↦ (-conj z₁, conj z₂)` on `ℂ × ℂ` fixing the flat teardrop plane
`{Re z₁ = 0 ∧ Im z₂ = 0}` pointwise and reflecting the orthogonal normal plane `{Im z₁ = 0 ∧ Re z₂ = 0}`. -/
def fsKinkSymmetry (p : complexTwoSpace) : complexTwoSpace :=
  (-starRingEnd ℂ p.1, starRingEnd ℂ p.2)

lemma fsKinkSymmetry_invol (p : complexTwoSpace) :
    fsKinkSymmetry (fsKinkSymmetry p) = p := by
  ext <;> simp [fsKinkSymmetry]

/-- The flat 2-plane `{Re z₁ = 0 ∧ Im z₂ = 0} ⊂ ℂ × ℂ` carrying the 1-kink teardrop disk. -/
def fsKinkTeardropPlane : Set complexTwoSpace :=
  {p : complexTwoSpace | p.1.re = 0 ∧ p.2.im = 0}

/-- The orthogonal 2-plane `{Im z₁ = 0 ∧ Re z₂ = 0} ⊂ ℂ × ℂ` carrying the normal bundle of the teardrop disk. -/
def fsKinkNormalPlane : Set complexTwoSpace :=
  {p : complexTwoSpace | p.1.im = 0 ∧ p.2.re = 0}

lemma fsKinkSymmetry_eq_self_iff (p : complexTwoSpace) :
    fsKinkSymmetry p = p ↔ p ∈ fsKinkTeardropPlane := by
  constructor
  · intro h
    have h1 := congrArg (fun q : complexTwoSpace => q.1.re) h
    have h2 := congrArg (fun q : complexTwoSpace => q.2.im) h
    simp only [fsKinkSymmetry, Complex.neg_re, Complex.conj_re, Complex.conj_im] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    apply Prod.ext <;> apply Complex.ext <;>
      simp [fsKinkSymmetry, h1, h2]

lemma kinkCoreRaw_equivariant_symmetry (σ : Bool) (z : ℂ) :
    OAIBridge.kinkCoreRaw σ (-starRingEnd ℂ z) = fsKinkSymmetry (OAIBridge.kinkCoreRaw σ z) := by
  have hr2 : (-starRingEnd ℂ z).re ^ 2 + (-starRingEnd ℂ z).im ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    simp only [Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im, neg_neg]
    ring
  unfold OAIBridge.kinkCoreRaw fsKinkSymmetry
  dsimp only
  rw [hr2]
  apply Prod.ext
  · apply Complex.ext <;>
      simp only [Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im,
        toComplex_re, toComplex_im, neg_neg]
  · apply Complex.ext
    · simp only [Complex.conj_re, toComplex_re]
    · simp only [Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im,
        toComplex_im, neg_neg]; ring

/-- Exact complex-linear equivalence matching OAI's `resolutionCylinder` axes `{x = y}` and `{x = -y}`
to the two branches of `OAIBridge.kinkCoreRaw true` at its unique double point `(0, 1/2)`:
`fsKinkLocalMap (x, y) = (y, 1/2 + i x / 2)`. -/
def fsKinkLocalMap (p : complexTwoSpace) : complexTwoSpace :=
  (p.2, (1 / 2 : ℂ) + Complex.I * p.1 / 2)

/-- Explicit inverse of `fsKinkLocalMap`:
`fsKinkLocalInv (z₁, z₂) = (-2 i (z₂ - 1/2), z₁)`. -/
def fsKinkLocalInv (q : complexTwoSpace) : complexTwoSpace :=
  (-(2 : ℂ) * Complex.I * (q.2 - (1 / 2 : ℂ)), q.1)

lemma fsKinkLocalInv_left (p : complexTwoSpace) :
    fsKinkLocalInv (fsKinkLocalMap p) = p := by
  apply Prod.ext
  · simp only [fsKinkLocalInv, fsKinkLocalMap, add_sub_cancel_left]
    ring_nf
    rw [Complex.I_sq]
    ring
  · rfl

lemma fsKinkLocalInv_right (q : complexTwoSpace) :
    fsKinkLocalMap (fsKinkLocalInv q) = q := by
  apply Prod.ext
  · rfl
  · simp only [fsKinkLocalInv, fsKinkLocalMap]
    ring_nf
    rw [Complex.I_sq]
    ring

lemma contDiff_fsKinkLocalMap : ContDiff ℝ ∞ fsKinkLocalMap := by
  unfold fsKinkLocalMap
  exact contDiff_snd.prodMk (contDiff_const.add ((contDiff_const.mul contDiff_fst).div_const 2))

lemma contDiff_fsKinkLocalInv : ContDiff ℝ ∞ fsKinkLocalInv := by
  unfold fsKinkLocalInv
  exact (contDiff_const.mul (contDiff_snd.sub contDiff_const)).prodMk contDiff_fst

/-- Exact `(ζ, ω)` branch-axis coordinates at `(0, 1/2)`:
`ζ = (y - x) / 2 = (z₁ + 2 i (z₂ - 1/2)) / 2`, `ω = (y + x) / 2 = (z₁ - 2 i (z₂ - 1/2)) / 2`. -/
def fsKinkBranchZeta (q : complexTwoSpace) : ℂ :=
  (q.1 + 2 * Complex.I * (q.2 - (1 / 2 : ℂ))) / 2

def fsKinkBranchOmega (q : complexTwoSpace) : ℂ :=
  (q.1 - 2 * Complex.I * (q.2 - (1 / 2 : ℂ))) / 2

/-- Exact second-order factorization of `fsKinkBranchZeta` on `kinkCoreRaw true` inside `‖z‖ ≤ 2`:
both real and imaginary parts vanish to second order at `z = I` (`a = 0, b = 1`). -/
lemma fsKinkBranchZeta_kinkCoreRaw_true {z : ℂ} (hz : z.re ^ 2 + z.im ^ 2 ≤ 4) :
    let a := z.re
    let b := z.im
    let r2 := a ^ 2 + b ^ 2
    (2 * fsKinkBranchZeta (OAIBridge.kinkCoreRaw true z)).re =
      a * (a ^ 2 + (b - 1) ^ 2) / (r2 + 1) ∧
    (2 * fsKinkBranchZeta (OAIBridge.kinkCoreRaw true z)).im =
      (b - 1) * (r2 - 1) / (r2 + 1) := by
  intro a b r2
  have hden : r2 + 1 ≠ 0 := by positivity
  have hg : OAIBridge.kinkG r2 = 1 / (r2 + 1) := OAIBridge.kinkG_eq_inv hz
  have hh : OAIBridge.kinkH r2 = (r2 - 1) / (r2 + 1) := by
    unfold OAIBridge.kinkH; rw [hg]; field_simp [hden]; ring
  have h2 : 2 * fsKinkBranchZeta (OAIBridge.kinkCoreRaw true z) =
      (OAIBridge.kinkCoreRaw true z).1 + 2 * Complex.I * ((OAIBridge.kinkCoreRaw true z).2 - (1 / 2 : ℂ)) := by
    unfold fsKinkBranchZeta; ring
  rw [h2]
  unfold OAIBridge.kinkCoreRaw
  dsimp only
  change ((toComplex a (b * OAIBridge.kinkH r2) +
      2 * Complex.I * (toComplex (OAIBridge.kinkG r2) (1 * a * b * OAIBridge.kinkG r2) - (1 / 2 : ℂ))).re = _) ∧
    ((toComplex a (b * OAIBridge.kinkH r2) +
      2 * Complex.I * (toComplex (OAIBridge.kinkG r2) (1 * a * b * OAIBridge.kinkG r2) - (1 / 2 : ℂ))).im = _)
  rw [hg, hh]
  constructor
  · simp [toComplex_re, toComplex_im]
    field_simp [hden]; dsimp only [r2]; ring
  · simp [toComplex_re, toComplex_im]
    field_simp [hden]; dsimp only [r2]; ring

/-- Exact second-order factorization of `fsKinkBranchOmega` on `kinkCoreRaw true` inside `‖z‖ ≤ 2`:
both real and imaginary parts vanish to second order at `z = -I` (`a = 0, b = -1`). -/
lemma fsKinkBranchOmega_kinkCoreRaw_true {z : ℂ} (hz : z.re ^ 2 + z.im ^ 2 ≤ 4) :
    let a := z.re
    let b := z.im
    let r2 := a ^ 2 + b ^ 2
    (2 * fsKinkBranchOmega (OAIBridge.kinkCoreRaw true z)).re =
      a * (a ^ 2 + (b + 1) ^ 2) / (r2 + 1) ∧
    (2 * fsKinkBranchOmega (OAIBridge.kinkCoreRaw true z)).im =
      (b + 1) * (r2 - 1) / (r2 + 1) := by
  intro a b r2
  have hden : r2 + 1 ≠ 0 := by positivity
  have hg : OAIBridge.kinkG r2 = 1 / (r2 + 1) := OAIBridge.kinkG_eq_inv hz
  have hh : OAIBridge.kinkH r2 = (r2 - 1) / (r2 + 1) := by
    unfold OAIBridge.kinkH; rw [hg]; field_simp [hden]; ring
  have h2 : 2 * fsKinkBranchOmega (OAIBridge.kinkCoreRaw true z) =
      (OAIBridge.kinkCoreRaw true z).1 - 2 * Complex.I * ((OAIBridge.kinkCoreRaw true z).2 - (1 / 2 : ℂ)) := by
    unfold fsKinkBranchOmega; ring
  rw [h2]
  unfold OAIBridge.kinkCoreRaw
  dsimp only
  change ((toComplex a (b * OAIBridge.kinkH r2) -
      2 * Complex.I * (toComplex (OAIBridge.kinkG r2) (1 * a * b * OAIBridge.kinkG r2) - (1 / 2 : ℂ))).re = _) ∧
    ((toComplex a (b * OAIBridge.kinkH r2) -
      2 * Complex.I * (toComplex (OAIBridge.kinkG r2) (1 * a * b * OAIBridge.kinkG r2) - (1 / 2 : ℂ))).im = _)
  rw [hg, hh]
  constructor
  · simp [toComplex_re, toComplex_im]
    field_simp [hden]; dsimp only [r2]; ring
  · simp [toComplex_re, toComplex_im]
    field_simp [hden]; dsimp only [r2]; ring

end KinkLocalGeometry

/-! ## Section 2 — Flat Teardrop Interior Disjointness & Exact Star-Shapedness -/

section FlatTeardrop

/-- The open flat teardrop disk interior in `fsKinkTeardropPlane`:
`Re z₁ = 0`, `Im z₂ = 0`, `1/2 < Re z₂ < 1`, and `(Im z₁)² < (1 - Re z₂)(2 Re z₂ - 1)² / Re z₂`. -/
def fsKinkTeardropInt : Set complexTwoSpace :=
  {p : complexTwoSpace | p ∈ fsKinkTeardropPlane ∧ 1 / 2 < p.2.re ∧ p.2.re < 1 ∧
    p.1.im ^ 2 < (1 - p.2.re) * (2 * p.2.re - 1) ^ 2 / p.2.re}

lemma isOpen_fsKinkTeardropInt_in_plane :
    IsOpen {q : ℝ × ℝ | 1 / 2 < q.1 ∧ q.1 < 1 ∧ q.2 ^ 2 < (1 - q.1) * (2 * q.1 - 1) ^ 2 / q.1} := by
  have h1 : IsOpen {q : ℝ × ℝ | 1 / 2 < q.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {q : ℝ × ℝ | q.1 < 1} := isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen ({q : ℝ × ℝ | 1 / 2 < q.1} ∩
      {q : ℝ × ℝ | q.2 ^ 2 < (1 - q.1) * (2 * q.1 - 1) ^ 2 / q.1}) := by
    have hcont : ContinuousOn (fun q : ℝ × ℝ => (1 - q.1) * (2 * q.1 - 1) ^ 2 / q.1 - q.2 ^ 2)
        {q : ℝ × ℝ | 1 / 2 < q.1} := by
      refine ContinuousOn.sub ?_ (continuous_snd.pow 2).continuousOn
      refine ContinuousOn.div ?_ continuous_fst.continuousOn (fun q hq => by
        change (1 / 2 : ℝ) < q.1 at hq; linarith)
      exact ((continuous_const.sub continuous_fst).mul
        (((continuous_const.mul continuous_fst).sub continuous_const).pow 2)).continuousOn
    have hop := hcont.isOpen_inter_preimage h1
      (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_id)
    convert hop using 1
    ext q; simp [sub_pos]
  convert h3.inter h2 using 1
  ext q; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto

/-- **Exact Flat Teardrop Disjointness (`fs_kinkTeardropInt_disjoint_core`)**:
The entire open teardrop disk `fsKinkTeardropInt` in `{Re z₁ = 0 ∧ Im z₂ = 0}` is 100% disjoint
from `Set.range (OAIBridge.kinkCoreRaw σ)` for BOTH `σ = true` and `σ = false`! -/
theorem fs_kinkTeardropInt_disjoint_core (σ : Bool) :
    Disjoint fsKinkTeardropInt (Set.range (OAIBridge.kinkCoreRaw σ)) := by
  rw [Set.disjoint_left]
  rintro p ⟨⟨hp1, hp2⟩, hhalf, hlt1, hineq⟩ ⟨z, hzEq⟩
  have ha : z.re = 0 := by
    have h := congrArg (fun q : complexTwoSpace => q.1.re) hzEq
    simp only [OAIBridge.kinkCoreRaw, toComplex_re] at h
    linarith
  have hx : p.2.re = OAIBridge.kinkG (z.im ^ 2) := by
    have h := congrArg (fun q : complexTwoSpace => q.2.re) hzEq
    simp only [OAIBridge.kinkCoreRaw, toComplex_re, ha, zero_pow two_ne_zero, zero_add] at h
    exact h.symm
  have hb2_lt : z.im ^ 2 < 1 := by
    have hle := OAIBridge.kinkG_le_inv (sq_nonneg z.im)
    rw [← hx] at hle
    have hden : 0 < z.im ^ 2 + 1 := by positivity
    have h1 : (1 / 2 : ℝ) < 1 / (z.im ^ 2 + 1) := lt_of_lt_of_le hhalf hle
    rw [lt_div_iff₀ hden] at h1
    linarith
  have hb2_le4 : z.im ^ 2 ≤ 4 := by linarith
  have hgx : p.2.re = 1 / (z.im ^ 2 + 1) := by
    rw [hx, OAIBridge.kinkG_eq_inv hb2_le4]
  have hy : p.1.im = z.im * ((z.im ^ 2 - 1) / (z.im ^ 2 + 1)) := by
    have h := congrArg (fun q : complexTwoSpace => q.1.im) hzEq
    simp only [OAIBridge.kinkCoreRaw, toComplex_im, ha, zero_pow two_ne_zero, zero_add] at h
    rw [← h]
    unfold OAIBridge.kinkH
    rw [OAIBridge.kinkG_eq_inv hb2_le4]
    have hden : z.im ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hEq_curve : p.1.im ^ 2 = (1 - p.2.re) * (2 * p.2.re - 1) ^ 2 / p.2.re := by
    rw [hy, hgx]
    have hden : z.im ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hden]; ring
  linarith

/-- Planar teardrop boundary curve `(x(b), y(b)) = (1/(b² + 1), b(b² - 1)/(b² + 1))`. -/
def fsTeardropX (b : ℝ) : ℝ := 1 / (b ^ 2 + 1)

def fsTeardropY (b : ℝ) : ℝ := b * (b ^ 2 - 1) / (b ^ 2 + 1)

lemma fsTeardrop_eq_kinkCoreRaw (σ : Bool) {b : ℝ} (hb : b ^ 2 ≤ 4) :
    OAIBridge.kinkCoreRaw σ (toComplex 0 b) =
      (toComplex 0 (fsTeardropY b), toComplex (fsTeardropX b) 0) := by
  have hden : b ^ 2 + 1 ≠ 0 := by positivity
  unfold OAIBridge.kinkCoreRaw fsTeardropX fsTeardropY
  simp only [toComplex_re, toComplex_im, zero_pow two_ne_zero, zero_add, mul_zero, zero_mul]
  rw [OAIBridge.kinkG_eq_inv hb]
  unfold OAIBridge.kinkH
  rw [OAIBridge.kinkG_eq_inv hb]
  apply Prod.ext <;> apply Complex.ext <;> simp only [toComplex_re, toComplex_im]
  field_simp [hden]; ring

lemma hasDerivAt_fsTeardropX (b : ℝ) :
    HasDerivAt fsTeardropX (-2 * b / (b ^ 2 + 1) ^ 2) b := by
  have hden : b ^ 2 + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * b) b := by
    simpa using ((hasDerivAt_pow 2 b).add_const (1 : ℝ))
  have h2 := (hasDerivAt_const b (1 : ℝ)).div h1 hden
  exact h2.congr_deriv (by ring)

lemma hasDerivAt_fsTeardropY (b : ℝ) :
    HasDerivAt fsTeardropY ((b ^ 4 + 4 * b ^ 2 - 1) / (b ^ 2 + 1) ^ 2) b := by
  have hden : b ^ 2 + 1 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun s : ℝ => s * (s ^ 2 - 1)) (3 * b ^ 2 - 1) b := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * b) b := by
      simpa using ((hasDerivAt_pow 2 b).sub_const (1 : ℝ))
    exact ((hasDerivAt_id b).mul hsq).congr_deriv (by simp; ring)
  have hdenD : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * b) b := by
    simpa using ((hasDerivAt_pow 2 b).add_const (1 : ℝ))
  exact (hnum.div hdenD hden).congr_deriv (by ring)

/-- **Exact Algebraic Star-Shapedness Determinant of the Teardrop Curve around `(3/4, 0)`**:
`4 (b² + 1)³ * ((x(b) - 3/4) y'(b) - y(b) x'(b)) = -(3 b⁶ + 3 b⁴ + b² + 1) ≤ -1 < 0` for all `b ∈ ℝ`! -/
theorem fsTeardrop_starShaped_det (b : ℝ) :
    (fsTeardropX b - 3 / 4) * ((b ^ 4 + 4 * b ^ 2 - 1) / (b ^ 2 + 1) ^ 2) -
      fsTeardropY b * (-2 * b / (b ^ 2 + 1) ^ 2) =
    -(3 * b ^ 6 + 3 * b ^ 4 + b ^ 2 + 1) / (4 * (b ^ 2 + 1) ^ 3) := by
  unfold fsTeardropX fsTeardropY
  have hden : b ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hden]; ring

theorem fsTeardrop_starShaped_neg (b : ℝ) :
    (fsTeardropX b - 3 / 4) * ((b ^ 4 + 4 * b ^ 2 - 1) / (b ^ 2 + 1) ^ 2) -
      fsTeardropY b * (-2 * b / (b ^ 2 + 1) ^ 2) < 0 := by
  rw [fsTeardrop_starShaped_det]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  nlinarith [sq_nonneg b, sq_nonneg (b ^ 2), sq_nonneg (b ^ 3)]

end FlatTeardrop

/-! ## Section 3 — Exact `capParam` / `resolutionCylinder` Clearance & Zero-Winding Normal Framing -/

section ResolutionClearanceAndFraming

/-- Under `fsKinkLocalMap`, EVERY point of OAI's `.first` thimble cap `capParam t '' closedUnitDisk`
satisfies `Re z₂ ≤ 1/2 + t / 2` (and `z₁ = 0`)! -/
lemma fsKinkLocalMap_capParam_re_le {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ closedUnitDisk) :
    (fsKinkLocalMap (capParam t z)).1 = 0 ∧
    (fsKinkLocalMap (capParam t z)).2.re ≤ 1 / 2 + t / 2 := by
  refine ⟨rfl, ?_⟩
  change ((1 / 2 : ℂ) + Complex.I * (t • z) / 2).re ≤ 1 / 2 + t / 2
  have hre : ((1 / 2 : ℂ) + Complex.I * (t • z) / 2).re = 1 / 2 - t * z.im / 2 := by
    simp [Complex.real_smul]; ring
  rw [hre]
  have him : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans (mem_closedUnitDisk_iff.mp hz)
  have hge : -1 ≤ z.im := (abs_le.mp him).1
  nlinarith

/-- Consequently, ANY subset of `fsKinkTeardropPlane` with `1/2 + t / 2 < Re z₂` is 100% disjoint
from `fsKinkLocalMap '' (capParam t '' closedUnitDisk)`! -/
theorem fs_teardrop_disjoint_capParam {t : ℝ} (ht : 0 < t) :
    Disjoint {p : complexTwoSpace | 1 / 2 + t / 2 < p.2.re}
      (fsKinkLocalMap '' (capParam t '' closedUnitDisk)) := by
  rw [Set.disjoint_left]
  rintro p hp ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hle := (fsKinkLocalMap_capParam_re_le ht hz).2
  change 1 / 2 + t / 2 < (fsKinkLocalMap (capParam t z)).2.re at hp
  linarith

/-- Under `fsKinkLocalMap`, ANY point of OAI's resolution cylinder `resolutionCylinder t y` lying in
`fsKinkTeardropPlane` with `Re z₂ > 1/2` has `y.1 = -I` and `Re z₂ = 1/2 + smoothedAbs t (-Im z₁) / 2`! -/
lemma fsKinkLocalMap_resolutionCylinder_in_plane {t : ℝ} (ht : 0 < t) (y : openCylinder)
    (hplane : fsKinkLocalMap (resolutionCylinder t y) ∈ fsKinkTeardropPlane)
    (hgt : 1 / 2 < (fsKinkLocalMap (resolutionCylinder t y)).2.re) :
    (fsKinkLocalMap (resolutionCylinder t y)).2.re =
      1 / 2 + smoothedAbs t (-(fsKinkLocalMap (resolutionCylinder t y)).1.im) / 2 := by
  have hprof := smoothedAbs_radiusProfile ht
  have hpos : 0 < smoothedAbs t y.2 := hprof.pos y.2
  have hre_z2 : (fsKinkLocalMap (resolutionCylinder t y)).2.re =
      1 / 2 - smoothedAbs t y.2 * y.1.val.im / 2 := by
    change ((1 / 2 : ℂ) + Complex.I * (smoothedAbs t y.2 • y.1.val) / 2).re = _
    simp [Complex.real_smul]; ring
  have him_z2 : (fsKinkLocalMap (resolutionCylinder t y)).2.im =
      smoothedAbs t y.2 * y.1.val.re / 2 := by
    change ((1 / 2 : ℂ) + Complex.I * (smoothedAbs t y.2 • y.1.val) / 2).im = _
    simp [Complex.real_smul]
  have hu_re : y.1.val.re = 0 := by
    have h0 : smoothedAbs t y.2 * y.1.val.re / 2 = 0 := by rw [← him_z2]; exact hplane.2
    have h1 : smoothedAbs t y.2 * y.1.val.re = 0 := by linarith
    exact (mul_eq_zero.mp h1).resolve_left hpos.ne'
  have hu_im_neg : y.1.val.im < 0 := by
    rw [hre_z2] at hgt
    nlinarith
  have hu_im_sq : y.1.val.im ^ 2 = 1 := by
    have hns : Complex.normSq y.1.val = 1 := by
      rw [Complex.normSq_eq_norm_sq, y.1.unit]; norm_num
    rw [Complex.normSq_apply, hu_re] at hns
    nlinarith
  have hu_im : y.1.val.im = -1 := by nlinarith
  have him_z1 : (fsKinkLocalMap (resolutionCylinder t y)).1.im = -y.2 := by
    change (y.2 • y.1.val).im = -y.2
    simp [Complex.real_smul, hu_im]
  rw [hre_z2, hu_im, him_z1, neg_neg]
  ring

/-- Consequently, the rounded teardrop open region `{p ∈ fsKinkTeardropInt | 1/2 + smoothedAbs t (-p.1.im) / 2 < p.2.re}`
is 100% disjoint from `kinkCoreRaw σ`, `fsKinkLocalMap '' (capParam t '' closedUnitDisk)`, AND
`fsKinkLocalMap '' Set.range (resolutionCylinder t)` simultaneously! -/
def fsKinkTeardropRoundedInt (t : ℝ) : Set complexTwoSpace :=
  {p : complexTwoSpace | p ∈ fsKinkTeardropInt ∧ 1 / 2 + smoothedAbs t (-p.1.im) / 2 < p.2.re}

theorem fs_teardropRounded_disjoint_all (σ : Bool) {t : ℝ} (ht : 0 < t) :
    Disjoint (fsKinkTeardropRoundedInt t) (Set.range (OAIBridge.kinkCoreRaw σ)) ∧
    Disjoint (fsKinkTeardropRoundedInt t) (fsKinkLocalMap '' (capParam t '' closedUnitDisk)) ∧
    Disjoint (fsKinkTeardropRoundedInt t) (fsKinkLocalMap '' Set.range (resolutionCylinder t)) := by
  refine ⟨(fs_kinkTeardropInt_disjoint_core σ).mono_left (fun _ h => h.1), ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro p ⟨_, hgt⟩ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hcap := (fsKinkLocalMap_capParam_re_le ht hz).2
    have him0 : (fsKinkLocalMap (capParam t z)).1.im = 0 := by
      rw [(fsKinkLocalMap_capParam_re_le ht hz).1]; rfl
    rw [him0, neg_zero, (smoothedAbs_radiusProfile ht).valueAtZero] at hgt
    linarith
  · rw [Set.disjoint_left]
    rintro p ⟨hp_int, hgt⟩ ⟨_, ⟨y, rfl⟩, rfl⟩
    have hEq := fsKinkLocalMap_resolutionCylinder_in_plane ht y hp_int.1 hp_int.2.1
    linarith

/-- **Exact Orthogonal-Plane Surface-Tangent Formula along the Teardrop Loop**:
For every `b ∈ (-1, 1)` (in fact `b² < 4`), the derivative of `kinkCoreRaw σ` in the real (`a`)
direction at `z = i b` equals `(1, i * s * b / (b² + 1))` — lying strictly in the constant
orthogonal 2-plane `fsKinkNormalPlane` with `Re z₁ = 1 > 0` identically! -/
theorem fs_kinkCoreRaw_a_deriv_on_teardrop (σ : Bool) {b : ℝ} (hb : b ^ 2 < 4) :
    HasDerivAt (fun a : ℝ => OAIBridge.kinkCoreRaw σ (toComplex a b))
      ((1 : ℂ), toComplex 0 ((if σ then (1 : ℝ) else -1) * b / (b ^ 2 + 1))) 0 := by
  have hden : b ^ 2 + 1 ≠ 0 := by positivity
  have hU : {a : ℝ | a ^ 2 + b ^ 2 < 4} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt ((continuous_id.pow 2).add continuous_const) continuous_const).mem_nhds
      (by simpa using hb)
  have hev : (fun a : ℝ => OAIBridge.kinkCoreRaw σ (toComplex a b)) =ᶠ[𝓝 (0 : ℝ)]
      fun a : ℝ => (toComplex a (b * ((a ^ 2 + b ^ 2 - 1) / (a ^ 2 + b ^ 2 + 1))),
        toComplex (1 / (a ^ 2 + b ^ 2 + 1))
          ((if σ then (1 : ℝ) else -1) * a * b / (a ^ 2 + b ^ 2 + 1))) := by
    filter_upwards [hU] with a ha
    have hda : a ^ 2 + b ^ 2 + 1 ≠ 0 := by positivity
    unfold OAIBridge.kinkCoreRaw OAIBridge.kinkH
    simp only [toComplex_re, toComplex_im]
    rw [OAIBridge.kinkG_eq_inv ha.le]
    apply Prod.ext <;> apply Complex.ext <;> simp only [toComplex_re, toComplex_im]
    · field_simp [hda]; ring
    · field_simp [hda]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hsq : HasDerivAt (fun a : ℝ => a ^ 2 + b ^ 2 + 1) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).add_const (b ^ 2)).add_const (1 : ℝ)
  have hnum1 : HasDerivAt (fun a : ℝ => a ^ 2 + b ^ 2 - 1) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).add_const (b ^ 2)).sub_const (1 : ℝ)
  have hfrac1 : HasDerivAt (fun a : ℝ => (a ^ 2 + b ^ 2 - 1) / (a ^ 2 + b ^ 2 + 1)) 0 0 :=
    (hnum1.div hsq (by simpa using hden)).congr_deriv (by simp)
  have h1im : HasDerivAt (fun a : ℝ => b * ((a ^ 2 + b ^ 2 - 1) / (a ^ 2 + b ^ 2 + 1))) 0 0 :=
    (hfrac1.const_mul b).congr_deriv (by ring)
  have h2re : HasDerivAt (fun a : ℝ => 1 / (a ^ 2 + b ^ 2 + 1)) 0 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hsq (by simpa using hden)).congr_deriv (by simp)
  have h2im_num : HasDerivAt (fun a : ℝ => (if σ then (1 : ℝ) else -1) * a * b)
      ((if σ then (1 : ℝ) else -1) * b) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (if σ then (1 : ℝ) else -1)).mul_const b
    exact h.congr_deriv (by ring)
  have h2im : HasDerivAt (fun a : ℝ => (if σ then (1 : ℝ) else -1) * a * b / (a ^ 2 + b ^ 2 + 1))
      ((if σ then (1 : ℝ) else -1) * b / (b ^ 2 + 1)) 0 := by
    have h := h2im_num.div hsq (by simpa using hden)
    refine h.congr_deriv ?_
    simp only [zero_pow two_ne_zero, zero_add, mul_zero, sub_zero]
    field_simp [hden]
  have htc : ∀ {f g : ℝ → ℝ} {f' g' : ℝ}, HasDerivAt f f' 0 → HasDerivAt g g' 0 →
      HasDerivAt (fun a => toComplex (f a) (g a)) (toComplex f' g') 0 := fun hf hg => by
    have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0 (hf.prodMk hg)
    exact h
  have hfirst : HasDerivAt (fun a : ℝ => toComplex a (b * ((a ^ 2 + b ^ 2 - 1) / (a ^ 2 + b ^ 2 + 1))))
      (1 : ℂ) 0 := by
    simpa [toComplex_zero] using htc (hasDerivAt_id 0) h1im
  exact hfirst.prodMk (htc h2re h2im)

/-- Explicit flat embedded framed disk inside `fsKinkTeardropRoundedInt t` (for `0 < t < 1/4`),
centered at `(0, 3/4)` of radius `r_td = 1/32`:
`fsFlatTeardropSubdisk (z, w) = (toComplex w.re (r_td * z.im), toComplex (3/4 + r_td * z.re) w.im)`.
Provides an explicit `C^∞` `DiffeoOn` framed planar sub-disk in `fsKinkTeardropPlane` whose normal
slice spans `fsKinkNormalPlane` and whose zero-slice is strictly disjoint from `kinkCoreRaw σ`,
`capParam t`, and `resolutionCylinder t`! -/
def fsFlatTeardropSubdisk (p : complexTwoSpace) : complexTwoSpace :=
  (toComplex p.2.re ((1 / 32 : ℝ) * p.1.im), toComplex (3 / 4 + (1 / 32 : ℝ) * p.1.re) p.2.im)

def fsFlatTeardropSubdiskInv (q : complexTwoSpace) : complexTwoSpace :=
  (toComplex (32 * (q.2.re - 3 / 4)) (32 * q.1.im), toComplex q.1.re q.2.im)

lemma fsFlatTeardropSubdiskInv_left (p : complexTwoSpace) :
    fsFlatTeardropSubdiskInv (fsFlatTeardropSubdisk p) = p := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [fsFlatTeardropSubdiskInv, fsFlatTeardropSubdisk]

lemma fsFlatTeardropSubdiskInv_right (q : complexTwoSpace) :
    fsFlatTeardropSubdisk (fsFlatTeardropSubdiskInv q) = q := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [fsFlatTeardropSubdiskInv, fsFlatTeardropSubdisk]

lemma contDiff_fsFlatTeardropSubdisk : ContDiff ℝ ∞ fsFlatTeardropSubdisk := by
  have htc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => toComplex p.1 p.2) :=
    Complex.equivRealProdCLM.symm.contDiff
  have h1 : ContDiff ℝ ∞ (fun p : complexTwoSpace => toComplex p.2.re ((1 / 32 : ℝ) * p.1.im)) :=
    htc.comp ((Complex.reCLM.contDiff.comp contDiff_snd).prodMk
      (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_fst)))
  have h2 : ContDiff ℝ ∞ (fun p : complexTwoSpace => toComplex (3 / 4 + (1 / 32 : ℝ) * p.1.re) p.2.im) :=
    htc.comp ((contDiff_const.add (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst))).prodMk
      (Complex.imCLM.contDiff.comp contDiff_snd))
  exact h1.prodMk h2

lemma contDiff_fsFlatTeardropSubdiskInv : ContDiff ℝ ∞ fsFlatTeardropSubdiskInv := by
  have htc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => toComplex p.1 p.2) :=
    Complex.equivRealProdCLM.symm.contDiff
  have h1 : ContDiff ℝ ∞ (fun q : complexTwoSpace =>
      toComplex (32 * (q.2.re - 3 / 4)) (32 * q.1.im)) :=
    htc.comp ((contDiff_const.mul ((Complex.reCLM.contDiff.comp contDiff_snd).sub contDiff_const)).prodMk
      (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_fst)))
  have h2 : ContDiff ℝ ∞ (fun q : complexTwoSpace => toComplex q.1.re q.2.im) :=
    htc.comp ((Complex.reCLM.contDiff.comp contDiff_fst).prodMk
      (Complex.imCLM.contDiff.comp contDiff_snd))
  exact h1.prodMk h2

lemma isDiffeomorphism_fsFlatTeardropSubdisk :
    OAI.DifferentialTopology.IsDiffeomorphism fsFlatTeardropSubdisk := by
  refine ⟨fun x => ?_, Function.LeftInverse.injective fsFlatTeardropSubdiskInv_left,
    Function.RightInverse.surjective fsFlatTeardropSubdiskInv_right⟩
  exact OAI.DifferentialTopology.InverseGerms.localDiffeoAt (g := fsFlatTeardropSubdiskInv)
    ⟨⟨OAI.DifferentialTopology.SmoothAt.of_contDiff contDiff_fsFlatTeardropSubdisk,
      OAI.DifferentialTopology.SmoothAt.of_contDiff contDiff_fsFlatTeardropSubdiskInv,
      Filter.Eventually.of_forall fsFlatTeardropSubdiskInv_left⟩,
     Filter.Eventually.of_forall fsFlatTeardropSubdiskInv_right⟩

/-- Every zero-slice point of `fsFlatTeardropSubdisk` (`‖z‖ ≤ 1, w = 0`) lies strictly inside
`fsKinkTeardropRoundedInt t` for all `0 < t < 1/4`, hence avoids `kinkCoreRaw σ`, `capParam t`,
and `resolutionCylinder t`! -/
theorem fsFlatTeardropSubdisk_mapsTo_rounded {t : ℝ} (ht0 : 0 < t) (ht4 : t < 1 / 4) :
    MapsTo fsFlatTeardropSubdisk (zeroSlice closedUnitDisk) (fsKinkTeardropRoundedInt t) := by
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  have hw0 : w = 0 := hw; subst hw0
  have hzre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans (mem_closedUnitDisk_iff.mp hz)
  have hzim : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans (mem_closedUnitDisk_iff.mp hz)
  rcases abs_le.mp hzre with ⟨hr1, hr2⟩
  rcases abs_le.mp hzim with ⟨hi1, hi2⟩
  have hx_lo : 23 / 32 ≤ 3 / 4 + (1 / 32 : ℝ) * z.re := by linarith
  have hx_hi : 3 / 4 + (1 / 32 : ℝ) * z.re ≤ 25 / 32 := by linarith
  have hy_sq : ((1 / 32 : ℝ) * z.im) ^ 2 ≤ 1 / 1024 := by nlinarith
  have hprof := smoothedAbs_radiusProfile ht0
  have hsm_le : smoothedAbs t (-((1 / 32 : ℝ) * z.im)) ≤ 1 / 32 + t := by
    have h1 := hprof.upperBound (-((1 / 32 : ℝ) * z.im))
    have h2 : |-((1 / 32 : ℝ) * z.im)| ≤ 1 / 32 := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]; linarith
    linarith
  refine ⟨⟨⟨by simp [fsFlatTeardropSubdisk], by simp [fsFlatTeardropSubdisk]⟩,
      by simp only [fsFlatTeardropSubdisk, toComplex_re]; linarith,
      by simp only [fsFlatTeardropSubdisk, toComplex_re]; linarith, ?_⟩, ?_⟩
  · simp only [fsFlatTeardropSubdisk, toComplex_re, toComplex_im]
    have hden : 0 < 3 / 4 + (1 / 32 : ℝ) * z.re := by linarith
    rw [lt_div_iff₀ hden]
    nlinarith
  · simp only [fsFlatTeardropSubdisk, toComplex_re, toComplex_im]
    linarith

end ResolutionClearanceAndFraming

#print axioms fs_kinkTeardropInt_disjoint_core
#print axioms fsTeardrop_starShaped_neg
#print axioms fs_teardropRounded_disjoint_all
#print axioms fs_kinkCoreRaw_a_deriv_on_teardrop
#print axioms fsFlatTeardropSubdisk_mapsTo_rounded

end Poincare4DModern.Core
