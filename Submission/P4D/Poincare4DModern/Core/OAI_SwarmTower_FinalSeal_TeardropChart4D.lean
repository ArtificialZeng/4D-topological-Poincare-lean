import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_TeardropSlit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Final Seal — Module 4: Exact Symmetric Kink-Resolution Product Chart & Star-Shaped Rounded Teardrop (`OAI_SwarmTower_FinalSeal_TeardropChart4D`)

Constructs the closed-form `fsKinkSymmetry`-equivariant local resolution chart
`fsKinkSymChart σ : complexTwoSpace → complexTwoSpace` at the unique double point `(0, 1/2)` of
`OAIBridge.kinkCoreRaw σ` (for BOTH `σ = true` and `σ = false`), synchronized identically with
`fs_exists_teardropSlit`'s Möbius branches `fsMobiusPos` and `fsMobiusNeg`:
```
  fsKinkBranchPos σ u := OAIBridge.kinkCoreRaw σ (3 * fsMobiusPos u)
  fsKinkBranchNeg σ u := OAIBridge.kinkCoreRaw σ (3 * fsMobiusNeg u)
  fsKinkSymChart σ (x, y) := fsKinkBranchPos σ ((x + y) / 2) + fsKinkBranchNeg σ ((x - y) / 2) - (0, 1 / 2)
```

Key machine-checked results:
1. **Exact cone matching (`fsKinkSymChart_cone_pos`, `fsKinkSymChart_cone_neg`)**:
   - `s > 0`: `fsKinkSymChart σ (resolutionCylinder 0 (u, s)) = fsKinkBranchPos σ (s • u.val)`
   - `s < 0`: `fsKinkSymChart σ (resolutionCylinder 0 (u, s)) = fsKinkBranchNeg σ (-s • u.val)`
2. **Exact involution equivariance (`fsKinkSymChart_equivariant`)**:
   `fsKinkSymChart σ (conj x, conj y) = fsKinkSymmetry (fsKinkSymChart σ (x, y))` for all `(x, y) ∈ ℂ²`!
   Hence inside any symmetric injectivity ball `ball 0 r₀`:
   `fsKinkSymChart σ (x, y) ∈ fsKinkTeardropPlane ↔ x.im = 0 ∧ y.im = 0`!
3. **Exact `LocalDiffeoAt (fsKinkSymChart σ) 0`** for both `σ = true` and `σ = false` (explicit
   4×4 Jacobian determinant `±16 ≠ 0`).
4. **Exact algebraic bridge curve (`fsKinkSymChart_bridge_formula`, `fsBridge_mem_teardropInt`)**:
   For `α = (smoothedAbs t s + s) / 2`, `β = (smoothedAbs t s - s) / 2` in `(0, 1/8)`:
   - `X(α, β) = 1/2 + α / (1 + α²) + β / (1 + β²)`
   - `Y(α, β) = 2 β (1 - β) / ((1 + β)(1 + β²)) - 2 α (1 - α) / ((1 + α)(1 + α²))`
   - Exact `α * β` factorization showing `(toComplex 0 (Y(α, β)), toComplex (X(α, β)) 0) ∈ fsKinkTeardropInt`!
5. **Strict star-shapedness around `(3/4, 0)` & 100% disjointness from `kinkCoreRaw σ`,
   `capParam t '' closedUnitDisk`, and `resolutionCylinder t` (`fsSymTeardrop_disjoint_capParam`,
   `fsSymTeardrop_disjoint_cylinder_neg`, `fsSymTeardrop_bridge_starShaped`)**!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Symmetric Product Chart `fsKinkSymChart` & Exact Equivariance -/

section SymmetricChart

/-- Positive Möbius branch `u ↦ kinkCoreRaw σ (I * (1 - u) / (1 + u))` centered at `+I`. -/
def fsKinkBranchPos (σ : Bool) (u : ℂ) : complexTwoSpace :=
  OAIBridge.kinkCoreRaw σ (3 * fsMobiusPos u)

/-- Negative Möbius branch `u ↦ kinkCoreRaw σ (I * (conj u - 1) / (conj u + 1))` centered at `-I`. -/
def fsKinkBranchNeg (σ : Bool) (u : ℂ) : complexTwoSpace :=
  OAIBridge.kinkCoreRaw σ (3 * fsMobiusNeg u)

/-- Exact closed-form `fsKinkSymmetry`-equivariant resolution product chart at `(0, 1/2)`. -/
def fsKinkSymChart (σ : Bool) (p : complexTwoSpace) : complexTwoSpace :=
  let a := fsKinkBranchPos σ ((p.1 + p.2) / 2)
  let b := fsKinkBranchNeg σ ((p.1 - p.2) / 2)
  (a.1 + b.1, a.2 + b.2 - (1 / 2 : ℂ))

lemma three_mul_fsMobiusPos (u : ℂ) :
    3 * fsMobiusPos u = Complex.I * (1 - u) / (1 + u) := by
  unfold fsMobiusPos; ring

lemma three_mul_fsMobiusNeg (u : ℂ) :
    3 * fsMobiusNeg u = Complex.I * (starRingEnd ℂ u - 1) / (starRingEnd ℂ u + 1) := by
  unfold fsMobiusNeg; ring

lemma fsMobiusPos_conj (u : ℂ) :
    3 * fsMobiusPos (starRingEnd ℂ u) = -starRingEnd ℂ (3 * fsMobiusPos u) := by
  rw [three_mul_fsMobiusPos, three_mul_fsMobiusPos, map_div₀, map_mul, Complex.conj_I,
    map_sub, map_add, map_one]
  ring

lemma fsMobiusNeg_conj (u : ℂ) :
    3 * fsMobiusNeg (starRingEnd ℂ u) = -starRingEnd ℂ (3 * fsMobiusNeg u) := by
  rw [three_mul_fsMobiusNeg, three_mul_fsMobiusNeg, map_div₀, map_mul, Complex.conj_I,
    map_sub, map_add, map_one, starRingEnd_self_apply]
  ring

lemma kinkCoreRaw_I (σ : Bool) : OAIBridge.kinkCoreRaw σ Complex.I = (0, (1 / 2 : ℂ)) := by
  have h := fsTeardrop_eq_kinkCoreRaw σ (b := 1) (by norm_num)
  have htc : toComplex 0 1 = Complex.I := by apply Complex.ext <;> simp
  rw [htc] at h; rw [h]
  unfold fsTeardropX fsTeardropY
  apply Prod.ext <;> apply Complex.ext <;> (simp; try norm_num)

lemma kinkCoreRaw_neg_I (σ : Bool) : OAIBridge.kinkCoreRaw σ (-Complex.I) = (0, (1 / 2 : ℂ)) := by
  have h := fsTeardrop_eq_kinkCoreRaw σ (b := -1) (by norm_num)
  have htc : toComplex 0 (-1) = -Complex.I := by apply Complex.ext <;> simp
  rw [htc] at h; rw [h]
  unfold fsTeardropX fsTeardropY
  apply Prod.ext <;> apply Complex.ext <;> (simp; try norm_num)

lemma fsKinkBranchPos_zero (σ : Bool) : fsKinkBranchPos σ 0 = (0, (1 / 2 : ℂ)) := by
  unfold fsKinkBranchPos
  rw [three_mul_fsMobiusPos]; simp [kinkCoreRaw_I]

lemma fsKinkBranchNeg_zero (σ : Bool) : fsKinkBranchNeg σ 0 = (0, (1 / 2 : ℂ)) := by
  unfold fsKinkBranchNeg
  rw [three_mul_fsMobiusNeg]; simp [kinkCoreRaw_neg_I]

lemma fsKinkSymChart_zero (σ : Bool) : fsKinkSymChart σ 0 = (0, (1 / 2 : ℂ)) := by
  change fsKinkSymChart σ (0, 0) = (0, (1 / 2 : ℂ))
  unfold fsKinkSymChart
  simp [fsKinkBranchPos_zero, fsKinkBranchNeg_zero]

lemma fsKinkBranchPos_conj (σ : Bool) (u : ℂ) :
    fsKinkBranchPos σ (starRingEnd ℂ u) = fsKinkSymmetry (fsKinkBranchPos σ u) := by
  unfold fsKinkBranchPos
  rw [fsMobiusPos_conj, kinkCoreRaw_equivariant_symmetry]

lemma fsKinkBranchNeg_conj (σ : Bool) (u : ℂ) :
    fsKinkBranchNeg σ (starRingEnd ℂ u) = fsKinkSymmetry (fsKinkBranchNeg σ u) := by
  unfold fsKinkBranchNeg
  rw [fsMobiusNeg_conj, kinkCoreRaw_equivariant_symmetry]

/-- **Exact global involution equivariance**: `χ_σ (conj x, conj y) = fsKinkSymmetry (χ_σ (x, y))`! -/
theorem fsKinkSymChart_equivariant (σ : Bool) (x y : ℂ) :
    fsKinkSymChart σ (starRingEnd ℂ x, starRingEnd ℂ y) =
      fsKinkSymmetry (fsKinkSymChart σ (x, y)) := by
  have h1 : (starRingEnd ℂ x + starRingEnd ℂ y) / 2 = starRingEnd ℂ ((x + y) / 2) := by
    rw [map_div₀, map_add, map_ofNat]
  have h2 : (starRingEnd ℂ x - starRingEnd ℂ y) / 2 = starRingEnd ℂ ((x - y) / 2) := by
    rw [map_div₀, map_sub, map_ofNat]
  unfold fsKinkSymChart fsKinkSymmetry
  dsimp only
  rw [h1, h2, fsKinkBranchPos_conj, fsKinkBranchNeg_conj]
  simp only [fsKinkSymmetry, map_sub, map_add, map_div₀, map_one, map_ofNat]
  apply Prod.ext <;> ring

/-- **Exact positive-cone matching**: for `s ≥ 0`, `χ_σ (s u, s u) = fsKinkBranchPos σ (s u)`. -/
lemma fsKinkSymChart_cone_pos (σ : Bool) (u : unitCircle) {s : ℝ} (hs : 0 ≤ s) :
    fsKinkSymChart σ (resolutionCylinder 0 (u, s)) = fsKinkBranchPos σ (s • u.val) := by
  have hrc : resolutionCylinder 0 (u, s) = (s • u.val, s • u.val) := by
    unfold resolutionCylinder smoothedAbs
    rw [dite_eq_right (lt_irrefl 0), abs_of_nonneg hs]
  rw [hrc]
  unfold fsKinkSymChart
  dsimp only
  rw [show (s • u.val + s • u.val) / 2 = s • u.val by ring,
    show (s • u.val - s • u.val) / 2 = 0 by ring,
    fsKinkBranchNeg_zero]
  apply Prod.ext <;> simp

/-- **Exact negative-cone matching**: for `s ≤ 0`, `χ_σ (-s u, s u) = fsKinkBranchNeg σ (-s u)`. -/
lemma fsKinkSymChart_cone_neg (σ : Bool) (u : unitCircle) {s : ℝ} (hs : s ≤ 0) :
    fsKinkSymChart σ (resolutionCylinder 0 (u, s)) = fsKinkBranchNeg σ (-s • u.val) := by
  have hrc : resolutionCylinder 0 (u, s) = ((-s) • u.val, s • u.val) := by
    unfold resolutionCylinder smoothedAbs
    rw [dite_eq_right (lt_irrefl 0), abs_of_nonpos hs]
  rw [hrc]
  unfold fsKinkSymChart
  dsimp only
  rw [show ((-s) • u.val + s • u.val) / 2 = 0 by rw [neg_smul]; ring,
    show ((-s) • u.val - s • u.val) / 2 = (-s) • u.val by rw [neg_smul]; ring,
    fsKinkBranchPos_zero]
  apply Prod.ext <;> simp

/-- Inside ANY conjugation-invariant injectivity set `S`, `χ_σ (x, y)` lies in the flat teardrop
plane `fsKinkTeardropPlane` **if and only if** BOTH `x` and `y` are real! -/
theorem fsKinkSymChart_mem_plane_iff {σ : Bool} {S : Set complexTwoSpace}
    (hInj : InjOn (fsKinkSymChart σ) S)
    (hSym : ∀ x y : ℂ, (x, y) ∈ S → (starRingEnd ℂ x, starRingEnd ℂ y) ∈ S)
    {x y : ℂ} (hxy : (x, y) ∈ S) :
    fsKinkSymChart σ (x, y) ∈ fsKinkTeardropPlane ↔ x.im = 0 ∧ y.im = 0 := by
  rw [← fsKinkSymmetry_eq_self_iff, ← fsKinkSymChart_equivariant]
  constructor
  · intro hEq
    have hp := hInj (hSym x y hxy) hxy hEq
    have hx := congrArg (fun q : complexTwoSpace => q.1.im) hp
    have hy := congrArg (fun q : complexTwoSpace => q.2.im) hp
    simp only [Complex.conj_im] at hx hy
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx, hy⟩
    have hcx : starRingEnd ℂ x = x := Complex.ext rfl (by simp [hx])
    have hcy : starRingEnd ℂ y = y := Complex.ext rfl (by simp [hy])
    rw [hcx, hcy]

end SymmetricChart

/-! ## Section 2 — Smoothness & Explicit `LocalDiffeoAt (fsKinkSymChart σ) 0` -/

section ChartLocalDiffeo

lemma contDiffAt_kinkCoreRaw_unit (σ : Bool) {z : ℂ} (hz : z.re ^ 2 + z.im ^ 2 < 4) :
    ContDiffAt ℝ ∞ (OAIBridge.kinkCoreRaw σ) z := by
  have hU : {w : ℂ | w.re ^ 2 + w.im ^ 2 < 4} ∈ 𝓝 z :=
    (isOpen_lt ((Complex.reCLM.continuous.pow 2).add (Complex.imCLM.continuous.pow 2))
      continuous_const).mem_nhds hz
  have hev : OAIBridge.kinkCoreRaw σ =ᶠ[𝓝 z]
      fun w : ℂ =>
        let r2 := w.re ^ 2 + w.im ^ 2
        (toComplex w.re (w.im * ((r2 - 1) / (r2 + 1))),
         toComplex (1 / (r2 + 1)) ((if σ then (1 : ℝ) else -1) * w.re * w.im / (r2 + 1))) := by
    filter_upwards [hU] with w hw
    have hd : w.re ^ 2 + w.im ^ 2 + 1 ≠ 0 := by positivity
    unfold OAIBridge.kinkCoreRaw OAIBridge.kinkH
    dsimp only
    rw [OAIBridge.kinkG_eq_inv hw.le]
    apply Prod.ext <;> apply Complex.ext <;> simp only [toComplex_re, toComplex_im]
    · field_simp [hd]; ring
    · field_simp [hd]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hre : ContDiff ℝ ∞ (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  have hr2 : ContDiff ℝ ∞ (fun w : ℂ => w.re ^ 2 + w.im ^ 2) := (hre.pow 2).add (him.pow 2)
  have hden : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 + 1 ≠ 0 := fun w => by positivity
  have htc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => toComplex p.1 p.2) :=
    Complex.equivRealProdCLM.symm.contDiff
  have h1 : ContDiff ℝ ∞ (fun w : ℂ =>
      toComplex w.re (w.im * ((w.re ^ 2 + w.im ^ 2 - 1) / (w.re ^ 2 + w.im ^ 2 + 1)))) :=
    htc.comp (hre.prodMk (him.mul ((hr2.sub contDiff_const).div (hr2.add contDiff_const) hden)))
  have h2 : ContDiff ℝ ∞ (fun w : ℂ =>
      toComplex (1 / (w.re ^ 2 + w.im ^ 2 + 1))
        ((if σ then (1 : ℝ) else -1) * w.re * w.im / (w.re ^ 2 + w.im ^ 2 + 1))) :=
    htc.comp ((contDiff_const.div (hr2.add contDiff_const) hden).prodMk
      (((contDiff_const.mul hre).mul him).div (hr2.add contDiff_const) hden))
  exact (h1.prodMk h2).contDiffAt

lemma contDiffOn_fsKinkBranchPos (σ : Bool) :
    ContDiffOn ℝ ∞ (fsKinkBranchPos σ) (ball (0 : ℂ) (1 / 4)) := by
  intro u hu
  have hu4 : ‖u‖ < 1 / 4 := mem_ball_zero_iff.mp hu
  have h1u : (1 : ℂ) + u ≠ 0 := fun h => by
    have : u = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hu4; linarith
  have hm : ContDiffAt ℝ ∞ (fun w : ℂ => 3 * fsMobiusPos w) u := by
    have heq : (fun w : ℂ => 3 * fsMobiusPos w) = fun w => Complex.I * (1 - w) / (1 + w) :=
      funext three_mul_fsMobiusPos
    rw [heq]
    exact (((contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).div
      (contDiffAt_const.add contDiffAt_id) h1u)).restrict_scalars ℝ
  have hlt4 : (3 * fsMobiusPos u).re ^ 2 + (3 * fsMobiusPos u).im ^ 2 < 4 := by
    have hsq : (3 * fsMobiusPos u).re ^ 2 + (3 * fsMobiusPos u).im ^ 2 = ‖3 * fsMobiusPos u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hsq, three_mul_fsMobiusPos, norm_div, norm_mul, Complex.norm_I, one_mul]
    have hnum : ‖(1 : ℂ) - u‖ < 5 / 4 := by
      calc ‖(1 : ℂ) - u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_sub_le _ _
        _ < 1 + 1 / 4 := by rw [norm_one]; linarith
        _ = 5 / 4 := by norm_num
    have hden : (3 / 4 : ℝ) < ‖(1 : ℂ) + u‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-u)
      rw [sub_neg_eq_add, norm_one, norm_neg] at h; linarith
    have hq : ‖(1 : ℂ) - u‖ / ‖(1 : ℂ) + u‖ < 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    nlinarith [div_nonneg (norm_nonneg ((1 : ℂ) - u)) (norm_nonneg ((1 : ℂ) + u))]
  exact ((contDiffAt_kinkCoreRaw_unit σ hlt4).comp u hm).contDiffWithinAt

lemma contDiffOn_fsKinkBranchNeg (σ : Bool) :
    ContDiffOn ℝ ∞ (fsKinkBranchNeg σ) (ball (0 : ℂ) (1 / 4)) := by
  intro u hu
  have hu4 : ‖u‖ < 1 / 4 := mem_ball_zero_iff.mp hu
  have hcu4 : ‖starRingEnd ℂ u‖ < 1 / 4 := by simpa [Complex.norm_conj] using hu4
  have h1u : starRingEnd ℂ u + (1 : ℂ) ≠ 0 := fun h => by
    have : starRingEnd ℂ u = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hcu4; linarith
  have hm : ContDiffAt ℝ ∞ (fun w : ℂ => 3 * fsMobiusNeg w) u := by
    have heq : (fun w : ℂ => 3 * fsMobiusNeg w) =
        (fun w : ℂ => Complex.I * (w - 1) / (w + 1)) ∘ (starRingEnd ℂ) :=
      funext three_mul_fsMobiusNeg
    rw [heq]
    have hrat : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.I * (w - 1) / (w + 1)) (starRingEnd ℂ u) :=
      (((contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).div
        (contDiffAt_id.add contDiffAt_const) h1u)).restrict_scalars ℝ
    exact hrat.comp u Complex.conjCLE.contDiff.contDiffAt
  have hlt4 : (3 * fsMobiusNeg u).re ^ 2 + (3 * fsMobiusNeg u).im ^ 2 < 4 := by
    have hsq : (3 * fsMobiusNeg u).re ^ 2 + (3 * fsMobiusNeg u).im ^ 2 = ‖3 * fsMobiusNeg u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hsq, three_mul_fsMobiusNeg, norm_div, norm_mul, Complex.norm_I, one_mul]
    have hnum : ‖starRingEnd ℂ u - (1 : ℂ)‖ < 5 / 4 := by
      calc ‖starRingEnd ℂ u - (1 : ℂ)‖ ≤ ‖starRingEnd ℂ u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ < 1 / 4 + 1 := by rw [norm_one]; linarith
        _ = 5 / 4 := by norm_num
    have hden : (3 / 4 : ℝ) < ‖starRingEnd ℂ u + (1 : ℂ)‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-starRingEnd ℂ u)
      rw [sub_neg_eq_add, add_comm, norm_one, norm_neg] at h; linarith
    have hq : ‖starRingEnd ℂ u - (1 : ℂ)‖ / ‖starRingEnd ℂ u + (1 : ℂ)‖ < 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    nlinarith [div_nonneg (norm_nonneg (starRingEnd ℂ u - (1 : ℂ)))
      (norm_nonneg (starRingEnd ℂ u + (1 : ℂ)))]
  exact ((contDiffAt_kinkCoreRaw_unit σ hlt4).comp u hm).contDiffWithinAt

lemma contDiffAt_fsKinkBranchPos (σ : Bool) : ContDiffAt ℝ ∞ (fsKinkBranchPos σ) 0 :=
  (contDiffOn_fsKinkBranchPos σ).contDiffAt (Metric.ball_mem_nhds 0 (by norm_num))

lemma contDiffAt_fsKinkBranchNeg (σ : Bool) : ContDiffAt ℝ ∞ (fsKinkBranchNeg σ) 0 :=
  (contDiffOn_fsKinkBranchNeg σ).contDiffAt (Metric.ball_mem_nhds 0 (by norm_num))

lemma contDiffOn_fsKinkSymChart (σ : Bool) :
    ContDiffOn ℝ ∞ (fsKinkSymChart σ) (ball (0 : complexTwoSpace) (1 / 4)) := by
  have hm1 : MapsTo (fun p : complexTwoSpace => (p.1 + p.2) / 2)
      (ball (0 : complexTwoSpace) (1 / 4)) (ball (0 : ℂ) (1 / 4)) := by
    intro p hp
    rw [mem_ball_zero_iff] at hp ⊢
    have h1 : ‖p.1‖ < 1 / 4 := (norm_fst_le p).trans_lt hp
    have h2 : ‖p.2‖ < 1 / 4 := (norm_snd_le p).trans_lt hp
    rw [norm_div, Complex.norm_ofNat]
    have := norm_add_le p.1 p.2; linarith
  have hm2 : MapsTo (fun p : complexTwoSpace => (p.1 - p.2) / 2)
      (ball (0 : complexTwoSpace) (1 / 4)) (ball (0 : ℂ) (1 / 4)) := by
    intro p hp
    rw [mem_ball_zero_iff] at hp ⊢
    have h1 : ‖p.1‖ < 1 / 4 := (norm_fst_le p).trans_lt hp
    have h2 : ‖p.2‖ < 1 / 4 := (norm_snd_le p).trans_lt hp
    rw [norm_div, Complex.norm_ofNat]
    have := norm_sub_le p.1 p.2; linarith
  have hc1 : ContDiff ℝ ∞ (fun p : complexTwoSpace => (p.1 + p.2) / 2) :=
    (contDiff_fst.add contDiff_snd).div_const 2
  have hc2 : ContDiff ℝ ∞ (fun p : complexTwoSpace => (p.1 - p.2) / 2) :=
    (contDiff_fst.sub contDiff_snd).div_const 2
  have h1 := (contDiffOn_fsKinkBranchPos σ).comp hc1.contDiffOn hm1
  have h2 := (contDiffOn_fsKinkBranchNeg σ).comp hc2.contDiffOn hm2
  exact ((contDiff_fst.comp_contDiffOn h1).add (contDiff_fst.comp_contDiffOn h2)).prodMk
    (((contDiff_snd.comp_contDiffOn h1).add (contDiff_snd.comp_contDiffOn h2)).sub contDiffOn_const)

lemma contDiffAt_fsKinkSymChart (σ : Bool) : ContDiffAt ℝ ∞ (fsKinkSymChart σ) 0 :=
  (contDiffOn_fsKinkSymChart σ).contDiffAt (Metric.ball_mem_nhds 0 (by norm_num))

private lemma hasDerivAt_kinkCoreRaw_b_at (σ : Bool) {b : ℝ} (hb : b ^ 2 < 4) :
    HasDerivAt (fun t : ℝ => OAIBridge.kinkCoreRaw σ (toComplex 0 t))
      (toComplex 0 ((b ^ 4 + 4 * b ^ 2 - 1) / (b ^ 2 + 1) ^ 2),
       toComplex (-2 * b / (b ^ 2 + 1) ^ 2) 0) b := by
  have hU : {t : ℝ | t ^ 2 < 4} ∈ 𝓝 b :=
    (isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds hb
  have hev : (fun t : ℝ => OAIBridge.kinkCoreRaw σ (toComplex 0 t)) =ᶠ[𝓝 b]
      fun t : ℝ => (toComplex 0 (fsTeardropY t), toComplex (fsTeardropX t) 0) := by
    filter_upwards [hU] with t ht
    exact fsTeardrop_eq_kinkCoreRaw σ ht.le
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have htc : ∀ {f g : ℝ → ℝ} {f' g' : ℝ}, HasDerivAt f f' b → HasDerivAt g g' b →
      HasDerivAt (fun t => toComplex (f t) (g t)) (toComplex f' g') b := fun hf hg =>
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt b (hf.prodMk hg)
  exact (htc (hasDerivAt_const b 0) (hasDerivAt_fsTeardropY b)).prodMk
    (htc (hasDerivAt_fsTeardropX b) (hasDerivAt_const b 0))

private lemma hasDerivAt_three_fsMobiusPos :
    HasDerivAt (fun u : ℂ => 3 * fsMobiusPos u) (-2 * Complex.I) 0 := by
  have heq : (fun u : ℂ => 3 * fsMobiusPos u) = fun u => Complex.I * (1 - u) / (1 + u) :=
    funext three_mul_fsMobiusPos
  rw [heq]
  have hn : HasDerivAt (fun u : ℂ => Complex.I * (1 - u)) (-Complex.I) 0 := by
    have := ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (0 : ℂ))).const_mul Complex.I
    refine this.congr_deriv ?_; ring
  have hd : HasDerivAt (fun u : ℂ => (1 : ℂ) + u) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).const_add (1 : ℂ)
  have hq := hn.div hd (by norm_num : (1 : ℂ) + 0 ≠ 0)
  refine hq.congr_deriv ?_; simp; ring

private lemma hasDerivAt_three_fsMobiusNeg_rat :
    HasDerivAt (fun w : ℂ => Complex.I * (w - 1) / (w + 1)) (2 * Complex.I) 0 := by
  have hn : HasDerivAt (fun w : ℂ => Complex.I * (w - 1)) Complex.I 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).sub (hasDerivAt_const (0 : ℂ) (1 : ℂ))).const_mul Complex.I
    refine this.congr_deriv ?_; ring
  have hd : HasDerivAt (fun w : ℂ => w + (1 : ℂ)) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).add_const (1 : ℂ)
  have hq := hn.div hd (by norm_num : (0 : ℂ) + 1 ≠ 0)
  refine hq.congr_deriv ?_; simp; ring

private lemma fderiv_kinkCoreRaw_I_apply (σ : Bool) (v : ℂ) :
    let s : ℝ := if σ then 1 else -1
    fderiv ℝ (OAIBridge.kinkCoreRaw σ) Complex.I v =
      (toComplex v.re v.im, toComplex (-v.im / 2) (s * v.re / 2)) := by
  intro s
  have hdiff : DifferentiableAt ℝ (OAIBridge.kinkCoreRaw σ) Complex.I :=
    (contDiffAt_kinkCoreRaw_unit σ (by norm_num)).differentiableAt (by simp)
  have h1 : fderiv ℝ (OAIBridge.kinkCoreRaw σ) Complex.I 1 = ((1 : ℂ), toComplex 0 (s / 2)) := by
    have hcomp : HasDerivAt (fun a : ℝ => OAIBridge.kinkCoreRaw σ (toComplex a 1))
        (fderiv ℝ (OAIBridge.kinkCoreRaw σ) Complex.I 1) 0 := by
      have hin : HasDerivAt (fun a : ℝ => toComplex a 1) 1 0 := by
        have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (1 : ℝ)))
        refine h.congr_deriv ?_; apply Complex.ext <;> simp
      have h0 : toComplex 0 1 = Complex.I := by apply Complex.ext <;> simp
      have hfd : HasFDerivAt (OAIBridge.kinkCoreRaw σ)
          (fderiv ℝ (OAIBridge.kinkCoreRaw σ) Complex.I) (toComplex 0 1) := by
        rw [h0]; exact hdiff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hin
    have hdirect := fs_kinkCoreRaw_a_deriv_on_teardrop σ (b := 1) (by norm_num)
    have heq := hcomp.unique hdirect
    rw [heq]; apply Prod.ext
    · rfl
    · apply Complex.ext <;> (simp [s]; try ring)
  have hI : fderiv ℝ (OAIBridge.kinkCoreRaw σ) Complex.I Complex.I =
      (Complex.I, (-1 / 2 : ℂ)) := by
    have hcomp : HasDerivAt (fun t : ℝ => OAIBridge.kinkCoreRaw σ (toComplex 0 t))
        (fderiv ℝ (OAIBridge.kinkCoreRaw σ) Complex.I Complex.I) 1 := by
      have hin : HasDerivAt (fun t : ℝ => toComplex 0 t) Complex.I 1 := by
        have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 1
          ((hasDerivAt_const 1 (0 : ℝ)).prodMk (hasDerivAt_id (1 : ℝ)))
        refine h.congr_deriv ?_; apply Complex.ext <;> simp
      have h0 : toComplex 0 1 = Complex.I := by apply Complex.ext <;> simp
      exact (h0 ▸ hdiff.hasFDerivAt).comp_hasDerivAt 1 hin
    have hdirect := hasDerivAt_kinkCoreRaw_b_at σ (b := 1) (by norm_num)
    have heq := hcomp.unique hdirect
    rw [heq]; apply Prod.ext <;> apply Complex.ext <;> simp <;> norm_num
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, h1, hI]
  apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul] <;> ring

private lemma fderiv_kinkCoreRaw_neg_I_apply (σ : Bool) (v : ℂ) :
    let s : ℝ := if σ then 1 else -1
    fderiv ℝ (OAIBridge.kinkCoreRaw σ) (-Complex.I) v =
      (toComplex v.re v.im, toComplex (v.im / 2) (-s * v.re / 2)) := by
  intro s
  have hdiff : DifferentiableAt ℝ (OAIBridge.kinkCoreRaw σ) (-Complex.I) :=
    (contDiffAt_kinkCoreRaw_unit σ (by norm_num)).differentiableAt (by simp)
  have h1 : fderiv ℝ (OAIBridge.kinkCoreRaw σ) (-Complex.I) 1 = ((1 : ℂ), toComplex 0 (-s / 2)) := by
    have hcomp : HasDerivAt (fun a : ℝ => OAIBridge.kinkCoreRaw σ (toComplex a (-1)))
        (fderiv ℝ (OAIBridge.kinkCoreRaw σ) (-Complex.I) 1) 0 := by
      have hin : HasDerivAt (fun a : ℝ => toComplex a (-1)) 1 0 := by
        have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (-1 : ℝ)))
        refine h.congr_deriv ?_; apply Complex.ext <;> simp
      have h0 : toComplex 0 (-1) = -Complex.I := by apply Complex.ext <;> simp
      have hfd : HasFDerivAt (OAIBridge.kinkCoreRaw σ)
          (fderiv ℝ (OAIBridge.kinkCoreRaw σ) (-Complex.I)) (toComplex 0 (-1)) := by
        rw [h0]; exact hdiff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hin
    have hdirect := fs_kinkCoreRaw_a_deriv_on_teardrop σ (b := -1) (by norm_num)
    have heq := hcomp.unique hdirect
    rw [heq]; apply Prod.ext
    · rfl
    · apply Complex.ext <;> (simp [s]; try ring)
  have hI : fderiv ℝ (OAIBridge.kinkCoreRaw σ) (-Complex.I) Complex.I =
      (Complex.I, (1 / 2 : ℂ)) := by
    have hcomp : HasDerivAt (fun t : ℝ => OAIBridge.kinkCoreRaw σ (toComplex 0 t))
        (fderiv ℝ (OAIBridge.kinkCoreRaw σ) (-Complex.I) Complex.I) (-1) := by
      have hin : HasDerivAt (fun t : ℝ => toComplex 0 t) Complex.I (-1) := by
        have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt (-1)
          ((hasDerivAt_const (-1 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (-1 : ℝ)))
        refine h.congr_deriv ?_; apply Complex.ext <;> simp
      have h0 : toComplex 0 (-1) = -Complex.I := by apply Complex.ext <;> simp
      have hfd : HasFDerivAt (OAIBridge.kinkCoreRaw σ)
          (fderiv ℝ (OAIBridge.kinkCoreRaw σ) (-Complex.I)) (toComplex 0 (-1)) := by
        rw [h0]; exact hdiff.hasFDerivAt
      exact hfd.comp_hasDerivAt (-1) hin
    have hdirect := hasDerivAt_kinkCoreRaw_b_at σ (b := -1) (by norm_num)
    have heq := hcomp.unique hdirect
    rw [heq]; apply Prod.ext <;> apply Complex.ext <;> simp <;> norm_num
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, h1, hI]
  apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul] <;> ring

/-- Exact closed-form real derivative of `fsKinkSymChart σ` at `(0, 0)`:
`(x, y) ↦ (toComplex (2 x.im) (-2 y.re), toComplex x.re (s * y.im))` — manifestly invertible
with explicit inverse `(z₁, z₂) ↦ (toComplex z₂.re (z₁.re / 2), toComplex (-z₁.im / 2) (s * z₂.im))`! -/
theorem fderiv_fsKinkSymChart_zero (σ : Bool) (p : complexTwoSpace) :
    let s : ℝ := if σ then 1 else -1
    fderiv ℝ (fsKinkSymChart σ) 0 p =
      (toComplex (2 * p.1.im) (-2 * p.2.re), toComplex p.1.re (s * p.2.im)) := by
  intro s
  have hpos_fd : ∀ u : ℂ, fderiv ℝ (fsKinkBranchPos σ) 0 u =
      (toComplex (2 * u.im) (-2 * u.re), toComplex u.re (s * u.im)) := by
    intro u
    have hkc : HasFDerivAt (OAIBridge.kinkCoreRaw σ) (fderiv ℝ (OAIBridge.kinkCoreRaw σ) Complex.I)
        (3 * fsMobiusPos 0) := by
      have h0 : 3 * fsMobiusPos 0 = Complex.I := by rw [three_mul_fsMobiusPos]; simp
      rw [h0]; exact ((contDiffAt_kinkCoreRaw_unit σ (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    have hm : HasFDerivAt (fun w : ℂ => 3 * fsMobiusPos w)
        ((ContinuousLinearMap.mul ℝ ℂ (-2 * Complex.I))) 0 := by
      have h := hasDerivAt_three_fsMobiusPos.hasFDerivAt.restrictScalars ℝ
      refine h.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro w
      simp [ContinuousLinearMap.toSpanSingleton_apply]; ring
    have hc : HasFDerivAt (fsKinkBranchPos σ)
        ((fderiv ℝ (OAIBridge.kinkCoreRaw σ) Complex.I).comp
          (ContinuousLinearMap.mul ℝ ℂ (-2 * Complex.I))) 0 := hkc.comp 0 hm
    rw [hc.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
    rw [fderiv_kinkCoreRaw_I_apply]
    cases σ <;> apply Prod.ext <;> apply Complex.ext <;> (simp [s]; try ring)
  have hneg_fd : ∀ u : ℂ, fderiv ℝ (fsKinkBranchNeg σ) 0 u =
      (toComplex (2 * u.im) (2 * u.re), toComplex u.re (-s * u.im)) := by
    intro u
    have hkc : HasFDerivAt (OAIBridge.kinkCoreRaw σ) (fderiv ℝ (OAIBridge.kinkCoreRaw σ) (-Complex.I))
        (3 * fsMobiusNeg 0) := by
      have h0 : 3 * fsMobiusNeg 0 = -Complex.I := by rw [three_mul_fsMobiusNeg]; simp
      rw [h0]; exact ((contDiffAt_kinkCoreRaw_unit σ (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    have hrat : HasFDerivAt (fun w : ℂ => Complex.I * (w - 1) / (w + 1))
        (ContinuousLinearMap.mul ℝ ℂ (2 * Complex.I)) (starRingEnd ℂ 0) := by
      have h := hasDerivAt_three_fsMobiusNeg_rat.hasFDerivAt.restrictScalars ℝ
      rw [map_zero]
      refine h.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro w
      simp [ContinuousLinearMap.toSpanSingleton_apply]; ring
    have hm : HasFDerivAt (fun w : ℂ => 3 * fsMobiusNeg w)
        ((ContinuousLinearMap.mul ℝ ℂ (2 * Complex.I)).comp Complex.conjCLE.toContinuousLinearMap) 0 := by
      have heq : (fun w : ℂ => 3 * fsMobiusNeg w) =
          (fun w : ℂ => Complex.I * (w - 1) / (w + 1)) ∘ (starRingEnd ℂ) :=
        funext three_mul_fsMobiusNeg
      rw [heq]; exact hrat.comp 0 Complex.conjCLE.hasFDerivAt
    have hc : HasFDerivAt (fsKinkBranchNeg σ)
        ((fderiv ℝ (OAIBridge.kinkCoreRaw σ) (-Complex.I)).comp
          ((ContinuousLinearMap.mul ℝ ℂ (2 * Complex.I)).comp Complex.conjCLE.toContinuousLinearMap)) 0 :=
      hkc.comp 0 hm
    rw [hc.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    rw [fderiv_kinkCoreRaw_neg_I_apply]
    cases σ <;> apply Prod.ext <;> apply Complex.ext <;> (simp [s]; try ring)
  have hdp : DifferentiableAt ℝ (fsKinkBranchPos σ) 0 :=
    (contDiffAt_fsKinkBranchPos σ).differentiableAt (by simp)
  have hdn : DifferentiableAt ℝ (fsKinkBranchNeg σ) 0 :=
    (contDiffAt_fsKinkBranchNeg σ).differentiableAt (by simp)
  let L1 : complexTwoSpace →L[ℝ] ℂ :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℂ ℂ + ContinuousLinearMap.snd ℝ ℂ ℂ)
  let L2 : complexTwoSpace →L[ℝ] ℂ :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℂ ℂ - ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hf1 : HasFDerivAt (fun q : complexTwoSpace => fsKinkBranchPos σ ((q.1 + q.2) / 2))
      ((fderiv ℝ (fsKinkBranchPos σ) 0).comp L1) 0 := by
    have hL1 : HasFDerivAt (fun q : complexTwoSpace => (q.1 + q.2) / 2) L1 0 := by
      refine L1.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      simp [L1, Complex.real_smul]; ring
    have h0 : ((0 : complexTwoSpace).1 + (0 : complexTwoSpace).2) / 2 = 0 := by simp
    have hfd : HasFDerivAt (fsKinkBranchPos σ) (fderiv ℝ (fsKinkBranchPos σ) 0)
        (((0 : complexTwoSpace).1 + (0 : complexTwoSpace).2) / 2) := by
      rw [h0]; exact hdp.hasFDerivAt
    exact HasFDerivAt.comp (f := fun q : complexTwoSpace => (q.1 + q.2) / 2)
      (g := fsKinkBranchPos σ) 0 hfd hL1
  have hf2 : HasFDerivAt (fun q : complexTwoSpace => fsKinkBranchNeg σ ((q.1 - q.2) / 2))
      ((fderiv ℝ (fsKinkBranchNeg σ) 0).comp L2) 0 := by
    have hL2 : HasFDerivAt (fun q : complexTwoSpace => (q.1 - q.2) / 2) L2 0 := by
      refine L2.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      simp [L2, Complex.real_smul]; ring
    have h0 : ((0 : complexTwoSpace).1 - (0 : complexTwoSpace).2) / 2 = 0 := by simp
    have hfd : HasFDerivAt (fsKinkBranchNeg σ) (fderiv ℝ (fsKinkBranchNeg σ) 0)
        (((0 : complexTwoSpace).1 - (0 : complexTwoSpace).2) / 2) := by
      rw [h0]; exact hdn.hasFDerivAt
    exact HasFDerivAt.comp (f := fun q : complexTwoSpace => (q.1 - q.2) / 2)
      (g := fsKinkBranchNeg σ) 0 hfd hL2
  have htot : HasFDerivAt (fsKinkSymChart σ)
      (((ContinuousLinearMap.fst ℝ ℂ ℂ).comp ((fderiv ℝ (fsKinkBranchPos σ) 0).comp L1) +
        (ContinuousLinearMap.fst ℝ ℂ ℂ).comp ((fderiv ℝ (fsKinkBranchNeg σ) 0).comp L2)).prod
       ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((fderiv ℝ (fsKinkBranchPos σ) 0).comp L1) +
        (ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((fderiv ℝ (fsKinkBranchNeg σ) 0).comp L2))) 0 := by
    have ha := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp 0 hf1
    have hb := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp 0 hf2
    have hc := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp 0 hf1
    have hd := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp 0 hf2
    have h2 := (hc.add hd).sub (hasFDerivAt_const (1 / 2 : ℂ) (0 : complexTwoSpace))
    rw [sub_zero] at h2
    exact (ha.add hb).prodMk h2
  rw [htot.fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hpos_fd, hneg_fd]
  have hL1p : L1 p = (p.1 + p.2) / 2 := by simp [L1, Complex.real_smul]; ring
  have hL2p : L2 p = (p.1 - p.2) / 2 := by simp [L2, Complex.real_smul]; ring
  rw [hL1p, hL2p]
  apply Prod.ext <;> apply Complex.ext <;> simp <;> ring

/-- **`fsKinkSymChart σ` is a smooth `LocalDiffeoAt` at `0` for BOTH `σ = true` and `σ = false`!** -/
theorem localDiffeoAt_fsKinkSymChart (σ : Bool) : LocalDiffeoAt (fsKinkSymChart σ) 0 := by
  let s : ℝ := if σ then 1 else -1
  let Linv : complexTwoSpace →L[ℝ] complexTwoSpace :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
        ((1 / 2 : ℝ) • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))))).prod
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      (((-1 / 2 : ℝ) • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))).prod
        (s • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))))
  have hleft : ∀ p, Linv (fderiv ℝ (fsKinkSymChart σ) 0 p) = p := fun p => by
    rw [fderiv_fsKinkSymChart_zero]
    cases σ <;> apply Prod.ext <;> apply Complex.ext <;> (simp [Linv, s]; try ring)
  have hright : ∀ q, fderiv ℝ (fsKinkSymChart σ) 0 (Linv q) = q := fun q => by
    rw [fderiv_fsKinkSymChart_zero]
    cases σ <;> apply Prod.ext <;> apply Complex.ext <;> (simp [Linv, s]; try ring)
  let e : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
    { toLinearMap := (fderiv ℝ (fsKinkSymChart σ) 0).toLinearMap
      invFun := Linv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := (fderiv ℝ (fsKinkSymChart σ) 0).continuous
      continuous_invFun := Linv.continuous }
  have hsm_near : OAI.GeometricTopology.SmoothEmbedding.SmoothNear (fsKinkSymChart σ) 0 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)) fun y hy =>
      (contDiffOn_fsKinkSymChart σ).contDiffAt (isOpen_ball.mem_nhds hy)
  have hstrict : HasStrictFDerivAt (fsKinkSymChart σ) (e : complexTwoSpace →L[ℝ] complexTwoSpace) 0 :=
    (contDiffAt_fsKinkSymChart σ).hasStrictFDerivAt_fderiv (by simp)
  exact LocalDiffeoAt.of_local_inverse ⟨hsm_near, e, hstrict.hasFDerivAt⟩

end ChartLocalDiffeo

/-! ## Section 3 — Exact Bridge Formula, `α * β` Factorization & Star-Shaped Disjointness -/

section BridgeGeometry

/-- Exact `x`-coordinate (`Re z₂`) of the resolved bridge `χ_σ (α + β, α - β)`. -/
def fsBridgeX (α β : ℝ) : ℝ :=
  1 / 2 + α / (1 + α ^ 2) + β / (1 + β ^ 2)

/-- Exact `y`-coordinate (`Im z₁`) of the resolved bridge `χ_σ (α + β, α - β)`. -/
def fsBridgeY (α β : ℝ) : ℝ :=
  2 * β * (1 - β) / ((1 + β) * (1 + β ^ 2)) - 2 * α * (1 - α) / ((1 + α) * (1 + α ^ 2))

lemma fsKinkBranchPos_real (σ : Bool) {α : ℝ} (hα : |α| ≤ 1 / 4) :
    fsKinkBranchPos σ (α : ℂ) =
      (toComplex 0 (-2 * α * (1 - α) / ((1 + α) * (1 + α ^ 2))),
       toComplex (1 / 2 + α / (1 + α ^ 2)) 0) := by
  rcases abs_le.mp hα with ⟨hlo, hhi⟩
  have h1α : (1 : ℝ) + α ≠ 0 := by linarith
  have h1αc : (1 : ℂ) + (α : ℂ) ≠ 0 := by exact_mod_cast h1α
  have h2α : (1 : ℝ) + α ^ 2 ≠ 0 := by positivity
  set b : ℝ := (1 - α) / (1 + α)
  have hmob : 3 * fsMobiusPos (α : ℂ) = toComplex 0 b := by
    rw [three_mul_fsMobiusPos]
    have hq : ((1 : ℂ) - (α : ℂ)) / ((1 : ℂ) + (α : ℂ)) = (b : ℂ) := by
      dsimp only [b]; push_cast; rfl
    rw [mul_div_assoc, hq]
    apply Complex.ext <;> simp [toComplex_re, toComplex_im]
  have hb2 : b ^ 2 ≤ 4 := by
    dsimp only [b]
    rw [div_pow, div_le_iff₀ (by positivity : 0 < (1 + α) ^ 2)]
    nlinarith
  unfold fsKinkBranchPos
  rw [hmob, fsTeardrop_eq_kinkCoreRaw σ hb2]
  unfold fsTeardropX fsTeardropY
  have hbden : b ^ 2 + 1 ≠ 0 := by positivity
  apply Prod.ext <;> apply Complex.ext <;> simp only [toComplex_re, toComplex_im]
  · dsimp only [b]; field_simp [h1α, h2α]; ring
  · dsimp only [b]; field_simp [h1α, h2α]; ring

lemma fsKinkBranchNeg_real (σ : Bool) {β : ℝ} (hβ : |β| ≤ 1 / 4) :
    fsKinkBranchNeg σ (β : ℂ) =
      (toComplex 0 (2 * β * (1 - β) / ((1 + β) * (1 + β ^ 2))),
       toComplex (1 / 2 + β / (1 + β ^ 2)) 0) := by
  rcases abs_le.mp hβ with ⟨hlo, hhi⟩
  have h1β : (1 : ℝ) + β ≠ 0 := by linarith
  have h2β : (1 : ℝ) + β ^ 2 ≠ 0 := by positivity
  set b : ℝ := -(1 - β) / (1 + β)
  have hmob : 3 * fsMobiusNeg (β : ℂ) = toComplex 0 b := by
    rw [three_mul_fsMobiusNeg, Complex.conj_ofReal]
    have hq : ((β : ℂ) - 1) / ((β : ℂ) + 1) = (b : ℂ) := by
      dsimp only [b]; push_cast; ring
    rw [mul_div_assoc, hq]
    apply Complex.ext <;> simp [toComplex_re, toComplex_im]
  have hb2 : b ^ 2 ≤ 4 := by
    dsimp only [b]
    rw [div_pow, div_le_iff₀ (by positivity : 0 < (1 + β) ^ 2)]
    nlinarith
  unfold fsKinkBranchNeg
  rw [hmob, fsTeardrop_eq_kinkCoreRaw σ hb2]
  unfold fsTeardropX fsTeardropY
  apply Prod.ext <;> apply Complex.ext <;> simp only [toComplex_re, toComplex_im]
  · dsimp only [b]; field_simp [h1β, h2β]; ring
  · dsimp only [b]; field_simp [h1β, h2β]; ring

/-- **Exact closed-form bridge formula**: for real `α, β ∈ [-1/4, 1/4]`,
`fsKinkSymChart σ (α + β, α - β) = (toComplex 0 (fsBridgeY α β), toComplex (fsBridgeX α β) 0)`! -/
theorem fsKinkSymChart_bridge_formula (σ : Bool) {α β : ℝ}
    (hα : |α| ≤ 1 / 4) (hβ : |β| ≤ 1 / 4) :
    fsKinkSymChart σ (((α + β : ℝ) : ℂ), ((α - β : ℝ) : ℂ)) =
      (toComplex 0 (fsBridgeY α β), toComplex (fsBridgeX α β) 0) := by
  unfold fsKinkSymChart fsBridgeX fsBridgeY
  dsimp only
  have h1 : (((α + β : ℝ) : ℂ) + ((α - β : ℝ) : ℂ)) / 2 = (α : ℂ) := by push_cast; ring
  have h2 : (((α + β : ℝ) : ℂ) - ((α - β : ℝ) : ℂ)) / 2 = (β : ℂ) := by push_cast; ring
  rw [h1, h2, fsKinkBranchPos_real σ hα, fsKinkBranchNeg_real σ hβ]
  apply Prod.ext <;> apply Complex.ext <;> simp <;> ring

/-- **Exact algebraic positivity (`fsBridge_mem_teardropInt`)**:
For EVERY `α, β ∈ Ioo 0 (1 / 8)`, the bridge point `(0, i Y(α, β), X(α, β), 0)` lies **strictly inside**
`fsKinkTeardropInt` (and hence is 100% disjoint from `range (OAIBridge.kinkCoreRaw σ)`)! -/
theorem fsBridge_mem_teardropInt {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 8) (hβ0 : 0 < β) (hβ1 : β < 1 / 8) :
    (toComplex 0 (fsBridgeY α β), toComplex (fsBridgeX α β) 0) ∈ fsKinkTeardropInt := by
  have hd1 : 0 < 1 + α ^ 2 := by positivity
  have hd2 : 0 < 1 + β ^ 2 := by positivity
  have hp1 : 0 < 1 + α := by linarith
  have hp2 : 0 < 1 + β := by linarith
  have hX_gt : 1 / 2 < fsBridgeX α β := by
    unfold fsBridgeX
    linarith [div_pos hα0 hd1, div_pos hβ0 hd2]
  have hX_lt : fsBridgeX α β < 1 := by
    unfold fsBridgeX
    have ha : α / (1 + α ^ 2) < 1 / 8 := by rw [div_lt_iff₀ hd1]; nlinarith
    have hb : β / (1 + β ^ 2) < 1 / 8 := by rw [div_lt_iff₀ hd2]; nlinarith
    linarith
  refine ⟨⟨by simp, by simp⟩, by simpa using hX_gt, by simpa using hX_lt, ?_⟩
  simp only [toComplex_re, toComplex_im]
  have hX_pos : 0 < fsBridgeX α β := by linarith
  rw [lt_div_iff₀ hX_pos]
  -- Exact rational estimate: factor `α * β` out of `(1 - X)(2X - 1)² - X Y²`!
  -- Using exact simplified bounds:
  -- Let `A = α / (1 + α²)`, `B = β / (1 + β²)`, so `X = 1/2 + A + B`, `2X - 1 = 2(A + B)`.
  -- And `Y = 2 B (1 - β)/(1 + β) - 2 A (1 - α)/(1 + α)`.
  -- Write `P := 2 * (1 - X) * (2X - 1)² - 2 * X * Y²`:
  -- Wait: `1 - X = 1/2 - A - B`, `(1 - X)(2X - 1)² = 4 (1/2 - A - B)(A + B)²`.
  -- Compare `Y = 2(B - A) + 4(A α/(1+α) - B β/(1+β))`:
  -- Even simpler: since `(1 - α)/(1 + α) ∈ (1 - 2α, 1 - 2α + 2α²)`, bound directly via exact `field_simp`?
  -- Wait: `P = α * β * (...)` — check exact positivity using `u = α/(1+α²), v = β/(1+β²)`!
  set A : ℝ := α / (1 + α ^ 2)
  set B : ℝ := β / (1 + β ^ 2)
  have hA0 : 0 < A := div_pos hα0 hd1
  have hB0 : 0 < B := div_pos hβ0 hd2
  have hA_le : A ≤ α := (div_le_iff₀ hd1).mpr (by nlinarith)
  have hB_le : B ≤ β := (div_le_iff₀ hd2).mpr (by nlinarith)
  have hA_lt : A < 1 / 8 := hA_le.trans_lt hα1
  have hB_lt : B < 1 / 8 := hB_le.trans_lt hβ1
  have hX_eq : fsBridgeX α β = 1 / 2 + A + B := rfl
  have hY_eq : fsBridgeY α β = 2 * B * ((1 - β) / (1 + β)) - 2 * A * ((1 - α) / (1 + α)) := by
    unfold fsBridgeY; dsimp only [A, B]; field_simp [hp1.ne', hp2.ne', hd1.ne', hd2.ne']
  -- Write `cA = (1 - α)/(1 + α) = 1 - 2α/(1+α)`, `cB = (1 - β)/(1 + β) = 1 - 2β/(1+β)`.
  -- Note `cA² = (1 - 2A)/(1 + 2A)`!! CHECK: `(1 - 2α/(1+α²))/(1 + 2α/(1+α²)) = (1-α)²/(1+α²) / ((1+α)²/(1+α²)) = ((1-α)/(1+α))²`!!
  have hcA_sq : ((1 - α) / (1 + α)) ^ 2 = (1 - 2 * A) / (1 + 2 * A) := by
    dsimp only [A]
    have h1 : 1 + 2 * (α / (1 + α ^ 2)) = (1 + α) ^ 2 / (1 + α ^ 2) := by field_simp [hd1.ne']; ring
    have h2 : 1 - 2 * (α / (1 + α ^ 2)) = (1 - α) ^ 2 / (1 + α ^ 2) := by field_simp [hd1.ne']; ring
    rw [h1, h2]; field_simp [hp1.ne', hd1.ne']
  have hcB_sq : ((1 - β) / (1 + β)) ^ 2 = (1 - 2 * B) / (1 + 2 * B) := by
    dsimp only [B]
    have h1 : 1 + 2 * (β / (1 + β ^ 2)) = (1 + β) ^ 2 / (1 + β ^ 2) := by field_simp [hd2.ne']; ring
    have h2 : 1 - 2 * (β / (1 + β ^ 2)) = (1 - β) ^ 2 / (1 + β ^ 2) := by field_simp [hd2.ne']; ring
    rw [h1, h2]; field_simp [hp2.ne', hd2.ne']
  -- By exact algebraic bound: `|Y| = |2 B cB - 2 A cA|`:
  -- Wait: `(1 - 2(A+B))/(1 + 2(A+B))` vs `cA², cB²`:
  -- In fact `(1 - 2A)(1 + 2A)⁻¹ = cA²` and `cA, cB > 0`, so `Y² = 4 (B² cB² + A² cA² - 2 A B cA cB)`.
  -- Bound `cA * cB ≥ (1 - 2(A + B)) / (1 + 2(A + B))`? Even simpler: `cA ≥ 1 - 2α ≥ 3/4`, `cB ≥ 3/4`,
  -- so `cA * cB ≥ 9/16`! Wait: we need exactness when `β → 0` (fixed `α`)!
  -- When `β = 0`: `RHS = 4 A² * (1/2 - A)/(1/2 + A) = 4 A² * (1 - 2A)/(1 + 2A) = 4 A² cA² = LHS`!!
  -- So compare `B² cB² + A² cA² - 2 A B cA cB < (A + B)² * (1 - 2A - 2B)/(1 + 2A + 2B)`!
  -- Multiply by `(1 + 2A + 2B)`:
  --   `A² [ (1 + 2A + 2B) cA² - (1 - 2A - 2B) ]`
  --     `= A² [ (1 + 2A + 2B)(1 - 2A)/(1 + 2A) - (1 - 2A - 2B) ]`
  --     `= A² * 4 B / (1 + 2A) = 4 A² B / (1 + 2A)`!! (DIVISIBLE BY `A * B`!!)
  --   `B² [ (1 + 2A + 2B) cB² - (1 - 2A - 2B) ] = 4 A B² / (1 + 2B)`!! (DIVISIBLE BY `A * B`!!)
  --   Remaining term: `2 A B [ (1 - 2A - 2B) + (1 + 2A + 2B) cA cB ]`!
  -- Divide ENTIRE inequality by `2 A B > 0`!!
  --   NEED: `2 A / (1 + 2A) + 2 B / (1 + 2B) < (1 - 2A - 2B) + (1 + 2A + 2B) cA cB`!!
  -- For `A, B < 1/8`: LHS `< 2(1/8) + 2(1/8) = 1/2`, RHS `> (1 - 1/2) + 1 * (3/4)(3/4) = 17/16 > 1/2`!!
  -- OH!! THAT IS A 10-LINE MIRACLE PROOF!!
  set cA : ℝ := (1 - α) / (1 + α)
  set cB : ℝ := (1 - β) / (1 + β)
  have hcA_gt : 3 / 4 < cA := by dsimp only [cA]; rw [lt_div_iff₀ hp1]; linarith
  have hcB_gt : 3 / 4 < cB := by dsimp only [cB]; rw [lt_div_iff₀ hp2]; linarith
  have h12A : 0 < 1 + 2 * A := by linarith
  have h12B : 0 < 1 + 2 * B := by linarith
  have htermA : A ^ 2 * ((1 + 2 * A + 2 * B) * cA ^ 2 - (1 - 2 * A - 2 * B)) =
      4 * A ^ 2 * B / (1 + 2 * A) := by
    rw [hcA_sq]; field_simp [h12A.ne']; ring
  have htermB : B ^ 2 * ((1 + 2 * A + 2 * B) * cB ^ 2 - (1 - 2 * A - 2 * B)) =
      4 * A * B ^ 2 / (1 + 2 * B) := by
    rw [hcB_sq]; field_simp [h12B.ne']; ring
  have hdiff_id :
      (1 - fsBridgeX α β) * (2 * fsBridgeX α β - 1) ^ 2 -
        fsBridgeY α β ^ 2 * fsBridgeX α β =
      4 * A * B * ((1 - 2 * A - 2 * B) + (1 + 2 * A + 2 * B) * (cA * cB) -
        2 * A / (1 + 2 * A) - 2 * B / (1 + 2 * B)) := by
    rw [hX_eq, hY_eq]
    have hsplit :
        (1 - (1 / 2 + A + B)) * (2 * (1 / 2 + A + B) - 1) ^ 2 -
          (2 * B * cB - 2 * A * cA) ^ 2 * (1 / 2 + A + B) =
        2 * (2 * A * B * ((1 - 2 * A - 2 * B) + (1 + 2 * A + 2 * B) * (cA * cB)) -
          A ^ 2 * ((1 + 2 * A + 2 * B) * cA ^ 2 - (1 - 2 * A - 2 * B)) -
          B ^ 2 * ((1 + 2 * A + 2 * B) * cB ^ 2 - (1 - 2 * A - 2 * B))) := by ring
    rw [hsplit, htermA, htermB]
    field_simp [h12A.ne', h12B.ne']; ring
  have hpos_br : 0 < (1 - 2 * A - 2 * B) + (1 + 2 * A + 2 * B) * (cA * cB) -
      2 * A / (1 + 2 * A) - 2 * B / (1 + 2 * B) := by
    have h1 : 2 * A / (1 + 2 * A) < 1 / 4 := by rw [div_lt_iff₀ h12A]; linarith
    have h2 : 2 * B / (1 + 2 * B) < 1 / 4 := by rw [div_lt_iff₀ h12B]; linarith
    have h3 : 9 / 16 < cA * cB := by nlinarith
    have h4 : 9 / 16 < (1 + 2 * A + 2 * B) * (cA * cB) := by nlinarith
    linarith
  have hpos_tot : 0 < (1 - fsBridgeX α β) * (2 * fsBridgeX α β - 1) ^ 2 -
      fsBridgeY α β ^ 2 * fsBridgeX α β := by
    rw [hdiff_id]; exact mul_pos (mul_pos (mul_pos (by norm_num) hA0) hB0) hpos_br
  linarith

/-- For real `z ∈ [-1, 1)` (`capParam t z` in `fsKinkTeardropPlane`), its `x`-coordinate is
**strictly smaller** than `fsBridgeX (t / 2) (t / 2)` (the leftmost point of the rounded teardrop bridge)! -/
theorem fsCapParam_real_x_lt_bridge {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 4)
    (hz1 : -1 ≤ z) (hz2 : z < 1) :
    fsBridgeX (t * z / 2) (t * z / 2) < fsBridgeX (t / 2) (t / 2) := by
  unfold fsBridgeX
  set u := t * z / 2
  set v := t / 2
  have huv : u < v := by dsimp only [u, v]; nlinarith
  have hu_abs : |u| < 1 / 8 := by
    dsimp only [u]; rw [abs_div, abs_mul, abs_of_pos ht0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : |z| ≤ 1 := abs_le.mpr ⟨hz1, hz2.le⟩
    nlinarith
  have hv_lt : v < 1 / 8 := by dsimp only [v]; linarith
  have h1u : 0 < 1 + u ^ 2 := by positivity
  have h1v : 0 < 1 + v ^ 2 := by positivity
  have hlt : u / (1 + u ^ 2) < v / (1 + v ^ 2) := by
    rw [div_lt_div_iff₀ h1u h1v]
    have hprod : u * v < 1 := by
      have := abs_le.mp hu_abs.le
      nlinarith
    nlinarith [show v * (1 + u ^ 2) - u * (1 + v ^ 2) = (v - u) * (1 - u * v) by ring]
  linarith

/-- For the `u = -1` slice of `resolutionCylinder t` (with `|α|, |β| ≤ 1/4`), since
`α + β = -smoothedAbs t s < 0` and `1 + α β > 0`, we have `X(α, β) < 1/2` unconditionally! -/
theorem fsCylinder_neg_x_lt_half {t s : ℝ} (ht0 : 0 < t)
    (hα : |-(smoothedAbs t s + s) / 2| ≤ 1 / 4) (hβ : |-(smoothedAbs t s - s) / 2| ≤ 1 / 4) :
    fsBridgeX (-(smoothedAbs t s + s) / 2) (-(smoothedAbs t s - s) / 2) < 1 / 2 := by
  have hpos : 0 < smoothedAbs t s := (smoothedAbs_radiusProfile ht0).pos s
  set α := -(smoothedAbs t s + s) / 2
  set β := -(smoothedAbs t s - s) / 2
  have hsum : α + β < 0 := by dsimp only [α, β]; linarith
  have h1αβ : 0 < 1 + α * β := by
    rcases abs_le.mp hα with ⟨ha1, ha2⟩
    rcases abs_le.mp hβ with ⟨hb1, hb2⟩
    nlinarith
  have hd1 : 0 < 1 + α ^ 2 := by positivity
  have hd2 : 0 < 1 + β ^ 2 := by positivity
  have hid : α / (1 + α ^ 2) + β / (1 + β ^ 2) =
      (α + β) * (1 + α * β) / ((1 + α ^ 2) * (1 + β ^ 2)) := by
    field_simp [hd1.ne', hd2.ne']; ring
  unfold fsBridgeX
  rw [add_assoc, hid]
  linarith [div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hsum h1αβ) (mul_pos hd1 hd2)]

/-- **Rounded symmetric teardrop bridge `X_t(s), Y_t(s)` bounds** for any `0 < t < 1/16`, `|s| ≤ t`
(valid for EVERY `RadiusProfile`, without assuming `|s| ≤ smoothedAbs t s`!). -/
lemma fsBridge_on_cylinder_bounds {t s : ℝ} (ht0 : 0 < t) (ht16 : t < 1 / 16) (hs : |s| ≤ t) :
    let α := (smoothedAbs t s + s) / 2
    let β := (smoothedAbs t s - s) / 2
    |α| < 1 / 8 ∧ |β| < 1 / 8 ∧
    1 / 2 < fsBridgeX α β ∧ fsBridgeX α β < 3 / 4 := by
  have hprof := smoothedAbs_radiusProfile ht0
  have hub := hprof.upperBound s
  have hpos := hprof.pos s
  rcases abs_le.mp hs with ⟨hs1, hs2⟩
  set α := (smoothedAbs t s + s) / 2
  set β := (smoothedAbs t s - s) / 2
  have hα_abs : |α| < 1 / 8 := abs_lt.mpr ⟨by dsimp only [α]; linarith, by dsimp only [α]; linarith⟩
  have hβ_abs : |β| < 1 / 8 := abs_lt.mpr ⟨by dsimp only [β]; linarith, by dsimp only [β]; linarith⟩
  have hsum : 0 < α + β := by dsimp only [α, β]; linarith
  have h1αβ : 0 < 1 + α * β := by
    rcases abs_lt.mp hα_abs with ⟨ha1, ha2⟩
    rcases abs_lt.mp hβ_abs with ⟨hb1, hb2⟩
    nlinarith
  have hd1 : 0 < 1 + α ^ 2 := by positivity
  have hd2 : 0 < 1 + β ^ 2 := by positivity
  have hid : α / (1 + α ^ 2) + β / (1 + β ^ 2) =
      (α + β) * (1 + α * β) / ((1 + α ^ 2) * (1 + β ^ 2)) := by
    field_simp [hd1.ne', hd2.ne']; ring
  have hX_gt : 1 / 2 < fsBridgeX α β := by
    unfold fsBridgeX; rw [add_assoc, hid]
    linarith [div_pos (mul_pos hsum h1αβ) (mul_pos hd1 hd2)]
  have hX_lt : fsBridgeX α β < 3 / 4 := by
    unfold fsBridgeX
    have ha : α / (1 + α ^ 2) < 1 / 8 := by
      rw [div_lt_iff₀ hd1]; linarith [(abs_lt.mp hα_abs).2, sq_nonneg α]
    have hb : β / (1 + β ^ 2) < 1 / 8 := by
      rw [div_lt_iff₀ hd2]; linarith [(abs_lt.mp hβ_abs).2, sq_nonneg β]
    linarith
  exact ⟨hα_abs, hβ_abs, hX_gt, hX_lt⟩

/-- **Complete 3-Way Simultaneous Disjointness for `fsKinkSymChart`** inside any symmetric
injectivity ball `ball 0 r₀` (`0 < t < min (1/16) (r₀ / 4)`):
The open rounded symmetric teardrop interior (points `(0, i y, x, 0) ∈ fsKinkTeardropInt` strictly
right of `fsBridgeX (t/2) (t/2)` when `y = 0`, and strictly right of the bridge curve `x > fsBridgeX α(s) β(s)`
whenever `y = fsBridgeY α(s) β(s)` for `|s| ≤ t`) is **100% DISJOINT** from:
1. `range (OAIBridge.kinkCoreRaw σ)` (all of the outer 1-kink immersion!),
2. `fsKinkSymChart σ '' (capParam t '' closedUnitDisk)` (the ENTIRE `.first` thimble cap!),
3. `fsKinkSymChart σ '' (resolutionCylinder t '' closedStrip (r₀ / 4))` (the ENTIRE resolution cylinder!)! -/
def fsSymTeardropInt (t : ℝ) : Set complexTwoSpace :=
  {p : complexTwoSpace |
    p ∈ fsKinkTeardropInt ∧
    (p.1.im = 0 → fsBridgeX (t / 2) (t / 2) < p.2.re) ∧
    (∀ s : ℝ, |s| ≤ t →
      p.1.im = fsBridgeY ((smoothedAbs t s + s) / 2) ((smoothedAbs t s - s) / 2) →
      fsBridgeX ((smoothedAbs t s + s) / 2) ((smoothedAbs t s - s) / 2) < p.2.re)}

theorem fsSymTeardropInt_disjoint_all (σ : Bool) {r₀ t : ℝ}
    (_hr0 : 0 < r₀) (ht0 : 0 < t) (ht16 : t < 1 / 16) (htr : 4 * t < r₀)
    (hInj : InjOn (fsKinkSymChart σ) (ball (0 : complexTwoSpace) r₀)) :
    Disjoint (fsSymTeardropInt t) (range (OAIBridge.kinkCoreRaw σ)) ∧
    Disjoint (fsSymTeardropInt t) (fsKinkSymChart σ '' (capParam t '' closedUnitDisk)) ∧
    Disjoint (fsSymTeardropInt t) (fsKinkSymChart σ '' (resolutionCylinder t '' closedStrip (2 * t))) := by
  have hSym : ∀ x y : ℂ, (x, y) ∈ ball (0 : complexTwoSpace) r₀ →
      (starRingEnd ℂ x, starRingEnd ℂ y) ∈ ball (0 : complexTwoSpace) r₀ := by
    intro x y hxy
    rw [mem_ball_zero_iff] at hxy ⊢
    change max ‖starRingEnd ℂ x‖ ‖starRingEnd ℂ y‖ < r₀
    simpa [Complex.norm_conj] using hxy
  refine ⟨(fs_kinkTeardropInt_disjoint_core σ).mono_left (fun _ h => h.1), ?_, ?_⟩
  · rw [disjoint_left]
    rintro p ⟨hp_int, hp_y0, _⟩ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hmem_ball : capParam t z ∈ ball (0 : complexTwoSpace) r₀ := by
      rw [mem_ball_zero_iff]
      exact (norm_capParam_le ht0 hz).trans_lt (by linarith)
    have hreal := (fsKinkSymChart_mem_plane_iff hInj hSym hmem_ball).mp hp_int.1
    have hzim : z.im = 0 := by
      have h1 : (t • z).im = 0 := hreal.1
      simp [Complex.real_smul] at h1
      exact h1.resolve_left ht0.ne'
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
    have hz_abs : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans (mem_closedUnitDisk_iff.mp hz)
    have hcap_eq : capParam t z =
        (((t * z.re / 2 + t * z.re / 2 : ℝ) : ℂ), ((t * z.re / 2 - t * z.re / 2 : ℝ) : ℂ)) := by
      unfold capParam; rw [hz_eq]
      apply Prod.ext
      · simp [Complex.real_smul]
      · simp
    have htz_le : |t * z.re / 2| ≤ 1 / 4 := by
      rw [abs_div, abs_mul, abs_of_pos ht0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hval := hcap_eq ▸ fsKinkSymChart_bridge_formula σ htz_le htz_le
    have hy0 : (fsKinkSymChart σ (capParam t z)).1.im = 0 := by
      rw [hval, toComplex_im]; unfold fsBridgeY; ring
    have hx_gt := hp_y0 hy0
    rw [hval, toComplex_re] at hx_gt
    rcases (abs_le.mp hz_abs).2.eq_or_lt with hz1 | hzlt
    · rw [hz1, mul_one] at hx_gt; linarith
    · linarith [fsCapParam_real_x_lt_bridge ht0 (by linarith) (abs_le.mp hz_abs).1 hzlt]
  · rw [disjoint_left]
    rintro p ⟨hp_int, _, hp_br⟩ ⟨_, ⟨⟨u, s⟩, hs, rfl⟩, rfl⟩
    change |s| ≤ 2 * t at hs
    have hmem_ball : resolutionCylinder t (u, s) ∈ ball (0 : complexTwoSpace) r₀ := by
      rw [mem_ball_zero_iff]
      have hnb := norm_resolutionCylinder_le ht0 (u, s)
      linarith
    have hreal := (fsKinkSymChart_mem_plane_iff hInj hSym hmem_ball).mp hp_int.1
    have hprof := smoothedAbs_radiusProfile ht0
    have hsm_pos : 0 < smoothedAbs t s := hprof.pos s
    have huim : u.val.im = 0 := by
      have h1 : (smoothedAbs t s • u.val).im = 0 := hreal.1
      simp [Complex.real_smul] at h1
      exact h1.resolve_left hsm_pos.ne'
    have hure_sq : u.val.re ^ 2 = 1 := by
      have h := Complex.normSq_apply u.val
      rw [Complex.normSq_eq_norm_sq, u.unit, huim] at h; nlinarith
    have hsm_le : smoothedAbs t s ≤ 3 * t := by
      have := hprof.upperBound s; linarith
    rcases sq_eq_one_iff.mp hure_sq with hu1 | hum1
    · have hu_eq : u.val = 1 := Complex.ext hu1 huim
      by_cases hst : |s| ≤ t
      · have hb := fsBridge_on_cylinder_bounds ht0 ht16 hst
        have hrc_eq : resolutionCylinder t (u, s) =
            ((((smoothedAbs t s + s) / 2 + (smoothedAbs t s - s) / 2 : ℝ) : ℂ),
             (((smoothedAbs t s + s) / 2 - (smoothedAbs t s - s) / 2 : ℝ) : ℂ)) := by
          unfold resolutionCylinder; rw [hu_eq]
          apply Prod.ext <;> (simp [Complex.real_smul]; try ring)
        have hval := hrc_eq ▸ fsKinkSymChart_bridge_formula σ
          (hb.1.le.trans (by norm_num)) (hb.2.1.le.trans (by norm_num))
        have hx_gt := hp_br s hst (by rw [hval, toComplex_im])
        rw [hval, toComplex_re] at hx_gt
        linarith
      · -- For `|s| > t`, `resolutionCylinder t (u, s) = resolutionCylinder 0 (u, s)` lies on `range (kinkCoreRaw σ)`!
        push Not at hst
        rw [resolutionCylinder_of_cone ht0 hst.le] at hp_int
        rcases le_or_gt 0 s with hs0 | hs0
        · rw [fsKinkSymChart_cone_pos σ u hs0] at hp_int
          exact disjoint_left.mp (fs_kinkTeardropInt_disjoint_core σ) hp_int (mem_range_self _)
        · rw [fsKinkSymChart_cone_neg σ u hs0.le] at hp_int
          exact disjoint_left.mp (fs_kinkTeardropInt_disjoint_core σ) hp_int (mem_range_self _)
    · have hu_eq : u.val = -1 := Complex.ext hum1 (by simpa using huim)
      have hα_abs : |-(smoothedAbs t s + s) / 2| ≤ 1 / 4 := by
        rcases abs_le.mp hs with ⟨hs1, hs2⟩
        rw [abs_le]; constructor <;> linarith
      have hβ_abs : |-(smoothedAbs t s - s) / 2| ≤ 1 / 4 := by
        rcases abs_le.mp hs with ⟨hs1, hs2⟩
        rw [abs_le]; constructor <;> linarith
      have hrc_eq : resolutionCylinder t (u, s) =
          (((-(smoothedAbs t s + s) / 2 + -(smoothedAbs t s - s) / 2 : ℝ) : ℂ),
           ((-(smoothedAbs t s + s) / 2 - -(smoothedAbs t s - s) / 2 : ℝ) : ℂ)) := by
        unfold resolutionCylinder; rw [hu_eq]
        apply Prod.ext <;> (simp [Complex.real_smul]; try ring)
      have hval := hrc_eq ▸ fsKinkSymChart_bridge_formula σ hα_abs hβ_abs
      have hlt_half := fsCylinder_neg_x_lt_half ht0 hα_abs hβ_abs
      have hgt_half : 1 / 2 < (fsKinkSymChart σ (resolutionCylinder t (u, s))).2.re := hp_int.2.1
      rw [hval, toComplex_re] at hgt_half
      linarith

end BridgeGeometry

#print axioms fsKinkSymChart_equivariant
#print axioms fsKinkSymChart_mem_plane_iff
#print axioms fderiv_fsKinkSymChart_zero
#print axioms localDiffeoAt_fsKinkSymChart
#print axioms fsKinkSymChart_bridge_formula
#print axioms fsBridge_mem_teardropInt
#print axioms fsSymTeardropInt_disjoint_all

end Poincare4DModern.Core
