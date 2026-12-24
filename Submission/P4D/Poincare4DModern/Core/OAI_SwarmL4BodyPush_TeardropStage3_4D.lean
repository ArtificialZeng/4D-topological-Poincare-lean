import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4BodyPush_StarDisk4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Single-Index Body-Push Engine — Module 4: Unconditional Multi-Kink `TowerStage .partiallyCapped` with Embedded Framed `.second` Teardrop Outlet Disks (`OAI_SwarmL4BodyPush_TeardropStage3_4D`)

Unconditionally constructs, for **every** `k : ℕ`, **every** sign vector `σ : Fin k → Bool`, and
**every** open neighborhood `U ⊆ ℂ × ℂ` of `OAIBridge.multiKinkCore σ '' ball 0 1`, an OAI
`stage : TowerStage .partiallyCapped` **equipped with explicit, embedded, `0`-framed `.second`
teardrop outlet disks** `D_o : stage.Outlet → ambientSelfMap` (`l4BodyPush_exists_multiKink_towerStage_with_outletDisks`):

- `SameBoundaryGerm stage.surface.attachingBoundary.chart id`,
- `stage.interiorSupport ⊆ U`,
- `stage.surface.sites.sites.ncard = k`,
- `∀ i, DiffeoOn (D_o i) (zeroSlice closedUnitDisk)`,
- `∀ i, SameBoundaryGerm (D_o i) (stage.outletCircle i).chart`,
- `∀ i, D_o i '' zeroSlice (ball 0 1) ⊆ ball 0 (1 / 2) ×ˢ ball 0 (1 / 8)`,
- `∀ i, D_o i '' zeroSlice closedUnitDisk ⊆ ball 0 (1 / 2) ×ˢ ball 0 (1 / 8)`,
- `∀ i, Disjoint (D_o i '' zeroSlice (ball 0 1)) stage.support`,
- `Pairwise fun i₁ i₂ => Disjoint (D_o i₁ '' zeroSlice (ball 0 1)) (D_o i₂ '' zeroSlice (ball 0 1))`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Plane Embeddings, Flip Equivariance & Exact Normal/Teardrop Derivatives -/

section TeardropHelpers

/-- Real-linear embedding of `(x, y) ∈ ℂ` into the flat teardrop plane `fsKinkTeardropPlane = {Re z₁ = 0 ∧ Im z₂ = 0}`:
`(x, y) ↦ (i y, x)`. -/
def l4tdPlaneEmb (z : ℂ) : complexTwoSpace :=
  (toComplex 0 z.im, toComplex z.re 0)

/-- Projection `complexTwoSpace → ℂ` inverse to `l4tdPlaneEmb` on `fsKinkTeardropPlane`:
`(z₁, z₂) ↦ (z₂.re, z₁.im)`. -/
def l4tdPlaneProj (p : complexTwoSpace) : ℂ :=
  toComplex p.2.re p.1.im

/-- Optional conjugation flip on `ℂ × ℂ` matching `flipped : Bool` of `l4BodyPush_symSlitCompactification`. -/
def l4tdConjFlip (flipped : Bool) (p : complexTwoSpace) : complexTwoSpace :=
  if flipped then (starRingEnd ℂ p.1, starRingEnd ℂ p.2) else p

/-- Sign factor `ε_flip = if flipped then -1 else 1`. -/
def l4tdFlipSign (flipped : Bool) : ℝ :=
  if flipped then -1 else 1

/-- Sign factor `s_σ = if σ then 1 else -1`. -/
def l4tdKinkSign (σ : Bool) : ℝ :=
  if σ then 1 else -1

/-- Flip-adapted symmetric 1-kink resolution chart `χ_raw = fsKinkSymChart σ ∘ l4tdConjFlip flipped`. -/
def l4tdRawChart (flipped σ : Bool) (p : complexTwoSpace) : complexTwoSpace :=
  fsKinkSymChart σ (l4tdConjFlip flipped p)

@[simp] lemma l4tdPlaneProj_emb (z : ℂ) : l4tdPlaneProj (l4tdPlaneEmb z) = z := by
  apply Complex.ext <;> simp [l4tdPlaneProj, l4tdPlaneEmb]

private lemma l4td_circleParam_eq_one_iff {t : ℝ} :
    circleParam t = 1 ↔ ∃ m : ℤ, t = m := by
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    rw [circleParam_val] at hv
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (by simpa [mul_comm, mul_left_comm, mul_assoc] using hv)
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      mul_zero, zero_mul, sub_zero, add_zero, mul_one, one_mul, Complex.re_ofNat, Complex.im_ofNat] at him
    exact mul_left_cancel₀ hpi (by linarith)
  · rintro ⟨m, rfl⟩; exact circleParam_int m

lemma l4tdPlaneEmb_proj {p : complexTwoSpace} (hp : p ∈ fsKinkTeardropPlane) :
    l4tdPlaneEmb (l4tdPlaneProj p) = p := by
  apply Prod.ext <;> apply Complex.ext <;> simp [l4tdPlaneEmb, l4tdPlaneProj, hp.1, hp.2]

lemma l4tdPlaneEmb_mem (z : ℂ) : l4tdPlaneEmb z ∈ fsKinkTeardropPlane :=
  ⟨by simp [l4tdPlaneEmb], by simp [l4tdPlaneEmb]⟩

lemma l4tdPlaneEmb_add (z w : ℂ) :
    l4tdPlaneEmb (z + w) = l4tdPlaneEmb z + l4tdPlaneEmb w := by
  apply Prod.ext <;> apply Complex.ext <;> simp [l4tdPlaneEmb]

lemma l4tdPlaneEmb_smul (c : ℝ) (z : ℂ) :
    l4tdPlaneEmb (c • z) = c • l4tdPlaneEmb z := by
  apply Prod.ext <;> apply Complex.ext <;> simp [l4tdPlaneEmb, Complex.real_smul]

lemma contDiff_l4tdPlaneEmb : ContDiff ℝ ∞ l4tdPlaneEmb :=
  (Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk Complex.imCLM.contDiff)).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp (Complex.reCLM.contDiff.prodMk contDiff_const))

lemma contDiff_l4tdPlaneProj : ContDiff ℝ ∞ l4tdPlaneProj :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((Complex.reCLM.contDiff.comp contDiff_snd).prodMk (Complex.imCLM.contDiff.comp contDiff_fst))

lemma l4tdConjFlip_invol (flipped : Bool) (p : complexTwoSpace) :
    l4tdConjFlip flipped (l4tdConjFlip flipped p) = p := by
  cases flipped <;> simp [l4tdConjFlip]

lemma l4tdConjFlip_norm (flipped : Bool) (p : complexTwoSpace) :
    ‖l4tdConjFlip flipped p‖ = ‖p‖ := by
  cases flipped
  · rfl
  · change max ‖starRingEnd ℂ p.1‖ ‖starRingEnd ℂ p.2‖ = max ‖p.1‖ ‖p.2‖
    simp

lemma l4tdConjFlip_real (flipped : Bool) (x y : ℝ) :
    l4tdConjFlip flipped ((x : ℂ), (y : ℂ)) = ((x : ℂ), (y : ℂ)) := by
  cases flipped <;> simp [l4tdConjFlip]

def l4tdConjFlipCLE (flipped : Bool) : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
  if flipped then Complex.conjCLE.prodCongr Complex.conjCLE
  else ContinuousLinearEquiv.refl ℝ complexTwoSpace

lemma l4tdConjFlipCLE_apply (flipped : Bool) (p : complexTwoSpace) :
    l4tdConjFlipCLE flipped p = l4tdConjFlip flipped p := by
  cases flipped <;> rfl

lemma localDiffeoAt_l4tdRawChart (flipped σ : Bool) :
    LocalDiffeoAt (l4tdRawChart flipped σ) 0 := by
  have h1 : LocalDiffeoAt (l4tdConjFlipCLE flipped) 0 := LocalDiffeoAt.lin _ 0
  have h0 : l4tdConjFlipCLE flipped 0 = 0 := map_zero _
  refine (h1.join (h0.symm ▸ localDiffeoAt_fsKinkSymChart σ)).congrNear
    (Eventually.of_forall fun p => by simp [l4tdRawChart, l4tdConjFlipCLE_apply])

lemma l4tdRawChart_zero (flipped σ : Bool) :
    l4tdRawChart flipped σ 0 = (0, (1 / 2 : ℂ)) := by
  unfold l4tdRawChart
  have h0 : l4tdConjFlip flipped 0 = 0 := by cases flipped <;> simp [l4tdConjFlip]
  rw [h0, fsKinkSymChart_zero]

lemma l4tdRawChart_mem_plane_iff {flipped σ : Bool} {r₀ : ℝ}
    (hInj : InjOn (l4tdRawChart flipped σ) (ball (0 : complexTwoSpace) r₀))
    {x y : ℂ} (hxy : (x, y) ∈ ball (0 : complexTwoSpace) r₀) :
    l4tdRawChart flipped σ (x, y) ∈ fsKinkTeardropPlane ↔ x.im = 0 ∧ y.im = 0 := by
  have hInj_fs : InjOn (fsKinkSymChart σ) (ball (0 : complexTwoSpace) r₀) := by
    intro a ha b hb hab
    have ha' : l4tdConjFlip flipped a ∈ ball (0 : complexTwoSpace) r₀ := by
      rwa [mem_ball_zero_iff, l4tdConjFlip_norm, ← mem_ball_zero_iff]
    have hb' : l4tdConjFlip flipped b ∈ ball (0 : complexTwoSpace) r₀ := by
      rwa [mem_ball_zero_iff, l4tdConjFlip_norm, ← mem_ball_zero_iff]
    have heq := hInj ha' hb' (by simp only [l4tdRawChart, l4tdConjFlip_invol]; exact hab)
    simpa [l4tdConjFlip_invol] using congrArg (l4tdConjFlip flipped) heq
  have hSym : ∀ a b : ℂ, (a, b) ∈ ball (0 : complexTwoSpace) r₀ →
      (starRingEnd ℂ a, starRingEnd ℂ b) ∈ ball (0 : complexTwoSpace) r₀ := fun a b h => by
    rw [mem_ball_zero_iff] at h ⊢
    change max ‖starRingEnd ℂ a‖ ‖starRingEnd ℂ b‖ < r₀
    simpa [Complex.norm_conj] using h
  have hxy' : l4tdConjFlip flipped (x, y) ∈ ball (0 : complexTwoSpace) r₀ := by
    rwa [mem_ball_zero_iff, l4tdConjFlip_norm, ← mem_ball_zero_iff]
  unfold l4tdRawChart
  cases flipped
  · exact fsKinkSymChart_mem_plane_iff hInj_fs hSym hxy
  · simpa [l4tdConjFlip, Complex.conj_im, neg_eq_zero] using
      fsKinkSymChart_mem_plane_iff hInj_fs hSym hxy'

lemma l4tdRawChart_bridge (flipped σ : Bool) {α β : ℝ}
    (hα : |α| ≤ 1 / 4) (hβ : |β| ≤ 1 / 4) :
    l4tdRawChart flipped σ (((α + β : ℝ) : ℂ), ((α - β : ℝ) : ℂ)) =
      l4tdPlaneEmb (toComplex (fsBridgeX α β) (fsBridgeY α β)) := by
  unfold l4tdRawChart
  rw [l4tdConjFlip_real, fsKinkSymChart_bridge_formula σ hα hβ]
  simp [l4tdPlaneEmb]

/-- Exact Möbius-real-to-imaginary branch derivative at real `α` (`|α| ≤ 1/4`):
`d/dη|_{η=0} fsKinkBranchPos σ (α + i η) = (2 / (1+α)², i s_σ (1 - α²) / ((1+α)² (1+α²)))`. -/
lemma l4td_hasDerivAt_branchPos_im (σ : Bool) {α : ℝ} (hα : |α| ≤ 1 / 4) :
    HasDerivAt (fun η : ℝ => fsKinkBranchPos σ (toComplex α η))
      (toComplex (2 / (1 + α) ^ 2) 0,
       toComplex 0 (l4tdKinkSign σ * (1 - α ^ 2) / ((1 + α) ^ 2 * (1 + α ^ 2)))) 0 := by
  rcases abs_le.mp hα with ⟨hlo, hhi⟩
  have h1α : (1 : ℝ) + α ≠ 0 := by linarith
  have h1αc : (1 : ℂ) + (α : ℂ) ≠ 0 := by exact_mod_cast h1α
  set b : ℝ := (1 - α) / (1 + α)
  have hb2 : b ^ 2 < 4 := by
    dsimp only [b]; rw [div_pow, div_lt_iff₀ (by positivity : 0 < (1 + α) ^ 2)]; nlinarith
  have hm_deriv : HasDerivAt (fun η : ℝ => 3 * fsMobiusPos (toComplex α η))
      ((2 / (1 + α) ^ 2 : ℝ) : ℂ) 0 := by
    have hfun : (fun η : ℝ => 3 * fsMobiusPos (toComplex α η)) =
        fun η => Complex.I * (1 - toComplex α η) / (1 + toComplex α η) :=
      funext fun η => three_mul_fsMobiusPos _
    rw [hfun]
    have htc : HasDerivAt (fun η : ℝ => toComplex α η) Complex.I 0 := by
      have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) α).prodMk (hasDerivAt_id 0))
      refine h.congr_deriv ?_
      apply Complex.ext <;> simp
    have htc0 : toComplex α 0 = (α : ℂ) := by apply Complex.ext <;> simp
    have hnum : HasDerivAt (fun η : ℝ => Complex.I * (1 - toComplex α η))
        (Complex.I * (-Complex.I)) 0 :=
      (htc.neg.const_add 1 |>.congr_of_eventuallyEq (Eventually.of_forall fun η => by
        change 1 - toComplex α η = 1 + -(toComplex α η); ring)).const_mul Complex.I
    have hden : HasDerivAt (fun η : ℝ => 1 + toComplex α η) Complex.I 0 := htc.const_add 1
    refine (hnum.div hden (by rw [htc0]; exact h1αc)).congr_deriv ?_
    rw [htc0]
    have hc : Complex.I * (-Complex.I) * (1 + (α : ℂ)) - Complex.I * (1 - (α : ℂ)) * Complex.I = 2 := by
      linear_combination -2 * Complex.I_sq
    have hd : ((1 : ℂ) + (α : ℂ)) ^ 2 = (((1 + α) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, hd]; push_cast; rfl
  have hm0 : 3 * fsMobiusPos (toComplex α 0) = toComplex 0 b := by
    rw [three_mul_fsMobiusPos, show toComplex α 0 = (α : ℂ) by apply Complex.ext <;> simp]
    have hq : ((1 : ℂ) - (α : ℂ)) / ((1 : ℂ) + (α : ℂ)) = (b : ℂ) := by dsimp only [b]; push_cast; rfl
    rw [mul_div_assoc, hq]; apply Complex.ext <;> simp
  have hcore_fd : HasFDerivAt (OAIBridge.kinkCoreRaw σ)
      (fderiv ℝ (OAIBridge.kinkCoreRaw σ) (toComplex 0 b)) (toComplex 0 b) :=
    ((contDiffAt_kinkCoreRaw_unit σ (by simpa using hb2)).differentiableAt (by simp)).hasFDerivAt
  have hcore_1 : fderiv ℝ (OAIBridge.kinkCoreRaw σ) (toComplex 0 b) (1 : ℂ) =
      ((1 : ℂ), toComplex 0 (l4tdKinkSign σ * b / (b ^ 2 + 1))) := by
    have hline : HasDerivAt (fun a : ℝ => toComplex a b) (1 : ℂ) 0 := by
      have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 b))
      refine h.congr_deriv (by apply Complex.ext <;> simp)
    have hc := hcore_fd.comp_hasDerivAt 0 hline
    exact hc.unique (fs_kinkCoreRaw_a_deriv_on_teardrop σ hb2)
  have hcomp := (hm0 ▸ hcore_fd).comp_hasDerivAt 0 hm_deriv
  refine hcomp.congr_deriv ?_
  set c : ℝ := 2 / (1 + α) ^ 2
  rw [hm0, show (c : ℂ) = c • (1 : ℂ) by simp [Complex.real_smul], map_smul, hcore_1]
  have hd2 : (1 : ℝ) + α ^ 2 ≠ 0 := by positivity
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, toComplex_re, toComplex_im,
      mul_one, mul_zero, zero_mul, sub_zero, add_zero]
  dsimp only [c, b]; field_simp [h1α, hd2]; ring

/-- Exact negative-branch imaginary derivative at real `β` (`|β| ≤ 1/4`):
`d/dη|_{η=0} fsKinkBranchNeg σ (β + i η) = (2 / (1+β)², -i s_σ (1 - β²) / ((1+β)² (1+β²)))`. -/
lemma l4td_hasDerivAt_branchNeg_im (σ : Bool) {β : ℝ} (hβ : |β| ≤ 1 / 4) :
    HasDerivAt (fun η : ℝ => fsKinkBranchNeg σ (toComplex β η))
      (toComplex (2 / (1 + β) ^ 2) 0,
       toComplex 0 (-(l4tdKinkSign σ * (1 - β ^ 2) / ((1 + β) ^ 2 * (1 + β ^ 2))))) 0 := by
  rcases abs_le.mp hβ with ⟨hlo, hhi⟩
  have h1β : (1 : ℝ) + β ≠ 0 := by linarith
  have h1βc : (β : ℂ) + (1 : ℂ) ≠ 0 := by exact_mod_cast (by linarith : β + 1 ≠ 0)
  set b : ℝ := -(1 - β) / (1 + β)
  have hb2 : b ^ 2 < 4 := by
    dsimp only [b]; rw [div_pow, div_lt_iff₀ (by positivity : 0 < (1 + β) ^ 2)]; nlinarith
  have hm_deriv : HasDerivAt (fun η : ℝ => 3 * fsMobiusNeg (toComplex β η))
      ((2 / (1 + β) ^ 2 : ℝ) : ℂ) 0 := by
    have hfun : (fun η : ℝ => 3 * fsMobiusNeg (toComplex β η)) =
        fun η => Complex.I * (toComplex β (-η) - 1) / (toComplex β (-η) + 1) :=
      funext fun η => by
        rw [three_mul_fsMobiusNeg, show starRingEnd ℂ (toComplex β η) = toComplex β (-η) by
          apply Complex.ext <;> simp]
    rw [hfun]
    have htc : HasDerivAt (fun η : ℝ => toComplex β (-η)) (-Complex.I) 0 := by
      have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) β).prodMk (hasDerivAt_id 0).neg)
      refine h.congr_deriv (by apply Complex.ext <;> simp)
    have htc0 : toComplex β (-0) = (β : ℂ) := by apply Complex.ext <;> simp
    have hnum : HasDerivAt (fun η : ℝ => Complex.I * (toComplex β (-η) - 1))
        (Complex.I * (-Complex.I)) 0 := (htc.sub_const 1).const_mul Complex.I
    have hden : HasDerivAt (fun η : ℝ => toComplex β (-η) + 1) (-Complex.I) 0 := htc.add_const 1
    refine (hnum.div hden (by rw [htc0]; exact h1βc)).congr_deriv ?_
    rw [htc0]
    have hc : Complex.I * (-Complex.I) * ((β : ℂ) + 1) - Complex.I * ((β : ℂ) - 1) * (-Complex.I) = 2 := by
      linear_combination -2 * Complex.I_sq
    rw [hc]
    have hd : ((β : ℂ) + 1) ^ 2 = (((1 + β) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hd]; push_cast; rfl
  have hm0 : 3 * fsMobiusNeg (toComplex β 0) = toComplex 0 b := by
    rw [three_mul_fsMobiusNeg, show starRingEnd ℂ (toComplex β 0) = (β : ℂ) by apply Complex.ext <;> simp]
    have hq : ((β : ℂ) - 1) / ((β : ℂ) + 1) = (b : ℂ) := by dsimp only [b]; push_cast; ring
    rw [mul_div_assoc, hq]; apply Complex.ext <;> simp
  have hcore_fd : HasFDerivAt (OAIBridge.kinkCoreRaw σ)
      (fderiv ℝ (OAIBridge.kinkCoreRaw σ) (toComplex 0 b)) (toComplex 0 b) :=
    ((contDiffAt_kinkCoreRaw_unit σ (by simpa using hb2)).differentiableAt (by simp)).hasFDerivAt
  have hcore_1 : fderiv ℝ (OAIBridge.kinkCoreRaw σ) (toComplex 0 b) (1 : ℂ) =
      ((1 : ℂ), toComplex 0 (l4tdKinkSign σ * b / (b ^ 2 + 1))) := by
    have hline : HasDerivAt (fun a : ℝ => toComplex a b) (1 : ℂ) 0 := by
      have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 b))
      refine h.congr_deriv (by apply Complex.ext <;> simp)
    have hc := hcore_fd.comp_hasDerivAt 0 hline
    exact hc.unique (fs_kinkCoreRaw_a_deriv_on_teardrop σ hb2)
  have hcomp := (hm0 ▸ hcore_fd).comp_hasDerivAt 0 hm_deriv
  refine hcomp.congr_deriv ?_
  set c : ℝ := 2 / (1 + β) ^ 2
  rw [hm0, show (c : ℂ) = c • (1 : ℂ) by simp [Complex.real_smul], map_smul, hcore_1]
  have hd2 : (1 : ℝ) + β ^ 2 ≠ 0 := by positivity
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, toComplex_re, toComplex_im,
      mul_one, mul_zero, zero_mul, sub_zero, add_zero]
  dsimp only [c, b]; field_simp [h1β, hd2]; ring

/-- Block-diagonal 4×4 `LocalDiffeoAt` criterion on `complexTwoSpace` splitting along
`fsKinkTeardropPlane ⊕ fsKinkNormalPlane`: given `f : (ℝ × ℝ) × ℂ → complexTwoSpace` smooth near `p`
whose `(s, a)` partials lie in `fsKinkTeardropPlane` with nonzero 2×2 determinant and whose `(θ, b)`
partials lie in `fsKinkNormalPlane` with nonzero 2×2 determinant, `LocalDiffeoAt f p`! -/
private lemma l4td_localDiffeoAt_block2x2
    {f : (ℝ × ℝ) × ℂ → complexTwoSpace} {p : (ℝ × ℝ) × ℂ}
    (hsm : OAI.GeometricTopology.SmoothEmbedding.SmoothNear f p)
    {vs va vθ vb : complexTwoSpace}
    (hvs : HasDerivAt (fun t => f ((p.1.1, t), p.2)) vs p.1.2)
    (hva : HasDerivAt (fun t => f (p.1, toComplex t p.2.im)) va p.2.re)
    (hvθ : HasDerivAt (fun t => f ((t, p.1.2), p.2)) vθ p.1.1)
    (hvb : HasDerivAt (fun t => f (p.1, toComplex p.2.re t)) vb p.2.im)
    (hvs_td : vs ∈ fsKinkTeardropPlane) (hva_td : va ∈ fsKinkTeardropPlane)
    (hvθ_nm : vθ ∈ fsKinkNormalPlane) (hvb_nm : vb ∈ fsKinkNormalPlane)
    (hdet_td : vs.2.re * va.1.im - vs.1.im * va.2.re ≠ 0)
    (hdet_nm : vθ.1.re * vb.2.im - vθ.2.im * vb.1.re ≠ 0) :
    LocalDiffeoAt f p := by
  have hfd : HasFDerivAt f (fderiv ℝ f p) p :=
    (hsm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have he_θ : fderiv ℝ f p ((1, 0), 0) = vθ := by
    have h := hfd.comp_hasDerivAt p.1.1
      (((hasDerivAt_id p.1.1).prodMk (hasDerivAt_const _ p.1.2)).prodMk (hasDerivAt_const _ p.2))
    exact h.unique hvθ
  have he_s : fderiv ℝ f p ((0, 1), 0) = vs := by
    have h := hfd.comp_hasDerivAt p.1.2
      (((hasDerivAt_const _ p.1.1).prodMk (hasDerivAt_id p.1.2)).prodMk (hasDerivAt_const _ p.2))
    exact h.unique hvs
  have he_a : fderiv ℝ f p ((0, 0), 1) = va := by
    have htc : HasDerivAt (fun t => toComplex t p.2.im) 1 p.2.re := by
      refine (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt p.2.re
        ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).congr_deriv (by apply Complex.ext <;> simp)
    have h := hfd.comp_hasDerivAt p.2.re ((hasDerivAt_const _ p.1).prodMk htc)
    exact h.unique hva
  have he_b : fderiv ℝ f p ((0, 0), Complex.I) = vb := by
    have htc : HasDerivAt (fun t => toComplex p.2.re t) Complex.I p.2.im := by
      refine (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt p.2.im
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).congr_deriv (by apply Complex.ext <;> simp)
    have h := hfd.comp_hasDerivAt p.2.im ((hasDerivAt_const _ p.1).prodMk htc)
    exact h.unique hvb
  have happly : ∀ v : (ℝ × ℝ) × ℂ, fderiv ℝ f p v =
      v.1.1 • vθ + v.1.2 • vs + v.2.re • va + v.2.im • vb := fun v => by
    have hdec : v = v.1.1 • ((1, 0), (0 : ℂ)) + v.1.2 • ((0, 1), (0 : ℂ)) +
        v.2.re • ((0, 0), (1 : ℂ)) + v.2.im • ((0, 0), Complex.I) := by
      apply Prod.ext
      · apply Prod.ext <;> simp
      · apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hdec]
    simp only [map_add, map_smul, he_θ, he_s, he_a, he_b]
  let Δ_td := vs.2.re * va.1.im - vs.1.im * va.2.re
  let Δ_nm := vθ.1.re * vb.2.im - vθ.2.im * vb.1.re
  let invF : complexTwoSpace → (ℝ × ℝ) × ℂ := fun q =>
    (((vb.2.im * q.1.re - vb.1.re * q.2.im) / Δ_nm,
      (va.1.im * q.2.re - va.2.re * q.1.im) / Δ_td),
     toComplex ((-vs.1.im * q.2.re + vs.2.re * q.1.im) / Δ_td)
               ((-vθ.2.im * q.1.re + vθ.1.re * q.2.im) / Δ_nm))
  let e : ((ℝ × ℝ) × ℂ) ≃L[ℝ] complexTwoSpace :=
    { toLinearEquiv :=
        { toFun := fderiv ℝ f p
          map_add' := map_add _
          map_smul' := map_smul _
          invFun := invF
          left_inv := fun v => by
            dsimp only [invF, Δ_td, Δ_nm]
            rw [happly v]
            apply Prod.ext
            · apply Prod.ext
              · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                  Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                  Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
                  hvs_td.1, hvs_td.2, hva_td.1, hva_td.2, hvθ_nm.1, hvθ_nm.2, hvb_nm.1, hvb_nm.2]
                calc _ = (vθ.1.re * vb.2.im - vθ.2.im * vb.1.re) /
                           (vθ.1.re * vb.2.im - vθ.2.im * vb.1.re) * v.1.1 := by ring
                  _ = v.1.1 := by rw [div_self hdet_nm, one_mul]
              · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                  Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                  Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
                  hvs_td.1, hvs_td.2, hva_td.1, hva_td.2, hvθ_nm.1, hvθ_nm.2, hvb_nm.1, hvb_nm.2]
                calc _ = (vs.2.re * va.1.im - vs.1.im * va.2.re) /
                           (vs.2.re * va.1.im - vs.1.im * va.2.re) * v.1.2 := by ring
                  _ = v.1.2 := by rw [div_self hdet_td, one_mul]
            · apply Complex.ext
              · simp only [toComplex_re, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                  Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                  Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
                  hvs_td.1, hvs_td.2, hva_td.1, hva_td.2, hvθ_nm.1, hvθ_nm.2, hvb_nm.1, hvb_nm.2]
                calc _ = (vs.2.re * va.1.im - vs.1.im * va.2.re) /
                           (vs.2.re * va.1.im - vs.1.im * va.2.re) * v.2.re := by ring
                  _ = v.2.re := by rw [div_self hdet_td, one_mul]
              · simp only [toComplex_im, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                  Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                  Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
                  hvs_td.1, hvs_td.2, hva_td.1, hva_td.2, hvθ_nm.1, hvθ_nm.2, hvb_nm.1, hvb_nm.2]
                calc _ = (vθ.1.re * vb.2.im - vθ.2.im * vb.1.re) /
                           (vθ.1.re * vb.2.im - vθ.2.im * vb.1.re) * v.2.im := by ring
                  _ = v.2.im := by rw [div_self hdet_nm, one_mul]
          right_inv := fun q => by
            rw [happly (invF q)]
            dsimp only [invF, Δ_td, Δ_nm]
            apply Prod.ext <;> apply Complex.ext <;>
              simp only [toComplex_re, toComplex_im, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
                hvs_td.1, hvs_td.2, hva_td.1, hva_td.2, hvθ_nm.1, hvθ_nm.2, hvb_nm.1, hvb_nm.2]
            · calc _ = (vθ.1.re * vb.2.im - vθ.2.im * vb.1.re) /
                         (vθ.1.re * vb.2.im - vθ.2.im * vb.1.re) * q.1.re := by ring
                _ = q.1.re := by rw [div_self hdet_nm, one_mul]
            · calc _ = (vs.2.re * va.1.im - vs.1.im * va.2.re) /
                         (vs.2.re * va.1.im - vs.1.im * va.2.re) * q.1.im := by ring
                _ = q.1.im := by rw [div_self hdet_td, one_mul]
            · calc _ = (vs.2.re * va.1.im - vs.1.im * va.2.re) /
                         (vs.2.re * va.1.im - vs.1.im * va.2.re) * q.2.re := by ring
                _ = q.2.re := by rw [div_self hdet_td, one_mul]
            · calc _ = (vθ.1.re * vb.2.im - vθ.2.im * vb.1.re) /
                         (vθ.1.re * vb.2.im - vθ.2.im * vb.1.re) * q.2.im := by ring
                _ = q.2.im := by rw [div_self hdet_nm, one_mul] }
      continuous_toFun := (fderiv ℝ f p).continuous
      continuous_invFun := by
        dsimp only [invF]
        have h1re : Continuous fun q : complexTwoSpace => q.1.re := Complex.continuous_re.comp continuous_fst
        have h1im : Continuous fun q : complexTwoSpace => q.1.im := Complex.continuous_im.comp continuous_fst
        have h2re : Continuous fun q : complexTwoSpace => q.2.re := Complex.continuous_re.comp continuous_snd
        have h2im : Continuous fun q : complexTwoSpace => q.2.im := Complex.continuous_im.comp continuous_snd
        refine (((((continuous_const.mul h1re).sub (continuous_const.mul h2im)).div_const _).prodMk
          (((continuous_const.mul h2re).sub (continuous_const.mul h1im)).div_const _)).prodMk
          (Complex.equivRealProdCLM.symm.continuous.comp
            ((((continuous_const.mul h2re).add (continuous_const.mul h1im)).div_const _).prodMk
              (((continuous_const.mul h1re).add (continuous_const.mul h2im)).div_const _)))) }
  exact LocalDiffeoAt.of_local_inverse ⟨hsm, e, hfd⟩

/-- Exact derivatives of `φ(u) = u/(1+u²)` and `ψ(u) = 2u(1-u)/((1+u)(1+u²))`. -/
private lemma l4td_hasDerivAt_phi (u : ℝ) :
    HasDerivAt (fun x : ℝ => x / (1 + x ^ 2)) ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) u := by
  have hd : 1 + u ^ 2 ≠ 0 := by positivity
  have hden : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u :=
    ((hasDerivAt_pow 2 u).const_add 1).congr_deriv (by ring)
  refine ((hasDerivAt_id u).div hden hd).congr_deriv ?_
  dsimp only [id_eq]; field_simp [hd]; ring

private lemma l4td_hasDerivAt_psi {u : ℝ} (hu : 1 + u ≠ 0) :
    HasDerivAt (fun x : ℝ => 2 * x * (1 - x) / ((1 + x) * (1 + x ^ 2)))
      (2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) / ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2)) u := by
  have hd2 : 1 + u ^ 2 ≠ 0 := by positivity
  have hd : (1 + u) * (1 + u ^ 2) ≠ 0 := mul_ne_zero hu hd2
  have hnum : HasDerivAt (fun x : ℝ => 2 * x * (1 - x)) (2 - 4 * u) u := by
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u :=
      ((hasDerivAt_id u).const_mul 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u :=
      ((hasDerivAt_id u).neg.const_add 1).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by dsimp only [id_eq]; change 1 - x = 1 + -x; ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ => (1 + x) * (1 + x ^ 2)) (1 + 2 * u + 3 * u ^ 2) u := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u :=
      ((hasDerivAt_pow 2 u).const_add 1).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  refine (hnum.div hden hd).congr_deriv ?_
  field_simp [hu, hd2]; ring

/-- Lower bounds `φ'(u) ≥ 1/2` and `ψ'(u) ≥ 1/2` on `[0, 1/8]`. -/
private lemma l4td_phi'_psi'_ge_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 8) :
    (1 / 2 : ℝ) ≤ (1 - u ^ 2) / (1 + u ^ 2) ^ 2 ∧
    (1 / 2 : ℝ) ≤ 2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) / ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2) := by
  have hd1 : (0 : ℝ) < (1 + u ^ 2) ^ 2 := by positivity
  have hd2 : (0 : ℝ) < (1 + u) ^ 2 * (1 + u ^ 2) ^ 2 := by positivity
  have hu2 : u ^ 2 ≤ 1 / 64 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 / 512 := by nlinarith
  have hu4 : u ^ 4 ≤ 1 / 4096 := by nlinarith
  constructor
  · rw [le_div_iff₀ hd1]; nlinarith [sq_nonneg (u ^ 2)]
  · rw [le_div_iff₀ hd2]
    have hden_le : (1 + u) ^ 2 * (1 + u ^ 2) ^ 2 ≤ 2 := by nlinarith
    nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]

end TeardropHelpers

/-! ## Section 2 — Single-Kink Smooth Rounded Teardrop Disk & 3-Way Disjointness -/

section SingleKinkTeardrop

/-- Smooth even cutoff equal to `1` on `|x| ≤ t / 2` and `0` on `|x| ≥ 3 / 4 * t`. -/
private def l4tdCutoffRaw (t x : ℝ) : ℝ :=
  1 - Real.smoothTransition ((x ^ 2 - (t / 2) ^ 2) / ((3 / 4 * t) ^ 2 - (t / 2) ^ 2))

private lemma l4tdCutoffRaw_cd (t : ℝ) : ContDiff ℝ ∞ (l4tdCutoffRaw t) := by
  unfold l4tdCutoffRaw
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _))

private lemma l4tdCutoffRaw_eq_one {t x : ℝ} (ht : 0 < t) (hx : |x| ≤ t / 2) :
    l4tdCutoffRaw t x = 1 := by
  unfold l4tdCutoffRaw
  have hden : 0 < (3 / 4 * t) ^ 2 - (t / 2) ^ 2 := by nlinarith
  have hnum : x ^ 2 - (t / 2) ^ 2 ≤ 0 := by
    rcases abs_le.mp hx with ⟨h1, h2⟩; nlinarith
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), sub_zero]

private lemma l4tdCutoffRaw_eq_zero {t x : ℝ} (ht : 0 < t) (hx : 3 / 4 * t ≤ |x|) :
    l4tdCutoffRaw t x = 0 := by
  unfold l4tdCutoffRaw
  have hden : 0 < (3 / 4 * t) ^ 2 - (t / 2) ^ 2 := by nlinarith
  have hnum : (3 / 4 * t) ^ 2 ≤ x ^ 2 := by
    have := sq_abs x; nlinarith [abs_nonneg x]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith)), sub_self]

private lemma l4tdCutoffRaw_bounds (t x : ℝ) :
    0 ≤ l4tdCutoffRaw t x ∧ l4tdCutoffRaw t x ≤ 1 := by
  unfold l4tdCutoffRaw
  exact ⟨by linarith [Real.smoothTransition.le_one ((x ^ 2 - (t / 2) ^ 2) / ((3 / 4 * t) ^ 2 - (t / 2) ^ 2))],
         by linarith [Real.smoothTransition.nonneg ((x ^ 2 - (t / 2) ^ 2) / ((3 / 4 * t) ^ 2 - (t / 2) ^ 2))]⟩

/-- Smooth circle cutoff `μ : unitCircle → ℝ` equal to `1` near `1` (`|s| ≤ t / 2`) and `0` on `|s| ≥ 3 / 4 * t`. -/
def l4tdCircleCutoff (t : ℝ) (v : unitCircle) : ℝ :=
  l4tdCutoffRaw t (argumentLift (-1 / 2) v)

lemma l4tdCircleCutoff_circleParam {t s : ℝ} (hs1 : -1 / 2 ≤ s) (hs2 : s < 1 / 2) :
    l4tdCircleCutoff t (circleParam s) = l4tdCutoffRaw t s := by
  unfold l4tdCircleCutoff
  rw [argumentLift_circleParam (show s ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) by constructor <;> linarith)]

lemma l4tdCircleCutoff_smoothAt {t : ℝ} (ht0 : 0 < t) (ht16 : t ≤ 1 / 16) (v : unitCircle) :
    SmoothAt (l4tdCircleCutoff t) v := by
  by_cases hv : v = circleParam (-1 / 2)
  · subst hv
    have hev : l4tdCircleCutoff t =ᶠ[𝓝 (circleParam (-1 / 2))] (fun _ => (0 : ℝ)) := by
      have hop : IsOpen {w : unitCircle | w ∉ circleParam '' Icc (-1 / 4 : ℝ) (1 / 4)} :=
        (isCompact_Icc.image (continuous_iff_continuousAt.mpr fun s => (smoothAt_circleParam s).continuousAt)).isClosed.isOpen_compl
      refine Filter.eventually_of_mem (hop.mem_nhds ?_) fun w hw => ?_
      · rintro ⟨s, hs, hse⟩
        have heq := (circleParam_eq_of_close (show |s - (-1 / 2)| < 1 by
          rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])).mp hse
        linarith [hs.1]
      · set s := argumentLift (-1 / 2) w
        have hs_mem : s ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := argumentLift_mem (-1 / 2) w
        have hnot : ¬ (|s| ≤ 1 / 4) := fun hab => by
          rcases abs_le.mp hab with ⟨h1, h2⟩
          exact hw ⟨s, ⟨by linarith, h2⟩, circleParam_argumentLift (-1 / 2) w⟩
        push Not at hnot
        exact l4tdCutoffRaw_eq_zero ht0 (by change 3 / 4 * t ≤ |s|; linarith)
    exact (SmoothAt.const (circleParam (-1 / 2)) (0 : ℝ)).congrOfEqOnNhd hev
  · exact (smoothAt_argumentLift hv).thenComp (SmoothAt.of_contDiff (l4tdCutoffRaw_cd t))

/-- Exact bridge curve formula `(X_t(s) - 3/4, Y_t(s))` on `|s| ≤ t`. -/
def l4tdNeckCurve (t s : ℝ) : ℂ :=
  let ρ := l4BodyPush_convexAbs t s
  toComplex (fsBridgeX ((ρ + s) / 2) ((ρ - s) / 2) - 3 / 4)
            (fsBridgeY ((ρ + s) / 2) ((ρ - s) / 2))

/-- Outer teardrop curve `(X(b(s)) - 3/4, Y(b(s)))` with `b(s) = (1 - r s)/(1 + r s)`. -/
def l4tdOuterCurve (r : ℝ → ℝ) (s : ℝ) : ℂ :=
  let b := (1 - r s) / (1 + r s)
  toComplex (fsTeardropX b - 3 / 4) (fsTeardropY b)

lemma l4tdNeckCurve_eq_outer_pos {r : ℝ → ℝ} {t s : ℝ} (ht0 : 0 < t)
    (hs : t ≤ s) (hrs : r s = s) :
    l4tdNeckCurve t s = l4tdOuterCurve r s := by
  have hs0 : 0 ≤ s := by linarith
  have hρ : l4BodyPush_convexAbs t s = s := by
    rw [l4BodyPush_convexAbs_agreesOutside ht0 (by rw [abs_of_nonneg hs0]; exact hs), abs_of_nonneg hs0]
  have h1s : 1 + s ≠ 0 := by linarith
  unfold l4tdNeckCurve l4tdOuterCurve
  dsimp only
  rw [hρ, hrs, show (s + s) / 2 = s by ring, show (s - s) / 2 = 0 by ring]
  rw [l4BodyPush_fsTeardropX_mobius h1s, l4BodyPush_fsTeardropY_mobius h1s]
  unfold fsBridgeX fsBridgeY
  apply Complex.ext <;> simp

lemma l4tdNeckCurve_eq_outer_neg {r : ℝ → ℝ} {t s : ℝ} (ht0 : 0 < t)
    (hs : s ≤ -t) (hrs : r (1 + s) = (-s)⁻¹) :
    l4tdNeckCurve t s = l4tdOuterCurve r (1 + s) := by
  have hs_pos : 0 < -s := by linarith
  have hρ : l4BodyPush_convexAbs t s = -s := by
    rw [l4BodyPush_convexAbs_agreesOutside ht0 (by rw [abs_of_neg (by linarith)]; linarith),
      abs_of_neg (by linarith)]
  have h1s : 1 + (-s) ≠ 0 := by linarith
  have h1sinv : 1 + (-s)⁻¹ ≠ 0 := by positivity
  have hmob : (1 - (-s)⁻¹) / (1 + (-s)⁻¹) = -((1 - (-s)) / (1 + (-s))) := by
    rw [← neg_div, div_eq_div_iff h1sinv h1s]
    have hinv : (-s)⁻¹ * (-s) = 1 := inv_mul_cancel₀ hs_pos.ne'
    linear_combination -2 * hinv
  unfold l4tdNeckCurve l4tdOuterCurve
  dsimp only
  rw [hρ, hrs, hmob, show (-s + s) / 2 = 0 by ring, show (-s - s) / 2 = -s by ring]
  have hx_even : ∀ b : ℝ, fsTeardropX (-b) = fsTeardropX b := fun b => by unfold fsTeardropX; ring
  have hy_odd : ∀ b : ℝ, fsTeardropY (-b) = -fsTeardropY b := fun b => by unfold fsTeardropY; ring
  rw [hx_even, hy_odd, l4BodyPush_fsTeardropX_mobius h1s, l4BodyPush_fsTeardropY_mobius h1s]
  unfold fsBridgeX fsBridgeY
  apply Complex.ext <;> simp

set_option maxHeartbeats 1200000 in
/-- **Complete Single-Kink Rounded Teardrop Disk & Inward Collar Theorem**:
For any `(r, flipped)` matching `l4BodyPush_symSlitCompactification`, any `σ : Bool`, and any
sufficiently small `0 < t ≤ 1/32` with `r = id` on `[0, 2*t]` and `r(x) = (1-x)⁻¹` on `[1 - 2*t, 1]`
and `l4tdRawChart flipped σ` injective on `ball 0 (4 * t)`, builds:
- centered rounded teardrop curve `γ_t : unitCircle → ℂ`,
- smooth two-sided collar `Φ_col : unitCircle × ℝ → ℂ` matching `l4tdRawChart flipped σ ∘ l4BodyPush_thickRes t`
  for `|argumentLift (-1/2) v| ≤ t / 2`,
- embedded flat teardrop disk `d₂_raw : ℂ → complexTwoSpace` (`l4tdPlaneEmb (3/4 + d_fin z)`) satisfying:
  1. `EmbeddingOn d₂_raw closedUnitDisk`,
  2. exact two-sided boundary germ `d₂_raw z = l4tdPlaneEmb (3/4 + Φ_col (radialDirection z, 1 - ‖z‖))`,
  3. 3-way disjointness of `d₂_raw '' ball 0 1` from `range (kinkCoreRaw σ)`,
     `l4tdRawChart flipped σ '' (l4BodyPush_resCyl t '' closedStrip (2 * t))`, and
     `l4tdRawChart flipped σ '' (l4BodyPush_capParam t '' closedUnitDisk)`,
  4. tight norm bounds: for all `z ∈ closedUnitDisk`, `‖(d₂_raw z).1‖ ≤ 1`, `‖(d₂_raw z).2‖ ≤ 1`,
     and `1 / 2 ≤ (d₂_raw z).2.re`! -/
theorem l4td_exists_raw_teardropDisk
    {r : ℝ → ℝ} (flipped σ : Bool) {t : ℝ}
    (ht0 : 0 < t) (ht32 : t ≤ 1 / 32)
    (hr_inc : ∀ s ∈ Ioo (0 : ℝ) 1, IncreasingAt r s ∧ 0 < r s)
    (hr_pos : ∀ s ∈ Ioc (0 : ℝ) (2 * t), r s = s)
    (hr_neg : ∀ s ∈ Ico (1 - 2 * t) (1 : ℝ), r s = (1 - s)⁻¹)
    {r₀ : ℝ} (htr : 4 * t < r₀)
    (hInj : InjOn (l4tdRawChart flipped σ) (ball (0 : complexTwoSpace) r₀)) :
    let γ_t : unitCircle → ℂ := fun v =>
      if |argumentLift (-1 / 2) v| < 3 / 2 * t then l4tdNeckCurve t (argumentLift (-1 / 2) v)
      else l4tdOuterCurve r (argumentLift 0 v)
    let Φ_col : unitCircle × ℝ → ℂ := fun p =>
      let s := argumentLift (-1 / 2) p.1
      let μ := l4tdCircleCutoff t p.1
      if |s| < t then
        μ • (l4tdPlaneProj (l4tdRawChart flipped σ
              (l4BodyPush_thickRes t ((1, s), toComplex (-p.2) 0))) - (3 / 4 : ℂ)) +
          (1 - μ) • ((1 - p.2) • γ_t p.1)
      else (1 - p.2) • γ_t p.1
    (∀ v, SmoothAt γ_t v) ∧
    (∀ s : ℝ, 0 < l4BodyPush_starVel γ_t s) ∧
    (∀ s : ℝ, |s| < 3 / 2 * t → γ_t (circleParam s) = l4tdNeckCurve t s) ∧
    (∀ s : ℝ, t ≤ s → s ≤ 1 - t → γ_t (circleParam s) = l4tdOuterCurve r s) ∧
    (∀ s : ℝ,
      0 < (-deriv (fun u => (γ_t (circleParam u)).im) s) *
            deriv (fun d => (Φ_col (circleParam s, d)).re) 0 +
          deriv (fun u => (γ_t (circleParam u)).re) s *
            deriv (fun d => (Φ_col (circleParam s, d)).im) 0) ∧
    ∃ d₂_raw : ℂ → complexTwoSpace,
      (∀ z, d₂_raw z ∈ fsKinkTeardropPlane) ∧
      EmbeddingOn d₂_raw closedUnitDisk ∧
      (∀ᶠ z in 𝓝ˢ unitCircleSet,
        d₂_raw z = l4tdPlaneEmb ((3 / 4 : ℂ) + Φ_col (radialDirection z, 1 - ‖z‖))) ∧
      Disjoint (d₂_raw '' ball (0 : ℂ) 1) (range (OAIBridge.kinkCoreRaw σ)) ∧
      Disjoint (d₂_raw '' ball (0 : ℂ) 1)
        (l4tdRawChart flipped σ '' (l4BodyPush_resCyl t '' closedStrip (2 * t))) ∧
      Disjoint (d₂_raw '' ball (0 : ℂ) 1)
        (l4tdRawChart flipped σ '' (l4BodyPush_capParam t '' closedUnitDisk)) ∧
      (∀ z ∈ closedUnitDisk,
        ‖(d₂_raw z).1‖ ≤ 1 ∧ ‖(d₂_raw z).2‖ ≤ 1 ∧ 1 / 2 < (d₂_raw z).2.re) := by
  intro γ_t Φ_col
  have ht16 : t ≤ 1 / 16 := by linarith
  -- Basic formula evaluations of `γ_t`:
  have hγ_neck : ∀ s : ℝ, |s| < 3 / 2 * t → γ_t (circleParam s) = l4tdNeckCurve t s := fun s hs => by
    have hsm : s ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := by
      rcases abs_lt.mp hs with ⟨h1, h2⟩; constructor <;> linarith
    dsimp only [γ_t]; rw [argumentLift_circleParam hsm, ite_eq_left hs]
  have hγ_outer : ∀ s : ℝ, t ≤ s → s ≤ 1 - t → γ_t (circleParam s) = l4tdOuterCurve r s := fun s hs1 hs2 => by
    have hs0 : s ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith, by linarith⟩
    dsimp only [γ_t]
    split_ifs with hlt
    · by_cases hhalf : s < 1 / 2
      · have hsm : s ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := ⟨by linarith, by linarith⟩
        rw [argumentLift_circleParam hsm] at hlt ⊢
        have hs2t : s ≤ 2 * t := by linarith [(abs_lt.mp hlt).2]
        exact l4tdNeckCurve_eq_outer_pos ht0 hs1 (hr_pos s ⟨by linarith, hs2t⟩)
      · push Not at hhalf
        have hsm : s - 1 ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := ⟨by linarith, by linarith⟩
        have hcp : circleParam s = circleParam (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by ring]
          rw [circleParam_add, circleParam_one, mul_one]
        rw [hcp, argumentLift_circleParam hsm] at hlt ⊢
        have hs12 : 1 - 2 * t ≤ s := by linarith [(abs_lt.mp hlt).1]
        have h1s : 1 + (s - 1) = s := by ring
        conv_rhs => rw [← h1s]
        exact l4tdNeckCurve_eq_outer_neg ht0 (by linarith) (by rw [h1s]; simpa [sub_sub_cancel] using hr_neg s ⟨hs12, by linarith⟩)
    · rw [argumentLift_circleParam hs0]
  -- Smoothness of `l4tdNeckCurve t` and `l4tdOuterCurve r`:
  have hneck_cd : ContDiff ℝ ∞ (l4tdNeckCurve t) := by
    have hρ : ContDiff ℝ ∞ (l4BodyPush_convexAbs t) := l4BodyPush_contDiff_convexAbs ht0
    have hα : ContDiff ℝ ∞ (fun s => (l4BodyPush_convexAbs t s + s) / 2) := (hρ.add contDiff_id).div_const 2
    have hβ : ContDiff ℝ ∞ (fun s => (l4BodyPush_convexAbs t s - s) / 2) := (hρ.sub contDiff_id).div_const 2
    have hα0 : ∀ s, 0 ≤ (l4BodyPush_convexAbs t s + s) / 2 := fun s => by
      linarith [(l4BodyPush_convexAbs_ge_abs ht0 s).1, neg_le_abs s]
    have hβ0 : ∀ s, 0 ≤ (l4BodyPush_convexAbs t s - s) / 2 := fun s => by
      linarith [(l4BodyPush_convexAbs_ge_abs ht0 s).1, le_abs_self s]
    have hφ : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (fun s => f s / (1 + f s ^ 2)) :=
      fun hf => hf.div (contDiff_const.add (hf.pow 2)) (fun s => by positivity)
    have hψ : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ s, 0 ≤ f s) →
        ContDiff ℝ ∞ (fun s => 2 * f s * (1 - f s) / ((1 + f s) * (1 + f s ^ 2))) :=
      fun hf hf0 => ((contDiff_const.mul hf).mul (contDiff_const.sub hf)).div
        ((contDiff_const.add hf).mul (contDiff_const.add (hf.pow 2))) (fun s => by
          have := hf0 s; positivity)
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((((contDiff_const.add (hφ hα)).add (hφ hβ)).sub contDiff_const).prodMk
        ((hψ hβ hβ0).sub (hψ hα hα0)))
  have houter_sm : ∀ s ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ (l4tdOuterCurve r) s := fun s hs => by
    have hr_cd : ContDiffAt ℝ ∞ r s := (hr_inc s hs).1.1.contDiffAt
    have hr_p : 0 < r s := (hr_inc s hs).2
    have hb_cd : ContDiffAt ℝ ∞ (fun u => (1 - r u) / (1 + r u)) s :=
      (contDiffAt_const.sub hr_cd).div (contDiffAt_const.add hr_cd) (by linarith)
    have hx : ContDiffAt ℝ ∞ (fun u => fsTeardropX ((1 - r u) / (1 + r u)) - 3 / 4) s :=
      (contDiffAt_const.div ((hb_cd.pow 2).add contDiffAt_const) (by positivity)).sub contDiffAt_const
    have hy : ContDiffAt ℝ ∞ (fun u => fsTeardropY ((1 - r u) / (1 + r u))) s :=
      (hb_cd.mul ((hb_cd.pow 2).sub contDiffAt_const)).div ((hb_cd.pow 2).add contDiffAt_const) (by positivity)
    exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp s (hx.prodMk hy)
  -- `SmoothAt γ_t v` everywhere:
  have hγ_sm : ∀ v : unitCircle, SmoothAt γ_t v := fun v => by
    by_cases h1 : |argumentLift (-1 / 2) v| < 5 / 4 * t
    · have hv_ne : v ≠ circleParam (-1 / 2) := fun he => by
        subst he
        rw [argumentLift_circleParam (show (-1 / 2 : ℝ) ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) by norm_num)] at h1
        rw [abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)] at h1; linarith
      have ha_sm := smoothAt_argumentLift hv_ne
      have hev : γ_t =ᶠ[𝓝 v] fun w => l4tdNeckCurve t (argumentLift (-1 / 2) w) :=
        (ha_sm.continuousAt.abs.eventually (eventually_lt_nhds (by linarith : |argumentLift (-1 / 2) v| < 3 / 2 * t))).mono
          fun w hw => by dsimp only [γ_t]; exact ite_eq_left hw
      exact (ha_sm.thenComp (SmoothAt.of_contDiff hneck_cd)).congrOfEqOnNhd hev
    · push Not at h1
      have hv_ne1 : v ≠ circleParam 0 := fun he => by
        subst he
        rw [argumentLift_circleParam (show (0 : ℝ) ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) by norm_num), abs_zero] at h1
        linarith
      have ha_sm := smoothAt_argumentLift hv_ne1
      set s := argumentLift 0 v
      have hs_oo : s ∈ Ioo (0 : ℝ) 1 := by
        have hm := argumentLift_mem (0 : ℝ) v
        exact ⟨lt_of_le_of_ne hm.1 (fun h0 => hv_ne1 (by
          rw [← circleParam_argumentLift 0 v]; exact congrArg circleParam h0.symm)),
          by linarith [hm.2]⟩
      have hs_mid : t < s ∧ s < 1 - t := by
        constructor
        · by_contra hle; push Not at hle
          have heq : argumentLift (-1 / 2) v = s := by
            rw [← circleParam_argumentLift 0 v]
            exact argumentLift_circleParam ⟨by linarith [hs_oo.1], by linarith⟩
          rw [heq, abs_of_pos hs_oo.1] at h1; linarith
        · by_contra hle; push Not at hle
          have heq : argumentLift (-1 / 2) v = s - 1 := by
            have hcp : v = circleParam (s - 1) := by
              rw [← circleParam_argumentLift 0 v]
              change circleParam s = circleParam (s - 1)
              conv_lhs => rw [show s = (s - 1) + 1 by ring]
              rw [circleParam_add, circleParam_one, mul_one]
            rw [hcp]
            exact argumentLift_circleParam ⟨by linarith, by linarith [hs_oo.2]⟩
          rw [heq, abs_of_neg (by linarith [hs_oo.2])] at h1; linarith
      have hev : γ_t =ᶠ[𝓝 v] fun w => l4tdOuterCurve r (argumentLift 0 w) := by
        filter_upwards [ha_sm.continuousAt.eventually (isOpen_Ioo.mem_nhds hs_mid)] with w hw
        conv_lhs => rw [← circleParam_argumentLift 0 w]
        exact hγ_outer _ hw.1.le hw.2.le
      have hou_sm : SmoothAt (l4tdOuterCurve r) s :=
        smoothAt_iff.mpr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs_oo) houter_sm)
      exact (ha_sm.thenComp hou_sm).congrOfEqOnNhd hev
  -- Exact neck derivative `HasDerivAt (l4tdNeckCurve t)`:
  have hneck_deriv : ∀ s : ℝ,
      let ρ := l4BodyPush_convexAbs t s
      let ρ' := l4BodyPush_slope t s
      let a := (ρ + s) / 2
      let b := (ρ - s) / 2
      let a' := (ρ' + 1) / 2
      let b' := (ρ' - 1) / 2
      let φ' : ℝ → ℝ := fun u => (1 - u ^ 2) / (1 + u ^ 2) ^ 2
      let ψ' : ℝ → ℝ := fun u => 2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) / ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2)
      HasDerivAt (fun u => (l4tdNeckCurve t u).re) (φ' a * a' + φ' b * b') s ∧
      HasDerivAt (fun u => (l4tdNeckCurve t u).im) (-ψ' a * a' + ψ' b * b') s := fun s => by
    intro ρ ρ' a b a' b' φ' ψ'
    have hρd : HasDerivAt (l4BodyPush_convexAbs t) ρ' s := l4BodyPush_hasDerivAt_convexAbs ht0 s
    have had : HasDerivAt (fun u => (l4BodyPush_convexAbs t u + u) / 2) a' s :=
      (hρd.add (hasDerivAt_id s)).div_const 2
    have hbd : HasDerivAt (fun u => (l4BodyPush_convexAbs t u - u) / 2) b' s :=
      (hρd.sub (hasDerivAt_id s)).div_const 2
    have ha0 : 0 ≤ a := by dsimp only [a, ρ]; linarith [(l4BodyPush_convexAbs_ge_abs ht0 s).1, neg_le_abs s]
    have hb0 : 0 ≤ b := by dsimp only [b, ρ]; linarith [(l4BodyPush_convexAbs_ge_abs ht0 s).1, le_abs_self s]
    constructor
    · have h1 := (l4td_hasDerivAt_phi a).comp s had
      have h2 := (l4td_hasDerivAt_phi b).comp s hbd
      have hsum := ((h1.const_add (1 / 2 : ℝ)).add h2).sub_const (3 / 4 : ℝ)
      exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [l4tdNeckCurve, fsBridgeX])
    · have h1 := (l4td_hasDerivAt_psi (by linarith : 1 + a ≠ 0)).comp s had
      have h2 := (l4td_hasDerivAt_psi (by linarith : 1 + b ≠ 0)).comp s hbd
      refine (h2.sub h1).congr_of_eventuallyEq
        (Eventually.of_forall fun u => by simp [l4tdNeckCurve, fsBridgeY])
        |>.congr_deriv (by ring)
  -- Star-shaped velocity `l4BodyPush_starVel γ_t s > 0` for ALL `s : ℝ`!
  have hγ_vel : ∀ s : ℝ, 0 < l4BodyPush_starVel γ_t s := by
    have hbase : ∀ s ∈ Ico (-1 / 2 : ℝ) (1 / 2), 0 < l4BodyPush_starVel γ_t s := fun s hs => by
      by_cases hn : |s| ≤ t
      · have hev : (fun u => γ_t (circleParam u)) =ᶠ[𝓝 s] l4tdNeckCurve t :=
          Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds
            (by linarith : |s| < 3 / 2 * t)) fun u hu => hγ_neck u hu
        have hre : deriv (fun u => (γ_t (circleParam u)).re) s = deriv (fun u => (l4tdNeckCurve t u).re) s :=
          Filter.EventuallyEq.deriv_eq (hev.mono fun u hu => congrArg Complex.re hu)
        have him : deriv (fun u => (γ_t (circleParam u)).im) s = deriv (fun u => (l4tdNeckCurve t u).im) s :=
          Filter.EventuallyEq.deriv_eq (hev.mono fun u hu => congrArg Complex.im hu)
        unfold l4BodyPush_starVel
        rw [hγ_neck s (by linarith), hre, him, (hneck_deriv s).1.deriv, (hneck_deriv s).2.deriv]
        have hpos := l4BodyPush_roundedNeck_starShaped_pos ht0 ht16 hn
        have hrew : (l4tdNeckCurve t s).re =
            1 / 2 + ((l4BodyPush_convexAbs t s + s) / 2) / (1 + ((l4BodyPush_convexAbs t s + s) / 2) ^ 2) +
              ((l4BodyPush_convexAbs t s - s) / 2) / (1 + ((l4BodyPush_convexAbs t s - s) / 2) ^ 2) - 3 / 4 := by
          simp [l4tdNeckCurve, fsBridgeX]
        have hrew2 : (l4tdNeckCurve t s).im =
            -(2 * ((l4BodyPush_convexAbs t s + s) / 2) * (1 - (l4BodyPush_convexAbs t s + s) / 2) /
                ((1 + (l4BodyPush_convexAbs t s + s) / 2) * (1 + ((l4BodyPush_convexAbs t s + s) / 2) ^ 2))) +
              2 * ((l4BodyPush_convexAbs t s - s) / 2) * (1 - (l4BodyPush_convexAbs t s - s) / 2) /
                ((1 + (l4BodyPush_convexAbs t s - s) / 2) * (1 + ((l4BodyPush_convexAbs t s - s) / 2) ^ 2)) := by
          simp [l4tdNeckCurve, fsBridgeY]; ring
        rw [hrew, hrew2]; linarith
      · push Not at hn
        -- Reduce to `s' ∈ Ioo t (1 - t)`:
        let s' := if 0 ≤ s then s else s + 1
        have hs'_eq : l4BodyPush_starVel γ_t s = l4BodyPush_starVel γ_t s' := by
          dsimp only [s']
          split_ifs
          · rfl
          · exact (l4BodyPush_starVel_periodic γ_t s).symm
        have hs'_oo : s' ∈ Ioo t (1 - t) := by
          dsimp only [s']; split_ifs with h0
          · rw [abs_of_nonneg h0] at hn; exact ⟨hn, by linarith [hs.2]⟩
          · push Not at h0; rw [abs_of_neg h0] at hn; exact ⟨by linarith [hs.1], by linarith⟩
        rw [hs'_eq]
        have hs'_01 : s' ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs'_oo.1], by linarith [hs'_oo.2]⟩
        have hev : (fun u => γ_t (circleParam u)) =ᶠ[𝓝 s'] l4tdOuterCurve r :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs'_oo) fun u hu =>
            hγ_outer u hu.1.le hu.2.le
        have hri := (hr_inc s' hs'_01).1
        have hrp := (hr_inc s' hs'_01).2
        have hrd : HasDerivAt r (deriv r s') s' := (hri.1.contDiffAt.differentiableAt (by simp)).hasDerivAt
        have hr'_pos : 0 < deriv r s' := by
          have h2 := hri.2
          rwa [differential_eq_fderiv] at h2
        set b := (1 - r s') / (1 + r s')
        have hb_d : HasDerivAt (fun u => (1 - r u) / (1 + r u)) (-2 * deriv r s' / (1 + r s') ^ 2) s' := by
          have h1 : HasDerivAt (fun u => 1 - r u) (-deriv r s') s' :=
            (hrd.neg.const_add 1).congr_of_eventuallyEq (Eventually.of_forall fun u => by
              change 1 - r u = 1 + -(r u); ring)
          have h2 : HasDerivAt (fun u => 1 + r u) (deriv r s') s' := hrd.const_add 1
          refine (h1.div h2 (by linarith)).congr_deriv ?_
          field_simp [show (1 : ℝ) + r s' ≠ 0 by linarith]; ring
        have hx_d : HasDerivAt (fun u => (l4tdOuterCurve r u).re)
            ((-2 * b / (b ^ 2 + 1) ^ 2) * (-2 * deriv r s' / (1 + r s') ^ 2)) s' := by
          have h1 := ((hasDerivAt_fsTeardropX b).sub_const (3 / 4 : ℝ)).comp s' hb_d
          exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [l4tdOuterCurve])
        have hy_d : HasDerivAt (fun u => (l4tdOuterCurve r u).im)
            (((b ^ 4 + 4 * b ^ 2 - 1) / (b ^ 2 + 1) ^ 2) * (-2 * deriv r s' / (1 + r s') ^ 2)) s' := by
          have h1 := (hasDerivAt_fsTeardropY b).comp s' hb_d
          exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [l4tdOuterCurve])
        unfold l4BodyPush_starVel
        rw [hγ_outer s' hs'_oo.1.le hs'_oo.2.le,
          Filter.EventuallyEq.deriv_eq (hev.mono fun _ h => congrArg Complex.re h),
          Filter.EventuallyEq.deriv_eq (hev.mono fun _ h => congrArg Complex.im h),
          hx_d.deriv, hy_d.deriv]
        have hfac : (l4tdOuterCurve r s').re *
              (((b ^ 4 + 4 * b ^ 2 - 1) / (b ^ 2 + 1) ^ 2) * (-2 * deriv r s' / (1 + r s') ^ 2)) -
            (l4tdOuterCurve r s').im *
              ((-2 * b / (b ^ 2 + 1) ^ 2) * (-2 * deriv r s' / (1 + r s') ^ 2)) =
            (-2 * deriv r s' / (1 + r s') ^ 2) *
              ((fsTeardropX b - 3 / 4) * ((b ^ 4 + 4 * b ^ 2 - 1) / (b ^ 2 + 1) ^ 2) -
                fsTeardropY b * (-2 * b / (b ^ 2 + 1) ^ 2)) := by
          simp only [l4tdOuterCurve, toComplex_re, toComplex_im, b]; ring
        rw [hfac]
        exact mul_pos_of_neg_of_neg
          (div_neg_of_neg_of_pos (by linarith) (by positivity))
          (fsTeardrop_starShaped_neg b)
    intro s
    obtain ⟨s₀, hs₀, heq⟩ := circleParam_Ico (-1 / 2 : ℝ) (circleParam s)
    have hper_int : ∀ (m : ℤ) (u : ℝ), l4BodyPush_starVel γ_t (u + m) = l4BodyPush_starVel γ_t u := fun m => by
      induction m using Int.induction_on with
      | zero => intro u; simp
      | succ n ih => intro u; rw [show u + ((n + 1 : ℤ) : ℝ) = (u + (n : ℝ)) + 1 by push_cast; ring,
          l4BodyPush_starVel_periodic]; simpa using ih u
      | pred n ih =>
        intro u; have h := l4BodyPush_starVel_periodic γ_t (u + ((-n - 1 : ℤ) : ℝ))
        rw [show u + ((-n - 1 : ℤ) : ℝ) + 1 = u + ((-n : ℤ) : ℝ) by push_cast; ring] at h
        exact h.symm.trans (ih u)
    obtain ⟨m, hm⟩ := l4td_circleParam_eq_one_iff.mp (show circleParam (s - s₀) = 1 by
      rw [sub_eq_add_neg, circleParam_add, circleParam_neg, heq, mul_inv_cancel])
    rw [show s = s₀ + (m : ℝ) by linarith, hper_int]
    exact hbase s₀ ⟨hs₀.1, by linarith [hs₀.2]⟩
  -- `γ_t v ≠ 0` everywhere (immediate from `starVel > 0`!):
  have hγ_ne : ∀ v : unitCircle, γ_t v ≠ 0 := fun v hv => by
    obtain ⟨s, _, hs⟩ := circleParam_Ico (0 : ℝ) v
    have h := hγ_vel s
    unfold l4BodyPush_starVel at h
    rw [hs, hv] at h; simp at h
  -- Unique positive-real crossing (`radialDirection (γ_t v) = 1`):
  have hγ_cross : ∃ v₀ : unitCircle, radialDirection (γ_t v₀) = 1 ∧
      ∀ v : unitCircle, radialDirection (γ_t v) = 1 → v = v₀ := by
    have hr_mono : StrictMonoOn r (Ioo (0 : ℝ) 1) := by
      have hcd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt r (deriv r s) s := fun s hs =>
        ((hr_inc s hs).1.1.contDiffAt.differentiableAt (by simp)).hasDerivAt
      refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
        (fun s hs => (hcd s hs).continuousAt.continuousWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          have h2 := (hr_inc s hs').1.2
          rwa [differential_eq_fderiv] at h2)
    have hrt : r t = t := hr_pos t ⟨ht0, by linarith⟩
    have hr1t : r (1 - t) = t⁻¹ := by simpa [sub_sub_cancel] using hr_neg (1 - t) ⟨by linarith, by linarith⟩
    have hlt1 : r t < 1 := by rw [hrt]; linarith
    have hgt1 : 1 < r (1 - t) := by rw [hr1t]; exact (one_lt_inv₀ ht0).mpr (by linarith)
    have hcont_Icc : ContinuousOn r (Icc t (1 - t)) := fun s hs =>
      (hr_inc s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.1.continuousAt.continuousWithinAt
    obtain ⟨s₀, hs₀_mem, hrs₀⟩ := intermediate_value_Icc (show t ≤ 1 - t by linarith) hcont_Icc ⟨hlt1.le, hgt1.le⟩
    have hγs₀ : γ_t (circleParam s₀) = ((1 / 4 : ℝ) : ℂ) := by
      rw [hγ_outer s₀ hs₀_mem.1 hs₀_mem.2]
      unfold l4tdOuterCurve; rw [hrs₀]
      unfold fsTeardropX fsTeardropY; (apply Complex.ext <;> simp); norm_num
    refine ⟨circleParam s₀, ?_, fun v hv => ?_⟩
    · rw [hγs₀, show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℝ) • (1 : unitCircle).val by simp [Complex.real_smul]]
      exact radialDirection_fromPolar (q := (1, 1 / 4)) (by norm_num)
    · have hv_pos_re : 0 < (γ_t v).re ∧ (γ_t v).im = 0 := by
        have hsc := scale_radialDirection (γ_t v)
        rw [hv] at hsc
        have hnp : 0 < ‖γ_t v‖ := norm_pos_iff.mpr (hγ_ne v)
        rw [← hsc]; simp [Complex.real_smul, hnp]
      obtain ⟨s, hs_mem, hcs⟩ := circleParam_Ico (0 : ℝ) v
      rw [← hcs] at hv_pos_re ⊢
      have hs_mid : t ≤ s ∧ s ≤ 1 - t := by
        have hneg_neck : ∀ u : ℝ, |u| ≤ t → (l4tdNeckCurve t u).re < 0 := fun u hu => by
          simp only [l4tdNeckCurve, toComplex_re, fsBridgeX]
          have hup := l4BodyPush_convexAbs_upperBound ht0 u
          have ha_le : (l4BodyPush_convexAbs t u + u) / 2 < 1 / 8 := by
            nlinarith [(abs_le.mp hu).2, l4BodyPush_c0_bounds.2, hu]
          have hb_le : (l4BodyPush_convexAbs t u - u) / 2 < 1 / 8 := by
            nlinarith [(abs_le.mp hu).1, l4BodyPush_c0_bounds.2, hu]
          have ha_d : (l4BodyPush_convexAbs t u + u) / 2 / (1 + ((l4BodyPush_convexAbs t u + u) / 2) ^ 2) < 1 / 8 := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg ((l4BodyPush_convexAbs t u + u) / 2)]
          have hb_d : (l4BodyPush_convexAbs t u - u) / 2 / (1 + ((l4BodyPush_convexAbs t u - u) / 2) ^ 2) < 1 / 8 := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg ((l4BodyPush_convexAbs t u - u) / 2)]
          linarith
        constructor
        · by_contra hlt; push Not at hlt
          have := hneg_neck s (by rw [abs_of_nonneg hs_mem.1]; linarith)
          rw [← hγ_neck s (by rw [abs_of_nonneg hs_mem.1]; linarith)] at this; linarith [hv_pos_re.1]
        · by_contra hlt; push Not at hlt
          have hsm : |s - 1| ≤ t := by rw [abs_of_neg (by linarith [hs_mem.2])]; linarith
          have := hneg_neck (s - 1) hsm
          have hcp_s : circleParam (s - 1) = circleParam s := by
            conv_rhs => rw [show s = (s - 1) + 1 by ring]
            rw [circleParam_add, circleParam_one, mul_one]
          rw [← hγ_neck (s - 1) (by linarith), hcp_s] at this
          linarith [hv_pos_re.1]
      rw [hγ_outer s hs_mid.1 hs_mid.2] at hv_pos_re
      set b := (1 - r s) / (1 + r s)
      have hrp : 0 < r s := (hr_inc s ⟨by linarith [hs_mid.1], by linarith [hs_mid.2]⟩).2
      have hb_lt1 : b ^ 2 < 1 := by
        dsimp only [b]; rw [div_pow, div_lt_iff₀ (by positivity : 0 < (1 + r s) ^ 2)]; nlinarith
      have him0 : b * (b ^ 2 - 1) / (b ^ 2 + 1) = 0 := hv_pos_re.2
      have hb0 : b = 0 := by
        have hmul := (div_eq_zero_iff.mp him0).resolve_right (by positivity : b ^ 2 + 1 ≠ 0)
        exact (mul_eq_zero.mp hmul).resolve_right (by linarith)
      have hrs1 : r s = 1 := by
        dsimp only [b] at hb0
        have := (div_eq_zero_iff.mp hb0).resolve_right (by linarith : 1 + r s ≠ 0)
        linarith
      have hseq : s = s₀ := hr_mono.injOn ⟨by linarith [hs_mid.1], by linarith [hs_mid.2]⟩
        ⟨by linarith [hs₀_mem.1], by linarith [hs₀_mem.2]⟩ (hrs1.trans hrs₀.symm)
      rw [hseq]
  -- Exact neck-collar formula on `|s| < t`, `|d| < 1/2`:
  have hΦ_neck_eq : ∀ {s d : ℝ}, |s| < t → |d| < 1 / 2 →
      l4tdPlaneProj (l4tdRawChart flipped σ (l4BodyPush_thickRes t ((1, s), toComplex (-d) 0))) - (3 / 4 : ℂ) =
        let ρ := l4BodyPush_convexAbs t s * (1 + d)
        toComplex (fsBridgeX ((ρ + s) / 2) ((ρ - s) / 2) - 3 / 4)
                  (fsBridgeY ((ρ + s) / 2) ((ρ - s) / 2)) := fun {s d} hs hd => by
    have hρ_le : l4BodyPush_convexAbs t s ≤ 2 * t := by
      nlinarith [l4BodyPush_convexAbs_upperBound ht0 s, l4BodyPush_c0_bounds.2, hs]
    have hρ_nn : 0 ≤ l4BodyPush_convexAbs t s := (l4BodyPush_convexAbs_pos ht0 s).le
    have hd_b := abs_lt.mp hd
    have h1d : 0 < 1 + d ∧ 1 + d < 3 / 2 := ⟨by linarith, by linarith⟩
    set ρ := l4BodyPush_convexAbs t s * (1 + d)
    have hρ_b : 0 ≤ ρ ∧ ρ ≤ 3 * t := ⟨mul_nonneg hρ_nn h1d.1.le, by nlinarith⟩
    have hα : |(ρ + s) / 2| ≤ 1 / 4 := by
      rw [abs_le]; rcases abs_lt.mp hs with ⟨h1, h2⟩; constructor <;> linarith
    have hβ : |(ρ - s) / 2| ≤ 1 / 4 := by
      rw [abs_le]; rcases abs_lt.mp hs with ⟨h1, h2⟩; constructor <;> linarith
    have htr_eq : l4BodyPush_thickRes t ((1, s), toComplex (-d) 0) =
        ((((ρ + s) / 2 + (ρ - s) / 2 : ℝ) : ℂ), (((ρ + s) / 2 - (ρ - s) / 2 : ℝ) : ℂ)) := by
      unfold l4BodyPush_thickRes
      apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul, ρ] <;> ring
    rw [htr_eq, l4tdRawChart_bridge flipped σ hα hβ, l4tdPlaneProj_emb]
    apply Complex.ext <;> simp
  -- Smoothness of `Φ_col` on `unitCircle × Ioo (-1/2) (1/2)`:
  have hΦ_sm : ∀ (v : unitCircle) (d : ℝ), |d| < 1 / 2 → SmoothAt Φ_col (v, d) := fun v d hd => by
    by_cases hlt : |argumentLift (-1 / 2) v| < 7 / 8 * t
    · have hv_ne : v ≠ circleParam (-1 / 2) := fun he => by
        subst he
        rw [argumentLift_circleParam (show (-1 / 2 : ℝ) ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) by norm_num),
          abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)] at hlt; linarith
      have ha_sm := smoothAt_argumentLift hv_ne
      have hev : Φ_col =ᶠ[𝓝 (v, d)] fun p : unitCircle × ℝ =>
          let s := argumentLift (-1 / 2) p.1
          let μ := l4tdCircleCutoff t p.1
          μ • (l4tdPlaneProj (l4tdRawChart flipped σ
                (l4BodyPush_thickRes t ((1, s), toComplex (-p.2) 0))) - (3 / 4 : ℂ)) +
            (1 - μ) • ((1 - p.2) • γ_t p.1) := by
        filter_upwards [(ha_sm.continuousAt.comp continuous_fst.continuousAt).abs.eventually
          (eventually_lt_nhds (by linarith : |argumentLift (-1 / 2) v| < t))] with p hp
        dsimp only [Φ_col]; exact ite_eq_left hp
      have harg_mem : l4tdConjFlip flipped (l4BodyPush_thickRes t ((1, argumentLift (-1 / 2) v), toComplex (-d) 0)) ∈
          ball (0 : complexTwoSpace) (1 / 4) := by
        rw [mem_ball_zero_iff, l4tdConjFlip_norm]
        have hρ_le : l4BodyPush_convexAbs t (argumentLift (-1 / 2) v) ≤ 2 * t := by
          nlinarith [l4BodyPush_convexAbs_upperBound ht0 (argumentLift (-1 / 2) v), l4BodyPush_c0_bounds.2, hlt]
        have hρ_nn : 0 ≤ l4BodyPush_convexAbs t (argumentLift (-1 / 2) v) := (l4BodyPush_convexAbs_pos ht0 _).le
        have h1d : 0 < 1 + d ∧ 1 + d < 3 / 2 := ⟨by linarith [(abs_lt.mp hd).1], by linarith [(abs_lt.mp hd).2]⟩
        change max ‖(l4BodyPush_convexAbs t (argumentLift (-1 / 2) v) * (1 - -d)) • (1 : ℂ)‖
                   ‖toComplex (argumentLift (-1 / 2) v) 0 * (1 : ℂ)‖ < 1 / 4
        rw [sub_neg_eq_add, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (mul_nonneg hρ_nn h1d.1.le),
          mul_one, show toComplex (argumentLift (-1 / 2) v) 0 = (argumentLift (-1 / 2) v : ℂ) by
            apply Complex.ext <;> simp, Complex.norm_real, Real.norm_eq_abs]
        exact max_lt (by nlinarith) (by linarith)
      have htr_sm : SmoothAt (fun p : unitCircle × ℝ =>
          l4BodyPush_thickRes t ((1, argumentLift (-1 / 2) p.1), toComplex (-p.2) 0)) (v, d) := by
        have hρ_sm : ∀ x, SmoothAt (l4BodyPush_convexAbs t) x := fun x =>
          SmoothAt.of_contDiff (l4BodyPush_contDiff_convexAbs ht0)
        unfold l4BodyPush_thickRes; fun_prop
      have hch_sm : SmoothAt (l4tdRawChart flipped σ)
          (l4BodyPush_thickRes t ((1, argumentLift (-1 / 2) v), toComplex (-d) 0)) :=
        ((LocalDiffeoAt.lin (l4tdConjFlipCLE flipped) _).smoothAt.thenComp
          (smoothAt_iff.mpr (Filter.eventually_of_mem (isOpen_ball.mem_nhds
            (by rw [l4tdConjFlipCLE_apply]; exact harg_mem)) fun y hy =>
            (contDiffOn_fsKinkSymChart σ).contDiffAt (isOpen_ball.mem_nhds hy)))).congrOfEqOnNhd
          (Eventually.of_forall fun p => by simp [l4tdRawChart, l4tdConjFlipCLE_apply])
      have hμ_sm := l4tdCircleCutoff_smoothAt ht0 ht16 v
      have hγ_v := hγ_sm v
      have hpr_sm : SmoothAt l4tdPlaneProj
          (l4tdRawChart flipped σ
            (l4BodyPush_thickRes t ((1, argumentLift (-1 / 2) v), toComplex (-d) 0))) :=
        SmoothAt.of_contDiff contDiff_l4tdPlaneProj
      have h1 := ((htr_sm.thenComp hch_sm).thenComp hpr_sm).sub (SmoothAt.const (v, d) (3 / 4 : ℂ))
      have hμ1 := (SmoothAt.fst (v, d)).thenComp hμ_sm
      have h2 := ((SmoothAt.const (v, d) (1 : ℝ)).sub (SmoothAt.snd (v, d))).smul
        ((SmoothAt.fst (v, d)).thenComp hγ_v)
      exact ((hμ1.smul h1).add (((SmoothAt.const (v, d) (1 : ℝ)).sub hμ1).smul h2)).congrOfEqOnNhd hev
    · push Not at hlt
      have hev : Φ_col =ᶠ[𝓝 (v, d)] fun p : unitCircle × ℝ => (1 - p.2) • γ_t p.1 := by
        have hμ0 : l4tdCircleCutoff t =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
          have hop : IsOpen {w : unitCircle | w ∉ circleParam '' Icc (-(3 / 4 * t)) (3 / 4 * t)} :=
            (isCompact_Icc.image (continuous_iff_continuousAt.mpr fun s => (smoothAt_circleParam s).continuousAt)).isClosed.isOpen_compl
          refine Filter.eventually_of_mem (hop.mem_nhds ?_) fun w hw => ?_
          · rintro ⟨s, hs, hse⟩
            have heq : argumentLift (-1 / 2) v = s := by
              rw [← hse]; exact argumentLift_circleParam ⟨by linarith [hs.1], by linarith [hs.2]⟩
            rw [heq] at hlt; linarith [abs_le.mpr hs]
          · have hnot : ¬ (|argumentLift (-1 / 2) w| ≤ 3 / 4 * t) := fun hab => by
              rcases abs_le.mp hab with ⟨h1, h2⟩
              exact hw ⟨argumentLift (-1 / 2) w, ⟨h1, h2⟩, circleParam_argumentLift (-1 / 2) w⟩
            push Not at hnot; exact l4tdCutoffRaw_eq_zero ht0 hnot.le
        filter_upwards [(continuous_fst : Continuous fun p : unitCircle × ℝ => p.1).continuousAt.eventually hμ0] with p hp
        change l4tdCircleCutoff t p.1 = 0 at hp
        dsimp only [Φ_col]
        split_ifs
        · rw [hp]; simp
        · rfl
      exact (((SmoothAt.const (v, d) (1 : ℝ)).sub (SmoothAt.snd (v, d))).smul
        ((SmoothAt.fst (v, d)).thenComp (hγ_sm v))).congrOfEqOnNhd hev
  -- `Φ_col (v, 0) = γ_t v`:
  have hΦ_0 : ∀ v : unitCircle, Φ_col (v, 0) = γ_t v := fun v => by
    dsimp only [Φ_col]
    split_ifs with hlt
    · rw [hΦ_neck_eq hlt (by norm_num)]
      have hγv : γ_t v = l4tdNeckCurve t (argumentLift (-1 / 2) v) := by
        dsimp only [γ_t]; exact ite_eq_left (by linarith)
      rw [hγv]; unfold l4tdNeckCurve; simp only [add_zero, mul_one, sub_zero, one_smul]
      rw [← add_smul, add_sub_cancel, one_smul]
    · simp
  -- Strictly positive inward normal dot product `hΦ_in` via exact MIRACLE cancellation identity!
  have hΦ_in : ∀ s : ℝ,
      0 < (-deriv (fun u => (γ_t (circleParam u)).im) s) *
            deriv (fun d => (Φ_col (circleParam s, d)).re) 0 +
          deriv (fun u => (γ_t (circleParam u)).re) s *
            deriv (fun d => (Φ_col (circleParam s, d)).im) 0 := by
    intro s
    obtain ⟨s₀, hs₀, heq⟩ := circleParam_Ico (-1 / 2 : ℝ) (circleParam s)
    have hper : ∀ u, circleParam (u + 1) = circleParam u := fun u => by
      rw [circleParam_add, circleParam_one, mul_one]
    have hd_eq_re : deriv (fun u => (γ_t (circleParam u)).re) s =
        deriv (fun u => (γ_t (circleParam u)).re) s₀ := by
      obtain ⟨m, hm⟩ := l4td_circleParam_eq_one_iff.mp (show circleParam (s - s₀) = 1 by
        rw [sub_eq_add_neg, circleParam_add, circleParam_neg, heq, mul_inv_cancel])
      have h1 := deriv_comp_add_const (fun u => (γ_t (circleParam u)).re) (m : ℝ) s₀
      rw [show s₀ + (m : ℝ) = s by linarith] at h1
      simpa [Function.comp_def, circleParam_add, circleParam_int] using h1.symm
    have hd_eq_im : deriv (fun u => (γ_t (circleParam u)).im) s =
        deriv (fun u => (γ_t (circleParam u)).im) s₀ := by
      obtain ⟨m, hm⟩ := l4td_circleParam_eq_one_iff.mp (show circleParam (s - s₀) = 1 by
        rw [sub_eq_add_neg, circleParam_add, circleParam_neg, heq, mul_inv_cancel])
      have h1 := deriv_comp_add_const (fun u => (γ_t (circleParam u)).im) (m : ℝ) s₀
      rw [show s₀ + (m : ℝ) = s by linarith] at h1
      simpa [Function.comp_def, circleParam_add, circleParam_int] using h1.symm
    rw [← heq, hd_eq_re, hd_eq_im]
    set μ := l4tdCircleCutoff t (circleParam s₀)
    have hμ_b : 0 ≤ μ ∧ μ ≤ 1 := l4tdCutoffRaw_bounds t _
    have hs₀_arg : argumentLift (-1 / 2) (circleParam s₀) = s₀ := argumentLift_circleParam hs₀
    by_cases hlt : |s₀| < t
    · set ρ := l4BodyPush_convexAbs t s₀
      set ρ' := l4BodyPush_slope t s₀
      set a := (ρ + s₀) / 2
      set b := (ρ - s₀) / 2
      set φ' : ℝ → ℝ := fun u => (1 - u ^ 2) / (1 + u ^ 2) ^ 2
      set ψ' : ℝ → ℝ := fun u => 2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) / ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2)
      have hρ_pos : 0 < ρ := l4BodyPush_convexAbs_pos ht0 s₀
      have ha_b : 0 ≤ a ∧ a ≤ 1 / 8 := ⟨by dsimp only [a, ρ]; linarith [(l4BodyPush_convexAbs_ge_abs ht0 s₀).1, neg_le_abs s₀],
        by dsimp only [a, ρ]; nlinarith [l4BodyPush_convexAbs_upperBound ht0 s₀, l4BodyPush_c0_bounds.2, (abs_lt.mp hlt).2, hlt]⟩
      have hb_b : 0 ≤ b ∧ b ≤ 1 / 8 := ⟨by dsimp only [b, ρ]; linarith [(l4BodyPush_convexAbs_ge_abs ht0 s₀).1, le_abs_self s₀],
        by dsimp only [b, ρ]; nlinarith [l4BodyPush_convexAbs_upperBound ht0 s₀, l4BodyPush_c0_bounds.2, (abs_lt.mp hlt).1, hlt]⟩
      have hnd_re : HasDerivAt (fun d => (Φ_col (circleParam s₀, d)).re)
          (μ * (ρ / 2 * (φ' a + φ' b)) + (1 - μ) * (-(γ_t (circleParam s₀)).re)) 0 := by
        have hev : (fun d => (Φ_col (circleParam s₀, d)).re) =ᶠ[𝓝 (0 : ℝ)] fun d =>
            μ * (fsBridgeX ((ρ * (1 + d) + s₀) / 2) ((ρ * (1 + d) - s₀) / 2) - 3 / 4) +
              (1 - μ) * ((1 - d) * (γ_t (circleParam s₀)).re) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2))
            fun d hd => by
              dsimp only [Φ_col]; rw [hs₀_arg, ite_eq_left hlt, hΦ_neck_eq hlt hd]
              simp [μ, ρ, Complex.real_smul]
        have ha_d : HasDerivAt (fun d => (ρ * (1 + d) + s₀) / 2) (ρ / 2) 0 := by
          have := (((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul ρ).add_const s₀ |>.div_const 2
          exact this.congr_deriv (by ring)
        have hb_d : HasDerivAt (fun d => (ρ * (1 + d) - s₀) / 2) (ρ / 2) 0 := by
          have := (((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul ρ).sub_const s₀ |>.div_const 2
          exact this.congr_deriv (by ring)
        have hbr : HasDerivAt (fun d => fsBridgeX ((ρ * (1 + d) + s₀) / 2) ((ρ * (1 + d) - s₀) / 2) - 3 / 4)
            (ρ / 2 * (φ' a + φ' b)) 0 := by
          have ha0 : (ρ * (1 + 0) + s₀) / 2 = a := by dsimp only [a]; ring
          have hb0 : (ρ * (1 + 0) - s₀) / 2 = b := by dsimp only [b]; ring
          have h1 := (ha0.symm ▸ l4td_hasDerivAt_phi a).comp (0 : ℝ) ha_d
          have h2 := (hb0.symm ▸ l4td_hasDerivAt_phi b).comp (0 : ℝ) hb_d
          exact (((h1.const_add (1 / 2 : ℝ)).add h2).sub_const (3 / 4 : ℝ)).congr_deriv (by ring)
        have hout : HasDerivAt (fun d => (1 - d) * (γ_t (circleParam s₀)).re) (-(γ_t (circleParam s₀)).re) 0 := by
          have h1m : HasDerivAt (fun d : ℝ => 1 - d) (-1) 0 :=
            ((hasDerivAt_id 0).neg.const_add 1).congr_of_eventuallyEq
              (Eventually.of_forall fun x => by dsimp only [id_eq]; change 1 - x = 1 + -x; ring)
          exact (h1m.mul_const _).congr_deriv (by ring)
        exact ((hbr.const_mul μ).add (hout.const_mul (1 - μ))).congr_of_eventuallyEq hev
      have hnd_im : HasDerivAt (fun d => (Φ_col (circleParam s₀, d)).im)
          (μ * (ρ / 2 * (ψ' b - ψ' a)) + (1 - μ) * (-(γ_t (circleParam s₀)).im)) 0 := by
        have hev : (fun d => (Φ_col (circleParam s₀, d)).im) =ᶠ[𝓝 (0 : ℝ)] fun d =>
            μ * fsBridgeY ((ρ * (1 + d) + s₀) / 2) ((ρ * (1 + d) - s₀) / 2) +
              (1 - μ) * ((1 - d) * (γ_t (circleParam s₀)).im) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2))
            fun d hd => by
              dsimp only [Φ_col]; rw [hs₀_arg, ite_eq_left hlt, hΦ_neck_eq hlt hd]
              simp [μ, ρ, Complex.real_smul]
        have ha_d : HasDerivAt (fun d => (ρ * (1 + d) + s₀) / 2) (ρ / 2) 0 := by
          have := (((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul ρ).add_const s₀ |>.div_const 2
          exact this.congr_deriv (by ring)
        have hb_d : HasDerivAt (fun d => (ρ * (1 + d) - s₀) / 2) (ρ / 2) 0 := by
          have := (((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul ρ).sub_const s₀ |>.div_const 2
          exact this.congr_deriv (by ring)
        have hbr : HasDerivAt (fun d => fsBridgeY ((ρ * (1 + d) + s₀) / 2) ((ρ * (1 + d) - s₀) / 2))
            (ρ / 2 * (ψ' b - ψ' a)) 0 := by
          have ha0 : (ρ * (1 + 0) + s₀) / 2 = a := by dsimp only [a]; ring
          have hb0 : (ρ * (1 + 0) - s₀) / 2 = b := by dsimp only [b]; ring
          have h1 := (ha0.symm ▸ l4td_hasDerivAt_psi (by linarith [ha_b.1] : 1 + a ≠ 0)).comp (0 : ℝ) ha_d
          have h2 := (hb0.symm ▸ l4td_hasDerivAt_psi (by linarith [hb_b.1] : 1 + b ≠ 0)).comp (0 : ℝ) hb_d
          exact (h2.sub h1).congr_deriv (by ring)
        have hout : HasDerivAt (fun d => (1 - d) * (γ_t (circleParam s₀)).im) (-(γ_t (circleParam s₀)).im) 0 := by
          have h1m : HasDerivAt (fun d : ℝ => 1 - d) (-1) 0 :=
            ((hasDerivAt_id 0).neg.const_add 1).congr_of_eventuallyEq
              (Eventually.of_forall fun x => by dsimp only [id_eq]; change 1 - x = 1 + -x; ring)
          exact (h1m.mul_const _).congr_deriv (by ring)
        exact ((hbr.const_mul μ).add (hout.const_mul (1 - μ))).congr_of_eventuallyEq hev
      have hev_g : (fun u => γ_t (circleParam u)) =ᶠ[𝓝 s₀] l4tdNeckCurve t :=
        Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds (by linarith : |s₀| < 3 / 2 * t))
          fun u hu => hγ_neck u hu
      have hgx : deriv (fun u => (γ_t (circleParam u)).re) s₀ =
          φ' a * ((ρ' + 1) / 2) + φ' b * ((ρ' - 1) / 2) :=
        (Filter.EventuallyEq.deriv_eq (hev_g.mono fun _ h => congrArg Complex.re h)).trans (hneck_deriv s₀).1.deriv
      have hgy : deriv (fun u => (γ_t (circleParam u)).im) s₀ =
          -ψ' a * ((ρ' + 1) / 2) + ψ' b * ((ρ' - 1) / 2) :=
        (Filter.EventuallyEq.deriv_eq (hev_g.mono fun _ h => congrArg Complex.im h)).trans (hneck_deriv s₀).2.deriv
      rw [hnd_re.deriv, hnd_im.deriv]
      have hterm1 : (-deriv (fun u => (γ_t (circleParam u)).im) s₀) * (ρ / 2 * (φ' a + φ' b)) +
          deriv (fun u => (γ_t (circleParam u)).re) s₀ * (ρ / 2 * (ψ' b - ψ' a)) =
          (ρ / 2) * (ψ' a * φ' b + ψ' b * φ' a) := by rw [hgx, hgy]; ring
      have hterm2 : (-deriv (fun u => (γ_t (circleParam u)).im) s₀) * (-(γ_t (circleParam s₀)).re) +
          deriv (fun u => (γ_t (circleParam u)).re) s₀ * (-(γ_t (circleParam s₀)).im) =
          l4BodyPush_starVel γ_t s₀ := by unfold l4BodyPush_starVel; ring
      have hsplit : (-deriv (fun u => (γ_t (circleParam u)).im) s₀) *
              (μ * (ρ / 2 * (φ' a + φ' b)) + (1 - μ) * (-(γ_t (circleParam s₀)).re)) +
            deriv (fun u => (γ_t (circleParam u)).re) s₀ *
              (μ * (ρ / 2 * (ψ' b - ψ' a)) + (1 - μ) * (-(γ_t (circleParam s₀)).im)) =
          μ * ((ρ / 2) * (ψ' a * φ' b + ψ' b * φ' a)) + (1 - μ) * l4BodyPush_starVel γ_t s₀ := by
        rw [← hterm1, ← hterm2]; ring
      rw [hsplit]
      have ha_p := l4td_phi'_psi'_ge_half ha_b.1 ha_b.2
      have hb_p := l4td_phi'_psi'_ge_half hb_b.1 hb_b.2
      have hpos1 : 0 < (ρ / 2) * (ψ' a * φ' b + ψ' b * φ' a) := by
        apply mul_pos (by linarith)
        nlinarith [ha_p.1, ha_p.2, hb_p.1, hb_p.2]
      have hpos2 : 0 < l4BodyPush_starVel γ_t s₀ := hγ_vel s₀
      rcases hμ_b.1.eq_or_lt with h0 | hp
      · rw [← h0]; linarith
      · linarith [mul_pos hp hpos1, mul_nonneg (sub_nonneg.mpr hμ_b.2) hpos2.le]
    · have hre : HasDerivAt (fun d => (Φ_col (circleParam s₀, d)).re) (-(γ_t (circleParam s₀)).re) 0 := by
        have h1m : HasDerivAt (fun d : ℝ => 1 - d) (-1) 0 :=
          ((hasDerivAt_id 0).neg.const_add 1).congr_of_eventuallyEq
            (Eventually.of_forall fun x => by dsimp only [id_eq]; change 1 - x = 1 + -x; ring)
        refine (h1m.mul_const _).congr_of_eventuallyEq (Eventually.of_forall fun d => ?_)
          |>.congr_deriv (by ring)
        dsimp only [Φ_col]; rw [hs₀_arg, ite_eq_right hlt]; simp [Complex.real_smul]
      have him : HasDerivAt (fun d => (Φ_col (circleParam s₀, d)).im) (-(γ_t (circleParam s₀)).im) 0 := by
        have h1m : HasDerivAt (fun d : ℝ => 1 - d) (-1) 0 :=
          ((hasDerivAt_id 0).neg.const_add 1).congr_of_eventuallyEq
            (Eventually.of_forall fun x => by dsimp only [id_eq]; change 1 - x = 1 + -x; ring)
        refine (h1m.mul_const _).congr_of_eventuallyEq (Eventually.of_forall fun d => ?_)
          |>.congr_deriv (by ring)
        dsimp only [Φ_col]; rw [hs₀_arg, ite_eq_right hlt]; simp [Complex.real_smul]
      rw [hre.deriv, him.deriv]
      have := hγ_vel s₀; unfold l4BodyPush_starVel at this; linarith
  -- Apply `l4BodyPush_starShapedDisk_with_collar` AND get radial-direction bijectivity from `l4BodyPush_exists_starAngleLift`!
  obtain ⟨_, _, _, _, _, _, hbij⟩ := l4BodyPush_exists_starAngleLift hγ_sm hγ_ne hγ_vel hγ_cross
  obtain ⟨d_fin, hdf_diffeo, hdf_germ, hdf_int⟩ :=
    l4BodyPush_starShapedDisk_with_collar hγ_sm hγ_ne hγ_vel hγ_cross hΦ_sm hΦ_0 hΦ_in
  let d₂_raw : ℂ → complexTwoSpace := fun z => l4tdPlaneEmb ((3 / 4 : ℂ) + d_fin z)
  -- Every point `3/4 + γ_t v` lies on/inside the closed teardrop region `1/2 < x ≤ 1, y² ≤ (1-x)(2x-1)²/x`:
  have hγ_td_le : ∀ v : unitCircle,
      let x := ((3 / 4 : ℂ) + γ_t v).re
      let y := ((3 / 4 : ℂ) + γ_t v).im
      1 / 2 < x ∧ x ≤ 1 ∧ y ^ 2 ≤ (1 - x) * (2 * x - 1) ^ 2 / x := fun v => by
    obtain ⟨s, hs, hcs⟩ := circleParam_Ico (-1 / 2 : ℝ) v
    rw [← hcs]
    by_cases hn : |s| < t
    · rw [hγ_neck s (by linarith)]
      set ρ := l4BodyPush_convexAbs t s
      set α := (ρ + s) / 2
      set β := (ρ - s) / 2
      have hα_nn : 0 ≤ α := by dsimp only [α, ρ]; linarith [(l4BodyPush_convexAbs_ge_abs ht0 s).1, neg_le_abs s]
      have hβ_nn : 0 ≤ β := by dsimp only [β, ρ]; linarith [(l4BodyPush_convexAbs_ge_abs ht0 s).1, le_abs_self s]
      have hα_lt : α < 1 / 8 := by dsimp only [α, ρ]; nlinarith [l4BodyPush_convexAbs_upperBound ht0 s, l4BodyPush_c0_bounds.2, (abs_lt.mp hn).2, hn]
      have hβ_lt : β < 1 / 8 := by dsimp only [β, ρ]; nlinarith [l4BodyPush_convexAbs_upperBound ht0 s, l4BodyPush_c0_bounds.2, (abs_lt.mp hn).1, hn]
      have hx_eq : ((3 / 4 : ℂ) + l4tdNeckCurve t s).re = fsBridgeX α β := by simp [l4tdNeckCurve, α, β, ρ]
      have hy_eq : ((3 / 4 : ℂ) + l4tdNeckCurve t s).im = fsBridgeY α β := by simp [l4tdNeckCurve, α, β, ρ]
      change 1 / 2 < _ ∧ _ ≤ 1 ∧ _
      rw [hx_eq, hy_eq]
      rcases hα_nn.eq_or_lt with hα0 | hαp
      · have hβp : 0 < β := by linarith [l4BodyPush_convexAbs_pos ht0 s, show α + β = ρ by dsimp only [α, β]; ring]
        rw [← hα0]
        have h1β : 1 + β ≠ 0 := by linarith
        set b := -(1 - β) / (1 + β)
        have hxb : fsBridgeX 0 β = fsTeardropX b := by
          unfold fsBridgeX fsTeardropX b; field_simp [h1β, show 1 + β ^ 2 ≠ 0 by positivity]; ring
        have hyb : fsBridgeY 0 β = fsTeardropY b := by
          unfold fsBridgeY fsTeardropY b; field_simp [h1β, show 1 + β ^ 2 ≠ 0 by positivity]; ring
        have hb2 : b ^ 2 < 1 := by dsimp only [b]; rw [div_pow, div_lt_iff₀ (by positivity)]; nlinarith
        rw [hxb, hyb]
        refine ⟨?_, ?_, le_of_eq ?_⟩
        · unfold fsTeardropX; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
        · unfold fsTeardropX; rw [div_le_one (by positivity)]; linarith [sq_nonneg b]
        · unfold fsTeardropX fsTeardropY; field_simp [show b ^ 2 + 1 ≠ 0 by positivity]; ring
      · rcases hβ_nn.eq_or_lt with hβ0 | hβp
        · rw [← hβ0]
          have h1α : 1 + α ≠ 0 := by linarith
          set b := (1 - α) / (1 + α)
          have hxb : fsBridgeX α 0 = fsTeardropX b := by
            unfold fsBridgeX fsTeardropX b; field_simp [h1α, show 1 + α ^ 2 ≠ 0 by positivity]; ring
          have hyb : fsBridgeY α 0 = fsTeardropY b := by
            unfold fsBridgeY fsTeardropY b; field_simp [h1α, show 1 + α ^ 2 ≠ 0 by positivity]; ring
          have hb2 : b ^ 2 < 1 := by dsimp only [b]; rw [div_pow, div_lt_iff₀ (by positivity)]; nlinarith
          rw [hxb, hyb]
          refine ⟨?_, ?_, le_of_eq ?_⟩
          · unfold fsTeardropX; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
          · unfold fsTeardropX; rw [div_le_one (by positivity)]; linarith [sq_nonneg b]
          · unfold fsTeardropX fsTeardropY; field_simp [show b ^ 2 + 1 ≠ 0 by positivity]; ring
        · have hm := fsBridge_mem_teardropInt hαp hα_lt hβp hβ_lt
          exact ⟨by simpa using hm.2.1, (by simpa using hm.2.2.1 : fsBridgeX α β < 1).le,
            (by simpa using hm.2.2.2 : fsBridgeY α β ^ 2 < _).le⟩
    · push Not at hn
      let s' := if 0 ≤ s then s else s + 1
      have hcp : circleParam s = circleParam s' := by
        dsimp only [s']
        split_ifs
        · rfl
        · symm; rw [circleParam_add, circleParam_one, mul_one]
      have hs'_m : t ≤ s' ∧ s' ≤ 1 - t := by
        dsimp only [s']; split_ifs with h0
        · rw [abs_of_nonneg h0] at hn; exact ⟨hn, by linarith [hs.2]⟩
        · push Not at h0; rw [abs_of_neg h0] at hn; exact ⟨by linarith [hs.1], by linarith⟩
      rw [hcp, hγ_outer s' hs'_m.1 hs'_m.2]
      have hrp := (hr_inc s' ⟨by linarith [hs'_m.1], by linarith [hs'_m.2]⟩).2
      set b := (1 - r s') / (1 + r s')
      have hb2 : b ^ 2 < 1 := by dsimp only [b]; rw [div_pow, div_lt_iff₀ (by positivity)]; nlinarith
      change 1 / 2 < ((3 / 4 : ℂ) + l4tdOuterCurve r s').re ∧ _ ≤ 1 ∧ _
      have hrx : ((3 / 4 : ℂ) + l4tdOuterCurve r s').re = fsTeardropX b := by simp [l4tdOuterCurve, b]
      have hry : ((3 / 4 : ℂ) + l4tdOuterCurve r s').im = fsTeardropY b := by simp [l4tdOuterCurve, b]
      rw [hrx, hry]
      refine ⟨?_, ?_, le_of_eq ?_⟩
      · unfold fsTeardropX; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      · unfold fsTeardropX; rw [div_le_one (by positivity)]; linarith [sq_nonneg b]
      · unfold fsTeardropX fsTeardropY; field_simp [show b ^ 2 + 1 ≠ 0 by positivity]; ring
  -- Every interior point `d₂_raw z` (`z ∈ ball 0 1`) lies in `fsKinkTeardropInt`!
  have hd2_mem_int : ∀ z ∈ ball (0 : ℂ) 1, d₂_raw z ∈ fsKinkTeardropInt := fun z hz => by
    obtain ⟨c, v, hc0, hc1, hdeq⟩ := hdf_int z hz
    have htd := hγ_td_le v
    have hst := l4BodyPush_teardropInt_starShaped htd.1 htd.2.1 htd.2.2 hc0 hc1
    have hre_eq : (d₂_raw z).2.re = 3 / 4 + c * (((3 / 4 : ℂ) + γ_t v).re - 3 / 4) := by
      dsimp only [d₂_raw]; rw [hdeq]; simp [l4tdPlaneEmb, Complex.real_smul]
    have him_eq : (d₂_raw z).1.im = c * ((3 / 4 : ℂ) + γ_t v).im := by
      dsimp only [d₂_raw]; rw [hdeq]; simp [l4tdPlaneEmb, Complex.real_smul]
    exact ⟨l4tdPlaneEmb_mem _, hre_eq ▸ hst.1, hre_eq ▸ hst.2.1, hre_eq ▸ him_eq ▸ hst.2.2⟩
  -- Plane embedding is an `EmbeddingOn l4tdPlaneEmb univ`:
  have hemb_plane : EmbeddingOn l4tdPlaneEmb univ := by
    refine ⟨fun z _ => LeftInverseGerm.immersionAt (g := l4tdPlaneProj)
      ⟨SmoothAt.of_contDiff contDiff_l4tdPlaneEmb, SmoothAt.of_contDiff contDiff_l4tdPlaneProj,
       Eventually.of_forall l4tdPlaneProj_emb⟩,
      fun z₁ _ z₂ _ h => by simpa using congrArg l4tdPlaneProj h⟩
  have hshift_emb : EmbeddingOn (fun z : ℂ => (3 / 4 : ℂ) + d_fin z) closedUnitDisk :=
    hdf_diffeo.embeddingOn.join
      ⟨fun z _ => LeftInverseGerm.immersionAt (g := fun w => w - (3 / 4 : ℂ))
        ⟨SmoothAt.of_contDiff (contDiff_const.add contDiff_id),
         SmoothAt.of_contDiff (contDiff_id.sub contDiff_const),
         Eventually.of_forall fun w => by change ((3 / 4 : ℂ) + w) - (3 / 4 : ℂ) = w; ring⟩,
       fun a _ b _ h => by linear_combination h⟩
      (mapsTo_univ _ _)
  -- Norm & `Re z₂ > 1/2` bounds on `closedUnitDisk`:
  have hd2_bds : ∀ z ∈ closedUnitDisk,
      ‖(d₂_raw z).1‖ ≤ 1 ∧ ‖(d₂_raw z).2‖ ≤ 1 ∧ 1 / 2 < (d₂_raw z).2.re := fun z hz => by
    have hle : 1 / 2 < (d₂_raw z).2.re ∧ (d₂_raw z).2.re ≤ 1 ∧
        (d₂_raw z).1.im ^ 2 ≤ (1 - (d₂_raw z).2.re) * (2 * (d₂_raw z).2.re - 1) ^ 2 / (d₂_raw z).2.re := by
      rcases (mem_closedUnitDisk_iff.mp hz).eq_or_lt with h1 | hlt
      · have hdz : d_fin z = γ_t (radialDirection z) := by
          have hg := (eventually_nhdsSet_iff_forall.mp hdf_germ z (mem_unitCircleSet.mpr h1)).self_of_nhds
          rw [hg, h1, sub_self, hΦ_0]
        dsimp only [d₂_raw]; rw [hdz]
        simpa [l4tdPlaneEmb] using hγ_td_le (radialDirection z)
      · have hm := hd2_mem_int z (mem_ball_zero_iff.mpr hlt)
        exact ⟨hm.2.1, hm.2.2.1.le, hm.2.2.2.le⟩
    have hy2_le : (d₂_raw z).1.im ^ 2 ≤ 1 := by
      refine hle.2.2.trans ?_
      rw [div_le_one (by linarith [hle.1])]
      nlinarith [hle.1, hle.2.1, sq_nonneg (2 * (d₂_raw z).2.re - 1)]
    refine ⟨?_, ?_, hle.1⟩
    · have hsq : ‖(d₂_raw z).1‖ ^ 2 ≤ 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre0 : (d₂_raw z).1.re = 0 := by simp [d₂_raw, l4tdPlaneEmb]
        rw [hre0]; nlinarith
      nlinarith [norm_nonneg (d₂_raw z).1]
    · have hsq : ‖(d₂_raw z).2‖ ^ 2 ≤ 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have him0 : (d₂_raw z).2.im = 0 := by simp [d₂_raw, l4tdPlaneEmb]
        rw [him0]; nlinarith [hle.1, hle.2.1]
      nlinarith [norm_nonneg (d₂_raw z).2]
  -- Assemble all conclusions including 3-way disjointness!
  refine ⟨hγ_sm, hγ_vel, hγ_neck, hγ_outer, hΦ_in, d₂_raw,
    fun z => l4tdPlaneEmb_mem _,
    hshift_emb.join hemb_plane (mapsTo_univ _ _),
    hdf_germ.mono fun z hz => by dsimp only [d₂_raw]; rw [hz],
    disjoint_left.mpr (fun _ hp1 hp2 => by
      obtain ⟨z, hz, rfl⟩ := hp1
      exact disjoint_left.mp (fs_kinkTeardropInt_disjoint_core σ) (hd2_mem_int z hz) hp2),
    ?_, ?_, hd2_bds⟩
  · -- Disjoint from `l4tdRawChart flipped σ '' (l4BodyPush_resCyl t '' closedStrip (2 * t))`:
    rw [disjoint_left]
    rintro p ⟨z, hz, rfl⟩ ⟨_, ⟨⟨u, s⟩, hs_strip, rfl⟩, heq⟩
    have hp_int := hd2_mem_int z hz
    have hs2t : |s| ≤ 2 * t := hs_strip
    have hρ_pos : 0 < l4BodyPush_convexAbs t s := l4BodyPush_convexAbs_pos ht0 s
    have hρ_le : l4BodyPush_convexAbs t s ≤ 3 * t := by
      have := l4BodyPush_convexAbs_upperBound ht0 s
      nlinarith [l4BodyPush_c0_bounds.2, hs2t]
    have hmem_ball : l4BodyPush_resCyl t (u, s) ∈ ball (0 : complexTwoSpace) r₀ := by
      rw [mem_ball_zero_iff]
      change max ‖l4BodyPush_convexAbs t s • u.val‖ ‖s • u.val‖ < r₀
      rw [norm_smul, norm_smul, unitSphere.unit, mul_one, mul_one,
        Real.norm_of_nonneg hρ_pos.le, Real.norm_eq_abs]
      exact max_lt (by linarith) (by linarith)
    have hreal := (l4tdRawChart_mem_plane_iff hInj hmem_ball).mp (heq.symm ▸ hp_int.1)
    have hu_im : u.val.im = 0 := by
      have h1 : l4BodyPush_convexAbs t s * u.val.im = 0 := by simpa [l4BodyPush_resCyl, Complex.real_smul] using hreal.1
      exact (mul_eq_zero.mp h1).resolve_left hρ_pos.ne'
    have hu_re_sq : u.val.re ^ 2 = 1 := by
      have hns : u.val.re ^ 2 + u.val.im ^ 2 = 1 := by
        rw [show u.val.re ^ 2 + u.val.im ^ 2 = Complex.normSq u.val by simp [Complex.normSq_apply]; ring,
          Complex.normSq_eq_norm_sq, u.unit]; norm_num
      rw [hu_im] at hns; linarith
    rcases (show u.val.re = 1 ∨ u.val.re = -1 by
      rcases sq_eq_one_iff.mp hu_re_sq with h | h <;> [left; right] <;> exact h) with hu1 | hum1
    · have hu_eq : u = 1 := Subtype.ext (Complex.ext hu1 hu_im)
      by_cases hst : |s| ≤ t
      · -- On `|s| ≤ t`, `q = planeEmb (3/4 + γ_t (circleParam s))` contradicts `c < 1` via `hbij.1`!
        obtain ⟨c, v, hc0, hc1, hdeq⟩ := hdf_int z hz
        set α := (l4BodyPush_convexAbs t s + s) / 2
        set β := (l4BodyPush_convexAbs t s - s) / 2
        have hα4 : |α| ≤ 1 / 4 := abs_le.mpr ⟨by dsimp only [α]; linarith [(abs_le.mp hst).1],
          by dsimp only [α]; linarith [(abs_le.mp hst).2]⟩
        have hβ4 : |β| ≤ 1 / 4 := abs_le.mpr ⟨by dsimp only [β]; linarith [(abs_le.mp hst).2],
          by dsimp only [β]; linarith [(abs_le.mp hst).1]⟩
        have hrc : l4BodyPush_resCyl t (u, s) = (((α + β : ℝ) : ℂ), ((α - β : ℝ) : ℂ)) := by
          rw [hu_eq]; unfold l4BodyPush_resCyl; apply Prod.ext <;> apply Complex.ext <;>
            simp [Complex.real_smul, α, β] <;> ring
        rw [hrc, l4tdRawChart_bridge flipped σ hα4 hβ4] at heq
        have hproj := congrArg l4tdPlaneProj heq
        dsimp only [d₂_raw] at hproj
        rw [l4tdPlaneProj_emb, l4tdPlaneProj_emb, hdeq] at hproj
        have hceq : c • γ_t v = γ_t (circleParam s) := by
          rw [hγ_neck s (by linarith)]
          apply Complex.ext
          · have := congrArg Complex.re hproj; simp [l4tdNeckCurve, α, β] at this ⊢; linarith
          · have := congrArg Complex.im hproj; simp [l4tdNeckCurve, α, β] at this ⊢; linarith
        have hc_pos : 0 < c := lt_of_le_of_ne hc0 fun h0 => hγ_ne _ (by rw [← h0, zero_smul] at hceq; exact hceq.symm)
        have hrad : radialDirection (γ_t v) = radialDirection (γ_t (circleParam s)) := by
          conv_rhs => rw [← hceq, ← scale_radialDirection (γ_t v), smul_smul]
          exact (radialDirection_fromPolar (q := (radialDirection (γ_t v), c * ‖γ_t v‖))
            (mul_pos hc_pos (norm_pos_iff.mpr (hγ_ne v)))).symm
        have hveq : v = circleParam s := hbij.1 hrad
        rw [hveq] at hceq
        have hnm := congrArg norm hceq
        rw [norm_smul, Real.norm_of_nonneg hc0] at hnm
        have := norm_pos_iff.mpr (hγ_ne (circleParam s))
        nlinarith
      · -- On `t < |s| ≤ 2 * t`, `l4BodyPush_resCyl t = resolutionCylinder 0` lands in `range (kinkCoreRaw σ)`!
        push Not at hst
        rw [l4BodyPush_resCyl_of_cone ht0 hst.le] at heq
        have hmem_core : l4tdRawChart flipped σ (resolutionCylinder 0 (u, s)) ∈ range (OAIBridge.kinkCoreRaw σ) := by
          unfold l4tdRawChart
          rw [hu_eq]
          have hcf : l4tdConjFlip flipped (resolutionCylinder 0 (1, s)) = resolutionCylinder 0 (1, s) := by
            unfold resolutionCylinder smoothedAbs; rw [dite_eq_right (lt_irrefl 0)]
            cases flipped <;> simp [l4tdConjFlip, Complex.real_smul]
          rw [hcf]
          rcases le_or_gt 0 s with hs0 | hs0
          · rw [fsKinkSymChart_cone_pos σ 1 hs0]; exact mem_range_self _
          · rw [fsKinkSymChart_cone_neg σ 1 hs0.le]; exact mem_range_self _
        exact disjoint_left.mp (fs_kinkTeardropInt_disjoint_core σ) hp_int (heq ▸ hmem_core)
    · -- `u = -1`: `fsBridgeX α β < 1 / 2`, contradicting `hp_int.2.1`!
      have hu_eq : u = -1 := Subtype.ext (Complex.ext (by simpa using hum1) (by simpa using hu_im))
      set α := -(l4BodyPush_convexAbs t s + s) / 2
      set β := -(l4BodyPush_convexAbs t s - s) / 2
      have hα4 : |α| ≤ 1 / 4 := abs_le.mpr ⟨by dsimp only [α]; linarith [(abs_le.mp hs2t).2],
        by dsimp only [α]; linarith [(abs_le.mp hs2t).1]⟩
      have hβ4 : |β| ≤ 1 / 4 := abs_le.mpr ⟨by dsimp only [β]; linarith [(abs_le.mp hs2t).1],
        by dsimp only [β]; linarith [(abs_le.mp hs2t).2]⟩
      have hrc : l4BodyPush_resCyl t (u, s) = (((α + β : ℝ) : ℂ), ((α - β : ℝ) : ℂ)) := by
        rw [hu_eq]; unfold l4BodyPush_resCyl; apply Prod.ext <;> apply Complex.ext <;>
          simp [Complex.real_smul, α, β] <;> ring
      rw [hrc, l4tdRawChart_bridge flipped σ hα4 hβ4] at heq
      have hlt_half : fsBridgeX α β < 1 / 2 := by
        have hsum : α + β < 0 := by dsimp only [α, β]; linarith
        have h1αβ : 0 < 1 + α * β := by nlinarith [(abs_le.mp hα4).1, (abs_le.mp hα4).2, (abs_le.mp hβ4).1, (abs_le.mp hβ4).2]
        have hd1 : 0 < 1 + α ^ 2 := by positivity
        have hd2 : 0 < 1 + β ^ 2 := by positivity
        have hid : α / (1 + α ^ 2) + β / (1 + β ^ 2) = (α + β) * (1 + α * β) / ((1 + α ^ 2) * (1 + β ^ 2)) := by
          field_simp [hd1.ne', hd2.ne']; ring
        unfold fsBridgeX; rw [add_assoc, hid]
        linarith [div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hsum h1αβ) (mul_pos hd1 hd2)]
      have hx := congrArg (fun q : complexTwoSpace => q.2.re) heq
      simp only [l4tdPlaneEmb, toComplex_re] at hx
      linarith [hp_int.2.1]
  · -- Disjoint from `l4tdRawChart flipped σ '' (l4BodyPush_capParam t '' closedUnitDisk)`:
    rw [disjoint_left]
    rintro p ⟨z, hz, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, heq⟩
    have hp_int := hd2_mem_int z hz
    have hc0t_pos : 0 < l4BodyPush_c0 * t := mul_pos l4BodyPush_c0_bounds.1 ht0
    have hc0t_le : l4BodyPush_c0 * t ≤ t := by nlinarith [l4BodyPush_c0_bounds.2]
    have hmem_ball : l4BodyPush_capParam t w ∈ ball (0 : complexTwoSpace) r₀ := by
      rw [mem_ball_zero_iff]
      change max ‖(l4BodyPush_c0 * t) • w‖ ‖(0 : ℂ)‖ < r₀
      rw [norm_smul, Real.norm_of_nonneg hc0t_pos.le, norm_zero]
      exact max_lt (by nlinarith [mem_closedUnitDisk_iff.mp hw]) (by linarith)
    have hreal := (l4tdRawChart_mem_plane_iff hInj hmem_ball).mp (heq.symm ▸ hp_int.1)
    have hw_im : w.im = 0 := by
      have h1 : l4BodyPush_c0 * t * w.im = 0 := by simpa [l4BodyPush_capParam, Complex.real_smul] using hreal.1
      exact (mul_eq_zero.mp h1).resolve_left hc0t_pos.ne'
    have hw_abs : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans (mem_closedUnitDisk_iff.mp hw)
    set u := l4BodyPush_c0 * t * w.re / 2
    set u₁ := l4BodyPush_c0 * t / 2
    have hu4 : |u| ≤ 1 / 4 := by
      dsimp only [u]; rw [abs_div, abs_mul, abs_of_pos hc0t_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hcap_eq : l4BodyPush_capParam t w = (((u + u : ℝ) : ℂ), ((u - u : ℝ) : ℂ)) := by
      unfold l4BodyPush_capParam; apply Prod.ext <;> apply Complex.ext <;>
        simp [Complex.real_smul, hw_im, u]
    rw [hcap_eq, l4tdRawChart_bridge flipped σ hu4 hu4] at heq
    have hx_le : fsBridgeX u u ≤ fsBridgeX u₁ u₁ := by
      rcases (abs_le.mp hw_abs).2.eq_or_lt with h1 | hlt
      · dsimp only [u, u₁]; rw [h1, mul_one]
      · exact (fsCapParam_real_x_lt_bridge hc0t_pos (by linarith) (abs_le.mp hw_abs).1 hlt).le
    have hu1_lt : fsBridgeX u₁ u₁ < 3 / 4 := by
      unfold fsBridgeX
      have h1 : u₁ / (1 + u₁ ^ 2) < 1 / 8 := by
        rw [div_lt_iff₀ (by positivity)]; dsimp only [u₁]; nlinarith [sq_nonneg u₁]
      linarith
    obtain ⟨c, v, hc0, hc1, hdeq⟩ := hdf_int z hz
    have hproj := congrArg l4tdPlaneProj heq
    dsimp only [d₂_raw] at hproj
    rw [l4tdPlaneProj_emb, l4tdPlaneProj_emb, hdeq] at hproj
    have hre_eq : fsBridgeX u u = 3 / 4 + c * (γ_t v).re := by
      have := congrArg Complex.re hproj; simp [Complex.real_smul] at this; exact this
    have him_eq : 0 = c * (γ_t v).im := by
      have := congrArg Complex.im hproj
      simp only [toComplex_im, fsBridgeY, sub_self, Complex.add_im, Complex.real_smul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.div_ofNat_im, Complex.im_ofNat] at this
      linarith
    have hc_pos : 0 < c := lt_of_le_of_ne hc0 fun h0 => by rw [← h0, zero_mul, add_zero] at hre_eq; linarith
    have hvim : (γ_t v).im = 0 := (mul_eq_zero.mp him_eq.symm).resolve_left hc_pos.ne'
    have hvre_neg : (γ_t v).re < 0 := by nlinarith
    have hγ1 : γ_t 1 = toComplex (fsBridgeX u₁ u₁ - 3 / 4) 0 := by
      have := hγ_neck 0 (by simp [ht0])
      rw [circleParam_zero] at this; rw [this]
      unfold l4tdNeckCurve fsBridgeY
      rw [l4BodyPush_convexAbs_zero]; apply Complex.ext <;> simp [u₁]
    have hrad_neg1 : ∀ w' : ℂ, w'.re < 0 → w'.im = 0 → radialDirection w' = -1 := fun w' hre him => by
      have heq' : w' = (-w'.re) • ((-1 : unitCircle) : ℂ) := by
        apply Complex.ext <;> simp [Complex.real_smul, him]
      conv_lhs => rw [heq']
      exact radialDirection_fromPolar (q := (-1, -w'.re)) (by linarith)
    have hveq : v = 1 := hbij.1 ((hrad_neg1 (γ_t v) hvre_neg hvim).trans
      (hrad_neg1 (γ_t 1) (by rw [hγ1]; simp; linarith) (by rw [hγ1]; simp)).symm)
    rw [hveq, hγ1] at hre_eq
    simp only [toComplex_re] at hre_eq
    nlinarith

end SingleKinkTeardrop

/-! ## Section 3 — Convex-Profile Simultaneous Resolution & Exact Block-Diagonal Joint Thickening -/

section ConvexResolutionAndJointThickening

open Classical in
/-- Convex-profile simultaneous local resolution map (exact analogue of OAI's
`LocalResolution.resolutionMap`, replacing `resolutionCylinder t` with `l4BodyPush_resCyl t`). -/
def l4tdConvResMap {C : HandleSites} (f : C.ambientSurface → complexTwoSpace)
    (χ : ScaledDisk → ambientSelfMap) (t : ℝ) (x : C.ambientSurface) : complexTwoSpace :=
  if h : ∃ y : ScaledDisk × openCylinder, y.1 ∈ C.sites ∧ y.2 ∈ closedStrip t ∧ C.cylinderMap y.1 y.2 = x then
    χ h.choose.1 (l4BodyPush_resCyl t h.choose.2)
  else f x

/-- Convex-profile `.first` thimble cap chart `χ p ∘ l4BodyPush_capParam t`. -/
def l4tdConvCapChart (χ : ScaledDisk → ambientSelfMap) (t : ℝ) (p : ScaledDisk) :
    ℂ → complexTwoSpace :=
  χ p ∘ l4BodyPush_capParam t

private lemma norm_l4BodyPush_resCyl_le {t : ℝ} (ht : 0 < t) (b : openCylinder) :
    ‖l4BodyPush_resCyl t b‖ ≤ |b.2| + t := by
  change max ‖l4BodyPush_convexAbs t b.2 • b.1.val‖ ‖b.2 • b.1.val‖ ≤ |b.2| + t
  rw [norm_smul, norm_smul, unitSphere.unit, mul_one, mul_one,
    Real.norm_of_nonneg (l4BodyPush_convexAbs_pos ht b.2).le, Real.norm_eq_abs]
  exact max_le (by nlinarith [l4BodyPush_convexAbs_upperBound ht b.2, l4BodyPush_c0_bounds.2])
    (by linarith)

private lemma norm_l4BodyPush_capParam_le {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ closedUnitDisk) :
    ‖l4BodyPush_capParam t z‖ ≤ t := by
  change max ‖(l4BodyPush_c0 * t) • z‖ ‖(0 : ℂ)‖ ≤ t
  have hc0t : 0 < l4BodyPush_c0 * t := mul_pos l4BodyPush_c0_bounds.1 ht
  rw [norm_smul, Real.norm_of_nonneg hc0t.le, norm_zero]
  exact max_le (by nlinarith [l4BodyPush_c0_bounds.2, mem_closedUnitDisk_iff.mp hz]) ht.le

/-- Any `LocalResolution f χ U r t` immediately yields an `EmbeddedResolution f U` using the
explicit convex-profile resolution `l4BodyPush_resCyl t` and thimble cap `l4BodyPush_capParam t`,
together with pointwise cylinder & off-strip evaluation lemmas. -/
theorem l4td_convex_embeddedResolution
    {C : HandleSites} {f : C.ambientSurface → complexTwoSpace}
    {χ : ScaledDisk → ambientSelfMap} {U : Set complexTwoSpace} {r t : ℝ}
    (a : LocalResolution f χ U r t) :
    EmbeddedResolution f U (l4tdConvResMap f χ t) (l4tdConvCapChart χ t) ∧
    (∀ p ∈ C.sites, ∀ b ∈ closedStrip r,
      l4tdConvResMap f χ t (C.cylinderMap p b) = χ p (l4BodyPush_resCyl t b)) ∧
    (∀ x ∉ LocalResolution.resolvedRegion C t,
      l4tdConvResMap f χ t =ᶠ[𝓝 x] f) := by
  have hev_off : ∀ {x}, x ∉ LocalResolution.resolvedRegion C t →
      l4tdConvResMap f χ t =ᶠ[𝓝 x] f := fun {x} u =>
    (a.isCompact_resolvedRegion.isClosed.isOpen_compl.eventually_mem u).mono fun _ y =>
      dite_eq_right fun ⟨_, i, j, e⟩ => y (mem_iUnion₂.mpr ⟨_, i, _, j, e⟩)
  have hon_cyl : ∀ {p}, p ∈ C.sites → ∀ {b}, b ∈ closedStrip r →
      l4tdConvResMap f χ t (C.cylinderMap p b) = χ p (l4BodyPush_resCyl t b) := by
    intro p i b h
    unfold l4tdConvResMap
    split
    next m =>
      obtain ⟨k, l, e⟩ := m.choose_spec
      obtain ⟨r1, s1⟩ := a.cylinderMap_eq k i (a.closedStrip_mono l) h e
      rw [r1, s1]
    next n =>
      have v : t < |b.2| := lt_of_not_ge fun w => n ⟨(p, b), i, w, rfl⟩
      rw [(a.preimage _ i _ h).2 (abs_pos.mp (a.pos.trans v)),
        l4BodyPush_resCyl_of_cone a.pos v.le]
  have hnhds_cyl : ∀ {p}, p ∈ C.sites → ∀ {b}, b ∈ openStrip r →
      l4tdConvResMap f χ t ∘ C.cylinderMap p =ᶠ[𝓝 b] χ p ∘ l4BodyPush_resCyl t := fun {p} i {b} u =>
    ((openStrip_open _).eventually_mem u).mono fun z y => hon_cyl i (show |z.2| ≤ r from le_of_lt y)
  have hres_ball : ∀ {b}, b ∈ closedStrip r → l4BodyPush_resCyl t b ∈ closedBall 0 (r + r) := fun h =>
    mem_closedBall_zero_iff.mpr ((norm_l4BodyPush_resCyl_le a.pos _).trans (add_le_add h a.lt_radius.le))
  have hcap_ball : ∀ {z}, z ∈ closedUnitDisk → l4BodyPush_capParam t z ∈ closedBall 0 (r + r) := fun h =>
    mem_closedBall_zero_iff.mpr ((norm_l4BodyPush_capParam_le a.pos h).trans (by linarith [a.pos, a.lt_radius]))
  have himm : ∀ x : C.ambientSurface, ImmersionAt (l4tdConvResMap f χ t) x := fun x => by
    by_cases u : x ∈ LocalResolution.resolvedRegion C t
    · obtain ⟨p, i, b, d, rfl⟩ := mem_iUnion₂.mp u
      have h : ImmersionAt (l4tdConvResMap f χ t ∘ C.cylinderMap p) b :=
        (((l4BodyPush_resCyl_embeddingOn a.pos).immersionAt b trivial).join
          ((a.diffeoOn_charts _ i).localDiffeoAt _ (hres_ball (a.closedStrip_mono d))).toImmersionAt).congrNear
          (hnhds_cyl i (a.closedStrip_subset_openStrip d))
      obtain ⟨g, j⟩ := ((a.cylinderMap_diffeoOn i).localDiffeoAt _ (a.closedStrip_mono d)).inverseGerms
      exact (j.flip.immersionAt.join
        (j.leftInverse_apply.symm ▸ h : ImmersionAt (l4tdConvResMap f χ t ∘ C.cylinderMap p) _)).congrNear
        (j.rightInverseNear.mono fun _ e => congrArg (l4tdConvResMap f χ t) e.symm)
    · exact (a.embeddingAway.immersionAt x (a.off_resolution_avoids_slits u)).congrNear (hev_off u)
  have hex_pre : ∀ {p x w}, p ∈ C.sites → ‖w‖ ≤ t + t →
      l4tdConvResMap f χ t x = χ p w →
      ∃ b, x = C.cylinderMap p b ∧ l4BodyPush_resCyl t b = w := by
    intro p x w i m e
    have v : x ∉ C.stripExterior r := fun h =>
      a.avoids _ i _ h _ m ((hev_off (a.stripExterior_avoids_resolution h)).eq_of_nhds.symm.trans e)
    obtain ⟨q, j, b, h, rfl⟩ := mem_iUnion₂.mp (notMem_compl_iff.mp v)
    have hle : b ∈ closedStrip r := show |b.2| ≤ r from le_of_lt h
    have n := hres_ball hle
    have u := mem_closedBall_zero_iff.mpr (m.trans (add_le_add a.lt_radius.le a.lt_radius.le))
    rw [hon_cyl j hle] at e
    cases unique_closest_chart j i (a.mapsTo _ j n).1 (e.symm ▸ (a.mapsTo _ i u).1)
    exact ⟨_, rfl, (a.diffeoOn_charts _ j).injOn n u e⟩
  have hinj_res : ∀ {x y}, y ∈ LocalResolution.resolvedRegion C t →
      l4tdConvResMap f χ t x = l4tdConvResMap f χ t y → x = y := by
    intro x y v e
    obtain ⟨p, i, b, d, rfl⟩ := mem_iUnion₂.mp v
    obtain ⟨_, rfl, s⟩ := hex_pre i ((norm_l4BodyPush_resCyl_le a.pos b).trans (add_le_add d le_rfl))
      (e.trans (hon_cyl i (a.closedStrip_mono d)))
    cases (l4BodyPush_resCyl_embeddingOn a.pos).injOn trivial trivial s
    rfl
  have hemb : EmbeddingOn (l4tdConvResMap f χ t) univ := by
    refine ⟨fun x _ => himm x, fun x _ y _ e => ?_⟩
    by_cases v : x ∈ LocalResolution.resolvedRegion C t
    · exact (hinj_res v e.symm).symm
    · by_cases u : y ∈ LocalResolution.resolvedRegion C t
      · exact hinj_res u e
      · rw [(hev_off v).eq_of_nhds, (hev_off u).eq_of_nhds] at e
        exact a.embeddingAway.injOn (a.off_resolution_avoids_slits v) (a.off_resolution_avoids_slits u) e
  have hcap_emb : ∀ p ∈ C.sites, EmbeddingOn (l4tdConvCapChart χ t p) closedUnitDisk := fun p i =>
    ((l4BodyPush_capParam_embeddingOn a.pos).mono (subset_univ _)).join
      (a.diffeoOn_charts _ i).embeddingOn (fun _ => hcap_ball)
  have hcap_maps : ∀ p ∈ C.sites, MapsTo (l4tdConvCapChart χ t p) closedUnitDisk (closestChartRegion C χ p ∩ U) :=
    fun p i _ u => a.mapsTo _ i (hcap_ball u)
  have hcap_disj : C.sites.PairwiseDisjoint (fun p => l4tdConvCapChart χ t p '' closedUnitDisk) :=
    fun _ i _ j w => disjoint_left.mpr fun _ ⟨_, h, e⟩ ⟨_, k, g⟩ =>
      w (unique_closest_chart i j (e ▸ (hcap_maps _ i h).1) (g ▸ (hcap_maps _ j k).1))
  have hinter : ∀ p ∈ C.sites, ∀ x, ∀ z ∈ closedUnitDisk,
      l4tdConvResMap f χ t x = l4tdConvCapChart χ t p z →
      ∃ u : unitCircle, x = C.generatingCircle p .first u ∧ z = u.val := by
    intro p i x z h e
    obtain ⟨⟨u, s⟩, rfl, g⟩ := hex_pre i ((norm_l4BodyPush_capParam_le a.pos h).trans (le_add_of_nonneg_right a.pos.le)) e
    obtain ⟨w, d⟩ := (l4BodyPush_resCyl_eq_capParam_iff a.pos).mp g
    change s = 0 at w; subst s
    exact ⟨_, C.cylinderMap_zero p u, d⟩
  have hframe : ∀ p ∈ C.sites, ∃ j : C.ambientSurface × ℂ → complexTwoSpace,
      (∀ u, ThickeningAt j (l4tdConvResMap f χ t) (C.generatingCircle p .first u)) ∧
      ∀ z : ℂ, j (C.generatingCircle p .first (radialDirection z), ↑(1 - ‖z‖)) = l4tdConvCapChart χ t p z := by
    intro p i
    obtain ⟨g, h⟩ := (a.cylinderMap_diffeoOn i).embeddingOn.exists_leftInverseGerms (isCompact_closedStrip _)
    let u (v : unitCircle) : (v, (0 : ℝ)) ∈ openStrip r := by simpa [openStrip] using a.radius_pos
    have ule (v : unitCircle) : (v, (0 : ℝ)) ∈ closedStrip r := show |(0 : ℝ)| ≤ r from le_of_lt (u v)
    have e (v) : InverseGerms (C.cylinderMap p) g (v, 0) :=
      (h _ (ule v)).inverseGerms_of_dim_eq (C.localDiffeoAt_cylinderMap p i v).same
    refine ⟨(χ p ∘ l4BodyPush_thickRes t) ∘ Prod.map g id, fun v => ?_, fun z => ?_⟩
    · rw [← C.cylinderMap_zero]
      have x := ((l4BodyPush_thickRes_thickening a.pos (v, 0)).join
        ((a.diffeoOn_charts _ i).localDiffeoAt _ (hres_ball (ule v)))).first (hnhds_cyl i (u v)).symm
      have w : Prod.map g id (C.cylinderMap p (v, 0), 0) = ((v, 0), (0 : ℂ)) := by
        simp only [Prod.map_apply, (e v).leftInverse_apply, id]
      refine ⟨(LocalDiffeoAt.prodMap (e v).flip.localDiffeoAt (LocalDiffeoAt.id _)).join (w.symm ▸ x.localDiffeoAt), ?_⟩
      have s : Tendsto g (𝓝 (C.cylinderMap p (v, 0))) (𝓝 (v, 0)) := by
        simpa only [(e v).leftInverse_apply] using (e v).flip.smoothAt.continuousAt.tendsto
      filter_upwards [s.eventually x.agreesOnZero, (e v).rightInverseNear] with y hy hd
      exact hy.trans (congrArg (l4tdConvResMap f χ t) hd)
    · simp only [comp_apply, Prod.map_apply, id_eq, ← C.cylinderMap_zero,
        (e (radialDirection z)).leftInverse_apply, Complex.ofReal_sub, Complex.ofReal_one,
        l4BodyPush_thickRes_eq_capParam]; rfl
  refine ⟨⟨hemb, hcap_emb, hcap_disj, hinter, hframe, fun x e => hev_off fun h => e ?_, fun x _ => ?_,
    fun p i _ v => (hcap_maps p i v).2⟩, fun p i b hb => hon_cyl i hb, fun x hx => hev_off hx⟩
  · obtain ⟨p, i, z, k, rfl⟩ := mem_iUnion₂.mp h
    exact a.cylinderMap_mapsTo_interior i (a.closedStrip_mono k)
  · by_cases e : x ∈ LocalResolution.resolvedRegion C t
    · obtain ⟨p, i, z, k, rfl⟩ := mem_iUnion₂.mp e
      rw [hon_cyl i (a.closedStrip_mono k)]
      exact Or.inl (a.mapsTo _ i (hres_ball (a.closedStrip_mono k))).2
    · exact Or.inr ⟨a.off_resolution_avoids_slits e, (hev_off e).eq_of_nhds⟩

set_option maxHeartbeats 1200000 in
/-- **Exact Torus Joint Thickening & Zero-Winding Normal Transition (`l4td_exists_raw_joint_thickening`)**:
Given the raw resolved surface `g_tor : twoTorus → complexTwoSpace` on a single site (in unscaled
`kinkCoreRaw` coordinates), constructs `s_tor : twoTorus × ℂ → complexTwoSpace` and the constant
orthogonal-plane thickening `w₂_raw` of `d₂_raw` such that:
- `ThickeningAt s_tor g_tor (u, 1)` for all `u`, matching `l4tdRawChart ∘ l4BodyPush_capParam t`,
- `ThickeningAt s_tor g_tor (1, v)` for all `v`, matching `d₂_raw` via `TorusFactor.second.signedDistance`,
- `ThickeningAt w₂_raw d₂_raw z` for all `z ∈ closedUnitDisk`,
- `NullhomotopicIn (isomorphismLocus ℂ ℂ) (fun v => frameTransition (s_tor ∘ TorusFactor.second.outletCoordinates) w₂_raw v.val)`! -/
theorem l4td_exists_raw_joint_thickening
    {l_sym : SlitCompactification} {r : ℝ → ℝ} (flipped σ : Bool) {t : ℝ}
    (ht0 : 0 < t) (ht32 : t ≤ 1 / 32)
    (hr_inc : ∀ s ∈ Ioo (0 : ℝ) 1, IncreasingAt r s ∧ 0 < r s)
    (hl_near : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ u in 𝓝 (1 : unitCircle),
      l_sym.chart (u, circleParam s) =
        (if flipped then (Complex.I / 4) * ((1 - starRingEnd ℂ (r s • u.val)) / (1 + starRingEnd ℂ (r s • u.val)))
         else (Complex.I / 4) * ((1 - r s • u.val) / (1 + r s • u.val))))
    {g_tor : twoTorus → complexTwoSpace}
    (hg_sm : ∀ x ∈ axes, SmoothAt g_tor x)
    (hg_neck : ∀ (u : unitCircle) (s : ℝ), |s| < 3 / 2 * t →
      g_tor (u, circleParam s) = l4tdRawChart flipped σ (l4BodyPush_resCyl t (u, s)))
    (hg_outer : ∀ (s : ℝ), t < s → s < 1 - t → ∀ᶠ u in 𝓝 (1 : unitCircle),
      g_tor (u, circleParam s) = OAIBridge.kinkCoreRaw σ ((4 : ℝ) • l_sym.chart (u, circleParam s)))
    {γ_t : unitCircle → ℂ} {Φ_col : unitCircle × ℝ → ℂ}
    (hγ_eq_neck : ∀ s : ℝ, |s| < 3 / 2 * t → γ_t (circleParam s) = l4tdNeckCurve t s)
    (hγ_eq_outer : ∀ s : ℝ, t ≤ s → s ≤ 1 - t → γ_t (circleParam s) = l4tdOuterCurve r s)
    (hγ_sm : ∀ v, SmoothAt γ_t v)
    (hΦ_def : ∀ p : unitCircle × ℝ, Φ_col p =
      let s := argumentLift (-1 / 2) p.1
      let μ := l4tdCircleCutoff t p.1
      if |s| < t then
        μ • (l4tdPlaneProj (l4tdRawChart flipped σ
              (l4BodyPush_thickRes t ((1, s), toComplex (-p.2) 0))) - (3 / 4 : ℂ)) +
          (1 - μ) • ((1 - p.2) • γ_t p.1)
      else (1 - p.2) • γ_t p.1)
    (hΦ_in : ∀ s : ℝ,
      0 < (-deriv (fun u => (γ_t (circleParam u)).im) s) *
            deriv (fun d => (Φ_col (circleParam s, d)).re) 0 +
          deriv (fun u => (γ_t (circleParam u)).re) s *
            deriv (fun d => (Φ_col (circleParam s, d)).im) 0)
    {d₂_raw : ℂ → complexTwoSpace}
    (hd2_plane : ∀ z, d₂_raw z ∈ fsKinkTeardropPlane)
    (hd2_emb : EmbeddingOn d₂_raw closedUnitDisk)
    (hd2_germ : ∀ᶠ z in 𝓝ˢ unitCircleSet,
      d₂_raw z = l4tdPlaneEmb ((3 / 4 : ℂ) + Φ_col (radialDirection z, 1 - ‖z‖)))
    {r₀ : ℝ} (htr : 4 * t < r₀)
    (hχ_diffeo : DiffeoOn (l4tdRawChart flipped σ) (closedBall (0 : complexTwoSpace) r₀)) :
    ∃ (s_tor : twoTorus × ℂ → complexTwoSpace) (w₂_raw : ambientSelfMap),
      (∀ u : unitCircle, ThickeningAt s_tor g_tor (u, 1)) ∧
      (∀ v : unitCircle, ThickeningAt s_tor g_tor (1, v)) ∧
      (∀ᶠ z in 𝓝ˢ unitCircleSet,
        s_tor ((radialDirection z, 1), ((1 - ‖z‖ : ℝ) : ℂ)) =
          l4tdRawChart flipped σ (l4BodyPush_capParam t z)) ∧
      (∀ᶠ z in 𝓝ˢ unitCircleSet,
        s_tor ((1, radialDirection z), ((TorusFactor.second.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) =
          d₂_raw z) ∧
      (∀ z ∈ closedUnitDisk, ThickeningAt w₂_raw d₂_raw z) ∧
      NullhomotopicIn (isomorphismLocus ℂ ℂ)
        (fun v : unitCircle =>
          frameTransition (s_tor ∘ TorusFactor.second.outletCoordinates) w₂_raw v.val) := by
  have ht16 : t ≤ 1 / 16 := by linarith
  let ε : ℝ := l4tdFlipSign flipped
  let sσ : ℝ := l4tdKinkSign σ
  have hε_sq : ε * ε = 1 := by cases flipped <;> norm_num [ε, l4tdFlipSign]
  have hsσ_sq : sσ * sσ = 1 := by cases σ <;> norm_num [sσ, l4tdKinkSign]
  let n_out : complexTwoSpace := (0, toComplex 0 (ε * sσ))
  let s_tor : twoTorus × ℂ → complexTwoSpace := fun p =>
    let s := argumentLift (-1 / 2) p.1.2
    let μ := l4tdCircleCutoff t p.1.2
    if |s| < t then
      g_tor p.1 +
        μ • (l4tdRawChart flipped σ (l4BodyPush_thickRes t ((p.1.1, s), p.2)) - g_tor p.1) +
        (1 - μ) • (p.2.re • l4tdPlaneEmb (γ_t p.1.2) + p.2.im • n_out)
    else
      g_tor p.1 + (p.2.re • l4tdPlaneEmb (γ_t p.1.2) + p.2.im • n_out)
  let w₂_raw : ambientSelfMap := fun p =>
    d₂_raw p.1 + (toComplex (ε * p.2.re) 0, toComplex 0 (ε * sσ * p.2.im))
  -- 0. `s_tor (q, 0) = g_tor q` identically!
  have hs_zero : ∀ q : twoTorus, s_tor (q, 0) = g_tor q := fun q => by
    dsimp only [s_tor]
    split_ifs with hlt
    · have hgq : g_tor q = l4tdRawChart flipped σ (l4BodyPush_resCyl t (q.1, argumentLift (-1 / 2) q.2)) := by
        have h := hg_neck q.1 (argumentLift (-1 / 2) q.2) (by linarith)
        rwa [circleParam_argumentLift] at h
      rw [l4BodyPush_thickRes_zero, ← hgq, sub_self, smul_zero, add_zero]; simp
    · simp
  -- 1. Agreement on `|s| < t / 2` with `l4tdRawChart ∘ l4BodyPush_thickRes t`:
  have hs_near_first : ∀ (u : unitCircle),
      s_tor =ᶠ[𝓝 ((u, 1), (0 : ℂ))] fun p =>
        l4tdRawChart flipped σ (l4BodyPush_thickRes t ((p.1.1, argumentLift (-1 / 2) p.1.2), p.2)) := fun u => by
    have h1_ne : (1 : unitCircle) ≠ circleParam (-1 / 2) := fun he => by
      have := (circleParam_eq_of_close (show |(0 : ℝ) - (-1 / 2)| < 1 by norm_num)).mp
        (circleParam_zero.trans he)
      norm_num at this
    have harg0 : argumentLift (-1 / 2) (1 : unitCircle) = 0 := by
      rw [← circleParam_zero]; exact argumentLift_circleParam (by norm_num)
    have hcont : ContinuousAt (fun p : twoTorus × ℂ => |argumentLift (-1 / 2) p.1.2|) ((u, 1), 0) :=
      (ContinuousAt.comp (f := fun p : twoTorus × ℂ => p.1.2) (g := argumentLift (-1 / 2))
        (smoothAt_argumentLift h1_ne).continuousAt
        (continuous_snd.comp continuous_fst).continuousAt).abs
    filter_upwards [hcont.eventually (eventually_lt_nhds (by rw [harg0, abs_zero]; linarith : |argumentLift (-1 / 2) (1 : unitCircle)| < t / 2))]
      with p hp
    dsimp only [s_tor]
    rw [ite_eq_left (by linarith : |argumentLift (-1 / 2) p.1.2| < t),
      show l4tdCircleCutoff t p.1.2 = 1 from l4tdCutoffRaw_eq_one ht0 hp.le]
    simp
  have hs_thick_first : ∀ u : unitCircle, ThickeningAt s_tor g_tor (u, 1) := fun u => by
    have h1_ne : (1 : unitCircle) ≠ circleParam (-1 / 2) := fun he => by
      have := (circleParam_eq_of_close (show |(0 : ℝ) - (-1 / 2)| < 1 by norm_num)).mp
        (circleParam_zero.trans he)
      norm_num at this
    have harg0 : argumentLift (-1 / 2) (1 : unitCircle) = 0 := by
      rw [← circleParam_zero]; exact argumentLift_circleParam (by norm_num)
    let φ : twoTorus × ℂ → openCylinder × ℂ := fun p => ((p.1.1, argumentLift (-1 / 2) p.1.2), p.2)
    have hφ_ld : LocalDiffeoAt φ ((u, 1), 0) :=
      LocalDiffeoAt.prodMap (LocalDiffeoAt.prodMap (LocalDiffeoAt.id u) (localDiffeoAt_argumentLift h1_ne))
        (LocalDiffeoAt.id 0)
    have hball : l4BodyPush_resCyl t (u, 0) ∈ closedBall (0 : complexTwoSpace) r₀ :=
      mem_closedBall_zero_iff.mpr ((norm_l4BodyPush_resCyl_le ht0 _).trans (by simp; linarith))
    have htr_ld : LocalDiffeoAt (l4tdRawChart flipped σ ∘ l4BodyPush_thickRes t) ((u, 0), 0) :=
      (l4BodyPush_thickRes_thickening ht0 (u, 0)).localDiffeoAt.join
        (by rw [l4BodyPush_thickRes_zero]; exact hχ_diffeo.localDiffeoAt _ hball)
    have hφ0 : φ ((u, 1), 0) = ((u, 0), 0) := by simp [φ, harg0]
    have htr_ld' : LocalDiffeoAt (l4tdRawChart flipped σ ∘ l4BodyPush_thickRes t) (φ ((u, 1), 0)) :=
      hφ0.symm ▸ htr_ld
    exact ⟨(hφ_ld.join htr_ld').congrNear (hs_near_first u),
      Eventually.of_forall hs_zero⟩
  have hs_cap_first : ∀ᶠ z in 𝓝ˢ unitCircleSet,
      s_tor ((radialDirection z, 1), ((1 - ‖z‖ : ℝ) : ℂ)) =
        l4tdRawChart flipped σ (l4BodyPush_capParam t z) := by
    refine Eventually.of_forall fun z => ?_
    have harg0 : argumentLift (-1 / 2) (1 : unitCircle) = 0 := by
      rw [← circleParam_zero]; exact argumentLift_circleParam (by norm_num)
    dsimp only [s_tor]
    rw [harg0, abs_zero, ite_eq_left ht0,
      show l4tdCircleCutoff t 1 = 1 from by unfold l4tdCircleCutoff; rw [harg0]; exact l4tdCutoffRaw_eq_one ht0 (by simp; linarith)]
    simp [l4BodyPush_thickRes_eq_capParam]
  -- 2. Exact agreement on `(1, v)` with `l4tdPlaneEmb (3/4 + Φ_col (v, d))`!
  have hg_sec : ∀ v : unitCircle, g_tor (1, v) = l4tdPlaneEmb ((3 / 4 : ℂ) + γ_t v) := fun v => by
    obtain ⟨s, hs, rfl⟩ := circleParam_Ico (-1 / 2 : ℝ) v
    by_cases hlt : |s| < 3 / 2 * t
    · rw [hg_neck 1 s hlt, hγ_eq_neck s hlt]
      set ρ := l4BodyPush_convexAbs t s
      have hα : |(ρ + s) / 2| ≤ 1 / 4 := abs_le.mpr ⟨
        by linarith [(l4BodyPush_convexAbs_ge_abs ht0 s).1, neg_le_abs s],
        by nlinarith [l4BodyPush_convexAbs_upperBound ht0 s, l4BodyPush_c0_bounds.2, (abs_lt.mp hlt).2]⟩
      have hβ : |(ρ - s) / 2| ≤ 1 / 4 := abs_le.mpr ⟨
        by linarith [(l4BodyPush_convexAbs_ge_abs ht0 s).1, le_abs_self s],
        by nlinarith [l4BodyPush_convexAbs_upperBound ht0 s, l4BodyPush_c0_bounds.2, (abs_lt.mp hlt).1]⟩
      have hrc : l4BodyPush_resCyl t (1, s) = ((((ρ + s) / 2 + (ρ - s) / 2 : ℝ) : ℂ),
          (((ρ + s) / 2 - (ρ - s) / 2 : ℝ) : ℂ)) := by
        unfold l4BodyPush_resCyl; apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul, ρ] <;> ring
      rw [hrc, l4tdRawChart_bridge flipped σ hα hβ]
      unfold l4tdNeckCurve l4tdPlaneEmb; apply Prod.ext <;> apply Complex.ext <;> simp <;> ring
    · push Not at hlt
      let s' := if 0 ≤ s then s else s + 1
      have hcp : circleParam s = circleParam s' := by
        dsimp only [s']
        split_ifs
        · rfl
        · symm; rw [circleParam_add, circleParam_one, mul_one]
      have hs'_oo : t < s' ∧ s' < 1 - t := by
        dsimp only [s']; split_ifs with h0
        · rw [abs_of_nonneg h0] at hlt; exact ⟨by linarith, by linarith [hs.2]⟩
        · push Not at h0; rw [abs_of_neg h0] at hlt; exact ⟨by linarith [hs.1], by linarith⟩
      rw [hcp, (hg_outer s' hs'_oo.1 hs'_oo.2).self_of_nhds, hγ_eq_outer s' hs'_oo.1.le hs'_oo.2.le]
      have h01 : s' ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs'_oo.1], by linarith [hs'_oo.2]⟩
      have hch := (hl_near s' h01).self_of_nhds
      have hrp := (hr_inc s' h01).2
      set b := (1 - r s') / (1 + r s')
      have h4ch : (4 : ℝ) • l_sym.chart (1, circleParam s') = toComplex 0 b := by
        rw [hch]
        have hsr : r s' • (1 : unitCircle).val = (r s' : ℂ) := by simp [Complex.real_smul]
        rw [hsr, Complex.conj_ofReal, ite_self]
        have hq : ((1 : ℂ) - (r s' : ℂ)) / ((1 : ℂ) + (r s' : ℂ)) = (b : ℂ) := by dsimp only [b]; push_cast; rfl
        rw [hq]; apply Complex.ext <;> simp [Complex.real_smul]
      have hb2 : b ^ 2 ≤ 4 := by
        dsimp only [b]; rw [div_pow, div_le_iff₀ (by positivity : 0 < (1 + r s') ^ 2)]; nlinarith
      rw [h4ch, fsTeardrop_eq_kinkCoreRaw σ hb2]
      unfold l4tdOuterCurve l4tdPlaneEmb; apply Prod.ext <;> apply Complex.ext <;> simp [b]
  have hs_on_sec_real : ∀ (v : unitCircle) (d : ℝ), |d| < 1 / 2 →
      s_tor ((1, v), toComplex (-d) 0) = l4tdPlaneEmb ((3 / 4 : ℂ) + Φ_col (v, d)) := fun v d hd => by
    dsimp only [s_tor]; rw [hΦ_def, hg_sec v]; dsimp only
    split_ifs with hlt
    · set s := argumentLift (-1 / 2) v
      set ρ := l4BodyPush_convexAbs t s * (1 + d)
      have hρ_le : l4BodyPush_convexAbs t s ≤ 2 * t := by
        nlinarith [l4BodyPush_convexAbs_upperBound ht0 s, l4BodyPush_c0_bounds.2, hlt]
      have h1d : 0 < 1 + d ∧ 1 + d < 3 / 2 := ⟨by linarith [(abs_lt.mp hd).1], by linarith [(abs_lt.mp hd).2]⟩
      have hρ_b : 0 ≤ ρ ∧ ρ ≤ 3 * t := ⟨mul_nonneg (l4BodyPush_convexAbs_pos ht0 s).le h1d.1.le, by nlinarith⟩
      have hα : |(ρ + s) / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      have hβ : |(ρ - s) / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [(abs_lt.mp hlt).2], by linarith [(abs_lt.mp hlt).1]⟩
      set q := l4tdRawChart flipped σ (l4BodyPush_thickRes t ((1, s), toComplex (-d) 0))
      have htr_mem : q ∈ fsKinkTeardropPlane := by
        dsimp only [q]
        have heq : l4BodyPush_thickRes t ((1, s), toComplex (-d) 0) =
            ((((ρ + s) / 2 + (ρ - s) / 2 : ℝ) : ℂ), (((ρ + s) / 2 - (ρ - s) / 2 : ℝ) : ℂ)) := by
          unfold l4BodyPush_thickRes; apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul, ρ] <;> ring
        rw [heq, l4tdRawChart_bridge flipped σ hα hβ]; exact l4tdPlaneEmb_mem _
      change l4tdPlaneEmb ((3 / 4 : ℂ) + γ_t v) +
          l4tdCircleCutoff t v • (q - l4tdPlaneEmb ((3 / 4 : ℂ) + γ_t v)) +
          (1 - l4tdCircleCutoff t v) • ((toComplex (-d) 0).re • l4tdPlaneEmb (γ_t v) + (toComplex (-d) 0).im • n_out) =
        l4tdPlaneEmb ((3 / 4 : ℂ) +
          (l4tdCircleCutoff t v • (l4tdPlaneProj q - (3 / 4 : ℂ)) +
            (1 - l4tdCircleCutoff t v) • ((1 - d) • γ_t v)))
      apply Prod.ext <;> apply Complex.ext <;>
        simp [l4tdPlaneEmb, l4tdPlaneProj, Complex.real_smul, htr_mem.1, htr_mem.2] <;> ring
    · apply Prod.ext <;> apply Complex.ext <;> simp [l4tdPlaneEmb, Complex.real_smul] <;> ring
  have hs_cap_sec : ∀ᶠ z in 𝓝ˢ unitCircleSet,
      s_tor ((1, radialDirection z), ((TorusFactor.second.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) = d₂_raw z := by
    have hband : {z : ℂ | |1 - ‖z‖| < 1 / 2} ∈ 𝓝ˢ unitCircleSet :=
      (isOpen_lt (continuous_const.sub continuous_norm).abs continuous_const).mem_nhdsSet.mpr
        fun z hz => by rw [mem_unitCircleSet] at hz; change |1 - ‖z‖| < 1 / 2; rw [hz]; norm_num
    filter_upwards [hd2_germ, hband] with z hdz hz
    rw [hdz, show ((TorusFactor.second.signedDistance (1 - ‖z‖) : ℝ) : ℂ) = toComplex (-(1 - ‖z‖)) 0 by
      apply Complex.ext <;> simp [TorusFactor.signedDistance]]
    exact hs_on_sec_real (radialDirection z) (1 - ‖z‖) hz
  -- 3. Smoothness of `s_tor` near `((1, v), 0)` for every `v`:
  have hs_sm_sec : ∀ v : unitCircle, SmoothAt s_tor ((1, v), 0) := fun v => by
    by_cases hlt : |argumentLift (-1 / 2) v| < 7 / 8 * t
    · have hv_ne : v ≠ circleParam (-1 / 2) := fun he => by
        subst he
        rw [argumentLift_circleParam (show (-1 / 2 : ℝ) ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) by norm_num),
          abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)] at hlt; linarith
      have ha_sm := smoothAt_argumentLift hv_ne
      have hev : s_tor =ᶠ[𝓝 ((1, v), (0 : ℂ))] fun p : twoTorus × ℂ =>
          let s := argumentLift (-1 / 2) p.1.2
          let μ := l4tdCircleCutoff t p.1.2
          g_tor p.1 +
            μ • (l4tdRawChart flipped σ (l4BodyPush_thickRes t ((p.1.1, s), p.2)) - g_tor p.1) +
            (1 - μ) • (p.2.re • l4tdPlaneEmb (γ_t p.1.2) + p.2.im • n_out) := by
        filter_upwards [((ha_sm.continuousAt.comp
          (continuous_snd.continuousAt.comp continuous_fst.continuousAt)).abs).eventually
          (eventually_lt_nhds (by linarith : |argumentLift (-1 / 2) v| < t))] with p hp
        dsimp only [s_tor]; exact ite_eq_left hp
      have htr_mem : l4BodyPush_thickRes t ((1, argumentLift (-1 / 2) v), 0) ∈ closedBall (0 : complexTwoSpace) r₀ := by
        rw [l4BodyPush_thickRes_zero]
        exact mem_closedBall_zero_iff.mpr ((norm_l4BodyPush_resCyl_le ht0 _).trans (by linarith))
      have hρ_sm : ∀ x, SmoothAt (l4BodyPush_convexAbs t) x := fun x =>
        SmoothAt.of_contDiff (l4BodyPush_contDiff_convexAbs ht0)
      have hg_at : SmoothAt (fun p : twoTorus × ℂ => g_tor p.1) ((1, v), 0) :=
        (SmoothAt.fst _).thenComp (hg_sm (1, v) (Or.inl rfl))
      have hμ_at : SmoothAt (fun p : twoTorus × ℂ => l4tdCircleCutoff t p.1.2) ((1, v), 0) :=
        ((SmoothAt.fst ((1, v), (0 : ℂ))).thenComp (SmoothAt.snd (1, v))).thenComp
          (l4tdCircleCutoff_smoothAt ht0 ht16 v)
      have hγ_at : SmoothAt (fun p : twoTorus × ℂ => l4tdPlaneEmb (γ_t p.1.2)) ((1, v), 0) :=
        (((SmoothAt.fst ((1, v), (0 : ℂ))).thenComp (SmoothAt.snd (1, v))).thenComp (hγ_sm v)).thenComp
          (SmoothAt.of_contDiff contDiff_l4tdPlaneEmb)
      have htr_at : SmoothAt (fun p : twoTorus × ℂ =>
          l4BodyPush_thickRes t ((p.1.1, argumentLift (-1 / 2) p.1.2), p.2)) ((1, v), 0) := by
        unfold l4BodyPush_thickRes; fun_prop
      have hch_at := htr_at.thenComp (hχ_diffeo.localDiffeoAt _ htr_mem).smoothAt
      have hre_at : SmoothAt (fun p : twoTorus × ℂ => p.2.re) ((1, v), 0) :=
        (SmoothAt.snd ((1, v), (0 : ℂ))).thenComp (SmoothAt.of_contDiff Complex.reCLM.contDiff)
      have him_at : SmoothAt (fun p : twoTorus × ℂ => p.2.im) ((1, v), 0) :=
        (SmoothAt.snd ((1, v), (0 : ℂ))).thenComp (SmoothAt.of_contDiff Complex.imCLM.contDiff)
      exact ((hg_at.add (hμ_at.smul (hch_at.sub hg_at))).add
          (((SmoothAt.const ((1, v), (0 : ℂ)) (1 : ℝ)).sub hμ_at).smul
            ((hre_at.smul hγ_at).add (him_at.smul (SmoothAt.const ((1, v), (0 : ℂ)) n_out))))).congrOfEqOnNhd
        hev
    · push Not at hlt
      have hμ0 : l4tdCircleCutoff t =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
        have hop : IsOpen {w : unitCircle | w ∉ circleParam '' Icc (-(3 / 4 * t)) (3 / 4 * t)} :=
          (isCompact_Icc.image (continuous_iff_continuousAt.mpr fun s => (smoothAt_circleParam s).continuousAt)).isClosed.isOpen_compl
        refine Filter.eventually_of_mem (hop.mem_nhds ?_) fun w hw => ?_
        · rintro ⟨s, hs, hse⟩
          have heq : argumentLift (-1 / 2) v = s := by
            rw [← hse]; exact argumentLift_circleParam ⟨by linarith [hs.1], by linarith [hs.2]⟩
          rw [heq] at hlt; linarith [abs_le.mpr hs]
        · have hnot : ¬ (|argumentLift (-1 / 2) w| ≤ 3 / 4 * t) := fun hab => by
            rcases abs_le.mp hab with ⟨h1, h2⟩
            exact hw ⟨argumentLift (-1 / 2) w, ⟨h1, h2⟩, circleParam_argumentLift (-1 / 2) w⟩
          push Not at hnot; exact l4tdCutoffRaw_eq_zero ht0 hnot.le
      have hev : s_tor =ᶠ[𝓝 ((1, v), (0 : ℂ))] fun p : twoTorus × ℂ =>
          g_tor p.1 + (p.2.re • l4tdPlaneEmb (γ_t p.1.2) + p.2.im • n_out) := by
        filter_upwards [((continuous_snd.comp continuous_fst : Continuous fun p : twoTorus × ℂ => p.1.2).continuousAt).eventually hμ0] with p hp
        change l4tdCircleCutoff t p.1.2 = 0 at hp
        dsimp only [s_tor]
        split_ifs
        · rw [hp]; simp
        · rfl
      have hg_at : SmoothAt (fun p : twoTorus × ℂ => g_tor p.1) ((1, v), 0) :=
        (SmoothAt.fst ((1, v), (0 : ℂ))).thenComp (hg_sm (1, v) (Or.inl rfl))
      have hγ_at : SmoothAt (fun p : twoTorus × ℂ => l4tdPlaneEmb (γ_t p.1.2)) ((1, v), 0) :=
        (((SmoothAt.fst ((1, v), (0 : ℂ))).thenComp (SmoothAt.snd (1, v))).thenComp (hγ_sm v)).thenComp
          (SmoothAt.of_contDiff contDiff_l4tdPlaneEmb)
      have hre_at : SmoothAt (fun p : twoTorus × ℂ => p.2.re) ((1, v), 0) :=
        (SmoothAt.snd ((1, v), (0 : ℂ))).thenComp (SmoothAt.of_contDiff Complex.reCLM.contDiff)
      have him_at : SmoothAt (fun p : twoTorus × ℂ => p.2.im) ((1, v), 0) :=
        (SmoothAt.snd ((1, v), (0 : ℂ))).thenComp (SmoothAt.of_contDiff Complex.imCLM.contDiff)
      exact (hg_at.add ((hre_at.smul hγ_at).add (him_at.smul (SmoothAt.const ((1, v), (0 : ℂ)) n_out)))).congrOfEqOnNhd
        hev
  -- 4. Exact normal-plane partial derivatives `(vθ, vb)` of `s_tor` at `((1, v), 0)`!
  have hnorm_derivs : ∀ v : unitCircle,
      ∃ (vθ vb : complexTwoSpace),
        HasDerivAt (fun θ : ℝ => s_tor ((circleParam θ, v), 0)) vθ 0 ∧
        HasDerivAt (fun b : ℝ => s_tor ((1, v), toComplex 0 b)) vb 0 ∧
        vθ ∈ fsKinkNormalPlane ∧ vb ∈ fsKinkNormalPlane ∧
        0 < ε * vθ.1.re ∧
        0 < sσ * (vθ.1.re * vb.2.im - vθ.2.im * vb.1.re) := by
    intro v
    obtain ⟨s, hs, rfl⟩ := circleParam_Ico (-1 / 2 : ℝ) v
    have hs_arg : argumentLift (-1 / 2) (circleParam s) = s := argumentLift_circleParam hs
    have hcp_d : HasDerivAt (fun θ : ℝ => (circleParam θ).val) ((2 * Real.pi : ℝ) • Complex.I) 0 := by
      have hfun : (fun θ : ℝ => (circleParam θ).val) =
          fun θ => Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) := funext circleParam_val
      rw [hfun]
      have hlin : HasDerivAt (fun θ : ℝ => ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)
          (((2 * Real.pi : ℝ) : ℂ) * Complex.I) 0 := by
        have h1 : HasDerivAt (fun θ : ℝ => (2 * Real.pi * θ : ℝ)) (2 * Real.pi) 0 :=
          ((hasDerivAt_id 0).const_mul (2 * Real.pi)).congr_deriv (by ring)
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).mul_const Complex.I
      simpa [Complex.real_smul] using hlin.cexp
    by_cases hlt : |s| < t
    · set ρ := l4BodyPush_convexAbs t s
      set α := (ρ + s) / 2
      set β := (ρ - s) / 2
      have hρ_pos : 0 < ρ := l4BodyPush_convexAbs_pos ht0 s
      have hα_nn : 0 ≤ α := by dsimp only [α, ρ]; linarith [(l4BodyPush_convexAbs_ge_abs ht0 s).1, neg_le_abs s]
      have hβ_nn : 0 ≤ β := by dsimp only [β, ρ]; linarith [(l4BodyPush_convexAbs_ge_abs ht0 s).1, le_abs_self s]
      have hα_lt : α < 1 / 4 := by dsimp only [α, ρ]; nlinarith [l4BodyPush_convexAbs_upperBound ht0 s, l4BodyPush_c0_bounds.2, (abs_lt.mp hlt).2]
      have hβ_lt : β < 1 / 4 := by dsimp only [β, ρ]; nlinarith [l4BodyPush_convexAbs_upperBound ht0 s, l4BodyPush_c0_bounds.2, (abs_lt.mp hlt).1]
      have hα4 : |α| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, hα_lt.le⟩
      have hβ4 : |β| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, hβ_lt.le⟩
      set p₁ : ℝ := 2 / (1 + α) ^ 2
      set p₂ : ℝ := (1 - α ^ 2) / ((1 + α) ^ 2 * (1 + α ^ 2))
      set q₁ : ℝ := 2 / (1 + β) ^ 2
      set q₂ : ℝ := (1 - β ^ 2) / ((1 + β) ^ 2 * (1 + β ^ 2))
      let P : complexTwoSpace := (toComplex p₁ 0, toComplex 0 (sσ * p₂))
      let Q : complexTwoSpace := (toComplex q₁ 0, toComplex 0 (-(sσ * q₂)))
      have hP_d : fderiv ℝ (fsKinkBranchPos σ) (α : ℂ) Complex.I = P := by
        have hcd := ((contDiffOn_fsKinkBranchPos σ).contDiffAt
          (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ⟨by linarith, hα_lt⟩))).differentiableAt (by simp)
        have hline : HasDerivAt (fun η : ℝ => toComplex α η) Complex.I 0 :=
          (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
            ((hasDerivAt_const 0 α).prodMk (hasDerivAt_id 0))).congr_deriv (by apply Complex.ext <;> simp)
        have h0 : toComplex α 0 = (α : ℂ) := by apply Complex.ext <;> simp
        have h1 := (h0 ▸ hcd.hasFDerivAt).comp_hasDerivAt 0 hline
        have heq := h1.unique (l4td_hasDerivAt_branchPos_im σ hα4)
        rw [h0] at heq; simpa [P, p₁, p₂, sσ, mul_div_assoc] using heq
      have hQ_d : fderiv ℝ (fsKinkBranchNeg σ) (β : ℂ) Complex.I = Q := by
        have hcd := ((contDiffOn_fsKinkBranchNeg σ).contDiffAt
          (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ⟨by linarith, hβ_lt⟩))).differentiableAt (by simp)
        have hline : HasDerivAt (fun η : ℝ => toComplex β η) Complex.I 0 :=
          (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
            ((hasDerivAt_const 0 β).prodMk (hasDerivAt_id 0))).congr_deriv (by apply Complex.ext <;> simp)
        have h0 : toComplex β 0 = (β : ℂ) := by apply Complex.ext <;> simp
        have h1 := (h0 ▸ hcd.hasFDerivAt).comp_hasDerivAt 0 hline
        have heq := h1.unique (l4td_hasDerivAt_branchNeg_im σ hβ4)
        rw [h0] at heq; simpa [Q, q₁, q₂, sσ, mul_div_assoc] using heq
      have hflip_cp : HasDerivAt (fun θ : ℝ => if flipped then starRingEnd ℂ (circleParam θ).val else (circleParam θ).val)
          ((2 * Real.pi * ε : ℝ) • Complex.I) 0 := by
        cases flipped
        · simpa [ε, l4tdFlipSign] using hcp_d
        · refine (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hcp_d).congr_deriv ?_
          apply Complex.ext <;> simp [ε, l4tdFlipSign, Complex.real_smul]
      have hP_fd := ((contDiffOn_fsKinkBranchPos σ).contDiffAt
        (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ⟨by linarith, hα_lt⟩))).differentiableAt (by simp) |>.hasFDerivAt
      have hQ_fd := ((contDiffOn_fsKinkBranchNeg σ).contDiffAt
        (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ⟨by linarith, hβ_lt⟩))).differentiableAt (by simp) |>.hasFDerivAt
      let vθ : complexTwoSpace := (2 * Real.pi * ε) • (α • P + β • Q)
      let vb_neck : complexTwoSpace := (ε / 2) • (P - Q)
      set μ := l4tdCircleCutoff t (circleParam s)
      let vb : complexTwoSpace := μ • vb_neck + (1 - μ) • n_out
      have hvθ_d : HasDerivAt (fun θ : ℝ => s_tor ((circleParam θ, circleParam s), 0)) vθ 0 := by
        have hfun : (fun θ : ℝ => s_tor ((circleParam θ, circleParam s), 0)) = fun θ =>
            let u' := if flipped then starRingEnd ℂ (circleParam θ).val else (circleParam θ).val
            let a := fsKinkBranchPos σ (α • u')
            let b := fsKinkBranchNeg σ (β • u')
            (a.1 + b.1, a.2 + b.2 - (1 / 2 : ℂ)) := funext fun θ => by
          rw [hs_zero, hg_neck _ s (by linarith)]
          unfold l4tdRawChart fsKinkSymChart l4tdConjFlip l4BodyPush_resCyl
          cases flipped <;> dsimp only <;>
            (congr 2 <;> apply Complex.ext <;> simp [Complex.real_smul, α, β, ρ] <;> ring)
        rw [hfun]
        have hu0 : (if flipped then starRingEnd ℂ (circleParam 0).val else (circleParam 0).val) = 1 := by
          cases flipped <;> simp
        have hα0 : α • (if flipped then starRingEnd ℂ (circleParam 0).val else (circleParam 0).val) = (α : ℂ) := by
          rw [hu0]; simp [Complex.real_smul]
        have hβ0 : β • (if flipped then starRingEnd ℂ (circleParam 0).val else (circleParam 0).val) = (β : ℂ) := by
          rw [hu0]; simp [Complex.real_smul]
        have ha_d := (hα0 ▸ hP_fd).comp_hasDerivAt 0 (hflip_cp.const_smul α)
        have hb_d := (hβ0 ▸ hQ_fd).comp_hasDerivAt 0 (hflip_cp.const_smul β)
        have hcomb := (((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 ha_d).add
          ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hb_d)).prodMk
          ((((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 ha_d).add
            ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hb_d)).sub_const (1 / 2 : ℂ))
        refine hcomb.congr_deriv ?_
        rw [hα0, hβ0, smul_smul, smul_smul]
        simp only [map_smul, hP_d, hQ_d]
        apply Prod.ext <;> apply Complex.ext <;> simp [vθ, Complex.real_smul] <;> ring
      have hvb_neck_d : HasDerivAt (fun b : ℝ =>
          l4tdRawChart flipped σ (l4BodyPush_thickRes t ((1, s), toComplex 0 b))) vb_neck 0 := by
        have hfun : (fun b : ℝ => l4tdRawChart flipped σ (l4BodyPush_thickRes t ((1, s), toComplex 0 b))) =
            fun b =>
              let a := fsKinkBranchPos σ (toComplex α (ε / 2 * b))
              let c := fsKinkBranchNeg σ (toComplex β (-(ε / 2) * b))
              (a.1 + c.1, a.2 + c.2 - (1 / 2 : ℂ)) := funext fun b => by
          unfold l4tdRawChart fsKinkSymChart l4tdConjFlip l4BodyPush_thickRes
          have h1arg : ((if flipped = true then
              ((starRingEnd ℂ) ((ρ * (1 - (toComplex 0 b).re)) • (1 : unitCircle).val),
               (starRingEnd ℂ) (toComplex s (toComplex 0 b).im * (1 : unitCircle).val))
            else
              ((ρ * (1 - (toComplex 0 b).re)) • (1 : unitCircle).val,
               toComplex s (toComplex 0 b).im * (1 : unitCircle).val)).1 +
            (if flipped = true then
              ((starRingEnd ℂ) ((ρ * (1 - (toComplex 0 b).re)) • (1 : unitCircle).val),
               (starRingEnd ℂ) (toComplex s (toComplex 0 b).im * (1 : unitCircle).val))
            else
              ((ρ * (1 - (toComplex 0 b).re)) • (1 : unitCircle).val,
               toComplex s (toComplex 0 b).im * (1 : unitCircle).val)).2) / 2 =
            toComplex α (ε / 2 * b) := by
            cases flipped <;> apply Complex.ext <;> simp [ε, l4tdFlipSign, Complex.real_smul, α] <;> ring
          have h2arg : ((if flipped = true then
              ((starRingEnd ℂ) ((ρ * (1 - (toComplex 0 b).re)) • (1 : unitCircle).val),
               (starRingEnd ℂ) (toComplex s (toComplex 0 b).im * (1 : unitCircle).val))
            else
              ((ρ * (1 - (toComplex 0 b).re)) • (1 : unitCircle).val,
               toComplex s (toComplex 0 b).im * (1 : unitCircle).val)).1 -
            (if flipped = true then
              ((starRingEnd ℂ) ((ρ * (1 - (toComplex 0 b).re)) • (1 : unitCircle).val),
               (starRingEnd ℂ) (toComplex s (toComplex 0 b).im * (1 : unitCircle).val))
            else
              ((ρ * (1 - (toComplex 0 b).re)) • (1 : unitCircle).val,
               toComplex s (toComplex 0 b).im * (1 : unitCircle).val)).2) / 2 =
            toComplex β (-(ε / 2) * b) := by
            cases flipped <;> apply Complex.ext <;> simp [ε, l4tdFlipSign, Complex.real_smul, β] <;> ring
          dsimp only [ρ] at h1arg h2arg ⊢
          rw [h1arg, h2arg]
        rw [hfun]
        have h1 : HasDerivAt (fun b : ℝ => toComplex α (ε / 2 * b)) ((ε / 2 : ℝ) • Complex.I) 0 :=
          (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
            ((hasDerivAt_const 0 α).prodMk (((hasDerivAt_id 0).const_mul (ε / 2)).congr_deriv (mul_one _)))).congr_deriv
            (by apply Complex.ext <;> simp [Complex.real_smul])
        have h2 : HasDerivAt (fun b : ℝ => toComplex β (-(ε / 2) * b)) ((-(ε / 2) : ℝ) • Complex.I) 0 :=
          (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
            ((hasDerivAt_const 0 β).prodMk (((hasDerivAt_id 0).const_mul (-(ε / 2))).congr_deriv (mul_one _)))).congr_deriv
            (by apply Complex.ext <;> simp [Complex.real_smul])
        have hα0 : toComplex α (ε / 2 * 0) = (α : ℂ) := by apply Complex.ext <;> simp
        have hβ0 : toComplex β (-(ε / 2) * 0) = (β : ℂ) := by apply Complex.ext <;> simp
        have ha_d := (hα0 ▸ hP_fd).comp_hasDerivAt 0 h1
        have hb_d := (hβ0 ▸ hQ_fd).comp_hasDerivAt 0 h2
        have hcomb := (((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 ha_d).add
          ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hb_d)).prodMk
          ((((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 ha_d).add
            ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hb_d)).sub_const (1 / 2 : ℂ))
        refine hcomb.congr_deriv ?_
        rw [hα0, hβ0]
        simp only [map_smul, hP_d, hQ_d]
        apply Prod.ext <;> apply Complex.ext <;> simp [vb_neck, Complex.real_smul] <;> ring
      have hvb_d : HasDerivAt (fun b : ℝ => s_tor ((1, circleParam s), toComplex 0 b)) vb 0 := by
        have hfun : (fun b : ℝ => s_tor ((1, circleParam s), toComplex 0 b)) = fun b =>
            g_tor (1, circleParam s) +
              μ • (l4tdRawChart flipped σ (l4BodyPush_thickRes t ((1, s), toComplex 0 b)) -
                    g_tor (1, circleParam s)) +
              (1 - μ) • (b • n_out) := funext fun b => by
          dsimp only [s_tor]; rw [hs_arg, ite_eq_left hlt]; simp [μ]
        rw [hfun]
        have ht1 := ((hvb_neck_d.sub_const (g_tor (1, circleParam s))).const_smul μ).const_add (g_tor (1, circleParam s))
        have ht2 := (((hasDerivAt_id (0 : ℝ)).smul_const n_out).congr_deriv (one_smul ℝ _)).const_smul (1 - μ)
        exact ht1.add ht2
      have hp1 : 0 < p₁ := by dsimp only [p₁]; positivity
      have hp2 : 0 < p₂ := by dsimp only [p₂]; exact div_pos (by nlinarith) (by positivity)
      have hq1 : 0 < q₁ := by dsimp only [q₁]; positivity
      have hq2 : 0 < q₂ := by dsimp only [q₂]; exact div_pos (by nlinarith) (by positivity)
      have hvθ_re_pos : 0 < ε * vθ.1.re := by
        have heq : ε * vθ.1.re = 2 * Real.pi * (ε * ε) * (α * p₁ + β * q₁) := by
          simp [vθ, P, Q, Complex.real_smul]; ring
        rw [heq, hε_sq, mul_one]
        apply mul_pos (by positivity)
        have hsum : α + β = ρ := by dsimp only [α, β]; ring
        rcases hα_nn.eq_or_lt with h0 | hp
        · rw [← h0, zero_mul, zero_add]; exact mul_pos (by linarith) hq1
        · nlinarith [mul_pos hp hp1, mul_nonneg hβ_nn hq1.le]
      have hdet_neck : 0 < sσ * (vθ.1.re * vb_neck.2.im - vθ.2.im * vb_neck.1.re) := by
        have heq : sσ * (vθ.1.re * vb_neck.2.im - vθ.2.im * vb_neck.1.re) =
            Real.pi * (ε * ε) * (sσ * sσ) * (α + β) * (p₁ * q₂ + p₂ * q₁) := by
          simp [vθ, vb_neck, P, Q, Complex.real_smul]; ring
        rw [heq, hε_sq, hsσ_sq, mul_one, mul_one, show α + β = ρ by dsimp only [α, β]; ring]
        exact mul_pos (mul_pos Real.pi_pos hρ_pos) (by positivity)
      have hdet_out : 0 < sσ * (vθ.1.re * n_out.2.im - vθ.2.im * n_out.1.re) := by
        have heq : sσ * (vθ.1.re * n_out.2.im - vθ.2.im * n_out.1.re) = (sσ * sσ) * (ε * vθ.1.re) := by
          simp [n_out]; ring
        rw [heq, hsσ_sq, one_mul]; exact hvθ_re_pos
      have hμ_b := l4tdCutoffRaw_bounds t (argumentLift (-1 / 2) (circleParam s))
      refine ⟨vθ, vb, hvθ_d, hvb_d,
        ⟨by simp only [vθ, P, Q, Prod.smul_fst, Prod.fst_add, Complex.real_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, toComplex_im, mul_zero, zero_mul, add_zero],
         by simp only [vθ, P, Q, Prod.smul_snd, Prod.snd_add, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, toComplex_re, mul_zero, zero_mul, sub_zero, add_zero]⟩,
        ⟨by simp only [vb, vb_neck, P, Q, n_out, Prod.fst_add, Prod.fst_sub, Prod.smul_fst,
              Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.sub_im, toComplex_im, mul_zero, zero_mul, sub_zero, add_zero],
         by simp only [vb, vb_neck, P, Q, n_out, Prod.snd_add, Prod.snd_sub, Prod.smul_snd,
              Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
              Complex.sub_re, toComplex_re, mul_zero, zero_mul, sub_zero, add_zero]⟩,
        hvθ_re_pos, ?_⟩
      have hlin : sσ * (vθ.1.re * vb.2.im - vθ.2.im * vb.1.re) =
          μ * (sσ * (vθ.1.re * vb_neck.2.im - vθ.2.im * vb_neck.1.re)) +
            (1 - μ) * (sσ * (vθ.1.re * n_out.2.im - vθ.2.im * n_out.1.re)) := by
        simp [vb, Complex.real_smul]; ring
      change 0 ≤ μ ∧ μ ≤ 1 at hμ_b
      rw [hlin]
      rcases hμ_b.1.eq_or_lt with h0 | hp
      · rw [← h0]; linarith
      · linarith [mul_pos hp hdet_neck, mul_nonneg (sub_nonneg.mpr hμ_b.2) hdet_out.le]
    · push Not at hlt
      let s' := if 0 ≤ s then s else s + 1
      have hcp : circleParam s = circleParam s' := by
        dsimp only [s']
        split_ifs
        · rfl
        · symm; rw [circleParam_add, circleParam_one, mul_one]
      have hs'_ge : t ≤ s' ∧ s' ≤ 1 - t := by
        dsimp only [s']; split_ifs with h0
        · rw [abs_of_nonneg h0] at hlt; exact ⟨hlt, by linarith [hs.2]⟩
        · push Not at h0; rw [abs_of_neg h0] at hlt; exact ⟨by linarith [hs.1], by linarith⟩
      -- Note `|s| ≥ t > 3/4 * t`, so `μ = 0` and `s_tor ((1, v), i b) = g_tor (1, v) + b • n_out`!
      have hμ0 : l4tdCircleCutoff t (circleParam s) = 0 := by
        unfold l4tdCircleCutoff; rw [hs_arg]; exact l4tdCutoffRaw_eq_zero ht0 (by linarith)
      have hvb_d : HasDerivAt (fun b : ℝ => s_tor ((1, circleParam s), toComplex 0 b)) n_out 0 := by
        have hfun : (fun b : ℝ => s_tor ((1, circleParam s), toComplex 0 b)) =
            fun b => g_tor (1, circleParam s) + b • n_out := funext fun b => by
          dsimp only [s_tor]; rw [hs_arg, ite_eq_right (not_lt.mpr hlt)]; simp
        rw [hfun]
        exact (((hasDerivAt_id (0 : ℝ)).smul_const n_out).congr_deriv (one_smul ℝ _)).const_add _
      have hs'_01 : s' ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs'_ge.1], by linarith [hs'_ge.2]⟩
      have hrp : 0 < r s' := (hr_inc s' hs'_01).2
      set rs := r s'
      set b₀ := (1 - rs) / (1 + rs)
      have h1rs : (1 : ℝ) + rs ≠ 0 := by linarith
      have h1rsc : (1 : ℂ) + (rs : ℂ) ≠ 0 := by exact_mod_cast h1rs
      have hb0_2 : b₀ ^ 2 < 4 := by
        dsimp only [b₀]; rw [div_pow, div_lt_iff₀ (by positivity : 0 < (1 + rs) ^ 2)]; nlinarith
      let c_fac : ℝ := 4 * Real.pi * ε * rs / (1 + rs) ^ 2
      let vθ : complexTwoSpace := (toComplex c_fac 0, toComplex 0 (c_fac * sσ * b₀ / (b₀ ^ 2 + 1)))
      have hvθ_d : HasDerivAt (fun θ : ℝ => s_tor ((circleParam θ, circleParam s), 0)) vθ 0 := by
        -- On `s' ∈ (t, 1-t)` use `hg_outer`; on `s' = t` or `1-t` `g_tor` ALSO equals `kinkCoreRaw (4 • l_sym.chart)`!
        have hev_g : (fun θ : ℝ => s_tor ((circleParam θ, circleParam s), 0)) =ᶠ[𝓝 (0 : ℝ)]
            fun θ => OAIBridge.kinkCoreRaw σ (Complex.I *
              ((1 - (if flipped then starRingEnd ℂ (rs • (circleParam θ).val) else rs • (circleParam θ).val)) /
               (1 + (if flipped then starRingEnd ℂ (rs • (circleParam θ).val) else rs • (circleParam θ).val)))) := by
          have hcp0 : Tendsto circleParam (𝓝 (0 : ℝ)) (𝓝 (1 : unitCircle)) := by
            simpa [circleParam_zero] using (smoothAt_circleParam 0).continuousAt.tendsto
          rcases hs'_ge.1.eq_or_lt with hst | hst
          · -- `s' = t`, so `|s| = t < 3/2 * t`, `l4BodyPush_resCyl t = resolutionCylinder 0`!
            have hs_eq : s = t := by
              dsimp only [s'] at hst; split_ifs at hst with h0
              · exact hst.symm
              · linarith [hs.1]
            filter_upwards [hcp0.eventually (hl_near s' hs'_01)] with θ hθ
            rw [hs_zero, hg_neck _ s (by rw [hs_eq, abs_of_pos ht0]; linarith),
              l4BodyPush_resCyl_of_cone ht0 (by rw [hs_eq, abs_of_pos ht0])]
            unfold l4tdRawChart
            have hcf : l4tdConjFlip flipped (resolutionCylinder 0 (circleParam θ, s)) =
                resolutionCylinder 0 ((if flipped then ⟨starRingEnd ℂ (circleParam θ).val, by simp⟩ else circleParam θ), s) := by
              unfold resolutionCylinder smoothedAbs l4tdConjFlip; rw [dite_eq_right (lt_irrefl 0)]
              cases flipped <;> simp [Complex.real_smul]
            rw [hcf, fsKinkSymChart_cone_pos σ _ (by linarith : 0 ≤ s)]
            unfold fsKinkBranchPos; rw [three_mul_fsMobiusPos]
            have hrst : rs = t := by
              -- Since `s' = t = s`, `l4tdNeckCurve t t = l4tdOuterCurve r t`, and `fsTeardropX/Y` determines `b₀` and `rs`!
              have hxy : l4tdNeckCurve t t = l4tdOuterCurve r t := by
                have h1 : l4tdNeckCurve t t = γ_t (circleParam s) := by
                  rw [hγ_eq_neck s (by rw [hs_eq, abs_of_pos ht0]; linarith), hs_eq]
                rw [h1, hcp, hγ_eq_outer s' hs'_ge.1 hs'_ge.2, ← hst]
              have hx := congrArg Complex.re hxy
              have hy := congrArg Complex.im hxy
              have hρt : l4BodyPush_convexAbs t t = t := by
                rw [l4BodyPush_convexAbs_agreesOutside ht0 (by rw [abs_of_pos ht0]), abs_of_pos ht0]
              simp only [l4tdNeckCurve, l4tdOuterCurve, toComplex_re, toComplex_im, hρt] at hx hy
              rw [show (t + t) / 2 = t by ring, show (t - t) / 2 = 0 by ring] at hx hy
              have hbt : (1 - t) / (1 + t) = b₀ := by
                have h1t : 1 + t ≠ 0 := by linarith
                have hxm := l4BodyPush_fsTeardropX_mobius h1t
                have hym := l4BodyPush_fsTeardropY_mobius h1t
                have hxeq : fsTeardropX ((1 - t) / (1 + t)) = fsTeardropX b₀ := by
                  dsimp only [b₀, rs]; rw [← hst, hxm]; unfold fsBridgeX at hx; linarith
                have hyeq : fsTeardropY ((1 - t) / (1 + t)) = fsTeardropY b₀ := by
                  dsimp only [b₀, rs]; rw [← hst, hym]; unfold fsBridgeY at hy; linarith
                have hsq : ((1 - t) / (1 + t)) ^ 2 = b₀ ^ 2 := by
                  unfold fsTeardropX at hxeq
                  have h1 : 0 < ((1 - t) / (1 + t)) ^ 2 + 1 := by positivity
                  have h2 : 0 < b₀ ^ 2 + 1 := by positivity
                  rw [div_eq_div_iff h1.ne' h2.ne'] at hxeq; linarith
                have hlt1 : b₀ ^ 2 < 1 := by
                  dsimp only [b₀]; rw [div_pow, div_lt_iff₀ (by positivity)]; nlinarith
                unfold fsTeardropY at hyeq; rw [hsq] at hyeq
                have hne : (b₀ ^ 2 - 1) / (b₀ ^ 2 + 1) ≠ 0 :=
                  div_ne_zero (by linarith) (by positivity)
                have hm : (1 - t) / (1 + t) * ((b₀ ^ 2 - 1) / (b₀ ^ 2 + 1)) = b₀ * ((b₀ ^ 2 - 1) / (b₀ ^ 2 + 1)) := by
                  rwa [mul_div_assoc, mul_div_assoc] at hyeq
                exact mul_right_cancel₀ hne hm
              dsimp only [b₀] at hbt
              rw [div_eq_div_iff (by linarith : 1 + t ≠ 0) h1rs] at hbt; linarith
            rw [hrst, hs_eq]; cases flipped <;> simp [Complex.real_smul, mul_div_assoc]
          · rcases hs'_ge.2.eq_or_lt with hs1t | hs1t
            · -- `s' = 1 - t`, so `s = -t`!
              have hs_eq : s = -t := by
                dsimp only [s'] at hs1t; split_ifs at hs1t with h0
                · linarith [hs.2]
                · linarith
              filter_upwards [hcp0.eventually (hl_near s' hs'_01)] with θ _
              rw [hs_zero, hg_neck _ s (by rw [hs_eq, abs_neg, abs_of_pos ht0]; linarith),
                l4BodyPush_resCyl_of_cone ht0 (by rw [hs_eq, abs_neg, abs_of_pos ht0])]
              unfold l4tdRawChart
              have hcf : l4tdConjFlip flipped (resolutionCylinder 0 (circleParam θ, s)) =
                  resolutionCylinder 0 ((if flipped then ⟨starRingEnd ℂ (circleParam θ).val, by simp⟩ else circleParam θ), s) := by
                unfold resolutionCylinder smoothedAbs l4tdConjFlip; rw [dite_eq_right (lt_irrefl 0)]
                cases flipped <;> simp [Complex.real_smul]
              rw [hcf, fsKinkSymChart_cone_neg σ _ (by linarith : s ≤ 0)]
              unfold fsKinkBranchNeg; rw [three_mul_fsMobiusNeg]
              have hrst : rs = t⁻¹ := by
                have hxy : l4tdNeckCurve t (-t) = l4tdOuterCurve r (1 - t) := by
                  rw [← hs_eq, ← hγ_eq_neck s (by rw [hs_eq, abs_neg, abs_of_pos ht0]; linarith), hcp, ← hs1t,
                    hγ_eq_outer s' hs'_ge.1 hs'_ge.2]
                have hx := congrArg Complex.re hxy
                have hy := congrArg Complex.im hxy
                have hρt : l4BodyPush_convexAbs t (-t) = t := by
                  rw [l4BodyPush_convexAbs_agreesOutside ht0 (by rw [abs_neg, abs_of_pos ht0]), abs_neg, abs_of_pos ht0]
                simp only [l4tdNeckCurve, l4tdOuterCurve, toComplex_re, toComplex_im, hρt] at hx hy
                rw [show (t + -t) / 2 = 0 by ring, show (t - -t) / 2 = t by ring] at hx hy
                have hbt : -((1 - t) / (1 + t)) = b₀ := by
                  have h1t : 1 + t ≠ 0 := by linarith
                  have hxm := l4BodyPush_fsTeardropX_mobius h1t
                  have hym := l4BodyPush_fsTeardropY_mobius h1t
                  have hxeq : fsTeardropX (-((1 - t) / (1 + t))) = fsTeardropX b₀ := by
                    dsimp only [b₀, rs]; rw [hs1t, show fsTeardropX (-((1 - t) / (1 + t))) = fsTeardropX ((1 - t) / (1 + t)) by unfold fsTeardropX; ring, hxm]
                    unfold fsBridgeX at hx; linarith
                  have hyeq : fsTeardropY (-((1 - t) / (1 + t))) = fsTeardropY b₀ := by
                    dsimp only [b₀, rs]; rw [hs1t, show fsTeardropY (-((1 - t) / (1 + t))) = -fsTeardropY ((1 - t) / (1 + t)) by unfold fsTeardropY; ring, hym]
                    unfold fsBridgeY at hy; linarith
                  have hsq : (-((1 - t) / (1 + t))) ^ 2 = b₀ ^ 2 := by
                    unfold fsTeardropX at hxeq
                    have h1 : 0 < (-((1 - t) / (1 + t))) ^ 2 + 1 := by positivity
                    have h2 : 0 < b₀ ^ 2 + 1 := by positivity
                    rw [div_eq_div_iff h1.ne' h2.ne'] at hxeq; linarith
                  have hlt1 : b₀ ^ 2 < 1 := by
                    dsimp only [b₀]; rw [div_pow, div_lt_iff₀ (by positivity)]; nlinarith
                  unfold fsTeardropY at hyeq; rw [hsq] at hyeq
                  have hne : (b₀ ^ 2 - 1) / (b₀ ^ 2 + 1) ≠ 0 := div_ne_zero (by linarith) (by positivity)
                  have hm : (-((1 - t) / (1 + t))) * ((b₀ ^ 2 - 1) / (b₀ ^ 2 + 1)) = b₀ * ((b₀ ^ 2 - 1) / (b₀ ^ 2 + 1)) := by
                    rwa [mul_div_assoc, mul_div_assoc] at hyeq
                  exact mul_right_cancel₀ hne hm
                dsimp only [b₀] at hbt
                rw [show -((1 - t) / (1 + t)) = (t - 1) / (1 + t) by ring,
                  div_eq_div_iff (by linarith : 1 + t ≠ 0) h1rs] at hbt
                field_simp [ht0.ne']; linarith
              rw [hrst, hs_eq]
              congr 1
              have huc : (circleParam θ).val * starRingEnd ℂ (circleParam θ).val = 1 := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unitSphere.unit]; norm_num
              have htc_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
              have hden_ne : (1 : ℂ) + ((t⁻¹ : ℝ) : ℂ) * (circleParam θ).val ≠ 0 := fun h => by
                have hm := congrArg norm (show ((t⁻¹ : ℝ) : ℂ) * (circleParam θ).val = -1 by linear_combination h)
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le),
                  unitSphere.unit, mul_one, norm_neg, norm_one] at hm
                have : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr (by linarith); linarith
              have hden_ne' : (1 : ℂ) + ((t⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (circleParam θ).val ≠ 0 := fun h => by
                have hm := congrArg norm (show ((t⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (circleParam θ).val = -1 by linear_combination h)
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le),
                  Complex.norm_conj, unitSphere.unit, mul_one, norm_neg, norm_one] at hm
                have : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr (by linarith); linarith
              have hden2 : (t : ℂ) * starRingEnd ℂ (circleParam θ).val + 1 ≠ 0 := fun h => by
                have hm := congrArg norm (show (t : ℂ) * starRingEnd ℂ (circleParam θ).val = -1 by linear_combination h)
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
                  Complex.norm_conj, unitSphere.unit, mul_one, norm_neg, norm_one] at hm; linarith
              have hden2' : (t : ℂ) * (circleParam θ).val + 1 ≠ 0 := fun h => by
                have hm := congrArg norm (show (t : ℂ) * (circleParam θ).val = -1 by linear_combination h)
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
                  unitSphere.unit, mul_one, norm_neg, norm_one] at hm; linarith
              have htmul : (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ ht0.ne'
              cases flipped
              · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, Complex.real_smul, map_mul, Complex.conj_ofReal]
                rw [mul_div_assoc]; congr 1
                rw [div_eq_div_iff hden2 hden_ne]
                apply mul_left_cancel₀ htc_ne
                linear_combination 2 * (t : ℂ) * huc +
                  (t : ℂ) * (circleParam θ).val * starRingEnd ℂ (circleParam θ).val * htmul -
                  (circleParam θ).val * htmul +
                  (circleParam θ).val * (t : ℂ) * starRingEnd ℂ (circleParam θ).val * htmul +
                  (circleParam θ).val * htmul
              · simp only [↓reduceIte, neg_neg, Complex.real_smul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
                rw [mul_div_assoc]; congr 1
                rw [div_eq_div_iff hden2' hden_ne']
                apply mul_left_cancel₀ htc_ne
                linear_combination 2 * (t : ℂ) * huc +
                  2 * (t : ℂ) * (circleParam θ).val * starRingEnd ℂ (circleParam θ).val * htmul
            · filter_upwards [hcp0.eventually (hg_outer s' hst hs1t), hcp0.eventually (hl_near s' hs'_01)] with θ hgθ hlθ
              rw [hs_zero, hcp, hgθ, hlθ]
              congr 1; cases flipped <;> simp [Complex.real_smul, rs] <;> ring
        have hw_d : HasDerivAt
            (fun θ : ℝ => if flipped then starRingEnd ℂ (rs • (circleParam θ).val) else rs • (circleParam θ).val)
            ((2 * Real.pi * ε * rs : ℝ) • Complex.I) 0 := by
          cases flipped
          · refine (hcp_d.const_smul rs).congr_deriv ?_
            (apply Complex.ext <;> simp [ε, l4tdFlipSign, Complex.real_smul]); ring
          · refine (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hcp_d.const_smul rs)).congr_deriv ?_
            (apply Complex.ext <;> simp [ε, l4tdFlipSign, Complex.real_smul]); ring
        have hw0 : (if flipped then starRingEnd ℂ (rs • (circleParam 0).val) else rs • (circleParam 0).val) = (rs : ℂ) := by
          cases flipped <;> simp [Complex.real_smul]
        have hm_d : HasDerivAt (fun θ : ℝ => Complex.I *
            ((1 - (if flipped then starRingEnd ℂ (rs • (circleParam θ).val) else rs • (circleParam θ).val)) /
             (1 + (if flipped then starRingEnd ℂ (rs • (circleParam θ).val) else rs • (circleParam θ).val))))
            ((c_fac : ℝ) • (1 : ℂ)) 0 := by
          have hnum : HasDerivAt
              (fun θ : ℝ => 1 - (if flipped then starRingEnd ℂ (rs • (circleParam θ).val) else rs • (circleParam θ).val))
              (-((2 * Real.pi * ε * rs : ℝ) • Complex.I)) 0 :=
            (hw_d.neg.const_add 1).congr_of_eventuallyEq (Eventually.of_forall fun θ => by
              change 1 - _ = 1 + -_; ring)
          have hden := hw_d.const_add 1
          have hq := (hnum.div hden (by rw [hw0]; exact h1rsc)).const_mul Complex.I
          refine hq.congr_deriv ?_
          rw [hw0]
          have h1 : Complex.I * ((-((2 * Real.pi * ε * rs : ℝ) • Complex.I)) * (1 + (rs : ℂ)) -
              (1 - (rs : ℂ)) * ((2 * Real.pi * ε * rs : ℝ) • Complex.I)) =
              ((4 * Real.pi * ε * rs : ℝ) : ℂ) := by
            simp only [Complex.real_smul]; push_cast; linear_combination -(4 * (Real.pi : ℂ) * (ε : ℂ) * (rs : ℂ)) * Complex.I_sq
          rw [← mul_div_assoc, h1, show ((1 : ℂ) + (rs : ℂ)) ^ 2 = (((1 + rs) ^ 2 : ℝ) : ℂ) by push_cast; ring]
          simp [Complex.real_smul, c_fac]
        have hm0 : Complex.I * ((1 - (if flipped then starRingEnd ℂ (rs • (circleParam 0).val) else rs • (circleParam 0).val)) /
            (1 + (if flipped then starRingEnd ℂ (rs • (circleParam 0).val) else rs • (circleParam 0).val))) = toComplex 0 b₀ := by
          rw [hw0, show ((1 : ℂ) - (rs : ℂ)) / ((1 : ℂ) + (rs : ℂ)) = (b₀ : ℂ) by dsimp only [b₀]; push_cast; rfl]
          apply Complex.ext <;> simp
        have hcore_fd : HasFDerivAt (OAIBridge.kinkCoreRaw σ)
            (fderiv ℝ (OAIBridge.kinkCoreRaw σ) (toComplex 0 b₀)) (toComplex 0 b₀) :=
          ((contDiffAt_kinkCoreRaw_unit σ (by simpa using hb0_2)).differentiableAt (by simp)).hasFDerivAt
        have hcore_1 : fderiv ℝ (OAIBridge.kinkCoreRaw σ) (toComplex 0 b₀) (1 : ℂ) =
            ((1 : ℂ), toComplex 0 (sσ * b₀ / (b₀ ^ 2 + 1))) := by
          have hline : HasDerivAt (fun a : ℝ => toComplex a b₀) (1 : ℂ) 0 :=
            (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
              ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 b₀))).congr_deriv (by apply Complex.ext <;> simp)
          have hc := hcore_fd.comp_hasDerivAt 0 hline
          exact hc.unique (fs_kinkCoreRaw_a_deriv_on_teardrop σ hb0_2)
        have hcomp := ((hm0 ▸ hcore_fd).comp_hasDerivAt 0 hm_d).congr_of_eventuallyEq hev_g
        refine hcomp.congr_deriv ?_
        rw [hm0, map_smul, hcore_1]
        (apply Prod.ext <;> apply Complex.ext <;> simp [vθ, Complex.real_smul]); ring
      have hvθ_pos : 0 < ε * vθ.1.re := by
        have heq : ε * vθ.1.re = 4 * Real.pi * (ε * ε) * rs / (1 + rs) ^ 2 := by
          simp only [vθ, toComplex_re, c_fac]; ring
        rw [heq, hε_sq, mul_one]; positivity
      refine ⟨vθ, n_out, hvθ_d, hvb_d,
        ⟨by simp [vθ], by simp [vθ]⟩, ⟨by simp [n_out], by simp [n_out]⟩, hvθ_pos, ?_⟩
      have heq : sσ * (vθ.1.re * n_out.2.im - vθ.2.im * n_out.1.re) = (sσ * sσ) * (ε * vθ.1.re) := by
        simp [n_out]; ring
      rw [heq, hsσ_sq, one_mul]; exact hvθ_pos
  -- 5. `ThickeningAt s_tor g_tor (1, v)` via `l4td_localDiffeoAt_block2x2`!
  have hs_thick_sec : ∀ v : unitCircle, ThickeningAt s_tor g_tor (1, v) := fun v => by
    obtain ⟨s, _, rfl⟩ := circleParam_Ico (-1 / 2 : ℝ) v
    obtain ⟨vθ, vb, hvθ_d, hvb_d, hvθ_nm, hvb_nm, _, hdet_nm_pos⟩ := hnorm_derivs (circleParam s)
    let P : (ℝ × ℝ) × ℂ → twoTorus × ℂ := fun q => ((circleParam q.1.1, circleParam q.1.2), q.2)
    have hP_ld : LocalDiffeoAt P ((0, s), 0) :=
      LocalDiffeoAt.prodMap (LocalDiffeoAt.prodMap (localDiffeoAt_circleParam 0) (localDiffeoAt_circleParam s))
        (LocalDiffeoAt.id 0)
    have hf_sm : OAI.GeometricTopology.SmoothEmbedding.SmoothNear (s_tor ∘ P) ((0, s), 0) :=
      smoothAt_iff.mp (hP_ld.smoothAt.thenComp (by simpa [P] using hs_sm_sec (circleParam s)))
    have hγ_cd_re : ContDiff ℝ ∞ (fun u => (γ_t (circleParam u)).re) :=
      Complex.reCLM.contDiff.comp (contDiff_iff_contDiffAt.mpr fun u =>
        ((smoothAt_circleParam u).thenComp (hγ_sm (circleParam u))).contDiffAt)
    have hγ_cd_im : ContDiff ℝ ∞ (fun u => (γ_t (circleParam u)).im) :=
      Complex.imCLM.contDiff.comp (contDiff_iff_contDiffAt.mpr fun u =>
        ((smoothAt_circleParam u).thenComp (hγ_sm (circleParam u))).contDiffAt)
    set gxr := deriv (fun u => (γ_t (circleParam u)).re) s
    set gyi := deriv (fun u => (γ_t (circleParam u)).im) s
    let vs : complexTwoSpace := l4tdPlaneEmb (toComplex gxr gyi)
    have hvs_d : HasDerivAt (fun t => (s_tor ∘ P) ((0, t), 0)) vs s := by
      have hfun : (fun t => (s_tor ∘ P) ((0, t), 0)) =
          fun t => l4tdPlaneEmb ((3 / 4 : ℂ) + γ_t (circleParam t)) := funext fun t => by
        dsimp only [Function.comp_def, P]; rw [circleParam_zero, hs_zero, hg_sec]
      rw [hfun]
      have hre := (hγ_cd_re.differentiable (by simp) s).hasDerivAt.const_add (3 / 4 : ℝ)
      have him := (hγ_cd_im.differentiable (by simp) s).hasDerivAt
      have hc := (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt s (hre.prodMk him))
      let L : ℂ →L[ℝ] complexTwoSpace :=
        (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
          ((0 : ℂ →L[ℝ] ℝ).prod Complex.imCLM)).prod
        (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
          (Complex.reCLM.prod (0 : ℂ →L[ℝ] ℝ)))
      have hL : ∀ z : ℂ, L z = l4tdPlaneEmb z := fun z => by
        apply Prod.ext <;> apply Complex.ext <;> simp [L, l4tdPlaneEmb]
      have hce := L.hasFDerivAt.comp_hasDerivAt s hc
      refine (hce.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        dsimp only [Function.comp_def]; rw [hL]; congr 1; apply Complex.ext <;> simp)).congr_deriv ?_
      rw [hL]; rfl
    have hΦ_s_at : ContDiffAt ℝ ∞ (fun a => Φ_col (circleParam s, -a)) 0 := by
      have hev : (fun a => Φ_col (circleParam s, -a)) =ᶠ[𝓝 (0 : ℝ)]
          fun a => l4tdPlaneProj (s_tor ((1, circleParam s), toComplex a 0)) - (3 / 4 : ℂ) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2))
          fun a ha => by
            dsimp only
            have := hs_on_sec_real (circleParam s) (-a) (by simpa [abs_neg] using ha)
            simp only [neg_neg] at this; rw [this, l4tdPlaneProj_emb]; ring
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have htc : SmoothAt (fun a : ℝ => (((1 : unitCircle), circleParam s), toComplex a 0)) (0 : ℝ) :=
        (SmoothAt.const (0 : ℝ) ((1, circleParam s) : twoTorus)).mk
          (((SmoothAt.id (0 : ℝ)).mk (SmoothAt.const (0 : ℝ) (0 : ℝ))).thenComp
            (SmoothAt.of_contDiff Complex.equivRealProdCLM.symm.contDiff))
      have hs0 : SmoothAt s_tor (((1 : unitCircle), circleParam s), toComplex (0 : ℝ) 0) := by
        rw [show toComplex (0 : ℝ) 0 = (0 : ℂ) from by apply Complex.ext <;> simp]
        exact hs_sm_sec (circleParam s)
      exact ((htc.thenComp hs0).thenComp
        (SmoothAt.of_contDiff contDiff_l4tdPlaneProj)).contDiffAt.sub contDiffAt_const
    set fxr := deriv (fun d => (Φ_col (circleParam s, d)).re) 0
    set fyi := deriv (fun d => (Φ_col (circleParam s, d)).im) 0
    let va : complexTwoSpace := l4tdPlaneEmb (toComplex (-fxr) (-fyi))
    have hva_d : HasDerivAt (fun a => (s_tor ∘ P) ((0, s), toComplex a 0)) va 0 := by
      have hev : (fun a => (s_tor ∘ P) ((0, s), toComplex a 0)) =ᶠ[𝓝 (0 : ℝ)]
          fun a => l4tdPlaneEmb ((3 / 4 : ℂ) + Φ_col (circleParam s, -a)) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2))
          fun a ha => by
            dsimp only [Function.comp_def, P]; rw [circleParam_zero]
            have := hs_on_sec_real (circleParam s) (-a) (by simpa [abs_neg] using ha)
            simpa only [neg_neg] using this
      have hneg_cd : ContDiffAt ℝ ∞ (fun d : ℝ => -d) (0 : ℝ) := contDiff_id.neg.contDiffAt
      have hre_0 : HasDerivAt (fun d => (Φ_col (circleParam s, d)).re) fxr 0 := by
        have hcd1 : ContDiffAt ℝ ∞ (fun a => (Φ_col (circleParam s, -a)).re) (0 : ℝ) :=
          Complex.reCLM.contDiff.contDiffAt.comp (0 : ℝ) hΦ_s_at
        have hcd : ContDiffAt ℝ ∞ (fun d : ℝ => (Φ_col (circleParam s, -(-d))).re) (0 : ℝ) :=
          ContDiffAt.comp (0 : ℝ) (g := fun a : ℝ => (Φ_col (circleParam s, -a)).re)
            (f := fun d : ℝ => -d) (by simpa using hcd1) hneg_cd
        exact ((hcd.congr_of_eventuallyEq (Eventually.of_forall fun d => by simp)).differentiableAt (by simp)).hasDerivAt
      have him_0 : HasDerivAt (fun d => (Φ_col (circleParam s, d)).im) fyi 0 := by
        have hcd1 : ContDiffAt ℝ ∞ (fun a => (Φ_col (circleParam s, -a)).im) (0 : ℝ) :=
          Complex.imCLM.contDiff.contDiffAt.comp (0 : ℝ) hΦ_s_at
        have hcd : ContDiffAt ℝ ∞ (fun d : ℝ => (Φ_col (circleParam s, -(-d))).im) (0 : ℝ) :=
          ContDiffAt.comp (0 : ℝ) (g := fun a : ℝ => (Φ_col (circleParam s, -a)).im)
            (f := fun d : ℝ => -d) (by simpa using hcd1) hneg_cd
        exact ((hcd.congr_of_eventuallyEq (Eventually.of_forall fun d => by simp)).differentiableAt (by simp)).hasDerivAt
      have hneg_d : HasDerivAt (fun a : ℝ => -a) (-1) (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).neg
      have hre_0' : HasDerivAt (fun d => (Φ_col (circleParam s, d)).re) fxr (-(0 : ℝ)) := by simpa using hre_0
      have him_0' : HasDerivAt (fun d => (Φ_col (circleParam s, d)).im) fyi (-(0 : ℝ)) := by simpa using him_0
      have hre : HasDerivAt (fun a : ℝ => 3 / 4 + (Φ_col (circleParam s, -a)).re) (-fxr) 0 :=
        ((hre_0'.comp (0 : ℝ) hneg_d).congr_deriv (by ring)).const_add (3 / 4 : ℝ)
      have him : HasDerivAt (fun a : ℝ => (Φ_col (circleParam s, -a)).im) (-fyi) 0 :=
        (him_0'.comp (0 : ℝ) hneg_d).congr_deriv (by ring)
      have hL : ∃ L : ℂ →L[ℝ] complexTwoSpace, ∀ z, L z = l4tdPlaneEmb z :=
        ⟨(Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((0 : ℂ →L[ℝ] ℝ).prod Complex.imCLM)).prod
          (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (Complex.reCLM.prod (0 : ℂ →L[ℝ] ℝ))),
          fun z => by apply Prod.ext <;> apply Complex.ext <;> simp [l4tdPlaneEmb]⟩
      obtain ⟨L, hLeq⟩ := hL
      have hcomp := (L.hasFDerivAt.comp_hasDerivAt 0
        (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0 (hre.prodMk him)))
      refine (hcomp.congr_of_eventuallyEq (hev.mono fun a ha => by
        dsimp only [Function.comp_apply] at ha ⊢
        rw [ha, hLeq]; congr 1; apply Complex.ext <;> simp)).congr_deriv ?_
      rw [hLeq]; rfl
    have hdet_td : vs.2.re * va.1.im - vs.1.im * va.2.re ≠ 0 := by
      have heq : vs.2.re * va.1.im - vs.1.im * va.2.re = -((-gyi) * fxr + gxr * fyi) := by
        simp only [vs, va, l4tdPlaneEmb, toComplex_re, toComplex_im]; ring
      rw [heq]; linarith [hΦ_in s]
    have hdet_nm : vθ.1.re * vb.2.im - vθ.2.im * vb.1.re ≠ 0 := fun h => by
      rw [h, mul_zero] at hdet_nm_pos; exact lt_irrefl 0 hdet_nm_pos
    have hf_ld := l4td_localDiffeoAt_block2x2 hf_sm hvs_d
      (by simpa using hva_d) (by simpa [P] using hvθ_d) (by simpa [P] using hvb_d)
      (l4tdPlaneEmb_mem _) (l4tdPlaneEmb_mem _) hvθ_nm hvb_nm hdet_td hdet_nm
    have hP0 : P ((0, s), 0) = ((1, circleParam s), 0) := by simp [P]
    exact ⟨hP0 ▸ LocalDiffeoAt.of_comp_localDiffeoAt (f := P) (g := s_tor) hf_ld hP_ld,
      Eventually.of_forall hs_zero⟩
  -- 6. `ThickeningAt w₂_raw d₂_raw z` on `closedUnitDisk` + exact `normalCoordinate w₂_raw`!
  have hw₂_thick : ∀ z ∈ closedUnitDisk, ThickeningAt w₂_raw d₂_raw z := fun z hz => by
    have hproj_ld : LocalDiffeoAt (l4tdPlaneProj ∘ d₂_raw) z := by
      obtain ⟨g, hg⟩ := (hd2_emb.immersionAt z hz).exists_leftInverseGerm
      have h1 : ImmersionAt (l4tdPlaneProj ∘ d₂_raw) z :=
        LeftInverseGerm.immersionAt (g := g ∘ l4tdPlaneEmb)
          ⟨(hd2_emb.immersionAt z hz).smoothAt.thenComp (SmoothAt.of_contDiff contDiff_l4tdPlaneProj),
           (SmoothAt.of_contDiff contDiff_l4tdPlaneEmb).thenComp (by
             simpa [l4tdPlaneEmb_proj (hd2_plane z)] using hg.inverseSmoothAt),
           hg.leftInverseNear.mono fun w hw => by
             change g (l4tdPlaneEmb (l4tdPlaneProj (d₂_raw w))) = w
             rw [l4tdPlaneEmb_proj (hd2_plane w)]; exact hw⟩
      exact h1.localDiffeoAt_of_dim_eq (by rw [localDim_eq_finrank, localDim_eq_finrank])
    let splitCLE : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
      { toLinearEquiv :=
          { toFun := fun q => (l4tdPlaneProj q, toComplex (ε * q.1.re) (ε * sσ * q.2.im))
            map_add' := fun a b => by apply Prod.ext <;> apply Complex.ext <;> simp [l4tdPlaneProj] <;> ring
            map_smul' := fun c a => by apply Prod.ext <;> apply Complex.ext <;> simp [l4tdPlaneProj, Complex.real_smul] <;> ring
            invFun := fun p => l4tdPlaneEmb p.1 + (toComplex (ε * p.2.re) 0, toComplex 0 (ε * sσ * p.2.im))
            left_inv := fun q => by
              apply Prod.ext <;> apply Complex.ext <;>
                simp [l4tdPlaneEmb, l4tdPlaneProj]
              · calc ε * (ε * q.1.re) = (ε * ε) * q.1.re := by ring
                  _ = q.1.re := by rw [hε_sq, one_mul]
              · calc ε * sσ * (ε * sσ * q.2.im) = (ε * ε) * (sσ * sσ) * q.2.im := by ring
                  _ = q.2.im := by rw [hε_sq, hsσ_sq, one_mul, one_mul]
            right_inv := fun p => by
              apply Prod.ext <;> apply Complex.ext <;>
                simp [l4tdPlaneEmb, l4tdPlaneProj]
              · calc ε * (ε * p.2.re) = (ε * ε) * p.2.re := by ring
                  _ = p.2.re := by rw [hε_sq, one_mul]
              · calc ε * sσ * (ε * sσ * p.2.im) = (ε * ε) * (sσ * sσ) * p.2.im := by ring
                  _ = p.2.im := by rw [hε_sq, hsσ_sq, one_mul, one_mul] }
        continuous_toFun := contDiff_l4tdPlaneProj.continuous.prodMk
          (Complex.equivRealProdCLM.symm.continuous.comp
            ((continuous_const.mul (Complex.continuous_re.comp continuous_fst)).prodMk
              (continuous_const.mul (Complex.continuous_im.comp continuous_snd))))
        continuous_invFun := (contDiff_l4tdPlaneEmb.continuous.comp continuous_fst).add
          ((Complex.equivRealProdCLM.symm.continuous.comp
              ((continuous_const.mul (Complex.continuous_re.comp continuous_snd)).prodMk continuous_const)).prodMk
            (Complex.equivRealProdCLM.symm.continuous.comp
              (continuous_const.prodMk (continuous_const.mul (Complex.continuous_im.comp continuous_snd))))) }
    have hcomp : w₂_raw = splitCLE.symm ∘ Prod.map (l4tdPlaneProj ∘ d₂_raw) id := funext fun p => by
      dsimp only [w₂_raw, splitCLE, Function.comp_def, Prod.map, id]
      change d₂_raw p.1 + (toComplex (ε * p.2.re) 0, toComplex 0 (ε * sσ * p.2.im)) =
        l4tdPlaneEmb (l4tdPlaneProj (d₂_raw p.1)) + (toComplex (ε * p.2.re) 0, toComplex 0 (ε * sσ * p.2.im))
      rw [l4tdPlaneEmb_proj (hd2_plane p.1)]
    refine ⟨?_, Eventually.of_forall fun w => by simp [w₂_raw]⟩
    rw [hcomp]
    exact (LocalDiffeoAt.prodMap hproj_ld (LocalDiffeoAt.id 0)).join (LocalDiffeoAt.lin splitCLE.symm _)
  -- 7. Nullhomotopy of `frameTransition (s_tor ∘ TorusFactor.second.outletCoordinates) w₂_raw` via `l4BodyPush_nullhomotopic_pos_col1_det`!
  let M : unitCircle → ℂ →L[ℝ] ℂ := fun v =>
    frameTransition (s_tor ∘ TorusFactor.second.outletCoordinates) w₂_raw v.val
  have hM_cont : Continuous M := by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    have hj_thick : ThickeningAt (s_tor ∘ TorusFactor.second.outletCoordinates) d₂_raw v.val := by
      have hld := (TorusFactor.second.localDiffeoAt_outletCoordinates v).join
        (by rw [show TorusFactor.second.outletCoordinates (circleInPlane v) = ((1, v), 0) by
              simp [circleInPlane, TorusFactor.outletCoordinates, TorusFactor.permute, radialDirection_at]]
            exact (hs_thick_sec v).localDiffeoAt)
      refine ⟨hld, ?_⟩
      filter_upwards [hs_cap_sec.filter_mono (nhds_le_nhdsSet (mem_unitCircleSet.mpr v.unit))] with z hz
      simpa [TorusFactor.outletCoordinates, TorusFactor.permute, TorusFactor.signedDistance] using hz
    have hsm_M : SmoothAt (fun x : ℂ => frameTransition (s_tor ∘ TorusFactor.second.outletCoordinates) w₂_raw x) v.val :=
      (hw₂_thick v.val (mem_closedUnitDisk_iff.mpr v.unit.le)).normalCoordinate_smoothAt.clm_comp
        hj_thick.smoothAt.verticalDifferential_smoothAt
    exact hsm_M.continuousAt.comp continuous_subtype_val.continuousAt
  have hnorm_coord : ∀ (v : unitCircle) (q : complexTwoSpace), q ∈ fsKinkNormalPlane →
      normalCoordinate w₂_raw v.val q = toComplex (ε * q.1.re) (ε * sσ * q.2.im) := fun v q hq => by
    let w : ℂ := toComplex (ε * q.1.re) (ε * sσ * q.2.im)
    have hvd : verticalDifferential w₂_raw v.val w = q := by
      have hL : HasDerivAt (fun t : ℝ => w₂_raw (v.val, t • w)) q 0 := by
        have hfun : (fun t : ℝ => w₂_raw (v.val, t • w)) = fun t => d₂_raw v.val + t • q := funext fun t => by
          dsimp only [w₂_raw, w]
          congr 1; apply Prod.ext <;> apply Complex.ext <;>
            simp [Complex.real_smul, hq.1, hq.2]
          · calc ε * (t * (ε * q.1.re)) = (ε * ε) * (t * q.1.re) := by ring
              _ = t * q.1.re := by rw [hε_sq, one_mul]
          · calc ε * sσ * (t * (ε * sσ * q.2.im)) = (ε * ε) * (sσ * sσ) * (t * q.2.im) := by ring
              _ = t * q.2.im := by rw [hε_sq, hsσ_sq, one_mul, one_mul]
        rw [hfun]
        exact (((hasDerivAt_id (0 : ℝ)).smul_const q).congr_deriv (one_smul ℝ _)).const_add _
      have hsm_w := (hw₂_thick v.val (mem_closedUnitDisk_iff.mpr v.unit.le)).smoothAt
      have hfd : HasFDerivAt (fun u : ℂ => w₂_raw (v.val, u)) (verticalDifferential w₂_raw v.val) 0 := by
        rw [verticalDifferential, differential_eq_fderiv]
        have h : SmoothAt (fun u : ℂ => w₂_raw (v.val, u)) 0 :=
          ((SmoothAt.const (0 : ℂ) v.val).mk (SmoothAt.id 0)).thenComp hsm_w
        exact (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hline_w : HasDerivAt (fun t : ℝ => t • w) w 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const w).congr_deriv (one_smul ℝ _)
      have hfd0 : HasFDerivAt (fun u : ℂ => w₂_raw (v.val, u))
          (verticalDifferential w₂_raw v.val) ((0 : ℝ) • w) := by
        simpa only [zero_smul] using hfd
      have hc_w : HasDerivAt (fun t : ℝ => w₂_raw (v.val, t • w))
          (verticalDifferential w₂_raw v.val w) 0 :=
        hfd0.comp_hasDerivAt (0 : ℝ) hline_w
      exact hc_w.unique hL
    conv_lhs => rw [← hvd]
    exact (hw₂_thick v.val (mem_closedUnitDisk_iff.mpr v.unit.le)).normalCoordinate_verticalDifferential w
  have hM_cols : ∀ v : unitCircle,
      0 < (M v 1).re ∧ 0 < (M v 1).re * (M v Complex.I).im - (M v 1).im * (M v Complex.I).re := fun v => by
    obtain ⟨vθ, vb, hvθ_d, hvb_d, hvθ_nm, hvb_nm, hvθ_pos, hdet_pos⟩ := hnorm_derivs v
    have hsm_j : SmoothAt (s_tor ∘ TorusFactor.second.outletCoordinates) (v.val, 0) :=
      (TorusFactor.second.localDiffeoAt_outletCoordinates v).smoothAt.thenComp
        (by simpa [circleInPlane, TorusFactor.outletCoordinates, TorusFactor.permute, radialDirection_at] using hs_sm_sec v)
    have hfd_j : HasFDerivAt (fun u : ℂ => (s_tor ∘ TorusFactor.second.outletCoordinates) (v.val, u))
        (verticalDifferential (s_tor ∘ TorusFactor.second.outletCoordinates) v.val) 0 := by
      rw [verticalDifferential, differential_eq_fderiv]
      have h : SmoothAt (fun u : ℂ => (s_tor ∘ TorusFactor.second.outletCoordinates) (v.val, u)) 0 :=
        ((SmoothAt.const (0 : ℂ) v.val).mk (SmoothAt.id 0)).thenComp hsm_j
      exact (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hcol1 : verticalDifferential (s_tor ∘ TorusFactor.second.outletCoordinates) v.val 1 = vθ := by
      have hline : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)).congr_deriv (one_smul ℝ _)
          |>.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [Complex.real_smul])
      have hfd_j0 : HasFDerivAt (fun u : ℂ => (s_tor ∘ TorusFactor.second.outletCoordinates) (v.val, u))
          (verticalDifferential (s_tor ∘ TorusFactor.second.outletCoordinates) v.val) ((0 : ℝ) : ℂ) := by
        simpa only [Complex.ofReal_zero] using hfd_j
      have h : HasDerivAt (fun θ : ℝ => (s_tor ∘ TorusFactor.second.outletCoordinates) (v.val, (θ : ℂ)))
          (verticalDifferential (s_tor ∘ TorusFactor.second.outletCoordinates) v.val 1) 0 :=
        hfd_j0.comp_hasDerivAt (0 : ℝ) hline
      have hfun : (fun θ : ℝ => (s_tor ∘ TorusFactor.second.outletCoordinates) (v.val, (θ : ℂ))) =
          fun θ => s_tor ((circleParam θ, v), 0) := funext fun θ => by
        simp [TorusFactor.outletCoordinates, TorusFactor.permute, radialDirection_at, v.unit]
      rw [hfun] at h
      exact h.unique hvθ_d
    have hcol2 : verticalDifferential (s_tor ∘ TorusFactor.second.outletCoordinates) v.val Complex.I = vb := by
      have hline : HasDerivAt (fun b : ℝ => toComplex 0 b) Complex.I 0 :=
        (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0))).congr_deriv (by apply Complex.ext <;> simp)
      have h : HasDerivAt (fun b : ℝ => (s_tor ∘ TorusFactor.second.outletCoordinates) (v.val, toComplex 0 b))
          (verticalDifferential (s_tor ∘ TorusFactor.second.outletCoordinates) v.val Complex.I) 0 :=
        hfd_j.comp_hasDerivAt 0 hline
      have hfun : (fun b : ℝ => (s_tor ∘ TorusFactor.second.outletCoordinates) (v.val, toComplex 0 b)) =
          fun b => s_tor ((1, v), toComplex 0 b) := funext fun b => by
        simp [TorusFactor.outletCoordinates, TorusFactor.permute, radialDirection_at, v.unit]
      rw [hfun] at h
      exact h.unique hvb_d
    have hM1 : M v 1 = toComplex (ε * vθ.1.re) (ε * sσ * vθ.2.im) := by
      dsimp only [M]; rw [frameTransition_eq, hcol1]; exact hnorm_coord v vθ hvθ_nm
    have hMI : M v Complex.I = toComplex (ε * vb.1.re) (ε * sσ * vb.2.im) := by
      dsimp only [M]; rw [frameTransition_eq, hcol2]; exact hnorm_coord v vb hvb_nm
    rw [hM1, hMI]; simp only [toComplex_re, toComplex_im]
    refine ⟨hvθ_pos, ?_⟩
    have heq : (ε * vθ.1.re) * (ε * sσ * vb.2.im) - (ε * sσ * vθ.2.im) * (ε * vb.1.re) =
        (ε * ε) * (sσ * (vθ.1.re * vb.2.im - vθ.2.im * vb.1.re)) := by ring
    rw [heq, hε_sq, one_mul]; exact hdet_pos
  refine ⟨s_tor, w₂_raw, hs_thick_first, hs_thick_sec, hs_cap_first, hs_cap_sec, hw₂_thick,
    l4BodyPush_nullhomotopic_pos_col1_det hM_cont (fun v => (hM_cols v).1) (fun v => (hM_cols v).2)⟩

end ConvexResolutionAndJointThickening

/-! ## Section 4 — Unconditional Multi-Kink `TowerStage .partiallyCapped` with Framed `.second` Outlet Disks -/

section MultiKinkWithOutlets

/-- Affine placement map placing raw 1-kink coordinates (`kinkCoreRaw`) into site `i : Fin k`
of `OAIBridge.multiKinkCore σ`: `(z₁, z₂) ↦ (c_i + (r_k / 4) • z₁, (r_k / 4) • z₂)`. -/
def l4tdSiteAff (k : ℕ) (i : Fin k) (q : complexTwoSpace) : complexTwoSpace :=
  (OAIBridge.multiKinkCenter k i + (OAIBridge.multiKinkRadius k / 4) • q.1,
   (OAIBridge.multiKinkRadius k / 4) • q.2)

def l4tdSiteAffInv (k : ℕ) (i : Fin k) (p : complexTwoSpace) : complexTwoSpace :=
  ((4 / OAIBridge.multiKinkRadius k) • (p.1 - OAIBridge.multiKinkCenter k i),
   (4 / OAIBridge.multiKinkRadius k) • p.2)

lemma l4tdSiteAff_left (k : ℕ) (i : Fin k) (q : complexTwoSpace) :
    l4tdSiteAffInv k i (l4tdSiteAff k i q) = q := by
  have hr : OAIBridge.multiKinkRadius k ≠ 0 := (OAIBridge.multiKinkRadius_pos k).ne'
  apply Prod.ext <;> simp only [l4tdSiteAff, l4tdSiteAffInv, add_sub_cancel_left, smul_smul] <;>
    rw [show 4 / OAIBridge.multiKinkRadius k * (OAIBridge.multiKinkRadius k / 4) = 1 by field_simp [hr], one_smul]

lemma l4tdSiteAff_right (k : ℕ) (i : Fin k) (p : complexTwoSpace) :
    l4tdSiteAff k i (l4tdSiteAffInv k i p) = p := by
  have hr : OAIBridge.multiKinkRadius k ≠ 0 := (OAIBridge.multiKinkRadius_pos k).ne'
  apply Prod.ext <;> simp only [l4tdSiteAff, l4tdSiteAffInv, smul_smul] <;>
    rw [show OAIBridge.multiKinkRadius k / 4 * (4 / OAIBridge.multiKinkRadius k) = 1 by field_simp [hr], one_smul]
  ring

lemma l4tdSiteAff_isDiffeo (k : ℕ) (i : Fin k) : IsDiffeomorphism (l4tdSiteAff k i) := by
  have h1 : ContDiff ℝ ∞ (l4tdSiteAff k i) := by unfold l4tdSiteAff; fun_prop
  have h2 : ContDiff ℝ ∞ (l4tdSiteAffInv k i) := by unfold l4tdSiteAffInv; fun_prop
  exact ⟨fun x => LeftInverseGerm.immersionAt (g := l4tdSiteAffInv k i)
    ⟨SmoothAt.of_contDiff h1, SmoothAt.of_contDiff h2, Eventually.of_forall (l4tdSiteAff_left k i)⟩
    |>.localDiffeoAt_of_dim_eq (by rw [localDim_eq_finrank, localDim_eq_finrank]),
    Function.LeftInverse.injective (l4tdSiteAff_left k i),
    Function.RightInverse.surjective (l4tdSiteAff_right k i)⟩

lemma multiKinkCore_eq_siteAff {k : ℕ} (σ : Fin k → Bool) {i : Fin k} {u : ℂ} (hu : ‖u‖ ≤ 1) :
    OAIBridge.multiKinkCore σ (OAIBridge.multiKinkCenter k i + OAIBridge.multiKinkRadius k • u) =
      l4tdSiteAff k i (OAIBridge.kinkCoreRaw (σ i) ((4 : ℝ) • u)) := by
  have hr := OAIBridge.multiKinkRadius_pos k
  have hmem : OAIBridge.multiKinkCenter k i + OAIBridge.multiKinkRadius k • u ∈
      closedBall (OAIBridge.multiKinkCenter k i) (OAIBridge.multiKinkRadius k) := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  rw [OAIBridge.multiKinkCore_on_disk σ hmem]
  have hinv : (OAIBridge.multiKinkRadius k)⁻¹ •
      (OAIBridge.multiKinkCenter k i + OAIBridge.multiKinkRadius k • u - OAIBridge.multiKinkCenter k i) = u := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [hinv]; unfold OAIBridge.kinkCore l4tdSiteAff
  apply Prod.ext <;> simp only [smul_smul] <;> ring_nf

set_option maxHeartbeats 1200000 in
/-- **Flagship Unconditional Multi-Kink `TowerStage .partiallyCapped` with Embedded Framed `.second`
Teardrop Outlet Disks (`l4BodyPush_exists_multiKink_towerStage_with_outletDisks`)**:
Upgrades `OAIBridge.exists_multiKink_towerStage` with ZERO extra hypotheses to construct both
`stage : TowerStage .partiallyCapped` AND embedded framed `.second` outlet disks
`D_o : stage.Outlet → ambientSelfMap` inside `ball 0 (1 / 2) ×ˢ ball 0 (1 / 8)`! -/
theorem l4BodyPush_exists_multiKink_towerStage_with_outletDisks
    {k : ℕ} (σ : Fin k → Bool)
    {U : Set complexTwoSpace} (hU_open : IsOpen U)
    (hU_sub : MapsTo (OAIBridge.multiKinkCore σ) (ball (0 : ℂ) 1) U) :
    ∃ (stage : TowerStage .partiallyCapped) (D_o : stage.Outlet → ambientSelfMap),
      SameBoundaryGerm stage.surface.attachingBoundary.chart id ∧
      stage.interiorSupport ⊆ U ∧
      stage.surface.sites.sites.ncard = k ∧
      (∀ i, DiffeoOn (D_o i) (zeroSlice closedUnitDisk)) ∧
      (∀ i, SameBoundaryGerm (D_o i) (stage.outletCircle i).chart) ∧
      (∀ i, D_o i '' zeroSlice closedUnitDisk ⊆ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) (1 / 8)) ∧
      (∀ i, D_o i '' zeroSlice (ball (0 : ℂ) 1) ⊆ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) (1 / 8)) ∧
      (∀ i, Disjoint (D_o i '' zeroSlice (ball (0 : ℂ) 1)) stage.support) ∧
      Pairwise (fun i₁ i₂ => Disjoint (D_o i₁ '' zeroSlice (ball (0 : ℂ) 1))
        (D_o i₂ '' zeroSlice (ball (0 : ℂ) 1))) := by
  classical
  -- Step 1: Symmetric slit compactification `(l_sym, r_prof, flipped)`:
  obtain ⟨l_sym, r_prof, flipped, hr_inc, hr_0, hr_1, hl_pos0, hl_neg0, hl_line, hl_near, hl_sides⟩ :=
    l4BodyPush_symSlitCompactification
  -- Step 2: Tall flat sphere extension `F : modelSphere → complexTwoSpace` of `multiKinkCore σ`:
  obtain ⟨J, hJ_emb, hJ_eq, hJ_tall⟩ := OAIBridge.exists_tall_flat_sphere
  let F : modelSphere → complexTwoSpace := fun x =>
    if x ∈ openHemisphere then OAIBridge.multiKinkCore σ (splitSphere.projection x) else J x
  let E : Set modelSphere := (splitSphere.stereographic '' closedBall (0 : ℂ) (1 / 2))ᶜ
  have hE_open : IsOpen E :=
    ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
      (splitSphere.diffeoOn_stereographic.cont.mono (subset_univ _))).isClosed.isOpen_compl
  have hcomp_sub_E : complementaryDisk ⊆ E := by
    intro x hx hmem
    rcases hmem with ⟨z, hz, rfl⟩
    exact hx (mem_image_of_mem _ (mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hz])))
  have hF_eq_J_on_E : EqOn F J E := by
    intro x hx; dsimp only [F]; split_ifs with hoh
    · obtain ⟨z, hz, rfl⟩ := hoh
      rw [splitSphere.projection_stereographic]
      have hge : 1 / 2 ≤ ‖z‖ := by
        by_contra hlt; push Not at hlt
        exact hx (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hlt.le))
      rw [OAIBridge.multiKinkCore_eq_plane_of_half σ hge]
      exact (hJ_eq.self_of_nhdsSet (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz).le)).symm
    · rfl
  have hF_stereo : ∀ z ∈ ball (0 : ℂ) 1, F (splitSphere.stereographic z) = OAIBridge.multiKinkCore σ z := fun z hz => by
    dsimp only [F]
    have hm : splitSphere.stereographic z ∈ openHemisphere := mem_image_of_mem _ hz
    rw [ite_eq_left hm, splitSphere.projection_stereographic]
  -- `J`-thickening `j` on `complementaryDisk`:
  have hJ_thick : ∀ z ∈ closedUnitDisk, ThickeningAt id (J ∘ splitSphere.stereographic) z := fun z hz =>
    ⟨LocalDiffeoAt.id (z, 0), (hJ_eq.filter_mono (nhds_le_nhdsSet hz)).symm⟩
  obtain ⟨j, hj_thick_J, hj_germ⟩ := stereographic_frame hJ_emb hJ_thick
  have hj_thick_F : ∀ x ∈ complementaryDisk, ThickeningAt j F x := fun x hx =>
    (hj_thick_J x).first
      (Filter.EventuallyEq.symm (Filter.eventually_of_mem (hE_open.mem_nhds (hcomp_sub_E hx)) hF_eq_J_on_E))
  have hj_null : HasNullFrameLoop (j ∘ Prod.map splitSphere.stereographic id) :=
    ((show FramedDisk id univ from ⟨fun z _ => LocalDiffeoAt.id z, fun _ _ => trivial⟩).nullFrameLoop).congrNear hj_germ.symm
  have hF_maps : MapsTo F openHemisphere U := by
    rintro _ ⟨z, hz, rfl⟩; rw [hF_stereo z hz]; exact hU_sub hz
  -- Step 3: Exact `HandleSites` `C` placed directly at `multiKinkCenter k i`, radius `multiKinkRadius k` (NO isotopy!):
  let siteOf (i : Fin k) : ScaledDisk := ⟨OAIBridge.multiKinkCenter k i, OAIBridge.multiKinkRadius k, OAIBridge.multiKinkRadius_pos k⟩
  have hsite_inj : Function.Injective siteOf := fun i₁ i₂ h => by
    have hc : OAIBridge.multiKinkCenter k i₁ = OAIBridge.multiKinkCenter k i₂ := congrArg ScaledDisk.center h
    by_contra hne
    exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hne)
      (mem_closedBall_self (OAIBridge.multiKinkRadius_pos k).le)
      (hc ▸ mem_closedBall_self (OAIBridge.multiKinkRadius_pos k).le)
  have hdouble_eq (i : Fin k) : (siteOf i).doubleDisk = closedBall (OAIBridge.multiKinkCenter k i) (2 * OAIBridge.multiKinkRadius k) := by
    ext z; simp only [ScaledDisk.doubleDisk, ScaledDisk.mem_image_iff, closedDisk_mem,
      ScaledDisk.inverse, ScaledDisk.parametrize, siteOf, mem_closedBall_iff_norm]
    have hr := OAIBridge.multiKinkRadius_pos k
    constructor
    · intro h
      have : ‖(OAIBridge.multiKinkRadius k)⁻¹ • (z - OAIBridge.multiKinkCenter k i)‖ ≤ 2 := by
        simpa [sub_eq_add_neg, add_comm, smul_add] using h
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul, div_le_iff₀ hr] at this
      linarith
    · intro h
      have : ‖(OAIBridge.multiKinkRadius k)⁻¹ • (z - OAIBridge.multiKinkCenter k i)‖ ≤ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul, div_le_iff₀ hr]
        linarith
      simpa [sub_eq_add_neg, add_comm, smul_add] using this
  let C : HandleSites :=
    { sites := range siteOf
      finite := finite_range siteOf
      disjoint := by
        rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
        change Disjoint (siteOf i₁).doubleDisk (siteOf i₂).doubleDisk
        rw [hdouble_eq i₁, hdouble_eq i₂]
        exact OAIBridge.multiKink_disks_disjoint (fun h => hne (by rw [h]))
      contained := by
        rintro _ ⟨i, rfl⟩ z hz
        rw [hdouble_eq i] at hz
        have h1 := mem_closedBall_iff_norm.mp hz
        have h2 := OAIBridge.multiKinkCenter_norm_le k i
        have h3 := OAIBridge.multiKinkRadius_le_eighth k
        rw [mem_ball_zero_iff]
        calc ‖z‖ ≤ ‖z - OAIBridge.multiKinkCenter k i‖ + ‖OAIBridge.multiKinkCenter k i‖ := norm_le_norm_sub_add _ _
          _ ≤ 2 * OAIBridge.multiKinkRadius k + 1 / 4 := add_le_add h1 h2
          _ < 1 := by linarith }
  have hC_ncard : C.sites.ncard = k := by
    change (range siteOf).ncard = k
    rw [Set.ncard_range_of_injective hsite_inj, Nat.card_fin]
  -- Index recovery for `p ∈ C.sites`:
  have hidx_spec : ∀ i : Fin k, ∀ (hp : siteOf i ∈ C.sites), hp.choose = i := fun i hp =>
    hsite_inj hp.choose_spec
  -- Exact charts `χ p := l4tdSiteAff k i ∘ l4tdRawChart flipped (σ i)`!
  let χ : ScaledDisk → ambientSelfMap := fun p =>
    if h : p ∈ C.sites then l4tdSiteAff k h.choose ∘ l4tdRawChart flipped (σ h.choose) else id
  have hχ_site (i : Fin k) : χ (siteOf i) = l4tdSiteAff k i ∘ l4tdRawChart flipped (σ i) := by
    have hp : siteOf i ∈ C.sites := mem_range_self i
    dsimp only [χ]; rw [dite_eq_left hp, hidx_spec i hp]
  -- Step 4: Verify `SlitEmbedding (F ∘ l_sym.gluedMap C) χ U` directly!
  have hno_cross : ∀ u ∈ complementaryDisk, ∀ v ∈ openHemisphere, F u ≠ F v := by
    intro u hu v hv heq_uv
    obtain ⟨z, hz, rfl⟩ := hv
    have hFu : F u = J u := by dsimp only [F]; rw [ite_eq_right hu]
    rw [hFu, hF_stereo z hz] at heq_uv
    by_cases hdisk : ∃ i : Fin k, z ∈ closedBall (OAIBridge.multiKinkCenter k i) (OAIBridge.multiKinkRadius k)
    · obtain ⟨i, hi⟩ := hdisk
      obtain ⟨hfst, hsnd⟩ := OAIBridge.multiKinkCore_maps_disk σ hi
      have h1 : ‖(J u).1‖ ≤ 1 / 2 := by
        rw [heq_uv]; exact (mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i hfst)).le
      have h2 := hJ_tall u hu h1
      rw [heq_uv] at h2; linarith [OAIBridge.multiKinkRadius_le_eighth k]
    · push Not at hdisk
      have hpl : OAIBridge.multiKinkCore σ z = (z, 0) := by
        unfold OAIBridge.multiKinkCore; rw [dite_eq_right (by push Not; exact hdisk)]
      rw [hpl] at heq_uv
      have hJz : J (splitSphere.stereographic z) = (z, 0) :=
        hJ_eq.self_of_nhdsSet (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz).le)
      exact hu (hJ_emb.injOn trivial trivial (heq_uv.trans hJz.symm) ▸ mem_image_of_mem _ hz)
  have hF_imm : ∀ x, ImmersionAt F x := fun x => by
    by_cases hoh : x ∈ openHemisphere
    · obtain ⟨z, hz, rfl⟩ := hoh
      have hev : F =ᶠ[𝓝 (splitSphere.stereographic z)] (OAIBridge.multiKinkCore σ ∘ splitSphere.projection) :=
        Filter.eventually_of_mem (isOpen_hemisphere.mem_nhds (mem_image_of_mem _ hz)) fun y hy => by
          dsimp only [F]; rw [ite_eq_left hy]; rfl
      exact ((splitSphere.inverseGerms_stereographic z).flip.localDiffeoAt.toImmersionAt.join
        (by rw [splitSphere.projection_stereographic]; exact (OAIBridge.multiKinkFramed_thickeningAt σ z).immersionAt)).congrNear hev
    · exact (hJ_emb.immersionAt x trivial).congrNear
        (Filter.eventually_of_mem (hE_open.mem_nhds (hcomp_sub_E hoh)) hF_eq_J_on_E)
  have hpos_dp (i : Fin k) : l_sym.positiveChart (siteOf i) 0 =
      splitSphere.stereographic (OAIBridge.multiKinkDP k i true) := by
    change splitSphere.stereographic ((siteOf i).parametrize (l_sym.positiveSide 0)) = _
    rw [hl_pos0]; congr 1
    simp only [ScaledDisk.parametrize, siteOf, OAIBridge.multiKinkDP, ↓reduceIte, one_smul]
    (apply Complex.ext <;> simp [Complex.real_smul]); ring
  have hneg_dp (i : Fin k) : l_sym.negativeChart (siteOf i) 0 =
      splitSphere.stereographic (OAIBridge.multiKinkDP k i false) := by
    change splitSphere.stereographic ((siteOf i).parametrize (l_sym.negativeSide 0)) = _
    rw [hl_neg0]; congr 1
    simp only [ScaledDisk.parametrize, siteOf, OAIBridge.multiKinkDP, Bool.false_eq_true, ↓reduceIte]
    (apply Complex.ext <;> simp [Complex.real_smul]); ring
  have hχ0_eq (i : Fin k) : χ (siteOf i) 0 = OAIBridge.multiKinkCore σ (OAIBridge.multiKinkDP k i true) := by
    rw [hχ_site i, Function.comp_apply, l4tdRawChart_zero]
    have heq := multiKinkCore_eq_siteAff σ (i := i) (u := toComplex 0 (1 / 4)) (by
      rw [show toComplex 0 (1 / 4) = ((1 / 4 : ℝ) • Complex.I) by apply Complex.ext <;> simp [Complex.real_smul],
        norm_smul, Complex.norm_I, mul_one, Real.norm_of_nonneg (by norm_num)]; norm_num)
    have h4 : (4 : ℝ) • toComplex 0 (1 / 4) = Complex.I := by apply Complex.ext <;> simp [Complex.real_smul]
    rw [h4, kinkCoreRaw_I] at heq
    rw [← heq]; congr 1
    simp only [OAIBridge.multiKinkDP, ↓reduceIte, one_smul]
    (apply Complex.ext <;> simp [Complex.real_smul]); ring
  have hSlit : SlitEmbedding (F ∘ l_sym.gluedMap C) χ U := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `EmbeddingOn (F ∘ l_sym.gluedMap C) C.slitsᶜ`:
      refine ⟨fun x hx => ((l_sym.diffeoOn C).localDiffeoAt x hx).toImmersionAt.join (hF_imm _), ?_⟩
      intro x hx y hy hxy
      by_contra hne
      have hgne : l_sym.gluedMap C x ≠ l_sym.gluedMap C y := fun h => hne ((l_sym.diffeoOn C).injOn hx hy h)
      have hoh_x : l_sym.gluedMap C x ∈ openHemisphere := by
        by_contra hc
        by_cases hy' : l_sym.gluedMap C y ∈ openHemisphere
        · exact hno_cross _ hc _ hy' hxy
        · have h1 : F (l_sym.gluedMap C x) = J (l_sym.gluedMap C x) := by dsimp only [F]; rw [ite_eq_right hc]
          have h2 : F (l_sym.gluedMap C y) = J (l_sym.gluedMap C y) := by dsimp only [F]; rw [ite_eq_right hy']
          exact hgne (hJ_emb.injOn trivial trivial (h1.symm.trans (hxy.trans h2)))
      have hoh_y : l_sym.gluedMap C y ∈ openHemisphere := by
        by_contra hc; exact hno_cross _ hc _ hoh_x hxy.symm
      obtain ⟨z₁, hz₁, he₁⟩ := hoh_x
      obtain ⟨z₂, hz₂, he₂⟩ := hoh_y
      have hcore : OAIBridge.multiKinkCore σ z₁ = OAIBridge.multiKinkCore σ z₂ := by
        rw [← hF_stereo z₁ hz₁, ← hF_stereo z₂ hz₂, he₁, he₂]; exact hxy
      obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
        (OAIBridge.multiKinkCore_eq_iff σ (fun h => hgne (he₁.symm.trans (by rw [h]; exact he₂)))).mp hcore
      · exact (l_sym.gluedMap_avoids_centers C (mem_range_self i) hx).1 (he₁.symm.trans (hpos_dp i).symm)
      · exact (l_sym.gluedMap_avoids_centers C (mem_range_self i) hx).2 (he₁.symm.trans (hneg_dp i).symm)
    · -- `LocalDiffeoAt (χ p) 0`:
      rintro _ ⟨i, rfl⟩; rw [hχ_site i]
      exact (localDiffeoAt_l4tdRawChart flipped (σ i)).join ((l4tdSiteAff_isDiffeo k i).localDiffeoAt _)
    · -- `InjOn (fun p => χ p 0) C.sites`:
      rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ h
      dsimp only at h
      rw [hχ0_eq i₁, hχ0_eq i₂] at h
      exact congrArg siteOf (OAIBridge.multiKinkCore_DP_injective σ h)
    · -- `avoids`:
      rintro _ ⟨i, rfl⟩ x hx heq
      rw [hχ0_eq i] at heq
      have hoh : l_sym.gluedMap C x ∈ openHemisphere := by
        by_contra hc
        exact hno_cross _ hc _ (mem_image_of_mem _ (OAIBridge.multiKinkDP_mem_unitBall i true))
          (heq.trans (hF_stereo _ (OAIBridge.multiKinkDP_mem_unitBall i true)).symm)
      obtain ⟨z, hz, hez⟩ := hoh
      have hcore : OAIBridge.multiKinkCore σ z = OAIBridge.multiKinkCore σ (OAIBridge.multiKinkDP k i true) := by
        rw [← hF_stereo z hz, hez]; exact heq
      by_cases hzt : z = OAIBridge.multiKinkDP k i true
      · exact (l_sym.gluedMap_avoids_centers C (mem_range_self i) hx).1 (hez.symm.trans (hzt ▸ (hpos_dp i).symm))
      · obtain ⟨j, ⟨h1, _⟩ | ⟨h1, _⟩⟩ := (OAIBridge.multiKinkCore_eq_iff σ hzt).mp hcore
        · exact (l_sym.gluedMap_avoids_centers C (mem_range_self j) hx).1 (hez.symm.trans (h1 ▸ (hpos_dp j).symm))
        · exact (l_sym.gluedMap_avoids_centers C (mem_range_self j) hx).2 (hez.symm.trans (h1 ▸ (hneg_dp j).symm))
    · -- `containsNeighborhood`:
      rintro _ ⟨i, rfl⟩; rw [hχ0_eq i]
      exact hU_open.mem_nhds (hU_sub (OAIBridge.multiKinkDP_mem_unitBall i true))
    · -- `localModel`:
      rintro _ ⟨i, rfl⟩; rw [hχ_site i]
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hl_sides
      have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < min δ₁ (1 / 4) :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp [hδ₁])
      filter_upwards [l_sym.gluedMap_cylinder_formula C (mem_range_self i), hsmall] with s hcyl hs u hne
      have hnorm_su : ‖|s| • u.val‖ < min δ₁ (1 / 4) := by
        rw [norm_smul, unitSphere.unit, mul_one, Real.norm_of_nonneg (abs_nonneg s)]; exact hs
      have hball_su : |s| • u.val ∈ ball (0 : ℂ) δ₁ :=
        mem_ball_zero_iff.mpr (lt_of_lt_of_le hnorm_su (min_le_left _ _))
      have hlt4 : |s| < 1 / 4 := lt_of_lt_of_le hs (min_le_right _ _)
      have hmob_le : ∀ w : ℂ, ‖w‖ < 1 / 4 → ‖(Complex.I / 4) * ((1 - w) / (1 + w))‖ ≤ 1 := fun w hw => by
        rw [norm_mul, norm_div, Complex.norm_I, norm_div]
        have hn : ‖(1 : ℂ) - w‖ ≤ 5 / 4 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
        have hd : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + w‖ := by
          have := norm_sub_norm_le (1 : ℂ) (-w); rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
        have : ‖(4 : ℂ)‖ = 4 := by norm_num
        have hq : ‖(1 : ℂ) - w‖ / ‖(1 : ℂ) + w‖ ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        rw [this]; nlinarith
      have hmob_neg_eq : ∀ w : ℂ, (Complex.I / 4) * ((w - 1) / (w + 1)) = -((Complex.I / 4) * ((1 - w) / (1 + w))) :=
        fun w => by ring
      rcases lt_or_gt_of_ne hne with hs_neg | hs_pos
      · rw [Function.comp_apply, (hcyl u).2.2 hs_neg]
        change F (splitSphere.stereographic (OAIBridge.multiKinkCenter k i +
            OAIBridge.multiKinkRadius k • l_sym.negativeSide ((-s) • u.val))) = _
        have hside := (hδ₁_sub (by rwa [abs_of_neg hs_neg] at hball_su)).2
        have hle1 : ‖l_sym.negativeSide ((-s) • u.val)‖ ≤ 1 := by
          rw [hside]; cases flipped
          · have hcw : ‖starRingEnd ℂ ((-s) • u.val)‖ < 1 / 4 := by
              rw [Complex.norm_conj, norm_smul, unitSphere.unit, mul_one, Real.norm_of_nonneg (by linarith)]
              linarith [abs_of_neg hs_neg]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hmob_neg_eq, norm_neg]; exact hmob_le _ hcw
          · have hw : ‖(-s) • u.val‖ < 1 / 4 := by
              rw [norm_smul, unitSphere.unit, mul_one, Real.norm_of_nonneg (by linarith)]
              linarith [abs_of_neg hs_neg]
            simp only [↓reduceIte]
            rw [hmob_neg_eq, norm_neg]; exact hmob_le _ hw
        have hmem_ball1 : OAIBridge.multiKinkCenter k i + OAIBridge.multiKinkRadius k • l_sym.negativeSide ((-s) • u.val) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]
          calc _ ≤ ‖OAIBridge.multiKinkCenter k i‖ + ‖OAIBridge.multiKinkRadius k • l_sym.negativeSide ((-s) • u.val)‖ := norm_add_le _ _
            _ ≤ 1 / 4 + OAIBridge.multiKinkRadius k * 1 := add_le_add (OAIBridge.multiKinkCenter_norm_le k i) (by
                rw [norm_smul, Real.norm_of_nonneg (OAIBridge.multiKinkRadius_pos k).le]
                exact mul_le_mul_of_nonneg_left hle1 (OAIBridge.multiKinkRadius_pos k).le)
            _ < 1 := by linarith [OAIBridge.multiKinkRadius_le_eighth k]
        rw [hF_stereo _ hmem_ball1, multiKinkCore_eq_siteAff σ hle1, Function.comp_apply]
        congr 1; unfold l4tdRawChart
        have hcf : l4tdConjFlip flipped (resolutionCylinder 0 (u, s)) =
            resolutionCylinder 0 ((if flipped then ⟨starRingEnd ℂ u.val, by simp⟩ else u), s) := by
          unfold resolutionCylinder smoothedAbs l4tdConjFlip; rw [dite_eq_right (lt_irrefl 0)]
          cases flipped <;> simp [Complex.real_smul]
        rw [hcf, fsKinkSymChart_cone_neg (σ i) _ hs_neg.le]; unfold fsKinkBranchNeg
        rw [three_mul_fsMobiusNeg, hside]; congr 1
        cases flipped <;> simp [Complex.real_smul, mul_div_assoc] <;> ring
      · rw [Function.comp_apply, (hcyl u).2.1 hs_pos]
        change F (splitSphere.stereographic (OAIBridge.multiKinkCenter k i +
            OAIBridge.multiKinkRadius k • l_sym.positiveSide (s • u.val))) = _
        have hside := (hδ₁_sub (by rwa [abs_of_pos hs_pos] at hball_su)).1
        have hle1 : ‖l_sym.positiveSide (s • u.val)‖ ≤ 1 := by
          rw [hside]; cases flipped
          · exact hmob_le (s • u.val) (by rw [abs_of_pos hs_pos] at hnorm_su; exact lt_of_lt_of_le hnorm_su (min_le_right _ _))
          · exact hmob_le (starRingEnd ℂ (s • u.val)) (by rw [Complex.norm_conj]; rw [abs_of_pos hs_pos] at hnorm_su; exact lt_of_lt_of_le hnorm_su (min_le_right _ _))
        have hmem_ball1 : OAIBridge.multiKinkCenter k i + OAIBridge.multiKinkRadius k • l_sym.positiveSide (s • u.val) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]
          calc _ ≤ ‖OAIBridge.multiKinkCenter k i‖ + ‖OAIBridge.multiKinkRadius k • l_sym.positiveSide (s • u.val)‖ := norm_add_le _ _
            _ ≤ 1 / 4 + OAIBridge.multiKinkRadius k * 1 := add_le_add (OAIBridge.multiKinkCenter_norm_le k i) (by
                rw [norm_smul, Real.norm_of_nonneg (OAIBridge.multiKinkRadius_pos k).le]
                exact mul_le_mul_of_nonneg_left hle1 (OAIBridge.multiKinkRadius_pos k).le)
            _ < 1 := by linarith [OAIBridge.multiKinkRadius_le_eighth k]
        rw [hF_stereo _ hmem_ball1, multiKinkCore_eq_siteAff σ hle1, Function.comp_apply]
        congr 1; unfold l4tdRawChart
        have hcf : l4tdConjFlip flipped (resolutionCylinder 0 (u, s)) =
            resolutionCylinder 0 ((if flipped then ⟨starRingEnd ℂ u.val, by simp⟩ else u), s) := by
          unfold resolutionCylinder smoothedAbs l4tdConjFlip; rw [dite_eq_right (lt_irrefl 0)]
          cases flipped <;> simp [Complex.real_smul]
        rw [hcf, fsKinkSymChart_cone_pos (σ i) _ hs_pos.le]; unfold fsKinkBranchPos
        rw [three_mul_fsMobiusPos, hside]; congr 1
        cases flipped <;> simp [Complex.real_smul, mul_div_assoc] <;> ring
  -- Step 5: Obtain `LocalResolution` and shrink `t` so all teardrop & `r_prof` conditions hold!
  obtain ⟨r_res, t_max, a_max⟩ := hSlit.exists_localResolution
  obtain ⟨δ₀, hδ₀, hδ₀_eq⟩ := Metric.mem_nhds_iff.mp hr_0
  obtain ⟨δ₁, hδ₁, hδ₁_eq⟩ := Metric.mem_nhds_iff.mp hr_1
  let t : ℝ := min t_max (min (1 / 32) (min (r_res / 4) (min (δ₀ / 4) (δ₁ / 4))))
  have ht0 : 0 < t := lt_min a_max.pos (lt_min (by norm_num) (lt_min (by linarith [a_max.radius_pos])
    (lt_min (by linarith) (by linarith))))
  have ht_le_max : t ≤ t_max := min_le_left _ _
  have ht32 : t ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_r : 4 * t ≤ r_res := by
    have : t ≤ r_res / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hr_pos_fn : ∀ s ∈ Ioc (0 : ℝ) (2 * t), r_prof s = s := fun s hs =>
    hδ₀_eq (mem_ball_zero_iff.mpr (by
      rw [Real.norm_of_nonneg hs.1.le]
      have : t ≤ δ₀ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      linarith [hs.2]))
  have hr_neg_fn : ∀ s ∈ Ico (1 - 2 * t) (1 : ℝ), r_prof s = (1 - s)⁻¹ := fun s hs =>
    hδ₁_eq (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      have : t ≤ δ₁ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith [hs.1])
  have a_res : LocalResolution (F ∘ l_sym.gluedMap C) χ U r_res t :=
    ⟨a_max.toCrossingCharts, ht0, lt_of_le_of_lt ht_le_max a_max.lt_radius,
     fun p hp x hx z hz => a_max.avoids p hp x hx z (by linarith), a_max.embeddingAway⟩
  obtain ⟨hEmbRes, hon_cyl, hev_off⟩ := l4td_convex_embeddedResolution a_res
  let g := l4tdConvResMap (F ∘ l_sym.gluedMap C) χ t
  let d₁ := l4tdConvCapChart χ t
  have hiso_refl : IsAmbientIsotopyEnd (Homeomorph.refl modelSphere) openHemisphere :=
    ⟨Prod.snd, ⟨fun x => LocalDiffeoAt.id x, injective_id, surjective_id⟩, fun _ => rfl, fun _ => rfl,
      ∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩
  have hCaps : EmbeddedCaps F U (C := C) g d₁ :=
    hEmbRes.embeddedCaps_of_resolution (e := Homeomorph.refl modelSphere) hiso_refl hF_maps
  -- Step 6: Build per-site raw teardrop disk `d₂_raw i` and joint thickening `s_tor i, w₂_raw i`!
  have hraw_diffeo (i : Fin k) : DiffeoOn (l4tdRawChart flipped (σ i)) (closedBall (0 : complexTwoSpace) (r_res + r_res)) := by
    have h1 := a_res.diffeoOn_charts (siteOf i) (mem_range_self i)
    rw [hχ_site i] at h1
    have hinv := (l4tdSiteAff_isDiffeo k i).flip (l4tdSiteAff_left k i)
    have heq : l4tdRawChart flipped (σ i) = l4tdSiteAffInv k i ∘ (l4tdSiteAff k i ∘ l4tdRawChart flipped (σ i)) :=
      funext fun q => (l4tdSiteAff_left k i _).symm
    rw [heq]
    exact h1.join (hinv.diffeoOn univ) (mapsTo_univ _ _)
  have hraw_site (i : Fin k) :=
    l4td_exists_raw_teardropDisk flipped (σ i) ht0 ht32 hr_inc hr_pos_fn hr_neg_fn
      (r₀ := r_res + r_res) (by linarith [a_res.radius_pos])
      ((hraw_diffeo i).injOn.mono ball_subset_closedBall)
  let d₂_raw (i : Fin k) : ℂ → complexTwoSpace := (hraw_site i).2.2.2.2.2.choose
  have hd₂_spec (i : Fin k) := (hraw_site i).2.2.2.2.2.choose_spec
  let d₂ : ScaledDisk → ℂ → complexTwoSpace := fun p =>
    if h : p ∈ C.sites then l4tdSiteAff k h.choose ∘ d₂_raw h.choose else fun _ => 0
  have hd₂_site (i : Fin k) : d₂ (siteOf i) = l4tdSiteAff k i ∘ d₂_raw i := by
    have hp : siteOf i ∈ C.sites := mem_range_self i
    dsimp only [d₂]; rw [dite_eq_left hp, hidx_spec i hp]
  -- Tight box bounds for `d₂ (siteOf i)` on `closedUnitDisk`:
  have hd₂_in_siteBall (i : Fin k) {z : ℂ} (hz : z ∈ closedUnitDisk) :
      (d₂ (siteOf i) z).1 ∈ ball (OAIBridge.multiKinkCenter k i) (OAIBridge.multiKinkRadius k) ∧
      0 < (d₂ (siteOf i) z).2.re ∧
      d₂ (siteOf i) z ∈ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) (1 / 8) := by
    rw [hd₂_site i, Function.comp_apply]
    obtain ⟨h1, h2, hre⟩ := (hd₂_spec i).2.2.2.2.2.2 z hz
    have hr := OAIBridge.multiKinkRadius_pos k
    have hr8 := OAIBridge.multiKinkRadius_le_eighth k
    have hcn := OAIBridge.multiKinkCenter_norm_le k i
    have hnorm1 : ‖(OAIBridge.multiKinkRadius k / 4) • (d₂_raw i z).1‖ ≤ OAIBridge.multiKinkRadius k / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith
    have hnorm2 : ‖(OAIBridge.multiKinkRadius k / 4) • (d₂_raw i z).2‖ ≤ OAIBridge.multiKinkRadius k / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_ball_iff_norm]; change ‖_ + _ - _‖ < _; rw [add_sub_cancel_left]; linarith
    · change ((OAIBridge.multiKinkRadius k / 4) • (d₂_raw i z).2).re > 0
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith
    · rw [mem_ball_zero_iff]
      exact (norm_add_le _ _).trans_lt (by linarith)
    · rw [mem_ball_zero_iff]
      change ‖(OAIBridge.multiKinkRadius k / 4) • (d₂_raw i z).2‖ < 1 / 8
      linarith
  -- Disjointness of `d₂ p '' ball 0 1` from `d₂ q '' ball 0 1`, `g '' C.surface`, and `d₁ q '' closedUnitDisk`:
  have hd2_pair : C.sites.PairwiseDisjoint (fun p => d₂ p '' ball (0 : ℂ) 1) := by
    rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
    change Disjoint (d₂ (siteOf i₁) '' ball (0 : ℂ) 1) (d₂ (siteOf i₂) '' ball (0 : ℂ) 1)
    rw [disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hm1 := (hd₂_in_siteBall i₁ (ball_subset_closedBall hz₁)).1
    have hm2 := (hd₂_in_siteBall i₂ (ball_subset_closedBall hz₂)).1
    exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single (fun h => hne (by rw [h])))
      (ball_subset_closedBall hm1) (heq ▸ ball_subset_closedBall hm2)
  have hd2_disj_cap : ∀ p ∈ C.sites, ∀ q ∈ C.sites,
      Disjoint (d₂ p '' ball (0 : ℂ) 1) (d₁ q '' closedUnitDisk) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    by_cases hij : i = j
    · subst hij; rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
      rw [hd₂_site i, Function.comp_apply] at heq
      dsimp only [d₁, l4tdConvCapChart] at heq; rw [hχ_site i, Function.comp_apply, Function.comp_apply] at heq
      have hraw := (l4tdSiteAff_isDiffeo k i).bijective.1 heq
      exact disjoint_left.mp (hd₂_spec i).2.2.2.2.2.1 (mem_image_of_mem _ hz)
        ⟨_, mem_image_of_mem _ hw, hraw⟩
    · rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
      have hmem_j : (d₁ (siteOf j) w).1 ∈ closedBall (OAIBridge.multiKinkCenter k j) (2 * OAIBridge.multiKinkRadius k) := by
        dsimp only [d₁, l4tdConvCapChart]; rw [hχ_site j, Function.comp_apply, Function.comp_apply]
        have hcap_b := norm_l4BodyPush_capParam_le ht0 hw
        have hraw_b : ‖(l4tdRawChart flipped (σ j) (l4BodyPush_capParam t w)).1‖ ≤ 4 := by
          have hk1 : ∀ z' : ℂ, ‖z'‖ ≤ 2 → ‖(OAIBridge.kinkCoreRaw (σ j) z').1‖ ≤ 2 := fun z' hz' => by
            have hr2 : z'.re ^ 2 + z'.im ^ 2 ≤ 4 := by
              have hns := Complex.normSq_eq_norm_sq z'
              rw [Complex.normSq_apply] at hns
              nlinarith [norm_nonneg z']
            unfold OAIBridge.kinkCoreRaw OAIBridge.kinkH; dsimp only; rw [OAIBridge.kinkG_eq_inv hr2]
            have hd : 0 < z'.re ^ 2 + z'.im ^ 2 + 1 := by positivity
            have hhd : |1 - 2 * (1 / (z'.re ^ 2 + z'.im ^ 2 + 1))| ≤ 1 := by
              rw [abs_le, one_div]; constructor <;>
                nlinarith [mul_inv_cancel₀ hd.ne', inv_pos.mpr hd, show z'.re ^ 2 + z'.im ^ 2 ≥ 0 by positivity]
            have h2 : (1 - 2 * (1 / (z'.re ^ 2 + z'.im ^ 2 + 1))) ^ 2 ≤ 1 := by
              have := sq_abs (1 - 2 * (1 / (z'.re ^ 2 + z'.im ^ 2 + 1))); nlinarith [abs_nonneg (1 - 2 * (1 / (z'.re ^ 2 + z'.im ^ 2 + 1)))]
            have hsq : ‖toComplex z'.re (z'.im * (1 - 2 * (1 / (z'.re ^ 2 + z'.im ^ 2 + 1))))‖ ^ 2 ≤ 4 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [toComplex_re, toComplex_im]
              nlinarith [sq_nonneg z'.im]
            nlinarith [norm_nonneg (toComplex z'.re (z'.im * (1 - 2 * (1 / (z'.re ^ 2 + z'.im ^ 2 + 1)))))]
          have hm2 : ∀ v : ℂ, ‖v‖ < 1 / 4 → ‖Complex.I * (1 - v) / (1 + v)‖ ≤ 2 := fun v hv => by
            rw [norm_div, norm_mul, Complex.norm_I, one_mul]
            have hn : ‖(1 : ℂ) - v‖ ≤ 5 / 4 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
            have hd : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + v‖ := by
              have := norm_sub_norm_le (1 : ℂ) (-v); rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
            exact (div_le_iff₀ (by linarith)).mpr (by linarith)
          set q := l4tdConjFlip flipped (l4BodyPush_capParam t w)
          have hq_lt : ‖q‖ < 1 / 4 := by rw [l4tdConjFlip_norm]; linarith
          have hq1 : ‖q.1‖ < 1 / 4 := (le_max_left _ _).trans_lt hq_lt
          have hq2 : ‖q.2‖ < 1 / 4 := (le_max_right _ _).trans_lt hq_lt
          have ha : ‖(q.1 + q.2) / 2‖ < 1 / 4 := by
            rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith [norm_add_le q.1 q.2]
          have hb' : ‖(q.1 - q.2) / 2‖ < 1 / 4 := by
            rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith [norm_sub_le q.1 q.2]
          change ‖(fsKinkBranchPos (σ j) ((q.1 + q.2) / 2)).1 + (fsKinkBranchNeg (σ j) ((q.1 - q.2) / 2)).1‖ ≤ 4
          refine (norm_add_le _ _).trans ?_
          have hA : ‖(fsKinkBranchPos (σ j) ((q.1 + q.2) / 2)).1‖ ≤ 2 := by
            unfold fsKinkBranchPos; rw [three_mul_fsMobiusPos]; exact hk1 _ (hm2 _ ha)
          have hB : ‖(fsKinkBranchNeg (σ j) ((q.1 - q.2) / 2)).1‖ ≤ 2 := by
            unfold fsKinkBranchNeg; rw [three_mul_fsMobiusNeg]
            have hneg_m2 : ∀ v : ℂ, Complex.I * (v - 1) / (v + 1) = -(Complex.I * (1 - v) / (1 + v)) :=
              fun v => by ring
            have hbm := hm2 (starRingEnd ℂ ((q.1 - q.2) / 2)) (by rw [Complex.norm_conj]; exact hb')
            exact hk1 _ (by rw [hneg_m2, norm_neg]; exact hbm)
          linarith
        rw [mem_closedBall_iff_norm]; change ‖_ + _ - _‖ ≤ _; rw [add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by linarith [OAIBridge.multiKinkRadius_pos k])]
        nlinarith [OAIBridge.multiKinkRadius_pos k]
      have hm_i := (hd₂_in_siteBall i (ball_subset_closedBall hz)).1
      exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint hij)
        (closedBall_subset_closedBall (by linarith [OAIBridge.multiKinkRadius_pos k]) (ball_subset_closedBall hm_i))
        (heq ▸ hmem_j)
  have hd2_disj_surf : ∀ p ∈ C.sites, Disjoint (d₂ p '' ball (0 : ℂ) 1) (g '' C.surface) := by
    rintro _ ⟨i, rfl⟩
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨x, hx, heq⟩
    have hm_i := hd₂_in_siteBall i (ball_subset_closedBall hz)
    by_cases hres : x ∈ LocalResolution.resolvedRegion C t
    · obtain ⟨q, hq, b, hb, rfl⟩ := mem_iUnion₂.mp hres
      obtain ⟨j, rfl⟩ := hq
      have hgx : g (C.cylinderMap (siteOf j) b) = χ (siteOf j) (l4BodyPush_resCyl t b) :=
        hon_cyl (siteOf j) (mem_range_self j) b (a_res.closedStrip_mono hb)
      rw [hgx, hχ_site j, Function.comp_apply, hd₂_site i, Function.comp_apply] at heq
      by_cases hij : i = j
      · subst hij
        have hraw := (l4tdSiteAff_isDiffeo k i).bijective.1 heq
        exact disjoint_left.mp (hd₂_spec i).2.2.2.2.1 (mem_image_of_mem _ hz)
          ⟨_, ⟨b, (show |b.2| ≤ t from hb).trans (by linarith), rfl⟩, hraw⟩
      · have hb_norm : ‖l4BodyPush_resCyl t b‖ < 1 / 4 :=
          (norm_l4BodyPush_resCyl_le ht0 b).trans_lt (by linarith [show |b.2| ≤ t from hb])
        have hfst_le : ‖(l4tdRawChart flipped (σ j) (l4BodyPush_resCyl t b)).1‖ ≤ 4 := by
          have hk1 : ∀ z' : ℂ, ‖z'‖ ≤ 2 → ‖(OAIBridge.kinkCoreRaw (σ j) z').1‖ ≤ 2 := fun z' hz' => by
            have hr2 : z'.re ^ 2 + z'.im ^ 2 ≤ 4 := by
              have hns := Complex.normSq_eq_norm_sq z'
              rw [Complex.normSq_apply] at hns
              nlinarith [norm_nonneg z']
            unfold OAIBridge.kinkCoreRaw OAIBridge.kinkH; dsimp only; rw [OAIBridge.kinkG_eq_inv hr2]
            have hd : 0 < z'.re ^ 2 + z'.im ^ 2 + 1 := by positivity
            have hhd : |1 - 2 * (1 / (z'.re ^ 2 + z'.im ^ 2 + 1))| ≤ 1 := by
              rw [abs_le, one_div]; constructor <;>
                nlinarith [mul_inv_cancel₀ hd.ne', inv_pos.mpr hd, show z'.re ^ 2 + z'.im ^ 2 ≥ 0 by positivity]
            have h2 : (1 - 2 * (1 / (z'.re ^ 2 + z'.im ^ 2 + 1))) ^ 2 ≤ 1 := by
              have := sq_abs (1 - 2 * (1 / (z'.re ^ 2 + z'.im ^ 2 + 1))); nlinarith [abs_nonneg (1 - 2 * (1 / (z'.re ^ 2 + z'.im ^ 2 + 1)))]
            have hsq : ‖toComplex z'.re (z'.im * (1 - 2 * (1 / (z'.re ^ 2 + z'.im ^ 2 + 1))))‖ ^ 2 ≤ 4 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [toComplex_re, toComplex_im]
              nlinarith [sq_nonneg z'.im]
            nlinarith [norm_nonneg (toComplex z'.re (z'.im * (1 - 2 * (1 / (z'.re ^ 2 + z'.im ^ 2 + 1)))))]
          have hm2 : ∀ v : ℂ, ‖v‖ < 1 / 4 → ‖Complex.I * (1 - v) / (1 + v)‖ ≤ 2 := fun v hv => by
            rw [norm_div, norm_mul, Complex.norm_I, one_mul]
            have hn : ‖(1 : ℂ) - v‖ ≤ 5 / 4 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
            have hd : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + v‖ := by
              have := norm_sub_norm_le (1 : ℂ) (-v); rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
            exact (div_le_iff₀ (by linarith)).mpr (by linarith)
          set q := l4tdConjFlip flipped (l4BodyPush_resCyl t b)
          have hq_lt : ‖q‖ < 1 / 4 := by dsimp only [q]; rw [l4tdConjFlip_norm]; exact hb_norm
          have hq1 : ‖q.1‖ < 1 / 4 := (le_max_left _ _).trans_lt hq_lt
          have hq2 : ‖q.2‖ < 1 / 4 := (le_max_right _ _).trans_lt hq_lt
          have ha : ‖(q.1 + q.2) / 2‖ < 1 / 4 := by
            rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith [norm_add_le q.1 q.2]
          have hb' : ‖(q.1 - q.2) / 2‖ < 1 / 4 := by
            rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith [norm_sub_le q.1 q.2]
          change ‖(fsKinkBranchPos (σ j) ((q.1 + q.2) / 2)).1 + (fsKinkBranchNeg (σ j) ((q.1 - q.2) / 2)).1‖ ≤ 4
          refine (norm_add_le _ _).trans ?_
          have hA : ‖(fsKinkBranchPos (σ j) ((q.1 + q.2) / 2)).1‖ ≤ 2 := by
            unfold fsKinkBranchPos; rw [three_mul_fsMobiusPos]; exact hk1 _ (hm2 _ ha)
          have hB : ‖(fsKinkBranchNeg (σ j) ((q.1 - q.2) / 2)).1‖ ≤ 2 := by
            unfold fsKinkBranchNeg; rw [three_mul_fsMobiusNeg]
            have hneg_m2 : ∀ v : ℂ, Complex.I * (v - 1) / (v + 1) = -(Complex.I * (1 - v) / (1 + v)) :=
              fun v => by ring
            have hbm := hm2 (starRingEnd ℂ ((q.1 - q.2) / 2)) (by rw [Complex.norm_conj]; exact hb')
            exact hk1 _ (by rw [hneg_m2, norm_neg]; exact hbm)
          linarith
        have hmem_j : (l4tdSiteAff k j (l4tdRawChart flipped (σ j) (l4BodyPush_resCyl t b))).1 ∈
            closedBall (OAIBridge.multiKinkCenter k j) (2 * OAIBridge.multiKinkRadius k) := by
          rw [mem_closedBall_iff_norm]; change ‖_ + _ - _‖ ≤ _; rw [add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by linarith [OAIBridge.multiKinkRadius_pos k])]
          nlinarith [OAIBridge.multiKinkRadius_pos k]
        exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint hij)
          (closedBall_subset_closedBall (by linarith [OAIBridge.multiKinkRadius_pos k])
            (ball_subset_closedBall (by rw [hd₂_site i] at hm_i; exact hm_i.1)))
          (heq ▸ hmem_j)
    · -- Off resolved region: `g x = F (l_sym.gluedMap C x)`!
      dsimp only [g] at heq
      rw [(hev_off x hres).eq_of_nhds, Function.comp_apply] at heq
      by_cases hoh : l_sym.gluedMap C x ∈ openHemisphere
      · obtain ⟨w, hw, hew⟩ := hoh
        rw [← hew, hF_stereo w hw] at heq
        by_cases hdisk : ∃ j : Fin k, w ∈ closedBall (OAIBridge.multiKinkCenter k j) (OAIBridge.multiKinkRadius k)
        · obtain ⟨j, hj⟩ := hdisk
          by_cases hij : i = j
          · subst hij
            rw [hd₂_site i, Function.comp_apply] at heq
            set u := (OAIBridge.multiKinkRadius k)⁻¹ • (w - OAIBridge.multiKinkCenter k i)
            have hu : ‖u‖ ≤ 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (OAIBridge.multiKinkRadius_pos k).le),
                ← div_eq_inv_mul, div_le_one (OAIBridge.multiKinkRadius_pos k)]
              exact mem_closedBall_iff_norm.mp hj
            have hw_eq : w = OAIBridge.multiKinkCenter k i + OAIBridge.multiKinkRadius k • u := by
              dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (OAIBridge.multiKinkRadius_pos k).ne', one_smul]; ring
            rw [hw_eq, multiKinkCore_eq_siteAff σ hu] at heq
            have hraw := (l4tdSiteAff_isDiffeo k i).bijective.1 heq
            exact disjoint_left.mp (hd₂_spec i).2.2.2.1 (mem_image_of_mem _ hz) ⟨(4 : ℝ) • u, hraw⟩
          · obtain ⟨hfst, _⟩ := OAIBridge.multiKinkCore_maps_disk σ hj
            exact disjoint_left.mp (OAIBridge.multiKink_disks_disjoint hij)
              (closedBall_subset_closedBall (by linarith [OAIBridge.multiKinkRadius_pos k]) (ball_subset_closedBall hm_i.1))
              (heq ▸ closedBall_subset_closedBall (by linarith [OAIBridge.multiKinkRadius_pos k]) hfst)
        · push Not at hdisk
          have hpl : OAIBridge.multiKinkCore σ w = (w, 0) := by
            unfold OAIBridge.multiKinkCore; rw [dite_eq_right (by push Not; exact hdisk)]
          rw [hpl] at heq
          have := congrArg (fun q : complexTwoSpace => q.2.re) heq
          simp only [Complex.zero_re] at this; linarith [hm_i.2.1]
      · have hFx : F (l_sym.gluedMap C x) = J (l_sym.gluedMap C x) := by dsimp only [F]; rw [ite_eq_right hoh]
        rw [hFx] at heq
        have h1 : ‖(J (l_sym.gluedMap C x)).1‖ ≤ 1 / 2 := by
          rw [heq]; exact (mem_ball_zero_iff.mp hm_i.2.2.1).le
        have h2 := hJ_tall _ hoh h1
        rw [heq] at h2; linarith [mem_ball_zero_iff.mp hm_i.2.2.2]
  -- Step 7: Build joint thickenings `(s, w₂)` for each `p = siteOf i ∈ C.sites` via `l4td_exists_raw_joint_thickening`!
  have hjoint : ∀ p ∈ C.sites, ∃ (s : C.ambientSurface × ℂ → complexTwoSpace) (w₂ : ambientSelfMap),
      (∀ u : unitCircle, ThickeningAt s g (C.generatingCircle p .first u)) ∧
      (∀ u : unitCircle, ThickeningAt s g (C.generatingCircle p .second u)) ∧
      (∀ᶠ z in 𝓝ˢ unitCircleSet,
        s (C.generatingCircle p .first (radialDirection z), (1 - ‖z‖ : ℂ)) = d₁ p z) ∧
      (∀ᶠ z in 𝓝ˢ unitCircleSet,
        s (C.generatingCircle p .second (radialDirection z),
          (TorusFactor.second.signedDistance (1 - ‖z‖) : ℂ)) = d₂ p z) ∧
      (∀ z ∈ closedUnitDisk, ThickeningAt w₂ (d₂ p) z) ∧
      NullhomotopicIn (isomorphismLocus ℂ ℂ)
        (fun u : unitCircle => frameTransition (s ∘ C.outletChart p .second 1) w₂ u.val) := by
    rintro _ ⟨i, rfl⟩
    let p := siteOf i
    have hp : p ∈ C.sites := mem_range_self i
    let g_tor : twoTorus → complexTwoSpace := l4tdSiteAffInv k i ∘ g ∘ C.torusInclusion p
    have hg_sm : ∀ x ∈ axes, SmoothAt g_tor x := fun x hx =>
      (((C.diffeoOn_torusInclusion hp).localDiffeoAt x (puncturedTorus_subset_chart (axes_subset_puncturedTorus hx))).smoothAt.thenComp
        (hCaps.surfaceEmbedding.immersionAt _ trivial).smoothAt).thenComp
        (((l4tdSiteAff_isDiffeo k i).flip (l4tdSiteAff_left k i)).localDiffeoAt _).smoothAt
    have hg_neck : ∀ (u : unitCircle) (s : ℝ), |s| < 3 / 2 * t →
        g_tor (u, circleParam s) = l4tdRawChart flipped (σ i) (l4BodyPush_resCyl t (u, s)) := fun u s hs => by
      dsimp only [g_tor, Function.comp_apply]
      change l4tdSiteAffInv k i (g (C.cylinderMap p (u, s))) = _
      dsimp only [g]
      rw [hon_cyl p hp (u, s) (by change |s| ≤ r_res; linarith), hχ_site i, Function.comp_apply, l4tdSiteAff_left]
    have hg_outer : ∀ (s : ℝ), t < s → s < 1 - t → ∀ᶠ u in 𝓝 (1 : unitCircle),
        g_tor (u, circleParam s) = OAIBridge.kinkCoreRaw (σ i) ((4 : ℝ) • l_sym.chart (u, circleParam s)) := by
      intro s hs1 hs2
      have h01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hnot_slit : (1, circleParam s) ∈ slitDomain :=
        ⟨puncturedTorus_subset_chart (axes_subset_puncturedTorus (Or.inl rfl)), fun h => by
          have := (circleParam_eq_of_close (show |s - 0| < 1 by rw [sub_zero, abs_of_pos h01.1]; exact h01.2)).mp
            (h.trans circleParam_zero.symm)
          linarith [h01.1]⟩
      have hnot_res : C.torusInclusion p (1, circleParam s) ∉ LocalResolution.resolvedRegion C t := by
        intro hm
        obtain ⟨q, hq, ⟨u', s'⟩, hs', heq⟩ := mem_iUnion₂.mp hm
        have h1 : C.torusInclusion p (1, circleParam s) = C.torusInclusion q (u', circleParam s') := heq.symm
        obtain ⟨rfl, hteq⟩ := (show p = q ∧ (1, circleParam s) = (u', circleParam s') from by
          have hmem_q : (u', circleParam s') ∈ torusChartSource := (a_res.preimage q hq (u', s') (a_res.closedStrip_mono hs')).1
          exact C.torusInclusion_eq hp hq hnot_slit.1 hmem_q h1)
        have hcs : circleParam s = circleParam s' := congrArg Prod.snd hteq
        have hs't : |s'| ≤ t := hs'
        by_cases h0 : 0 ≤ s'
        · have := (circleParam_eq_of_close (show |s - s'| < 1 by
            rw [abs_lt]; constructor <;> linarith [(abs_le.mp hs't).2, h01.2])).mp hcs
          linarith [(abs_le.mp hs't).2]
        · push Not at h0
          have := (circleParam_eq_of_close (show |s - (s' + 1)| < 1 by
            rw [abs_lt]; constructor <;> linarith [(abs_le.mp hs't).1, h01.1])).mp
            (hcs.trans (by rw [circleParam_add, circleParam_one, mul_one]))
          linarith [(abs_le.mp hs't).1]
      have hch_lt1 : ‖l_sym.chart (1, circleParam s)‖ < 1 := by
        rw [hl_line s h01]
        have hrp := (hr_inc s h01).2
        set y : ℝ := 1 / 4 * (1 - r_prof s) / (1 + r_prof s)
        rw [show toComplex 0 y = y • Complex.I by apply Complex.ext <;> simp [Complex.real_smul],
          norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_lt]
        have hd : 0 < 1 + r_prof s := by linarith
        dsimp only [y]
        constructor <;> [rw [lt_div_iff₀ hd]; rw [div_lt_iff₀ hd]] <;> linarith
      have hcont_t : ContinuousAt (fun u : unitCircle => (u, circleParam s)) 1 :=
        continuousAt_id.prodMk continuousAt_const
      have hcont_ti : ContinuousAt (fun u : unitCircle => C.torusInclusion p (u, circleParam s)) 1 :=
        ((C.diffeoOn_torusInclusion hp).localDiffeoAt (1, circleParam s) hnot_slit.1).smoothAt.continuousAt.tendsto.comp
          hcont_t.tendsto
      have hcont_ch : ContinuousAt (fun u : unitCircle => l_sym.chart (u, circleParam s)) 1 :=
        (l_sym.embedding.localDiffeoAt (1, circleParam s) hnot_slit).smoothAt.continuousAt.tendsto.comp
          hcont_t.tendsto
      filter_upwards [hcont_t.eventually (slitDomain_open.mem_nhds hnot_slit),
        hcont_ti.eventually (hev_off _ hnot_res),
        hcont_ch.norm.eventually (eventually_lt_nhds hch_lt1)] with u hu_sd hu_off hu_n
      dsimp only [g_tor, g, Function.comp_apply]
      rw [hu_off, Function.comp_apply, l_sym.from_torusInclusion hp hu_sd]
      change l4tdSiteAffInv k i (F (splitSphere.stereographic (OAIBridge.multiKinkCenter k i +
          OAIBridge.multiKinkRadius k • l_sym.chart (u, circleParam s)))) = _
      have hball1 : OAIBridge.multiKinkCenter k i + OAIBridge.multiKinkRadius k • l_sym.chart (u, circleParam s) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        calc _ ≤ ‖OAIBridge.multiKinkCenter k i‖ + ‖OAIBridge.multiKinkRadius k • l_sym.chart (u, circleParam s)‖ := norm_add_le _ _
          _ ≤ 1 / 4 + OAIBridge.multiKinkRadius k * 1 := add_le_add (OAIBridge.multiKinkCenter_norm_le k i) (by
              rw [norm_smul, Real.norm_of_nonneg (OAIBridge.multiKinkRadius_pos k).le]
              exact mul_le_mul_of_nonneg_left hu_n.le (OAIBridge.multiKinkRadius_pos k).le)
          _ < 1 := by linarith [OAIBridge.multiKinkRadius_le_eighth k]
      rw [hF_stereo _ hball1, multiKinkCore_eq_siteAff σ hu_n.le, l4tdSiteAff_left]
    obtain ⟨s_tor, w₂_raw, hst1, hst2, hsc1, hsc2, hw2r, hnull_r⟩ :=
      l4td_exists_raw_joint_thickening flipped (σ i) ht0 ht32 hr_inc hl_near
        hg_sm hg_neck hg_outer
        (hraw_site i).2.2.1 (hraw_site i).2.2.2.1 (hraw_site i).1 (fun _ => rfl) (hraw_site i).2.2.2.2.1
        (hd₂_spec i).1 (hd₂_spec i).2.1 (hd₂_spec i).2.2.1
        (r₀ := r_res + r_res) (by linarith [a_res.radius_pos]) (hraw_diffeo i)
    -- Push `(s_tor, w₂_raw)` forward to `C.ambientSurface × ℂ` via left-inverse of `C.torusInclusion p` and `l4tdSiteAff k i`!
    obtain ⟨invT, hinvT⟩ := ((C.diffeoOn_torusInclusion hp).mono
      (axes_subset_puncturedTorus.trans puncturedTorus_subset_chart)).embeddingOn.exists_leftInverseGerms isCompact_axes
    let s_amb : C.ambientSurface × ℂ → complexTwoSpace :=
      l4tdSiteAff k i ∘ s_tor ∘ Prod.map invT id
    let w₂ : ambientSelfMap := l4tdSiteAff k i ∘ w₂_raw
    have hinv_ig (x : twoTorus) (hx : x ∈ axes) : InverseGerms (C.torusInclusion p) invT x :=
      (hinvT x hx).inverseGerms_of_dim_eq
        ((C.diffeoOn_torusInclusion hp).localDiffeoAt x (puncturedTorus_subset_chart (axes_subset_puncturedTorus hx))).same
    have hthick_ax (x : twoTorus) (hx : x ∈ axes) (hsx : ThickeningAt s_tor g_tor x) :
        ThickeningAt s_amb g (C.torusInclusion p x) := by
      have ig := hinv_ig x hx
      have haff : ThickeningAt (l4tdSiteAff k i ∘ s_tor) (g ∘ C.torusInclusion p) x :=
        (hsx.join ((l4tdSiteAff_isDiffeo k i).localDiffeoAt _)).first
          (Eventually.of_forall fun y => by simp [g_tor, l4tdSiteAff_right])
      have hp0 : Prod.map invT id (C.torusInclusion p x, (0 : ℂ)) = (x, 0) := by
        simp [ig.leftInverse_apply]
      refine ⟨(LocalDiffeoAt.prodMap ig.flip.localDiffeoAt (LocalDiffeoAt.id 0)).join
        (hp0.symm ▸ haff.localDiffeoAt), ?_⟩
      have htend : Tendsto invT (𝓝 (C.torusInclusion p x)) (𝓝 x) := by
        simpa only [ig.leftInverse_apply] using ig.flip.smoothAt.continuousAt.tendsto
      filter_upwards [htend.eventually haff.agreesOnZero, ig.rightInverseNear] with y hy hr
      exact hy.trans (congrArg g hr)
    refine ⟨s_amb, w₂,
      fun u => hthick_ax (u, 1) (Or.inr rfl) (hst1 u),
      fun v => hthick_ax (1, v) (Or.inl rfl) (hst2 v),
      hsc1.mono fun z hz => by
        dsimp only [s_amb, d₁, l4tdConvCapChart, Function.comp_apply, Prod.map_apply, id_eq]
        change l4tdSiteAff k i (s_tor (invT (C.torusInclusion p (radialDirection z, 1)), _)) = _
        rw [(hinv_ig _ (Or.inr rfl)).leftInverse_apply,
          show (1 : ℂ) - (‖z‖ : ℂ) = ((1 - ‖z‖ : ℝ) : ℂ) by push_cast; rfl,
          hz, hχ_site i]; rfl,
      hsc2.mono fun z hz => by
        dsimp only [s_amb, Function.comp_apply, Prod.map_apply, id_eq]
        change l4tdSiteAff k i (s_tor (invT (C.torusInclusion p (1, radialDirection z)), _)) = _
        rw [(hinv_ig _ (Or.inl rfl)).leftInverse_apply, hz, hd₂_site i]; rfl,
      fun z hz => by
        rw [hd₂_site i]
        exact (hw2r z hz).join ((l4tdSiteAff_isDiffeo k i).localDiffeoAt _),
      ?_⟩
    -- Notice `frameTransition` is invariant under postcomposition by the diffeomorphism `l4tdSiteAff k i`,
    -- and `s_amb ∘ C.outletChart p .second 1 =ᶠ l4tdSiteAff k i ∘ s_tor ∘ TorusFactor.second.outletCoordinates`!
    have hft_eq : (fun v : unitCircle => frameTransition (s_amb ∘ C.outletChart p .second 1) w₂ v.val) =
        fun v : unitCircle => frameTransition (s_tor ∘ TorusFactor.second.outletCoordinates) w₂_raw v.val := by
      funext v
      have hev : s_amb ∘ C.outletChart p .second 1 =ᶠ[𝓝 (v.val, (0 : ℂ))]
          (l4tdSiteAff k i ∘ (s_tor ∘ TorusFactor.second.outletCoordinates)) := by
        have htend : Tendsto (fun q : complexTwoSpace => (TorusFactor.second.outletCoordinates q).1)
            (𝓝 (v.val, 0)) (𝓝 (1, v)) := by
          have h : Tendsto (fun q : complexTwoSpace => (TorusFactor.second.outletCoordinates q).1)
              (𝓝 (v.val, 0)) (𝓝 (TorusFactor.second.outletCoordinates (v.val, 0)).1) :=
            (continuous_fst.continuousAt.comp
              (TorusFactor.second.localDiffeoAt_outletCoordinates v).smoothAt.continuousAt).tendsto
          have h0 : (TorusFactor.second.outletCoordinates (v.val, 0)).1 = (1, v) := by
            simp [TorusFactor.outletCoordinates, TorusFactor.permute, radialDirection_at]
          rw [h0] at h; exact h
        filter_upwards [htend.eventually (hinv_ig (1, v) (Or.inl rfl)).leftInverseNear] with q hq
        simp only [s_amb, HandleSites.outletChart, rotateNormal_one, Function.comp_apply, id_eq]
        exact congrArg (l4tdSiteAff k i ∘ s_tor) (Prod.ext hq rfl)
      have hj_raw : ThickeningAt (s_tor ∘ TorusFactor.second.outletCoordinates) (d₂_raw i) v.val := by
        refine ⟨(TorusFactor.second.localDiffeoAt_outletCoordinates v).join
          (by simpa [circleInPlane, TorusFactor.outletCoordinates, TorusFactor.permute, radialDirection_at] using
            (hst2 v).localDiffeoAt), ?_⟩
        filter_upwards [hsc2.filter_mono (nhds_le_nhdsSet (mem_unitCircleSet.mpr v.unit))] with z hz
        simpa [TorusFactor.outletCoordinates, TorusFactor.permute, TorusFactor.signedDistance] using hz
      have h1 : verticalDifferential (s_amb ∘ C.outletChart p .second 1) v.val =
          verticalDifferential (l4tdSiteAff k i ∘ (s_tor ∘ TorusFactor.second.outletCoordinates)) v.val := by
        unfold verticalDifferential
        exact differential_congrNear (hev.comp_tendsto (continuousAt_const.prodMk continuousAt_id))
      have haff_ld := (l4tdSiteAff_isDiffeo k i).localDiffeoAt (d₂_raw i v.val)
      have h2 := hj_raw.after (hw2r v.val (mem_closedUnitDisk_iff.mpr v.unit.le)) haff_ld
      rw [frameTransition, h1, ← frameTransition]; exact h2
    rw [hft_eq]; exact hnull_r
  -- Step 8: Invoke `l4BodyPush_exists_towerStage_with_outletDisks`!
  have hd2_emb : ∀ p ∈ C.sites, EmbeddingOn (d₂ p) closedUnitDisk := by
    rintro _ ⟨i, rfl⟩; rw [hd₂_site i]
    exact (hd₂_spec i).2.1.join ((l4tdSiteAff_isDiffeo k i).diffeoOn univ).embeddingOn (mapsTo_univ _ _)
  obtain ⟨st, D_o, hst_sites, hst_bdy, hst_int, hDo_dif, hDo_germ, hDo_img, hDo_disj, hDo_pw⟩ :=
    l4BodyPush_exists_towerStage_with_outletDisks hCaps hj_thick_F hj_null
      hd2_emb hd2_pair hd2_disj_surf hd2_disj_cap hjoint
  have hDo_closed : ∀ i : st.Outlet, D_o i '' zeroSlice closedUnitDisk ⊆ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) (1 / 8) := by
    intro i
    have hi_site : i.1.1.val ∈ C.sites := hst_sites ▸ i.1.1.property
    obtain ⟨j, hj⟩ := hi_site
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    rcases (mem_closedUnitDisk_iff.mp hz).eq_or_lt with h1 | hlt
    · have hlim : D_o i (z, 0) ∈ closure (D_o i '' zeroSlice (ball (0 : ℂ) 1)) := by
        have hseq : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2)) • z, (0 : ℂ))) atTop (𝓝 (z, (0 : ℂ))) := by
          have hcast : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := fun n => by push_cast; ring
          have ht0_seq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
              dsimp only [Function.comp_apply]; rw [hcast n]
          have ht : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
            have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub ht0_seq
            rwa [sub_zero] at hsub
          have htz : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • z) atTop (𝓝 z) := by
            have hsm := ht.smul (tendsto_const_nhds (x := z))
            rwa [one_smul] at hsm
          exact htz.prodMk_nhds (tendsto_const_nhds (x := (0 : ℂ)))
        exact mem_closure_of_tendsto (((hDo_dif i).localDiffeoAt (z, 0) ⟨hz, rfl⟩).smoothAt.continuousAt.tendsto.comp hseq)
          (Eventually.of_forall fun n => mem_image_of_mem _ ⟨mem_ball_zero_iff.mpr (by
            have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hd_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            have hd_le : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 :=
              (div_le_one hn_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
            rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (by linarith)]
            linarith), rfl⟩)
      rw [hDo_img i, ← hj] at hlim
      have hcpt : IsCompact (d₂ (siteOf j) '' closedUnitDisk) :=
        isCompact_closedUnitDisk.image_of_continuousOn (hd2_emb _ (mem_range_self j)).cont
      have hmem := (closure_minimal (image_mono ball_subset_closedBall) hcpt.isClosed) hlim
      obtain ⟨z', hz', hzeq⟩ := hmem
      exact hzeq ▸ (hd₂_in_siteBall j hz').2.2
    · have hmem : D_o i (z, 0) ∈ d₂ i.1.1.val '' ball (0 : ℂ) 1 := by
        rw [← hDo_img i]; exact mem_image_of_mem _ ⟨mem_ball_zero_iff.mpr hlt, rfl⟩
      rw [← hj] at hmem
      obtain ⟨z', hz', hzeq⟩ := hmem
      exact hzeq ▸ (hd₂_in_siteBall j (ball_subset_closedBall hz')).2.2
  refine ⟨st, D_o, hst_bdy.trans hj_germ, hst_int, by rw [hst_sites, hC_ncard],
    hDo_dif, hDo_germ, hDo_closed,
    fun i => (image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl)).trans (hDo_closed i),
    hDo_disj, hDo_pw⟩

/-- **Non-vacuity witness**: balanced 2-kink (`σ = ![true, false]`, `boolSignSum σ = 0`)
`TowerStage .partiallyCapped` in `ball 0 1 ×ˢ ball 0 (1 / 2)` with explicit embedded framed
`.second` teardrop outlet disks `D_o` inside `ball 0 (1 / 2) ×ˢ ball 0 (1 / 8)` and `2` handle sites! -/
theorem l4BodyPush_exists_multiKink_towerStage_balanced_nonvacuous :
    let σ : Fin 2 → Bool := ![true, false]
    OAIBridge.boolSignSum σ = 0 ∧
    ∃ (stage : TowerStage .partiallyCapped) (D_o : stage.Outlet → ambientSelfMap),
      SameBoundaryGerm stage.surface.attachingBoundary.chart id ∧
      stage.interiorSupport ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) (1 / 2) ∧
      stage.surface.sites.sites.ncard = 2 ∧
      (∀ i, DiffeoOn (D_o i) (zeroSlice closedUnitDisk)) ∧
      (∀ i, SameBoundaryGerm (D_o i) (stage.outletCircle i).chart) ∧
      (∀ i, D_o i '' zeroSlice (ball (0 : ℂ) 1) ⊆ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) (1 / 8)) ∧
      (∀ i, Disjoint (D_o i '' zeroSlice (ball (0 : ℂ) 1)) stage.support) ∧
      Pairwise (fun i₁ i₂ => Disjoint (D_o i₁ '' zeroSlice (ball (0 : ℂ) 1))
        (D_o i₂ '' zeroSlice (ball (0 : ℂ) 1))) := by
  intro σ
  refine ⟨by simp [OAIBridge.boolSignSum, σ, Fin.sum_univ_two], ?_⟩
  obtain ⟨st, D_o, h1, h2, h3, h4, h5, _, h7, h8, h9⟩ :=
    l4BodyPush_exists_multiKink_towerStage_with_outletDisks σ
      (U := ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) (1 / 2)) (isOpen_ball.prod isOpen_ball) (fun z hz => by
      by_cases hex : ∃ i : Fin 2, z ∈ closedBall (OAIBridge.multiKinkCenter 2 i) (OAIBridge.multiKinkRadius 2)
      · obtain ⟨i, hi⟩ := hex
        obtain ⟨hfst, hsnd⟩ := OAIBridge.multiKinkCore_maps_disk σ hi
        exact ⟨ball_subset_ball (by norm_num) (OAIBridge.multiKink_disk_subset_half i hfst),
          mem_ball_zero_iff.mpr (lt_of_lt_of_le hsnd (by linarith [OAIBridge.multiKinkRadius_le_eighth 2]))⟩
      · push Not at hex
        have hpl : OAIBridge.multiKinkCore σ z = (z, 0) := by
          unfold OAIBridge.multiKinkCore; rw [dite_eq_right (by push Not; exact hex)]
        rw [hpl]; exact ⟨hz, mem_ball_zero_iff.mpr (by norm_num)⟩)
  exact ⟨st, D_o, h1, h2, h3, h4, h5, h7, h8, h9⟩

end MultiKinkWithOutlets

#print axioms l4td_exists_raw_teardropDisk
#print axioms l4td_convex_embeddedResolution
#print axioms l4td_exists_raw_joint_thickening
#print axioms l4BodyPush_exists_multiKink_towerStage_with_outletDisks
#print axioms l4BodyPush_exists_multiKink_towerStage_balanced_nonvacuous

end Poincare4DModern.Core
