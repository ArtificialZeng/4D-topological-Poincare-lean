import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06C6A_MonoGuideStrips4D
import Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D

/-!
# Frontier #3 `Sub2.4` — Module 06C6B: Monotone 2D Guide-Strip Assembly in `D_q` Coordinates
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_06C6B_MonoCurvesAssembly4D`)

Assembles `n` pairwise-disjoint regular `C^∞` 2D guide strips `Φ : Fin n → Euc 2 → Euc 2`
inside `Metric.ball (0 : Euc 2) R \ Z` from kept-partner punctures `aPt r` (outside
`D_q.φ '' closedBall 0 (20 * cliffR0)`) to permuted parallel-torus endpoints
`D_q.φ (s24cRot45 (0, yEnd (σ r)))` such that:
1. The outer half `s₀ ∈ [-ε, 1/2 + ε]` avoids `D_q.φ '' s24cModelNarrowFootprintDq (1 / 256)`;
2. The crossing band `s₀ ∈ [1/2 - ε, 7/8]` runs vertically along `x = xCol r ∈ (1/100, 1/50)`
   strictly inside the crossing slice `|x - xCol r| < δ_x / 2 ∧ -y_out / 2 < y < y_out / 2`;
3. The inner tail `s₀ ∈ [7/8, 1 + ε]` lies strictly inside `D_q.φ '' interior (s24cModelNarrowFootprintDq (1 / 256))`;
4. The vertical crossing reference segment `D_q.φ (s24cRot45 '' ({xCol r} × [-2 * y_out, y_out]))`
   lies entirely inside the curve `s₀ ↦ Φ r (s₀, 0)` on `(0, 1)` (hence avoids all `Z` and all
   other strips `Φ r'` for `r' ≠ r`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff RealInnerProductSpace

/-! ## Section 1: Finite-Avoidance, Sorting, and Per-Domain 1D Sard Helpers -/

section Helpers06C6B

/-- Per-`r` open-domain 1D simultaneous regular value via Sard's theorem. -/
lemma s24c_06c6b_exists_simultaneous_regular_value_per_domain {n : ℕ}
    (f : Fin n → ℝ → ℝ) (U : Fin n → Set ℝ)
    (hU : ∀ r, IsOpen (U r)) (hf : ∀ r, DifferentiableOn ℝ (f r) (U r))
    {a b : ℝ} (hab : a < b) :
    ∃ v ∈ Set.Ioo a b, ∀ r : Fin n, ∀ t ∈ U r, f r t = v → deriv (f r) t ≠ 0 := by
  let crit (r : Fin n) : Set ℝ := f r '' {t ∈ U r | deriv (f r) t = 0}
  have hzero : ∀ r : Fin n, volume (crit r) = 0 := fun r => by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f := f r) (f' := fderiv ℝ (f r)) (s := {t ∈ U r | deriv (f r) t = 0}) ?_ ?_
    · intro t ht
      exact ((hf r t ht.1).differentiableAt ((hU r).mem_nhds ht.1)).hasFDerivAt.hasFDerivWithinAt
    · intro t ht
      change LinearMap.det (fderiv ℝ (f r) t).toLinearMap = 0
      rw [LinearMap.det_ring]
      have hfd : fderiv ℝ (f r) t = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (f r) t) :=
        ((hf r t ht.1).differentiableAt ((hU r).mem_nhds ht.1)).hasDerivAt.hasFDerivAt.fderiv
      change fderiv ℝ (f r) t 1 = 0
      rw [hfd]; simp [ht.2]
  have hunion : volume (⋃ r : Fin n, crit r) = 0 := measure_iUnion_null hzero
  have hIoo_ne : volume (Set.Ioo a b) ≠ 0 :=
    isOpen_Ioo.measure_ne_zero volume (Set.nonempty_Ioo.mpr hab)
  have hnot_sub : ¬ Set.Ioo a b ⊆ ⋃ r : Fin n, crit r := fun hsub =>
    hIoo_ne (measure_mono_null hsub hunion)
  obtain ⟨v, hvI, hvNot⟩ := Set.not_subset.mp hnot_sub
  exact ⟨v, hvI, fun r t htU hft hder => hvNot (Set.mem_iUnion.mpr ⟨r, t, ⟨htU, hder⟩, hft⟩)⟩

/-- Any nonempty open interval `(a, b)` contains a nonempty closed subinterval `[c, d]` disjoint
from any finite set `S : Set ℝ`. -/
lemma s24c_06c6b_exists_finite_avoid_subinterval {S : Set ℝ} (hS : S.Finite)
    {a b : ℝ} (hab : a < b) :
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧ Disjoint (Set.Icc c d) S := by
  have hopen : IsOpen (Set.Ioo a b \ S) := isOpen_Ioo.sdiff hS.isClosed
  have hne : (Set.Ioo a b \ S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
    exact Set.infinite_Ioo hab (hS.subset hemp)
  obtain ⟨m, hm⟩ := hne
  obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp hopen m hm
  refine ⟨m - δ / 2, m + δ / 2, ?_, by linarith, ?_, ?_⟩
  · exact (hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_nonpos (by linarith)]; linarith)).1.1
  · exact (hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_nonneg (by linarith)]; linarith)).1.2
  · rw [Set.disjoint_left]
    intro x hx hxS
    have hxb : x ∈ Metric.ball m δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    exact (hball hxb).2 hxS

/-- Any injective function `f : Fin n → ℝ` admits a sorting permutation `σ : Equiv.Perm (Fin n)`
making `f ∘ σ` strictly increasing. -/
lemma s24c_06c6b_exists_sorted_perm {n : ℕ} {f : Fin n → ℝ} (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (f ∘ σ) := by
  classical
  let s : Finset ℝ := Finset.univ.image f
  have hcard : s.card = n := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let e : Fin n ≃o s := (s.orderIsoOfFin hcard)
  have hmem (i : Fin n) : ∃ j : Fin n, f j = (e i).1 := by
    have := (e i).2
    rwa [Finset.mem_image] at this
  choose g hg using hmem
  have hg_inj : Function.Injective g := fun i₁ i₂ hEq => by
    apply e.injective; apply Subtype.ext
    rw [← hg i₁, ← hg i₂, hEq]
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨σ, fun i₁ i₂ hlt => ?_⟩
  change f (g i₁) < f (g i₂)
  rw [hg i₁, hg i₂]
  exact e.strictMono hlt

/-- Given finite `S : Set ℝ` and `a < b`, produces strictly increasing `x : Fin n → ℝ` in `(a, b)`
disjoint from `S`. -/
lemma s24c_06c6b_exists_finite_avoid_cols {S : Set ℝ} (hS : S.Finite)
    {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ ∀ r : Fin n, x r ∈ Set.Ioo a b ∧ x r ∉ S := by
  obtain ⟨c, d, hac, hcd, hdb, hdisj⟩ := s24c_06c6b_exists_finite_avoid_subinterval hS hab
  let x : Fin n → ℝ := fun r => c + (d - c) * ((r : ℝ) + 1) / ((n : ℝ) + 1)
  have hden : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨x, fun r₁ r₂ hlt => ?_, fun r => ?_⟩
  · dsimp only [x]
    have hlt' : (r₁ : ℝ) < (r₂ : ℝ) := by exact_mod_cast hlt
    have hnum : (d - c) * ((r₁ : ℝ) + 1) < (d - c) * ((r₂ : ℝ) + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith [div_lt_div_of_pos_right hnum hden]
  · have hr_ge : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r.1]
    have hr_le : (r : ℝ) + 1 ≤ (n : ℝ) := by
      have : r.1 + 1 ≤ n := r.2
      exact_mod_cast this
    have hlo : c ≤ x r := by
      dsimp only [x]; have : 0 ≤ (d - c) * ((r : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
      linarith
    have hhi : x r ≤ d := by
      dsimp only [x]
      have h1 : ((r : ℝ) + 1) / ((n : ℝ) + 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
      have h2 : (d - c) * (((r : ℝ) + 1) / ((n : ℝ) + 1)) ≤ d - c := by nlinarith
      rw [mul_div_assoc]; linarith
    exact ⟨⟨by linarith, by linarith⟩, fun hxS => Set.disjoint_left.mp hdisj ⟨hlo, hhi⟩ hxS⟩

/-- Rotated `D_q` embedding `p ↦ D_q.φ (s24cRot45 p)`. -/
def s24cDqRot (D_q : EmbeddedDisc2D) (p : Euc 2) : Euc 2 :=
  D_q.φ (s24cRot45 p)

/-- Inverse of rotated `D_q` embedding `w ↦ s24cRot45 (D_q.φ_inv w)`. -/
def s24cDqRotInv (D_q : EmbeddedDisc2D) (w : Euc 2) : Euc 2 :=
  s24cRot45 (D_q.φ_inv w)

lemma s24cDqRot_left_inv (D_q : EmbeddedDisc2D) {p : Euc 2} (hp : p ∈ Metric.ball (0 : Euc 2) 2) :
    s24cDqRotInv D_q (s24cDqRot D_q p) = p := by
  dsimp only [s24cDqRot, s24cDqRotInv]
  have hrot : s24cRot45 p ∈ Metric.ball (0 : Euc 2) 2 := by
    rw [mem_ball_zero_iff, s24cRot45_norm]; exact mem_ball_zero_iff.mp hp
  rw [D_q.left_inv _ hrot, s24cRot45_invol]

lemma s24cDqRot_right_inv (D_q : EmbeddedDisc2D) {w : Euc 2} (hw : w ∈ D_q.openImg) :
    s24cDqRot D_q (s24cDqRotInv D_q w) = w := by
  dsimp only [s24cDqRot, s24cDqRotInv]
  rw [s24cRot45_invol, D_q.right_inv w hw]

lemma s24cDqRot_mem_openImg (D_q : EmbeddedDisc2D) {p : Euc 2} (hp : p ∈ Metric.ball (0 : Euc 2) 2) :
    s24cDqRot D_q p ∈ D_q.openImg := by
  rw [← D_q.maps_to]
  exact ⟨s24cRot45 p, by rw [mem_ball_zero_iff, s24cRot45_norm]; exact mem_ball_zero_iff.mp hp, rfl⟩

lemma s24cDqRot_contDiffOn (D_q : EmbeddedDisc2D) :
    ContDiffOn ℝ ∞ (s24cDqRot D_q) (Metric.ball (0 : Euc 2) 2) :=
  D_q.cd_φ.comp s24cRot45CLM.contDiff.contDiffOn fun p hp => by
    rw [mem_ball_zero_iff, s24cRot45_norm]; exact mem_ball_zero_iff.mp hp

lemma s24cDqRotInv_contDiffOn (D_q : EmbeddedDisc2D) :
    ContDiffOn ℝ ∞ (s24cDqRotInv D_q) D_q.openImg :=
  s24cRot45CLM.contDiff.comp_contDiffOn D_q.cd_inv

lemma s24cDqRot_injOn (D_q : EmbeddedDisc2D) :
    Set.InjOn (s24cDqRot D_q) (Metric.ball (0 : Euc 2) 2) := fun p₁ hp₁ p₂ hp₂ hEq => by
  have := congrArg (s24cDqRotInv D_q) hEq
  rwa [s24cDqRot_left_inv D_q hp₁, s24cDqRot_left_inv D_q hp₂] at this

lemma s24cDqRot_fderiv_inj (D_q : EmbeddedDisc2D) {p : Euc 2} (hp : p ∈ Metric.ball (0 : Euc 2) 2) :
    Function.Injective (fderiv ℝ (s24cDqRot D_q) p) := by
  have hf : ContDiffAt ℝ ∞ (s24cDqRot D_q) p :=
    (s24cDqRot_contDiffOn D_q).contDiffAt (Metric.isOpen_ball.mem_nhds hp)
  have hg : ContDiffAt ℝ ∞ (s24cDqRotInv D_q) (s24cDqRot D_q p) :=
    (s24cDqRotInv_contDiffOn D_q).contDiffAt (D_q.isOpen_img.mem_nhds (s24cDqRot_mem_openImg D_q hp))
  have hinv : s24cDqRotInv D_q ∘ s24cDqRot D_q =ᶠ[𝓝 p] id :=
    Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hp) fun q hq => s24cDqRot_left_inv D_q hq
  have hcomp : (fderiv ℝ (s24cDqRotInv D_q) (s24cDqRot D_q p)).comp (fderiv ℝ (s24cDqRot D_q) p) =
      ContinuousLinearMap.id ℝ (Euc 2) := by
    rw [← fderiv_comp p (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
      hinv.fderiv_eq, fderiv_id]
  intro a b hab
  have ha := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hcomp
  have hb := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hcomp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
  rw [← ha, hab, hb]

end Helpers06C6B

/-! ## Section 2: Inner Smooth Ray-to-Vertical + Nested L-Turn Curve in Rotated `(x, y)` Plane -/

section InnerCurve06C6B

/-- Smooth graph coordinate `x(y)` transitioning from the radial ray `(-y) * tan α` on `y ≤ y_A`
to the vertical line `x = x_c` on `y ≥ y_B`. -/
def s24cRayToVertX (α x_c y_A y_B y : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((y - y_A) / (y_B - y_A))) * ((-y) * Real.tan α) +
    Real.smoothTransition ((y - y_A) / (y_B - y_A)) * x_c

lemma s24c_contDiff_rayToVertX (α x_c y_A y_B : ℝ) :
    ContDiff ℝ ∞ (s24cRayToVertX α x_c y_A y_B) := by
  have hβ : ContDiff ℝ ∞ (fun y : ℝ => Real.smoothTransition ((y - y_A) / (y_B - y_A))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact ((contDiff_const.sub hβ).mul (contDiff_id.neg.mul contDiff_const)).add
    (hβ.mul contDiff_const)

lemma s24c_rayToVertX_of_le {α x_c y_A y_B y : ℝ} (hAB : y_A < y_B) (hy : y ≤ y_A) :
    s24cRayToVertX α x_c y_A y_B y = (-y) * Real.tan α := by
  dsimp only [s24cRayToVertX]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

lemma s24c_rayToVertX_of_ge {α x_c y_A y_B y : ℝ} (hAB : y_A < y_B) (hy : y_B ≤ y) :
    s24cRayToVertX α x_c y_A y_B y = x_c := by
  dsimp only [s24cRayToVertX]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))]
  ring

/-- Smooth nested L-turn curve `u ↦ (x_c - d * ramp(u/d), (y_e - d*c) + d * cap(u/d))`.
- For `u ≤ 0`: vertical line `(x_c, y_e - d*c + u)`;
- For `u ≥ d`: horizontal line `(x_c + d*c - u, y_e)`, hitting `(0, y_e)` at `u = x_c + d*c`. -/
def s24cLTurnCurve (x_c y_e d u : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![x_c - d * s24cSmoothRamp (u / d),
    (y_e - d * s24cCapConst) + d * s24cSmoothCap (u / d)]

lemma s24c_contDiff_lTurnCurve (x_c y_e d : ℝ) :
    ContDiff ℝ ∞ (s24cLTurnCurve x_c y_e d) := by
  have hpi : ContDiff ℝ ∞ (fun u : ℝ => ![x_c - d * s24cSmoothRamp (u / d),
      (y_e - d * s24cCapConst) + d * s24cSmoothCap (u / d)]) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const.sub (contDiff_const.mul (s24c_contDiff_smoothRamp.comp (contDiff_id.div_const d)))
    · exact contDiff_const.add (contDiff_const.mul (s24c_contDiff_smoothCap.comp (contDiff_id.div_const d)))
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp hpi

lemma s24c_lTurnCurve_of_nonpos {x_c y_e d u : ℝ} (hd : 0 < d) (hu : u ≤ 0) :
    s24cLTurnCurve x_c y_e d u = WithLp.toLp 2 ![x_c, (y_e - d * s24cCapConst) + u] := by
  have hud : u / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu hd.le
  ext i; fin_cases i
  · change x_c - d * s24cSmoothRamp (u / d) = x_c
    rw [s24c_smoothRamp_of_nonpos hud, mul_zero, sub_zero]
  · change (y_e - d * s24cCapConst) + d * s24cSmoothCap (u / d) = (y_e - d * s24cCapConst) + u
    rw [s24c_smoothCap_of_nonpos hud, mul_div_cancel₀ u hd.ne']

lemma s24c_lTurnCurve_of_ge {x_c y_e d u : ℝ} (hd : 0 < d) (hu : d ≤ u) :
    s24cLTurnCurve x_c y_e d u = WithLp.toLp 2 ![(x_c + d * s24cCapConst) - u, y_e] := by
  have hud : 1 ≤ u / d := (one_le_div hd).mpr hu
  ext i; fin_cases i
  · change x_c - d * s24cSmoothRamp (u / d) = (x_c + d * s24cCapConst) - u
    rw [s24c_smoothRamp_of_one_le hud, mul_sub, mul_div_cancel₀ u hd.ne']; ring
  · change (y_e - d * s24cCapConst) + d * s24cSmoothCap (u / d) = y_e
    rw [s24c_smoothCap_of_one_le hud]; ring

lemma s24c_lTurnCurve_diff_eq (x_c y_e d u : ℝ) (hd : 0 < d) :
    (s24cLTurnCurve x_c y_e d u) 1 - (s24cLTurnCurve x_c y_e d u) 0 =
      (y_e - d * s24cCapConst - x_c) + u := by
  change ((y_e - d * s24cCapConst) + d * s24cSmoothCap (u / d)) -
      (x_c - d * s24cSmoothRamp (u / d)) = _
  have hsum := s24c_smoothRamp_add_cap (u / d)
  have hmul : d * (s24cSmoothRamp (u / d) + s24cSmoothCap (u / d)) = u := by
    rw [hsum, mul_div_cancel₀ u hd.ne']
  linarith

lemma s24c_lTurnCurve_injective {x_c y_e d : ℝ} (hd : 0 < d) :
    Function.Injective (s24cLTurnCurve x_c y_e d) := fun u₁ u₂ hEq => by
  have h1 := s24c_lTurnCurve_diff_eq x_c y_e d u₁ hd
  have h2 := s24c_lTurnCurve_diff_eq x_c y_e d u₂ hd
  rw [hEq] at h1; linarith

lemma s24c_lTurnCurve_deriv_ne_zero {x_c y_e d : ℝ} (hd : 0 < d) (u : ℝ) :
    deriv (s24cLTurnCurve x_c y_e d) u ≠ 0 := by
  intro h0
  let ψ : Euc 2 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) -
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  have hcomp : HasDerivAt (ψ ∘ s24cLTurnCurve x_c y_e d) (ψ (deriv (s24cLTurnCurve x_c y_e d) u)) u :=
    ψ.hasFDerivAt.comp_hasDerivAt u (((s24c_contDiff_lTurnCurve x_c y_e d).differentiable (by simp) u).hasDerivAt)
  have heq : (ψ ∘ s24cLTurnCurve x_c y_e d) = fun s => (y_e - d * s24cCapConst - x_c) + s :=
    funext fun s => s24c_lTurnCurve_diff_eq x_c y_e d s hd
  have h1 : HasDerivAt (fun s : ℝ => (y_e - d * s24cCapConst - x_c) + s) 1 u :=
    (hasDerivAt_id u).const_add _
  rw [heq] at hcomp
  have hv := hcomp.unique h1
  rw [h0, map_zero] at hv
  norm_num at hv

lemma s24c_lTurnCurve_bounds {x_c y_e d u : ℝ} (hd : 0 < d) :
    (s24cLTurnCurve x_c y_e d u) 0 ≤ x_c ∧
    (s24cLTurnCurve x_c y_e d u) 1 ≤ y_e ∧
    (u ≤ d → x_c - d ≤ (s24cLTurnCurve x_c y_e d u) 0) ∧
    (d ≤ u → (s24cLTurnCurve x_c y_e d u) 1 = y_e) ∧
    (0 ≤ u → y_e - d * s24cCapConst ≤ (s24cLTurnCurve x_c y_e d u) 1) := by
  have hr_nn : 0 ≤ s24cSmoothRamp (u / d) := by
    by_cases h0 : u ≤ 0
    · rw [s24c_smoothRamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg h0 hd.le)]
    · push Not at h0
      have := s24c_smoothRamp_mono (show (0 : ℝ) ≤ u / d by positivity)
      rwa [s24c_smoothRamp_of_nonpos le_rfl] at this
  have hc_le : s24cSmoothCap (u / d) ≤ s24cCapConst := by
    by_cases h1 : 1 ≤ u / d
    · rw [s24c_smoothCap_of_one_le h1]
    · push Not at h1
      exact (s24c_smoothCap_mono h1.le)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change x_c - d * s24cSmoothRamp (u / d) ≤ x_c; nlinarith
  · change (y_e - d * s24cCapConst) + d * s24cSmoothCap (u / d) ≤ y_e; nlinarith
  · intro hud
    change x_c - d ≤ x_c - d * s24cSmoothRamp (u / d)
    have hle1 : s24cSmoothRamp (u / d) ≤ 1 := by
      have h1 := s24c_smoothRamp_mono ((div_le_one hd).mpr hud)
      rw [s24c_smoothRamp_of_one_le le_rfl] at h1
      linarith [s24c_capConst_bounds.1]
    nlinarith
  · intro hdu
    change (y_e - d * s24cCapConst) + d * s24cSmoothCap (u / d) = y_e
    rw [s24c_smoothCap_of_one_le ((one_le_div hd).mpr hdu)]; ring
  · intro hu0
    change y_e - d * s24cCapConst ≤ (y_e - d * s24cCapConst) + d * s24cSmoothCap (u / d)
    have hnn : 0 ≤ s24cSmoothCap (u / d) := by
      have := s24c_smoothCap_mono (show (0 : ℝ) ≤ u / d by positivity)
      rwa [s24c_smoothCap_of_nonpos le_rfl] at this
    nlinarith

/-- Combined smooth planar inner curve `y_lin ↦ innerCurve y_lin` on `ℝ`:
- On `y_lin ≤ y_A`: radial ray `((-y_lin) * tan α, y_lin)`;
- On `y_A ≤ y_lin ≤ y_B`: smooth bend `(s24cRayToVertX α x_c y_A y_B y_lin, y_lin)`;
- On `y_B ≤ y_lin ≤ y_e - d * s24cCapConst`: vertical line `(x_c, y_lin)`;
- On `y_lin ≥ y_e - d * s24cCapConst`: smooth L-turn to `(0, y_e)` at `y_lin = y_e + x_c`. -/
def s24cInnerPlanarCurve (α x_c y_e d y_A y_B y_lin : ℝ) : Euc 2 :=
  if y_lin < y_e - d * s24cCapConst then
    WithLp.toLp 2 ![s24cRayToVertX α x_c y_A y_B y_lin, y_lin]
  else
    s24cLTurnCurve x_c y_e d (y_lin - (y_e - d * s24cCapConst))

lemma s24c_innerPlanarCurve_eq_graph {α x_c y_e d y_A y_B y_lin : ℝ}
    (hd : 0 < d) (hAB : y_A < y_B) (hBy : y_B < y_e - d * s24cCapConst)
    (hy : y_lin ≤ y_e - d * s24cCapConst) :
    s24cInnerPlanarCurve α x_c y_e d y_A y_B y_lin =
      WithLp.toLp 2 ![s24cRayToVertX α x_c y_A y_B y_lin, y_lin] := by
  dsimp only [s24cInnerPlanarCurve]
  split_ifs with hlt
  · rfl
  · have heq : y_lin = y_e - d * s24cCapConst := le_antisymm hy (not_lt.mp hlt)
    rw [heq, sub_self, s24c_lTurnCurve_of_nonpos hd le_rfl, add_zero,
      s24c_rayToVertX_of_ge hAB hBy.le]

lemma s24c_innerPlanarCurve_eq_lTurn {α x_c y_e d y_A y_B y_lin : ℝ}
    (hd : 0 < d) (hAB : y_A < y_B) (hy : y_B ≤ y_lin) :
    s24cInnerPlanarCurve α x_c y_e d y_A y_B y_lin =
      s24cLTurnCurve x_c y_e d (y_lin - (y_e - d * s24cCapConst)) := by
  dsimp only [s24cInnerPlanarCurve]
  split_ifs with hlt
  · rw [s24c_rayToVertX_of_ge hAB hy, s24c_lTurnCurve_of_nonpos hd (by linarith)]
    ext i; fin_cases i <;> simp
  · rfl

lemma s24c_contDiff_innerPlanarCurve {α x_c y_e d y_A y_B : ℝ}
    (hd : 0 < d) (hAB : y_A < y_B) (hBy : y_B < y_e - d * s24cCapConst) :
    ContDiff ℝ ∞ (s24cInnerPlanarCurve α x_c y_e d y_A y_B) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hlt : y < y_e - d * s24cCapConst
  · have hev : s24cInnerPlanarCurve α x_c y_e d y_A y_B =ᶠ[𝓝 y]
        fun s => WithLp.toLp 2 ![s24cRayToVertX α x_c y_A y_B s, s] :=
      Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun s hs =>
        s24c_innerPlanarCurve_eq_graph hd hAB hBy (le_of_lt hs)
    have hcd : ContDiff ℝ ∞ (fun s : ℝ => WithLp.toLp 2 ![s24cRayToVertX α x_c y_A y_B s, s]) := by
      have hpi : ContDiff ℝ ∞ (fun s : ℝ => ![s24cRayToVertX α x_c y_A y_B s, s]) := by
        rw [contDiff_pi]; intro i; fin_cases i
        · exact s24c_contDiff_rayToVertX α x_c y_A y_B
        · exact contDiff_id
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp hpi
    exact hcd.contDiffAt.congr_of_eventuallyEq hev
  · have hgt : y_B < y := by linarith
    have hev : s24cInnerPlanarCurve α x_c y_e d y_A y_B =ᶠ[𝓝 y]
        fun s => s24cLTurnCurve x_c y_e d (s - (y_e - d * s24cCapConst)) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun s hs =>
        s24c_innerPlanarCurve_eq_lTurn hd hAB (le_of_lt hs)
    have hcd : ContDiff ℝ ∞ (fun s : ℝ => s24cLTurnCurve x_c y_e d (s - (y_e - d * s24cCapConst))) :=
      (s24c_contDiff_lTurnCurve x_c y_e d).comp (contDiff_id.sub contDiff_const)
    exact hcd.contDiffAt.congr_of_eventuallyEq hev

lemma s24c_innerPlanarCurve_deriv_ne_zero {α x_c y_e d y_A y_B : ℝ}
    (hd : 0 < d) (hAB : y_A < y_B) (hBy : y_B < y_e - d * s24cCapConst) (y : ℝ) :
    deriv (s24cInnerPlanarCurve α x_c y_e d y_A y_B) y ≠ 0 := by
  by_cases hlt : y < y_e - d * s24cCapConst
  · have hev : s24cInnerPlanarCurve α x_c y_e d y_A y_B =ᶠ[𝓝 y]
        fun s => WithLp.toLp 2 ![s24cRayToVertX α x_c y_A y_B s, s] :=
      Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun s hs =>
        s24c_innerPlanarCurve_eq_graph hd hAB hBy (le_of_lt hs)
    intro h0
    let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hcomp := p1.hasFDerivAt.comp_hasDerivAt y
      (((s24c_contDiff_innerPlanarCurve hd hAB hBy).differentiable (by simp) y).hasDerivAt)
    have hev1 : (p1 ∘ s24cInnerPlanarCurve α x_c y_e d y_A y_B) =ᶠ[𝓝 y] id :=
      hev.mono fun s hs => by change (s24cInnerPlanarCurve α x_c y_e d y_A y_B s) 1 = s; rw [hs]; rfl
    have h1 := (hasDerivAt_id y).congr_of_eventuallyEq hev1
    have hv := hcomp.unique h1
    rw [h0, map_zero] at hv; norm_num at hv
  · have hgt : y_B < y := by linarith
    have hev : s24cInnerPlanarCurve α x_c y_e d y_A y_B =ᶠ[𝓝 y]
        fun s => s24cLTurnCurve x_c y_e d (s - (y_e - d * s24cCapConst)) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun s hs =>
        s24c_innerPlanarCurve_eq_lTurn hd hAB (le_of_lt hs)
    rw [hev.deriv_eq]
    have hsh : deriv (fun s : ℝ => s24cLTurnCurve x_c y_e d (s - (y_e - d * s24cCapConst))) y =
        deriv (s24cLTurnCurve x_c y_e d) (y - (y_e - d * s24cCapConst)) := by
      have h1 := ((s24c_contDiff_lTurnCurve x_c y_e d).differentiable (by simp) _).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => s - (y_e - d * s24cCapConst)) 1 y :=
        (hasDerivAt_id y).sub_const _
      have h3 := h1.scomp y h2
      rw [one_smul] at h3
      exact h3.deriv
    rw [hsh]
    exact s24c_lTurnCurve_deriv_ne_zero hd _

lemma s24c_innerPlanarCurve_injective {α x_c y_e d y_A y_B : ℝ}
    (hd : 0 < d) (hAB : y_A < y_B) (hBy : y_B < y_e - d * s24cCapConst) :
    Function.Injective (s24cInnerPlanarCurve α x_c y_e d y_A y_B) := fun y₁ y₂ hEq => by
  by_cases h1 : y₁ < y_e - d * s24cCapConst <;> by_cases h2 : y₂ < y_e - d * s24cCapConst
  · rw [s24c_innerPlanarCurve_eq_graph hd hAB hBy h1.le,
      s24c_innerPlanarCurve_eq_graph hd hAB hBy h2.le] at hEq
    simpa using congrArg (fun p : Euc 2 => p 1) hEq
  · rw [s24c_innerPlanarCurve_eq_graph hd hAB hBy h1.le,
      s24c_innerPlanarCurve_eq_lTurn hd hAB (by linarith)] at hEq
    have hy2 := (s24c_lTurnCurve_bounds (x_c := x_c) (y_e := y_e) (u := y₂ - (y_e - d * s24cCapConst)) hd).2.2.2.2
      (by linarith)
    have hproj := congrArg (fun p : Euc 2 => p 1) hEq
    simp only [Matrix.cons_val_one] at hproj
    linarith
  · rw [s24c_innerPlanarCurve_eq_lTurn hd hAB (by linarith),
      s24c_innerPlanarCurve_eq_graph hd hAB hBy h2.le] at hEq
    have hy1 := (s24c_lTurnCurve_bounds (x_c := x_c) (y_e := y_e) (u := y₁ - (y_e - d * s24cCapConst)) hd).2.2.2.2
      (by linarith)
    have hproj := congrArg (fun p : Euc 2 => p 1) hEq
    simp only [Matrix.cons_val_one] at hproj
    linarith
  · rw [s24c_innerPlanarCurve_eq_lTurn hd hAB (by linarith),
      s24c_innerPlanarCurve_eq_lTurn hd hAB (by linarith)] at hEq
    have hsub := s24c_lTurnCurve_injective hd hEq
    linarith

lemma s24c_innerPlanarCurve_disjoint_of_lt
    {α₁ α₂ x₁ x₂ y₁ y₂ d y_A y_B : ℝ}
    (hd : 0 < d) (hAB : y_A < y_B) (hB0 : y_B < 0)
    (hBy₁ : y_B < y₁ - d * s24cCapConst) (hBy₂ : y_B < y₂ - d * s24cCapConst)
    (hα_lt : Real.tan α₁ < Real.tan α₂) (hx_lt : x₁ + d < x₂) (hy_lt : y₁ < y₂)
    (hy₁_pos : d * s24cCapConst < y₁) :
    Disjoint (Set.range (s24cInnerPlanarCurve α₁ x₁ y₁ d y_A y_B))
      (Set.range (s24cInnerPlanarCurve α₂ x₂ y₂ d y_A y_B)) := by
  rw [Set.disjoint_left]
  rintro p ⟨s₁, rfl⟩ ⟨s₂, hEq⟩
  -- Compare `p = curve1 s₁ = curve2 s₂` by whether `s₂ ≤ y_B`, `s₂ ∈ [y_B, y₂ - d*c + d]`, or `s₂ ≥ y₂ - d*c + d`:
  have h1_le_x : ∀ s, y_B ≤ s → (s24cInnerPlanarCurve α₁ x₁ y₁ d y_A y_B s) 0 ≤ x₁ := fun s hs => by
    rw [s24c_innerPlanarCurve_eq_lTurn hd hAB hs]
    exact (s24c_lTurnCurve_bounds hd).1
  have h1_le_y : ∀ s, (s24cInnerPlanarCurve α₁ x₁ y₁ d y_A y_B s) 1 ≤ y₁ := fun s => by
    by_cases hlt : s < y₁ - d * s24cCapConst
    · rw [s24c_innerPlanarCurve_eq_graph hd hAB hBy₁ hlt.le]
      change s ≤ y₁; linarith [s24c_capConst_bounds.1, hd]
    · rw [s24c_innerPlanarCurve_eq_lTurn hd hAB (by linarith)]
      exact (s24c_lTurnCurve_bounds hd).2.1
  have h1_y_of_ltB : ∀ s, s < y_B → (s24cInnerPlanarCurve α₁ x₁ y₁ d y_A y_B s) 1 = s := fun s hs => by
    rw [s24c_innerPlanarCurve_eq_graph hd hAB hBy₁ (by linarith)]; rfl
  have h2_y_of_geB : ∀ s, y_B ≤ s → y_B ≤ (s24cInnerPlanarCurve α₂ x₂ y₂ d y_A y_B s) 1 := fun s hs => by
    by_cases hlt : s < y₂ - d * s24cCapConst
    · rw [s24c_innerPlanarCurve_eq_graph hd hAB hBy₂ hlt.le]; exact hs
    · rw [s24c_innerPlanarCurve_eq_lTurn hd hAB hs]
      have := (s24c_lTurnCurve_bounds (x_c := x₂) (y_e := y₂) (u := s - (y₂ - d * s24cCapConst)) hd).2.2.2.2
        (by linarith)
      linarith
  have h1_y_of_geB : ∀ s, y_B ≤ s → y_B ≤ (s24cInnerPlanarCurve α₁ x₁ y₁ d y_A y_B s) 1 := fun s hs => by
    by_cases hlt : s < y₁ - d * s24cCapConst
    · rw [s24c_innerPlanarCurve_eq_graph hd hAB hBy₁ hlt.le]; exact hs
    · rw [s24c_innerPlanarCurve_eq_lTurn hd hAB hs]
      have := (s24c_lTurnCurve_bounds (x_c := x₁) (y_e := y₁) (u := s - (y₁ - d * s24cCapConst)) hd).2.2.2.2
        (by linarith)
      linarith
  by_cases hs1 : s₁ < y_B
  · by_cases hs2 : s₂ < y_B
    · -- Both in graph region `< y_B < 0`: `y` equal forces `s₁ = s₂ < 0`, then `X₁ s₁ < X₂ s₁`!
      rw [s24c_innerPlanarCurve_eq_graph hd hAB hBy₁ (by linarith),
        s24c_innerPlanarCurve_eq_graph hd hAB hBy₂ (by linarith)] at hEq
      have hs_eq : s₁ = s₂ := by simpa using congrArg (fun q : Euc 2 => q 1) hEq.symm
      subst hs_eq
      have hx_eq : s24cRayToVertX α₁ x₁ y_A y_B s₁ = s24cRayToVertX α₂ x₂ y_A y_B s₁ := by
        simpa using congrArg (fun q : Euc 2 => q 0) hEq.symm
      dsimp only [s24cRayToVertX] at hx_eq
      set β := Real.smoothTransition ((s₁ - y_A) / (y_B - y_A))
      have hβ0 : 0 ≤ β := Real.smoothTransition.nonneg _
      have hβ1 : β ≤ 1 := Real.smoothTransition.le_one _
      have hs1_neg : 0 < -s₁ := by linarith
      have hray_lt : (-s₁) * Real.tan α₁ < (-s₁) * Real.tan α₂ := mul_lt_mul_of_pos_left hα_lt hs1_neg
      nlinarith
    · push Not at hs2
      have hpy1 : (s24cInnerPlanarCurve α₁ x₁ y₁ d y_A y_B s₁) 1 = s₁ := h1_y_of_ltB s₁ hs1
      have hpy2 : y_B ≤ (s24cInnerPlanarCurve α₂ x₂ y₂ d y_A y_B s₂) 1 := h2_y_of_geB s₂ hs2
      rw [hEq] at hpy2; linarith
  · push Not at hs1
    by_cases hs2 : s₂ < y_B
    · have hpy1 := h1_y_of_geB s₁ hs1
      have hpy2 : (s24cInnerPlanarCurve α₂ x₂ y₂ d y_A y_B s₂) 1 = s₂ := by
        rw [s24c_innerPlanarCurve_eq_graph hd hAB hBy₂ (by linarith)]; rfl
      rw [hEq] at hpy2; linarith
    · push Not at hs2
      -- Both `≥ y_B`: both on L-turn!
      have hx1 : (s24cInnerPlanarCurve α₁ x₁ y₁ d y_A y_B s₁) 0 ≤ x₁ := h1_le_x s₁ hs1
      have hy1 : (s24cInnerPlanarCurve α₁ x₁ y₁ d y_A y_B s₁) 1 ≤ y₁ := h1_le_y s₁
      by_cases hturn : s₂ - (y₂ - d * s24cCapConst) ≤ d
      · have hx2 : x₂ - d ≤ (s24cInnerPlanarCurve α₂ x₂ y₂ d y_A y_B s₂) 0 := by
          rw [s24c_innerPlanarCurve_eq_lTurn hd hAB hs2]
          exact (s24c_lTurnCurve_bounds hd).2.2.1 hturn
        rw [hEq] at hx2; linarith
      · push Not at hturn
        have hy2 : (s24cInnerPlanarCurve α₂ x₂ y₂ d y_A y_B s₂) 1 = y₂ := by
          rw [s24c_innerPlanarCurve_eq_lTurn hd hAB hs2]
          exact (s24c_lTurnCurve_bounds hd).2.2.2.1 hturn.le
        rw [hEq] at hy2; linarith

end InnerCurve06C6B

/-! ## Section 3: Main Monotone 2D Guide-Strip Assembly (`s24c_06c6b_exists_mono_2d_guide_strips`) -/

section MainAssembly06C6B

/-- **Monotone 2D Guide-Strip Assembly (`s24c_06c6b_exists_mono_2d_guide_strips`)**:
Given `D_q.openImg ⊆ ball 0 R`, `n` pairwise-distinct start points `aPt r ∈ ball 0 R \ Z`
outside `D_q.φ '' closedBall 0 (20 * cliffR0)`, and `n` distinct tiny positive target heights
`yEnd r ∈ (0, 1/64)` below every positive `y`-coord of `Z ∩ D_q.openImg`, produces a
permutation `σ : Equiv.Perm (Fin n)`, pairwise-disjoint regular `C^∞` 2D guide strips
`Φ : Fin n → Euc 2 → Euc 2`, width `ε ∈ (0, 1/32)`, column coordinates `xCol r ∈ (1/100, 1/50)`,
column half-width `δ_x > 0`, and crossing-band height `y_out ∈ (0, 1/64)` such that:
- `Φ r 0 = aPt r` and `Φ r (1, 0) = D_q.φ (s24cRot45 (0, yEnd (σ r)))`;
- `Φ r '' ([-ε, 1 + ε] × [-ε, ε]) ⊆ ball 0 R \ Z`, pairwise disjoint across `r`;
- Outer half `s₀ ∈ [-ε, 1/2 + ε]` avoids `D_q.φ '' s24cModelNarrowFootprintDq (1 / 256)`;
- Crossing band `s₀ ∈ [1/2 - ε, 7/8]` lands in `D_q.φ '' s24cRot45 '' {|x - xCol r| < δ_x/2 ∧ |y| < y_out/2}`;
- Inner tail `s₀ ∈ [7/8, 1 + ε]` lands in `D_q.φ '' interior (s24cModelNarrowFootprintDq (1 / 256))`;
- The full vertical crossing reference segment `D_q.φ '' (s24cRot45 '' ({xCol r} × [-2 * y_out, y_out]))`
  is contained in `(fun s₀ => Φ r (s₀, 0)) '' Set.Ioo 0 1`! -/
set_option maxHeartbeats 2400000 in
theorem s24c_06c6b_exists_mono_2d_guide_strips
    {R : ℝ} (hR : 0 < R)
    (D_q : EmbeddedDisc2D) (hDq_sub : D_q.openImg ⊆ Metric.ball (0 : Euc 2) R)
    (n : ℕ) (aPt : Fin n → Euc 2) (yEnd : Fin n → ℝ)
    {Z : Set (Euc 2)} (hZ : Z.Finite)
    (ha_in : ∀ r, aPt r ∈ Metric.ball (0 : Euc 2) R)
    (ha_Z : ∀ r, aPt r ∉ Z)
    (ha_inj : Function.Injective aPt)
    (ha_out : ∀ r, aPt r ∉ D_q.φ '' Metric.closedBall (0 : Euc 2) (20 * cliffR0))
    (hy_pos : ∀ r, 0 < yEnd r)
    (hy_inj : Function.Injective yEnd)
    (hy_small : ∀ r, yEnd r < 1 / 64)
    (hy_Z_strip : ∀ r, ∀ z ∈ Z, z ∈ D_q.openImg →
      (s24cDqRotInv D_q z) 1 ≤ 0 ∨ yEnd r < (s24cDqRotInv D_q z) 1) :
    ∃ (σ : Equiv.Perm (Fin n)) (Φ : Fin n → Euc 2 → Euc 2) (ε δ_x y_out : ℝ) (xCol : Fin n → ℝ),
      0 < ε ∧ ε < 1 / 32 ∧
      0 < δ_x ∧ δ_x < 1 / 200 ∧
      0 < y_out ∧ y_out ≤ 5 / (64 * Real.sqrt 2) ∧
      (∀ r, 0 < xCol r ∧ xCol r < 1 / 50) ∧
      (∀ r₁ r₂, r₁ ≠ r₂ → 4 * δ_x ≤ |xCol r₁ - xCol r₂|) ∧
      (∀ r, 2 * y_out < yEnd (σ r)) ∧
      (∀ r, ContDiff ℝ ∞ (Φ r)) ∧
      (∀ r, ∀ s : Euc 2, s 0 ∈ Set.Ioo (-(2 * ε)) (1 + 2 * ε) → |s 1| < 2 * ε →
        Function.Bijective (fderiv ℝ (Φ r) s)) ∧
      (∀ r, Set.InjOn (Φ r) {s : Euc 2 | s 0 ∈ Set.Ioo (-(2 * ε)) (1 + 2 * ε) ∧ |s 1| < 2 * ε}) ∧
      (∀ r, Φ r 0 = aPt r ∧
        Φ r (WithLp.toLp 2 ![(1 : ℝ), 0]) = s24cDqRot D_q (WithLp.toLp 2 ![0, yEnd (σ r)])) ∧
      (∀ r (s : Euc 2), s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε →
        Φ r s ∈ Metric.ball (0 : Euc 2) R ∧ Φ r s ∉ Z) ∧
      (Pairwise fun r₁ r₂ => Disjoint
        (Φ r₁ '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})
        (Φ r₂ '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})) ∧
      -- (1) Outer half `[-ε, 1/2 + ε]` avoids `D_q.φ '' s24cModelNarrowFootprintDq (1/256)`:
      (∀ r (s : Euc 2), s 0 ∈ Set.Icc (-ε) (1 / 2 + ε) → |s 1| ≤ ε →
        Φ r s ∉ D_q.φ '' s24cModelNarrowFootprintDq (1 / 256)) ∧
      -- (2) Crossing band `[1/2 - ε, 7/8]` lands in `{|x - xCol r| < δ_x/2 ∧ |y| < y_out/2}`:
      (∀ r (s : Euc 2), s 0 ∈ Set.Icc (1 / 2 - ε) (7 / 8) → |s 1| ≤ ε →
        Φ r s ∈ D_q.openImg ∧
        |(s24cDqRotInv D_q (Φ r s)) 0 - xCol r| < δ_x / 2 ∧
        |(s24cDqRotInv D_q (Φ r s)) 1| < y_out / 2) ∧
      -- (3) Inner tail `[7/8, 1 + ε]` lands in `D_q.φ '' interior (s24cModelNarrowFootprintDq (1/256))`:
      (∀ r (s : Euc 2), s 0 ∈ Set.Icc (7 / 8) (1 + ε) → |s 1| ≤ ε →
        Φ r s ∈ D_q.φ '' interior (s24cModelNarrowFootprintDq (1 / 256))) ∧
      -- (4) Full vertical crossing reference segment lies on `(fun s₀ => Φ r (s₀, 0)) '' Ioo 0 1`:
      (∀ r (y : ℝ), y ∈ Set.Icc (-(2 * y_out)) y_out →
        s24cDqRot D_q (WithLp.toLp 2 ![xCol r, y]) ∈
          (fun s₀ : ℝ => Φ r (WithLp.toLp 2 ![s₀, 0])) '' Set.Ioo (0 : ℝ) 1) := by
  classical
  -- Degenerate `n = 0` case:
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨Equiv.refl _, fun r => r.elim0, 1 / 64, 1 / 400, 1 / 256, fun r => r.elim0,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
      fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0,
      fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0,
      fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0,
      fun r => r.elim0⟩
    have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    rw [le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))]
    nlinarith
  have hne_n : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩
  -- Step 1: Upper radius `r_hi ∈ (20 * cliffR0, 1]` strictly below all `‖D_q.φ_inv (aPt r)‖`.
  have h20c_lt_half : 20 * cliffR0 < 1 / 2 := by
    have hsq : (20 * cliffR0) ^ 2 = 25 / 128 := by rw [mul_pow, cliffR0_sq]; norm_num
    nlinarith [cliffR0_pos]
  let S_aIn : Finset (Fin n) := Finset.univ.filter fun r => aPt r ∈ D_q.openImg
  let r_hi : ℝ := min 1 (if h : S_aIn.Nonempty then S_aIn.inf' h (fun r => ‖D_q.φ_inv (aPt r)‖) else 1)
  have hr_hi_gt : 20 * cliffR0 < r_hi := by
    refine lt_min (by linarith) ?_
    split_ifs with h
    · refine (Finset.lt_inf'_iff h).mpr fun r hr => ?_
      have hmem : aPt r ∈ D_q.openImg := (Finset.mem_filter.mp hr).2
      by_contra hle; push Not at hle
      exact ha_out r ⟨D_q.φ_inv (aPt r), mem_closedBall_zero_iff.mpr hle, D_q.right_inv _ hmem⟩
    · linarith
  have hr_hi_le1 : r_hi ≤ 1 := min_le_left _ _
  have ha_out_rhi : ∀ r : Fin n, ∀ ρ < r_hi, aPt r ∉ D_q.φ '' Metric.closedBall (0 : Euc 2) ρ := by
    rintro r ρ hρ ⟨u, hu, heq⟩
    have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans_lt (by linarith))
    have hopen : aPt r ∈ D_q.openImg := by rw [← D_q.maps_to]; exact ⟨u, hu2, heq⟩
    have hrS : r ∈ S_aIn := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hopen⟩
    have hneS : S_aIn.Nonempty := ⟨r, hrS⟩
    have hle_inf : r_hi ≤ ‖D_q.φ_inv (aPt r)‖ := by
      have h1 : r_hi ≤ if h : S_aIn.Nonempty then S_aIn.inf' h (fun r => ‖D_q.φ_inv (aPt r)‖) else 1 :=
        min_le_right _ _
      rw [dite_eq_left hneS] at h1
      exact h1.trans (Finset.inf'_le (fun r => ‖D_q.φ_inv (aPt r)‖) hrS)
    rw [← heq, D_q.left_inv u hu2] at hle_inf
    linarith [mem_closedBall_zero_iff.mp hu]
  -- Step 2: `Z`-free annulus `[r_0, r_3] ⊂ (20 * cliffR0, r_hi)`.
  let S_Znorm : Set ℝ := (fun z => ‖D_q.φ_inv z‖) '' (Z ∩ D_q.openImg)
  have hSZnorm_fin : S_Znorm.Finite := (hZ.inter_of_left _).image _
  obtain ⟨r_0, r_3, hr0_gt, hr03, hr3_lt, hAnn_disj_Z⟩ :=
    s24c_06c6b_exists_finite_avoid_subinterval hSZnorm_fin hr_hi_gt
  have hr0_pos : 0 < r_0 := (mul_pos (by norm_num) cliffR0_pos).trans hr0_gt
  have hr3_le1 : r_3 ≤ 1 := hr3_lt.le.trans hr_hi_le1
  have hZ_not_in_ann : ∀ z ∈ Z, z ∈ D_q.openImg → ‖s24cDqRotInv D_q z‖ ∉ Set.Icc r_0 r_3 := by
    intro z hz hzo hmem
    dsimp only [s24cDqRotInv] at hmem
    rw [s24cRot45_norm] at hmem
    exact Set.disjoint_left.mp hAnn_disj_Z hmem ⟨z, ⟨hz, hzo⟩, rfl⟩
  -- Step 3: Route `n` disjoint smooth 2D strips `Φ_0 r` from `aPt r` to `n` tiny points inside `ball 0 (r_0 / 4)`.
  let Z_0 : Set (Euc 2) := Z ∪ {D_q.φ 0}
  have hZ0_fin : Z_0.Finite := hZ.union (Set.finite_singleton _)
  let S_Zy : Set ℝ := (fun z => (s24cDqRotInv D_q z) 1) '' (Z_0 ∩ D_q.openImg)
  obtain ⟨y_t, hyt_sm, hyt_props⟩ :=
    s24c_06c6b_exists_finite_avoid_cols ((hZ0_fin.inter_of_left _).image _)
      (show (0 : ℝ) < r_0 / 4 by positivity) n
  let c_0 : Fin n → Euc 2 := fun r => s24cDqRot D_q (WithLp.toLp 2 ![0, y_t r])
  have hc0_norm (r : Fin n) : ‖(WithLp.toLp 2 ![0, y_t r] : Euc 2)‖ = y_t r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (hyt_props r).1.1.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hc0_ball2 (r : Fin n) : WithLp.toLp 2 ![0, y_t r] ∈ Metric.ball (0 : Euc 2) 2 :=
    mem_ball_zero_iff.mpr (by rw [hc0_norm r]; linarith [(hyt_props r).1.2, hr3_le1, hr03])
  have hc0_in (r : Fin n) : c_0 r ∈ Metric.ball (0 : Euc 2) R :=
    hDq_sub (s24cDqRot_mem_openImg D_q (hc0_ball2 r))
  have hc0_not_Z0 (r : Fin n) : c_0 r ∉ Z_0 := fun hmem => by
    have hopen := s24cDqRot_mem_openImg D_q (hc0_ball2 r)
    have hy_eq : (s24cDqRotInv D_q (c_0 r)) 1 = y_t r := by
      dsimp only [c_0]; rw [s24cDqRot_left_inv D_q (hc0_ball2 r)]; rfl
    exact (hyt_props r).2 ⟨c_0 r, ⟨hmem, hopen⟩, hy_eq⟩
  have ha_not_Z0 (r : Fin n) : aPt r ∉ Z_0 := by
    rintro (hZ_in | h0_in)
    · exact ha_Z r hZ_in
    · rw [Set.mem_singleton_iff] at h0_in
      exact ha_out r ⟨0, mem_closedBall_self (mul_nonneg (by norm_num) cliffR0_pos.le), h0_in.symm⟩
  have ha_ne_c0 (r₁ r₂ : Fin n) : aPt r₁ ≠ c_0 r₂ := fun hEq => by
    apply ha_out_rhi r₁ (r_0 / 4) (by linarith)
    refine ⟨s24cRot45 (WithLp.toLp 2 ![0, y_t r₂]), ?_, hEq.symm⟩
    rw [mem_closedBall_zero_iff, s24cRot45_norm, hc0_norm r₂]; exact (hyt_props r₂).1.2.le
  have hc0_inj : Function.Injective c_0 := fun r₁ r₂ hEq => by
    have h1 := s24cDqRot_injOn D_q (hc0_ball2 r₁) (hc0_ball2 r₂) hEq
    exact hyt_sm.injective (by simpa using congrArg (fun p : Euc 2 => p 1) h1)
  obtain ⟨Φ_0, ε₀, hε₀_pos, hΦ0_cd, hΦ0_bij, hΦ0_end, hΦ0_in, hΦ0_pw⟩ :=
    swarmNeckGlue_exists_disjoint_2d_strips_in_ball hR n aPt c_0 hZ0_fin
      (fun r => ⟨ha_in r, hc0_in r⟩) (fun r => ⟨ha_not_Z0 r, hc0_not_Z0 r⟩) ha_ne_c0
      (fun r₁ r₂ hne => ⟨fun h => hne (ha_inj h), fun h => hne (hc0_inj h)⟩)
  -- Base outer curves `γ_0 r (t) = Φ_0 r (t, 0)`:
  let γ_0 (r : Fin n) (t : ℝ) : Euc 2 := Φ_0 r (WithLp.toLp 2 ![t, 0])
  have hγ0_cd (r : Fin n) : ContDiff ℝ ∞ (γ_0 r) := by
    have hax : ContDiff ℝ ∞ (fun t : ℝ => (WithLp.toLp 2 ![t, 0] : Euc 2)) := by
      have hpi : ContDiff ℝ ∞ (fun t : ℝ => ![t, (0 : ℝ)]) := by
        rw [contDiff_pi]; intro i; fin_cases i; exact contDiff_id; exact contDiff_const
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp hpi
    exact (hΦ0_cd r).1.comp hax
  have hγ0_inj (r : Fin n) : Function.Injective (γ_0 r) := fun t₁ t₂ hEq => by
    have := (Φ_0 r).injective hEq
    simpa using congrArg (fun p : Euc 2 => p 0) this
  have hγ0_reg (r : Fin n) (t : ℝ) : deriv (γ_0 r) t ≠ 0 := fun h0 => by
    have hax : HasDerivAt (fun s : ℝ => (WithLp.toLp 2 ![s, 0] : Euc 2)) (WithLp.toLp 2 ![1, 0]) t := by
      have h1 : HasDerivAt (fun s : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0] + s • WithLp.toLp 2 ![(1 : ℝ), 0])
          ((1 : ℝ) • WithLp.toLp 2 ![(1 : ℝ), 0]) t :=
        ((hasDerivAt_id t).smul_const (WithLp.toLp 2 ![(1 : ℝ), 0])).const_add _
      have heq : (fun s : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0] + s • WithLp.toLp 2 ![(1 : ℝ), 0]) =
          fun s : ℝ => (WithLp.toLp 2 ![s, 0] : Euc 2) := funext fun s => by ext i; fin_cases i <;> simp
      rw [heq, one_smul] at h1; exact h1
    have hcomp := (((hΦ0_cd r).1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hax
    have heq := hcomp.deriv; rw [h0] at heq
    have hinj := (hΦ0_bij r (WithLp.toLp 2 ![t, 0])).1
    have hveq : (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) = 0 := hinj (heq.symm.trans (map_zero _).symm)
    have := congrArg (fun p : Euc 2 => p 0) hveq; norm_num at this
  have hγ0_in (r : Fin n) {t : ℝ} (ht : t ∈ Set.Icc (-ε₀) (1 + ε₀)) :
      γ_0 r t ∈ Metric.ball (0 : Euc 2) R ∧ γ_0 r t ∉ Z_0 :=
    hΦ0_in r (WithLp.toLp 2 ![t, 0]) (by simpa using ht) (by simp; linarith)
  have hγ0_pw : Pairwise fun r₁ r₂ =>
      Disjoint (γ_0 r₁ '' Set.Icc (-ε₀) (1 + ε₀)) (γ_0 r₂ '' Set.Icc (-ε₀) (1 + ε₀)) := fun r₁ r₂ hne => by
    refine (hΦ0_pw hne).mono ?_ ?_ <;> (rintro _ ⟨t, ht, rfl⟩; exact ⟨WithLp.toLp 2 ![t, 0], ⟨by simpa using ht, by simp; linarith⟩, rfl⟩)
  -- Step 4: Simultaneous regular radius `r_D' ∈ ((r_0 + 2 * r_3)/3, r_3)` for `t ↦ ‖s24cDqRotInv D_q (γ_0 r t)‖`.
  let U_in (r : Fin n) : Set ℝ := Set.Ioo (-ε₀) (1 + ε₀) ∩ γ_0 r ⁻¹' D_q.openImg
  have hUin_open (r : Fin n) : IsOpen (U_in r) :=
    isOpen_Ioo.inter (D_q.isOpen_img.preimage (hγ0_cd r).continuous)
  let ρ_0 (r : Fin n) (t : ℝ) : ℝ := ‖s24cDqRotInv D_q (γ_0 r t)‖
  have hρ0_cd (r : Fin n) : ContDiffOn ℝ ∞ (ρ_0 r) (U_in r) := fun t ht => by
    have hrot_cd : ContDiffAt ℝ ∞ (fun s => s24cDqRotInv D_q (γ_0 r s)) t :=
      ((s24cDqRotInv_contDiffOn D_q).contDiffAt (D_q.isOpen_img.mem_nhds ht.2)).comp t (hγ0_cd r).contDiffAt
    have hne0 : s24cDqRotInv D_q (γ_0 r t) ≠ 0 := fun h0 => by
      have hq : γ_0 r t = D_q.φ 0 := by
        have := congrArg (s24cDqRot D_q) h0
        rw [s24cDqRot_right_inv D_q ht.2] at this
        simpa [s24cDqRot, s24cRot45] using this
      exact (hγ0_in r ⟨ht.1.1.le, ht.1.2.le⟩).2 (Or.inr hq)
    exact (hrot_cd.norm ℝ hne0).contDiffWithinAt
  obtain ⟨r_D', hrD'_I, hrD'_reg⟩ := s24c_06c6b_exists_simultaneous_regular_value_per_domain
    ρ_0 U_in hUin_open (fun r => (hρ0_cd r).differentiableOn (by simp))
    (show (r_0 + 2 * r_3) / 3 < r_3 by linarith)
  have hrD'_gt0 : r_0 < r_D' := by linarith [hrD'_I.1]
  have hrD'_lt3 : r_D' < r_3 := hrD'_I.2
  have hrD'_pos : 0 < r_D' := hr0_pos.trans hrD'_gt0
  -- Step 5: First hit `t_first r ∈ (0, 1)` of `D_q.φ '' closedBall 0 r_D'` with `deriv (ρ_0 r) (t_first r) < 0`.
  let K_rD' : Set (Euc 2) := D_q.φ '' Metric.closedBall (0 : Euc 2) r_D'
  have hKrD'_cpt : IsCompact K_rD' :=
    (isCompact_closedBall (0 : Euc 2) r_D').image_of_continuousOn
      (D_q.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))
  have hKrD'_sub_open : K_rD' ⊆ D_q.openImg := by
    rw [← D_q.maps_to]; exact Set.image_mono (Metric.closedBall_subset_ball (by linarith))
  have hKrD'_iff : ∀ w : Euc 2, w ∈ K_rD' ↔ w ∈ D_q.openImg ∧ ‖s24cDqRotInv D_q w‖ ≤ r_D' := fun w => by
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 :=
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans_lt (by linarith))
      refine ⟨by rw [← D_q.maps_to]; exact ⟨u, hu2, rfl⟩, ?_⟩
      dsimp only [s24cDqRotInv]; rw [s24cRot45_norm, D_q.left_inv u hu2]
      exact mem_closedBall_zero_iff.mp hu
    · rintro ⟨hopen, hle⟩
      dsimp only [s24cDqRotInv] at hle; rw [s24cRot45_norm] at hle
      exact ⟨D_q.φ_inv w, mem_closedBall_zero_iff.mpr hle, D_q.right_inv w hopen⟩
  let S_hit (r : Fin n) : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ γ_0 r ⁻¹' K_rD'
  have hShit_cl (r : Fin n) : IsClosed (S_hit r) :=
    isClosed_Icc.inter (hKrD'_cpt.isClosed.preimage (hγ0_cd r).continuous)
  have hShit_ne (r : Fin n) : (S_hit r).Nonempty := by
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    have h1 : γ_0 r 1 = c_0 r := (hΦ0_end r).2
    rw [h1, hKrD'_iff]
    refine ⟨s24cDqRot_mem_openImg D_q (hc0_ball2 r), ?_⟩
    dsimp only [c_0]; rw [s24cDqRot_left_inv D_q (hc0_ball2 r), hc0_norm r]
    linarith [(hyt_props r).1.2]
  have hShit_bdd (r : Fin n) : BddBelow (S_hit r) := ⟨0, fun t ht => ht.1.1⟩
  let t_first (r : Fin n) : ℝ := sInf (S_hit r)
  have htfirst_mem (r : Fin n) : t_first r ∈ S_hit r :=
    (hShit_cl r).csInf_mem (hShit_ne r) (hShit_bdd r)
  have htfirst_pos (r : Fin n) : 0 < t_first r := by
    have hge : 0 ≤ t_first r := (htfirst_mem r).1.1
    refine lt_of_le_of_ne hge fun h0 => ?_
    have h0in := (htfirst_mem r).2
    rw [← h0] at h0in
    have hγ00 : γ_0 r 0 = aPt r := (hΦ0_end r).1
    rw [hγ00] at h0in
    exact ha_out_rhi r r_D' (hrD'_lt3.trans hr3_lt) h0in
  have htfirst_lt1 (r : Fin n) : t_first r < 1 := by
    have hle : t_first r ≤ 1 := (htfirst_mem r).1.2
    have hopen1 : γ_0 r 1 ∈ D_q.openImg ∧ ‖s24cDqRotInv D_q (γ_0 r 1)‖ < r_D' := by
      have h1 : γ_0 r 1 = c_0 r := (hΦ0_end r).2
      rw [h1]; refine ⟨s24cDqRot_mem_openImg D_q (hc0_ball2 r), ?_⟩
      dsimp only [c_0]; rw [s24cDqRot_left_inv D_q (hc0_ball2 r), hc0_norm r]
      linarith [(hyt_props r).1.2]
    have h1U : (1 : ℝ) ∈ U_in r := ⟨⟨by linarith, by linarith⟩, hopen1.1⟩
    have hcont := (hρ0_cd r).continuousOn.continuousAt ((hUin_open r).mem_nhds h1U)
    have hev := (hcont.eventually (isOpen_Iio.mem_nhds hopen1.2)).and ((hUin_open r).mem_nhds h1U)
    rw [Metric.eventually_nhds_iff_ball] at hev
    obtain ⟨η, hη0, hη⟩ := hev
    let t' := max (1 / 2) (1 - η / 2)
    have ht'_ball : t' ∈ Metric.ball (1 : ℝ) η := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right (1 / 2 : ℝ) (1 - η / 2), max_lt (by norm_num : (1 / 2 : ℝ) < 1) (by linarith : 1 - η / 2 < 1)]
    have ht'_in : t' ∈ S_hit r := by
      refine ⟨⟨by linarith [le_max_left (1 / 2 : ℝ) (1 - η / 2)],
        (max_lt (by norm_num : (1 / 2 : ℝ) < 1) (by linarith : 1 - η / 2 < 1)).le⟩, ?_⟩
      rw [hKrD'_iff]; exact ⟨(hη t' ht'_ball).2.2, (hη t' ht'_ball).1.le⟩
    exact (csInf_le (hShit_bdd r) ht'_in).trans_lt (max_lt (by norm_num) (by linarith))
  have htfirst_U (r : Fin n) : t_first r ∈ U_in r :=
    ⟨⟨by linarith [htfirst_pos r], by linarith [htfirst_lt1 r]⟩, hKrD'_sub_open (htfirst_mem r).2⟩
  have hpre_out (r : Fin n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < t_first r) :
      γ_0 r t ∉ K_rD' := fun hm =>
    not_lt_of_ge (csInf_le (hShit_bdd r) ⟨⟨ht0, ht1.le.trans (htfirst_lt1 r).le⟩, hm⟩) ht1
  have hρ0_first (r : Fin n) : ρ_0 r (t_first r) = r_D' := by
    have hle : ρ_0 r (t_first r) ≤ r_D' := ((hKrD'_iff _).mp (htfirst_mem r).2).2
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    have hcont := (hρ0_cd r).continuousOn.continuousAt ((hUin_open r).mem_nhds (htfirst_U r))
    have hev := (hcont.eventually (isOpen_Iio.mem_nhds hlt)).and ((hUin_open r).mem_nhds (htfirst_U r))
    rw [Metric.eventually_nhds_iff_ball] at hev
    obtain ⟨η, hη0, hη⟩ := hev
    let t' := max 0 (t_first r - η / 2)
    have ht'_lt : t' < t_first r := max_lt (htfirst_pos r) (by linarith)
    have ht'_ball : t' ∈ Metric.ball (t_first r) η := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right (0 : ℝ) (t_first r - η / 2), ht'_lt]
    exact hpre_out r (le_max_left _ _) ht'_lt
      ((hKrD'_iff _).mpr ⟨(hη t' ht'_ball).2.2, (hη t' ht'_ball).1.le⟩)
  have hρ0_deriv_neg' (r : Fin n) : deriv (ρ_0 r) (t_first r) < 0 := by
    have hne0 : deriv (ρ_0 r) (t_first r) ≠ 0 := hrD'_reg r (t_first r) (htfirst_U r) (hρ0_first r)
    refine lt_of_le_of_ne ?_ hne0
    have hda : HasDerivAt (ρ_0 r) (deriv (ρ_0 r) (t_first r)) (t_first r) :=
      (((hρ0_cd r).contDiffAt ((hUin_open r).mem_nhds (htfirst_U r))).differentiableAt (by simp)).hasDerivAt
    by_contra hpos; push Not at hpos
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hda).mono_left
      (nhdsWithin_mono _ (fun t (ht : t < t_first r) => ne_of_lt ht))
    have hpos_ev := hslope.eventually (isOpen_Ioi.mem_nhds hpos)
    have hmem_Iio : ∀ᶠ t in 𝓝[<] (t_first r), t < t_first r := self_mem_nhdsWithin
    have hmem_U : ∀ᶠ t in 𝓝[<] (t_first r), t ∈ U_in r :=
      nhdsWithin_le_nhds ((hUin_open r).mem_nhds (htfirst_U r))
    have hmem_pos : ∀ᶠ t in 𝓝[<] (t_first r), 0 < t :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (htfirst_pos r))
    obtain ⟨t', ⟨⟨⟨hsl, ht'_lt⟩, hU'⟩, ht'0⟩⟩ := (((hpos_ev.and hmem_Iio).and hmem_U).and hmem_pos).exists
    rw [slope_def_field] at hsl
    have hden : t' - t_first r < 0 := by linarith
    have hmul := mul_neg_of_pos_of_neg hsl hden
    rw [div_mul_cancel₀ _ hden.ne] at hmul
    exact hpre_out r ht'0.le ht'_lt ((hKrD'_iff _).mpr ⟨hU'.2, by linarith [hρ0_first r]⟩)
  -- Step 6: First-hit angles `α_init r ∈ (-π, π]` (pairwise distinct!) and cyclic sorting permutation `π_cyc` + `σ`!
  have hα_ex (r : Fin n) : ∃ θ ∈ Set.Ioc (-Real.pi) Real.pi,
      s24cPolar r_D' θ = s24cDqRotInv D_q (γ_0 r (t_first r)) :=
    s24c_exists_polar_angle hrD'_pos (hρ0_first r)
  choose α_init hα_Ioc hα_pol using hα_ex
  have hα_inj : Function.Injective α_init := fun r₁ r₂ hEq => by
    by_contra hne
    have hinv_eq : s24cDqRotInv D_q (γ_0 r₁ (t_first r₁)) = s24cDqRotInv D_q (γ_0 r₂ (t_first r₂)) := by
      rw [← hα_pol r₁, ← hα_pol r₂, hEq]
    have hγ_eq : γ_0 r₁ (t_first r₁) = γ_0 r₂ (t_first r₂) := by
      have := congrArg (s24cDqRot D_q) hinv_eq
      rwa [s24cDqRot_right_inv D_q (htfirst_U r₁).2, s24cDqRot_right_inv D_q (htfirst_U r₂).2] at this
    exact Set.disjoint_left.mp (hγ0_pw hne)
      ⟨t_first r₁, ⟨by linarith [htfirst_pos r₁], by linarith [htfirst_lt1 r₁]⟩, rfl⟩
      ⟨t_first r₂, ⟨by linarith [htfirst_pos r₂], by linarith [htfirst_lt1 r₂]⟩, hγ_eq.symm⟩
  obtain ⟨π_α, hπα_sm⟩ := s24c_06c6b_exists_sorted_perm hα_inj
  obtain ⟨π_y, hπy_sm⟩ := s24c_06c6b_exists_sorted_perm hy_inj
  -- Permutation `σ := π_y ∘ π_α⁻¹` maps `r` to the `yEnd`-index matching `r`'s cyclic rank `π_α.symm r`!
  let σ : Equiv.Perm (Fin n) := π_α.symm.trans π_y
  have hσ_order : ∀ r₁ r₂ : Fin n, α_init r₁ < α_init r₂ ↔ yEnd (σ r₁) < yEnd (σ r₂) := fun r₁ r₂ => by
    have h1 : α_init r₁ < α_init r₂ ↔ π_α.symm r₁ < π_α.symm r₂ := by
      have := hπα_sm.lt_iff_lt (a := π_α.symm r₁) (b := π_α.symm r₂)
      simpa [Function.comp] using this.symm
    have h2 : π_α.symm r₁ < π_α.symm r₂ ↔ yEnd (π_y (π_α.symm r₁)) < yEnd (π_y (π_α.symm r₂)) :=
      (hπy_sm.lt_iff_lt (a := π_α.symm r₁) (b := π_α.symm r₂)).symm
    exact h1.trans h2
  -- Minimum positive angular gap `d_α` (also `< 2π - max_diff` if needed; we check cyclic gap directly):
  have hdα_ex : ∃ d_α : ℝ, 0 < d_α ∧ d_α < Real.pi / 4 ∧
      ∀ r₁ r₂ : Fin n, r₁ ≠ r₂ → d_α ≤ |α_init r₁ - α_init r₂| ∧ |α_init r₁ - α_init r₂| ≤ 2 * Real.pi - d_α := by
    let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2
    by_cases hp : pairs.Nonempty
    · let g : Fin n × Fin n → ℝ := fun p => min |α_init p.1 - α_init p.2| (2 * Real.pi - |α_init p.1 - α_init p.2|)
      have hg_pos : ∀ p ∈ pairs, 0 < g p := fun p hp' => by
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp').2
        have hne_a : α_init p.1 ≠ α_init p.2 := fun h => hne (hα_inj h)
        have hlt2pi : |α_init p.1 - α_init p.2| < 2 * Real.pi := by
          rw [abs_lt]; constructor <;> linarith [(hα_Ioc p.1).1, (hα_Ioc p.1).2, (hα_Ioc p.2).1, (hα_Ioc p.2).2]
        exact lt_min (abs_pos.mpr (sub_ne_zero.mpr hne_a)) (by linarith)
      let d_α := min (Real.pi / 8) (pairs.inf' hp g)
      refine ⟨d_α, lt_min (by positivity) ((Finset.lt_inf'_iff hp).mpr hg_pos),
        (min_le_left _ _).trans_lt (by linarith [Real.pi_pos]), fun r₁ r₂ hne => ?_⟩
      have hle : d_α ≤ g (r₁, r₂) :=
        (min_le_right _ _).trans (Finset.inf'_le g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      exact ⟨hle.trans (min_le_left _ _), by linarith [hle.trans (min_le_right _ _)]⟩
    · refine ⟨Real.pi / 8, by positivity, by linarith [Real.pi_pos], fun r₁ r₂ hne =>
        False.elim (hp ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)⟩
  obtain ⟨d_α, hdα0, hdα_pi, hdα_gap⟩ := hdα_ex
  -- Step 7: Inner annulus radii `r_0 < r_1 < r_2 < r_mid2 < r_D' < r_3`, tiny southern ray angles `α_ray`,
  -- and columns `xCol r ∈ (x_hi / 2, x_hi)` ordered identically to `α_init` (and `yEnd ∘ σ`), avoiding `Z`!
  let r_1 : ℝ := r_0 + (r_D' - r_0) / 4
  let r_2 : ℝ := r_0 + (r_D' - r_0) / 2
  let r_mid2 : ℝ := r_0 + 3 * (r_D' - r_0) / 4
  have hr01 : r_0 < r_1 := by dsimp only [r_1]; linarith
  have hr12 : r_1 < r_2 := by dsimp only [r_1, r_2]; linarith
  have hr2m : r_2 < r_mid2 := by dsimp only [r_2, r_mid2]; linarith
  have hrmD : r_mid2 < r_D' := by dsimp only [r_mid2]; linarith
  have hr2_pos : 0 < r_2 := by linarith
  have hαmax_ex : ∃ α_max : ℝ, 0 < α_max ∧ α_max < Real.pi / 16 ∧
      r_1 < r_2 * Real.cos α_max ∧ r_2 * Real.tan α_max < (r_D' - r_2) / 4 := by
    have hc1 : ContinuousAt (fun a : ℝ => r_2 * Real.cos a) 0 := (continuous_const.mul Real.continuous_cos).continuousAt
    have hc2 : ContinuousAt (fun a : ℝ => r_2 * Real.tan a) 0 :=
      continuous_const.continuousAt.mul (Real.continuousAt_tan (by simp; linarith [Real.pi_pos]))
    have hev1 := hc1.eventually (isOpen_Ioi.mem_nhds (show r_1 < r_2 * Real.cos 0 by simp; linarith))
    have hev2 := hc2.eventually (isOpen_Iio.mem_nhds (show r_2 * Real.tan 0 < (r_D' - r_2) / 4 by simp; linarith))
    rw [Metric.eventually_nhds_iff_ball] at hev1 hev2
    obtain ⟨η₁, hη₁, h1⟩ := hev1
    obtain ⟨η₂, hη₂, h2⟩ := hev2
    let α_max := min (Real.pi / 32) (min (η₁ / 2) (η₂ / 2))
    have hα0 : 0 < α_max := lt_min (by positivity) (lt_min (half_pos hη₁) (half_pos hη₂))
    refine ⟨α_max, hα0, (min_le_left _ _).trans_lt (by linarith [Real.pi_pos]),
      h1 α_max (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα0]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη₁)),
      h2 α_max (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα0]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη₂))⟩
  obtain ⟨α_max, hαmax0, hαmax_pi, hαmax_cos, hαmax_tan⟩ := hαmax_ex
  have hsin_max_pos : 0 < Real.sin α_max :=
    Real.sin_pos_of_pos_of_lt_pi hαmax0 (by linarith [hαmax_pi, Real.pi_pos])
  let x_hi : ℝ := min (1 / 50) (min ((r_D' - r_2) / 4) (r_2 * Real.sin α_max / 2))
  have hxhi_pos : 0 < x_hi := lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  have hxhi_50 : x_hi ≤ 1 / 50 := min_le_left _ _
  have hxhi_sin : x_hi < r_2 * Real.sin α_max :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (mul_pos hr2_pos hsin_max_pos))
  have hxhi_diff : x_hi ≤ (r_D' - r_2) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  let S_Zx : Set ℝ := (fun z => (s24cDqRotInv D_q z) 0) '' (Z ∩ D_q.openImg)
  obtain ⟨x_ord, hxord_sm, hxord_props⟩ :=
    s24c_06c6b_exists_finite_avoid_cols ((hZ.inter_of_left _).image _)
      (half_lt_self hxhi_pos) n
  let xCol : Fin n → ℝ := fun r => x_ord (π_α.symm r)
  have hxCol_in (r : Fin n) : xCol r ∈ Set.Ioo (x_hi / 2) x_hi := (hxord_props _).1
  have hxCol_pos (r : Fin n) : 0 < xCol r := (half_pos hxhi_pos).trans (hxCol_in r).1
  have hxCol_lt50 (r : Fin n) : xCol r < 1 / 50 := (hxCol_in r).2.trans_le hxhi_50
  have hxCol_notZ (r : Fin n) : xCol r ∉ S_Zx := (hxord_props _).2
  have hxCol_order : ∀ r₁ r₂ : Fin n, α_init r₁ < α_init r₂ ↔ xCol r₁ < xCol r₂ := fun r₁ r₂ => by
    have h1 : α_init r₁ < α_init r₂ ↔ π_α.symm r₁ < π_α.symm r₂ := by
      have := hπα_sm.lt_iff_lt (a := π_α.symm r₁) (b := π_α.symm r₂)
      simpa [Function.comp] using this.symm
    exact h1.trans (hxord_sm.lt_iff_lt).symm
  -- Minimum gaps `gap_xy`, `y_min_end`, and parameters `δ_x`, `d_turn`, `y_out`:
  let y_min_end : ℝ := Finset.univ.inf' hne_n yEnd
  have hymin_pos : 0 < y_min_end := (Finset.lt_inf'_iff hne_n).mpr fun r _ => hy_pos r
  have hymin_le (r : Fin n) : y_min_end ≤ yEnd r := Finset.inf'_le yEnd (Finset.mem_univ r)
  have hgap_ex : ∃ gap : ℝ, 0 < gap ∧
      ∀ r₁ r₂ : Fin n, r₁ ≠ r₂ → gap ≤ |xCol r₁ - xCol r₂| ∧ gap ≤ |yEnd (σ r₁) - yEnd (σ r₂)| := by
    let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2
    by_cases hp : pairs.Nonempty
    · let g : Fin n × Fin n → ℝ := fun p => min |xCol p.1 - xCol p.2| |yEnd (σ p.1) - yEnd (σ p.2)|
      have hg_pos : ∀ p ∈ pairs, 0 < g p := fun p hp' => by
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp').2
        refine lt_min (abs_pos.mpr (sub_ne_zero.mpr fun h => hne ?_))
          (abs_pos.mpr (sub_ne_zero.mpr fun h => hne (σ.injective (hy_inj h))))
        exact π_α.symm.injective (hxord_sm.injective h)
      refine ⟨pairs.inf' hp g, (Finset.lt_inf'_iff hp).mpr hg_pos, fun r₁ r₂ hne => ?_⟩
      have hle := Finset.inf'_le g (Finset.mem_filter.mpr ⟨Finset.mem_univ (r₁, r₂), hne⟩)
      exact ⟨hle.trans (min_le_left _ _), hle.trans (min_le_right _ _)⟩
    · exact ⟨x_hi / 4, by positivity, fun r₁ r₂ hne =>
        False.elim (hp ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)⟩
  obtain ⟨gap_xy, hgap0, hgap_bd⟩ := hgap_ex
  let δ_x : ℝ := min (1 / 400) (gap_xy / 4)
  have hδx0 : 0 < δ_x := lt_min (by norm_num) (by positivity)
  have hδx_lt : δ_x < 1 / 200 := (min_le_left _ _).trans_lt (by norm_num)
  have hδx_sep : ∀ r₁ r₂, r₁ ≠ r₂ → 4 * δ_x ≤ |xCol r₁ - xCol r₂| := fun r₁ r₂ hne => by
    have : δ_x ≤ gap_xy / 4 := min_le_right _ _
    linarith [(hgap_bd r₁ r₂ hne).1]
  let y_out : ℝ := min (1 / 256) (y_min_end / 4)
  have hyout0 : 0 < y_out := lt_min (by norm_num) (by positivity)
  have hyout_le_nar : y_out ≤ 5 / (64 * Real.sqrt 2) := by
    have h1 : y_out ≤ 1 / 256 := min_le_left _ _
    have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have h2 : (1 / 256 : ℝ) ≤ 5 / (64 * Real.sqrt 2) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))]; nlinarith
    exact h1.trans h2
  have h2yout_lt (r : Fin n) : 2 * y_out < yEnd (σ r) := by
    have h1 : y_out ≤ y_min_end / 4 := min_le_right _ _
    linarith [hymin_le (σ r), hymin_pos]
  let d_turn : ℝ := min (y_min_end / 8) (min (x_hi / 4) (gap_xy / 4))
  have hdturn0 : 0 < d_turn := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hdturn_x (r₁ r₂ : Fin n) (hlt : xCol r₁ < xCol r₂) : xCol r₁ + d_turn < xCol r₂ := by
    have hne : r₁ ≠ r₂ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hg := (hgap_bd r₁ r₂ hne).1
    rw [abs_of_neg (by linarith)] at hg
    have hdle : d_turn ≤ gap_xy / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hdturn_x_le (r : Fin n) : d_turn < xCol r := by
    have h1 : d_turn ≤ x_hi / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [(hxCol_in r).1]
  have hdturn_y (r : Fin n) : y_out < yEnd (σ r) - d_turn * s24cCapConst := by
    have h1 : y_out ≤ y_min_end / 4 := min_le_right _ _
    have h2 : d_turn ≤ y_min_end / 8 := min_le_left _ _
    have hc := s24c_capConst_bounds
    nlinarith [hymin_le (σ r), hymin_pos]
  let α_ray : Fin n → ℝ := fun r => α_max * (((π_α.symm r : ℕ) : ℝ) + 1) / ((n : ℝ) + 1)
  have hαray_Ioo (r : Fin n) : α_ray r ∈ Set.Ioo 0 α_max := by
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have hnum_pos : 0 < ((π_α.symm r : ℕ) : ℝ) + 1 := by positivity
    have hnum_lt : ((π_α.symm r : ℕ) : ℝ) + 1 < (n : ℝ) + 1 := by
      have : (π_α.symm r).1 < n := (π_α.symm r).2
      have : ((π_α.symm r : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast this
      linarith
    refine ⟨by positivity, ?_⟩
    rw [mul_div_assoc]
    have hlt1 : (((π_α.symm r : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) < 1 := (div_lt_one hden).mpr hnum_lt
    nlinarith
  have hαray_order : ∀ r₁ r₂ : Fin n, α_init r₁ < α_init r₂ ↔ α_ray r₁ < α_ray r₂ := fun r₁ r₂ => by
    have h1 : α_init r₁ < α_init r₂ ↔ π_α.symm r₁ < π_α.symm r₂ := by
      have := hπα_sm.lt_iff_lt (a := π_α.symm r₁) (b := π_α.symm r₂)
      simpa [Function.comp] using this.symm
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have h2 : π_α.symm r₁ < π_α.symm r₂ ↔ α_ray r₁ < α_ray r₂ := by
      dsimp only [α_ray]
      constructor
      · intro hlt
        have hlt' : ((π_α.symm r₁ : ℕ) : ℝ) < ((π_α.symm r₂ : ℕ) : ℝ) := by exact_mod_cast hlt
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hαmax0) hden
      · intro hlt
        have hm := (div_lt_div_iff_of_pos_right hden).mp hlt
        have ha := (mul_lt_mul_iff_right₀ hαmax0).mp hm
        exact_mod_cast (show ((π_α.symm r₁ : ℕ) : ℝ) < ((π_α.symm r₂ : ℕ) : ℝ) by linarith)
    exact h1.trans h2
  let φ_ray : Fin n → ℝ := fun r => -(Real.pi / 2) + α_ray r
  let y_A : ℝ := -(r_2 * Real.cos α_max)
  let y_B : ℝ := -r_1
  have hyAB : y_A < y_B := by dsimp only [y_A, y_B]; linarith
  have hyB_neg : y_B < -r_0 := by dsimp only [y_B]; linarith
  have hcos_ray_gt (r : Fin n) : Real.cos α_max < Real.cos (α_ray r) :=
    Real.strictAntiOn_cos ⟨(hαray_Ioo r).1.le, by linarith [(hαray_Ioo r).2, hαmax_pi, Real.pi_pos]⟩
      ⟨hαmax0.le, by linarith [hαmax_pi, Real.pi_pos]⟩ (hαray_Ioo r).2
  have hcos_max_pos : 0 < Real.cos α_max :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hαmax0, Real.pi_pos], by linarith [hαmax_pi, Real.pi_pos]⟩
  have hcos_ray_pos (r : Fin n) : 0 < Real.cos (α_ray r) := hcos_max_pos.trans (hcos_ray_gt r)
  have htan_ray_lt (r : Fin n) : Real.tan (α_ray r) < Real.tan α_max :=
    Real.strictMonoOn_tan ⟨by linarith [(hαray_Ioo r).1, Real.pi_pos], by linarith [(hαray_Ioo r).2, hαmax_pi, Real.pi_pos]⟩
      ⟨by linarith [hαmax0, Real.pi_pos], by linarith [hαmax_pi, Real.pi_pos]⟩ (hαray_Ioo r).2
  have htan_ray_pos (r : Fin n) : 0 < Real.tan (α_ray r) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (hαray_Ioo r).1 (by linarith [(hαray_Ioo r).2, hαmax_pi, Real.pi_pos])
  -- Step 8: Per-`r` smooth linear-tail radius `h_r`, smooth angle `Θ_r`, and full glued curve `γ_raw r`!
  have hTail (r : Fin n) : ∃ (a_r δ_r : ℝ) (h_r Θ_r : ℝ → ℝ),
      0 < a_r ∧ a_r < t_first r ∧ 0 < δ_r ∧ t_first r + δ_r < 1 ∧
      Set.Ioo a_r (t_first r + δ_r) ⊆ U_in r ∧
      ContDiffOn ℝ ∞ h_r (Set.Ioi a_r) ∧
      ContDiffOn ℝ ∞ Θ_r (Set.Ioi a_r) ∧
      (∀ t ∈ Set.Ioc a_r (t_first r), h_r t = ρ_0 r t ∧
        s24cPolar (h_r t) (Θ_r t) = s24cDqRotInv D_q (γ_0 r t)) ∧
      (∀ t : ℝ, t_first r + δ_r ≤ t → h_r t = r_D' + deriv (ρ_0 r) (t_first r) * (t - t_first r)) ∧
      (∀ t : ℝ, t_first r ≤ t → deriv h_r t ≤ deriv (ρ_0 r) (t_first r) / 2) ∧
      r_mid2 < h_r (t_first r + δ_r) ∧
      (∀ t ∈ Set.Icc (t_first r) (t_first r + δ_r), |Θ_r t - α_init r| < d_α / 4) ∧
      (∀ t : ℝ, t_first r + δ_r ≤ t →
        Θ_r t = φ_ray r + Real.smoothTransition ((h_r t - r_2) / (r_mid2 - r_2)) * (α_init r - φ_ray r)) := by
    let θ₀ := α_init r
    let posHP : Set (Euc 2) := {u : Euc 2 | 0 < Real.cos θ₀ * u 0 + Real.sin θ₀ * u 1}
    have hposHP_open : IsOpen posHP :=
      isOpen_lt continuous_const ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).add
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
    have hw_in_HP : s24cDqRotInv D_q (γ_0 r (t_first r)) ∈ posHP := by
      rw [← hα_pol r]
      change 0 < Real.cos θ₀ * (r_D' * Real.cos θ₀) + Real.sin θ₀ * (r_D' * Real.sin θ₀)
      have hsc := Real.cos_sq_add_sin_sq θ₀
      have heq : Real.cos θ₀ * (r_D' * Real.cos θ₀) + Real.sin θ₀ * (r_D' * Real.sin θ₀) =
          r_D' * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by ring
      rw [heq, hsc, mul_one]; exact hrD'_pos
    have hrot_cont : ContinuousAt (fun t => s24cDqRotInv D_q (γ_0 r t)) (t_first r) :=
      ((s24cDqRotInv_contDiffOn D_q).continuousOn.continuousAt (D_q.isOpen_img.mem_nhds (htfirst_U r).2)).comp
        (hγ0_cd r).continuous.continuousAt
    let θ_raw : ℝ → ℝ := fun t => s24cLocalAngle θ₀ (s24cDqRotInv D_q (γ_0 r t))
    have hθraw_first : θ_raw (t_first r) = θ₀ := by
      dsimp only [θ_raw, s24cLocalAngle]
      rw [← hα_pol r]
      have hsc := Real.cos_sq_add_sin_sq θ₀
      have hnum : -Real.sin θ₀ * (r_D' * Real.cos θ₀) + Real.cos θ₀ * (r_D' * Real.sin θ₀) = 0 := by ring
      change θ₀ + Real.arctan ((-Real.sin θ₀ * (r_D' * Real.cos θ₀) + Real.cos θ₀ * (r_D' * Real.sin θ₀)) / _) = θ₀
      rw [hnum, zero_div, Real.arctan_zero, add_zero]
    have hθraw_cont : ContinuousAt θ_raw (t_first r) :=
      ((s24c_contDiffOn_localAngle θ₀).continuousOn.continuousAt (hposHP_open.mem_nhds hw_in_HP)).comp hrot_cont
    have hev_nb : ∀ᶠ t in 𝓝 (t_first r),
        t ∈ U_in r ∧ s24cDqRotInv D_q (γ_0 r t) ∈ posHP ∧ |θ_raw t - θ₀| < d_α / 4 := by
      refine (((hUin_open r).mem_nhds (htfirst_U r)).and (hrot_cont.eventually (hposHP_open.mem_nhds hw_in_HP))).and
        (hθraw_cont.eventually (by
          have := Metric.ball_mem_nhds (θ_raw (t_first r)) (show 0 < d_α / 4 by positivity)
          simpa [Metric.mem_ball, Real.dist_eq, hθraw_first] using this)) |>.mono fun t ⟨⟨h1, h2⟩, h3⟩ =>
        ⟨h1, h2, by simpa [Metric.mem_ball, Real.dist_eq, hθraw_first] using h3⟩
    rw [Metric.eventually_nhds_iff_ball] at hev_nb
    obtain ⟨η, hη0, hη⟩ := hev_nb
    let m := deriv (ρ_0 r) (t_first r)
    have hm_neg : m < 0 := hρ0_deriv_neg' r
    let step : ℝ := min (η / 2) (min (t_first r / 2) (min ((1 - t_first r) / 2) ((r_D' - r_mid2) / (2 * (-m)))))
    have hstep0 : 0 < step :=
      lt_min (half_pos hη0) (lt_min (half_pos (htfirst_pos r)) (lt_min (by linarith [htfirst_lt1 r]) (div_pos (by linarith) (by linarith))))
    let a_r := t_first r - step
    let b_r := t_first r + step
    have ha_pos : 0 < a_r := by dsimp only [a_r]; linarith [min_le_left (t_first r / 2) _, (min_le_right (η / 2) _).trans (min_le_left _ _)]
    have hab_sub : Set.Ioo a_r b_r ⊆ Metric.ball (t_first r) η := fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hs : step ≤ η / 2 := min_le_left _ _
      constructor <;> linarith [ht.1, ht.2]
    have hIoo_U : Set.Ioo a_r b_r ⊆ U_in r := fun t ht => (hη t (hab_sub ht)).1
    obtain ⟨δ_r, h_r, hδr0, hδr_b, hhr_cd, hhr_le, hhr_ge, hhr_der⟩ :=
      s24c_smooth_linear_tail (a := a_r) (t₁ := t_first r) (b := b_r) (by linarith) (by linarith)
        ((hρ0_cd r).mono hIoo_U) hm_neg
    have hδr_lt1 : t_first r + δ_r < 1 := by
      have hs : step ≤ (1 - t_first r) / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hhr_mid : r_mid2 < h_r (t_first r + δ_r) := by
      rw [hhr_ge _ le_rfl, hρ0_first r]
      have hs : step ≤ (r_D' - r_mid2) / (2 * (-m)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h1 : δ_r < (r_D' - r_mid2) / (2 * (-m)) := by linarith
      have h2 : (-m) * δ_r < (r_D' - r_mid2) / 2 := by
        have := mul_lt_mul_of_pos_left h1 (show 0 < -m by linarith)
        have hEq : (-m) * ((r_D' - r_mid2) / (2 * (-m))) = (r_D' - r_mid2) / 2 := by
          field_simp [(show -m ≠ 0 by linarith)]
        linarith
      dsimp only [m] at h2; linarith
    have hθraw_cd : ContDiffOn ℝ ∞ θ_raw (Set.Ioo a_r b_r) := by
      have hrot_cd : ContDiffOn ℝ ∞ (fun t => s24cDqRotInv D_q (γ_0 r t)) (Set.Ioo a_r b_r) :=
        (s24cDqRotInv_contDiffOn D_q).comp (hγ0_cd r).contDiffOn fun t ht => (hIoo_U ht).2
      exact (s24c_contDiffOn_localAngle θ₀).comp hrot_cd fun t ht => (hη t (hab_sub ht)).2.1
    let β_s : ℝ → ℝ := fun t => Real.smoothTransition ((t - t_first r) / δ_r)
    have hβs_cd : ContDiff ℝ ∞ β_s :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ_r)
    let θ_settle : ℝ → ℝ := fun t =>
      if t < t_first r + δ_r then θ₀ + (1 - β_s t) * (θ_raw t - θ₀) else θ₀
    have hθset_eq_open : Set.EqOn θ_settle (fun t => θ₀ + (1 - β_s t) * (θ_raw t - θ₀)) (Set.Ioo a_r b_r) := by
      intro t ht; dsimp only [θ_settle]; split_ifs with hlt
      · rfl
      · push Not at hlt
        have h1 : β_s t = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hδr0).mpr (by linarith))
        rw [h1, sub_self, zero_mul, add_zero]
    have hθset_cd : ContDiffOn ℝ ∞ θ_settle (Set.Ioi a_r) := fun t ht => by
      by_cases hlt : t < b_r
      · have hcd1 : ContDiffOn ℝ ∞ (fun s => θ₀ + (1 - β_s s) * (θ_raw s - θ₀)) (Set.Ioo a_r b_r) :=
          contDiffOn_const.add ((contDiffOn_const.sub hβs_cd.contDiffOn).mul (hθraw_cd.sub contDiffOn_const))
        exact ((hcd1.congr hθset_eq_open).contDiffAt (isOpen_Ioo.mem_nhds ⟨ht, hlt⟩)).contDiffWithinAt
      · have hgt : t_first r + δ_r < t := by linarith
        have hev : θ_settle =ᶠ[𝓝 t] fun _ => θ₀ :=
          Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun s hs => by
            dsimp only [θ_settle]; rw [ite_eq_right (not_lt.mpr (le_of_lt hs))]
        exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    let Θ_r : ℝ → ℝ := fun t =>
      θ_settle t + (φ_ray r + Real.smoothTransition ((h_r t - r_2) / (r_mid2 - r_2)) * (θ₀ - φ_ray r) - θ₀)
    have hΘr_cd : ContDiffOn ℝ ∞ Θ_r (Set.Ioi a_r) :=
      hθset_cd.add (((contDiffOn_const.add ((Real.smoothTransition.contDiff.comp_contDiffOn
        ((hhr_cd.sub contDiffOn_const).div_const _)).mul contDiffOn_const)).sub contDiffOn_const))
    have hhr_anti : AntitoneOn h_r (Set.Ici (t_first r)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _) (hhr_cd.continuousOn.mono fun t ht => by linarith [ht])
        ((hhr_cd.differentiableOn (by simp)).mono fun t ht => by rw [interior_Ici] at ht; linarith)
      intro t ht; rw [interior_Ici] at ht; linarith [hhr_der t ht.le]
    refine ⟨a_r, δ_r, h_r, Θ_r, ha_pos, by linarith, hδr0, hδr_lt1,
      fun t ht => hIoo_U ⟨ht.1, ht.2.trans hδr_b⟩, hhr_cd, hΘr_cd, ?_, ?_, hhr_der, hhr_mid, ?_, ?_⟩
    · intro t ht
      have hheq : h_r t = ρ_0 r t := hhr_le t ht
      have hge_rD : r_D' ≤ ρ_0 r t := by
        by_cases hlt : t < t_first r
        · by_contra hlt'; push Not at hlt'
          exact hpre_out r (by linarith [ht.1]) hlt ((hKrD'_iff _).mpr ⟨(hIoo_U ⟨ht.1, by linarith⟩).2, hlt'.le⟩)
        · have heq : t = t_first r := le_antisymm ht.2 (not_lt.mp hlt)
          rw [heq, hρ0_first r]
      have hst1 : Real.smoothTransition ((h_r t - r_2) / (r_mid2 - r_2)) = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
      have hset : θ_settle t = θ_raw t := by
        dsimp only [θ_settle]; rw [ite_eq_left (show t < t_first r + δ_r by linarith [ht.2])]
        have h0 : β_s t = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hδr0.le)
        rw [h0, sub_zero, one_mul]; ring
      have hΘeq : Θ_r t = θ_raw t := by dsimp only [Θ_r]; rw [hset, hst1]; ring
      refine ⟨hheq, ?_⟩
      rw [hheq, hΘeq]
      exact s24c_polar_localAngle_eq θ₀ (hη t (hab_sub ⟨ht.1, by linarith [ht.2]⟩)).2.1
    · intro t ht; rw [hhr_ge t ht, hρ0_first r]
    · intro t ht
      have hge_mid : r_mid2 < h_r t := hhr_mid.trans_le (hhr_anti ht.1 (by linarith) ht.2)
      have hst1 : Real.smoothTransition ((h_r t - r_2) / (r_mid2 - r_2)) = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
      have hΘeq : Θ_r t = θ_settle t := by dsimp only [Θ_r]; rw [hst1]; ring
      rw [hΘeq]
      by_cases hlt : t < t_first r + δ_r
      · dsimp only [θ_settle]; rw [ite_eq_left hlt, add_sub_cancel_left, abs_mul]
        have h1m0 : 0 ≤ 1 - β_s t := by linarith [Real.smoothTransition.le_one ((t - t_first r) / δ_r)]
        have h1m1 : 1 - β_s t ≤ 1 := by linarith [Real.smoothTransition.nonneg ((t - t_first r) / δ_r)]
        rw [abs_of_nonneg h1m0]
        have hraw := (hη t (hab_sub ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.2
        exact (mul_le_of_le_one_left (abs_nonneg _) h1m1).trans_lt hraw
      · dsimp only [θ_settle]; rw [ite_eq_right hlt, sub_self, abs_zero]; positivity
    · intro t ht
      have hset : θ_settle t = θ₀ := by dsimp only [θ_settle]; rw [ite_eq_right (not_lt.mpr ht)]
      dsimp only [Θ_r]; rw [hset]; ring
  choose a_r δ_r h_r Θ_r ha_pos ha_lt hδr0 hδr_lt1 hIoo_U hhr_cd hΘr_cd hTail_match hhr_lin hhr_der hhr_mid hΘ_close hΘ_ann
    using hTail
  -- Exact transition times for each `r`:
  let m_r (r : Fin n) : ℝ := deriv (ρ_0 r) (t_first r)
  have hmr_neg (r : Fin n) : m_r r < 0 := hρ0_deriv_neg' r
  let v_r (r : Fin n) : ℝ := -(m_r r) * Real.cos (α_ray r)
  have hvr_pos (r : Fin n) : 0 < v_r r := mul_pos (by linarith [hmr_neg r]) (hcos_ray_pos r)
  -- `t_r2 r`: exact time where `h_r r t = r_2` (strictly `> t_first r + δ_r` since `h_r r (t_first r + δ_r) > r_mid2 > r_2`):
  let t_r2 (r : Fin n) : ℝ := t_first r + (r_2 - r_D') / m_r r
  have htr2_gt (r : Fin n) : t_first r + δ_r < t_r2 r := by
    have h1 := hhr_mid r
    rw [hhr_lin r _ le_rfl] at h1
    have hmul : (-m_r r) * δ_r < r_D' - r_mid2 := by dsimp only [m_r]; linarith
    have hdiv : (r_2 - r_D') / m_r r = (r_D' - r_2) / (-m_r r) := by
      have hm0 : m_r r ≠ 0 := (hmr_neg r).ne
      field_simp [hm0]; ring
    dsimp only [t_r2]; rw [hdiv]
    have hlt_d : δ_r < (r_D' - r_2) / (-m_r r) := (lt_div_iff₀ (show 0 < -m_r r by linarith [hmr_neg r])).mpr (by linarith)
    linarith
  have hhr_tr2 (r : Fin n) : h_r r (t_r2 r) = r_2 := by
    rw [hhr_lin r _ (htr2_gt r).le]
    dsimp only [t_r2]; rw [add_sub_cancel_left, mul_div_cancel₀ _ (hmr_neg r).ne]; ring
  let y_lin (r : Fin n) (t : ℝ) : ℝ := -(h_r r t) * Real.cos (α_ray r)
  have hylin_tr2 (r : Fin n) : y_lin r (t_r2 r) < y_A := by
    dsimp only [y_lin, y_A]; rw [hhr_tr2 r]
    have := mul_lt_mul_of_pos_left (hcos_ray_gt r) (by linarith : 0 < r_2); linarith
  -- `t_yA r`: exact time where `y_lin r t = y_A` (strictly `> t_r2 r`!):
  let t_yA (r : Fin n) : ℝ := t_r2 r + (y_A - y_lin r (t_r2 r)) / v_r r
  have htyA_gt (r : Fin n) : t_r2 r < t_yA r := by
    dsimp only [t_yA]; have : 0 < (y_A - y_lin r (t_r2 r)) / v_r r := div_pos (by linarith [hylin_tr2 r]) (hvr_pos r); linarith
  have hylin_aff (r : Fin n) {t : ℝ} (ht : t_first r + δ_r ≤ t) :
      y_lin r t = -(r_D' * Real.cos (α_ray r)) + v_r r * (t - t_first r) := by
    dsimp only [y_lin, v_r]; rw [hhr_lin r t ht]; dsimp only [m_r]; ring
  have hylin_at_t (r : Fin n) {t : ℝ} (ht : t_r2 r ≤ t) :
      y_lin r t = y_lin r (t_r2 r) + v_r r * (t - t_r2 r) := by
    rw [hylin_aff r ((htr2_gt r).le.trans ht), hylin_aff r (htr2_gt r).le]; ring
  -- Define the planar coordinate curve `p_inner r t` for `t > a_r r`, then lift via `s24cDqRot D_q` and glue to `γ_0 r`!
  let p_inner (r : Fin n) (t : ℝ) : Euc 2 :=
    if t < t_yA r then s24cPolar (h_r r t) (Θ_r r t)
    else s24cInnerPlanarCurve (α_ray r) (xCol r) (yEnd (σ r)) d_turn y_A y_B (y_lin r t)
  have hpinner_polar_match (r : Fin n) {t : ℝ} (ht1 : t_r2 r ≤ t) (ht2 : t ≤ t_yA r) :
      s24cPolar (h_r r t) (Θ_r r t) =
        s24cInnerPlanarCurve (α_ray r) (xCol r) (yEnd (σ r)) d_turn y_A y_B (y_lin r t) := by
    have hhr_le_r2 : h_r r t ≤ r_2 := by
      rw [hhr_lin r t ((htr2_gt r).le.trans ht1), ← hhr_tr2 r, hhr_lin r (t_r2 r) (htr2_gt r).le]
      have : m_r r * (t - t_r2 r) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hmr_neg r).le (by linarith)
      dsimp only [m_r] at this; linarith
    have hΘ_eq : Θ_r r t = φ_ray r := by
      rw [hΘ_ann r t ((htr2_gt r).le.trans ht1)]
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul, add_zero]
    have hyl_le : y_lin r t ≤ y_A := by
      rw [hylin_at_t r ht1]
      have h1 : t - t_r2 r ≤ (y_A - y_lin r (t_r2 r)) / v_r r := by dsimp only [t_yA] at ht2; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (hvr_pos r).le
      rw [mul_div_cancel₀ _ (hvr_pos r).ne'] at h2; linarith
    have hBy_lt : y_B < yEnd (σ r) - d_turn * s24cCapConst := by linarith [hyB_neg, hdturn_y r, hyout0, hr0_pos]
    rw [s24c_innerPlanarCurve_eq_graph hdturn0 hyAB hBy_lt (by linarith),
      s24c_rayToVertX_of_le hyAB hyl_le, hΘ_eq]
    ext i; fin_cases i
    · change h_r r t * Real.cos (-(Real.pi / 2) + α_ray r) = (-y_lin r t) * Real.tan (α_ray r)
      have hcos_eq : Real.cos (-(Real.pi / 2) + α_ray r) = Real.sin (α_ray r) := by
        rw [show -(Real.pi / 2) + α_ray r = α_ray r - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
      rw [hcos_eq, Real.tan_eq_sin_div_cos]; dsimp only [y_lin]
      field_simp [(hcos_ray_pos r).ne']; ring
    · change h_r r t * Real.sin (-(Real.pi / 2) + α_ray r) = y_lin r t
      have hsin_eq : Real.sin (-(Real.pi / 2) + α_ray r) = -Real.cos (α_ray r) := by
        rw [show -(Real.pi / 2) + α_ray r = -(Real.pi / 2 - α_ray r) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
      rw [hsin_eq]; dsimp only [y_lin]; ring
  have hpinner_cd (r : Fin n) : ContDiffOn ℝ ∞ (p_inner r) (Set.Ioi (a_r r)) := fun t ht => by
    have hBy_lt : y_B < yEnd (σ r) - d_turn * s24cCapConst := by linarith [hyB_neg, hdturn_y r, hyout0, hr0_pos]
    by_cases hlt : t < t_yA r
    · have hev : p_inner r =ᶠ[𝓝 t] fun s => s24cPolar (h_r r s) (Θ_r r s) :=
        Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun s hs => by
          dsimp only [p_inner]; rw [ite_eq_left hs]
      have hcd_pol : ContDiffAt ℝ ∞ (fun s => s24cPolar (h_r r s) (Θ_r r s)) t := by
        have hh := (hhr_cd r).contDiffAt (isOpen_Ioi.mem_nhds ht)
        have hΘ := (hΘr_cd r).contDiffAt (isOpen_Ioi.mem_nhds ht)
        have hpi : ContDiffAt ℝ ∞ (fun s => ![h_r r s * Real.cos (Θ_r r s), h_r r s * Real.sin (Θ_r r s)]) t := by
          rw [contDiffAt_pi]; intro i; fin_cases i
          · exact hh.mul (Real.contDiff_cos.contDiffAt.comp t hΘ)
          · exact hh.mul (Real.contDiff_sin.contDiffAt.comp t hΘ)
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp t hpi
      exact (hcd_pol.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hgt : t_r2 r < t := (htyA_gt r).trans_le (not_lt.mp hlt)
      have hev : p_inner r =ᶠ[𝓝 t] fun s =>
          s24cInnerPlanarCurve (α_ray r) (xCol r) (yEnd (σ r)) d_turn y_A y_B (y_lin r s) :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun s hs => by
          dsimp only [p_inner]; split_ifs with hlt'
          · exact hpinner_polar_match r hs.le hlt'.le
          · rfl
      have hyl_cd : ContDiffAt ℝ ∞ (y_lin r) t :=
        ((hhr_cd r).contDiffAt (isOpen_Ioi.mem_nhds ht)).neg.mul contDiffAt_const
      have hcd_in : ContDiffAt ℝ ∞
          (fun s => s24cInnerPlanarCurve (α_ray r) (xCol r) (yEnd (σ r)) d_turn y_A y_B (y_lin r s)) t :=
        (s24c_contDiff_innerPlanarCurve hdturn0 hyAB hBy_lt).contDiffAt.comp t hyl_cd
      exact (hcd_in.congr_of_eventuallyEq hev).contDiffWithinAt
  -- Exact knots `t_half < t_zero < t_hi < t_end` for `γ_raw r`!
  let t_of_y (r : Fin n) (y : ℝ) : ℝ := t_r2 r + (y - y_lin r (t_r2 r)) / v_r r
  have hylin_tofy (r : Fin n) {y : ℝ} (hy : y_lin r (t_r2 r) ≤ y) :
      t_r2 r ≤ t_of_y r y ∧ y_lin r (t_of_y r y) = y := by
    have hge : t_r2 r ≤ t_of_y r y := by
      dsimp only [t_of_y]; have : 0 ≤ (y - y_lin r (t_r2 r)) / v_r r := div_nonneg (by linarith) (hvr_pos r).le; linarith
    refine ⟨hge, ?_⟩
    rw [hylin_at_t r hge]; dsimp only [t_of_y]; rw [add_sub_cancel_left, mul_div_cancel₀ _ (hvr_pos r).ne']; ring
  let t_half (r : Fin n) : ℝ := t_of_y r (-(y_out / 4))
  let t_zero (r : Fin n) : ℝ := t_of_y r 0
  let t_hi (r : Fin n) : ℝ := t_of_y r (y_out / 4)
  let t_end (r : Fin n) : ℝ := t_of_y r (yEnd (σ r) + xCol r)
  have hknots_ord (r : Fin n) :
      t_yA r < t_of_y r y_B ∧ t_of_y r y_B < t_of_y r (-(2 * y_out)) ∧
      t_of_y r (-(2 * y_out)) < t_half r ∧ t_half r < t_zero r ∧
      t_zero r < t_hi r ∧ t_hi r < t_of_y r y_out ∧ t_of_y r y_out < t_end r := by
    have hmono : ∀ a b : ℝ, a < b → t_of_y r a < t_of_y r b := fun a b hab => by
      dsimp only [t_of_y]; linarith [div_lt_div_of_pos_right (show a - y_lin r (t_r2 r) < b - y_lin r (t_r2 r) by linarith) (hvr_pos r)]
    have hy_lo_gt_B : y_B < -(2 * y_out) := by
      have h1 : y_out ≤ 1 / 256 := min_le_left _ _
      have h2 : 20 * cliffR0 > 2 / 5 := by
        have hsq : (20 * cliffR0) ^ 2 = 25 / 128 := by rw [mul_pow, cliffR0_sq]; norm_num
        nlinarith [cliffR0_pos]
      linarith [hyB_neg]
    exact ⟨hmono _ _ hyAB, hmono _ _ hy_lo_gt_B, hmono _ _ (by linarith),
      hmono _ _ (by linarith), hmono _ _ (by linarith), hmono _ _ (by linarith),
      hmono _ _ (by linarith [h2yout_lt r, (hxCol_in r).1])⟩
  -- Norm bound `‖p_inner r t‖ < 2` on ALL `t ∈ [t_first r, t_end r + δ_end / v_r r]`:
  let δ_end : ℝ := min (y_out / 4) (min (1 / 128) (x_hi / 2))
  have hδend0 : 0 < δ_end := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδend_yout : δ_end ≤ y_out / 4 := min_le_left _ _
  have hδend_128 : δ_end ≤ 1 / 128 := (min_le_right _ _).trans (min_le_left _ _)
  have hδend_xhi : δ_end ≤ x_hi / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hpinner_ball2 (r : Fin n) {t : ℝ} (ht1 : t_first r ≤ t) (ht2 : t ≤ t_end r + δ_end / v_r r) :
      p_inner r t ∈ Metric.ball (0 : Euc 2) 2 := by
    rw [mem_ball_zero_iff]
    by_cases hlt : t < t_yA r
    · dsimp only [p_inner]; rw [ite_eq_left hlt]
      have hhr_pos : 0 < h_r r t := by
        by_cases htr : t < t_r2 r
        · have hanti := antitoneOn_of_deriv_nonpos (convex_Ici (t_first r))
            ((hhr_cd r).continuousOn.mono fun s hs => by linarith [hs, ha_lt r])
            (((hhr_cd r).differentiableOn (by simp)).mono fun s hs => by rw [interior_Ici] at hs; linarith [ha_lt r])
            (fun s hs => by rw [interior_Ici] at hs; linarith [hhr_der r s hs.le, hmr_neg r])
          have h1 := hanti ht1 ((htr2_gt r).le.trans' (by linarith [hδr0 r])) htr.le
          rw [hhr_tr2 r] at h1; linarith
        · push Not at htr
          have hyl_lt : y_lin r t < y_A := by
            rw [hylin_at_t r htr]
            have h1 : t - t_r2 r < (y_A - y_lin r (t_r2 r)) / v_r r := by dsimp only [t_yA] at hlt; linarith
            have h2 := mul_lt_mul_of_pos_left h1 (hvr_pos r)
            rw [mul_div_cancel₀ _ (hvr_pos r).ne'] at h2; linarith
          dsimp only [y_lin] at hyl_lt
          have hyA_neg : y_A < 0 := by dsimp only [y_A]; nlinarith [hcos_max_pos]
          nlinarith [hcos_ray_pos r]
      have hhr_le_rD : h_r r t ≤ r_D' := by
        have hanti := antitoneOn_of_deriv_nonpos (convex_Ici (t_first r))
          ((hhr_cd r).continuousOn.mono fun s hs => by linarith [hs, ha_lt r])
          (((hhr_cd r).differentiableOn (by simp)).mono fun s hs => by rw [interior_Ici] at hs; linarith [ha_lt r])
          (fun s hs => by rw [interior_Ici] at hs; linarith [hhr_der r s hs.le, hmr_neg r])
        have := hanti le_rfl ht1 ht1
        rwa [(hTail_match r (t_first r) ⟨ha_lt r, le_rfl⟩).1, hρ0_first r] at this
      rw [s24cPolar_norm hhr_pos.le]; linarith
    · push Not at hlt
      have hBy_lt : y_B < yEnd (σ r) - d_turn * s24cCapConst := by linarith [hyB_neg, hdturn_y r, hyout0, hr0_pos]
      dsimp only [p_inner]; rw [ite_eq_right (not_lt.mpr hlt)]
      have hyl_ge : y_A ≤ y_lin r t := by
        rw [hylin_at_t r ((htyA_gt r).le.trans hlt)]
        have h1 : (y_A - y_lin r (t_r2 r)) / v_r r ≤ t - t_r2 r := by dsimp only [t_yA] at hlt; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (hvr_pos r).le
        rw [mul_div_cancel₀ _ (hvr_pos r).ne'] at h2; linarith
      have hyl_le : y_lin r t ≤ yEnd (σ r) + xCol r + δ_end := by
        rw [hylin_at_t r ((htyA_gt r).le.trans hlt)]
        have h1 : t - t_r2 r ≤ (yEnd (σ r) + xCol r - y_lin r (t_r2 r)) / v_r r + δ_end / v_r r := by
          dsimp only [t_end, t_of_y] at ht2; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (hvr_pos r).le
        rw [mul_add, mul_div_cancel₀ _ (hvr_pos r).ne', mul_div_cancel₀ _ (hvr_pos r).ne'] at h2; linarith
      have hcomp : |s24cInnerPlanarCurve (α_ray r) (xCol r) (yEnd (σ r)) d_turn y_A y_B (y_lin r t) 0| < 1 ∧
          |s24cInnerPlanarCurve (α_ray r) (xCol r) (yEnd (σ r)) d_turn y_A y_B (y_lin r t) 1| < 1 := by
        by_cases hyB_lt : y_lin r t < y_B
        · rw [s24c_innerPlanarCurve_eq_graph hdturn0 hyAB hBy_lt (by linarith)]
          have hy_neg : 0 < -y_lin r t := by linarith [hyB_neg]
          have hX_pos : 0 < s24cRayToVertX (α_ray r) (xCol r) y_A y_B (y_lin r t) := by
            dsimp only [s24cRayToVertX]
            set β := Real.smoothTransition ((y_lin r t - y_A) / (y_B - y_A))
            have hβ0 : 0 ≤ β := Real.smoothTransition.nonneg _
            have hβ1 : β ≤ 1 := Real.smoothTransition.le_one _
            have h1 : 0 < (-y_lin r t) * Real.tan (α_ray r) := mul_pos hy_neg (htan_ray_pos r)
            have h2 : 0 < xCol r := hxCol_pos r
            nlinarith
          have hX_lt1 : s24cRayToVertX (α_ray r) (xCol r) y_A y_B (y_lin r t) < 1 := by
            dsimp only [s24cRayToVertX]
            set β := Real.smoothTransition ((y_lin r t - y_A) / (y_B - y_A))
            have hβ0 : 0 ≤ β := Real.smoothTransition.nonneg _
            have hβ1 : β ≤ 1 := Real.smoothTransition.le_one _
            have h1 : (-y_lin r t) * Real.tan (α_ray r) < (r_D' - r_2) / 4 := by
              have hyl_bd : -y_lin r t ≤ r_2 := by
                have hcos1 : Real.cos α_max ≤ 1 := Real.cos_le_one _
                dsimp only [y_A] at hyl_ge; nlinarith
              calc (-y_lin r t) * Real.tan (α_ray r) ≤ r_2 * Real.tan (α_ray r) :=
                    mul_le_mul_of_nonneg_right hyl_bd (htan_ray_pos r).le
                _ < r_2 * Real.tan α_max := mul_lt_mul_of_pos_left (htan_ray_lt r) (by linarith)
                _ < (r_D' - r_2) / 4 := hαmax_tan
            nlinarith [hxCol_lt50 r]
          refine ⟨by change |s24cRayToVertX _ _ _ _ _| < 1; rw [abs_of_pos hX_pos]; exact hX_lt1,
            by change |y_lin r t| < 1; rw [abs_lt]; constructor <;> [nlinarith [Real.cos_le_one α_max]; linarith [hyB_neg]]⟩
        · push Not at hyB_lt
          rw [s24c_innerPlanarCurve_eq_lTurn hdturn0 hyAB hyB_lt]
          have hb := s24c_lTurnCurve_bounds (x_c := xCol r) (y_e := yEnd (σ r)) (d := d_turn)
            (u := y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst)) hdturn0
          have hx_ge : -δ_end ≤ (s24cLTurnCurve (xCol r) (yEnd (σ r)) d_turn (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))) 0 := by
            by_cases hu : y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst) ≤ d_turn
            · linarith [hb.2.2.1 hu, hdturn_x_le r]
            · push Not at hu
              rw [s24c_lTurnCurve_of_ge hdturn0 hu.le]
              change -δ_end ≤ xCol r + d_turn * s24cCapConst - (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))
              linarith
          have hy_ge : y_B ≤ (s24cLTurnCurve (xCol r) (yEnd (σ r)) d_turn (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))) 1 := by
            by_cases hu : y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst) ≤ 0
            · rw [s24c_lTurnCurve_of_nonpos hdturn0 hu]
              change y_B ≤ yEnd (σ r) - d_turn * s24cCapConst + (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))
              linarith
            · push Not at hu; linarith [hb.2.2.2.2 hu.le]
          refine ⟨abs_lt.mpr ⟨by linarith, by linarith [hb.1, hxCol_lt50 r]⟩,
            abs_lt.mpr ⟨by linarith, by linarith [hb.2.1, hy_small (σ r)]⟩⟩
      have hsq : ‖s24cInnerPlanarCurve (α_ray r) (xCol r) (yEnd (σ r)) d_turn y_A y_B (y_lin r t)‖ ^ 2 < 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs]
        nlinarith [hcomp.1, hcomp.2,
          abs_nonneg (s24cInnerPlanarCurve (α_ray r) (xCol r) (yEnd (σ r)) d_turn y_A y_B (y_lin r t) 0),
          abs_nonneg (s24cInnerPlanarCurve (α_ray r) (xCol r) (yEnd (σ r)) d_turn y_A y_B (y_lin r t) 1)]
      nlinarith [norm_nonneg (s24cInnerPlanarCurve (α_ray r) (xCol r) (yEnd (σ r)) d_turn y_A y_B (y_lin r t))]
  -- Smooth clamping starting at `t_end r + 2 * δ_ext r` so `t_clamp r` is identity on an open neighborhood of `[t_first, t_end + δ_ext]`!
  let δ_ext (r : Fin n) : ℝ := δ_end / (8 * v_r r)
  have hδext0 (r : Fin n) : 0 < δ_ext r := div_pos hδend0 (by positivity)
  let t_clamp (r : Fin n) (t : ℝ) : ℝ :=
    (t_end r + 2 * δ_ext r) + δ_ext r * s24cSmoothCap ((t - (t_end r + 2 * δ_ext r)) / δ_ext r)
  have htclamp_cd (r : Fin n) : ContDiff ℝ ∞ (t_clamp r) :=
    contDiff_const.add (contDiff_const.mul (s24c_contDiff_smoothCap.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have htclamp_id (r : Fin n) {t : ℝ} (ht : t ≤ t_end r + 2 * δ_ext r) : t_clamp r t = t := by
    dsimp only [t_clamp]
    rw [s24c_smoothCap_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (hδext0 r).le),
      mul_div_cancel₀ _ (hδext0 r).ne']; ring
  have htclamp_le (r : Fin n) (t : ℝ) : t_clamp r t ≤ t_end r + δ_end / v_r r := by
    dsimp only [t_clamp]
    have hcap_le : s24cSmoothCap ((t - (t_end r + 2 * δ_ext r)) / δ_ext r) ≤ 1 := by
      by_cases h1 : 1 ≤ (t - (t_end r + 2 * δ_ext r)) / δ_ext r
      · rw [s24c_smoothCap_of_one_le h1]; exact s24c_capConst_bounds.2.le
      · push Not at h1; exact (s24c_smoothCap_mono h1.le).trans s24c_capConst_bounds.2.le
    have h4 : 3 * δ_ext r ≤ δ_end / v_r r := by dsimp only [δ_ext]; field_simp [(hvr_pos r).ne']; linarith
    nlinarith [hδext0 r]
  have htf_end (r : Fin n) : t_first r < t_end r :=
    (htr2_gt r).trans' (by linarith [hδr0 r]) |>.trans (htyA_gt r) |>.trans
      (hknots_ord r).1 |>.trans (hknots_ord r).2.1 |>.trans (hknots_ord r).2.2.1 |>.trans
      (hknots_ord r).2.2.2.1 |>.trans (hknots_ord r).2.2.2.2.1 |>.trans
      (hknots_ord r).2.2.2.2.2.1 |>.trans (hknots_ord r).2.2.2.2.2.2
  have htclamp_ge (r : Fin n) {t : ℝ} (ht : t_first r ≤ t) : t_first r ≤ t_clamp r t := by
    by_cases hle : t ≤ t_end r + 2 * δ_ext r
    · rw [htclamp_id r hle]; exact ht
    · push Not at hle
      have hmono : t_clamp r (t_end r + 2 * δ_ext r) ≤ t_clamp r t := by
        dsimp only [t_clamp]
        have h1 := s24c_smoothCap_mono (show (0 : ℝ) ≤ (t - (t_end r + 2 * δ_ext r)) / δ_ext r by
          exact div_nonneg (by linarith) (hδext0 r).le)
        have h2 : ((t_end r + 2 * δ_ext r) - (t_end r + 2 * δ_ext r)) / δ_ext r = 0 := by simp
        rw [h2]
        nlinarith [hδext0 r]
      rw [htclamp_id r le_rfl] at hmono
      linarith [htf_end r, hδext0 r]
  let γ_full (r : Fin n) (t : ℝ) : Euc 2 :=
    if t < t_first r then γ_0 r t else s24cDqRot D_q (p_inner r (t_clamp r t))
  have hγfull_eq_inner (r : Fin n) {t : ℝ} (ht1 : t_first r ≤ t) (ht2 : t ≤ t_end r + 2 * δ_ext r) :
      γ_full r t = s24cDqRot D_q (p_inner r t) := by
    dsimp only [γ_full]; rw [ite_eq_right (not_lt.mpr ht1), htclamp_id r ht2]
  have hγfull_eq_γ0 (r : Fin n) {t : ℝ} (ht : t ≤ t_first r) :
      γ_full r t = γ_0 r t := by
    dsimp only [γ_full]; split_ifs with hlt
    · rfl
    · have heq : t = t_first r := le_antisymm ht (not_lt.mp hlt)
      subst heq
      rw [htclamp_id r (by linarith [htf_end r, hδext0 r])]
      dsimp only [p_inner]
      rw [ite_eq_left ((htr2_gt r).trans' (by linarith [hδr0 r]) |>.trans (htyA_gt r)),
        (hTail_match r (t_first r) ⟨ha_lt r, le_rfl⟩).2,
        s24cDqRot_right_inv D_q (htfirst_U r).2]
  have hγfull_cd (r : Fin n) : ContDiff ℝ ∞ (γ_full r) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases hlt : t < t_first r
    · have hev : γ_full r =ᶠ[𝓝 t] γ_0 r :=
        Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun s hs => hγfull_eq_γ0 r hs.le
      exact (hγ0_cd r).contDiffAt.congr_of_eventuallyEq hev
    · have hgt : a_r r < t := (ha_lt r).trans_le (not_lt.mp hlt)
      have hev : γ_full r =ᶠ[𝓝 t] fun s => s24cDqRot D_q (p_inner r (t_clamp r s)) := by
        refine Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun s hs => ?_
        by_cases hs1 : s < t_first r
        · rw [hγfull_eq_γ0 r hs1.le, htclamp_id r (by linarith [htf_end r, hδext0 r])]
          dsimp only [p_inner]
          rw [ite_eq_left (hs1.trans ((htr2_gt r).trans' (by linarith [hδr0 r]) |>.trans (htyA_gt r))),
            (hTail_match r s ⟨hs, hs1.le⟩).2,
            s24cDqRot_right_inv D_q (hIoo_U r ⟨hs, by linarith [hδr0 r]⟩).2]
        · dsimp only [γ_full]; rw [ite_eq_right hs1]
      have ht_cl_gt : a_r r < t_clamp r t := (ha_lt r).trans_le (htclamp_ge r (not_lt.mp hlt))
      have hp_mem : p_inner r (t_clamp r t) ∈ Metric.ball (0 : Euc 2) 2 :=
        hpinner_ball2 r (htclamp_ge r (not_lt.mp hlt)) (htclamp_le r t)
      have hcd_comp : ContDiffAt ℝ ∞ (fun s => s24cDqRot D_q (p_inner r (t_clamp r s))) t :=
        ((s24cDqRot_contDiffOn D_q).contDiffAt (Metric.isOpen_ball.mem_nhds hp_mem)).comp t
          (((hpinner_cd r).contDiffAt (isOpen_Ioi.mem_nhds ht_cl_gt)).comp t (htclamp_cd r).contDiffAt)
      exact hcd_comp.congr_of_eventuallyEq hev
  -- Step 9: Choose pre-end buffer `η_pre r`, reparametrize via `s24c_smooth_reparam_knots`, and verify all properties!
  have hpre_ex (r : Fin n) : ∃ η : ℝ, 0 < η ∧ η < ε₀ / 2 ∧
      ∀ t ∈ Set.Icc (-η) 0, γ_0 r t ∉ K_rD' := by
    have h0out : γ_0 r 0 ∉ K_rD' := by rw [(hΦ0_end r).1]; exact ha_out_rhi r r_D' (hrD'_lt3.trans hr3_lt)
    have hopen : IsOpen (γ_0 r ⁻¹' K_rD'ᶜ) := hKrD'_cpt.isClosed.isOpen_compl.preimage (hγ0_cd r).continuous
    obtain ⟨η, hη0, hη⟩ := Metric.isOpen_iff.mp hopen 0 h0out
    refine ⟨min (η / 2) (ε₀ / 4), lt_min (half_pos hη0) (by linarith),
      (min_le_right _ _).trans_lt (by linarith), fun t ht => ?_⟩
    exact hη (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos ht.2]; linarith [ht.1, min_le_left (η / 2) (ε₀ / 4)])
  choose η_pre hηpre0 hηpre_eps hηpre_out using hpre_ex
  have hκ_ex (r : Fin n) := s24c_smooth_reparam_knots
    (t₁ := t_half r) (t₂ := t_zero r) (t₃ := t_hi r) (t₄ := t_end r)
    ((htfirst_pos r).trans ((htr2_gt r).trans' (by linarith [hδr0 r]) |>.trans (htyA_gt r) |>.trans
      (hknots_ord r).1 |>.trans (hknots_ord r).2.1 |>.trans (hknots_ord r).2.2.1))
    (hknots_ord r).2.2.2.1 (hknots_ord r).2.2.2.2.1
    ((hknots_ord r).2.2.2.2.2.1.trans (hknots_ord r).2.2.2.2.2.2)
  choose κ hκ_cd hκ_dpos hκ_sm hκ0 hκ12 hκ34 hκ78 hκ1 using hκ_ex
  let γ (r : Fin n) (s : ℝ) : Euc 2 := γ_full r (κ r s)
  have hγ_cd (r : Fin n) : ContDiff ℝ ∞ (γ r) := (hγfull_cd r).comp (hκ_cd r)
  have hδ0_per (r : Fin n) : ∃ d : ℝ, 0 < d ∧ d < 1 / 16 ∧
      -(η_pre r) ≤ κ r (-d) ∧ κ r (1 + d) ≤ t_end r + δ_ext r ∧
      κ r (1 / 2 + d) < t_zero r ∧ t_of_y r (-(y_out / 3)) < κ r (1 / 2 - d) := by
    have hc := (hκ_cd r).continuous
    have he1 := (hc.continuousAt (x := 0)).eventually (isOpen_Ioi.mem_nhds (show -(η_pre r) < κ r 0 by rw [hκ0 r]; linarith [hηpre0 r]))
    have he2 := (hc.continuousAt (x := 1)).eventually (isOpen_Iio.mem_nhds (show κ r 1 < t_end r + δ_ext r by rw [hκ1 r]; linarith [hδext0 r]))
    have he3 := (hc.continuousAt (x := 1 / 2)).eventually (isOpen_Iio.mem_nhds (show κ r (1 / 2) < t_zero r by rw [hκ12 r]; exact (hknots_ord r).2.2.2.1))
    have he4 := (hc.continuousAt (x := 1 / 2)).eventually (isOpen_Ioi.mem_nhds (show t_of_y r (-(y_out / 3)) < κ r (1 / 2) by
      rw [hκ12 r]; dsimp only [t_half, t_of_y]
      linarith [div_lt_div_of_pos_right (show -(y_out / 3) - y_lin r (t_r2 r) < -(y_out / 4) - y_lin r (t_r2 r) by linarith) (hvr_pos r)]))
    rw [Metric.eventually_nhds_iff_ball] at he1 he2 he3 he4
    obtain ⟨e1, he10, h1⟩ := he1
    obtain ⟨e2, he20, h2⟩ := he2
    obtain ⟨e3, he30, h3⟩ := he3
    obtain ⟨e4, he40, h4⟩ := he4
    let d := min (1 / 32) (min (e1 / 2) (min (e2 / 2) (min (e3 / 2) (e4 / 2))))
    have hd0 : 0 < d := lt_min (by norm_num) (lt_min (half_pos he10) (lt_min (half_pos he20) (lt_min (half_pos he30) (half_pos he40))))
    refine ⟨d, hd0, (min_le_left _ _).trans_lt (by norm_num), ?_, ?_, ?_, ?_⟩
    · exact (h1 (-d) (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hd0]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self he10))).le
    · exact (h2 (1 + d) (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd0]; exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self he20))).le
    · exact h3 (1 / 2 + d) (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd0]; exact ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).trans_lt (half_lt_self he30))
    · exact h4 (1 / 2 - d) (by rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd0]; exact ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).trans_lt (half_lt_self he40))
  choose d_per hdper0 hdper16 hdper_lo hdper_hi hdper_h1 hdper_h2 using hδ0_per
  let δ₀ : ℝ := Finset.univ.inf' hne_n d_per
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne_n).mpr fun r _ => hdper0 r
  have hδ₀_le (r : Fin n) : δ₀ ≤ d_per r := Finset.inf'_le d_per (Finset.mem_univ r)
  have hδ₀_lt16 : δ₀ < 1 / 16 := (hδ₀_le ⟨0, Nat.pos_of_ne_zero hn0⟩).trans_lt (hdper16 _)
  have hκ_lo (r : Fin n) {s : ℝ} (hs : -δ₀ ≤ s) : -(η_pre r) ≤ κ r s :=
    (hdper_lo r).trans ((hκ_sm r).monotone (by linarith [hδ₀_le r]))
  have hκ_hi (r : Fin n) {s : ℝ} (hs : s ≤ 1 + δ₀) : κ r s ≤ t_end r + δ_ext r :=
    ((hκ_sm r).monotone (by linarith [hδ₀_le r])).trans (hdper_hi r)
  -- Key radial separation facts on `p_inner r t`:
  have hhr_santi (r : Fin n) : StrictAntiOn (h_r r) (Set.Ici (t_first r)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      ((hhr_cd r).continuousOn.mono fun t ht => by linarith [ht, ha_lt r])
    intro t ht; rw [interior_Ici] at ht; linarith [hhr_der r t ht.le, hmr_neg r]
  have hpinner_norm_of_le_r2 (r : Fin n) {t : ℝ} (ht1 : t_first r ≤ t) (ht2 : t ≤ t_r2 r) :
      ‖p_inner r t‖ = h_r r t ∧ r_2 ≤ h_r r t ∧ h_r r t ≤ r_D' := by
    have hlt : t < t_yA r := ht2.trans_lt (htyA_gt r)
    have hge_r2 : r_2 ≤ h_r r t := by
      rw [← hhr_tr2 r]
      exact (hhr_santi r).antitoneOn ht1 ((htr2_gt r).le.trans' (by linarith [hδr0 r])) ht2
    have hle_rD : h_r r t ≤ r_D' := by
      have := (hhr_santi r).antitoneOn le_rfl ht1 ht1
      rwa [(hTail_match r (t_first r) ⟨ha_lt r, le_rfl⟩).1, hρ0_first r] at this
    dsimp only [p_inner]; rw [ite_eq_left hlt, s24cPolar_norm (by linarith)]
    exact ⟨rfl, hge_r2, hle_rD⟩
  have hpinner_eq_inner_of_ge_r2 (r : Fin n) {t : ℝ} (ht : t_r2 r ≤ t) :
      p_inner r t = s24cInnerPlanarCurve (α_ray r) (xCol r) (yEnd (σ r)) d_turn y_A y_B (y_lin r t) := by
    dsimp only [p_inner]; split_ifs with hlt
    · exact hpinner_polar_match r ht hlt.le
    · rfl
  have hpinner_norm_lt_r2_of_gt_r2 (r : Fin n) {t : ℝ} (ht1 : t_r2 r < t) (ht2 : t ≤ t_end r + δ_ext r) :
      ‖p_inner r t‖ < r_2 := by
    have hBy_lt : y_B < yEnd (σ r) - d_turn * s24cCapConst := by linarith [hyB_neg, hdturn_y r, hyout0, hr0_pos]
    rw [hpinner_eq_inner_of_ge_r2 r ht1.le]
    by_cases hltA : t < t_yA r
    · rw [← hpinner_polar_match r ht1.le hltA.le]
      have hhr_lt : h_r r t < r_2 := by
        rw [← hhr_tr2 r]
        exact hhr_santi r ((htr2_gt r).le.trans' (by linarith [hδr0 r]))
          ((htr2_gt r).le.trans' (by linarith [hδr0 r]) |>.trans ht1.le) ht1
      have hhr_pos : 0 < h_r r t := by
        have hyl_lt : y_lin r t < y_A := by
          rw [hylin_at_t r ht1.le]
          have h1 : t - t_r2 r < (y_A - y_lin r (t_r2 r)) / v_r r := by dsimp only [t_yA] at hltA; linarith
          have h2 := mul_lt_mul_of_pos_left h1 (hvr_pos r)
          rw [mul_div_cancel₀ _ (hvr_pos r).ne'] at h2; linarith
        dsimp only [y_lin] at hyl_lt
        have hyA_neg : y_A < 0 := by dsimp only [y_A]; nlinarith [hcos_max_pos]
        nlinarith [hcos_ray_pos r]
      rwa [s24cPolar_norm hhr_pos.le]
    · push Not at hltA
      have hyl_ge : y_A ≤ y_lin r t := by
        rw [hylin_at_t r ht1.le]
        have h1 : (y_A - y_lin r (t_r2 r)) / v_r r ≤ t - t_r2 r := by dsimp only [t_yA] at hltA; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (hvr_pos r).le
        rw [mul_div_cancel₀ _ (hvr_pos r).ne'] at h2; linarith
      have hyl_le : y_lin r t ≤ yEnd (σ r) + xCol r + δ_end / 8 := by
        rw [hylin_at_t r ht1.le]
        have h1 : t - t_r2 r ≤ (yEnd (σ r) + xCol r - y_lin r (t_r2 r)) / v_r r + δ_ext r := by
          dsimp only [t_end, t_of_y] at ht2; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (hvr_pos r).le
        have h3 : v_r r * δ_ext r = δ_end / 8 := by dsimp only [δ_ext]; field_simp [(hvr_pos r).ne']
        rw [mul_add, mul_div_cancel₀ _ (hvr_pos r).ne', h3] at h2; linarith
      by_cases hyB_lt : y_lin r t < y_B
      · rw [s24c_innerPlanarCurve_eq_graph hdturn0 hyAB hBy_lt (by linarith)]
        have hsq : ‖(WithLp.toLp 2 ![s24cRayToVertX (α_ray r) (xCol r) y_A y_B (y_lin r t), y_lin r t] : Euc 2)‖ ^ 2 < r_2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          set X := s24cRayToVertX (α_ray r) (xCol r) y_A y_B (y_lin r t)
          set y := y_lin r t
          have hy_neg : 0 < -y := by linarith [hyB_neg]
          have hyl_le_cos : -y ≤ r_2 * Real.cos α_max := by dsimp only [y_A] at hyl_ge; linarith
          have hX_nn : 0 ≤ X := by
            dsimp only [X, s24cRayToVertX]
            have h1 := mul_nonneg (by linarith [Real.smoothTransition.le_one ((y - y_A) / (y_B - y_A))])
              (mul_nonneg hy_neg.le (htan_ray_pos r).le)
            have h2 := mul_nonneg (Real.smoothTransition.nonneg ((y - y_A) / (y_B - y_A))) (hxCol_pos r).le
            linarith
          have hX_le : X ≤ max ((-y) * Real.tan (α_ray r)) (xCol r) := by
            dsimp only [X, s24cRayToVertX]
            set β := Real.smoothTransition ((y - y_A) / (y_B - y_A))
            have hβ0 : 0 ≤ β := Real.smoothTransition.nonneg _
            have hβ1 : β ≤ 1 := Real.smoothTransition.le_one _
            have h1 : (-y) * Real.tan (α_ray r) ≤ max ((-y) * Real.tan (α_ray r)) (xCol r) := le_max_left _ _
            have h2 : xCol r ≤ max ((-y) * Real.tan (α_ray r)) (xCol r) := le_max_right _ _
            nlinarith
          by_cases hmax : (-y) * Real.tan (α_ray r) ≤ xCol r
          · rw [max_eq_right hmax] at hX_le
            have hxsq : X ^ 2 < (r_2 * Real.sin α_max) ^ 2 := by
              have hlt_s : X < r_2 * Real.sin α_max := hX_le.trans_lt ((hxCol_in r).2.trans hxhi_sin)
              nlinarith
            have hysq : y ^ 2 ≤ (r_2 * Real.cos α_max) ^ 2 := by nlinarith
            have hsc := Real.sin_sq_add_cos_sq α_max
            nlinarith [show (r_2 * Real.sin α_max) ^ 2 + (r_2 * Real.cos α_max) ^ 2 = r_2 ^ 2 by
              linear_combination r_2 ^ 2 * hsc]
          · push Not at hmax
            rw [max_eq_left hmax.le] at hX_le
            have htan_eq : ((-y) * Real.tan (α_ray r)) ^ 2 + y ^ 2 = y ^ 2 / Real.cos (α_ray r) ^ 2 := by
              rw [Real.tan_eq_sin_div_cos]
              have hc0 : Real.cos (α_ray r) ≠ 0 := (hcos_ray_pos r).ne'
              have hsc := Real.sin_sq_add_cos_sq (α_ray r)
              field_simp [hc0]; linear_combination y ^ 2 * hsc
            have hXsq : X ^ 2 ≤ ((-y) * Real.tan (α_ray r)) ^ 2 := by nlinarith [hX_nn]
            have hfrac : y ^ 2 / Real.cos (α_ray r) ^ 2 < r_2 ^ 2 := by
              rw [div_lt_iff₀ (sq_pos_of_pos (hcos_ray_pos r))]
              have hysq : y ^ 2 ≤ (r_2 * Real.cos α_max) ^ 2 := by nlinarith
              have hcsq : Real.cos α_max ^ 2 < Real.cos (α_ray r) ^ 2 := by
                nlinarith [hcos_ray_gt r, hcos_max_pos]
              nlinarith [sq_pos_of_pos hr2_pos]
            linarith
        nlinarith [norm_nonneg (WithLp.toLp 2 ![s24cRayToVertX (α_ray r) (xCol r) y_A y_B (y_lin r t), y_lin r t] : Euc 2), hr2_pos]
      · push Not at hyB_lt
        rw [s24c_innerPlanarCurve_eq_lTurn hdturn0 hyAB hyB_lt]
        have hb := s24c_lTurnCurve_bounds (x_c := xCol r) (y_e := yEnd (σ r)) (d := d_turn)
          (u := y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst)) hdturn0
        have hx_abs : |(s24cLTurnCurve (xCol r) (yEnd (σ r)) d_turn (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))) 0| < x_hi := by
          rw [abs_lt]; constructor
          · by_cases hu : y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst) ≤ d_turn
            · linarith [hb.2.2.1 hu, hdturn_x_le r]
            · push Not at hu; rw [s24c_lTurnCurve_of_ge hdturn0 hu.le]
              change -x_hi < xCol r + d_turn * s24cCapConst - (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))
              linarith
          · exact hb.1.trans_lt (hxCol_in r).2
        have hy_abs : |(s24cLTurnCurve (xCol r) (yEnd (σ r)) d_turn (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))) 1| ≤ r_1 := by
          rw [abs_le]; constructor
          · by_cases hu : y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst) ≤ 0
            · rw [s24c_lTurnCurve_of_nonpos hdturn0 hu]
              change -r_1 ≤ yEnd (σ r) - d_turn * s24cCapConst + (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))
              dsimp only [y_B] at hyB_lt; linarith
            · push Not at hu; linarith [hb.2.2.2.2 hu.le, hyB_neg]
          · have h20c_gt : (2 / 5 : ℝ) < 20 * cliffR0 := by
              have hsq : (20 * cliffR0) ^ 2 = 25 / 128 := by rw [mul_pow, cliffR0_sq]; norm_num
              nlinarith [cliffR0_pos]
            linarith [hb.2.1, hy_small (σ r)]
        have hsq : ‖s24cLTurnCurve (xCol r) (yEnd (σ r)) d_turn (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))‖ ^ 2 < r_2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs]
          have h1 : |(s24cLTurnCurve (xCol r) (yEnd (σ r)) d_turn (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))) 0| ^ 2 < (r_2 * Real.sin α_max) ^ 2 := by
            have hlt_s := hx_abs.trans hxhi_sin
            nlinarith [abs_nonneg ((s24cLTurnCurve (xCol r) (yEnd (σ r)) d_turn (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))) 0)]
          have h2 : |(s24cLTurnCurve (xCol r) (yEnd (σ r)) d_turn (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))) 1| ^ 2 < (r_2 * Real.cos α_max) ^ 2 := by
            have hlt_c := hy_abs.trans_lt hαmax_cos
            nlinarith [abs_nonneg ((s24cLTurnCurve (xCol r) (yEnd (σ r)) d_turn (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))) 1)]
          have hsc := Real.sin_sq_add_cos_sq α_max
          nlinarith [show (r_2 * Real.sin α_max) ^ 2 + (r_2 * Real.cos α_max) ^ 2 = r_2 ^ 2 by
            linear_combination r_2 ^ 2 * hsc]
        nlinarith [norm_nonneg (s24cLTurnCurve (xCol r) (yEnd (σ r)) d_turn (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))), hr2_pos]
  have hpinner_norm_le_rD (r : Fin n) {t : ℝ} (ht1 : t_first r ≤ t) (ht2 : t ≤ t_end r + δ_ext r) :
      ‖p_inner r t‖ ≤ r_D' := by
    by_cases hle : t ≤ t_r2 r
    · exact (hpinner_norm_of_le_r2 r ht1 hle).1 ▸ (hpinner_norm_of_le_r2 r ht1 hle).2.2
    · exact (hpinner_norm_lt_r2_of_gt_r2 r (not_le.mp hle) ht2).le.trans (hr2m.trans hrmD).le
  have hγ0_not_KrD (r : Fin n) {t : ℝ} (ht1 : -(η_pre r) ≤ t) (ht2 : t < t_first r) :
      γ_0 r t ∉ K_rD' := by
    by_cases h0 : t ≤ 0
    · exact hηpre_out r t ⟨ht1, h0⟩
    · exact hpre_out r (not_le.mp h0).le ht2
  -- (B) Regularity `deriv (γ r) s ≠ 0` on `[-δ₀, 1 + δ₀]`:
  have hγ_reg (r : Fin n) (s : ℝ) (hs : s ∈ Set.Icc (-δ₀) (1 + δ₀)) : deriv (γ r) s ≠ 0 := by
    have hcomp : HasDerivAt (γ r) (deriv (κ r) s • deriv (γ_full r) (κ r s)) s := by
      have h1 := ((hγfull_cd r).differentiable (by simp) (κ r s)).hasDerivAt
      have h2 := ((hκ_cd r).differentiable (by simp) s).hasDerivAt
      exact h1.scomp s h2
    rw [hcomp.deriv]
    intro h0
    have hfull0 : deriv (γ_full r) (κ r s) = 0 := (smul_eq_zero.mp h0).resolve_left (hκ_dpos r s).ne'
    set t := κ r s
    have ht_lo : -(η_pre r) ≤ t := hκ_lo r hs.1
    have ht_hi : t ≤ t_end r + δ_ext r := hκ_hi r hs.2
    by_cases hlt : t < t_first r
    · have hev : γ_full r =ᶠ[𝓝 t] γ_0 r :=
        Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun x hx => hγfull_eq_γ0 r hx.le
      rw [hev.deriv_eq] at hfull0
      exact hγ0_reg r t hfull0
    · push Not at hlt
      have hev : γ_full r =ᶠ[𝓝 t] fun x => s24cDqRot D_q (p_inner r x) :=
        Filter.Eventually.mono ((isOpen_Ioi.inter isOpen_Iio).mem_nhds
          ⟨(ha_lt r).trans_le hlt, show t < t_end r + 2 * δ_ext r by linarith [hδext0 r]⟩) fun x hx => by
            by_cases hx1 : x < t_first r
            · rw [hγfull_eq_γ0 r hx1.le]
              dsimp only [p_inner]
              rw [ite_eq_left (hx1.trans ((htr2_gt r).trans' (by linarith [hδr0 r]) |>.trans (htyA_gt r))),
                (hTail_match r x ⟨hx.1, hx1.le⟩).2,
                s24cDqRot_right_inv D_q (hIoo_U r ⟨hx.1, by linarith [hδr0 r]⟩).2]
            · exact hγfull_eq_inner r (not_lt.mp hx1) hx.2.le
      have hp_mem : p_inner r t ∈ Metric.ball (0 : Euc 2) 2 :=
        hpinner_ball2 r hlt (by linarith [show δ_ext r ≤ δ_end / v_r r by dsimp only [δ_ext]; field_simp [(hvr_pos r).ne']; linarith])
      have hfd := ((s24cDqRot_contDiffOn D_q).contDiffAt (Metric.isOpen_ball.mem_nhds hp_mem)).differentiableAt (by simp) |>.hasFDerivAt
      have hpd := ((hpinner_cd r).contDiffAt (isOpen_Ioi.mem_nhds ((ha_lt r).trans_le hlt))).differentiableAt (by simp) |>.hasDerivAt
      have hchain := (hfd.comp_hasDerivAt t hpd).deriv
      rw [← hev.deriv_eq, hfull0] at hchain
      have hp0 : deriv (p_inner r) t = 0 :=
        s24cDqRot_fderiv_inj D_q hp_mem (hchain.symm.trans (map_zero _).symm)
      by_cases htr : t ≤ t_r2 r
      · -- On `[t_first r, t_r2 r]`, `‖p_inner r x‖ = h_r r x` has strictly negative derivative!
        have hev_n : (fun x => ‖p_inner r x‖) =ᶠ[𝓝 t] h_r r :=
          Filter.Eventually.mono ((isOpen_Ioi.inter isOpen_Iio).mem_nhds
            ⟨(ha_lt r).trans_le hlt, htr.trans_lt (htyA_gt r)⟩) fun x hx => by
              dsimp only [p_inner]; rw [ite_eq_left hx.2]
              have hhpos : 0 < h_r r x := by
                by_cases hxf : x < t_first r
                · rw [(hTail_match r x ⟨hx.1, hxf.le⟩).1]
                  have hne0 : s24cDqRotInv D_q (γ_0 r x) ≠ 0 := fun hz => by
                    have hq : γ_0 r x = D_q.φ 0 := by
                      have := congrArg (s24cDqRot D_q) hz
                      rw [s24cDqRot_right_inv D_q (hIoo_U r ⟨hx.1, by linarith [hδr0 r]⟩).2] at this
                      simpa [s24cDqRot, s24cRot45] using this
                    have hI := (hIoo_U r ⟨hx.1, by linarith [hδr0 r]⟩).1
                    exact (hγ0_in r ⟨hI.1.le, hI.2.le⟩).2 (Or.inr hq)
                  exact norm_pos_iff.mpr hne0
                · push Not at hxf
                  by_cases hxr2 : x ≤ t_r2 r
                  · linarith [(hpinner_norm_of_le_r2 r hxf hxr2).2.1]
                  · push Not at hxr2
                    have hyl_lt : y_lin r x < y_A := by
                      rw [hylin_at_t r hxr2.le]
                      have h1 : x - t_r2 r < (y_A - y_lin r (t_r2 r)) / v_r r := by dsimp only [t_yA] at hx; linarith [hx.2]
                      have h2 := mul_lt_mul_of_pos_left h1 (hvr_pos r)
                      rw [mul_div_cancel₀ _ (hvr_pos r).ne'] at h2; linarith
                    dsimp only [y_lin] at hyl_lt
                    have hyA_neg : y_A < 0 := by dsimp only [y_A]; nlinarith [hcos_max_pos]
                    nlinarith [hcos_ray_pos r]
              exact s24cPolar_norm hhpos.le _
        have hpnz : p_inner r t ≠ 0 := by
          have := (hpinner_norm_of_le_r2 r hlt htr)
          exact norm_pos_iff.mp (by linarith)
        have hdn : HasDerivAt (fun x => ‖p_inner r x‖) (fderiv ℝ norm (p_inner r t) (deriv (p_inner r) t)) t :=
          (((contDiffAt_id (𝕜 := ℝ)).norm ℝ hpnz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hpd
        have hdn0 : deriv (h_r r) t = 0 := by
          rw [← hev_n.deriv_eq, hdn.deriv, hp0, map_zero]
        linarith [hhr_der r t hlt, hmr_neg r]
      · push Not at htr
        have hBy_lt : y_B < yEnd (σ r) - d_turn * s24cCapConst := by linarith [hyB_neg, hdturn_y r, hyout0, hr0_pos]
        have hev_in : p_inner r =ᶠ[𝓝 t]
            fun x => s24cInnerPlanarCurve (α_ray r) (xCol r) (yEnd (σ r)) d_turn y_A y_B (y_lin r x) :=
          Filter.Eventually.mono (isOpen_Ioi.mem_nhds htr) fun x hx => hpinner_eq_inner_of_ge_r2 r hx.le
        have hyl_ev : y_lin r =ᶠ[𝓝 t] fun x => y_lin r (t_r2 r) + v_r r * (x - t_r2 r) :=
          Filter.Eventually.mono (isOpen_Ioi.mem_nhds htr) fun x hx => hylin_at_t r hx.le
        have hyl_d : HasDerivAt (y_lin r) (v_r r) t := by
          have h1 : HasDerivAt (fun x : ℝ => y_lin r (t_r2 r) + v_r r * (x - t_r2 r)) (v_r r) t := by
            simpa using (((hasDerivAt_id t).sub_const (t_r2 r)).const_mul (v_r r)).const_add (y_lin r (t_r2 r))
          exact h1.congr_of_eventuallyEq hyl_ev
        have hcd_in := ((s24c_contDiff_innerPlanarCurve hdturn0 hyAB hBy_lt).differentiable (by simp) (y_lin r t)).hasDerivAt
        have hcomp_in := hcd_in.scomp t hyl_d
        rw [← hev_in.deriv_eq, hp0] at hcomp_in
        have hd0 := hcomp_in.deriv
        rw [← hev_in.deriv_eq, hp0] at hd0
        exact s24c_innerPlanarCurve_deriv_ne_zero hdturn0 hyAB hBy_lt (y_lin r t)
          ((smul_eq_zero.mp hd0.symm).resolve_left (hvr_pos r).ne')
  -- (C) Single-curve injectivity on `[-δ₀, 1 + δ₀]`:
  have hγ_inj (r : Fin n) : Set.InjOn (γ r) (Set.Icc (-δ₀) (1 + δ₀)) := fun s₁ hs₁ s₂ hs₂ hEq => by
    apply (hκ_sm r).injective
    set t₁ := κ r s₁; set t₂ := κ r s₂
    have ht1_lo := hκ_lo r hs₁.1; have ht1_hi := hκ_hi r hs₁.2
    have ht2_lo := hκ_lo r hs₂.1; have ht2_hi := hκ_hi r hs₂.2
    have hBy_lt : y_B < yEnd (σ r) - d_turn * s24cCapConst := by linarith [hyB_neg, hdturn_y r, hyout0, hr0_pos]
    by_cases h1 : t₁ < t_first r <;> by_cases h2 : t₂ < t_first r
    · rw [hγfull_eq_γ0 r h1.le, hγfull_eq_γ0 r h2.le] at hEq
      exact hγ0_inj r hEq
    · push Not at h2
      rw [hγfull_eq_γ0 r h1.le, hγfull_eq_inner r h2 (by linarith [hδext0 r])] at hEq
      exact False.elim (hγ0_not_KrD r ht1_lo h1 (by
        rw [hEq, hKrD'_iff]
        have hp2 := hpinner_ball2 r h2 (by linarith [show δ_ext r ≤ δ_end / v_r r by dsimp only [δ_ext]; field_simp [(hvr_pos r).ne']; linarith])
        exact ⟨s24cDqRot_mem_openImg D_q hp2, by rw [s24cDqRot_left_inv D_q hp2]; exact hpinner_norm_le_rD r h2 ht2_hi⟩))
    · push Not at h1
      rw [hγfull_eq_inner r h1 (by linarith [hδext0 r]), hγfull_eq_γ0 r h2.le] at hEq
      exact False.elim (hγ0_not_KrD r ht2_lo h2 (by
        rw [← hEq, hKrD'_iff]
        have hp1 := hpinner_ball2 r h1 (by linarith [show δ_ext r ≤ δ_end / v_r r by dsimp only [δ_ext]; field_simp [(hvr_pos r).ne']; linarith])
        exact ⟨s24cDqRot_mem_openImg D_q hp1, by rw [s24cDqRot_left_inv D_q hp1]; exact hpinner_norm_le_rD r h1 ht1_hi⟩))
    · push Not at h1 h2
      rw [hγfull_eq_inner r h1 (by linarith [hδext0 r]), hγfull_eq_inner r h2 (by linarith [hδext0 r])] at hEq
      have hp1 := hpinner_ball2 r h1 (by linarith [show δ_ext r ≤ δ_end / v_r r by dsimp only [δ_ext]; field_simp [(hvr_pos r).ne']; linarith])
      have hp2 := hpinner_ball2 r h2 (by linarith [show δ_ext r ≤ δ_end / v_r r by dsimp only [δ_ext]; field_simp [(hvr_pos r).ne']; linarith])
      have hpeq := s24cDqRot_injOn D_q hp1 hp2 hEq
      by_cases hr1 : t₁ ≤ t_r2 r <;> by_cases hr2 : t₂ ≤ t_r2 r
      · have hn1 := hpinner_norm_of_le_r2 r h1 hr1
        have hn2 := hpinner_norm_of_le_r2 r h2 hr2
        have hheq : h_r r t₁ = h_r r t₂ := by rw [← hn1.1, ← hn2.1, hpeq]
        exact (hhr_santi r).injOn h1 h2 hheq
      · push Not at hr2
        have hn1 := hpinner_norm_of_le_r2 r h1 hr1
        have hn2 := hpinner_norm_lt_r2_of_gt_r2 r hr2 ht2_hi
        rw [hpeq] at hn1; linarith
      · push Not at hr1
        have hn1 := hpinner_norm_lt_r2_of_gt_r2 r hr1 ht1_hi
        have hn2 := hpinner_norm_of_le_r2 r h2 hr2
        rw [hpeq] at hn1; linarith
      · push Not at hr1 hr2
        rw [hpinner_eq_inner_of_ge_r2 r hr1.le, hpinner_eq_inner_of_ge_r2 r hr2.le] at hpeq
        have hyleq := s24c_innerPlanarCurve_injective hdturn0 hyAB hBy_lt hpeq
        rw [hylin_at_t r hr1.le, hylin_at_t r hr2.le] at hyleq
        have hsub : v_r r * (t₁ - t₂) = 0 := by linarith
        have := (mul_eq_zero.mp hsub).resolve_left (hvr_pos r).ne'; linarith
  -- (D) Pairwise disjointness across `r₁ ≠ r₂` on `[-δ₀, 1 + δ₀]`:
  have hγ_pw : Pairwise fun r₁ r₂ =>
      Disjoint (γ r₁ '' Set.Icc (-δ₀) (1 + δ₀)) (γ r₂ '' Set.Icc (-δ₀) (1 + δ₀)) := fun r₁ r₂ hne => by
    rw [Set.disjoint_left]
    rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hEq⟩
    set t₁ := κ r₁ s₁; set t₂ := κ r₂ s₂
    have ht1_lo := hκ_lo r₁ hs₁.1; have ht1_hi := hκ_hi r₁ hs₁.2
    have ht2_lo := hκ_lo r₂ hs₂.1; have ht2_hi := hκ_hi r₂ hs₂.2
    by_cases h1 : t₁ < t_first r₁ <;> by_cases h2 : t₂ < t_first r₂
    · rw [hγfull_eq_γ0 r₁ h1.le, hγfull_eq_γ0 r₂ h2.le] at hEq
      exact Set.disjoint_left.mp (hγ0_pw hne)
        ⟨t₁, ⟨by linarith [hηpre_eps r₁], by linarith [htfirst_lt1 r₁]⟩, rfl⟩
        ⟨t₂, ⟨by linarith [hηpre_eps r₂], by linarith [htfirst_lt1 r₂]⟩, hEq⟩
    · push Not at h2
      rw [hγfull_eq_γ0 r₁ h1.le, hγfull_eq_inner r₂ h2 (by linarith [hδext0 r₂])] at hEq
      exact hγ0_not_KrD r₁ ht1_lo h1 (by
        rw [← hEq, hKrD'_iff]
        have hp2 := hpinner_ball2 r₂ h2 (by linarith [show δ_ext r₂ ≤ δ_end / v_r r₂ by dsimp only [δ_ext]; field_simp [(hvr_pos r₂).ne']; linarith])
        exact ⟨s24cDqRot_mem_openImg D_q hp2, by rw [s24cDqRot_left_inv D_q hp2]; exact hpinner_norm_le_rD r₂ h2 ht2_hi⟩)
    · push Not at h1
      rw [hγfull_eq_inner r₁ h1 (by linarith [hδext0 r₁]), hγfull_eq_γ0 r₂ h2.le] at hEq
      exact hγ0_not_KrD r₂ ht2_lo h2 (by
        rw [hEq, hKrD'_iff]
        have hp1 := hpinner_ball2 r₁ h1 (by linarith [show δ_ext r₁ ≤ δ_end / v_r r₁ by dsimp only [δ_ext]; field_simp [(hvr_pos r₁).ne']; linarith])
        exact ⟨s24cDqRot_mem_openImg D_q hp1, by rw [s24cDqRot_left_inv D_q hp1]; exact hpinner_norm_le_rD r₁ h1 ht1_hi⟩)
    · push Not at h1 h2
      rw [hγfull_eq_inner r₁ h1 (by linarith [hδext0 r₁]), hγfull_eq_inner r₂ h2 (by linarith [hδext0 r₂])] at hEq
      have hp1 := hpinner_ball2 r₁ h1 (by linarith [show δ_ext r₁ ≤ δ_end / v_r r₁ by dsimp only [δ_ext]; field_simp [(hvr_pos r₁).ne']; linarith])
      have hp2 := hpinner_ball2 r₂ h2 (by linarith [show δ_ext r₂ ≤ δ_end / v_r r₂ by dsimp only [δ_ext]; field_simp [(hvr_pos r₂).ne']; linarith])
      have hpeq := s24cDqRot_injOn D_q hp2 hp1 hEq
      by_cases hr1 : t₁ ≤ t_r2 r₁ <;> by_cases hr2 : t₂ ≤ t_r2 r₂
      · -- Both in polar annulus `[r_2, r_D']`: compare common radius `ρ = h_r r₁ t₁ = h_r r₂ t₂`!
        have hn1 := hpinner_norm_of_le_r2 r₁ h1 hr1
        have hn2 := hpinner_norm_of_le_r2 r₂ h2 hr2
        have hρeq : h_r r₂ t₂ = h_r r₁ t₁ := by rw [← hn1.1, ← hn2.1, hpeq]
        set ρ := h_r r₁ t₁
        have hpol_eq : s24cPolar ρ (Θ_r r₂ t₂) = s24cPolar ρ (Θ_r r₁ t₁) := by
          have h1' : p_inner r₁ t₁ = s24cPolar ρ (Θ_r r₁ t₁) := by
            dsimp only [p_inner]; rw [ite_eq_left (hr1.trans_lt (htyA_gt r₁))]
          have h2' : p_inner r₂ t₂ = s24cPolar ρ (Θ_r r₂ t₂) := by
            dsimp only [p_inner]; rw [ite_eq_left (hr2.trans_lt (htyA_gt r₂)), hρeq]
          rwa [h1', h2'] at hpeq
        by_cases hmid : r_mid2 ≤ ρ
        · -- Both have `|Θ_r r t - α_init r| < d_α / 4`!
          have hcl (r : Fin n) {t : ℝ} (htf : t_first r ≤ t) (hρ : r_mid2 ≤ h_r r t) :
              |Θ_r r t - α_init r| < d_α / 4 := by
            by_cases hdt : t ≤ t_first r + δ_r r
            · exact hΘ_close r t ⟨htf, hdt⟩
            · push Not at hdt
              rw [hΘ_ann r t hdt.le, Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))]
              ring_nf; rw [abs_zero]; positivity
          have hc1 := hcl r₁ h1 hmid
          have hc2 := hcl r₂ h2 (by linarith)
          have hgap := hdα_gap r₂ r₁ hne.symm
          have hdiff_pos : 0 < |Θ_r r₂ t₂ - Θ_r r₁ t₁| := by
            have htri : |α_init r₂ - α_init r₁| ≤ |α_init r₂ - Θ_r r₂ t₂| + |Θ_r r₂ t₂ - Θ_r r₁ t₁| + |Θ_r r₁ t₁ - α_init r₁| := by
              have h1 := abs_add_le (α_init r₂ - Θ_r r₂ t₂) (Θ_r r₂ t₂ - Θ_r r₁ t₁)
              have h2 := abs_add_le (α_init r₂ - Θ_r r₁ t₁) (Θ_r r₁ t₁ - α_init r₁)
              have e1 : α_init r₂ - Θ_r r₂ t₂ + (Θ_r r₂ t₂ - Θ_r r₁ t₁) = α_init r₂ - Θ_r r₁ t₁ := by ring
              have e2 : α_init r₂ - Θ_r r₁ t₁ + (Θ_r r₁ t₁ - α_init r₁) = α_init r₂ - α_init r₁ := by ring
              rw [e1] at h1; rw [e2] at h2; linarith
            rw [abs_sub_comm (α_init r₂) (Θ_r r₂ t₂)] at htri; linarith
          have hdiff_lt : |Θ_r r₂ t₂ - Θ_r r₁ t₁| < 2 * Real.pi := by
            have htri : |Θ_r r₂ t₂ - Θ_r r₁ t₁| ≤ |Θ_r r₂ t₂ - α_init r₂| + |α_init r₂ - α_init r₁| + |α_init r₁ - Θ_r r₁ t₁| := by
              have h1 := abs_add_le (Θ_r r₂ t₂ - α_init r₂) (α_init r₂ - α_init r₁)
              have h2 := abs_add_le (Θ_r r₂ t₂ - α_init r₁) (α_init r₁ - Θ_r r₁ t₁)
              have e1 : Θ_r r₂ t₂ - α_init r₂ + (α_init r₂ - α_init r₁) = Θ_r r₂ t₂ - α_init r₁ := by ring
              have e2 : Θ_r r₂ t₂ - α_init r₁ + (α_init r₁ - Θ_r r₁ t₁) = Θ_r r₂ t₂ - Θ_r r₁ t₁ := by ring
              rw [e1] at h1; rw [e2] at h2; linarith
            rw [abs_sub_comm (α_init r₁) (Θ_r r₁ t₁)] at htri; linarith
          have hΘeq := ((s24cPolar_eq_iff (by linarith) (by linarith) hdiff_lt).mp hpol_eq).2
          rw [hΘeq, sub_self, abs_zero] at hdiff_pos; linarith
        · -- `ρ < r_mid2`: both have `t ≥ t_first + δ_r`, so `Θ_r` is the SAME convex combo of `φ_ray` and `α_init`!
          push Not at hmid
          have hge_d (r : Fin n) {t : ℝ} (htf : t_first r ≤ t) (hρ : h_r r t < r_mid2) :
              t_first r + δ_r r ≤ t := by
            by_contra hlt'; push Not at hlt'
            have h1 := (hhr_santi r).antitoneOn htf (by linarith [hδr0 r]) hlt'.le
            linarith [hhr_mid r]
          have hd1 := hge_d r₁ h1 hmid
          have hd2 := hge_d r₂ h2 (by linarith)
          set λ := Real.smoothTransition ((ρ - r_2) / (r_mid2 - r_2))
          have hλ0 : 0 ≤ λ := Real.smoothTransition.nonneg _
          have hλ1 : λ ≤ 1 := Real.smoothTransition.le_one _
          have hΘ1 : Θ_r r₁ t₁ = (1 - λ) * φ_ray r₁ + λ * α_init r₁ := by
            rw [hΘ_ann r₁ t₁ hd1]; dsimp only [λ]; ring
          have hΘ2 : Θ_r r₂ t₂ = (1 - λ) * φ_ray r₂ + λ * α_init r₂ := by
            rw [hΘ_ann r₂ t₂ hd2, hρeq]; dsimp only [λ]; ring
          have hsub_eq : Θ_r r₂ t₂ - Θ_r r₁ t₁ = (1 - λ) * (φ_ray r₂ - φ_ray r₁) + λ * (α_init r₂ - α_init r₁) := by
            rw [hΘ1, hΘ2]; ring
          have hα_ne : α_init r₁ ≠ α_init r₂ := fun h => hne (hα_inj h)
          rcases lt_or_gt_of_ne hα_ne with hlt | hgt
          · have hφ_lt : φ_ray r₁ < φ_ray r₂ := by
              dsimp only [φ_ray]; linarith [(hαray_order r₁ r₂).mp hlt]
            have hφ_bd : φ_ray r₂ - φ_ray r₁ < 2 * Real.pi := by
              dsimp only [φ_ray]; linarith [(hαray_Ioo r₁).1, (hαray_Ioo r₂).2, hαmax_pi, Real.pi_pos]
            have hα_bd : α_init r₂ - α_init r₁ < 2 * Real.pi := by
              linarith [(hα_Ioc r₁).1, (hα_Ioc r₂).2]
            have hpos : 0 < Θ_r r₂ t₂ - Θ_r r₁ t₁ := by rw [hsub_eq]; nlinarith
            have hlt2pi : Θ_r r₂ t₂ - Θ_r r₁ t₁ < 2 * Real.pi := by rw [hsub_eq]; nlinarith
            have hΘeq := ((s24cPolar_eq_iff (by linarith) (by linarith) (by rw [abs_of_pos hpos]; exact hlt2pi)).mp hpol_eq).2
            linarith
          · have hφ_lt : φ_ray r₂ < φ_ray r₁ := by
              dsimp only [φ_ray]; linarith [(hαray_order r₂ r₁).mp hgt]
            have hφ_bd : φ_ray r₁ - φ_ray r₂ < 2 * Real.pi := by
              dsimp only [φ_ray]; linarith [(hαray_Ioo r₂).1, (hαray_Ioo r₁).2, hαmax_pi, Real.pi_pos]
            have hα_bd : α_init r₁ - α_init r₂ < 2 * Real.pi := by
              linarith [(hα_Ioc r₂).1, (hα_Ioc r₁).2]
            have hneg : Θ_r r₂ t₂ - Θ_r r₁ t₁ < 0 := by rw [hsub_eq]; nlinarith
            have hgt2pi : -(2 * Real.pi) < Θ_r r₂ t₂ - Θ_r r₁ t₁ := by rw [hsub_eq]; nlinarith
            have hΘeq := ((s24cPolar_eq_iff (by linarith) (by linarith) (by rw [abs_of_neg hneg]; linarith)).mp hpol_eq).2
            linarith
      · push Not at hr2
        have hn1 := hpinner_norm_of_le_r2 r₁ h1 hr1
        have hn2 := hpinner_norm_lt_r2_of_gt_r2 r₂ hr2 ht2_hi
        rw [hpeq] at hn2; linarith
      · push Not at hr1
        have hn1 := hpinner_norm_lt_r2_of_gt_r2 r₁ hr1 ht1_hi
        have hn2 := hpinner_norm_of_le_r2 r₂ h2 hr2
        rw [hpeq] at hn2; linarith
      · push Not at hr1 hr2
        rw [hpinner_eq_inner_of_ge_r2 r₁ hr1.le, hpinner_eq_inner_of_ge_r2 r₂ hr2.le] at hpeq
        have hBy1 : y_B < yEnd (σ r₁) - d_turn * s24cCapConst := by linarith [hyB_neg, hdturn_y r₁, hyout0, hr0_pos]
        have hBy2 : y_B < yEnd (σ r₂) - d_turn * s24cCapConst := by linarith [hyB_neg, hdturn_y r₂, hyout0, hr0_pos]
        have hα_ne : α_init r₁ ≠ α_init r₂ := fun h => hne (hα_inj h)
        rcases lt_or_gt_of_ne hα_ne with hlt | hgt
        · have htan : Real.tan (α_ray r₁) < Real.tan (α_ray r₂) :=
            Real.strictMonoOn_tan
              ⟨by linarith [(hαray_Ioo r₁).1, Real.pi_pos], by linarith [(hαray_Ioo r₁).2, hαmax_pi, Real.pi_pos]⟩
              ⟨by linarith [(hαray_Ioo r₂).1, Real.pi_pos], by linarith [(hαray_Ioo r₂).2, hαmax_pi, Real.pi_pos]⟩
              ((hαray_order r₁ r₂).mp hlt)
          exact Set.disjoint_left.mp
            (s24c_innerPlanarCurve_disjoint_of_lt hdturn0 hyAB (by linarith [hyB_neg]) hBy1 hBy2 htan
              (hdturn_x r₁ r₂ ((hxCol_order r₁ r₂).mp hlt)) ((hσ_order r₁ r₂).mp hlt)
              (by linarith [hdturn_y r₁, hyout0]))
            ⟨y_lin r₁ t₁, rfl⟩ ⟨y_lin r₂ t₂, hpeq⟩
        · have htan : Real.tan (α_ray r₂) < Real.tan (α_ray r₁) :=
            Real.strictMonoOn_tan
              ⟨by linarith [(hαray_Ioo r₂).1, Real.pi_pos], by linarith [(hαray_Ioo r₂).2, hαmax_pi, Real.pi_pos]⟩
              ⟨by linarith [(hαray_Ioo r₁).1, Real.pi_pos], by linarith [(hαray_Ioo r₁).2, hαmax_pi, Real.pi_pos]⟩
              ((hαray_order r₂ r₁).mp hgt)
          exact Set.disjoint_left.mp
            (s24c_innerPlanarCurve_disjoint_of_lt hdturn0 hyAB (by linarith [hyB_neg]) hBy2 hBy1 htan
              (hdturn_x r₂ r₁ ((hxCol_order r₂ r₁).mp hgt)) ((hσ_order r₂ r₁).mp hgt)
              (by linarith [hdturn_y r₂, hyout0]))
            ⟨y_lin r₂ t₂, rfl⟩ ⟨y_lin r₁ t₁, hpeq.symm⟩
  -- (E) Curve `γ r` maps `[-δ₀, 1 + δ₀]` into `ball 0 R \ Z` and satisfies the 3 monotone zone properties!
  have hγ_ball_Z (r : Fin n) (s : ℝ) (hs : s ∈ Set.Icc (-δ₀) (1 + δ₀)) :
      γ r s ∈ Metric.ball (0 : Euc 2) R ∧ γ r s ∉ Z := by
    set t := κ r s
    have ht_lo := hκ_lo r hs.1; have ht_hi := hκ_hi r hs.2
    have hBy_lt : y_B < yEnd (σ r) - d_turn * s24cCapConst := by linarith [hyB_neg, hdturn_y r, hyout0, hr0_pos]
    by_cases h1 : t < t_first r
    · dsimp only [γ]; rw [hγfull_eq_γ0 r h1.le]
      have h0 := hγ0_in r ⟨by linarith [hηpre_eps r], by linarith [htfirst_lt1 r]⟩
      exact ⟨h0.1, fun hz => h0.2 (Or.inl hz)⟩
    · push Not at h1
      dsimp only [γ]; rw [hγfull_eq_inner r h1 (by linarith [hδext0 r])]
      have hp2 := hpinner_ball2 r h1 (by linarith [show δ_ext r ≤ δ_end / v_r r by dsimp only [δ_ext]; field_simp [(hvr_pos r).ne']; linarith])
      have hopen := s24cDqRot_mem_openImg D_q hp2
      refine ⟨hDq_sub hopen, fun hz => ?_⟩
      have hinv : s24cDqRotInv D_q (s24cDqRot D_q (p_inner r t)) = p_inner r t := s24cDqRot_left_inv D_q hp2
      by_cases htr : t ≤ t_r2 r
      · have hn := hpinner_norm_of_le_r2 r h1 htr
        exact hZ_not_in_ann _ hz hopen (by rw [hinv, hn.1]; exact ⟨by linarith [hn.2.1], by linarith [hn.2.2]⟩)
      · push Not at htr
        by_cases hyB_lt : y_lin r t < y_B
        · have hne_ann : ‖p_inner r t‖ ∈ Set.Icc r_0 r_3 := by
            refine ⟨?_, (hpinner_norm_lt_r2_of_gt_r2 r htr ht_hi).le.trans (by linarith)⟩
            rw [hpinner_eq_inner_of_ge_r2 r htr.le,
              s24c_innerPlanarCurve_eq_graph hdturn0 hyAB hBy_lt (by linarith)]
            have hy_le : |y_lin r t| ≤ ‖(WithLp.toLp 2 ![s24cRayToVertX (α_ray r) (xCol r) y_A y_B (y_lin r t), y_lin r t] : Euc 2)‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 ![s24cRayToVertX (α_ray r) (xCol r) y_A y_B (y_lin r t), y_lin r t] : Euc 2) 1
            rw [abs_of_neg (by linarith [hyB_neg])] at hy_le
            dsimp only [y_B] at hyB_lt; linarith
          exact hZ_not_in_ann _ hz hopen (by rwa [hinv])
        · push Not at hyB_lt
          by_cases hvert : y_lin r t ≤ yEnd (σ r) - d_turn * s24cCapConst
          · -- Pure vertical `x = xCol r`:
            have hx_eq : (p_inner r t) 0 = xCol r := by
              rw [hpinner_eq_inner_of_ge_r2 r htr.le, s24c_innerPlanarCurve_eq_graph hdturn0 hyAB hBy_lt hvert,
                s24c_rayToVertX_of_ge hyAB hyB_lt]; rfl
            exact hxCol_notZ r ⟨s24cDqRot D_q (p_inner r t), ⟨hz, hopen⟩, by rw [hinv, hx_eq]⟩
          · push Not at hvert
            -- L-turn `0 < y_out < y ≤ yEnd (σ r)` contradicts `hy_Z_strip`!
            have hy_pos_l : 0 < (p_inner r t) 1 ∧ (p_inner r t) 1 ≤ yEnd (σ r) := by
              rw [hpinner_eq_inner_of_ge_r2 r htr.le, s24c_innerPlanarCurve_eq_lTurn hdturn0 hyAB hyB_lt]
              have hb := s24c_lTurnCurve_bounds (x_c := xCol r) (y_e := yEnd (σ r)) (d := d_turn)
                (u := y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst)) hdturn0
              exact ⟨by linarith [hb.2.2.2.2 (by linarith), hdturn_y r, hyout0], hb.2.1⟩
            rcases hy_Z_strip (σ r) _ hz hopen with hle0 | hgt_e
            · rw [hinv] at hle0; linarith
            · rw [hinv] at hgt_e; linarith
  -- (F1) Outer half `[-δ₀, 1/2 + δ₀]` avoids compact `K_nar := D_q.φ '' s24cModelNarrowFootprintDq (1/256)`:
  let K_nar : Set (Euc 2) := D_q.φ '' s24cModelNarrowFootprintDq (1 / 256)
  have hKnar_cpt : IsCompact K_nar :=
    (s24cModelNarrowFootprintDq_isCompact (1 / 256)).image_of_continuousOn
      (D_q.cd_φ.continuousOn.mono fun u hu => mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp (s24cModelNarrowFootprintDq_subset_closedBall _ hu)).trans_lt (by linarith)))
  have hγ_outer_clear (r : Fin n) (s : ℝ) (hs : s ∈ Set.Icc (-δ₀) (1 / 2 + δ₀)) :
      γ r s ∉ K_nar := by
    set t := κ r s
    have ht_lo := hκ_lo r hs.1
    have ht_lt_zero : t < t_zero r := ((hκ_sm r).monotone (by linarith [hs.2, hδ₀_le r])).trans_lt (hdper_h1 r)
    have ht_hi : t ≤ t_end r + δ_ext r := hκ_hi r (by linarith [hs.2, hδ₀_lt16])
    rintro ⟨u, hu, hEq⟩
    have hu_le : ‖u‖ ≤ 20 * cliffR0 := mem_closedBall_zero_iff.mp (s24cModelNarrowFootprintDq_subset_closedBall _ hu)
    have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := mem_ball_zero_iff.mpr (hu_le.trans_lt (by linarith))
    by_cases h1 : t < t_first r
    · dsimp only [γ] at hEq; rw [hγfull_eq_γ0 r h1.le] at hEq
      exact hγ0_not_KrD r ht_lo h1 ⟨u, mem_closedBall_zero_iff.mpr (by linarith), hEq⟩
    · push Not at h1
      dsimp only [γ] at hEq; rw [hγfull_eq_inner r h1 (by linarith [hδext0 r])] at hEq
      have hp2 := hpinner_ball2 r h1 (by linarith [show δ_ext r ≤ δ_end / v_r r by dsimp only [δ_ext]; field_simp [(hvr_pos r).ne']; linarith])
      have hp_eq : p_inner r t = s24cRot45 u := by
        have hrot2 : s24cRot45 u ∈ Metric.ball (0 : Euc 2) 2 := by
          rw [mem_ball_zero_iff, s24cRot45_norm]; exact mem_ball_zero_iff.mp hu2
        have hDq_eq : s24cDqRot D_q (s24cRot45 u) = D_q.φ u := by
          dsimp only [s24cDqRot]; rw [s24cRot45_invol]
        exact (s24cDqRot_injOn D_q hrot2 hp2 (hDq_eq.trans hEq)).symm
      by_cases htr : t ≤ t_r2 r
      · have hn := hpinner_norm_of_le_r2 r h1 htr
        have hnr : ‖p_inner r t‖ = ‖u‖ := by rw [hp_eq, s24cRot45_norm]
        linarith [hn.1, hn.2.1]
      · push Not at htr
        have hBy_lt : y_B < yEnd (σ r) - d_turn * s24cCapConst := by linarith [hyB_neg, hdturn_y r, hyout0, hr0_pos]
        have hyl_neg : y_lin r t < 0 := by
          have h0 := (hylin_tofy r (y := 0) (by linarith [hylin_tr2 r, hyAB, hyB_neg])).2
          rw [hylin_at_t r htr.le]
          rw [hylin_at_t r (hylin_tofy r (y := 0) (by linarith [hylin_tr2 r, hyAB, hyB_neg])).1] at h0
          have : v_r r * (t - t_zero r) < 0 := mul_neg_of_pos_of_neg (hvr_pos r) (by linarith)
          dsimp only [t_zero] at this; linarith
        have hp1_neg : (p_inner r t) 1 < 0 := by
          rw [hpinner_eq_inner_of_ge_r2 r htr.le,
            s24c_innerPlanarCurve_eq_graph hdturn0 hyAB hBy_lt (by linarith [hdturn_y r, hyout0])]
          exact hyl_neg
        have hdiff : u 0 - u 1 = Real.sqrt 2 * (p_inner r t) 1 := by
          have := (s24cRot45_sum_diff (p_inner r t)).2
          rw [hp_eq, s24cRot45_invol] at this; exact this
        have hneg : u 0 - u 1 < 0 := by rw [hdiff]; exact mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num)) hp1_neg
        linarith [hu.2.1]
  -- (F2) Crossing band `[1/2 - δ₀, 7/8]` lands strictly inside open slice `O_cross r`:
  let O_cross (r : Fin n) : Set (Euc 2) :=
    D_q.openImg ∩ {w : Euc 2 | |(s24cDqRotInv D_q w) 0 - xCol r| < δ_x / 2 ∧ |(s24cDqRotInv D_q w) 1| < y_out / 2}
  have hOcross_open (r : Fin n) : IsOpen (O_cross r) := by
    have hc := (s24cDqRotInv_contDiffOn D_q).continuousOn
    have h0 : ContinuousOn (fun w => |(s24cDqRotInv D_q w) 0 - xCol r|) D_q.openImg :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hc).sub continuousOn_const).abs
    have h1 : ContinuousOn (fun w => |(s24cDqRotInv D_q w) 1|) D_q.openImg :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hc).abs
    have hEq : O_cross r = (D_q.openImg ∩ {w | |(s24cDqRotInv D_q w) 0 - xCol r| < δ_x / 2}) ∩
        (D_q.openImg ∩ {w | |(s24cDqRotInv D_q w) 1| < y_out / 2}) := by ext w; simp [O_cross]; tauto
    rw [hEq]
    exact (h0.isOpen_inter_preimage D_q.isOpen_img (isOpen_lt continuous_id continuous_const)).inter
      (h1.isOpen_inter_preimage D_q.isOpen_img (isOpen_lt continuous_id continuous_const))
  have hγ_cross (r : Fin n) (s : ℝ) (hs : s ∈ Set.Icc (1 / 2 - δ₀) (7 / 8)) : γ r s ∈ O_cross r := by
    set t := κ r s
    have hlo : t_of_y r (-(y_out / 3)) < t :=
      (hdper_h2 r).trans_le ((hκ_sm r).monotone (by linarith [hs.1, hδ₀_le r]))
    have hhi : t ≤ t_hi r := by
      have := (hκ_sm r).monotone hs.2; rwa [hκ78 r] at this
    have htr_gt : t_r2 r < t := by
      have h1 : t_r2 r < t_of_y r (-(y_out / 3)) := by
        dsimp only [t_of_y]
        have : 0 < (-(y_out / 3) - y_lin r (t_r2 r)) / v_r r := by
          have hy_lo_gt_B : y_B < -(2 * y_out) := by
            have h1' : y_out ≤ 1 / 256 := min_le_left _ _
            have h2' : 20 * cliffR0 > 2 / 5 := by
              have hsq : (20 * cliffR0) ^ 2 = 25 / 128 := by rw [mul_pow, cliffR0_sq]; norm_num
              nlinarith [cliffR0_pos]
            linarith [hyB_neg]
          exact div_pos (by linarith [hylin_tr2 r, hyAB]) (hvr_pos r)
        linarith
      exact h1.trans hlo
    have h1 : t_first r ≤ t := ((htr2_gt r).le.trans' (by linarith [hδr0 r])).trans htr_gt.le
    have ht_hi_e : t ≤ t_end r + δ_ext r := hκ_hi r (by linarith [hs.2, hδ₀_pos])
    have hp2 := hpinner_ball2 r h1 (by linarith [show δ_ext r ≤ δ_end / v_r r by dsimp only [δ_ext]; field_simp [(hvr_pos r).ne']; linarith])
    have hyl_bounds : -(y_out / 3) < y_lin r t ∧ y_lin r t ≤ y_out / 4 := by
      have h_l := (hylin_tofy r (y := -(y_out / 3)) (by
        have h1' : y_out ≤ 1 / 256 := min_le_left _ _
        have h2' : 20 * cliffR0 > 2 / 5 := by
          have hsq : (20 * cliffR0) ^ 2 = 25 / 128 := by rw [mul_pow, cliffR0_sq]; norm_num
          nlinarith [cliffR0_pos]
        linarith [hylin_tr2 r, hyAB, hyB_neg])).2
      have h_r := (hylin_tofy r (y := y_out / 4) (by linarith [hylin_tr2 r, hyAB, hyB_neg])).2
      rw [hylin_at_t r htr_gt.le]
      rw [hylin_at_t r (hylin_tofy r (y := -(y_out / 3)) (by
        have h1' : y_out ≤ 1 / 256 := min_le_left _ _
        have h2' : 20 * cliffR0 > 2 / 5 := by
          have hsq : (20 * cliffR0) ^ 2 = 25 / 128 := by rw [mul_pow, cliffR0_sq]; norm_num
          nlinarith [cliffR0_pos]
        linarith [hylin_tr2 r, hyAB, hyB_neg])).1] at h_l
      rw [hylin_at_t r (hylin_tofy r (y := y_out / 4) (by linarith [hylin_tr2 r, hyAB, hyB_neg])).1] at h_r
      have h1' : v_r r * (t - t_of_y r (-(y_out / 3))) > 0 := mul_pos (hvr_pos r) (by linarith)
      have h2' : v_r r * (t - t_hi r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hvr_pos r).le (by linarith)
      dsimp only [t_hi] at h2'; exact ⟨by linarith, by linarith⟩
    have hBy_lt : y_B < yEnd (σ r) - d_turn * s24cCapConst := by linarith [hyB_neg, hdturn_y r, hyout0, hr0_pos]
    have hyB_le : y_B ≤ y_lin r t := by
      have h1' : y_out ≤ 1 / 256 := min_le_left _ _
      have h2' : 20 * cliffR0 > 2 / 5 := by
        have hsq : (20 * cliffR0) ^ 2 = 25 / 128 := by rw [mul_pow, cliffR0_sq]; norm_num
        nlinarith [cliffR0_pos]
      linarith [hyB_neg, hyl_bounds.1]
    have hp_eq : p_inner r t = WithLp.toLp 2 ![xCol r, y_lin r t] := by
      rw [hpinner_eq_inner_of_ge_r2 r htr_gt.le,
        s24c_innerPlanarCurve_eq_graph hdturn0 hyAB hBy_lt (by linarith [hdturn_y r, hyl_bounds.2]),
        s24c_rayToVertX_of_ge hyAB hyB_le]
    dsimp only [γ]; rw [hγfull_eq_inner r h1 (by linarith [hδext0 r])]
    refine ⟨s24cDqRot_mem_openImg D_q hp2, ?_, ?_⟩
    · rw [s24cDqRot_left_inv D_q hp2, hp_eq]; simp [half_pos hδx0]
    · rw [s24cDqRot_left_inv D_q hp2, hp_eq]
      change |y_lin r t| < y_out / 2; rw [abs_lt]; constructor <;> linarith [hyl_bounds.1, hyl_bounds.2]
  -- (F3) Inner tail `[7/8, 1 + δ₀]` lands strictly inside open set `O_int := D_q.φ '' interior (s24cModelNarrowFootprintDq (1/256))`:
  let O_int : Set (Euc 2) := D_q.φ '' interior (s24cModelNarrowFootprintDq (1 / 256))
  have hOint_open : IsOpen O_int := by
    have hsub2 : interior (s24cModelNarrowFootprintDq (1 / 256)) ⊆ Metric.ball (0 : Euc 2) 2 := fun u hu =>
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp
        (s24cModelNarrowFootprintDq_subset_closedBall _ (interior_subset hu))).trans_lt (by linarith))
    have hEq : O_int = D_q.openImg ∩ D_q.φ_inv ⁻¹' interior (s24cModelNarrowFootprintDq (1 / 256)) := by
      ext w; constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨by rw [← D_q.maps_to]; exact ⟨u, hsub2 hu, rfl⟩, by rw [D_q.left_inv u (hsub2 hu)]; exact hu⟩
      · rintro ⟨hopen, hu⟩
        exact ⟨D_q.φ_inv w, hu, D_q.right_inv w hopen⟩
    rw [hEq]
    exact D_q.cd_inv.continuousOn.isOpen_inter_preimage D_q.isOpen_img isOpen_interior
  have hγ_tail_int (r : Fin n) (s : ℝ) (hs : s ∈ Set.Icc (7 / 8 : ℝ) (1 + δ₀)) : γ r s ∈ O_int := by
    set t := κ r s
    have hlo : t_hi r ≤ t := by have := (hκ_sm r).monotone hs.1; rwa [hκ78 r] at this
    have hhi : t ≤ t_end r + δ_ext r := hκ_hi r hs.2
    have htr_gt : t_r2 r < t :=
      (htyA_gt r).trans ((hknots_ord r).1.trans ((hknots_ord r).2.1.trans
        ((hknots_ord r).2.2.1.trans ((hknots_ord r).2.2.2.1.trans (hknots_ord r).2.2.2.2.1)))) |>.trans_le hlo
    have h1 : t_first r ≤ t := ((htr2_gt r).le.trans' (by linarith [hδr0 r])).trans htr_gt.le
    have hBy_lt : y_B < yEnd (σ r) - d_turn * s24cCapConst := by linarith [hyB_neg, hdturn_y r, hyout0, hr0_pos]
    have hyl_ge : y_out / 4 ≤ y_lin r t := by
      have hr_eq := (hylin_tofy r (y := y_out / 4) (by linarith [hylin_tr2 r, hyAB, hyB_neg])).2
      rw [hylin_at_t r htr_gt.le]
      rw [hylin_at_t r (hylin_tofy r (y := y_out / 4) (by linarith [hylin_tr2 r, hyAB, hyB_neg])).1] at hr_eq
      have : 0 ≤ v_r r * (t - t_hi r) := mul_nonneg (hvr_pos r).le (by linarith)
      dsimp only [t_hi] at this; linarith
    have hyl_le : y_lin r t ≤ yEnd (σ r) + xCol r + δ_end / 8 := by
      rw [hylin_at_t r htr_gt.le]
      have h1' : t - t_r2 r ≤ (yEnd (σ r) + xCol r - y_lin r (t_r2 r)) / v_r r + δ_ext r := by
        dsimp only [t_end, t_of_y] at hhi; linarith
      have h2' := mul_le_mul_of_nonneg_left h1' (hvr_pos r).le
      have h3' : v_r r * δ_ext r = δ_end / 8 := by dsimp only [δ_ext]; field_simp [(hvr_pos r).ne']
      rw [mul_add, mul_div_cancel₀ _ (hvr_pos r).ne', h3'] at h2'; linarith
    have hyB_le : y_B ≤ y_lin r t := by linarith [hyB_neg, hr0_pos, hyout0]
    set p := p_inner r t
    have hp_lturn : p = s24cLTurnCurve (xCol r) (yEnd (σ r)) d_turn (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst)) := by
      dsimp only [p]; rw [hpinner_eq_inner_of_ge_r2 r htr_gt.le, s24c_innerPlanarCurve_eq_lTurn hdturn0 hyAB hyB_le]
    have hb := s24c_lTurnCurve_bounds (x_c := xCol r) (y_e := yEnd (σ r)) (d := d_turn)
      (u := y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst)) hdturn0
    have hp0_ge : -(δ_end / 8) ≤ p 0 := by
      rw [hp_lturn]
      by_cases hu : y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst) ≤ d_turn
      · linarith [hb.2.2.1 hu, hdturn_x_le r]
      · push Not at hu; rw [s24c_lTurnCurve_of_ge hdturn0 hu.le]
        change -(δ_end / 8) ≤ xCol r + d_turn * s24cCapConst - (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))
        linarith
    have hp0_le : p 0 ≤ xCol r := by rw [hp_lturn]; exact hb.1
    have hp1_ge : y_out / 4 ≤ p 1 := by
      rw [hp_lturn]
      by_cases hu : y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst) ≤ 0
      · rw [s24c_lTurnCurve_of_nonpos hdturn0 hu]
        change y_out / 4 ≤ yEnd (σ r) - d_turn * s24cCapConst + (y_lin r t - (yEnd (σ r) - d_turn * s24cCapConst))
        linarith
      · push Not at hu; linarith [hb.2.2.2.2 hu.le, hdturn_y r, hyout0]
    have hp1_le : p 1 ≤ yEnd (σ r) := by rw [hp_lturn]; exact hb.2.1
    have hpsq : ‖p‖ ^ 2 < 25 / 128 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      have ha0 : |p 0| < 1 / 50 := abs_lt.mpr ⟨by linarith [hδend_128], by linarith [hxCol_lt50 r]⟩
      have ha1 : |p 1| < 1 / 64 := abs_lt.mpr ⟨by linarith, by linarith [hy_small (σ r)]⟩
      have h0sq : p 0 ^ 2 < (1 / 50 : ℝ) ^ 2 := by nlinarith [abs_lt.mp ha0]
      have h1sq : p 1 ^ 2 < (1 / 64 : ℝ) ^ 2 := by nlinarith [abs_lt.mp ha1]
      linarith
    have hsq2_lt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hyc : Real.sqrt 2 * p 1 < 20 * (1 / 256 : ℝ) := by
      have : p 1 < 1 / 64 := hp1_le.trans_lt (hy_small (σ r))
      nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
    have hxlo : -(20 / 64 : ℝ) < (p 0 + p 1) / Real.sqrt 2 := by
      have hsum_pos : 0 < p 0 + p 1 := by linarith [hδend_yout]
      have : 0 < (p 0 + p 1) / Real.sqrt 2 := div_pos hsum_pos (Real.sqrt_pos.mpr (by norm_num))
      linarith
    have hrot_in := s24c_rot45_mem_interior_narrowFootprintDq hpsq (by linarith) hyc hxlo
    dsimp only [γ]; rw [hγfull_eq_inner r h1 (by linarith [hδext0 r])]
    exact ⟨s24cRot45 p, hrot_in, rfl⟩
  -- Step 10: Thicken curves `γ r` via `s24c_06c6a_normal_strip_of_curves`, then shrink `ε` by compactness for all 4 open conditions!
  obtain ⟨ε₁, hε₁0, hε₁_le, hΦ_bij1, hΦ_inj1, hΦ_pw1⟩ :=
    s24c_06c6a_normal_strip_of_curves γ hδ₀_pos hγ_cd hγ_reg hγ_inj hγ_pw
  let Φ (r : Fin n) : Euc 2 → Euc 2 := s24cCurveStrip (γ r)
  have hΦ_cd (r : Fin n) : ContDiff ℝ ∞ (Φ r) := s24c_contDiff_curveStrip (hγ_cd r)
  -- Compactness strip-shrinking helper: if `γ r '' [a, b] ⊆ U` (open), there is `ε' > 0` with `Φ r '' ([a', b'] × [-ε', ε']) ⊆ U`:
  have hShrink_open : ∀ (r : Fin n) (a b : ℝ) (U : Set (Euc 2)),
      a ≤ b → IsOpen U → (∀ s ∈ Set.Icc a b, γ r s ∈ U) →
      ∃ e : ℝ, 0 < e ∧ ∀ s : Euc 2, s 0 ∈ Set.Icc a b → |s 1| ≤ e → Φ r s ∈ U := by
    intro r a b U hab hUo hsub
    let seg : Set (Euc 2) := (fun t : ℝ => WithLp.toLp 2 ![t, 0]) '' Set.Icc a b
    have hseg_cpt : IsCompact seg :=
      isCompact_Icc.image ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const))
    have hpre_open : IsOpen (Φ r ⁻¹' U) := hUo.preimage (hΦ_cd r).continuous
    have hseg_sub : seg ⊆ Φ r ⁻¹' U := by
      rintro _ ⟨t, ht, rfl⟩; simpa [Φ, s24cCurveStrip] using hsub t ht
    obtain ⟨d, hd0, hd_sub⟩ := hseg_cpt.exists_thickening_subset_open hpre_open hseg_sub
    refine ⟨d / 2, half_pos hd0, fun s hs0 hs1 => hd_sub ?_⟩
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![s 0, 0], ⟨s 0, hs0, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub_v : s - WithLp.toLp 2 ![s 0, 0] = WithLp.toLp 2 ![0, s 1] := by ext i; fin_cases i <;> simp
    rw [hsub_v]
    have hn : ‖(WithLp.toLp 2 ![0, s 1] : Euc 2)‖ = |s 1| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    rw [hn]; linarith
  have hε_per (r : Fin n) : ∃ er : ℝ, 0 < er ∧ er ≤ min (ε₁ / 2) (1 / 64) ∧
      (∀ s : Euc 2, s 0 ∈ Set.Icc (-δ₀) (1 + δ₀) → |s 1| ≤ er → Φ r s ∈ Metric.ball (0 : Euc 2) R ∧ Φ r s ∉ Z) ∧
      (∀ s : Euc 2, s 0 ∈ Set.Icc (-δ₀) (1 / 2 + δ₀) → |s 1| ≤ er → Φ r s ∉ K_nar) ∧
      (∀ s : Euc 2, s 0 ∈ Set.Icc (1 / 2 - δ₀) (7 / 8) → |s 1| ≤ er → Φ r s ∈ O_cross r) ∧
      (∀ s : Euc 2, s 0 ∈ Set.Icc (7 / 8) (1 + δ₀) → |s 1| ≤ er → Φ r s ∈ O_int) := by
    obtain ⟨e1, he10, h1⟩ := hShrink_open r (-δ₀) (1 + δ₀) (Metric.ball (0 : Euc 2) R \ Z)
      (by linarith) (Metric.isOpen_ball.sdiff hZ.isClosed) (hγ_ball_Z r)
    obtain ⟨e2, he20, h2⟩ := hShrink_open r (-δ₀) (1 / 2 + δ₀) K_narᶜ
      (by linarith) hKnar_cpt.isClosed.isOpen_compl (hγ_outer_clear r)
    obtain ⟨e3, he30, h3⟩ := hShrink_open r (1 / 2 - δ₀) (7 / 8) (O_cross r)
      (by linarith) (hOcross_open r) (hγ_cross r)
    obtain ⟨e4, he40, h4⟩ := hShrink_open r (7 / 8) (1 + δ₀) O_int
      (by linarith) hOint_open (hγ_tail_int r)
    let er := min (min (ε₁ / 2) (1 / 64)) (min e1 (min e2 (min e3 e4)))
    have her0 : 0 < er := lt_min (lt_min (half_pos hε₁0) (by norm_num)) (lt_min he10 (lt_min he20 (lt_min he30 he40)))
    refine ⟨er, her0, min_le_left _ _,
      fun s hs0 hs1 => h1 s hs0 (hs1.trans ((min_le_right _ _).trans (min_le_left _ _))),
      fun s hs0 hs1 => h2 s hs0 (hs1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      fun s hs0 hs1 => h3 s hs0 (hs1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
      fun s hs0 hs1 => h4 s hs0 (hs1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))⟩
  choose er her0 her_le her_bZ her_out her_cr her_int using hε_per
  let ε : ℝ := min δ₀ (Finset.univ.inf' hne_n er)
  have hε0 : 0 < ε := lt_min hδ₀_pos ((Finset.lt_inf'_iff hne_n).mpr fun r _ => her0 r)
  have hε_δ0 : ε ≤ δ₀ := min_le_left _ _
  have hε_er (r : Fin n) : ε ≤ er r := (min_le_right _ _).trans (Finset.inf'_le er (Finset.mem_univ r))
  have hε_ε1 : ε ≤ ε₁ / 2 := (hε_er ⟨0, Nat.pos_of_ne_zero hn0⟩).trans ((her_le _).trans (min_le_left _ _))
  have hε_64 : ε ≤ 1 / 64 := (hε_er ⟨0, Nat.pos_of_ne_zero hn0⟩).trans ((her_le _).trans (min_le_right _ _))
  -- Final assembly of all conclusions!
  refine ⟨σ, Φ, ε, δ_x, y_out, xCol, hε0, by linarith, hδx0, hδx_lt, hyout0, hyout_le_nar,
    fun r => ⟨hxCol_pos r, hxCol_lt50 r⟩, hδx_sep, h2yout_lt, hΦ_cd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r s hs0 hs1
    exact hΦ_bij1 r s ⟨by linarith [hs0.1], by linarith [hs0.2]⟩ (by linarith)
  · intro r
    refine (hΦ_inj1 r).mono fun s hs => ?_
    exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩, by linarith [hs.2]⟩
  · intro r
    constructor
    · change γ r 0 + (0 : ℝ) • _ = aPt r
      rw [zero_smul, add_zero]
      dsimp only [γ]; rw [hκ0 r, hγfull_eq_γ0 r (htfirst_pos r).le]; exact (hΦ0_end r).1
    · change γ r 1 + (0 : ℝ) • _ = s24cDqRot D_q (WithLp.toLp 2 ![0, yEnd (σ r)])
      rw [zero_smul, add_zero]
      dsimp only [γ]; rw [hκ1 r, hγfull_eq_inner r (htf_end r).le (by linarith [hδext0 r])]
      have htr_le : t_r2 r ≤ t_end r :=
        (htyA_gt r).le.trans ((hknots_ord r).1.le.trans ((hknots_ord r).2.1.le.trans
          ((hknots_ord r).2.2.1.le.trans ((hknots_ord r).2.2.2.1.le.trans
            ((hknots_ord r).2.2.2.2.1.le.trans ((hknots_ord r).2.2.2.2.2.1.le.trans (hknots_ord r).2.2.2.2.2.2.le))))))
      rw [hpinner_eq_inner_of_ge_r2 r htr_le]
      have hyl_e : y_lin r (t_end r) = yEnd (σ r) + xCol r :=
        (hylin_tofy r (y := yEnd (σ r) + xCol r) (by linarith [hylin_tr2 r, hyAB, hyB_neg, hy_pos (σ r), hxCol_pos r])).2
      rw [hyl_e, s24c_innerPlanarCurve_eq_lTurn hdturn0 hyAB (by linarith [hyB_neg, hr0_pos, hy_pos (σ r), hxCol_pos r]),
        s24c_lTurnCurve_of_ge hdturn0 (by linarith [hdturn_x_le r, s24c_capConst_bounds.1, hdturn0])]
      congr 1; ext i; fin_cases i <;> simp
  · intro r s hs0 hs1
    exact her_bZ r s ⟨by linarith [hs0.1], by linarith [hs0.2]⟩ (hs1.trans (hε_er r))
  · intro r₁ r₂ hne
    refine (hΦ_pw1 hne).mono (Set.image_mono fun s hs => ?_) (Set.image_mono fun s hs => ?_)
    · exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩, by linarith [hs.2]⟩
    · exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩, by linarith [hs.2]⟩
  · intro r s hs0 hs1
    exact her_out r s ⟨by linarith [hs0.1], by linarith [hs0.2]⟩ (hs1.trans (hε_er r))
  · intro r s hs0 hs1
    have hcr := her_cr r s ⟨by linarith [hs0.1], hs0.2⟩ (hs1.trans (hε_er r))
    exact ⟨hcr.1, hcr.2.1, hcr.2.2⟩
  · intro r s hs0 hs1
    exact her_int r s ⟨hs0.1, by linarith [hs0.2]⟩ (hs1.trans (hε_er r))
  · intro r y hy
    let ty := t_of_y r y
    have hty_gt0 : 0 < ty := by
      have h1 : t_of_y r (-(2 * y_out)) ≤ ty := by
        dsimp only [ty, t_of_y]
        have := div_le_div_of_nonneg_right (show -(2 * y_out) - y_lin r (t_r2 r) ≤ y - y_lin r (t_r2 r) by linarith [hy.1]) (hvr_pos r).le
        linarith
      have h2 : 0 < t_of_y r (-(2 * y_out)) :=
        (htfirst_pos r).trans ((htr2_gt r).trans' (by linarith [hδr0 r]) |>.trans (htyA_gt r) |>.trans
          (hknots_ord r).1 |>.trans (hknots_ord r).2.1)
      exact h2.trans_le h1
    have hty_lt_end : ty < t_end r := by
      have h1 : ty ≤ t_of_y r y_out := by
        dsimp only [ty, t_of_y]
        have := div_le_div_of_nonneg_right (show y - y_lin r (t_r2 r) ≤ y_out - y_lin r (t_r2 r) by linarith [hy.2]) (hvr_pos r).le
        linarith
      exact h1.trans_lt (hknots_ord r).2.2.2.2.2.2
    have hmem_img : ty ∈ κ r '' Set.Ioo (0 : ℝ) 1 := by
      have hIVT := intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1) (hκ_cd r).continuous.continuousOn
      exact hIVT ⟨by rwa [hκ0 r], by rwa [hκ1 r]⟩
    rcases hmem_img with ⟨s₀, hs₀, hκ_eq⟩
    refine ⟨s₀, hs₀, ?_⟩
    change γ r s₀ + (0 : ℝ) • _ = _
    rw [zero_smul, add_zero]
    dsimp only [γ]; rw [hκ_eq]
    have htr_le : t_r2 r ≤ ty := by
      have h1 : t_of_y r (-(2 * y_out)) ≤ ty := by
        dsimp only [ty, t_of_y]
        linarith [div_le_div_of_nonneg_right (show -(2 * y_out) - y_lin r (t_r2 r) ≤ y - y_lin r (t_r2 r) by linarith [hy.1]) (hvr_pos r).le]
      exact ((htyA_gt r).le.trans ((hknots_ord r).1.le.trans (hknots_ord r).2.1.le)).trans h1
    have htf_le : t_first r ≤ ty := ((htr2_gt r).le.trans' (by linarith [hδr0 r])).trans htr_le
    rw [hγfull_eq_inner r htf_le (by linarith [hδext0 r]), hpinner_eq_inner_of_ge_r2 r htr_le]
    have hy_lo_gt_B : y_B < -(2 * y_out) := by
      have h1' : y_out ≤ 1 / 256 := min_le_left _ _
      have h2' : 20 * cliffR0 > 2 / 5 := by
        have hsq : (20 * cliffR0) ^ 2 = 25 / 128 := by rw [mul_pow, cliffR0_sq]; norm_num
        nlinarith [cliffR0_pos]
      linarith [hyB_neg]
    have hyl_y : y_lin r ty = y :=
      (hylin_tofy r (y := y) (by linarith [hylin_tr2 r, hyAB, hy.1])).2
    have hBy_lt : y_B < yEnd (σ r) - d_turn * s24cCapConst := by linarith [hyB_neg, hdturn_y r, hyout0, hr0_pos]
    rw [hyl_y, s24c_innerPlanarCurve_eq_graph hdturn0 hyAB hBy_lt (by linarith [hdturn_y r, hy.2]),
      s24c_rayToVertX_of_ge hyAB (by linarith [hy.1])]

end MainAssembly06C6B

#print axioms s24c_06c6b_exists_mono_2d_guide_strips

end Poincare4DModern.Core
