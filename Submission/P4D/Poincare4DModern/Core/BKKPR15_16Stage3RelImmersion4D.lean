import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CollarChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 15–16 — Stage 3 Boundary-Twist Collar Maps & Relative Generic 4D Immersions

Provides the two core analytic engines powering BOTH Stage 3 (BKKPR Lemma 15.3 clean geometric
duals) and Stage 4 (BKKPR Proposition 16.1 framed Whitney discs with outer collars):

1. **Part 1 — Boundary-Twist Collar Maps (`topBoxToParab`, `bdyTwistCollarMap`, `multiBdyTwist4D`)**:
   - `bdyTwistCollarMap sgn ρ (x, y, v₀, v₁)` composes `bdyTwistFramed4D sgn ρ` with the
     normal-frame rotation `rot2Euc (bdyTwistAngle sgn x)` so that:
     - On `{-(1/8) < y ≤ 1/4}`, it equals the EXACT ambient rotation `rot23 (bdyTwistAngle sgn x)`
       applied to `(x, ρ v₀, y, ρ v₁)`, fixing the `G`-sheet `{y = 0, v₁ = 0}` pointwise identically!
     - On `{1/4 ≤ |x|}`, it equals `(x, ρ v₀, y, ρ v₁)` identically!
     - On `{34 < y}`, it equals the untwisted core `(x, 0, y, 0)` with normal frame rotated by
       `-bdyTwistAngle sgn x` (exact `Δω = -sgn` framing twist)!
     - For `y > 0`, its core meets `{X 2 = 0, X 3 = 0}` in the UNIQUE transverse point `(0, 1)`.
   - `multiBdyTwist4D k lam_box` places `k.natAbs` disjoint scaled copies side-by-side in
     `(-1/4, 1/4) × [0, 35 * lam_box]`, realizing any integer framing twist `k : ℤ`!

2. **Part 2 — Relative Generic 4D Immersion & Transversality (`exists_rel_generic_immersion_2_4`)**:
   - Given `0 < r₁ < r₂ < 1`, a smooth map `f₀ : Euc 2 → M` on `V ⊇ closedBall 0 1` that is already
     a smooth embedding on `{r₁ ≤ ‖u‖ ≤ 1}`, finitely many smooth surfaces `surf j`, finitely many
     points `P_pts`, and finitely many compact smooth curves `curve c`, perturbs `f₀` STRICTLY inside
     `Metric.ball 0 r₂` (fixing `{r₂ ≤ ‖u‖}` identically!) to a `C^∞` self-transverse immersion `g`
     on `closedBall 0 1` with finite self-double points strictly in `OpenD2`, transverse to every
     `surf j` on `closedBall 0 r₁`, and avoiding `P_pts` and every `curve c` on `closedBall 0 r₁`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology unitInterval Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Part 1 — Boundary-Twist Collar Maps (`topBoxToParab`, `bdyTwistCollarMap`, `multiBdyTwist4D`) -/

section BdyTwistCollarMaps

/-- Local orientation-preserving coordinate chart mapping the top-arc box `(x, t, y, w)` to
`parabLens4D` coordinates `(t, x, 1 - x^2 - y, w)`:
- `{y = 0, w = 0}` maps to `parabSheetG (t, x) = (t, x, 1 - x^2, 0)`,
- `{t = 0, w = 0, y ≥ 0}` maps into the Whitney lens `parabLens4D`! -/
def topBoxToParab (X : Euc4) : Euc4 :=
  WithLp.toLp 2 ![X 1, X 0, 1 - X 0 ^ 2 - X 2, X 3]

/-- Exact polynomial inverse of `topBoxToParab`. -/
def parabToTopBox (p : Euc4) : Euc4 :=
  WithLp.toLp 2 ![p 1, p 0, 1 - p 1 ^ 2 - p 2, p 3]

lemma parabToTopBox_topBoxToParab (X : Euc4) : parabToTopBox (topBoxToParab X) = X := by
  ext i; fin_cases i <;> simp [parabToTopBox, topBoxToParab]

lemma topBoxToParab_parabToTopBox (p : Euc4) : topBoxToParab (parabToTopBox p) = p := by
  ext i; fin_cases i <;> simp [parabToTopBox, topBoxToParab]

lemma topBoxToParab_contDiff : ContDiff ℝ ∞ topBoxToParab := by
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
    fin_cases k <;> [exact hz 1; exact hz 0; exact (contDiff_const.sub ((hz 0).pow 2)).sub (hz 2); exact hz 3])

lemma parabToTopBox_contDiff : ContDiff ℝ ∞ parabToTopBox := by
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
    fin_cases k <;> [exact hz 1; exact hz 0; exact (contDiff_const.sub ((hz 1).pow 2)).sub (hz 2); exact hz 3])

lemma topBoxToParab_parabSheetG (x t : ℝ) :
    topBoxToParab (WithLp.toLp 2 ![x, t, (0 : ℝ), 0]) = parabSheetG (WithLp.toLp 2 ![t, x]) := by
  ext i; fin_cases i <;> simp [topBoxToParab, parabSheetG]

lemma topBoxToParab_bijective_fderiv (X : Euc4) :
    Function.Bijective (fderiv ℝ topBoxToParab X) := by
  have hd1 := topBoxToParab_contDiff.differentiable (by simp) X
  have hd2 := parabToTopBox_contDiff.differentiable (by simp) (topBoxToParab X)
  have hcomp : (fderiv ℝ parabToTopBox (topBoxToParab X)).comp (fderiv ℝ topBoxToParab X) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have h := (hd2.hasFDerivAt.comp X hd1.hasFDerivAt).fderiv
    have hid : parabToTopBox ∘ topBoxToParab = id := funext parabToTopBox_topBoxToParab
    rw [hid] at h; simpa using h.symm
  have hinj : Function.Injective (fderiv ℝ topBoxToParab X) := fun u v huv => by
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hcomp
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, huv, h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Ambient rotation of the `(X 2, X 3)` normal plane of `G` by angle `θ(X 0)`:
fixes `G = {X 2 = 0, X 3 = 0}` pointwise and fixes `{θ(X 0) ∈ 2πℤ}` pointwise! -/
def rot23By (θ : ℝ → ℝ) (X : Euc4) : Euc4 :=
  WithLp.toLp 2 ![X 0, X 1,
    Real.cos (θ (X 0)) * X 2 - Real.sin (θ (X 0)) * X 3,
    Real.sin (θ (X 0)) * X 2 + Real.cos (θ (X 0)) * X 3]

lemma rot23By_contDiff {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (rot23By θ) := by
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hc : ContDiff ℝ ∞ (fun z : Euc4 => Real.cos (θ (z 0))) := Real.contDiff_cos.comp (hθ.comp (hz 0))
  have hs : ContDiff ℝ ∞ (fun z : Euc4 => Real.sin (θ (z 0))) := Real.contDiff_sin.comp (hθ.comp (hz 0))
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
    fin_cases k
    · exact hz 0
    · exact hz 1
    · exact (hc.mul (hz 2)).sub (hs.mul (hz 3))
    · exact (hs.mul (hz 2)).add (hc.mul (hz 3)))

lemma rot23By_inv (θ : ℝ → ℝ) (X : Euc4) : rot23By (fun s => -θ s) (rot23By θ X) = X := by
  ext i; fin_cases i
  · rfl
  · rfl
  · change Real.cos (-θ (X 0)) * (Real.cos (θ (X 0)) * X 2 - Real.sin (θ (X 0)) * X 3) -
        Real.sin (-θ (X 0)) * (Real.sin (θ (X 0)) * X 2 + Real.cos (θ (X 0)) * X 3) = X 2
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination (X 2) * Real.cos_sq_add_sin_sq (θ (X 0))
  · change Real.sin (-θ (X 0)) * (Real.cos (θ (X 0)) * X 2 - Real.sin (θ (X 0)) * X 3) +
        Real.cos (-θ (X 0)) * (Real.sin (θ (X 0)) * X 2 + Real.cos (θ (X 0)) * X 3) = X 3
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination (X 3) * Real.cos_sq_add_sin_sq (θ (X 0))

lemma rot23By_bijective_fderiv {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (X : Euc4) :
    Function.Bijective (fderiv ℝ (rot23By θ) X) := by
  have hd1 := (rot23By_contDiff hθ).differentiable (by simp) X
  have hd2 := (rot23By_contDiff hθ.neg).differentiable (by simp) (rot23By θ X)
  have hcomp : (fderiv ℝ (rot23By (fun s => -θ s)) (rot23By θ X)).comp (fderiv ℝ (rot23By θ) X) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have h := (hd2.hasFDerivAt.comp X hd1.hasFDerivAt).fderiv
    have hid : rot23By (fun s => -θ s) ∘ rot23By θ = id := funext (rot23By_inv θ)
    rw [hid] at h; simpa using h.symm
  have hinj : Function.Injective (fderiv ℝ (rot23By θ) X) := fun u v huv => by
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hcomp
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, huv, h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma rot23By_fixes_G (θ : ℝ → ℝ) (x t : ℝ) :
    rot23By θ (WithLp.toLp 2 ![x, t, (0 : ℝ), 0]) = WithLp.toLp 2 ![x, t, (0 : ℝ), 0] := by
  ext i; fin_cases i <;> simp [rot23By]

/-- Pre-twist normal rotation `(x, y, v₀, v₁) ↦ (x, y, cos θ(x) v₀ + sin θ(x) v₁, -sin θ(x) v₀ + cos θ(x) v₁)`. -/
def bdyTwistPreRot (sgn : ℝ) (z : Euc4) : Euc4 :=
  let θ := bdyTwistAngle sgn (z 0)
  WithLp.toLp 2 ![z 0, z 1,
    Real.cos θ * z 2 + Real.sin θ * z 3,
    -Real.sin θ * z 2 + Real.cos θ * z 3]

lemma bdyTwistPreRot_contDiff (sgn : ℝ) : ContDiff ℝ ∞ (bdyTwistPreRot sgn) := by
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hc : ContDiff ℝ ∞ (fun z : Euc4 => Real.cos (bdyTwistAngle sgn (z 0))) :=
    Real.contDiff_cos.comp ((bdyTwistAngle_contDiff sgn).comp (hz 0))
  have hs : ContDiff ℝ ∞ (fun z : Euc4 => Real.sin (bdyTwistAngle sgn (z 0))) :=
    Real.contDiff_sin.comp ((bdyTwistAngle_contDiff sgn).comp (hz 0))
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
    fin_cases k
    · exact hz 0
    · exact hz 1
    · exact (hc.mul (hz 2)).add (hs.mul (hz 3))
    · exact (hs.neg.mul (hz 2)).add (hc.mul (hz 3)))

lemma bdyTwistPreRot_inv (sgn : ℝ) (z : Euc4) :
    bdyTwistPreRot (-sgn) (bdyTwistPreRot sgn z) = z := by
  have hang : bdyTwistAngle (-sgn) (z 0) = -bdyTwistAngle sgn (z 0) := by
    simp [bdyTwistAngle]
  ext i; fin_cases i
  · rfl
  · rfl
  · change Real.cos (bdyTwistAngle (-sgn) (z 0)) * (Real.cos (bdyTwistAngle sgn (z 0)) * z 2 +
        Real.sin (bdyTwistAngle sgn (z 0)) * z 3) +
      Real.sin (bdyTwistAngle (-sgn) (z 0)) * (-Real.sin (bdyTwistAngle sgn (z 0)) * z 2 +
        Real.cos (bdyTwistAngle sgn (z 0)) * z 3) = z 2
    rw [hang, Real.cos_neg, Real.sin_neg]
    linear_combination (z 2) * Real.cos_sq_add_sin_sq (bdyTwistAngle sgn (z 0))
  · change -Real.sin (bdyTwistAngle (-sgn) (z 0)) * (Real.cos (bdyTwistAngle sgn (z 0)) * z 2 +
        Real.sin (bdyTwistAngle sgn (z 0)) * z 3) +
      Real.cos (bdyTwistAngle (-sgn) (z 0)) * (-Real.sin (bdyTwistAngle sgn (z 0)) * z 2 +
        Real.cos (bdyTwistAngle sgn (z 0)) * z 3) = z 3
    rw [hang, Real.cos_neg, Real.sin_neg]
    linear_combination (z 3) * Real.cos_sq_add_sin_sq (bdyTwistAngle sgn (z 0))

lemma bdyTwistPreRot_bijective_fderiv (sgn : ℝ) (z : Euc4) :
    Function.Bijective (fderiv ℝ (bdyTwistPreRot sgn) z) := by
  have hd1 := (bdyTwistPreRot_contDiff sgn).differentiable (by simp) z
  have hd2 := (bdyTwistPreRot_contDiff (-sgn)).differentiable (by simp) (bdyTwistPreRot sgn z)
  have hcomp : (fderiv ℝ (bdyTwistPreRot (-sgn)) (bdyTwistPreRot sgn z)).comp
      (fderiv ℝ (bdyTwistPreRot sgn) z) = ContinuousLinearMap.id ℝ Euc4 := by
    have h := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv
    have hid : bdyTwistPreRot (-sgn) ∘ bdyTwistPreRot sgn = id := funext (bdyTwistPreRot_inv sgn)
    rw [hid] at h; simpa using h.symm
  have hinj : Function.Injective (fderiv ℝ (bdyTwistPreRot sgn) z) := fun u v huv => by
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hcomp
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, huv, h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Exact Boundary-Twist Collar Map (`bdyTwistCollarMap sgn ρ`)**:
On `y ∈ (-1/8, 1/4]`, equals `rot23By (bdyTwistAngle sgn) (x, ρ v₀, y, ρ v₁)` identically!
On `|x| ≥ 1/4`, equals `(x, ρ v₀, y, ρ v₁)` identically!
On `y > 34`, equals `(x, ρ (cos θ v₀ + sin θ v₁), y, ρ (-sin θ v₀ + cos θ v₁))` (exact `-sgn` twist)! -/
def bdyTwistCollarMap (sgn ρ : ℝ) (z : Euc4) : Euc4 :=
  bdyTwistFramed4D sgn ρ (bdyTwistPreRot sgn z)

lemma bdyTwistCollarMap_contDiffOn (sgn ρ : ℝ) :
    ContDiffOn ℝ ∞ (bdyTwistCollarMap sgn ρ) {z : Euc4 | -(1 / 8 : ℝ) < z 1} :=
  (bdyTwistFramed4D_contDiffOn sgn ρ).comp (bdyTwistPreRot_contDiff sgn).contDiffOn fun _ hz => hz

lemma bdyTwistCollarMap_outside_x {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (ρ : ℝ) {z : Euc4}
    (hx : (1 / 4 : ℝ) ≤ |z 0|) :
    bdyTwistCollarMap sgn ρ z = WithLp.toLp 2 ![z 0, ρ * z 2, z 1, ρ * z 3] := by
  have hc := cos_bdyTwistAngle_eq_one_outside hsgn hx
  have hs := sin_bdyTwistAngle_eq_zero_outside hsgn hx
  have hpre : bdyTwistPreRot sgn z = z := by
    ext i; fin_cases i <;> simp [bdyTwistPreRot, hc, hs]
  rw [bdyTwistCollarMap, hpre]
  exact bdyTwistFramed4D_outside hsgn ρ (Or.inl hx)

lemma bdyTwistCollarMap_high_y {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (ρ : ℝ) {z : Euc4}
    (hy : 34 < z 1) :
    bdyTwistCollarMap sgn ρ z =
      WithLp.toLp 2 ![z 0,
        ρ * (Real.cos (bdyTwistAngle sgn (z 0)) * z 2 + Real.sin (bdyTwistAngle sgn (z 0)) * z 3),
        z 1,
        ρ * (-Real.sin (bdyTwistAngle sgn (z 0)) * z 2 + Real.cos (bdyTwistAngle sgn (z 0)) * z 3)] := by
  rw [bdyTwistCollarMap, bdyTwistFramed4D_outside hsgn ρ (Or.inr (show 34 < (bdyTwistPreRot sgn z) 1 from hy))]
  ext i; fin_cases i <;> simp [bdyTwistPreRot]

lemma bdyTwistCollarMap_low_y (sgn ρ : ℝ) {z : Euc4} (hy : z 1 ≤ 1 / 4) :
    bdyTwistCollarMap sgn ρ z =
      rot23By (bdyTwistAngle sgn) (WithLp.toLp 2 ![z 0, ρ * z 2, z 1, ρ * z 3]) := by
  set x := z 0; set y := z 1; set v₀ := z 2; set v₁ := z 3
  set θ := bdyTwistAngle sgn x
  have hb0 : bdyTwistB y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hh0 : bdyTwistH y = 0 := by
    unfold bdyTwistH
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : (y - 1 / 4) / (3 / 2) ≤ 0), zero_mul]
  have hP : bdyTwistP sgn x y = WithLp.toLp 2 ![(0 : ℝ), y * Real.cos θ, y * Real.sin θ] := by
    ext i; fin_cases i <;> simp [bdyTwistP, hb0, hh0, θ]
  have hdb0 : deriv Real.smoothTransition (y - 1 / 2) = 0 := by
    have hev : Real.smoothTransition =ᶠ[𝓝 (y - 1 / 2)] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (by linarith : y - 1 / 2 < 0)] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [hev.deriv_eq, deriv_const]
  have hst0 : Real.smoothTransition ((y - 1 / 4) / (3 / 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hdst0 : deriv Real.smoothTransition ((y - 1 / 4) / (3 / 2)) = 0 := by
    have hlt_or : y < 1 / 4 ∨ y = 1 / 4 := lt_or_eq_of_le hy
    rcases hlt_or with hlt | hy_eq
    · have hev : Real.smoothTransition =ᶠ[𝓝 ((y - 1 / 4) / (3 / 2))] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (by linarith : (y - 1 / 4) / (3 / 2) < 0)] with s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      rw [hev.deriv_eq, deriv_const]
    · have h0 : (y - 1 / 4) / (3 / 2) = 0 := by rw [hy_eq]; norm_num
      rw [h0]
      have hd_left : HasDerivWithinAt Real.smoothTransition 0 (Set.Iic (0 : ℝ)) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
          (fun s hs => Real.smoothTransition.zero_of_nonpos hs)
          (Real.smoothTransition.zero_of_nonpos le_rfl)
      have hda : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition 0) 0 :=
        ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero (0 : ℝ)).hasDerivAt
      exact ((hda.hasDerivWithinAt (s := Set.Iic (0 : ℝ))).derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
        (hd_left.derivWithin (uniqueDiffWithinAt_Iic 0))
  have hV : bdyTwistVel sgn x y = WithLp.toLp 2 ![(0 : ℝ), Real.cos θ, Real.sin θ] := by
    ext i; fin_cases i
    · change (_ * (1 - Real.cos θ)) = 0; rw [hst0, hdst0]; ring
    · change (bdyTwistB y + (1 - bdyTwistB y) * Real.cos θ) +
        y * (deriv Real.smoothTransition (y - 1 / 2) * (1 - Real.cos θ)) = Real.cos θ
      rw [hb0, hdb0]; ring
    · change ((1 - bdyTwistB y) - y * deriv Real.smoothTransition (y - 1 / 2)) * Real.sin θ = Real.sin θ
      rw [hb0, hdb0]; ring
  have hV_norm : ‖bdyTwistVel sgn x y‖ = 1 := by
    have hsq : ‖bdyTwistVel sgn x y‖ ^ 2 = 1 := by
      rw [hV, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.cos_sq_add_sin_sq]
    nlinarith only [hsq, norm_nonneg (bdyTwistVel sgn x y)]
  have hU : ‖bdyTwistVel sgn x y‖⁻¹ • bdyTwistVel sgn x y =
      WithLp.toLp 2 ![(0 : ℝ), Real.cos θ, Real.sin θ] := by
    rw [hV_norm, inv_one, one_smul, hV]
  obtain ⟨hf1, hf2⟩ := hemiFrame_on_equator θ
  have hcs := Real.cos_sq_add_sin_sq θ
  unfold bdyTwistCollarMap bdyTwistFramed4D
  have hp0 : (bdyTwistPreRot sgn z) 0 = x := rfl
  have hp1 : (bdyTwistPreRot sgn z) 1 = y := rfl
  have hp2 : (bdyTwistPreRot sgn z) 2 = Real.cos θ * v₀ + Real.sin θ * v₁ := rfl
  have hp3 : (bdyTwistPreRot sgn z) 3 = -Real.sin θ * v₀ + Real.cos θ * v₁ := rfl
  dsimp only
  rw [hp0, hp1, hp2, hp3, hP, hU, hf1, hf2]
  ext i; fin_cases i
  · rfl
  · change (0 : ℝ) + ρ * ((Real.cos θ * v₀ + Real.sin θ * v₁) * (Real.cos θ * 1 + Real.sin θ * 0) +
        (-Real.sin θ * v₀ + Real.cos θ * v₁) * (-Real.sin θ * 1 + Real.cos θ * 0)) = ρ * v₀
    linear_combination ρ * v₀ * hcs
  · change y * Real.cos θ + ρ * ((Real.cos θ * v₀ + Real.sin θ * v₁) * (Real.cos θ * 0 + Real.sin θ * (-Real.sin θ)) +
        (-Real.sin θ * v₀ + Real.cos θ * v₁) * (-Real.sin θ * 0 + Real.cos θ * (-Real.sin θ))) =
        Real.cos θ * y - Real.sin θ * (ρ * v₁)
    linear_combination -(ρ * v₁ * Real.sin θ) * hcs
  · change y * Real.sin θ + ρ * ((Real.cos θ * v₀ + Real.sin θ * v₁) * (Real.cos θ * 0 + Real.sin θ * Real.cos θ) +
        (-Real.sin θ * v₀ + Real.cos θ * v₁) * (-Real.sin θ * 0 + Real.cos θ * Real.cos θ)) =
        Real.sin θ * y + Real.cos θ * (ρ * v₁)
    linear_combination (ρ * v₁ * Real.cos θ) * hcs

lemma bdyTwistCollarMap_bijective_fderiv_core (sgn : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (x y : ℝ) (hy : -(1 / 8 : ℝ) < y) :
    Function.Bijective (fderiv ℝ (bdyTwistCollarMap sgn ρ) (WithLp.toLp 2 ![x, y, (0 : ℝ), 0])) := by
  let z₀ : Euc4 := WithLp.toLp 2 ![x, y, (0 : ℝ), 0]
  have hpre0 : bdyTwistPreRot sgn z₀ = z₀ := by ext i; fin_cases i <;> simp [bdyTwistPreRot, z₀]
  have hS_open : IsOpen {z : Euc4 | -(1 / 8 : ℝ) < z 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
  have hd1 := (bdyTwistPreRot_contDiff sgn).differentiable (by simp) z₀
  have hd2 := ((bdyTwistFramed4D_contDiffOn sgn ρ).contDiffAt (hS_open.mem_nhds
    (show -(1 / 8 : ℝ) < (bdyTwistPreRot sgn z₀) 1 from hy))).differentiableAt (by simp)
  have hchain : fderiv ℝ (bdyTwistCollarMap sgn ρ) z₀ =
      (fderiv ℝ (bdyTwistFramed4D sgn ρ) (bdyTwistPreRot sgn z₀)).comp (fderiv ℝ (bdyTwistPreRot sgn) z₀) :=
    (hd2.hasFDerivAt.comp z₀ hd1.hasFDerivAt).fderiv
  rw [hchain, hpre0]
  exact (bdyTwistFramed4D_bijective_fderiv_core sgn hρ x y hy).comp (bdyTwistPreRot_bijective_fderiv sgn z₀)

/-- Core `(x, y, 0, 0)` with `y > 0` of `bdyTwistCollarMap` meets `G = {X 2 = 0, X 3 = 0}` at the
UNIQUE point `(x, y) = (0, 1)`! -/
lemma bdyTwistCollarMap_core_meet_G_iff {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (ρ x y : ℝ) (hy : 0 < y) :
    (bdyTwistCollarMap sgn ρ (WithLp.toLp 2 ![x, y, (0 : ℝ), 0]) 2 = 0 ∧
     bdyTwistCollarMap sgn ρ (WithLp.toLp 2 ![x, y, (0 : ℝ), 0]) 3 = 0) ↔ x = 0 ∧ y = 1 := by
  have hcore : bdyTwistCollarMap sgn ρ (WithLp.toLp 2 ![x, y, (0 : ℝ), 0]) =
      WithLp.toLp 2 ![x, bdyTwistP sgn x y 0, bdyTwistP sgn x y 1, bdyTwistP sgn x y 2] := by
    have hpre : bdyTwistPreRot sgn (WithLp.toLp 2 ![x, y, (0 : ℝ), 0]) = WithLp.toLp 2 ![x, y, (0 : ℝ), 0] := by
      ext i; fin_cases i <;> simp [bdyTwistPreRot]
    rw [bdyTwistCollarMap, hpre]
    ext i; fin_cases i <;> simp [bdyTwistFramed4D]
  rw [hcore]
  simp only [WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, bdyTwistP, Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : bdyTwistB y + (1 - bdyTwistB y) * Real.cos (bdyTwistAngle sgn x) = 0 :=
      (mul_eq_zero.mp h1).resolve_left hy.ne'
    have h2' : (1 - bdyTwistB y) * Real.sin (bdyTwistAngle sgn x) = 0 := by
      rw [mul_assoc] at h2; exact (mul_eq_zero.mp h2).resolve_left hy.ne'
    have h1mb_ne : 1 - bdyTwistB y ≠ 0 := by
      intro h0
      have hb1 : bdyTwistB y = 1 := by linarith
      rw [hb1] at h1'; norm_num at h1'
    have hsin0 : Real.sin (bdyTwistAngle sgn x) = 0 := (mul_eq_zero.mp h2').resolve_left h1mb_ne
    have hcos_sq : Real.cos (bdyTwistAngle sgn x) ^ 2 = 1 := by
      nlinarith [Real.cos_sq_add_sin_sq (bdyTwistAngle sgn x), hsin0]
    have hcos_neg1 : Real.cos (bdyTwistAngle sgn x) = -1 := by
      rcases sq_eq_one_iff.mp hcos_sq with hpos | hneg
      · rw [hpos, mul_one] at h1'; linarith
      · exact hneg
    have hb_half : bdyTwistB y = 1 / 2 := by rw [hcos_neg1] at h1'; linarith
    have hy1 : y = 1 := by
      have := smoothTransition_eq_half_iff.mp hb_half; linarith
    have hθ_pi : Real.smoothTransition (2 * x + 1 / 2) = 1 / 2 := by
      have hst0 := Real.smoothTransition.nonneg (2 * x + 1 / 2)
      have hst1 := Real.smoothTransition.le_one (2 * x + 1 / 2)
      set t := Real.smoothTransition (2 * x + 1 / 2)
      have hcos_eq : Real.cos (2 * Real.pi * t) = -1 := by
        rcases hsgn with rfl | rfl
        · simpa [bdyTwistAngle, t, mul_assoc, mul_comm, mul_left_comm] using hcos_neg1
        · have hneg : bdyTwistAngle (-1) x = -(2 * Real.pi * t) := by unfold bdyTwistAngle; ring
          rw [hneg, Real.cos_neg] at hcos_neg1; exact hcos_neg1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases eq_or_lt_of_le hst0 with h0 | hpos
        · rw [← h0, mul_zero, Real.cos_zero] at hcos_eq; norm_num at hcos_eq
        · have hIoo : 2 * Real.pi * t ∈ Set.Ioo 0 Real.pi :=
            ⟨by positivity, by nlinarith [Real.pi_pos]⟩
          have hsinp := Real.sin_pos_of_pos_of_lt_pi hIoo.1 hIoo.2
          have hsin0' : Real.sin (2 * Real.pi * t) = 0 := by
            nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * t), hcos_eq]
          linarith
      · rcases eq_or_lt_of_le hst1 with h1 | hlt1
        · rw [h1, mul_one, Real.cos_two_pi] at hcos_eq; norm_num at hcos_eq
        · have hIoo : 2 * Real.pi - 2 * Real.pi * t ∈ Set.Ioo 0 Real.pi :=
            ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          have hsinp := Real.sin_pos_of_pos_of_lt_pi hIoo.1 hIoo.2
          have hsin_eq : Real.sin (2 * Real.pi - 2 * Real.pi * t) = -Real.sin (2 * Real.pi * t) := by
            rw [Real.sin_two_pi_sub]
          have hsin0' : Real.sin (2 * Real.pi * t) = 0 := by
            nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * t), hcos_eq]
          linarith
    have hx0 : x = 0 := by
      have := smoothTransition_eq_half_iff.mp hθ_pi; linarith
    exact ⟨hx0, hy1⟩
  · rintro ⟨rfl, rfl⟩
    have hb_half : bdyTwistB 1 = 1 / 2 := by
      unfold bdyTwistB; norm_num [smoothTransition_half]
    have hθ_pi : bdyTwistAngle sgn 0 = sgn * Real.pi := by
      unfold bdyTwistAngle; norm_num [smoothTransition_half]; ring
    rw [hb_half, hθ_pi]
    rcases hsgn with rfl | rfl <;> simp [Real.cos_pi, Real.sin_pi] <;> ring

/-- Multi-twist angle function `multiBdyTwistAngle k x` (`k : ℤ`) placing `|k|` disjoint unit-width
boundary-twist ramps inside `(-1/4, 1/4)`, starting at `0` for `x ≤ -1/4` and ending at `2π * k`
for `1/4 ≤ x`! -/
def multiBdyTwistAngle (k : ℤ) (x : ℝ) : ℝ :=
  let n : ℕ := k.natAbs
  let sgn : ℝ := if 0 ≤ k then 1 else -1
  ∑ r : Fin n, bdyTwistAngle sgn ((2 * (n : ℝ)) * (x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (n : ℝ)))))

lemma multiBdyTwistAngle_contDiff (k : ℤ) : ContDiff ℝ ∞ (multiBdyTwistAngle k) := by
  unfold multiBdyTwistAngle
  refine ContDiff.sum fun r _ => (bdyTwistAngle_contDiff _).comp ?_
  exact contDiff_const.mul (contDiff_id.sub contDiff_const)

lemma multiBdyTwistAngle_zero_left (k : ℤ) {x : ℝ} (hx : x ≤ -(1 / 4 : ℝ)) :
    multiBdyTwistAngle k x = 0 := by
  unfold multiBdyTwistAngle
  refine Finset.sum_eq_zero fun r _ => ?_
  apply bdyTwistAngle_zero_of_le
  have hn_pos : (0 : ℝ) < (k.natAbs : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ r))
  have h1 : (2 * (k.natAbs : ℝ)) * (x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))) =
      (2 * (k.natAbs : ℝ)) * (x + 1 / 4) - ((r.1 : ℝ) + 1 / 2) := by
    field_simp [hn_pos.ne']; ring
  rw [h1]
  have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
  nlinarith only [hx, hn_pos, hr0]

lemma multiBdyTwistAngle_end_right (k : ℤ) {x : ℝ} (hx : (1 / 4 : ℝ) ≤ x) :
    multiBdyTwistAngle k x = (k : ℝ) * (2 * Real.pi) := by
  unfold multiBdyTwistAngle
  have hterm : ∀ r : Fin k.natAbs,
      bdyTwistAngle (if 0 ≤ k then 1 else -1)
        ((2 * (k.natAbs : ℝ)) * (x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))))) =
        (if 0 ≤ k then (1 : ℝ) else -1) * (2 * Real.pi) := fun r => by
    apply bdyTwistAngle_end_of_ge
    have hn_pos : (0 : ℝ) < (k.natAbs : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ r))
    have hr_le : (r.1 : ℝ) + 1 ≤ (k.natAbs : ℝ) := by exact_mod_cast r.2
    have h1 : (2 * (k.natAbs : ℝ)) * (x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))) =
        (2 * (k.natAbs : ℝ)) * (x - 1 / 4) + ((k.natAbs : ℝ) - ((r.1 : ℝ) + 1 / 2)) := by
      field_simp [hn_pos.ne']; ring
    rw [h1]
    nlinarith only [hx, hn_pos, hr_le]
  rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs with hk
  · have hnat : ((k.natAbs : ℕ) : ℝ) = (k : ℝ) := by
      simpa using congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hk)
    rw [hnat]; ring
  · have hneg : k < 0 := not_le.mp hk
    have hnat : ((k.natAbs : ℕ) : ℝ) = -(k : ℝ) := by
      simpa using congrArg (Int.cast : ℤ → ℝ) (Int.ofNat_natAbs_of_nonpos hneg.le)
    rw [hnat]; ring

/-- Scaled multi-twist collar box map `multiBdyTwist4D k lam_box (x, y, v₀, v₁)` (`k : ℤ`, `0 < lam_box`,
`lam_box ≤ 1 / (2 * (|k| + 1))`) on `{y > -(lam_box / 8)}`:
applies `|k|` disjoint copies of `bdyTwistCollarMap` scaled by `lam_box` along `(-1/4, 1/4)`, so:
- On `-(lam_box / 8) < y ≤ lam_box / 4`: equals `rot23By (multiBdyTwistAngle k) (x, v₀, y, v₁)`!
- On `|x| ≥ 1/4`: equals `(x, v₀, y, v₁)`!
- On `34 * lam_box < y`: equals `(x, cos θ_k(x) v₀ + sin θ_k(x) v₁, y, -sin θ_k(x) v₀ + cos θ_k(x) v₁)`!
- Core `(x, y, 0, 0)` for `y > 0` meets `{X 2 = 0, X 3 = 0}` in finitely many (`≤ |k|`) points all at `y = lam_box`! -/
def multiBdyTwist4D (k : ℤ) (lam_box : ℝ) (z : Euc4) : Euc4 :=
  if k = 0 then
    WithLp.toLp 2 ![z 0, z 2, z 1, z 3]
  else
    let n : ℕ := k.natAbs
    let sgn : ℝ := if 0 ≤ k then 1 else -1
    let c : Fin n → ℝ := fun r => -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (n : ℝ))
    let w_x : ℝ := 1 / (2 * (n : ℝ))
    let idx_opt : Option (Fin n) :=
      (List.finRange n).find? fun r => decide (|z 0 - c r| < w_x / 2)
    match idx_opt with
    | some r =>
      let z_loc : Euc4 := WithLp.toLp 2 ![(z 0 - c r) / w_x, z 1 / lam_box, z 2 / lam_box, z 3 / lam_box]
      let out := bdyTwistCollarMap sgn 1 z_loc
      WithLp.toLp 2 ![c r + w_x * out 0, lam_box * out 1, lam_box * out 2, lam_box * out 3]
    | none =>
      WithLp.toLp 2 ![z 0, z 2, z 1, z 3]

private lemma multiBdyTwist_slot_disjoint {n : ℕ} (hn : 0 < n) {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) (x : ℝ)
    (h1 : |x - (-(1 / 4 : ℝ) + ((r₁.1 : ℝ) + 1 / 2) / (2 * (n : ℝ)))| < 1 / (4 * (n : ℝ))) :
    1 / (4 * (n : ℝ)) < |x - (-(1 / 4 : ℝ) + ((r₂.1 : ℝ) + 1 / 2) / (2 * (n : ℝ)))| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set c₁ := -(1 / 4 : ℝ) + ((r₁.1 : ℝ) + 1 / 2) / (2 * (n : ℝ))
  set c₂ := -(1 / 4 : ℝ) + ((r₂.1 : ℝ) + 1 / 2) / (2 * (n : ℝ))
  have hge1 : (1 : ℝ) ≤ |(r₁.1 : ℝ) - (r₂.1 : ℝ)| := by
    have hne' : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with h | h
    · have : (r₁.1 : ℝ) + 1 ≤ (r₂.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : (r₂.1 : ℝ) + 1 ≤ (r₁.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  have hc_dist : 1 / (2 * (n : ℝ)) ≤ |c₁ - c₂| := by
    have hEq : c₁ - c₂ = ((r₁.1 : ℝ) - (r₂.1 : ℝ)) / (2 * (n : ℝ)) := by dsimp [c₁, c₂]; ring
    rw [hEq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    exact div_le_div_of_nonneg_right hge1 (by positivity)
  have htri : |c₁ - c₂| ≤ |x - c₁| + |x - c₂| := by
    have : c₁ - c₂ = (x - c₂) - (x - c₁) := by ring
    rw [this, add_comm]; exact abs_sub (x - c₂) (x - c₁)
  have hquarter : 1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ)) = 1 / (2 * (n : ℝ)) := by
    field_simp [hn_pos.ne']; ring
  linarith only [hc_dist, htri, h1, hquarter]

private lemma multiBdyTwist4D_slot_eq {k : ℤ} (hk : k ≠ 0) {lam_box : ℝ} (r : Fin k.natAbs) {z : Euc4}
    (hr : |z 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| < 1 / (4 * (k.natAbs : ℝ))) :
    let n : ℕ := k.natAbs
    let sgn : ℝ := if 0 ≤ k then 1 else -1
    let c : ℝ := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (n : ℝ))
    let w_x : ℝ := 1 / (2 * (n : ℝ))
    let z_loc : Euc4 := WithLp.toLp 2 ![(z 0 - c) / w_x, z 1 / lam_box, z 2 / lam_box, z 3 / lam_box]
    let out := bdyTwistCollarMap sgn 1 z_loc
    multiBdyTwist4D k lam_box z =
      WithLp.toLp 2 ![c + w_x * out 0, lam_box * out 1, lam_box * out 2, lam_box * out 3] := by
  have hn_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have hw_half : (1 / (2 * (k.natAbs : ℝ))) / 2 = 1 / (4 * (k.natAbs : ℝ)) := by ring
  unfold multiBdyTwist4D
  rw [ite_eq_right hk]
  dsimp only
  let pred : Fin k.natAbs → Bool := fun j : Fin k.natAbs =>
    decide (|z 0 - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| <
      1 / (2 * (k.natAbs : ℝ)) / 2)
  have hfind : (List.finRange k.natAbs).find? pred = some r := by
    cases h : (List.finRange k.natAbs).find? pred with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp h r (List.mem_finRange r)
      dsimp only [pred] at hnone
      rw [hw_half] at hnone
      exact hnone (decide_eq_true hr)
    | some j =>
      have hj_bool : pred j = true := List.find?_some h
      have hj := of_decide_eq_true hj_bool
      rw [hw_half] at hj
      by_cases hjeq : j = r
      · subst hjeq; rfl
      · exfalso
        have hgt := multiBdyTwist_slot_disjoint hn_pos hjeq (z 0) hj
        linarith only [hr, hgt]
  dsimp only [pred] at hfind
  rw [hfind]

private lemma multiBdyTwist4D_flat_of_far {k : ℤ} (lam_box : ℝ) (hlam : lam_box ≠ 0) {z : Euc4}
    (hfar : ∀ r : Fin k.natAbs,
      1 / (8 * (k.natAbs : ℝ)) ≤ |z 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))|) :
    multiBdyTwist4D k lam_box z = WithLp.toLp 2 ![z 0, z 2, z 1, z 3] := by
  by_cases hk : k = 0
  · unfold multiBdyTwist4D; rw [ite_eq_left hk]
  · unfold multiBdyTwist4D; rw [ite_eq_right hk]; dsimp only
    cases h : (List.finRange k.natAbs).find? (fun r : Fin k.natAbs =>
        decide (|z 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| <
          1 / (2 * (k.natAbs : ℝ)) / 2)) with
    | none => rfl
    | some r =>
      dsimp only
      have hn_pos : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
      set c := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))
      set w_x := 1 / (2 * (k.natAbs : ℝ))
      have hw_pos : 0 < w_x := by positivity
      have hge : (1 / 4 : ℝ) ≤ |(z 0 - c) / w_x| := by
        rw [abs_div, abs_of_pos hw_pos, le_div_iff₀ hw_pos]
        have hr := hfar r
        have hEq : (1 / 4 : ℝ) * w_x = 1 / (8 * (k.natAbs : ℝ)) := by dsimp [w_x]; ring
        rw [hEq]; exact hr
      have hsgn : (if 0 ≤ k then (1 : ℝ) else -1) = 1 ∨ (if 0 ≤ k then (1 : ℝ) else -1) = -1 := by
        split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      let z_loc : Euc4 := WithLp.toLp 2 ![(z 0 - c) / w_x, z 1 / lam_box, z 2 / lam_box, z 3 / lam_box]
      have hout := bdyTwistCollarMap_outside_x hsgn 1 (z := z_loc) hge
      change WithLp.toLp 2 ![c + w_x * (bdyTwistCollarMap (if 0 ≤ k then 1 else -1) 1 z_loc) 0,
        lam_box * (bdyTwistCollarMap (if 0 ≤ k then 1 else -1) 1 z_loc) 1,
        lam_box * (bdyTwistCollarMap (if 0 ≤ k then 1 else -1) 1 z_loc) 2,
        lam_box * (bdyTwistCollarMap (if 0 ≤ k then 1 else -1) 1 z_loc) 3] =
        WithLp.toLp 2 ![z 0, z 2, z 1, z 3]
      rw [hout]
      ext i; fin_cases i
      · change c + w_x * ((z 0 - c) / w_x) = z 0
        rw [mul_div_cancel₀ _ hw_pos.ne']; ring
      · change lam_box * (1 * (z 2 / lam_box)) = z 2
        rw [one_mul]; exact mul_div_cancel₀ _ hlam
      · change lam_box * (z 1 / lam_box) = z 1
        exact mul_div_cancel₀ _ hlam
      · change lam_box * (1 * (z 3 / lam_box)) = z 3
        rw [one_mul]; exact mul_div_cancel₀ _ hlam

lemma multiBdyTwist4D_outside_x (k : ℤ) {lam_box : ℝ} (hlam : lam_box ≠ 0) {z : Euc4}
    (hx : (1 / 4 : ℝ) ≤ |z 0|) :
    multiBdyTwist4D k lam_box z = WithLp.toLp 2 ![z 0, z 2, z 1, z 3] := by
  apply multiBdyTwist4D_flat_of_far lam_box hlam
  intro r
  have hn_pos : (0 : ℝ) < (k.natAbs : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ r))
  have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
  have hr1 : (r.1 : ℝ) + 1 ≤ (k.natAbs : ℝ) := by exact_mod_cast r.2
  set c := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))
  have hc_lo : -(1 / 4 : ℝ) + 1 / (4 * (k.natAbs : ℝ)) ≤ c := by
    dsimp [c]; have : 1 / (4 * (k.natAbs : ℝ)) = (1 / 2 : ℝ) / (2 * (k.natAbs : ℝ)) := by ring
    rw [this]; linarith [div_le_div_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ (r.1 : ℝ) + 1 / 2) (by positivity : (0 : ℝ) ≤ 2 * (k.natAbs : ℝ))]
  have hc_hi : c ≤ (1 / 4 : ℝ) - 1 / (4 * (k.natAbs : ℝ)) := by
    dsimp [c]
    have h1 : ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)) ≤ ((k.natAbs : ℝ) - 1 / 2) / (2 * (k.natAbs : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : ((k.natAbs : ℝ) - 1 / 2) / (2 * (k.natAbs : ℝ)) = 1 / 2 - 1 / (4 * (k.natAbs : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    linarith
  have h8le4 : 1 / (8 * (k.natAbs : ℝ)) ≤ 1 / (4 * (k.natAbs : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  rcases le_abs.mp hx with hpos | hneg
  · have : 1 / (4 * (k.natAbs : ℝ)) ≤ z 0 - c := by linarith
    exact (h8le4.trans this).trans (le_abs_self _)
  · have : 1 / (4 * (k.natAbs : ℝ)) ≤ -(z 0 - c) := by linarith
    exact (h8le4.trans this).trans (neg_le_abs _)

lemma multiBdyTwist4D_contDiffOn (k : ℤ) {lam_box : ℝ} (hlam : 0 < lam_box) :
    ContDiffOn ℝ ∞ (multiBdyTwist4D k lam_box) {z : Euc4 | -(lam_box / 8) < z 1} := by
  let S : Set Euc4 := {z : Euc4 | -(lam_box / 8) < z 1}
  have hS_open : IsOpen S := isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
  have hz : ∀ j : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z j) :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hflat_sm : ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![z 0, z 2, z 1, z 3] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => by
      fin_cases j <;> [exact hz 0; exact hz 2; exact hz 1; exact hz 3])
  by_cases hk : k = 0
  · exact hflat_sm.contDiffOn.congr fun z _ => by unfold multiBdyTwist4D; rw [ite_eq_left hk]
  · intro z hzS
    have hn_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
    by_cases hslot : ∃ r : Fin k.natAbs,
        |z 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| < 1 / (4 * (k.natAbs : ℝ))
    · rcases hslot with ⟨r, hr⟩
      set c := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))
      set w_x := 1 / (2 * (k.natAbs : ℝ))
      let U_r : Set Euc4 := {w : Euc4 | -(lam_box / 8) < w 1 ∧ |w 0 - c| < 1 / (4 * (k.natAbs : ℝ))}
      have hUr_open : IsOpen U_r := hS_open.inter (isOpen_lt ((hz 0).continuous.sub continuous_const).abs continuous_const)
      have hzUr : z ∈ U_r := ⟨hzS, hr⟩
      let locMap : Euc4 → Euc4 := fun w => WithLp.toLp 2 ![(w 0 - c) / w_x, w 1 / lam_box, w 2 / lam_box, w 3 / lam_box]
      let postMap : Euc4 → Euc4 := fun u => WithLp.toLp 2 ![c + w_x * u 0, lam_box * u 1, lam_box * u 2, lam_box * u 3]
      have hloc_sm : ContDiff ℝ ∞ locMap :=
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => by
          fin_cases j
          · exact ((hz 0).sub contDiff_const).div_const w_x
          · exact (hz 1).div_const lam_box
          · exact (hz 2).div_const lam_box
          · exact (hz 3).div_const lam_box)
      have hpost_sm : ContDiff ℝ ∞ postMap :=
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => by
          fin_cases j
          · exact contDiff_const.add (contDiff_const.mul (hz 0))
          · exact contDiff_const.mul (hz 1)
          · exact contDiff_const.mul (hz 2)
          · exact contDiff_const.mul (hz 3))
      have hmaps : Set.MapsTo locMap U_r {u : Euc4 | -(1 / 8 : ℝ) < u 1} := fun w hw => by
        change -(1 / 8 : ℝ) < w 1 / lam_box
        rw [lt_div_iff₀ hlam]; linarith [hw.1]
      have hcomp_sm : ContDiffOn ℝ ∞ (postMap ∘ bdyTwistCollarMap (if 0 ≤ k then 1 else -1) 1 ∘ locMap) U_r :=
        hpost_sm.comp_contDiffOn ((bdyTwistCollarMap_contDiffOn _ 1).comp hloc_sm.contDiffOn hmaps)
      have hev : multiBdyTwist4D k lam_box =ᶠ[𝓝 z] (postMap ∘ bdyTwistCollarMap (if 0 ≤ k then 1 else -1) 1 ∘ locMap) :=
        Filter.eventually_of_mem (hUr_open.mem_nhds hzUr) fun w hw => multiBdyTwist4D_slot_eq hk r hw.2
      exact ((hcomp_sm.contDiffAt (hUr_open.mem_nhds hzUr)).congr_of_eventuallyEq hev).contDiffWithinAt
    · push Not at hslot
      let U_far : Set Euc4 := {w : Euc4 | ∀ r : Fin k.natAbs,
        1 / (8 * (k.natAbs : ℝ)) < |w 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))|}
      have hUfar_open : IsOpen U_far := by
        have hEq : U_far = ⋂ r : Fin k.natAbs, {w : Euc4 |
            1 / (8 * (k.natAbs : ℝ)) < |w 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))|} := by
          ext w; simp [U_far]
        rw [hEq]
        exact isOpen_iInter_of_finite fun r =>
          isOpen_lt continuous_const ((hz 0).continuous.sub continuous_const).abs
      have hzUfar : z ∈ U_far := fun r => by
        have h1 := hslot r
        have hlt : 1 / (8 * (k.natAbs : ℝ)) < 1 / (4 * (k.natAbs : ℝ)) := by
          have hnR : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast hn_pos
          exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
      have hev : multiBdyTwist4D k lam_box =ᶠ[𝓝 z] fun w => WithLp.toLp 2 ![w 0, w 2, w 1, w 3] :=
        Filter.eventually_of_mem (hUfar_open.mem_nhds hzUfar) fun w hw =>
          multiBdyTwist4D_flat_of_far lam_box hlam.ne' fun r => (hw r).le
      exact (hflat_sm.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

set_option maxHeartbeats 400000 in
lemma multiBdyTwist4D_bijective_fderiv_core (k : ℤ) {lam_box : ℝ} (hlam : 0 < lam_box)
    (x y : ℝ) (hy : -(lam_box / 8) < y) :
    Function.Bijective (fderiv ℝ (multiBdyTwist4D k lam_box) (WithLp.toLp 2 ![x, y, (0 : ℝ), 0])) := by
  let z₀ : Euc4 := WithLp.toLp 2 ![x, y, (0 : ℝ), 0]
  have hflat_bij : Function.Bijective (fderiv ℝ (fun w : Euc4 => (WithLp.toLp 2 ![w 0, w 2, w 1, w 3] : Euc4)) z₀) := by
    let swap12 : Euc4 →L[ℝ] Euc4 :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j : Fin 4 =>
          if j = 0 then EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
          else if j = 1 then EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
          else if j = 2 then EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
          else EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))
    have hEq : (fun w : Euc4 => (WithLp.toLp 2 ![w 0, w 2, w 1, w 3] : Euc4)) = swap12 := by
      funext w; ext i; fin_cases i <;> simp [swap12]
    have hinv : ∀ w, swap12 (swap12 w) = w := fun w => by ext i; fin_cases i <;> simp [swap12]
    rw [hEq, swap12.fderiv]
    exact ⟨fun a b hab => by simpa [hinv] using congrArg swap12 hab, fun u => ⟨swap12 u, hinv u⟩⟩
  by_cases hk : k = 0
  · have hEq : multiBdyTwist4D k lam_box = fun w => WithLp.toLp 2 ![w 0, w 2, w 1, w 3] := by
      funext w; unfold multiBdyTwist4D; rw [ite_eq_left hk]
    rw [hEq]; exact hflat_bij
  · have hn_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
    have hz : ∀ j : Fin 4, Continuous (fun w : Euc4 => w j) :=
      fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    by_cases hslot : ∃ r : Fin k.natAbs,
        |x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| < 1 / (4 * (k.natAbs : ℝ))
    · rcases hslot with ⟨r, hr⟩
      set c := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))
      set w_x := 1 / (2 * (k.natAbs : ℝ))
      have hw_pos : 0 < w_x := by
        have : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast hn_pos
        positivity
      let U_r : Set Euc4 := {w : Euc4 | |w 0 - c| < 1 / (4 * (k.natAbs : ℝ))}
      have hUr_open : IsOpen U_r := isOpen_lt ((hz 0).sub continuous_const).abs continuous_const
      let locMap : Euc4 → Euc4 := fun w => WithLp.toLp 2 ![(w 0 - c) / w_x, w 1 / lam_box, w 2 / lam_box, w 3 / lam_box]
      let postMap : Euc4 → Euc4 := fun u => WithLp.toLp 2 ![c + w_x * u 0, lam_box * u 1, lam_box * u 2, lam_box * u 3]
      have hev : multiBdyTwist4D k lam_box =ᶠ[𝓝 z₀] (postMap ∘ bdyTwistCollarMap (if 0 ≤ k then 1 else -1) 1 ∘ locMap) :=
        Filter.eventually_of_mem (hUr_open.mem_nhds hr) fun w hw => multiBdyTwist4D_slot_eq hk r hw
      rw [hev.fderiv_eq]
      let L_loc : Euc4 →L[ℝ] Euc4 :=
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun j : Fin 4 =>
            if j = 0 then w_x⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
            else lam_box⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) j)
      let L_post : Euc4 →L[ℝ] Euc4 :=
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun j : Fin 4 =>
            if j = 0 then w_x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
            else lam_box • EuclideanSpace.proj (𝕜 := ℝ) j)
      have hloc_eq : locMap = fun w => L_loc w + WithLp.toLp 2 ![-c / w_x, (0 : ℝ), 0, 0] := by
        funext w; ext i; fin_cases i <;> simp [locMap, L_loc, div_eq_inv_mul, sub_eq_add_neg, mul_add]
      have hpost_eq : postMap = fun u => L_post u + WithLp.toLp 2 ![c, (0 : ℝ), 0, 0] := by
        funext u; ext i; fin_cases i <;> simp [postMap, L_post, add_comm]
      have hd_loc : HasFDerivAt locMap L_loc z₀ := by
        rw [hloc_eq]; exact L_loc.hasFDerivAt.add_const _
      have hd_post : HasFDerivAt postMap L_post (bdyTwistCollarMap (if 0 ≤ k then 1 else -1) 1 (locMap z₀)) := by
        rw [hpost_eq]; exact L_post.hasFDerivAt.add_const _
      have hS_open : IsOpen {u : Euc4 | -(1 / 8 : ℝ) < u 1} := isOpen_lt continuous_const (hz 1)
      have hloc_z0 : locMap z₀ = WithLp.toLp 2 ![(x - c) / w_x, y / lam_box, (0 : ℝ), 0] := by
        ext i; fin_cases i <;> simp [locMap, z₀]
      have hyloc : -(1 / 8 : ℝ) < y / lam_box := by rw [lt_div_iff₀ hlam]; linarith
      have hd_mid : DifferentiableAt ℝ (bdyTwistCollarMap (if 0 ≤ k then 1 else -1) 1) (locMap z₀) :=
        ((bdyTwistCollarMap_contDiffOn _ 1).contDiffAt (hS_open.mem_nhds (by rw [hloc_z0]; exact hyloc))).differentiableAt (by simp)
      have hchain : fderiv ℝ (postMap ∘ bdyTwistCollarMap (if 0 ≤ k then 1 else -1) 1 ∘ locMap) z₀ =
          (L_post.comp (fderiv ℝ (bdyTwistCollarMap (if 0 ≤ k then 1 else -1) 1) (locMap z₀))).comp L_loc :=
        ((hd_post.comp (locMap z₀) hd_mid.hasFDerivAt).comp z₀ hd_loc).fderiv
      rw [hchain, hloc_z0]
      have hL_inv1 : ∀ w, L_post (L_loc w) = w := fun w => by
        ext i; fin_cases i
        · change w_x * (w_x⁻¹ * w 0) = w 0; exact mul_inv_cancel_left₀ hw_pos.ne' _
        · change lam_box * (lam_box⁻¹ * w 1) = w 1; exact mul_inv_cancel_left₀ hlam.ne' _
        · change lam_box * (lam_box⁻¹ * w 2) = w 2; exact mul_inv_cancel_left₀ hlam.ne' _
        · change lam_box * (lam_box⁻¹ * w 3) = w 3; exact mul_inv_cancel_left₀ hlam.ne' _
      have hL_inv2 : ∀ w, L_loc (L_post w) = w := fun w => by
        ext i; fin_cases i
        · change w_x⁻¹ * (w_x * w 0) = w 0; exact inv_mul_cancel_left₀ hw_pos.ne' _
        · change lam_box⁻¹ * (lam_box * w 1) = w 1; exact inv_mul_cancel_left₀ hlam.ne' _
        · change lam_box⁻¹ * (lam_box * w 2) = w 2; exact inv_mul_cancel_left₀ hlam.ne' _
        · change lam_box⁻¹ * (lam_box * w 3) = w 3; exact inv_mul_cancel_left₀ hlam.ne' _
      have hLloc_bij : Function.Bijective L_loc :=
        ⟨fun a b hab => by simpa [hL_inv1] using congrArg L_post hab, fun u => ⟨L_post u, hL_inv2 u⟩⟩
      have hLpost_bij : Function.Bijective L_post :=
        ⟨fun a b hab => by simpa [hL_inv2] using congrArg L_loc hab, fun u => ⟨L_loc u, hL_inv1 u⟩⟩
      have hmid_bij : Function.Bijective (fderiv ℝ (bdyTwistCollarMap (if 0 ≤ k then (1 : ℝ) else -1) (1 : ℝ))
          (WithLp.toLp 2 ![(x - c) / w_x, y / lam_box, (0 : ℝ), 0])) :=
        bdyTwistCollarMap_bijective_fderiv_core (if 0 ≤ k then (1 : ℝ) else -1) one_ne_zero
          ((x - c) / w_x) (y / lam_box) hyloc
      exact (hLpost_bij.comp hmid_bij).comp hLloc_bij
    · push Not at hslot
      let U_far : Set Euc4 := {w : Euc4 | ∀ r : Fin k.natAbs,
        1 / (8 * (k.natAbs : ℝ)) < |w 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))|}
      have hUfar_open : IsOpen U_far := by
        have hEq : U_far = ⋂ r : Fin k.natAbs, {w : Euc4 |
            1 / (8 * (k.natAbs : ℝ)) < |w 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))|} := by
          ext w; simp [U_far]
        rw [hEq]
        exact isOpen_iInter_of_finite fun r => isOpen_lt continuous_const ((hz 0).sub continuous_const).abs
      have hzUfar : z₀ ∈ U_far := fun r => by
        have h1 := hslot r
        have hlt : 1 / (8 * (k.natAbs : ℝ)) < 1 / (4 * (k.natAbs : ℝ)) := by
          have hnR : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast hn_pos
          exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
        exact lt_of_lt_of_le hlt h1
      have hev : multiBdyTwist4D k lam_box =ᶠ[𝓝 z₀] fun w => WithLp.toLp 2 ![w 0, w 2, w 1, w 3] :=
        Filter.eventually_of_mem (hUfar_open.mem_nhds hzUfar) fun w hw =>
          multiBdyTwist4D_flat_of_far lam_box hlam.ne' fun r => (hw r).le
      rw [hev.fderiv_eq]; exact hflat_bij

/-- Exact trigonometric identity for `multiBdyTwistAngle k x` inside slot `r`: all other slots
contribute multiples of `2π`! -/
private lemma multiBdyTwistAngle_cos_sin_in_slot {k : ℤ} (hk : k ≠ 0) (r : Fin k.natAbs) {x : ℝ}
    (hr : |x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| < 1 / (4 * (k.natAbs : ℝ))) :
    let sgn : ℝ := if 0 ≤ k then 1 else -1
    let c := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))
    let w_x := 1 / (2 * (k.natAbs : ℝ))
    Real.cos (multiBdyTwistAngle k x) = Real.cos (bdyTwistAngle sgn ((x - c) / w_x)) ∧
    Real.sin (multiBdyTwistAngle k x) = Real.sin (bdyTwistAngle sgn ((x - c) / w_x)) := by
  have hn_pos : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
  let sgn : ℝ := if 0 ≤ k then 1 else -1
  let f : Fin k.natAbs → ℝ := fun j =>
    bdyTwistAngle sgn ((2 * (k.natAbs : ℝ)) * (x - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))))
  have hsum : multiBdyTwistAngle k x = f r + ∑ j ∈ Finset.univ.erase r, f j := by
    unfold multiBdyTwistAngle; exact (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
  have hother : ∀ j ∈ Finset.univ.erase r, ∃ m : ℤ, f j = (m : ℝ) * (2 * Real.pi) := by
    intro j hj
    have hne : j ≠ r := (Finset.mem_erase.mp hj).1
    have hgt := multiBdyTwist_slot_disjoint (Int.natAbs_pos.mpr hk) hne.symm x hr
    set cj := -(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))
    have harg : (1 / 2 : ℝ) < |(2 * (k.natAbs : ℝ)) * (x - cj)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k.natAbs : ℝ))]
      have : (2 * (k.natAbs : ℝ)) * (1 / (4 * (k.natAbs : ℝ))) = 1 / 2 := by field_simp [hn_pos.ne']; ring
      nlinarith only [hgt, hn_pos, this]
    rcases le_abs.mp harg.le with hpos | hneg
    · refine ⟨if 0 ≤ k then 1 else -1, ?_⟩
      have h1 := bdyTwistAngle_end_of_ge sgn (by linarith : (1 / 4 : ℝ) ≤ (2 * (k.natAbs : ℝ)) * (x - cj))
      dsimp only [f, sgn] at h1 ⊢; rw [h1]; split_ifs <;> push_cast <;> ring
    · refine ⟨0, ?_⟩
      have h1 := bdyTwistAngle_zero_of_le sgn (by linarith : (2 * (k.natAbs : ℝ)) * (x - cj) ≤ -(1 / 4 : ℝ))
      dsimp only [f] at h1 ⊢; rw [h1]; simp
  have hrest_int : ∀ s : Finset (Fin k.natAbs), (∀ j ∈ s, ∃ m : ℤ, f j = (m : ℝ) * (2 * Real.pi)) →
      ∃ M : ℤ, ∑ j ∈ s, f j = (M : ℝ) * (2 * Real.pi) := by
    intro s; induction s using Finset.induction with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert a t ha ih =>
      intro hall
      obtain ⟨m, hm⟩ := hall a (Finset.mem_insert_self _ _)
      obtain ⟨M, hM⟩ := ih fun j hj => hall j (Finset.mem_insert_of_mem hj)
      refine ⟨m + M, ?_⟩
      rw [Finset.sum_insert ha, hm, hM]; push_cast; ring
  obtain ⟨M, hM⟩ := hrest_int (Finset.univ.erase r) hother
  have hfr_eq : f r = bdyTwistAngle sgn ((x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))) /
      (1 / (2 * (k.natAbs : ℝ)))) := by
    dsimp only [f]; congr 1; field_simp [hn_pos.ne']
  rw [hsum, hM, hfr_eq]
  exact ⟨Real.cos_add_int_mul_two_pi _ M, Real.sin_add_int_mul_two_pi _ M⟩

private lemma multiBdyTwistAngle_cos_sin_far {k : ℤ} {x : ℝ}
    (hfar : ∀ r : Fin k.natAbs,
      1 / (8 * (k.natAbs : ℝ)) ≤ |x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))|) :
    Real.cos (multiBdyTwistAngle k x) = 1 ∧ Real.sin (multiBdyTwistAngle k x) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp [multiBdyTwistAngle]
  · have hn_pos : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
    let sgn : ℝ := if 0 ≤ k then 1 else -1
    let f : Fin k.natAbs → ℝ := fun j =>
      bdyTwistAngle sgn ((2 * (k.natAbs : ℝ)) * (x - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))))
    have hterm : ∀ j : Fin k.natAbs, ∃ m : ℤ, f j = (m : ℝ) * (2 * Real.pi) := fun j => by
      have hj := hfar j
      set cj := -(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))
      have harg : (1 / 4 : ℝ) ≤ |(2 * (k.natAbs : ℝ)) * (x - cj)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k.natAbs : ℝ))]
        have : (2 * (k.natAbs : ℝ)) * (1 / (8 * (k.natAbs : ℝ))) = 1 / 4 := by field_simp [hn_pos.ne']; ring
        nlinarith only [hj, hn_pos, this]
      rcases le_abs.mp harg with hpos | hneg
      · refine ⟨if 0 ≤ k then 1 else -1, ?_⟩
        have h1 := bdyTwistAngle_end_of_ge sgn hpos
        dsimp only [f, sgn] at h1 ⊢; rw [h1]; split_ifs <;> push_cast <;> ring
      · refine ⟨0, ?_⟩
        have h1 := bdyTwistAngle_zero_of_le sgn (by linarith only [hneg] : (2 * (k.natAbs : ℝ)) * (x - cj) ≤ -(1 / 4 : ℝ))
        dsimp only [f] at h1 ⊢; rw [h1]; simp
    have hsum_int : ∀ s : Finset (Fin k.natAbs), ∃ M : ℤ, ∑ j ∈ s, f j = (M : ℝ) * (2 * Real.pi) := by
      intro s; induction s using Finset.induction with
      | empty => exact ⟨0, by simp⟩
      | insert a t ha ih =>
        obtain ⟨m, hm⟩ := hterm a; obtain ⟨M, hM⟩ := ih
        refine ⟨m + M, ?_⟩; rw [Finset.sum_insert ha, hm, hM]; push_cast; ring
    obtain ⟨M, hM⟩ := hsum_int Finset.univ
    have hEq : multiBdyTwistAngle k x = (0 : ℝ) + (M : ℝ) * (2 * Real.pi) := by
      unfold multiBdyTwistAngle; rw [zero_add]; exact hM
    rw [hEq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_zero, Real.sin_zero]
    exact ⟨rfl, rfl⟩

/-- On the outer collar `{y ≤ lam_box / 4}`, `multiBdyTwist4D k lam_box` equals the EXACT ambient
diffeomorphism `rot23By (multiBdyTwistAngle k) (x, v₀, y, v₁)`! -/
lemma multiBdyTwist4D_low_y (k : ℤ) {lam_box : ℝ} (hlam : 0 < lam_box) {z : Euc4} (hy : z 1 ≤ lam_box / 4) :
    multiBdyTwist4D k lam_box z =
      rot23By (multiBdyTwistAngle k) (WithLp.toLp 2 ![z 0, z 2, z 1, z 3]) := by
  by_cases hk : k = 0
  · subst hk
    unfold multiBdyTwist4D; rw [ite_eq_left rfl]
    ext i; fin_cases i <;> simp [rot23By, multiBdyTwistAngle]
  · by_cases hslot : ∃ r : Fin k.natAbs,
        |z 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| < 1 / (4 * (k.natAbs : ℝ))
    · rcases hslot with ⟨r, hr⟩
      have hn_pos : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
      set c := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))
      set w_x := 1 / (2 * (k.natAbs : ℝ))
      have hw_pos : 0 < w_x := by positivity
      rw [multiBdyTwist4D_slot_eq hk r hr]
      have hy_loc : z 1 / lam_box ≤ 1 / 4 := (div_le_iff₀ hlam).mpr (by linarith)
      rw [bdyTwistCollarMap_low_y _ 1 hy_loc]
      obtain ⟨hcos, hsin⟩ := multiBdyTwistAngle_cos_sin_in_slot hk r hr
      ext i; fin_cases i
      · change c + w_x * ((z 0 - c) / w_x) = z 0
        rw [mul_div_cancel₀ _ hw_pos.ne']; ring
      · change lam_box * (1 * (z 2 / lam_box)) = z 2
        rw [one_mul]; exact mul_div_cancel₀ _ hlam.ne'
      · change lam_box * (Real.cos (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x)) * (z 1 / lam_box) -
            Real.sin (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x)) * (1 * (z 3 / lam_box))) =
          Real.cos (multiBdyTwistAngle k (z 0)) * z 1 - Real.sin (multiBdyTwistAngle k (z 0)) * z 3
        rw [hcos, hsin]
        set C := Real.cos (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x))
        set S := Real.sin (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x))
        field_simp [hlam.ne']
      · change lam_box * (Real.sin (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x)) * (z 1 / lam_box) +
            Real.cos (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x)) * (1 * (z 3 / lam_box))) =
          Real.sin (multiBdyTwistAngle k (z 0)) * z 1 + Real.cos (multiBdyTwistAngle k (z 0)) * z 3
        rw [hcos, hsin]
        set C := Real.cos (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x))
        set S := Real.sin (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x))
        field_simp [hlam.ne']
    · push Not at hslot
      have hfar : ∀ r : Fin k.natAbs,
          1 / (8 * (k.natAbs : ℝ)) ≤ |z 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| := fun r => by
        have hn_pos : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
        exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans (hslot r)
      rw [multiBdyTwist4D_flat_of_far lam_box hlam.ne' hfar]
      obtain ⟨hcos, hsin⟩ := multiBdyTwistAngle_cos_sin_far hfar
      ext i; fin_cases i <;> simp [rot23By, hcos, hsin]

/-- On the inner edge `{34 * lam_box < y}`, `multiBdyTwist4D k lam_box` equals the untwisted core
with normal frame rotated by `-multiBdyTwistAngle k (z 0)` (exact `-k` full turns across `[-1/4, 1/4]`)! -/
lemma multiBdyTwist4D_high_y (k : ℤ) {lam_box : ℝ} (hlam : 0 < lam_box) {z : Euc4} (hy : 34 * lam_box < z 1) :
    multiBdyTwist4D k lam_box z =
      WithLp.toLp 2 ![z 0,
        Real.cos (multiBdyTwistAngle k (z 0)) * z 2 + Real.sin (multiBdyTwistAngle k (z 0)) * z 3,
        z 1,
        -Real.sin (multiBdyTwistAngle k (z 0)) * z 2 + Real.cos (multiBdyTwistAngle k (z 0)) * z 3] := by
  by_cases hk : k = 0
  · subst hk
    unfold multiBdyTwist4D; rw [ite_eq_left rfl]
    ext i; fin_cases i <;> simp [multiBdyTwistAngle]
  · by_cases hslot : ∃ r : Fin k.natAbs,
        |z 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| < 1 / (4 * (k.natAbs : ℝ))
    · rcases hslot with ⟨r, hr⟩
      have hn_pos : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
      set c := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))
      set w_x := 1 / (2 * (k.natAbs : ℝ))
      have hw_pos : 0 < w_x := by positivity
      rw [multiBdyTwist4D_slot_eq hk r hr]
      have hy_loc : 34 < z 1 / lam_box := (lt_div_iff₀ hlam).mpr (by linarith)
      have hsgn : (if 0 ≤ k then (1 : ℝ) else -1) = 1 ∨ (if 0 ≤ k then (1 : ℝ) else -1) = -1 := by
        split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      rw [bdyTwistCollarMap_high_y hsgn 1 hy_loc]
      obtain ⟨hcos, hsin⟩ := multiBdyTwistAngle_cos_sin_in_slot hk r hr
      ext i; fin_cases i
      · change c + w_x * ((z 0 - c) / w_x) = z 0
        rw [mul_div_cancel₀ _ hw_pos.ne']; ring
      · change lam_box * (1 * (Real.cos (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x)) * (z 2 / lam_box) +
            Real.sin (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x)) * (z 3 / lam_box))) =
          Real.cos (multiBdyTwistAngle k (z 0)) * z 2 + Real.sin (multiBdyTwistAngle k (z 0)) * z 3
        rw [hcos, hsin]
        set C := Real.cos (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x))
        set S := Real.sin (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x))
        field_simp [hlam.ne']
      · change lam_box * (z 1 / lam_box) = z 1
        exact mul_div_cancel₀ _ hlam.ne'
      · change lam_box * (1 * (-Real.sin (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x)) * (z 2 / lam_box) +
            Real.cos (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x)) * (z 3 / lam_box))) =
          -Real.sin (multiBdyTwistAngle k (z 0)) * z 2 + Real.cos (multiBdyTwistAngle k (z 0)) * z 3
        rw [hcos, hsin]
        set C := Real.cos (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x))
        set S := Real.sin (bdyTwistAngle (if 0 ≤ k then 1 else -1) ((z 0 - c) / w_x))
        field_simp [hlam.ne']
    · push Not at hslot
      have hfar : ∀ r : Fin k.natAbs,
          1 / (8 * (k.natAbs : ℝ)) ≤ |z 0 - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| := fun r => by
        have hn_pos : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
        exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans (hslot r)
      rw [multiBdyTwist4D_flat_of_far lam_box hlam.ne' hfar]
      obtain ⟨hcos, hsin⟩ := multiBdyTwistAngle_cos_sin_far hfar
      ext i; fin_cases i <;> simp [hcos, hsin]

/-- Core `(x, y, 0, 0)` of `multiBdyTwist4D k lam_box` (`0 < y`) stays within `O(lam_box)` of `(x, 0, y, 0)`! -/
lemma multiBdyTwist4D_core_close (k : ℤ) {lam_box : ℝ} (hlam : 0 < lam_box) (x y : ℝ) (hy0 : 0 ≤ y) (hy36 : y ≤ 36 * lam_box) :
    ‖multiBdyTwist4D k lam_box (WithLp.toLp 2 ![x, y, (0 : ℝ), 0]) - WithLp.toLp 2 ![x, (0 : ℝ), y, 0]‖ ≤ 81 * lam_box := by
  by_cases hk : k = 0
  · unfold multiBdyTwist4D; rw [ite_eq_left hk]; simp; positivity
  · by_cases hslot : ∃ r : Fin k.natAbs,
        |x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| < 1 / (4 * (k.natAbs : ℝ))
    · rcases hslot with ⟨r, hr⟩
      have hn_pos : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
      set c := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))
      set w_x := 1 / (2 * (k.natAbs : ℝ))
      have hw_pos : 0 < w_x := by positivity
      rw [multiBdyTwist4D_slot_eq hk r hr]
      set x_l := (x - c) / w_x
      set y_l := y / lam_box
      have hy_l0 : 0 ≤ y_l := div_nonneg hy0 hlam.le
      have hy_l36 : y_l ≤ 36 := (div_le_iff₀ hlam).mpr hy36
      have hpre : bdyTwistPreRot (if 0 ≤ k then 1 else -1) (WithLp.toLp 2 ![x_l, y_l, 0 / lam_box, 0 / lam_box]) =
          WithLp.toLp 2 ![x_l, y_l, (0 : ℝ), 0] := by
        ext i; fin_cases i <;> simp [bdyTwistPreRot]
      have hout : bdyTwistCollarMap (if 0 ≤ k then 1 else -1) 1 (WithLp.toLp 2 ![x_l, y_l, 0 / lam_box, 0 / lam_box]) =
          WithLp.toLp 2 ![x_l, bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 0,
            bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 1, bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 2] := by
        rw [bdyTwistCollarMap, hpre]; ext i; fin_cases i <;> simp [bdyTwistFramed4D]
      have h0 : c + w_x * x_l - x = 0 := by dsimp [x_l]; rw [mul_div_cancel₀ _ hw_pos.ne']; ring
      have hP0 : |bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 0| ≤ 2 := by
        change |bdyTwistH y_l * (1 - Real.cos (bdyTwistAngle _ x_l))| ≤ 2
        have hH0 : 0 ≤ bdyTwistH y_l := mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _))
        have hH1 : bdyTwistH y_l ≤ 1 := by
          unfold bdyTwistH
          nlinarith [Real.smoothTransition.nonneg ((y_l - 1 / 4) / (3 / 2)),
            Real.smoothTransition.le_one ((y_l - 1 / 4) / (3 / 2)),
            Real.smoothTransition.nonneg ((y_l - 2) / 32),
            Real.smoothTransition.le_one ((y_l - 2) / 32)]
        have hc := abs_le.mp (Real.abs_cos_le_one (bdyTwistAngle (if 0 ≤ k then 1 else -1) x_l))
        rw [abs_mul, abs_of_nonneg hH0, abs_of_nonneg (by linarith : 0 ≤ 1 - Real.cos _)]
        nlinarith only [hH0, hH1, hc.1, hc.2]
      have hP1 : |bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 1| ≤ 36 := by
        change |y_l * (bdyTwistB y_l + (1 - bdyTwistB y_l) * Real.cos _)| ≤ 36
        have hb0 : 0 ≤ bdyTwistB y_l := Real.smoothTransition.nonneg (y_l - 1 / 2)
        have hb1 : bdyTwistB y_l ≤ 1 := Real.smoothTransition.le_one (y_l - 1 / 2)
        have hc := abs_le.mp (Real.abs_cos_le_one (bdyTwistAngle (if 0 ≤ k then 1 else -1) x_l))
        have hab : |bdyTwistB y_l + (1 - bdyTwistB y_l) * Real.cos (bdyTwistAngle (if 0 ≤ k then 1 else -1) x_l)| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith only [hb0, hb1, hc.1, hc.2]
        rw [abs_mul, abs_of_nonneg hy_l0]; nlinarith only [hy_l0, hy_l36, hab]
      have hP2 : |bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 2| ≤ 36 := by
        change |y_l * (1 - bdyTwistB y_l) * Real.sin _| ≤ 36
        have hb0 : 0 ≤ bdyTwistB y_l := Real.smoothTransition.nonneg (y_l - 1 / 2)
        have hb1 : bdyTwistB y_l ≤ 1 := Real.smoothTransition.le_one (y_l - 1 / 2)
        have hs := abs_le.mp (Real.abs_sin_le_one (bdyTwistAngle (if 0 ≤ k then 1 else -1) x_l))
        have hab : |(1 - bdyTwistB y_l) * Real.sin (bdyTwistAngle (if 0 ≤ k then 1 else -1) x_l)| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith only [hb0, hb1, hs.1, hs.2]
        rw [mul_assoc, abs_mul, abs_of_nonneg hy_l0]; nlinarith only [hy_l0, hy_l36, hab]
      have hsq : ‖(WithLp.toLp 2 ![c + w_x * x_l, lam_box * bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 0,
          lam_box * bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 1,
          lam_box * bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 2] : Euc4) -
          WithLp.toLp 2 ![x, (0 : ℝ), y, 0]‖ ^ 2 ≤ (81 * lam_box) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_zero, Real.norm_eq_abs, sq_abs, h0,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        have a1 : (lam_box * bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 0) ^ 2 ≤ (2 * lam_box) ^ 2 := by
          have hP0sq : |bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 0| ^ 2 ≤ 4 := by
            nlinarith only [hP0, abs_nonneg (bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 0)]
          rw [mul_pow, ← sq_abs (bdyTwistP _ _ _ 0)]
          nlinarith only [hP0sq, sq_nonneg lam_box]
        have a2 : (lam_box * bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 1 - y) ^ 2 ≤ (72 * lam_box) ^ 2 := by
          have habs : |lam_box * bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 1 - y| ≤ 72 * lam_box := by
            have h1 := abs_le.mp hP1
            rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, hlam, hy0, hy36]
          rw [← sq_abs]; nlinarith only [habs, abs_nonneg (lam_box * bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 1 - y)]
        have a3 : (lam_box * bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 2) ^ 2 ≤ (36 * lam_box) ^ 2 := by
          have hP2sq : |bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 2| ^ 2 ≤ 1296 := by
            nlinarith only [hP2, abs_nonneg (bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 2)]
          rw [mul_pow, ← sq_abs (bdyTwistP _ _ _ 2)]
          nlinarith only [hP2sq, sq_nonneg lam_box]
        nlinarith only [a1, a2, a3, sq_nonneg lam_box]
      have harg : (WithLp.toLp 2 ![((WithLp.toLp 2 ![x, y, (0 : ℝ), 0] : Euc4) 0 - c) / w_x,
          (WithLp.toLp 2 ![x, y, (0 : ℝ), 0] : Euc4) 1 / lam_box,
          (WithLp.toLp 2 ![x, y, (0 : ℝ), 0] : Euc4) 2 / lam_box,
          (WithLp.toLp 2 ![x, y, (0 : ℝ), 0] : Euc4) 3 / lam_box] : Euc4) =
          WithLp.toLp 2 ![x_l, y_l, 0 / lam_box, 0 / lam_box] := by
        ext i; fin_cases i <;> rfl
      rw [harg, hout]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      nlinarith only [hsq, norm_nonneg ((WithLp.toLp 2 ![c + w_x * x_l,
        lam_box * bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 0,
        lam_box * bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 1,
        lam_box * bdyTwistP (if 0 ≤ k then 1 else -1) x_l y_l 2] : Euc4) -
        WithLp.toLp 2 ![x, (0 : ℝ), y, 0]), hlam]
    · push Not at hslot
      have hfar : ∀ r : Fin k.natAbs,
          1 / (8 * (k.natAbs : ℝ)) ≤ |x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| := fun r => by
        have hn_pos : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
        exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans (hslot r)
      rw [multiBdyTwist4D_flat_of_far lam_box hlam.ne' hfar]; simp; positivity

end BdyTwistCollarMaps

/-! ## Part 2 — Relative Generic 4D Immersion & Transversality (`exists_rel_generic_immersion_2_4`) -/

section RelGenericImmersion4D

private def relDiscBump (c : Euc 2) {ρ : ℝ} (hρ : 0 < ρ) : ContDiffBump c where
  rIn := 5 * ρ / 4
  rOut := 7 * ρ / 4
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

open Classical in
private def relChartPert {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Euc4) (c : Euc 2) {ρ : ℝ} (hρ : 0 < ρ)
    (f : Euc 2 → M) (P : Euc 2 → Euc4) (x : Euc 2) : M :=
  if x ∈ Metric.ball c (2 * ρ) then
    e.symm (e (f x) + (relDiscBump c hρ x) • P x)
  else
    f x

private lemma relChartPert_eq_outside {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Euc4) (c : Euc 2) {ρ : ℝ} (hρ : 0 < ρ)
    (f : Euc 2 → M) (hf_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    (P : Euc 2 → Euc4) {x : Euc 2} (hx : x ∉ Metric.ball c (7 * ρ / 4)) :
    relChartPert e c hρ f P x = f x := by
  unfold relChartPert
  by_cases h2 : x ∈ Metric.ball c (2 * ρ)
  · rw [ite_eq_left h2]
    have hb0 : relDiscBump c hρ x = 0 :=
      Function.notMem_support.mp fun hs => hx ((relDiscBump c hρ).support_eq ▸ hs)
    rw [hb0, zero_smul, add_zero, e.left_inv (hf_src ⟨x, Metric.ball_subset_closedBall h2, rfl⟩)]
  · rw [ite_eq_right h2]

private lemma relChartPert_smooth {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U : Set (Euc 2)} (hU : IsOpen U) {f : Euc 2 → M}
    (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hcb_U : Metric.closedBall c (2 * ρ) ⊆ U)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : Euc 2 → Euc4} (hP : ContDiff ℝ ∞ P)
    (hP_tgt : ∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (relDiscBump c hρ x) • P x ∈ e.target) :
    let g := relChartPert e c hρ f P
    ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U ∧
    (∀ x ∈ Metric.ball c (2 * ρ), g x ∈ e.source ∧ e (g x) = e (f x) + (relDiscBump c hρ x) • P x) ∧
    (∀ x ∈ Metric.closedBall c (5 * ρ / 4), g x ∈ e.source ∧ e (g x) = e (f x) + P x) := by
  intro g
  have h1 : ∀ x ∈ Metric.ball c (2 * ρ), g x ∈ e.source ∧ e (g x) = e (f x) + (relDiscBump c hρ x) • P x := by
    intro x hx
    have htgt := hP_tgt x (Metric.ball_subset_closedBall hx)
    have hgx : g x = e.symm (e (f x) + (relDiscBump c hρ x) • P x) := ite_eq_left hx
    rw [hgx]; exact ⟨e.map_target htgt, e.right_inv htgt⟩
  have h2 : ∀ x ∈ Metric.closedBall c (5 * ρ / 4), g x ∈ e.source ∧ e (g x) = e (f x) + P x := by
    intro x hx
    have hball : x ∈ Metric.ball c (2 * ρ) := Metric.closedBall_subset_ball (by linarith) hx
    have hb1 : relDiscBump c hρ x = 1 := (relDiscBump c hρ).one_of_mem_closedBall hx
    simpa [hb1] using h1 x hball
  refine ⟨?_, h1, h2⟩
  intro x hxU
  by_cases h2b : x ∈ Metric.ball c (2 * ρ)
  · have hef_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (e ∘ f) (Metric.ball c (2 * ρ)) :=
      (contMDiffOn_of_mem_maximalAtlas he).comp (hf.mono (Metric.ball_subset_closedBall.trans hcb_U))
        fun z hz => hcb_src ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
    have hsum_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
        (fun z => e (f z) + (relDiscBump c hρ z) • P z) (Metric.ball c (2 * ρ)) :=
      hef_sm.add ((relDiscBump c hρ).contDiff.contMDiff.contMDiffOn.smul hP.contMDiff.contMDiffOn)
    have hcomp := (contMDiffOn_symm_of_mem_maximalAtlas he).comp hsum_sm fun z hz => hP_tgt z (Metric.ball_subset_closedBall hz)
    have hev : g =ᶠ[𝓝 x] fun z => e.symm (e (f z) + (relDiscBump c hρ z) • P z) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h2b) fun z hz => ite_eq_left hz
    exact ((hcomp.contMDiffAt (Metric.isOpen_ball.mem_nhds h2b)).congr_of_eventuallyEq hev).contMDiffWithinAt
  · have hopen_out : IsOpen (U \ Metric.closedBall c (7 * ρ / 4)) := hU.sdiff Metric.isClosed_closedBall
    have hx_out : x ∈ U \ Metric.closedBall c (7 * ρ / 4) := ⟨hxU, fun hcl =>
      h2b (Metric.closedBall_subset_ball (by linarith) hcl)⟩
    have hev : g =ᶠ[𝓝 x] f := Filter.eventually_of_mem (hopen_out.mem_nhds hx_out) fun z hz =>
      relChartPert_eq_outside e c hρ f hcb_src P fun hb => hz.2 (Metric.ball_subset_closedBall hb)
    exact ((hf.contMDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq hev).contMDiffWithinAt

private def relChartPertParam {E_par M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Euc4) (c : Euc 2) {ρ : ℝ} (hρ : 0 < ρ)
    (f : Euc 2 → M) (P : E_par × Euc 2 → Euc4) (p : E_par) (x : Euc 2) : M :=
  relChartPert e c hρ f (fun z => P (p, z)) x

private lemma relChartPert_joint_c1 {E_par : Type*} [NormedAddCommGroup E_par] [NormedSpace ℝ E_par]
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U : Set (Euc 2)} (hU : IsOpen U) {f : Euc 2 → M}
    (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hcb_U : Metric.closedBall c (2 * ρ) ⊆ U)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : E_par × Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P) (hP0 : ∀ x, P (0, x) = 0)
    {a : Euc 2} (haU : a ∈ U)
    {ea : OpenPartialHomeomorph M Euc4} (hea : ea ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hfa_src : f a ∈ ea.source) :
    ∃ (η r : ℝ), 0 < η ∧ 0 < r ∧ Metric.ball a r ⊆ U ∧
      (∀ p ∈ Metric.ball (0 : E_par) η, ∀ z ∈ Metric.ball a r,
        relChartPertParam e c hρ f P p z ∈ ea.source) ∧
      ContinuousOn (fun q : E_par × Euc 2 => relChartPertParam e c hρ f P q.1 q.2)
        (Metric.ball (0 : E_par) η ×ˢ Metric.ball a r) ∧
      ContDiffOn ℝ ∞ (fun q : E_par × Euc 2 => ea (relChartPertParam e c hρ f P q.1 q.2))
        (Metric.ball (0 : E_par) η ×ˢ Metric.ball a r) ∧
      ContinuousOn (fun q : E_par × Euc 2 => fderiv ℝ (ea ∘ relChartPertParam e c hρ f P q.1) q.2)
        (Metric.ball (0 : E_par) η ×ˢ Metric.ball a r) := by
  let g := relChartPertParam e c hρ f P
  by_cases ha_in : a ∈ Metric.ball c (2 * ρ)
  · let H : E_par × Euc 2 → Euc4 := fun q => e (f q.2) + (relDiscBump c hρ q.2) • P q
    have hef_sm : ContDiffOn ℝ ∞ (e ∘ f) (Metric.ball c (2 * ρ)) :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he).comp
        (hf.mono (Metric.ball_subset_closedBall.trans hcb_U)) fun z hz => hcb_src ⟨z, Metric.ball_subset_closedBall hz, rfl⟩)
    have hH_sm : ContDiffOn ℝ ∞ H (Set.univ ×ˢ Metric.ball c (2 * ρ)) :=
      (hef_sm.comp contDiffOn_snd fun _ hq => (by exact hq.2)).add
        (((relDiscBump c hρ).contDiff.comp contDiff_snd).contDiffOn.smul hP_sm.contDiffOn)
    have hH0 : H (0, a) = e (f a) := by dsimp only [H]; rw [hP0 a, smul_zero, add_zero]
    have hH0_tgt : H (0, a) ∈ e.target := by rw [hH0]; exact e.map_source (hcb_src ⟨a, Metric.ball_subset_closedBall ha_in, rfl⟩)
    have hH0_ea : e.symm (H (0, a)) ∈ ea.source := by rw [hH0, e.left_inv (hcb_src ⟨a, Metric.ball_subset_closedBall ha_in, rfl⟩)]; exact hfa_src
    let V_e : Set Euc4 := e.target ∩ e.symm ⁻¹' ea.source
    have hVe_open : IsOpen V_e := e.continuousOn_symm.isOpen_inter_preimage e.open_target ea.open_source
    let W_good : Set (E_par × Euc 2) := (Set.univ ×ˢ Metric.ball c (2 * ρ)) ∩ H ⁻¹' V_e
    have hW_open : IsOpen W_good :=
      hH_sm.continuousOn.isOpen_inter_preimage (isOpen_univ.prod Metric.isOpen_ball) hVe_open
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open (0, a) ⟨⟨trivial, ha_in⟩, hH0_tgt, hH0_ea⟩
    have hball_sub : Metric.ball (0 : E_par) δ ×ˢ Metric.ball a δ ⊆ W_good := by
      rintro ⟨p, z⟩ ⟨hp, hz⟩
      apply hδ_sub
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hp) (Metric.mem_ball.mp hz)
    have hU_sub : Metric.ball a δ ⊆ U := by
      intro z hz
      have h0z : ((0 : E_par), z) ∈ Metric.ball (0 : E_par) δ ×ˢ Metric.ball a δ :=
        ⟨Metric.mem_ball_self hδ_pos, hz⟩
      exact hcb_U (Metric.ball_subset_closedBall (hball_sub h0z).1.2)
    have hge_eq : ∀ q ∈ Metric.ball (0 : E_par) δ ×ˢ Metric.ball a δ, g q.1 q.2 = e.symm (H q) := by
      rintro ⟨p, z⟩ hq
      have hq2 : z ∈ Metric.ball c (2 * ρ) := (hball_sub hq).1.2
      dsimp only [g, relChartPertParam, relChartPert, H]
      exact ite_eq_left hq2
    have htrans_sm : ContDiffOn ℝ ∞ (ea ∘ e.symm) V_e :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas hea).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas he).mono Set.inter_subset_left) Set.inter_subset_right)
    let F : E_par × Euc 2 → Euc4 := (ea ∘ e.symm) ∘ H
    have hF_cd : ContDiffOn ℝ ∞ F (Metric.ball (0 : E_par) δ ×ˢ Metric.ball a δ) :=
      htrans_sm.comp (hH_sm.mono (hball_sub.trans Set.inter_subset_left)) (hball_sub.trans Set.inter_subset_right)
    have hcomp_cd : ContDiffOn ℝ ∞ (fun q : E_par × Euc 2 => ea (g q.1 q.2)) (Metric.ball (0 : E_par) δ ×ˢ Metric.ball a δ) :=
      hF_cd.congr fun q hq => by rw [hge_eq q hq]; rfl
    have hbox_open : IsOpen (Metric.ball (0 : E_par) δ ×ˢ Metric.ball a δ) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hfd_cont : ContinuousOn (fun q : E_par × Euc 2 => fderiv ℝ (ea ∘ g q.1) q.2)
        (Metric.ball (0 : E_par) δ ×ˢ Metric.ball a δ) := by
      let jR : Euc 2 →L[ℝ] E_par × Euc 2 := ContinuousLinearMap.inr ℝ E_par (Euc 2)
      have hDF : ContinuousOn (fderiv ℝ F) (Metric.ball (0 : E_par) δ ×ˢ Metric.ball a δ) :=
        (hF_cd.fderiv_of_isOpen hbox_open (m := 0) (by simp)).continuousOn
      have hpost : Continuous (fun L : (E_par × Euc 2) →L[ℝ] Euc4 => L.comp jR) :=
        (ContinuousLinearMap.compL ℝ (Euc 2) (E_par × Euc 2) Euc4).flip jR |>.continuous
      refine (hpost.comp_continuousOn hDF).congr fun q hq => ?_
      have hda := (hF_cd.contDiffAt (hbox_open.mem_nhds hq)).differentiableAt (by simp)
      have hinc : HasFDerivAt (fun z : Euc 2 => (q.1, z)) jR q.2 :=
        (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
      have hchain : fderiv ℝ (fun z => F (q.1, z)) q.2 = (fderiv ℝ F q).comp jR :=
        (hda.hasFDerivAt.comp q.2 hinc).fderiv
      have hev : (ea ∘ g q.1) =ᶠ[𝓝 q.2] (fun z => F (q.1, z)) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq.2) fun z hz => by
          change ea (g q.1 z) = F (q.1, z); rw [hge_eq (q.1, z) ⟨hq.1, hz⟩]; rfl
      exact hev.fderiv_eq.trans hchain
    have hg_cont : ContinuousOn (fun q : E_par × Euc 2 => g q.1 q.2) (Metric.ball (0 : E_par) δ ×ˢ Metric.ball a δ) :=
      (e.continuousOn_symm.comp (hH_sm.continuousOn.mono (hball_sub.trans Set.inter_subset_left))
        fun q hq => (hball_sub hq).2.1).congr fun q hq => hge_eq q hq
    exact ⟨δ, δ, hδ_pos, hδ_pos, hU_sub, fun p hp z hz => by
      have hpz : (p, z) ∈ Metric.ball (0 : E_par) δ ×ˢ Metric.ball a δ := ⟨hp, hz⟩
      change g p z ∈ ea.source
      rw [hge_eq (p, z) hpz]; exact (hball_sub hpz).2.2,
      hg_cont, hcomp_cd, hfd_cont⟩
  · have hopen_out : IsOpen ((U ∩ f ⁻¹' ea.source) \ Metric.closedBall c (7 * ρ / 4)) :=
      (hf.continuousOn.isOpen_inter_preimage hU ea.open_source).sdiff Metric.isClosed_closedBall
    have ha_out : a ∈ (U ∩ f ⁻¹' ea.source) \ Metric.closedBall c (7 * ρ / 4) :=
      ⟨⟨haU, hfa_src⟩, fun hcl => ha_in (Metric.closedBall_subset_ball (by linarith) hcl)⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_out a ha_out
    have hg_eq : ∀ p : E_par, ∀ z ∈ Metric.ball a r, g p z = f z := fun p z hz =>
      relChartPert_eq_outside e c hρ f hcb_src _ fun hb => (hr_sub hz).2 (Metric.ball_subset_closedBall hb)
    have heaf : ContDiffOn ℝ ∞ (ea ∘ f) (Metric.ball a r) :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas hea).comp
        (hf.mono fun z hz => (hr_sub hz).1.1) fun z hz => (hr_sub hz).1.2)
    have hcomp_cd : ContDiffOn ℝ ∞ (fun q : E_par × Euc 2 => ea (g q.1 q.2)) (Metric.ball (0 : E_par) 1 ×ˢ Metric.ball a r) :=
      (heaf.comp contDiffOn_snd fun _ hq => (by exact hq.2)).congr fun q hq => by
        change ea (g q.1 q.2) = ea (f q.2); rw [hg_eq q.1 q.2 hq.2]
    have hfd_cont : ContinuousOn (fun q : E_par × Euc 2 => fderiv ℝ (ea ∘ g q.1) q.2)
        (Metric.ball (0 : E_par) 1 ×ˢ Metric.ball a r) := by
      refine ((heaf.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).comp continuousOn_snd
        fun _ hq => (by exact hq.2)).congr fun q hq => ?_
      have hev : (ea ∘ g q.1) =ᶠ[𝓝 q.2] (ea ∘ f) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq.2) fun z hz => by
          change ea (g q.1 z) = ea (f z); rw [hg_eq q.1 z hz]
      exact hev.fderiv_eq
    exact ⟨1, r, zero_lt_one, hr_pos, fun z hz => (hr_sub hz).1.1,
      fun p _ z hz => by change g p z ∈ ea.source; rw [hg_eq p z hz]; exact (hr_sub hz).1.2,
      ((hf.continuousOn.mono fun z hz => (hr_sub hz).1.1).comp continuousOn_snd fun _ hq => (by exact hq.2)).congr
        fun q hq => hg_eq q.1 q.2 hq.2,
      hcomp_cd, hfd_cont⟩

private lemma exists_relChartPert_c0_margin {E_par : Type*} [NormedAddCommGroup E_par] [NormedSpace ℝ E_par]
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U K₀ : Set (Euc 2)} (hU : IsOpen U) (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    {f : Euc 2 → M} (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ) (hcb_U : Metric.closedBall c (2 * ρ) ⊆ U)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : E_par × Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P) (hP0 : ∀ x, P (0, x) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : E_par, ‖p‖ < η → ∀ x ∈ K₀,
      dist (relChartPert e c hρ f (fun z => P (p, z)) x) (f x) < ε := by
  let g := relChartPertParam e c hρ f P
  have hg0 : ∀ x, g 0 x = f x := fun x => by
    dsimp only [g, relChartPertParam, relChartPert]; split_ifs with h
    · rw [hP0 x, smul_zero, add_zero, e.left_inv (hcb_src ⟨x, Metric.ball_subset_closedBall h, rfl⟩)]
    · rfl
  have hpt : ∀ a : Euc 2, ∃ r : ℝ, 0 < r ∧ (a ∈ K₀ → ∃ η : ℝ, 0 < η ∧
      ∀ p : E_par, ‖p‖ < η → ∀ x ∈ Metric.ball a r, dist (g p x) (f x) < ε) := by
    intro a
    by_cases ha : a ∈ K₀
    · obtain ⟨ηa, ra, hηa, hra, hra_U, _, hg_cont, _, _⟩ :=
        relChartPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hK₀U ha)
          (IsManifold.chart_mem_maximalAtlas (f a)) (mem_chart_source Euc4 (f a))
      have hd_cont : ContinuousOn (fun q : E_par × Euc 2 => dist (g q.1 q.2) (f q.2))
          (Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra) :=
        continuous_dist.comp_continuousOn
          (hg_cont.prodMk ((hf.continuousOn.mono hra_U).comp continuousOn_snd fun _ hq => hq.2))
      have hopen := hd_cont.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball) (isOpen_Iio (a := ε))
      have h0a : (0, a) ∈ (Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra) ∩
          (fun q : E_par × Euc 2 => dist (g q.1 q.2) (f q.2)) ⁻¹' {t | t < ε} :=
        ⟨⟨Metric.mem_ball_self hηa, Metric.mem_ball_self hra⟩, by change dist (g 0 a) (f a) < ε; rw [hg0 a, dist_self]; exact hε⟩
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen (0, a) h0a
      refine ⟨δ, hδ_pos, fun _ => ⟨δ, hδ_pos, fun p hp x hx => ?_⟩⟩
      have hpx : (p, x) ∈ Metric.ball ((0 : E_par), a) δ := by
        rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hx)
      exact (hδ_sub hpx).2
    · exact ⟨1, zero_lt_one, fun h => False.elim (ha h)⟩
  choose r hr_pos hr_spec using hpt
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK₀.elim_finite_subcover_image
    (fun a _ => Metric.isOpen_ball) (fun a ha => mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball_self (hr_pos a)⟩)
  by_cases hs_ne : s.Nonempty
  · have hη_ex : ∀ a : Euc 2, ∃ η : ℝ, 0 < η ∧ (a ∈ s → ∀ p : E_par, ‖p‖ < η →
        ∀ x ∈ Metric.ball a (r a), dist (g p x) (f x) < ε) := fun a => by
      by_cases has : a ∈ s
      · obtain ⟨η, hη, hs'⟩ := hr_spec a (hs_sub has); exact ⟨η, hη, fun _ => hs'⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (has h)⟩
    choose η_a hηa_pos hηa_spec using hη_ex
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨a, ha⟩; exact ⟨a, hs_fin.mem_toFinset.mpr ha⟩
    let η := sFin.inf' hsFin_ne η_a
    refine ⟨η, (Finset.lt_inf'_iff hsFin_ne).mpr fun a _ => hηa_pos a, fun p hp x hx => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, hxa⟩
    exact hηa_spec a has p (lt_of_lt_of_le hp (Finset.inf'_le η_a (hs_fin.mem_toFinset.mpr has))) x hxa
  · refine ⟨1, zero_lt_one, fun _ _ x hx => False.elim ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, _⟩; exact hs_ne ⟨a, has⟩

private lemma exists_relChartPert_immersion_margin {E_par : Type*} [NormedAddCommGroup E_par] [NormedSpace ℝ E_par]
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U K₀ : Set (Euc 2)} (hU : IsOpen U) (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    {f : Euc 2 → M} (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    (himm : ∀ x ∈ K₀, IsManifoldImmersionAt 2 4 f x)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ) (hcb_U : Metric.closedBall c (2 * ρ) ⊆ U)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : E_par × Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P) (hP0 : ∀ x, P (0, x) = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : E_par, ‖p‖ < η →
      (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (relDiscBump c hρ x) • P (p, x) ∈ e.target) →
      ∀ x ∈ K₀, IsManifoldImmersionAt 2 4 (relChartPert e c hρ f (fun z => P (p, z))) x := by
  let g := relChartPertParam e c hρ f P
  let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hgram : ∀ L : Euc 2 →L[ℝ] Euc4,
      Function.Injective L ↔ 0 < ‖L e0‖ ^ 2 * ‖L e1‖ ^ 2 - (⟪L e0, L e1⟫) ^ 2 := fun L => by
    constructor
    · intro hinj
      have hne0 : L e0 ≠ 0 := fun h => by
        have := (injective_iff_map_eq_zero _).mp hinj e0 h
        have h1 : (e0 : Euc 2) 0 = 1 := by simp [e0, EuclideanSpace.single]
        rw [this] at h1; norm_num at h1
      have hnot_par : ∀ t : ℝ, L e1 ≠ t • L e0 := fun t ht => by
        have h0 : L (e1 - t • e0) = 0 := by rw [map_sub, map_smul, ht, sub_self]
        have h1 := (injective_iff_map_eq_zero _).mp hinj _ h0
        have h2 := congrArg (fun v : Euc 2 => v 1) h1
        simp [e0, e1, EuclideanSpace.single] at h2
      let t₀ : ℝ := ⟪L e0, L e1⟫ / ‖L e0‖ ^ 2
      have hpos : 0 < ‖L e1 - t₀ • L e0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hnot_par t₀)))
      have hexp : ‖L e1 - t₀ • L e0‖ ^ 2 * ‖L e0‖ ^ 2 = ‖L e0‖ ^ 2 * ‖L e1‖ ^ 2 - (⟪L e0, L e1⟫) ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right, real_inner_comm]
        have hsq : ‖L e0‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hne0)).ne'
        dsimp [t₀]; field_simp [hsq]; ring
      nlinarith only [hpos, sq_pos_of_pos (norm_pos_iff.mpr hne0), hexp]
    · intro hpos
      rw [injective_iff_map_eq_zero]; intro u hu
      have hu_dec : u = u 0 • e0 + u 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1, EuclideanSpace.single]
      rw [hu_dec, map_add, map_smul, map_smul] at hu
      have h0 : ⟪L e0, u 0 • L e0 + u 1 • L e1⟫ = 0 := by rw [hu, inner_zero_right]
      have h1 : ⟪L e1, u 0 • L e0 + u 1 • L e1⟫ = 0 := by rw [hu, inner_zero_right]
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at h0 h1
      rw [real_inner_comm (L e0) (L e1)] at h1
      have hu0 : u 0 = 0 := by
        have : (‖L e0‖ ^ 2 * ‖L e1‖ ^ 2 - (⟪L e0, L e1⟫) ^ 2) * u 0 = 0 := by
          linear_combination ‖L e1‖ ^ 2 * h0 - ⟪L e0, L e1⟫ * h1
        exact (mul_eq_zero.mp this).resolve_left hpos.ne'
      have hu1 : u 1 = 0 := by
        have : (‖L e0‖ ^ 2 * ‖L e1‖ ^ 2 - (⟪L e0, L e1⟫) ^ 2) * u 1 = 0 := by
          linear_combination ‖L e0‖ ^ 2 * h1 - ⟪L e0, L e1⟫ * h0
        exact (mul_eq_zero.mp this).resolve_left hpos.ne'
      ext i; fin_cases i <;> assumption
  have hgram_cont : Continuous (fun L : Euc 2 →L[ℝ] Euc4 => ‖L e0‖ ^ 2 * ‖L e1‖ ^ 2 - (⟪L e0, L e1⟫) ^ 2) :=
    ((((ContinuousLinearMap.apply ℝ Euc4 e0).continuous.norm.pow 2).mul
      ((ContinuousLinearMap.apply ℝ Euc4 e1).continuous.norm.pow 2)).sub
      (((ContinuousLinearMap.apply ℝ Euc4 e0).continuous.inner (ContinuousLinearMap.apply ℝ Euc4 e1).continuous).pow 2))
  have hpt : ∀ a : Euc 2, ∃ r : ℝ, 0 < r ∧ (a ∈ K₀ → ∃ η : ℝ, 0 < η ∧
      ∀ p : E_par, ‖p‖ < η →
        (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (relDiscBump c hρ x) • P (p, x) ∈ e.target) →
        ∀ x ∈ Metric.ball a r, IsManifoldImmersionAt 2 4 (g p) x) := by
    intro a
    by_cases ha : a ∈ K₀
    · let ea := chartAt Euc4 (f a)
      have hea : ea ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas (f a)
      obtain ⟨ηa, ra, hηa, hra, hra_U, hsrc, _, _, hfd_cont⟩ :=
        relChartPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hK₀U ha) hea (mem_chart_source Euc4 (f a))
      have hopen := (hgram_cont.comp_continuousOn hfd_cont).isOpen_inter_preimage
        (Metric.isOpen_ball.prod Metric.isOpen_ball) (isOpen_Ioi (a := (0 : ℝ)))
      have hfd0 : fderiv ℝ (ea ∘ g 0) a = fderiv ℝ (ea ∘ f) a := by
        have hev : (ea ∘ g 0) =ᶠ[𝓝 a] (ea ∘ f) := Filter.Eventually.of_forall fun z => by
          dsimp only [g, relChartPertParam, relChartPert, Function.comp_apply]; split_ifs with h
          · rw [hP0 z, smul_zero, add_zero, e.left_inv (hcb_src ⟨z, Metric.ball_subset_closedBall h, rfl⟩)]
          · rfl
        exact hev.fderiv_eq
      have h0a_pos : 0 < ‖fderiv ℝ (ea ∘ g 0) a e0‖ ^ 2 * ‖fderiv ℝ (ea ∘ g 0) a e1‖ ^ 2 -
          (⟪fderiv ℝ (ea ∘ g 0) a e0, fderiv ℝ (ea ∘ g 0) a e1⟫) ^ 2 := by
        rw [hfd0]; exact (hgram _).mp (himm a ha)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen (0, a)
        ⟨⟨Metric.mem_ball_self hηa, Metric.mem_ball_self hra⟩, h0a_pos⟩
      refine ⟨δ, hδ_pos, fun _ => ⟨δ, hδ_pos, fun p hp htgt x hx => ?_⟩⟩
      have hpx : (p, x) ∈ Metric.ball ((0 : E_par), a) δ := by
        rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hx)
      have hmem := hδ_sub hpx
      have hg_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (g p) U :=
        (relChartPert_smooth hU hf he hρ hcb_U hcb_src (hP_sm.comp (contDiff_const.prodMk contDiff_id)) htgt).1
      exact (isManifoldImmersionAt_iff_chart (hg_sm.contMDiffAt (hU.mem_nhds (hra_U hmem.1.2))) hea
        (hsrc p hmem.1.1 x hmem.1.2)).mpr ((hgram _).mpr hmem.2)
    · exact ⟨1, zero_lt_one, fun h => False.elim (ha h)⟩
  choose r hr_pos hr_spec using hpt
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK₀.elim_finite_subcover_image
    (fun a _ => Metric.isOpen_ball) (fun a ha => mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball_self (hr_pos a)⟩)
  by_cases hs_ne : s.Nonempty
  · have hη_ex : ∀ a : Euc 2, ∃ η : ℝ, 0 < η ∧ (a ∈ s → ∀ p : E_par, ‖p‖ < η →
        (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (relDiscBump c hρ x) • P (p, x) ∈ e.target) →
        ∀ x ∈ Metric.ball a (r a), IsManifoldImmersionAt 2 4 (g p) x) := fun a => by
      by_cases has : a ∈ s
      · obtain ⟨η, hη, hs'⟩ := hr_spec a (hs_sub has); exact ⟨η, hη, fun _ => hs'⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (has h)⟩
    choose η_a hηa_pos hηa_spec using hη_ex
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨a, ha⟩; exact ⟨a, hs_fin.mem_toFinset.mpr ha⟩
    let η := sFin.inf' hsFin_ne η_a
    refine ⟨η, (Finset.lt_inf'_iff hsFin_ne).mpr fun a _ => hηa_pos a, fun p hp htgt x hx => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, hxa⟩
    exact hηa_spec a has p (lt_of_lt_of_le hp (Finset.inf'_le η_a (hs_fin.mem_toFinset.mpr has))) htgt x hxa
  · refine ⟨1, zero_lt_one, fun _ _ _ x hx => False.elim ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, _⟩; exact hs_ne ⟨a, has⟩

private lemma exists_relChartPert_local_inj_margin {E_par : Type*} [NormedAddCommGroup E_par] [NormedSpace ℝ E_par]
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U K₀ : Set (Euc 2)} (hU : IsOpen U) (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    {f : Euc 2 → M} (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    (himm : ∀ x ∈ K₀, IsManifoldImmersionAt 2 4 f x)
    {R_inj : ℝ} (hloc : ∀ x ∈ K₀, ∀ y ∈ K₀, dist x y ≤ R_inj → f x = f y → x = y)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ) (hcb_U : Metric.closedBall c (2 * ρ) ⊆ U)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : E_par × Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P) (hP0 : ∀ x, P (0, x) = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : E_par, ‖p‖ < η →
      ∀ x ∈ K₀, ∀ y ∈ K₀, dist x y ≤ R_inj →
        relChartPert e c hρ f (fun z => P (p, z)) x = relChartPert e c hρ f (fun z => P (p, z)) y → x = y := by
  let g := relChartPertParam e c hρ f P
  have hpt : ∀ a : Euc 2, ∃ r : ℝ, 0 < r ∧ (a ∈ K₀ → ∃ η : ℝ, 0 < η ∧
      ∀ p : E_par, ‖p‖ < η → ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r, g p x = g p y → x = y) := by
    intro a
    by_cases ha : a ∈ K₀
    · let ea := chartAt Euc4 (f a)
      have hea : ea ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas (f a)
      obtain ⟨ηa, ra, hηa, hra, _, _, _, hcd_joint, hfd_cont⟩ :=
        relChartPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hK₀U ha) hea (mem_chart_source Euc4 (f a))
      let L : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (ea ∘ f) a
      have hL_inj : Function.Injective L := himm a ha
      have hS_ne : (Metric.sphere (0 : Euc 2) 1).Nonempty :=
        ⟨EuclideanSpace.single (0 : Fin 2) 1, by simp [PiLp.norm_single]⟩
      obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere (0 : Euc 2) 1).exists_isMinOn hS_ne
        (continuous_norm.comp L.continuous).continuousOn
      have hm_pos : 0 < ‖L u₀‖ := norm_pos_iff.mpr fun h0 => by
        have hu0 : u₀ = 0 := (injective_iff_map_eq_zero _).mp hL_inj u₀ h0
        have h1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀S
        rw [hu0, norm_zero] at h1; norm_num at h1
      have hL_lb : ∀ u : Euc 2, ‖L u₀‖ * ‖u‖ ≤ ‖L u‖ := fun u => by
        by_cases hu : u = 0
        · subst hu; simp
        · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
          have hunit : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Euc 2) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
          have h1 : ‖L u₀‖ ≤ ‖L (‖u‖⁻¹ • u)‖ := hu₀_min hunit
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_eq_div, le_div_iff₀ hpos] at h1
          exact h1
      have hg0_fd : fderiv ℝ (ea ∘ g 0) a = L := by
        have hev : (ea ∘ g 0) =ᶠ[𝓝 a] (ea ∘ f) := Filter.Eventually.of_forall fun z => by
          dsimp only [g, relChartPertParam, relChartPert, Function.comp_apply]; split_ifs with h
          · rw [hP0 z, smul_zero, add_zero, e.left_inv (hcb_src ⟨z, Metric.ball_subset_closedBall h, rfl⟩)]
          · rfl
        exact hev.fderiv_eq
      have hopen_fd : IsOpen {q ∈ Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra |
          ‖fderiv ℝ (ea ∘ g q.1) q.2 - L‖ < ‖L u₀‖ / 2} :=
        (continuous_norm.comp_continuousOn (hfd_cont.sub continuousOn_const)).isOpen_inter_preimage
          (Metric.isOpen_ball.prod Metric.isOpen_ball) (isOpen_lt continuous_id continuous_const)
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_fd (0, a)
        ⟨⟨Metric.mem_ball_self hηa, Metric.mem_ball_self hra⟩, by rw [hg0_fd, sub_self, norm_zero]; positivity⟩
      refine ⟨r, hr_pos, fun _ => ⟨r, hr_pos, fun p hp x hx y hy hEq => ?_⟩⟩
      let H_p : Euc 2 → Euc4 := fun z => ea (g p z) - L z
      have hbox_open : IsOpen (Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra) :=
        Metric.isOpen_ball.prod Metric.isOpen_ball
      have hHp_diff : ∀ z ∈ Metric.ball a r, DifferentiableAt ℝ H_p z := fun z hz => by
        have hpz : (p, z) ∈ Metric.ball ((0 : E_par), a) r := by
          rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hz)
        have hqz := (hr_sub hpz).1
        have hcd_z : ContDiffAt ℝ ∞ (ea ∘ g p) z :=
          (hcd_joint.contDiffAt (hbox_open.mem_nhds hqz)).comp z
            (contDiffAt_const.prodMk contDiffAt_id)
        exact (hcd_z.differentiableAt (by simp)).sub L.differentiableAt
      have hHp_bd : ∀ z ∈ Metric.ball a r, ‖fderiv ℝ H_p z‖ ≤ ‖L u₀‖ / 2 := fun z hz => by
        have hpz : (p, z) ∈ Metric.ball ((0 : E_par), a) r := by
          rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hz)
        have hqz := hr_sub hpz
        have hcd_z : ContDiffAt ℝ ∞ (ea ∘ g p) z :=
          (hcd_joint.contDiffAt (hbox_open.mem_nhds hqz.1)).comp z
            (contDiffAt_const.prodMk contDiffAt_id)
        have hfd_Hp : fderiv ℝ H_p z = fderiv ℝ (ea ∘ g p) z - L :=
          ((hcd_z.differentiableAt (by simp)).hasFDerivAt.fun_sub L.hasFDerivAt).fderiv
        rw [hfd_Hp]; exact hqz.2.le
      have hmvt := (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le hHp_diff hHp_bd hy hx
      have hsub_eq : H_p x - H_p y = -(L (x - y)) := by dsimp only [H_p]; rw [hEq, map_sub]; abel
      rw [hsub_eq, norm_neg] at hmvt
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [hmvt, hL_lb (x - y), hm_pos, norm_nonneg (x - y)]))
    · exact ⟨1, zero_lt_one, fun h => False.elim (ha h)⟩
  choose r hr_pos hr_spec using hpt
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK₀.elim_finite_subcover_image
    (fun a _ => Metric.isOpen_ball) (fun a ha => mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball_self (half_pos (hr_pos a))⟩)
  by_cases hs_ne : s.Nonempty
  · have hη_ex : ∀ a : Euc 2, ∃ η : ℝ, 0 < η ∧ (a ∈ s → ∀ p : E_par, ‖p‖ < η →
        ∀ x ∈ Metric.ball a (r a), ∀ y ∈ Metric.ball a (r a), g p x = g p y → x = y) := fun a => by
      by_cases has : a ∈ s
      · obtain ⟨η, hη, hs'⟩ := hr_spec a (hs_sub has); exact ⟨η, hη, fun _ => hs'⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (has h)⟩
    choose η_a hηa_pos hηa_spec using hη_ex
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨a, ha⟩; exact ⟨a, hs_fin.mem_toFinset.mpr ha⟩
    let r_min : ℝ := (sFin.inf' hsFin_ne r) / 2
    have hrmin_pos : 0 < r_min := half_pos ((Finset.lt_inf'_iff hsFin_ne).mpr fun a _ => hr_pos a)
    let η_loc : ℝ := sFin.inf' hsFin_ne η_a
    have hηloc_pos : 0 < η_loc := (Finset.lt_inf'_iff hsFin_ne).mpr fun a _ => hηa_pos a
    let P_far : Set (Euc 2 × Euc 2) := {q ∈ K₀ ×ˢ K₀ | r_min ≤ dist q.1 q.2 ∧ dist q.1 q.2 ≤ R_inj}
    have hP_cpt : IsCompact P_far := (hK₀.prod hK₀).of_isClosed_subset
      ((hK₀.isClosed.prod hK₀.isClosed).inter ((isClosed_le continuous_const (continuous_fst.dist continuous_snd)).inter
        (isClosed_le (continuous_fst.dist continuous_snd) continuous_const))) (fun _ hq => hq.1)
    have hε_far : ∃ ε_far : ℝ, 0 < ε_far ∧ ∀ q ∈ P_far, ε_far ≤ dist (f q.1) (f q.2) := by
      by_cases hPne : P_far.Nonempty
      · have hd_cont : ContinuousOn (fun q : Euc 2 × Euc 2 => dist (f q.1) (f q.2)) P_far :=
          continuous_dist.comp_continuousOn
            (((hf.continuousOn.mono hK₀U).comp continuousOn_fst fun _ hq => (by exact hq.1.1)).prodMk
              ((hf.continuousOn.mono hK₀U).comp continuousOn_snd fun _ hq => (by exact hq.1.2)))
        obtain ⟨q₀, hq₀, hq₀_min⟩ := hP_cpt.exists_isMinOn hPne hd_cont
        refine ⟨dist (f q₀.1) (f q₀.2), dist_pos.mpr fun hEq => ?_, fun q hq => hq₀_min hq⟩
        have hxy := hloc q₀.1 hq₀.1.1 q₀.2 hq₀.1.2 hq₀.2.2 hEq
        have : dist q₀.1 q₀.2 = 0 := by rw [hxy, dist_self]
        linarith only [this, hq₀.2.1, hrmin_pos]
      · rw [Set.not_nonempty_iff_eq_empty] at hPne
        exact ⟨1, zero_lt_one, fun q hq => False.elim (by rw [hPne] at hq; exact hq)⟩
    obtain ⟨ε_far, hεfar_pos, hεfar_le⟩ := hε_far
    obtain ⟨η_c0, hηc0_pos, hηc0_spec⟩ :=
      exists_relChartPert_c0_margin hU hK₀ hK₀U hf he hρ hcb_U hcb_src hP_sm hP0 (by positivity : 0 < ε_far / 3)
    refine ⟨min η_loc η_c0, lt_min hηloc_pos hηc0_pos, fun p hp x hx y hy hxy_le hEq => ?_⟩
    by_cases hclose : dist x y < r_min
    · rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, hxa⟩
      have hra_le : r_min ≤ r a / 2 := by
        have := Finset.inf'_le r (hs_fin.mem_toFinset.mpr has); dsimp [r_min]; linarith
      have hx_in : x ∈ Metric.ball a (r a) := Metric.ball_subset_ball (by linarith [hr_pos a]) hxa
      have hy_in : y ∈ Metric.ball a (r a) := by
        rw [Metric.mem_ball] at hxa ⊢
        calc dist y a ≤ dist y x + dist x a := dist_triangle _ _ _
          _ = dist x y + dist x a := by rw [dist_comm y x]
          _ < r_min + r a / 2 := add_lt_add hclose hxa
          _ ≤ r a := by linarith
      exact hηa_spec a has p (lt_of_lt_of_le (lt_of_lt_of_le hp (min_le_left _ _)) (Finset.inf'_le η_a (hs_fin.mem_toFinset.mpr has))) x hx_in y hy_in hEq
    · push Not at hclose
      exfalso
      have hfar : ε_far ≤ dist (f x) (f y) := hεfar_le (x, y) ⟨⟨hx, hy⟩, hclose, hxy_le⟩
      have h1 : dist (g p x) (f x) < ε_far / 3 := hηc0_spec p (lt_of_lt_of_le hp (min_le_right _ _)) x hx
      have h2 : dist (g p y) (f y) < ε_far / 3 := hηc0_spec p (lt_of_lt_of_le hp (min_le_right _ _)) y hy
      change g p x = g p y at hEq
      have htri : dist (f x) (f y) ≤ dist (f x) (g p x) + dist (g p y) (f y) := by
        rw [← hEq]; exact dist_triangle _ _ _
      rw [dist_comm (f x) (g p x)] at htri
      linarith only [hfar, h1, h2, htri, hεfar_pos]
  · refine ⟨1, zero_lt_one, fun _ _ x hx _ _ _ _ => False.elim ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, _⟩; exact hs_ne ⟨a, has⟩

lemma det_ne_zero_of_bijective4D {L : Euc4 →L[ℝ] Euc4} (h : Function.Bijective L) :
    LinearMap.det L.toLinearMap ≠ 0 := by
  let e : Euc4 ≃L[ℝ] Euc4 :=
    ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)
  have hcomp : e.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by
    apply LinearMap.ext; intro v; exact e.symm_apply_apply v
  have hdet := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  exact right_ne_zero_of_mul_eq_one hdet

lemma bijective_of_det_ne_zero4D {L : Euc4 →L[ℝ] Euc4}
    (h : LinearMap.det L.toLinearMap ≠ 0) : Function.Bijective L := by
  have hu : IsUnit (L.toLinearMap : Module.End ℝ Euc4) :=
    (LinearMap.isUnit_iff_isUnit_det L.toLinearMap).mpr (isUnit_iff_ne_zero.mpr h)
  let invL : Euc4 →ₗ[ℝ] Euc4 := (hu.unit⁻¹ : (Module.End ℝ Euc4)ˣ).val
  have hmul : invL.comp L.toLinearMap = LinearMap.id := hu.unit.inv_mul
  have hinj : Function.Injective L := fun a b hab => by
    have h1 := congrArg invL hab
    have ha : invL (L a) = a := LinearMap.congr_fun hmul a
    have hb : invL (L b) = b := LinearMap.congr_fun hmul b
    rwa [ha, hb] at h1
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma exists_relChartPert_transverse_margin_self {E_par : Type*} [NormedAddCommGroup E_par] [NormedSpace ℝ E_par]
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U B₁ B₂ : Set (Euc 2)} (hU : IsOpen U) (hB₁ : IsCompact B₁) (hB₂ : IsCompact B₂)
    (hB₁U : B₁ ⊆ U) (hB₂U : B₂ ⊆ U)
    {f : Euc 2 → M} (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    (htr : ∀ x ∈ B₁, ∀ y ∈ B₂, IsManifoldTransverseAt 4 f f x y)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ) (hcb_U : Metric.closedBall c (2 * ρ) ⊆ U)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : E_par × Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P) (hP0 : ∀ x, P (0, x) = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : E_par, ‖p‖ < η →
      (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (relDiscBump c hρ x) • P (p, x) ∈ e.target) →
      ∀ x ∈ B₁, ∀ y ∈ B₂, IsManifoldTransverseAt 4
        (relChartPert e c hρ f (fun z => P (p, z)))
        (relChartPert e c hρ f (fun z => P (p, z))) x y := by
  let g := relChartPertParam e c hρ f P
  have hg0 : ∀ z, g 0 z = f z := fun z => by
    dsimp only [g, relChartPertParam, relChartPert]; split_ifs with h
    · rw [hP0 z, smul_zero, add_zero, e.left_inv (hcb_src ⟨z, Metric.ball_subset_closedBall h, rfl⟩)]
    · rfl
  have hdet_cont : Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
    have hEq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
        fun L => Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap) := funext fun L => (LinearMap.det_toMatrix _ L.toLinearMap).symm
    rw [hEq]
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    have hentry : (fun L : Euc4 →L[ℝ] Euc4 =>
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap i j) =
        fun L => L (EuclideanSpace.basisFun (Fin 4) ℝ j) i := funext fun L => by
      simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
    rw [hentry]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.basisFun (Fin 4) ℝ j)).continuous
  have hpt : ∀ ab : Euc 2 × Euc 2, ∃ r : ℝ, 0 < r ∧ (ab ∈ B₁ ×ˢ B₂ → ∃ η : ℝ, 0 < η ∧
      ∀ p : E_par, ‖p‖ < η →
        (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (relDiscBump c hρ x) • P (p, x) ∈ e.target) →
        ∀ xy ∈ Metric.ball ab r, IsManifoldTransverseAt 4 (g p) (g p) xy.1 xy.2) := by
    rintro ⟨a, b⟩
    by_cases hab : (a, b) ∈ B₁ ×ˢ B₂
    · by_cases hEq : f a = f b
      · let ea := chartAt Euc4 (f a)
        have hea : ea ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas (f a)
        obtain ⟨η₁, r₁, hη₁, hr₁, hr₁_U, hsrc₁, _, _, hfd₁⟩ :=
          relChartPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hB₁U hab.1) hea (mem_chart_source Euc4 (f a))
        obtain ⟨η₂, r₂, hη₂, hr₂, hr₂_U, hsrc₂, _, _, hfd₂⟩ :=
          relChartPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hB₂U hab.2) hea (hEq ▸ mem_chart_source Euc4 (f a))
        let η₀ := min η₁ η₂; let r₀ := min r₁ r₂
        have hη₀ : 0 < η₀ := lt_min hη₁ hη₂; have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
        let W := Metric.ball (0 : E_par) η₀ ×ˢ (Metric.ball a r₀ ×ˢ Metric.ball b r₀)
        have hW_open : IsOpen W := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
        let Φ_fd : E_par × Euc 2 → (Euc 2 →L[ℝ] Euc4) :=
          fun q => fderiv ℝ (ea ∘ relChartPertParam e c hρ f P q.1) q.2
        let L_tr : E_par × (Euc 2 × Euc 2) → (Euc4 →L[ℝ] Euc4) := fun q =>
          (Φ_fd (q.1, q.2.1)).comp (projLeft (rfl : 2 + 2 = 4)) +
          (Φ_fd (q.1, q.2.2)).comp (projRight (rfl : 2 + 2 = 4))
        have hL_cont : ContinuousOn L_tr W := by
          have hproj1 : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.1)) W :=
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          have hproj2 : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.2)) W :=
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
          have h1 : ContinuousOn (Φ_fd ∘ fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.1)) W :=
            hfd₁.comp hproj1
              fun _ hq => ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1, Metric.ball_subset_ball (min_le_left _ _) hq.2.1⟩
          have h2 : ContinuousOn (Φ_fd ∘ fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.2)) W :=
            hfd₂.comp hproj2
              fun _ hq => ⟨Metric.ball_subset_ball (min_le_right _ _) hq.1, Metric.ball_subset_ball (min_le_right _ _) hq.2.2⟩
          exact (((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip (projLeft (rfl : 2 + 2 = 4))).continuous.comp_continuousOn h1).add
            (((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip (projRight (rfl : 2 + 2 = 4))).continuous.comp_continuousOn h2)
        have hopen := (hdet_cont.comp_continuousOn hL_cont).isOpen_inter_preimage hW_open (isOpen_ne (x := (0 : ℝ)))
        have h0_ne : LinearMap.det (L_tr (0, (a, b))).toLinearMap ≠ 0 := by
          have hEq_f : ea ∘ g 0 = ea ∘ f := funext fun z => congrArg ea (hg0 z)
          have hfd_a : fderiv ℝ (ea ∘ g 0) a = fderiv ℝ (ea ∘ f) a := by rw [hEq_f]
          have hfd_b : fderiv ℝ (ea ∘ g 0) b = fderiv ℝ (ea ∘ f) b := by rw [hEq_f]
          have hspan : LinearMap.range (fderiv ℝ (ea ∘ f) a).toLinearMap ⊔
              LinearMap.range (fderiv ℝ (ea ∘ f) b).toLinearMap = ⊤ := htr a hab.1 b hab.2 hEq
          have hsurj : Function.Surjective (L_tr (0, (a, b))).toLinearMap := by
            intro w
            have hw : w ∈ LinearMap.range (fderiv ℝ (ea ∘ f) a).toLinearMap ⊔
                LinearMap.range (fderiv ℝ (ea ∘ f) b).toLinearMap := by
              rw [hspan]; trivial
            rcases Submodule.mem_sup.mp hw with ⟨y₁, ⟨u₁, rfl⟩, y₂, ⟨u₂, rfl⟩, rfl⟩
            refine ⟨prodEucEquiv (rfl : 2 + 2 = 4) (u₁, u₂), ?_⟩
            change fderiv ℝ (ea ∘ g 0) a (projLeft (rfl : 2 + 2 = 4) (prodEucEquiv (rfl : 2 + 2 = 4) (u₁, u₂))) +
              fderiv ℝ (ea ∘ g 0) b (projRight (rfl : 2 + 2 = 4) (prodEucEquiv (rfl : 2 + 2 = 4) (u₁, u₂))) =
              fderiv ℝ (ea ∘ f) a u₁ + fderiv ℝ (ea ∘ f) b u₂
            simp [hfd_a, hfd_b]
          exact det_ne_zero_of_bijective4D
            ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen (0, (a, b))
          ⟨⟨Metric.mem_ball_self hη₀, Metric.mem_ball_self hr₀, Metric.mem_ball_self hr₀⟩, h0_ne⟩
        refine ⟨δ, hδ_pos, fun _ => ⟨δ, hδ_pos, fun p hp htgt xy hxy hgp_eq => ?_⟩⟩
        have hpxy : (p, xy) ∈ Metric.ball ((0 : E_par), (a, b)) δ := by
          rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hxy)
        have hmem := hδ_sub hpxy
        have hbij := bijective_of_det_ne_zero4D hmem.2
        have hspan_ea : LinearMap.range (fderiv ℝ (ea ∘ g p) xy.1).toLinearMap ⊔
            LinearMap.range (fderiv ℝ (ea ∘ g p) xy.2).toLinearMap = ⊤ := by
          rw [eq_top_iff]; intro w _
          obtain ⟨z, hz⟩ := hbij.2 w
          rw [← hz]; exact Submodule.add_mem_sup ⟨projLeft (rfl : 2 + 2 = 4) z, rfl⟩ ⟨projRight (rfl : 2 + 2 = 4) z, rfl⟩
        have hgp_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (g p) U :=
          (relChartPert_smooth hU hf he hρ hcb_U hcb_src (hP_sm.comp (contDiff_const.prodMk contDiff_id)) htgt).1
        have h1_src := hsrc₁ p (Metric.ball_subset_ball (min_le_left _ _) hmem.1.1) xy.1 (Metric.ball_subset_ball (min_le_left _ _) hmem.1.2.1)
        have h2_src := hsrc₂ p (Metric.ball_subset_ball (min_le_right _ _) hmem.1.1) xy.2 (Metric.ball_subset_ball (min_le_right _ _) hmem.1.2.2)
        have htr_ea : IsTransverseAt (ea ∘ g p) (ea ∘ g p) xy.1 xy.2 := fun _ => hspan_ea
        exact (isManifoldTransverseAt_iff_chart (hgp_sm.contMDiffAt (hU.mem_nhds (hr₁_U (Metric.ball_subset_ball (min_le_left _ _) hmem.1.2.1))))
          (hgp_sm.contMDiffAt (hU.mem_nhds (hr₂_U (Metric.ball_subset_ball (min_le_right _ _) hmem.1.2.2)))) hea h1_src h2_src).mpr htr_ea hgp_eq
      · -- Case 2: `f a ≠ f b` — stay disjoint nearby!
        obtain ⟨η₁, r₁, hη₁, hr₁, _, _, hg₁_cont, _, _⟩ :=
          relChartPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hB₁U hab.1)
            (IsManifold.chart_mem_maximalAtlas (f a)) (mem_chart_source Euc4 (f a))
        obtain ⟨η₂, r₂, hη₂, hr₂, _, _, hg₂_cont, _, _⟩ :=
          relChartPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hB₂U hab.2)
            (IsManifold.chart_mem_maximalAtlas (f b)) (mem_chart_source Euc4 (f b))
        let η₀ := min η₁ η₂; let r₀ := min r₁ r₂
        have hη₀ : 0 < η₀ := lt_min hη₁ hη₂; have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
        let W := Metric.ball (0 : E_par) η₀ ×ˢ (Metric.ball a r₀ ×ˢ Metric.ball b r₀)
        have hd_cont : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) => dist (g q.1 q.2.1) (g q.1 q.2.2)) W := by
          have hproj1 : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.1)) W :=
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          have hproj2 : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.2)) W :=
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
          exact continuous_dist.comp_continuousOn
            ((hg₁_cont.comp hproj1
              fun _ hq => ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1, Metric.ball_subset_ball (min_le_left _ _) hq.2.1⟩).prodMk
            (hg₂_cont.comp hproj2
              fun _ hq => ⟨Metric.ball_subset_ball (min_le_right _ _) hq.1, Metric.ball_subset_ball (min_le_right _ _) hq.2.2⟩))
        have hopen := hd_cont.isOpen_inter_preimage (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball))
          (isOpen_Ioi (a := (0 : ℝ)))
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen (0, (a, b))
          ⟨⟨Metric.mem_ball_self hη₀, Metric.mem_ball_self hr₀, Metric.mem_ball_self hr₀⟩, by
            change 0 < dist (g 0 a) (g 0 b); rw [hg0, hg0]; exact dist_pos.mpr hEq⟩
        refine ⟨δ, hδ_pos, fun _ => ⟨δ, hδ_pos, fun p hp _ xy hxy hgp_eq => False.elim ?_⟩⟩
        have hpxy : (p, xy) ∈ Metric.ball ((0 : E_par), (a, b)) δ := by
          rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hxy)
        have hpos : 0 < dist (g p xy.1) (g p xy.2) := (hδ_sub hpxy).2
        rw [hgp_eq, dist_self] at hpos; exact lt_irrefl _ hpos
    · exact ⟨1, zero_lt_one, fun h => False.elim (hab h)⟩
  choose r hr_pos hr_spec using hpt
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (hB₁.prod hB₂).elim_finite_subcover_image
    (fun ab _ => Metric.isOpen_ball) (fun ab hab => mem_iUnion₂.mpr ⟨ab, hab, Metric.mem_ball_self (hr_pos ab)⟩)
  by_cases hs_ne : s.Nonempty
  · have hη_ex : ∀ ab : Euc 2 × Euc 2, ∃ η : ℝ, 0 < η ∧ (ab ∈ s → ∀ p : E_par, ‖p‖ < η →
        (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (relDiscBump c hρ x) • P (p, x) ∈ e.target) →
        ∀ xy ∈ Metric.ball ab (r ab), IsManifoldTransverseAt 4 (g p) (g p) xy.1 xy.2) := fun ab => by
      by_cases has : ab ∈ s
      · obtain ⟨η, hη, hs'⟩ := hr_spec ab (hs_sub has); exact ⟨η, hη, fun _ => hs'⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (has h)⟩
    choose η_a hηa_pos hηa_spec using hη_ex
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨ab, hab⟩; exact ⟨ab, hs_fin.mem_toFinset.mpr hab⟩
    let η := sFin.inf' hsFin_ne η_a
    refine ⟨η, (Finset.lt_inf'_iff hsFin_ne).mpr fun ab _ => hηa_pos ab, fun p hp htgt x hx y hy => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov (show (x, y) ∈ B₁ ×ˢ B₂ from ⟨hx, hy⟩)) with ⟨ab, hab, hxy⟩
    exact hηa_spec ab hab p (lt_of_lt_of_le hp (Finset.inf'_le η_a (hs_fin.mem_toFinset.mpr hab))) htgt (x, y) hxy
  · refine ⟨1, zero_lt_one, fun _ _ _ x hx y hy => False.elim ?_⟩
    rcases mem_iUnion₂.mp (hs_cov (show (x, y) ∈ B₁ ×ˢ B₂ from ⟨hx, hy⟩)) with ⟨ab, hab, _⟩; exact hs_ne ⟨ab, hab⟩

private lemma exists_relChartPert_transverse_margin_fixed {E_par : Type*} [NormedAddCommGroup E_par] [NormedSpace ℝ E_par]
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U B₁ : Set (Euc 2)} (hU : IsOpen U) (hB₁ : IsCompact B₁) (hB₁U : B₁ ⊆ U)
    {f : Euc 2 → M} (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    {S : Euc 2 → M} (hS_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ S)
    (htr : ∀ x ∈ B₁, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 f S x y)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ) (hcb_U : Metric.closedBall c (2 * ρ) ⊆ U)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : E_par × Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P) (hP0 : ∀ x, P (0, x) = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : E_par, ‖p‖ < η →
      (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (relDiscBump c hρ x) • P (p, x) ∈ e.target) →
      ∀ x ∈ B₁, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 (relChartPert e c hρ f (fun z => P (p, z))) S x y := by
  let g := relChartPertParam e c hρ f P
  have hg0 : ∀ z, g 0 z = f z := fun z => by
    dsimp only [g, relChartPertParam, relChartPert]; split_ifs with h
    · rw [hP0 z, smul_zero, add_zero, e.left_inv (hcb_src ⟨z, Metric.ball_subset_closedBall h, rfl⟩)]
    · rfl
  have hdet_cont : Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
    have hEq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
        fun L => Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap) := funext fun L => (LinearMap.det_toMatrix _ L.toLinearMap).symm
    rw [hEq]
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    have hentry : (fun L : Euc4 →L[ℝ] Euc4 =>
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap i j) =
        fun L => L (EuclideanSpace.basisFun (Fin 4) ℝ j) i := funext fun L => by
      simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
    rw [hentry]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.basisFun (Fin 4) ℝ j)).continuous
  let B₂ : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1
  have hB₂ : IsCompact B₂ := isCompact_closedBall 0 1
  have hpt : ∀ ab : Euc 2 × Euc 2, ∃ r : ℝ, 0 < r ∧ (ab ∈ B₁ ×ˢ B₂ → ∃ η : ℝ, 0 < η ∧
      ∀ p : E_par, ‖p‖ < η →
        (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (relDiscBump c hρ x) • P (p, x) ∈ e.target) →
        ∀ xy ∈ Metric.ball ab r, IsManifoldTransverseAt 4 (g p) S xy.1 xy.2) := by
    rintro ⟨a, b⟩
    by_cases hab : (a, b) ∈ B₁ ×ˢ B₂
    · by_cases hEq : f a = S b
      · let ea := chartAt Euc4 (f a)
        have hea : ea ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas (f a)
        obtain ⟨η₁, r₁, hη₁, hr₁, hr₁_U, hsrc₁, _, _, hfd₁⟩ :=
          relChartPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hB₁U hab.1) hea (mem_chart_source Euc4 (f a))
        have hS_open : IsOpen (S ⁻¹' ea.source) := ea.open_source.preimage hS_sm.continuous
        obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp hS_open b (show S b ∈ ea.source from hEq ▸ mem_chart_source Euc4 (f a))
        have hS_cd : ContDiffOn ℝ ∞ (ea ∘ S) (Metric.ball b r₂) :=
          contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas hea).comp hS_sm.contMDiffOn fun z hz => hr₂_sub hz)
        have hfd₂ : ContinuousOn (fun y => fderiv ℝ (ea ∘ S) y) (Metric.ball b r₂) :=
          hS_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
        let r₀ := min r₁ r₂
        have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
        let W := Metric.ball (0 : E_par) η₁ ×ˢ (Metric.ball a r₀ ×ˢ Metric.ball b r₀)
        let Φ_fd : E_par × Euc 2 → (Euc 2 →L[ℝ] Euc4) :=
          fun q => fderiv ℝ (ea ∘ relChartPertParam e c hρ f P q.1) q.2
        let L_tr : E_par × (Euc 2 × Euc 2) → (Euc4 →L[ℝ] Euc4) := fun q =>
          (Φ_fd (q.1, q.2.1)).comp (projLeft (rfl : 2 + 2 = 4)) +
          (fderiv ℝ (ea ∘ S) q.2.2).comp (projRight (rfl : 2 + 2 = 4))
        have hL_cont : ContinuousOn L_tr W := by
          have hproj1 : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.1)) W :=
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          have hproj2 : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) => q.2.2) W :=
            (continuous_snd.comp continuous_snd).continuousOn
          have h1 : ContinuousOn (Φ_fd ∘ fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.1)) W :=
            hfd₁.comp hproj1
              fun _ hq => ⟨hq.1, Metric.ball_subset_ball (min_le_left _ _) hq.2.1⟩
          have h2 : ContinuousOn ((fun y => fderiv ℝ (ea ∘ S) y) ∘ fun q : E_par × (Euc 2 × Euc 2) => q.2.2) W :=
            hfd₂.comp hproj2
              fun _ hq => Metric.ball_subset_ball (min_le_right _ _) hq.2.2
          exact (((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip (projLeft (rfl : 2 + 2 = 4))).continuous.comp_continuousOn h1).add
            (((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip (projRight (rfl : 2 + 2 = 4))).continuous.comp_continuousOn h2)
        have hopen := (hdet_cont.comp_continuousOn hL_cont).isOpen_inter_preimage
          (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)) (isOpen_ne (x := (0 : ℝ)))
        have h0_ne : LinearMap.det (L_tr (0, (a, b))).toLinearMap ≠ 0 := by
          have hEq_f : ea ∘ g 0 = ea ∘ f := funext fun z => congrArg ea (hg0 z)
          have hfd_a : fderiv ℝ (ea ∘ g 0) a = fderiv ℝ (ea ∘ f) a := by rw [hEq_f]
          have hspan : LinearMap.range (fderiv ℝ (ea ∘ f) a).toLinearMap ⊔
              LinearMap.range (fderiv ℝ (ea ∘ S) b).toLinearMap = ⊤ := htr a hab.1 b hab.2 hEq
          have hsurj : Function.Surjective (L_tr (0, (a, b))).toLinearMap := by
            intro w
            have hw : w ∈ LinearMap.range (fderiv ℝ (ea ∘ f) a).toLinearMap ⊔
                LinearMap.range (fderiv ℝ (ea ∘ S) b).toLinearMap := by rw [hspan]; trivial
            rcases Submodule.mem_sup.mp hw with ⟨y₁, ⟨u₁, rfl⟩, y₂, ⟨u₂, rfl⟩, rfl⟩
            refine ⟨prodEucEquiv (rfl : 2 + 2 = 4) (u₁, u₂), ?_⟩
            change fderiv ℝ (ea ∘ g 0) a (projLeft (rfl : 2 + 2 = 4) (prodEucEquiv (rfl : 2 + 2 = 4) (u₁, u₂))) +
              fderiv ℝ (ea ∘ S) b (projRight (rfl : 2 + 2 = 4) (prodEucEquiv (rfl : 2 + 2 = 4) (u₁, u₂))) =
              fderiv ℝ (ea ∘ f) a u₁ + fderiv ℝ (ea ∘ S) b u₂
            simp [hfd_a]
          exact det_ne_zero_of_bijective4D ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen (0, (a, b))
          ⟨⟨Metric.mem_ball_self hη₁, Metric.mem_ball_self hr₀, Metric.mem_ball_self hr₀⟩, h0_ne⟩
        refine ⟨δ, hδ_pos, fun _ => ⟨δ, hδ_pos, fun p hp htgt xy hxy hgp_eq => ?_⟩⟩
        have hpxy : (p, xy) ∈ Metric.ball ((0 : E_par), (a, b)) δ := by
          rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hxy)
        have hmem := hδ_sub hpxy
        have hbij := bijective_of_det_ne_zero4D hmem.2
        have hspan_ea : LinearMap.range (fderiv ℝ (ea ∘ g p) xy.1).toLinearMap ⊔
            LinearMap.range (fderiv ℝ (ea ∘ S) xy.2).toLinearMap = ⊤ := by
          rw [eq_top_iff]; intro w _
          obtain ⟨z, hz⟩ := hbij.2 w
          rw [← hz]; exact Submodule.add_mem_sup ⟨projLeft (rfl : 2 + 2 = 4) z, rfl⟩ ⟨projRight (rfl : 2 + 2 = 4) z, rfl⟩
        have hgp_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (g p) U :=
          (relChartPert_smooth hU hf he hρ hcb_U hcb_src (hP_sm.comp (contDiff_const.prodMk contDiff_id)) htgt).1
        have h1_src := hsrc₁ p hmem.1.1 xy.1 (Metric.ball_subset_ball (min_le_left _ _) hmem.1.2.1)
        have h2_src := hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) hmem.1.2.2)
        have htr_ea : IsTransverseAt (ea ∘ g p) (ea ∘ S) xy.1 xy.2 := fun _ => hspan_ea
        exact (isManifoldTransverseAt_iff_chart (hgp_sm.contMDiffAt (hU.mem_nhds (hr₁_U (Metric.ball_subset_ball (min_le_left _ _) hmem.1.2.1))))
          hS_sm.contMDiffAt hea h1_src h2_src).mpr htr_ea hgp_eq
      · obtain ⟨η₁, r₁, hη₁, hr₁, _, _, hg₁_cont, _, _⟩ :=
          relChartPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hB₁U hab.1)
            (IsManifold.chart_mem_maximalAtlas (f a)) (mem_chart_source Euc4 (f a))
        let W := Metric.ball (0 : E_par) η₁ ×ˢ (Metric.ball a r₁ ×ˢ (Set.univ : Set (Euc 2)))
        have hd_cont : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) => dist (g q.1 q.2.1) (S q.2.2)) W := by
          have hproj1 : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.1)) W :=
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          exact continuous_dist.comp_continuousOn
            ((hg₁_cont.comp hproj1 fun _ hq => ⟨hq.1, hq.2.1⟩).prodMk
              (hS_sm.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn)
        have hopen := hd_cont.isOpen_inter_preimage
          (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod isOpen_univ)) (isOpen_Ioi (a := (0 : ℝ)))
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen (0, (a, b))
          ⟨⟨Metric.mem_ball_self hη₁, Metric.mem_ball_self hr₁, trivial⟩, by change 0 < dist (g 0 a) (S b); rw [hg0]; exact dist_pos.mpr hEq⟩
        refine ⟨δ, hδ_pos, fun _ => ⟨δ, hδ_pos, fun p hp _ xy hxy hgp_eq => False.elim ?_⟩⟩
        have hpxy : (p, xy) ∈ Metric.ball ((0 : E_par), (a, b)) δ := by
          rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hxy)
        have hpos : 0 < dist (g p xy.1) (S xy.2) := (hδ_sub hpxy).2
        rw [hgp_eq, dist_self] at hpos; exact lt_irrefl _ hpos
    · exact ⟨1, zero_lt_one, fun h => False.elim (hab h)⟩
  choose r hr_pos hr_spec using hpt
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (hB₁.prod hB₂).elim_finite_subcover_image
    (fun ab _ => Metric.isOpen_ball) (fun ab hab => mem_iUnion₂.mpr ⟨ab, hab, Metric.mem_ball_self (hr_pos ab)⟩)
  by_cases hs_ne : s.Nonempty
  · have hη_ex : ∀ ab : Euc 2 × Euc 2, ∃ η : ℝ, 0 < η ∧ (ab ∈ s → ∀ p : E_par, ‖p‖ < η →
        (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (relDiscBump c hρ x) • P (p, x) ∈ e.target) →
        ∀ xy ∈ Metric.ball ab (r ab), IsManifoldTransverseAt 4 (g p) S xy.1 xy.2) := fun ab => by
      by_cases has : ab ∈ s
      · obtain ⟨η, hη, hs'⟩ := hr_spec ab (hs_sub has); exact ⟨η, hη, fun _ => hs'⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (has h)⟩
    choose η_a hηa_pos hηa_spec using hη_ex
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨ab, hab⟩; exact ⟨ab, hs_fin.mem_toFinset.mpr hab⟩
    let η := sFin.inf' hsFin_ne η_a
    refine ⟨η, (Finset.lt_inf'_iff hsFin_ne).mpr fun ab _ => hηa_pos ab, fun p hp htgt x hx y hy => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov (show (x, y) ∈ B₁ ×ˢ B₂ from ⟨hx, hy⟩)) with ⟨ab, hab, hxy⟩
    exact hηa_spec ab hab p (lt_of_lt_of_le hp (Finset.inf'_le η_a (hs_fin.mem_toFinset.mpr hab))) htgt (x, y) hxy
  · refine ⟨1, zero_lt_one, fun _ _ _ x hx y hy => False.elim ?_⟩
    rcases mem_iUnion₂.mp (hs_cov (show (x, y) ∈ B₁ ×ˢ B₂ from ⟨hx, hy⟩)) with ⟨ab, hab, _⟩; exact hs_ne ⟨ab, hab⟩

private lemma isManifoldTransverseAt_symm {m m₁ m₂ : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] {α : Euc m₁ → M} {β : Euc m₂ → M} {x : Euc m₁} {y : Euc m₂}
    (h : IsManifoldTransverseAt m α β x y) : IsManifoldTransverseAt m β α y x := by
  intro hEq
  have h1 := h hEq.symm
  dsimp only [IsManifoldTransverseAt] at h1 ⊢
  rw [hEq, sup_comm]
  exact h1

private lemma exists_rel_immersion_step_2_4
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r₁ r₂ : ℝ} (_hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < 1)
    {V : Set (Euc 2)} (hV : IsOpen V) (hD2V : Metric.closedBall (0 : Euc 2) 1 ⊆ V)
    {f₀ : Euc 2 → M} (hf₀ : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f₀ V)
    (hf₀_col_imm : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, r₁ ≤ ‖x‖ → IsManifoldImmersionAt 2 4 f₀ x)
    (hf₀_col_inj : Set.InjOn f₀ {x : Euc 2 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ 1})
    {ε_half : ℝ} (hε : 0 < ε_half) :
    ∃ f_imm : Euc 2 → M,
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_imm V ∧
      (∀ x, r₂ ≤ ‖x‖ → f_imm x = f₀ x) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, dist (f_imm x) (f₀ x) < ε_half) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldImmersionAt 2 4 f_imm x) ∧
      (∀ x ∈ {z : Euc 2 | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, ∀ y ∈ {z : Euc 2 | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ 1},
        dist x y ≤ 3 → f_imm x = f_imm y → x = y) := by
  classical
  let D1 : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1
  let Kr1 : Set (Euc 2) := Metric.closedBall (0 : Euc 2) r₁
  let A_col : Set (Euc 2) := {x : Euc 2 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hD1_cpt : IsCompact D1 := isCompact_closedBall 0 1
  have hKr1_cpt : IsCompact Kr1 := isCompact_closedBall 0 r₁
  have hAcol_cl : IsClosed A_col :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hAcol_sub : A_col ⊆ D1 := fun x hx => mem_closedBall_zero_iff.mpr hx.2
  have hAcol_cpt : IsCompact A_col := hD1_cpt.of_isClosed_subset hAcol_cl hAcol_sub
  have hcov1 : ∀ x : Euc 2, ∃ ρ : ℝ, 0 < ρ ∧ (x ∈ Kr1 →
      Metric.closedBall x (2 * ρ) ⊆ Metric.ball (0 : Euc 2) r₂ ∧
      f₀ '' Metric.closedBall x (2 * ρ) ⊆ (chartAt Euc4 (f₀ x)).source) := fun x => by
    by_cases hx : x ∈ Kr1
    · let ex := chartAt Euc4 (f₀ x)
      have hopen : IsOpen (Metric.ball (0 : Euc 2) r₂ ∩ f₀ ⁻¹' ex.source) :=
        (hf₀.continuousOn.mono fun z hz => hD2V (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₂.le hz))).isOpen_inter_preimage
          Metric.isOpen_ball ex.open_source
      have hx_in : x ∈ Metric.ball (0 : Euc 2) r₂ ∩ f₀ ⁻¹' ex.source :=
        ⟨Metric.closedBall_subset_ball hr₁₂ hx, mem_chart_source Euc4 (f₀ x)⟩
      obtain ⟨rad, hrad, hsub⟩ := Metric.isOpen_iff.mp hopen x hx_in
      refine ⟨rad / 3, by positivity, fun _ => ⟨fun z hz => (hsub (Metric.closedBall_subset_ball (by linarith) hz)).1, ?_⟩⟩
      rintro _ ⟨z, hz, rfl⟩; exact (hsub (Metric.closedBall_subset_ball (by linarith) hz)).2
    · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
  choose ρ₁_pt hρ₁_pt_pos hρ₁_pt_spec using hcov1
  obtain ⟨s₁, hs₁_sub, hs₁_fin, hs₁_cov⟩ := hKr1_cpt.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hρ₁_pt_pos x)⟩)
  let s₁List := hs₁_fin.toFinset.toList
  let m : ℕ := s₁List.length
  let c₁ : Fin m → Euc 2 := fun i => s₁List.get i
  have hc₁_mem : ∀ i : Fin m, c₁ i ∈ Kr1 := fun i =>
    hs₁_sub (hs₁_fin.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem _ i)))
  let ρ₁ : Fin m → ℝ := fun i => ρ₁_pt (c₁ i)
  have hρ₁_pos : ∀ i : Fin m, 0 < ρ₁ i := fun i => hρ₁_pt_pos (c₁ i)
  let e₁ : Fin m → OpenPartialHomeomorph M Euc4 := fun i => chartAt Euc4 (f₀ (c₁ i))
  have he₁_max : ∀ i : Fin m, e₁ i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := fun i =>
    IsManifold.chart_mem_maximalAtlas (f₀ (c₁ i))
  have hcb₁_b2 : ∀ i : Fin m, Metric.closedBall (c₁ i) (2 * ρ₁ i) ⊆ Metric.ball (0 : Euc 2) r₂ := fun i =>
    (hρ₁_pt_spec (c₁ i) (hc₁_mem i)).1
  have hcb₁_V : ∀ i : Fin m, Metric.closedBall (c₁ i) (2 * ρ₁ i) ⊆ V := fun i =>
    (hcb₁_b2 i).trans ((Metric.ball_subset_ball hr₂.le).trans (Metric.ball_subset_closedBall.trans hD2V))
  have hcb₁_src0 : ∀ i : Fin m, f₀ '' Metric.closedBall (c₁ i) (2 * ρ₁ i) ⊆ (e₁ i).source := fun i =>
    (hρ₁_pt_spec (c₁ i) (hc₁_mem i)).2
  let P_lin : (Euc4 × Euc4) × Euc 2 → Euc4 := fun q => (q.2 0) • q.1.1 + (q.2 1) • q.1.2
  have hPlin_sm : ContDiff ℝ ∞ P_lin :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).smul (contDiff_fst.comp contDiff_fst)).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd).smul (contDiff_snd.comp contDiff_fst))
  have hPlin0 : ∀ x, P_lin (0, x) = 0 := fun x => by simp [P_lin]
  have himm_ind : ∀ k : ℕ, k ≤ m → ∃ g : Euc 2 → M,
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g V ∧
      (∀ x, r₂ ≤ ‖x‖ → g x = f₀ x) ∧
      (∀ x ∈ D1, dist (g x) (f₀ x) < (k : ℝ) * (ε_half / (2 * ((m : ℝ) + 1))) + ε_half / (4 * ((m : ℝ) + 1))) ∧
      (∀ j : Fin m, g '' Metric.closedBall (c₁ j) (2 * ρ₁ j) ⊆ (e₁ j).source) ∧
      (∀ x ∈ A_col, IsManifoldImmersionAt 2 4 g x) ∧
      (∀ x ∈ A_col, ∀ y ∈ A_col, dist x y ≤ 3 → g x = g y → x = y) ∧
      (∀ (j : Fin m), j.1 < k → ∀ x ∈ Metric.closedBall (c₁ j) (ρ₁ j), IsManifoldImmersionAt 2 4 g x) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨f₀, hf₀, fun _ _ => rfl, fun x _ => by rw [dist_self]; positivity, hcb₁_src0,
        fun x hx => hf₀_col_imm x (hAcol_sub hx) hx.1,
        fun x hx y hy _ hEq => hf₀_col_inj hx hy hEq, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | succ k ih =>
      obtain ⟨g, hg_sm, hg_fix, hg_cl, hg_src, hg_col_imm, hg_col_inj, hg_prev_imm⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin m := ⟨k, hk⟩
      have hKprev_cpt : IsCompact (A_col ∪ ⋃ (j : Fin m) (_ : j.1 < k), Metric.closedBall (c₁ j) (ρ₁ j)) :=
        hAcol_cpt.union ((Finset.univ.filter (fun j : Fin m => j.1 < k)).isCompact_biUnion
          (fun j _ => isCompact_closedBall (c₁ j) (ρ₁ j)) |> fun h => by
            convert h using 1; ext x; simp)
      have hKprev_sub : A_col ∪ ⋃ (j : Fin m) (_ : j.1 < k), Metric.closedBall (c₁ j) (ρ₁ j) ⊆ V := by
        rintro x (hx | hx)
        · exact hD2V (hAcol_sub hx)
        · rcases mem_iUnion₂.mp hx with ⟨j, _, hxj⟩
          exact hcb₁_V j (Metric.closedBall_subset_closedBall (by linarith [hρ₁_pos j]) hxj)
      have hKprev_imm : ∀ x ∈ A_col ∪ ⋃ (j : Fin m) (_ : j.1 < k), Metric.closedBall (c₁ j) (ρ₁ j),
          IsManifoldImmersionAt 2 4 g x := by
        rintro x (hx | hx)
        · exact hg_col_imm x hx
        · rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩; exact hg_prev_imm j hj x hxj
      obtain ⟨η_c0, hηc0_pos, hηc0_spec⟩ :=
        exists_relChartPert_c0_margin hV hD1_cpt hD2V hg_sm (he₁_max idx) (hρ₁_pos idx) (hcb₁_V idx) (hg_src idx)
          hPlin_sm hPlin0 (by positivity : 0 < ε_half / (2 * ((m : ℝ) + 1)))
      obtain ⟨η_imm, hηimm_pos, hηimm_spec⟩ :=
        exists_relChartPert_immersion_margin hV hKprev_cpt hKprev_sub hg_sm hKprev_imm (he₁_max idx) (hρ₁_pos idx)
          (hcb₁_V idx) (hg_src idx) hPlin_sm hPlin0
      obtain ⟨η_col, hηcol_pos, hηcol_spec⟩ :=
        exists_relChartPert_local_inj_margin hV hAcol_cpt (hAcol_sub.trans hD2V) hg_sm hg_col_imm hg_col_inj
          (he₁_max idx) (hρ₁_pos idx) (hcb₁_V idx) (hg_src idx) hPlin_sm hPlin0
      have hηtgt_ex : ∃ η_tgt : ℝ, 0 < η_tgt ∧ ∀ x ∈ Metric.closedBall (c₁ idx) (2 * ρ₁ idx),
          Metric.ball (e₁ idx (g x)) η_tgt ⊆ (e₁ idx).target := by
        have hcpt := (isCompact_closedBall (c₁ idx) (2 * ρ₁ idx)).image_of_continuousOn
          ((e₁ idx).continuousOn.comp (hg_sm.continuousOn.mono (hcb₁_V idx)) fun z hz => hg_src idx ⟨z, hz, rfl⟩)
        have hsub : (e₁ idx ∘ g) '' Metric.closedBall (c₁ idx) (2 * ρ₁ idx) ⊆ (e₁ idx).target := by
          rintro _ ⟨z, hz, rfl⟩; exact (e₁ idx).map_source (hg_src idx ⟨z, hz, rfl⟩)
        obtain ⟨r_t, hr_t, hrt_sub⟩ := hcpt.exists_thickening_subset_open (e₁ idx).open_target hsub
        refine ⟨r_t, hr_t, fun x hx w hw => hrt_sub (Metric.mem_thickening_iff.mpr ⟨e₁ idx (g x), ⟨x, hx, rfl⟩, hw⟩)⟩
      obtain ⟨η_tgt, hηtgt_pos, hηtgt_spec⟩ := hηtgt_ex
      have hkeep_src : ∀ j : Fin m, ∃ ηj : ℝ, 0 < ηj ∧ ∀ p : Euc4 × Euc4, ‖p‖ < ηj →
          relChartPert (e₁ idx) (c₁ idx) (hρ₁_pos idx) g (fun z => P_lin (p, z)) ''
            Metric.closedBall (c₁ j) (2 * ρ₁ j) ⊆ (e₁ j).source := fun j => by
        have hcpt := (isCompact_closedBall (c₁ j) (2 * ρ₁ j)).image_of_continuousOn (hg_sm.continuousOn.mono (hcb₁_V j))
        obtain ⟨εj, hεj_pos, hεj_sub⟩ := hcpt.exists_thickening_subset_open (e₁ j).open_source (hg_src j)
        obtain ⟨ηj, hηj_pos, hηj_spec⟩ :=
          exists_relChartPert_c0_margin hV (isCompact_closedBall (c₁ j) (2 * ρ₁ j)) (hcb₁_V j)
            hg_sm (he₁_max idx) (hρ₁_pos idx) (hcb₁_V idx) (hg_src idx) hPlin_sm hPlin0 hεj_pos
        refine ⟨ηj, hηj_pos, fun p hp => ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact hεj_sub (Metric.mem_thickening_iff.mpr ⟨g x, ⟨x, hx, rfl⟩, hηj_spec p hp x hx⟩)
      choose η_src hηsrc_pos hηsrc_spec using hkeep_src
      let η_all_src : ℝ := (Finset.univ : Finset (Fin m)).inf' ⟨idx, Finset.mem_univ idx⟩ η_src
      have hηallsrc_pos : 0 < η_all_src := (Finset.lt_inf'_iff _).mpr fun j _ => hηsrc_pos j
      let M_b : ℝ := ‖c₁ idx‖ + 2 * ρ₁ idx + 1
      have hMb_pos : 0 < M_b := by dsimp [M_b]; linarith [norm_nonneg (c₁ idx), hρ₁_pos idx]
      let η_step : ℝ := min (min η_c0 (min η_imm η_col)) (min η_all_src (η_tgt / (4 * M_b)))
      have hηstep_pos : 0 < η_step := lt_min (lt_min hηc0_pos (lt_min hηimm_pos hηcol_pos)) (lt_min hηallsrc_pos (by positivity))
      have heg_cd : ContDiffOn ℝ ∞ (e₁ idx ∘ g) (Metric.ball (c₁ idx) (5 * ρ₁ idx / 4)) :=
        contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (he₁_max idx)).comp
          (hg_sm.mono ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [hρ₁_pos idx]))).trans (hcb₁_V idx)))
          fun z hz => hg_src idx ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hρ₁_pos idx]) hz), rfl⟩)
      obtain ⟨v₀, v₁, hv₀, hv₁, hlin_imm⟩ :=
        exists_small_linear_immersion_perturbation_2_4 Metric.isOpen_ball (heg_cd.of_le (by simp)) hηstep_pos
      let p : Euc4 × Euc4 := (v₀, v₁)
      have hp_norm : ‖p‖ < η_step := max_lt hv₀ hv₁
      have hp_tgt : ∀ x ∈ Metric.closedBall (c₁ idx) (2 * ρ₁ idx),
          e₁ idx (g x) + (relDiscBump (c₁ idx) (hρ₁_pos idx) x) • P_lin (p, x) ∈ (e₁ idx).target := fun x hx => by
        apply hηtgt_spec x hx
        have hb_le : |relDiscBump (c₁ idx) (hρ₁_pos idx) x| ≤ 1 := by
          rw [abs_of_nonneg (relDiscBump (c₁ idx) (hρ₁_pos idx)).nonneg]
          exact (relDiscBump (c₁ idx) (hρ₁_pos idx)).le_one
        have hx_norm : ‖x‖ ≤ M_b := by
          have h1 : ‖x - c₁ idx‖ ≤ 2 * ρ₁ idx := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
          have htri : ‖x‖ ≤ ‖x - c₁ idx‖ + ‖c₁ idx‖ := by simpa using norm_add_le (x - c₁ idx) (c₁ idx)
          dsimp [M_b]; linarith
        have hx0 : |x 0| ≤ M_b := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans hx_norm
        have hx1 : |x 1| ≤ M_b := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖).trans hx_norm
        have hv0_lt : ‖v₀‖ < η_tgt / (4 * M_b) := lt_of_lt_of_le hv₀ ((min_le_right _ _).trans (min_le_right _ _))
        have hv1_lt : ‖v₁‖ < η_tgt / (4 * M_b) := lt_of_lt_of_le hv₁ ((min_le_right _ _).trans (min_le_right _ _))
        have hP_le : ‖P_lin (p, x)‖ < η_tgt := by
          calc ‖(x 0) • v₀ + (x 1) • v₁‖
              ≤ |x 0| * ‖v₀‖ + |x 1| * ‖v₁‖ := by
                simpa [norm_smul, Real.norm_eq_abs] using norm_add_le ((x 0) • v₀) ((x 1) • v₁)
            _ ≤ M_b * ‖v₀‖ + M_b * ‖v₁‖ := add_le_add (mul_le_mul_of_nonneg_right hx0 (norm_nonneg _))
                (mul_le_mul_of_nonneg_right hx1 (norm_nonneg _))
            _ < M_b * (η_tgt / (4 * M_b)) + M_b * (η_tgt / (4 * M_b)) :=
                add_lt_add (mul_lt_mul_of_pos_left hv0_lt hMb_pos) (mul_lt_mul_of_pos_left hv1_lt hMb_pos)
            _ = η_tgt / 2 := by field_simp [hMb_pos.ne']; ring
            _ < η_tgt := by linarith
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        calc |relDiscBump (c₁ idx) (hρ₁_pos idx) x| * ‖P_lin (p, x)‖ ≤ 1 * ‖P_lin (p, x)‖ :=
              mul_le_mul_of_nonneg_right hb_le (norm_nonneg _)
          _ < η_tgt := by linarith
      let g_next := relChartPert (e₁ idx) (c₁ idx) (hρ₁_pos idx) g (fun z => P_lin (p, z))
      obtain ⟨hgn_sm, _, hgn_core⟩ :=
        relChartPert_smooth hV hg_sm (he₁_max idx) (hρ₁_pos idx) (hcb₁_V idx) (hg_src idx)
          (hPlin_sm.comp (contDiff_const.prodMk contDiff_id)) hp_tgt
      change ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g_next V at hgn_sm
      change ∀ x ∈ Metric.closedBall (c₁ idx) (5 * ρ₁ idx / 4),
          g_next x ∈ (e₁ idx).source ∧ e₁ idx (g_next x) = e₁ idx (g x) + P_lin (p, x) at hgn_core
      refine ⟨g_next, hgn_sm, fun x hx => ?_, fun x hx => ?_, fun j => ?_, fun x hx => ?_, fun x hx y hy hxy hEq => ?_, fun j hj x hxj => ?_⟩
      · have hnot : x ∉ Metric.ball (c₁ idx) (7 * ρ₁ idx / 4) := fun hb => by
          have hmem := hcb₁_b2 idx (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hρ₁_pos idx]) hb))
          exact not_lt_of_ge hx (mem_ball_zero_iff.mp hmem)
        exact (relChartPert_eq_outside (e₁ idx) (c₁ idx) (hρ₁_pos idx) g (hg_src idx) _ hnot).trans (hg_fix x hx)
      · have h1 := hηc0_spec p (lt_of_lt_of_le hp_norm ((min_le_left _ _).trans (min_le_left _ _))) x hx
        have h2 := hg_cl x hx
        calc dist (g_next x) (f₀ x) ≤ dist (g_next x) (g x) + dist (g x) (f₀ x) := dist_triangle _ _ _
          _ < ((k + 1 : ℕ) : ℝ) * (ε_half / (2 * ((m : ℝ) + 1))) + ε_half / (4 * ((m : ℝ) + 1)) := by
              push_cast; linarith
      · exact hηsrc_spec j p (lt_of_lt_of_le hp_norm ((min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le η_src (Finset.mem_univ j)))))
      · exact hηimm_spec p (lt_of_lt_of_le hp_norm ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hp_tgt x (Or.inl hx)
      · exact hηcol_spec p (lt_of_lt_of_le hp_norm ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) x hx y hy hxy hEq
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hηimm_spec p (lt_of_lt_of_le hp_norm ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hp_tgt x
            (Or.inr (mem_iUnion₂.mpr ⟨j, hlt, hxj⟩))
        · have hjidx : j = idx := Fin.ext heq; subst hjidx
          have hx_in : x ∈ Metric.ball (c₁ idx) (5 * ρ₁ idx / 4) := Metric.closedBall_subset_ball (by linarith [hρ₁_pos idx]) hxj
          have hev : (e₁ idx ∘ g_next) =ᶠ[𝓝 x] linPert24 (e₁ idx ∘ g) v₀ v₁ :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx_in) fun z hz => by
              simpa [linPert24, P_lin, p, add_assoc] using (hgn_core z (Metric.ball_subset_closedBall hz)).2
          refine (isManifoldImmersionAt_iff_chart (hgn_sm.contMDiffAt (hV.mem_nhds (hcb₁_V idx (Metric.closedBall_subset_closedBall (by linarith [hρ₁_pos idx]) hxj))))
            (he₁_max idx) (hgn_core x (Metric.ball_subset_closedBall hx_in)).1).mpr ?_
          rw [hev.fderiv_eq]; exact hlin_imm x hx_in
  obtain ⟨f_imm, hfimm_sm, hfimm_fix, hfimm_cl, _, hfimm_col_imm, hfimm_col_inj, hfimm_cov_imm⟩ := himm_ind m le_rfl
  refine ⟨f_imm, hfimm_sm, hfimm_fix, fun x hx => ?_, fun x hx => ?_, hfimm_col_inj⟩
  · have h1 := hfimm_cl x hx
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hf1 : (m : ℝ) * (ε_half / (2 * ((m : ℝ) + 1))) ≤ ε_half / 2 := by
      have : (m : ℝ) * (ε_half / (2 * ((m : ℝ) + 1))) = ((m : ℝ) / ((m : ℝ) + 1)) * (ε_half / 2) := by field_simp [hm1.ne']
      rw [this]; nlinarith [(div_le_one hm1).mpr (by linarith : (m : ℝ) ≤ (m : ℝ) + 1), hε]
    have hf2 : ε_half / (4 * ((m : ℝ) + 1)) ≤ ε_half / 4 :=
      div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  · by_cases hle : ‖x‖ ≤ r₁
    · rcases mem_iUnion₂.mp (hs₁_cov (mem_closedBall_zero_iff.mpr hle)) with ⟨a, has, hxa⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr (hs₁_fin.mem_toFinset.mpr has))
      exact hfimm_cov_imm j j.2 x (Metric.ball_subset_closedBall hxa)
    · exact hfimm_col_imm x ⟨(not_le.mp hle).le, mem_closedBall_zero_iff.mp hx⟩

private lemma exists_uniform_local_inj_radius_2_4
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {V : Set (Euc 2)} (hV : IsOpen V) (hD2V : Metric.closedBall (0 : Euc 2) 1 ⊆ V)
    {f_imm : Euc 2 → M} (hfimm_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_imm V)
    (hfimm_all : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldImmersionAt 2 4 f_imm x) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
      dist x y ≤ 3 * lam → f_imm x = f_imm y → x = y := by
  classical
  let D1 : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1
  have hD1_cpt : IsCompact D1 := isCompact_closedBall 0 1
  have hloc_pt : ∀ a : Euc 2, ∃ r : ℝ, 0 < r ∧ (a ∈ D1 → ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r,
      f_imm x = f_imm y → x = y) := fun a => by
    by_cases ha : a ∈ D1
    · let ea := chartAt Euc4 (f_imm a)
      have hea : ea ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas (f_imm a)
      have hopen : IsOpen (V ∩ f_imm ⁻¹' ea.source) := hfimm_sm.continuousOn.isOpen_inter_preimage hV ea.open_source
      obtain ⟨ra, hra, hra_sub⟩ := Metric.isOpen_iff.mp hopen a ⟨hD2V ha, mem_chart_source Euc4 (f_imm a)⟩
      have hcd : ContDiffOn ℝ ∞ (ea ∘ f_imm) (Metric.ball a ra) :=
        contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas hea).comp
          (hfimm_sm.mono fun z hz => (hra_sub hz).1) fun z hz => (hra_sub hz).2)
      let L := fderiv ℝ (ea ∘ f_imm) a
      have hL_inj : Function.Injective L := hfimm_all a ha
      have hS_ne : (Metric.sphere (0 : Euc 2) 1).Nonempty :=
        ⟨EuclideanSpace.single (0 : Fin 2) 1, by simp [PiLp.norm_single]⟩
      obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere (0 : Euc 2) 1).exists_isMinOn hS_ne
        (continuous_norm.comp L.continuous).continuousOn
      have hm_pos : 0 < ‖L u₀‖ := norm_pos_iff.mpr fun h0 => by
        have hu0 := (injective_iff_map_eq_zero _).mp hL_inj u₀ h0
        have h1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀S; rw [hu0, norm_zero] at h1; norm_num at h1
      have hL_lb : ∀ u : Euc 2, ‖L u₀‖ * ‖u‖ ≤ ‖L u‖ := fun u => by
        by_cases hu : u = 0
        · subst hu; simp
        · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
          have h1 : ‖L u₀‖ ≤ ‖L (‖u‖⁻¹ • u)‖ := hu₀_min (show ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Euc 2) 1 by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'])
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_eq_div, le_div_iff₀ hpos] at h1; exact h1
      have hfd_cont := hcd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
      have hopen_fd : IsOpen (Metric.ball a ra ∩ {z : Euc 2 | ‖fderiv ℝ (ea ∘ f_imm) z - L‖ < ‖L u₀‖ / 2}) :=
        (continuous_norm.comp_continuousOn (hfd_cont.sub (continuousOn_const (c := L)))).isOpen_inter_preimage
          Metric.isOpen_ball (isOpen_Iio (a := ‖L u₀‖ / 2))
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_fd a ⟨Metric.mem_ball_self hra, by
        show ‖fderiv ℝ (ea ∘ f_imm) a - L‖ < ‖L u₀‖ / 2; rw [sub_self, norm_zero]; positivity⟩
      refine ⟨r, hr_pos, fun _ x hx y hy hEq => ?_⟩
      let H : Euc 2 → Euc4 := fun z => ea (f_imm z) - L z
      have hH_diff : ∀ z ∈ Metric.ball a r, DifferentiableAt ℝ H z := fun z hz =>
        ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (hr_sub hz).1)).differentiableAt (by simp)).sub L.differentiableAt
      have hH_bd : ∀ z ∈ Metric.ball a r, ‖fderiv ℝ H z‖ ≤ ‖L u₀‖ / 2 := fun z hz => by
        have hfd_H : fderiv ℝ H z = fderiv ℝ (ea ∘ f_imm) z - L :=
          (((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (hr_sub hz).1)).differentiableAt (by simp)).hasFDerivAt.fun_sub L.hasFDerivAt).fderiv
        rw [hfd_H]; exact (hr_sub hz).2.le
      have hmvt := (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le hH_diff hH_bd hy hx
      have hsub : H x - H y = -(L (x - y)) := by dsimp only [H]; rw [hEq, map_sub]; abel
      rw [hsub, norm_neg] at hmvt
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [hmvt, hL_lb (x - y), hm_pos, norm_nonneg (x - y)]))
    · exact ⟨1, zero_lt_one, fun h => False.elim (ha h)⟩
  choose r hr_pos hr_spec using hloc_pt
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hD1_cpt.elim_finite_subcover_image
    (fun a _ => Metric.isOpen_ball) (fun a ha => mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball_self (half_pos (hr_pos a))⟩)
  let sFin := hs_fin.toFinset
  have hsFin_ne : sFin.Nonempty := by
    rcases mem_iUnion₂.mp (hs_cov (Metric.mem_closedBall_self zero_le_one)) with ⟨a, has, _⟩
    exact ⟨a, hs_fin.mem_toFinset.mpr has⟩
  let lam : ℝ := (sFin.inf' hsFin_ne r) / 8
  refine ⟨lam, by have := (Finset.lt_inf'_iff hsFin_ne).mpr fun a _ => hr_pos a; positivity, fun x hx y hy hxy hEq => ?_⟩
  rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, hxa⟩
  have hle : 8 * lam ≤ r a := by have := Finset.inf'_le r (hs_fin.mem_toFinset.mpr has); dsimp [lam]; linarith
  have hx_in : x ∈ Metric.ball a (r a) := Metric.ball_subset_ball (by linarith [hr_pos a]) hxa
  have hy_in : y ∈ Metric.ball a (r a) := by
    rw [Metric.mem_ball] at hxa ⊢
    calc dist y a ≤ dist y x + dist x a := dist_triangle _ _ _
      _ = dist x y + dist x a := by rw [dist_comm y x]
      _ < 3 * lam + r a / 2 := add_lt_add_of_le_of_lt hxy hxa
      _ ≤ r a := by linarith [hr_pos a]
  exact hr_spec a (hs_sub has) x hx_in y hy_in hEq

set_option maxHeartbeats 800000 in
/-- **Relative Generic 4D Immersion & Transversality Theorem (`exists_rel_generic_immersion_2_4`)**:
Perturbs `f₀ : Euc 2 → M` STRICTLY inside `Metric.ball 0 r₂` (`0 < r₁ < r₂ < 1`, fixing `{r₂ ≤ ‖x‖}`
identically!) where `f₀` is already a smooth embedding on `{r₁ ≤ ‖x‖ ≤ 1}`, producing `g : Euc 2 → M`
that is a `C^∞` self-transverse immersion on `closedBall 0 1` with finitely many self-double points
strictly inside `OpenD2`, transverse to every `surf j` on `closedBall 0 r₁`, and avoiding `P_pts` and
every compact smooth curve `curve c` on `closedBall 0 r₁`! -/
theorem exists_rel_generic_immersion_2_4
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    {K : Set M} (hK : IsClosed K)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < 1)
    {V : Set (Euc 2)} (hV : IsOpen V) (hD2V : Metric.closedBall (0 : Euc 2) 1 ⊆ V)
    {f₀ : Euc 2 → M} (hf₀ : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f₀ V)
    (hf₀_disjK : Disjoint (f₀ '' Metric.closedBall (0 : Euc 2) 1) K)
    (hf₀_small : HasControlDiameter r δ (f₀ '' Metric.closedBall (0 : Euc 2) 1))
    (hf₀_col_imm : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, r₁ ≤ ‖x‖ → IsManifoldImmersionAt 2 4 f₀ x)
    (hf₀_col_inj : Set.InjOn f₀ {x : Euc 2 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ 1})
    {B : ℕ} {surf : Fin B → Euc 2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C : ℕ} {K_c : Fin C → Set (Euc 1)} {curve : Fin C → Euc 1 → M}
    (hKc_cpt : ∀ c, IsCompact (K_c c))
    (hcurve_sm : ∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Euc 2 → M,
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g V ∧
      (∀ x, r₂ ≤ ‖x‖ → g x = f₀ x) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, dist (g x) (f₀ x) < ε) ∧
      Disjoint (g '' Metric.closedBall (0 : Euc 2) 1) K ∧
      HasControlDiameter r δ (g '' Metric.closedBall (0 : Euc 2) 1) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldImmersionAt 2 4 g x) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, x ≠ y →
        IsManifoldTransverseAt 4 g g x y) ∧
      {p : Euc 2 × Euc 2 | p.1 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ p.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, x ≠ y →
        g x = g y → ‖x‖ < 1 ∧ ‖y‖ < 1) ∧
      (∀ (j : Fin B), ∀ x ∈ Metric.closedBall (0 : Euc 2) r₁,
        ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 g (surf j) x y) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) r₁, g x ∉ P_pts) ∧
      (∀ (c : Fin C), ∀ x ∈ Metric.closedBall (0 : Euc 2) r₁, ∀ t ∈ K_c c, g x ≠ curve c t) := by
  classical
  let D1 : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1
  let Kr1 : Set (Euc 2) := Metric.closedBall (0 : Euc 2) r₁
  let A_col : Set (Euc 2) := {x : Euc 2 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hD1_cpt : IsCompact D1 := isCompact_closedBall 0 1
  have hKr1_cpt : IsCompact Kr1 := isCompact_closedBall 0 r₁
  have hAcol_cl : IsClosed A_col :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hAcol_sub : A_col ⊆ D1 := fun x hx => mem_closedBall_zero_iff.mpr hx.2
  have hAcol_cpt : IsCompact A_col := hD1_cpt.of_isClosed_subset hAcol_cl hAcol_sub
  -- Append the boundary circle curve `t ∈ [0, 2π] ↦ f₀ (cos t, sin t)` so double points avoid `S¹`!
  let bdyCurve : Euc 1 → M := fun t => f₀ (WithLp.toLp 2 ![Real.cos (t 0), Real.sin (t 0)])
  have hbdy_norm : ∀ t : Euc 1, ‖(WithLp.toLp 2 ![Real.cos (t 0), Real.sin (t 0)] : Euc 2)‖ = 1 := fun t => by
    have hsq : ‖(WithLp.toLp 2 ![Real.cos (t 0), Real.sin (t 0)] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq]
    nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![Real.cos (t 0), Real.sin (t 0)] : Euc 2)]
  have hbdy_sm : ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ bdyCurve := by
    have hcs : ContDiff ℝ ∞ (fun t : Euc 1 => (WithLp.toLp 2 ![Real.cos (t 0), Real.sin (t 0)] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
        fin_cases k
        · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
        · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)
    exact hf₀.comp_contMDiff hcs.contMDiff fun t => hD2V (mem_closedBall_zero_iff.mpr (hbdy_norm t).le)
  let K_bdy : Set (Euc 1) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Icc (0 : ℝ) (2 * Real.pi)
  have hKbdy_cpt : IsCompact K_bdy := by
    have hEq : K_bdy = (fun t : ℝ => (WithLp.toLp 2 ![t] : Euc 1)) '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
      ext v; constructor
      · intro hv
        refine ⟨v 0, hv, ?_⟩
        ext i; fin_cases i; rfl
      · rintro ⟨t, ht, rfl⟩; exact ht
    rw [hEq]
    have hcont : Continuous (fun t : ℝ => (WithLp.toLp 2 ![t] : Euc 1)) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun i => by fin_cases i; exact continuous_id)
    exact isCompact_Icc.image hcont
  let C' : ℕ := C + 1
  let K_c' : Fin C' → Set (Euc 1) := Fin.snoc K_c K_bdy
  let curve' : Fin C' → Euc 1 → M := Fin.snoc curve bdyCurve
  have hKc'_cpt : ∀ c : Fin C', IsCompact (K_c' c) := fun c =>
    Fin.lastCases (by simpa [K_c', Fin.snoc_last] using hKbdy_cpt)
      (fun j => by simpa [K_c', Fin.snoc_castSucc] using hKc_cpt j) c
  have hcurve'_sm : ∀ c : Fin C', ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve' c) := fun c =>
    Fin.lastCases (by simpa [curve', Fin.snoc_last] using hbdy_sm)
      (fun j => by simpa [curve', Fin.snoc_castSucc] using hcurve_sm j) c
  -- Step 0: Global `C^0` budget `ε_eff` preserving `Disjoint _ K` and `HasControlDiameter r δ`!
  have hD1_univ_cpt : IsCompact (Set.univ : Set D1) := isCompact_iff_isCompact_univ.mp hD1_cpt
  obtain ⟨ε_ctrl, hε_ctrl_pos, hε_ctrl_sub⟩ :=
    exists_c0_margin_preserve_hasControlDiameter hr hD1_univ_cpt
      ((hf₀.continuousOn.mono hD2V).domRestrict)
      (by convert hf₀_small using 1; ext y; simp)
  have hε_ctrl : ∀ g : Euc 2 → M, (∀ x ∈ D1, dist (g x) (f₀ x) < ε_ctrl) → HasControlDiameter r δ (g '' D1) :=
    fun g hg => by
      have h1 := hε_ctrl_sub (fun x : D1 => g x.1) fun x _ => hg x.1 x.2
      convert h1 using 1; ext y; simp
  have hεK_ex : ∃ ε_K : ℝ, 0 < ε_K ∧ ∀ x ∈ D1, Metric.ball (f₀ x) ε_K ⊆ Kᶜ := by
    have hpt : ∀ y : M, ∃ rad : ℝ, 0 < rad ∧ (y ∈ f₀ '' D1 → Metric.ball y (2 * rad) ⊆ Kᶜ) := fun y => by
      by_cases hy : y ∈ f₀ '' D1
      · obtain ⟨rad, hrad, hsub⟩ := Metric.isOpen_iff.mp hK.isOpen_compl y (Set.subset_compl_iff_disjoint_right.mpr hf₀_disjK hy)
        exact ⟨rad / 2, half_pos hrad, fun _ => by simpa [mul_div_cancel₀] using hsub⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hy h)⟩
    choose rad hrad_pos hrad_sub using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (hD1_cpt.image_of_continuousOn (hf₀.continuousOn.mono hD2V)).elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) (fun y hy => mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (hrad_pos y)⟩)
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by
      rcases mem_iUnion₂.mp (hs_cov ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩) with ⟨y, hys, _⟩
      exact ⟨y, hs_fin.mem_toFinset.mpr hys⟩
    let εK := sFin.inf' hsFin_ne rad
    refine ⟨εK, (Finset.lt_inf'_iff hsFin_ne).mpr fun y _ => hrad_pos y, fun x hx w hw => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov ⟨x, hx, rfl⟩) with ⟨y, hys, hxy⟩
    apply hrad_sub y (hs_sub hys); rw [Metric.mem_ball] at hw hxy ⊢
    calc dist w y ≤ dist w (f₀ x) + dist (f₀ x) y := dist_triangle _ _ _
      _ < εK + rad y := add_lt_add hw hxy
      _ ≤ 2 * rad y := by linarith [Finset.inf'_le rad (hs_fin.mem_toFinset.mpr hys)]
  obtain ⟨ε_K, hεK_pos, hεK_sub⟩ := hεK_ex
  let ε_eff : ℝ := min ε (min ε_ctrl ε_K)
  have hεeff_pos : 0 < ε_eff := lt_min hε (lt_min hε_ctrl_pos hεK_pos)
  -- Step 1 & Step 2: Achieve immersion on `D1` and uniform local injectivity radius `3 * lam`!
  obtain ⟨f_imm, hfimm_sm, hfimm_fix, hfimm_cl, hfimm_all, hfimm_col_inj⟩ :=
    exists_rel_immersion_step_2_4 hr₁ hr₁₂ hr₂ hV hD2V hf₀ hf₀_col_imm hf₀_col_inj (half_pos hεeff_pos)
  obtain ⟨lam, hlam_pos, hlam_inj⟩ :=
    exists_uniform_local_inj_radius_2_4 hV hD2V hfimm_sm hfimm_all
  -- Step 3: Cover `Kr1` by tiny balls `D₂ i = closedBall (c₂ i) (ρ₂ i)` (`ρ₂ i ≤ lam / 4`, `2 * ρ₂ i` inside `ball 0 r₂` & chart)!
  have hcov2 : ∀ x : Euc 2, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ lam / 4 ∧ (x ∈ Kr1 →
      Metric.closedBall x (2 * ρ) ⊆ Metric.ball (0 : Euc 2) r₂ ∧
      f_imm '' Metric.closedBall x (2 * ρ) ⊆ (chartAt Euc4 (f_imm x)).source) := fun x => by
    by_cases hx : x ∈ Kr1
    · let ex := chartAt Euc4 (f_imm x)
      have hopen : IsOpen (Metric.ball (0 : Euc 2) r₂ ∩ f_imm ⁻¹' ex.source) :=
        (hfimm_sm.continuousOn.mono fun z hz => hD2V (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₂.le hz))).isOpen_inter_preimage
          Metric.isOpen_ball ex.open_source
      obtain ⟨rad, hrad, hsub⟩ := Metric.isOpen_iff.mp hopen x ⟨Metric.closedBall_subset_ball hr₁₂ hx, mem_chart_source Euc4 (f_imm x)⟩
      let ρ := min (rad / 3) (lam / 4)
      refine ⟨ρ, lt_min (by positivity) (by positivity), min_le_right _ _, fun _ => ⟨fun z hz =>
        (hsub (Metric.closedBall_subset_ball (by have := min_le_left (rad / 3) (lam / 4); dsimp [ρ]; linarith) hz)).1, ?_⟩⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (hsub (Metric.closedBall_subset_ball (by have := min_le_left (rad / 3) (lam / 4); dsimp [ρ]; linarith) hz)).2
    · exact ⟨lam / 4, by positivity, le_rfl, fun h => False.elim (hx h)⟩
  choose ρ₂_pt hρ₂_pt_pos hρ₂_pt_le hρ₂_pt_spec using hcov2
  obtain ⟨s₂, hs₂_sub, hs₂_fin, hs₂_cov⟩ := hKr1_cpt.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hρ₂_pt_pos x)⟩)
  let s₂List := hs₂_fin.toFinset.toList
  let L : ℕ := s₂List.length
  let c₂ : Fin L → Euc 2 := fun i => s₂List.get i
  have hc₂_mem : ∀ i : Fin L, c₂ i ∈ Kr1 := fun i =>
    hs₂_sub (hs₂_fin.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem _ i)))
  let ρ₂ : Fin L → ℝ := fun i => ρ₂_pt (c₂ i)
  have hρ₂_pos : ∀ i : Fin L, 0 < ρ₂ i := fun i => hρ₂_pt_pos (c₂ i)
  have hρ₂_le : ∀ i : Fin L, ρ₂ i ≤ lam / 4 := fun i => hρ₂_pt_le (c₂ i)
  let e₂ : Fin L → OpenPartialHomeomorph M Euc4 := fun i => chartAt Euc4 (f_imm (c₂ i))
  have he₂_max : ∀ i : Fin L, e₂ i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := fun i =>
    IsManifold.chart_mem_maximalAtlas (f_imm (c₂ i))
  have hcb₂_b2 : ∀ i : Fin L, Metric.closedBall (c₂ i) (2 * ρ₂ i) ⊆ Metric.ball (0 : Euc 2) r₂ := fun i =>
    (hρ₂_pt_spec (c₂ i) (hc₂_mem i)).1
  have hcb₂_V : ∀ i : Fin L, Metric.closedBall (c₂ i) (2 * ρ₂ i) ⊆ V := fun i =>
    (hcb₂_b2 i).trans ((Metric.ball_subset_ball hr₂.le).trans (Metric.ball_subset_closedBall.trans hD2V))
  have hcb₂_src0 : ∀ i : Fin L, f_imm '' Metric.closedBall (c₂ i) (2 * ρ₂ i) ⊆ (e₂ i).source := fun i =>
    (hρ₂_pt_spec (c₂ i) (hc₂_mem i)).2
  let D₂ : Fin L → Set (Euc 2) := fun i => Metric.closedBall (c₂ i) (ρ₂ i)
  let Far : Fin L → Set (Euc 2) := fun i => D1 \ Metric.ball (c₂ i) (2 * ρ₂ i)
  have hFar_cpt : ∀ i : Fin L, IsCompact (Far i) := fun i => hD1_cpt.diff Metric.isOpen_ball
  -- Step 3 induction: on each `D₂ idx` (`idx : Fin L`), apply a tiny constant chart translation `v : Euc 4`
  -- via `exists_smooth_transverse_and_avoiding_fin_euc4`, making `D₂ idx` simultaneously transverse to
  -- `g` on `Far idx`, transverse to ALL `surf j` on `D1`, and disjoint from `P_pts` and ALL `curve' c`!
  let P_tr : Euc4 × Euc 2 → Euc4 := fun q => q.1
  have hPtr_sm : ContDiff ℝ ∞ P_tr := contDiff_fst
  have hPtr0 : ∀ x, P_tr (0, x) = 0 := fun _ => rfl
  have htr_ind : ∀ k : ℕ, k ≤ L → ∃ g : Euc 2 → M,
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g V ∧
      (∀ x, r₂ ≤ ‖x‖ → g x = f₀ x) ∧
      (∀ x ∈ D1, dist (g x) (f_imm x) < (k : ℝ) * (ε_eff / (4 * ((L : ℝ) + 1))) + ε_eff / (8 * ((L : ℝ) + 1))) ∧
      (∀ j : Fin L, g '' Metric.closedBall (c₂ j) (2 * ρ₂ j) ⊆ (e₂ j).source) ∧
      (∀ x ∈ D1, IsManifoldImmersionAt 2 4 g x) ∧
      (∀ x ∈ D1, ∀ y ∈ D1, dist x y ≤ 3 * lam → g x = g y → x = y) ∧
      (∀ x ∈ A_col, ∀ y ∈ A_col, dist x y ≤ 3 → g x = g y → x = y) ∧
      (∀ (j : Fin L), j.1 < k → ∀ x ∈ D₂ j, ∀ y ∈ Far j, IsManifoldTransverseAt 4 g g x y) ∧
      (∀ (j : Fin L), j.1 < k → ∀ (b : Fin B), ∀ x ∈ D₂ j, ∀ y ∈ D1, IsManifoldTransverseAt 4 g (surf b) x y) ∧
      (∀ (j : Fin L), j.1 < k → ∀ x ∈ D₂ j, g x ∉ P_pts) ∧
      (∀ (j : Fin L), j.1 < k → ∀ (c : Fin C'), ∀ x ∈ D₂ j, ∀ t ∈ K_c' c, g x ≠ curve' c t) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨f_imm, hfimm_sm, hfimm_fix, fun x _ => by rw [dist_self]; positivity,
        hcb₂_src0, hfimm_all, hlam_inj, hfimm_col_inj,
        fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h),
        fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      obtain ⟨g, hg_sm, hg_fix, hg_cl, hg_src, hg_imm, hg_loc, hg_col_inj,
        hg_prev_self, hg_prev_surf, hg_prev_pts, hg_prev_curve⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin L := ⟨k, hk⟩
      -- Collect all preservation margins for small constant chart shift `v : Euc 4` on `ball (c₂ idx) (2 * ρ₂ idx)`!
      obtain ⟨η_c0, hηc0_pos, hηc0_spec⟩ :=
        exists_relChartPert_c0_margin hV hD1_cpt hD2V hg_sm (he₂_max idx) (hρ₂_pos idx) (hcb₂_V idx) (hg_src idx)
          hPtr_sm hPtr0 (by positivity : 0 < ε_eff / (4 * ((L : ℝ) + 1)))
      obtain ⟨η_imm, hηimm_pos, hηimm_spec⟩ :=
        exists_relChartPert_immersion_margin hV hD1_cpt hD2V hg_sm hg_imm (he₂_max idx) (hρ₂_pos idx) (hcb₂_V idx) (hg_src idx)
          hPtr_sm hPtr0
      obtain ⟨η_loc, hηloc_pos, hηloc_spec⟩ :=
        exists_relChartPert_local_inj_margin hV hD1_cpt hD2V hg_sm hg_imm hg_loc (he₂_max idx) (hρ₂_pos idx) (hcb₂_V idx) (hg_src idx)
          hPtr_sm hPtr0
      obtain ⟨η_col, hηcol_pos, hηcol_spec⟩ :=
        exists_relChartPert_local_inj_margin hV hAcol_cpt (hAcol_sub.trans hD2V) hg_sm (fun x hx => hg_imm x (hAcol_sub hx)) hg_col_inj
          (he₂_max idx) (hρ₂_pos idx) (hcb₂_V idx) (hg_src idx) hPtr_sm hPtr0
      have hηtgt_ex : ∃ η_tgt : ℝ, 0 < η_tgt ∧ ∀ x ∈ Metric.closedBall (c₂ idx) (2 * ρ₂ idx),
          Metric.ball (e₂ idx (g x)) η_tgt ⊆ (e₂ idx).target := by
        have hcpt := (isCompact_closedBall (c₂ idx) (2 * ρ₂ idx)).image_of_continuousOn
          ((e₂ idx).continuousOn.comp (hg_sm.continuousOn.mono (hcb₂_V idx)) fun z hz => hg_src idx ⟨z, hz, rfl⟩)
        obtain ⟨r_t, hr_t, hrt_sub⟩ := hcpt.exists_thickening_subset_open (e₂ idx).open_target
          (by rintro _ ⟨z, hz, rfl⟩; exact (e₂ idx).map_source (hg_src idx ⟨z, hz, rfl⟩))
        exact ⟨r_t, hr_t, fun x hx w hw => hrt_sub (Metric.mem_thickening_iff.mpr ⟨e₂ idx (g x), ⟨x, hx, rfl⟩, hw⟩)⟩
      obtain ⟨η_tgt, hηtgt_pos, hηtgt_spec⟩ := hηtgt_ex
      have hkeep_src : ∀ j : Fin L, ∃ ηj : ℝ, 0 < ηj ∧ ∀ v : Euc4, ‖v‖ < ηj →
          relChartPert (e₂ idx) (c₂ idx) (hρ₂_pos idx) g (fun _ => v) '' Metric.closedBall (c₂ j) (2 * ρ₂ j) ⊆ (e₂ j).source := fun j => by
        have hcpt := (isCompact_closedBall (c₂ j) (2 * ρ₂ j)).image_of_continuousOn (hg_sm.continuousOn.mono (hcb₂_V j))
        obtain ⟨εj, hεj_pos, hεj_sub⟩ := hcpt.exists_thickening_subset_open (e₂ j).open_source (hg_src j)
        obtain ⟨ηj, hηj_pos, hηj_spec⟩ :=
          exists_relChartPert_c0_margin hV (isCompact_closedBall (c₂ j) (2 * ρ₂ j)) (hcb₂_V j)
            hg_sm (he₂_max idx) (hρ₂_pos idx) (hcb₂_V idx) (hg_src idx) hPtr_sm hPtr0 hεj_pos
        exact ⟨ηj, hηj_pos, fun v hv => by rintro _ ⟨x, hx, rfl⟩; exact hεj_sub (Metric.mem_thickening_iff.mpr ⟨g x, ⟨x, hx, rfl⟩, hηj_spec v hv x hx⟩)⟩
      choose η_src hηsrc_pos hηsrc_spec using hkeep_src
      let η_all_src := (Finset.univ : Finset (Fin L)).inf' ⟨idx, Finset.mem_univ idx⟩ η_src
      have hηallsrc_pos : 0 < η_all_src := (Finset.lt_inf'_iff _).mpr fun j _ => hηsrc_pos j
      -- Preserve previous self-transversality on `D₂ j × Far j` (`j < k`):
      have hkeep_self : ∀ j : Fin L, ∃ ηj : ℝ, 0 < ηj ∧ (j.1 < k → ∀ v : Euc4, ‖v‖ < ηj →
          (∀ x ∈ Metric.closedBall (c₂ idx) (2 * ρ₂ idx), e₂ idx (g x) + (relDiscBump (c₂ idx) (hρ₂_pos idx) x) • v ∈ (e₂ idx).target) →
          ∀ x ∈ D₂ j, ∀ y ∈ Far j, IsManifoldTransverseAt 4
            (relChartPert (e₂ idx) (c₂ idx) (hρ₂_pos idx) g (fun _ => v))
            (relChartPert (e₂ idx) (c₂ idx) (hρ₂_pos idx) g (fun _ => v)) x y) := fun j => by
        by_cases hj : j.1 < k
        · obtain ⟨ηj, hηj_pos, hηj_spec⟩ :=
            exists_relChartPert_transverse_margin_self hV (isCompact_closedBall _ _) (hFar_cpt j)
              ((Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos j])).trans (hcb₂_V j))
              (Set.sdiff_subset.trans hD2V) hg_sm (hg_prev_self j hj)
              (he₂_max idx) (hρ₂_pos idx) (hcb₂_V idx) (hg_src idx) hPtr_sm hPtr0
          exact ⟨ηj, hηj_pos, fun _ => hηj_spec⟩
        · exact ⟨1, zero_lt_one, fun h => False.elim (hj h)⟩
      choose η_self hηself_pos hηself_spec using hkeep_self
      let η_all_self := (Finset.univ : Finset (Fin L)).inf' ⟨idx, Finset.mem_univ idx⟩ η_self
      have hηallself_pos : 0 < η_all_self := (Finset.lt_inf'_iff _).mpr fun j _ => hηself_pos j
      -- Preserve previous surface transversality on `D₂ j` (`j < k`, `b : Fin B`):
      have hkeep_surf : ∀ jb : Fin L × Fin B, ∃ ηj : ℝ, 0 < ηj ∧ (jb.1.1 < k → ∀ v : Euc4, ‖v‖ < ηj →
          (∀ x ∈ Metric.closedBall (c₂ idx) (2 * ρ₂ idx), e₂ idx (g x) + (relDiscBump (c₂ idx) (hρ₂_pos idx) x) • v ∈ (e₂ idx).target) →
          ∀ x ∈ D₂ jb.1, ∀ y ∈ D1, IsManifoldTransverseAt 4
            (relChartPert (e₂ idx) (c₂ idx) (hρ₂_pos idx) g (fun _ => v)) (surf jb.2) x y) := fun jb => by
        by_cases hj : jb.1.1 < k
        · obtain ⟨ηj, hηj_pos, hηj_spec⟩ :=
            exists_relChartPert_transverse_margin_fixed hV (isCompact_closedBall _ _)
              ((Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos jb.1])).trans (hcb₂_V jb.1))
              hg_sm (hsurf_sm jb.2) (hg_prev_surf jb.1 hj jb.2)
              (he₂_max idx) (hρ₂_pos idx) (hcb₂_V idx) (hg_src idx) hPtr_sm hPtr0
          exact ⟨ηj, hηj_pos, fun _ => hηj_spec⟩
        · exact ⟨1, zero_lt_one, fun h => False.elim (hj h)⟩
      choose η_surf hηsurf_pos hηsurf_spec using hkeep_surf
      have hηallsurf_ex : ∃ η_s : ℝ, 0 < η_s ∧ ∀ jb : Fin L × Fin B, η_s ≤ η_surf jb := by
        by_cases hBne : (Finset.univ : Finset (Fin L × Fin B)).Nonempty
        · exact ⟨Finset.univ.inf' hBne η_surf, (Finset.lt_inf'_iff hBne).mpr fun jb _ => hηsurf_pos jb,
            fun jb => Finset.inf'_le η_surf (Finset.mem_univ jb)⟩
        · refine ⟨1, zero_lt_one, fun jb => False.elim (hBne ⟨jb, Finset.mem_univ jb⟩)⟩
      obtain ⟨η_all_surf, hηallsurf_pos, hηallsurf_le⟩ := hηallsurf_ex
      -- Preserve previous `P_pts` and `curve'` avoidance on `K_prev := ⋃_{j < k} D₂ j`:
      let K_prev_D2 : Set (Euc 2) := ⋃ (j : Fin L) (_ : j.1 < k), D₂ j
      have hKprevD2_cpt : IsCompact K_prev_D2 := by
        have h := (Finset.univ.filter (fun j : Fin L => j.1 < k)).isCompact_biUnion
          (fun j _ => isCompact_closedBall (c₂ j) (ρ₂ j))
        convert h using 1; ext x; simp [K_prev_D2, D₂]
      have hKprevD2_V : K_prev_D2 ⊆ V := fun x hx => by
        rcases mem_iUnion₂.mp hx with ⟨j, _, hxj⟩
        exact hcb₂_V j (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos j]) hxj)
      let AvoidAll : Set M := P_pts ∪ ⋃ c : Fin C', curve' c '' K_c' c
      have hAvoid_cl : IsClosed AvoidAll :=
        hP_fin.isClosed.union (isClosed_iUnion_of_finite fun c => ((hKc'_cpt c).image (hcurve'_sm c).continuous).isClosed)
      have hprev_avoid : g '' K_prev_D2 ⊆ AvoidAllᶜ := by
        rintro _ ⟨x, hx, rfl⟩ hmem
        rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
        rcases hmem with hP | hC
        · exact hg_prev_pts j hj x hxj hP
        · rcases mem_iUnion.mp hC with ⟨c, t, ht, hEq⟩
          exact hg_prev_curve j hj c x hxj t ht hEq.symm
      obtain ⟨ε_av, hεav_pos, hεav_sub⟩ := (hKprevD2_cpt.image_of_continuousOn (hg_sm.continuousOn.mono hKprevD2_V)).exists_thickening_subset_open
        hAvoid_cl.isOpen_compl hprev_avoid
      obtain ⟨η_av, hηav_pos, hηav_spec⟩ :=
        exists_relChartPert_c0_margin hV hKprevD2_cpt hKprevD2_V hg_sm (he₂_max idx) (hρ₂_pos idx) (hcb₂_V idx) (hg_src idx)
          hPtr_sm hPtr0 hεav_pos
      let η_step : ℝ := min (min (min η_c0 η_imm) (min η_loc η_col))
        (min (min η_tgt η_all_src) (min (min η_all_self η_all_surf) η_av))
      have hηstep_pos : 0 < η_step :=
        lt_min (lt_min (lt_min hηc0_pos hηimm_pos) (lt_min hηloc_pos hηcol_pos))
          (lt_min (lt_min hηtgt_pos hηallsrc_pos) (lt_min (lt_min hηallself_pos hηallsurf_pos) hηav_pos))
      -- Now apply `exists_smooth_transverse_and_avoiding_fin_euc4` on `Metric.ball (c₂ idx) (5 * ρ₂ idx / 4)` in chart `e₂ idx`!
      let U_loc : Set (Euc 2) := Metric.ball (c₂ idx) (5 * ρ₂ idx / 4)
      have hUloc_open : IsOpen U_loc := Metric.isOpen_ball
      have hf_loc_cd : ContDiffOn ℝ ∞ (e₂ idx ∘ g) U_loc :=
        contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (he₂_max idx)).comp
          (hg_sm.mono ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos idx]))).trans (hcb₂_V idx)))
          fun z hz => hg_src idx ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hρ₂_pos idx]) hz), rfl⟩)
      -- Collect all surfaces meeting `(e₂ idx).source`: `g` on `V_far := (V \ closedBall (c₂ idx) (7 * ρ₂ idx / 4)) ∩ g⁻¹ (e₂ idx).source`,
      -- plus `surf b` on `surf b ⁻¹' (e₂ idx).source`!
      let V_far : Set (Euc 2) := (V \ Metric.closedBall (c₂ idx) (7 * ρ₂ idx / 4)) ∩ g ⁻¹' (e₂ idx).source
      have hVfar_open : IsOpen V_far :=
        (hg_sm.continuousOn.mono Set.sdiff_subset).isOpen_inter_preimage (hV.sdiff Metric.isClosed_closedBall) (e₂ idx).open_source
      have hVfar_diff : DifferentiableOn ℝ (e₂ idx ∘ g) V_far :=
        (contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (he₂_max idx)).comp
          (hg_sm.mono (by exact fun z hz => (by exact hz.1.1))) fun z hz => (by exact hz.2))).differentiableOn (by simp)
      let B' : ℕ := B + 1
      let V_s : Fin B' → Set (Euc 2) := Fin.snoc (fun b => surf b ⁻¹' (e₂ idx).source) V_far
      let g_s : Fin B' → Euc 2 → Euc4 := Fin.snoc (fun b => e₂ idx ∘ surf b) (e₂ idx ∘ g)
      have hVs_open : ∀ j : Fin B', IsOpen (V_s j) := fun j =>
        Fin.lastCases (by simpa [V_s, Fin.snoc_last] using hVfar_open)
          (fun b => by simpa [V_s, Fin.snoc_castSucc] using (e₂ idx).open_source.preimage (hsurf_sm b).continuous) j
      have hgs_diff : ∀ j : Fin B', DifferentiableOn ℝ (g_s j) (V_s j) := fun j =>
        Fin.lastCases (by simpa [g_s, V_s, Fin.snoc_last] using hVfar_diff)
          (fun b => by
            simpa [g_s, V_s, Fin.snoc_castSucc] using
              (contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (he₂_max idx)).comp
                (hsurf_sm b).contMDiffOn fun _ hz => hz)).differentiableOn (by simp)) j
      let P_loc : Set Euc4 := e₂ idx '' (P_pts ∩ (e₂ idx).source)
      have hPloc_fin : P_loc.Finite := (hP_fin.subset Set.inter_subset_left).image _
      let I_loc : Fin C' → Set (Euc 1) := fun c => curve' c ⁻¹' (e₂ idx).source
      let γ_loc : Fin C' → Euc 1 → Euc4 := fun c => e₂ idx ∘ curve' c
      have hγloc_diff : ∀ c : Fin C', DifferentiableOn ℝ (γ_loc c) (I_loc c) := fun c =>
        (contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (he₂_max idx)).comp
          (hcurve'_sm c).contMDiffOn fun _ hz => hz)).differentiableOn (by simp)
      obtain ⟨v, hv_norm, hv_tr, hv_pts, hv_curve⟩ :=
        exists_smooth_transverse_and_avoiding_fin_euc4 hUloc_open (hf_loc_cd.differentiableOn (by simp))
          hVs_open hgs_diff hPloc_fin hγloc_diff hηstep_pos
      have hv_tgt : ∀ x ∈ Metric.closedBall (c₂ idx) (2 * ρ₂ idx),
          e₂ idx (g x) + (relDiscBump (c₂ idx) (hρ₂_pos idx) x) • v ∈ (e₂ idx).target := fun x hx => by
        apply hηtgt_spec x hx
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (relDiscBump (c₂ idx) (hρ₂_pos idx)).nonneg]
        have hv1 : ‖v‖ < η_tgt := lt_of_lt_of_le hv_norm ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
        calc (relDiscBump (c₂ idx) (hρ₂_pos idx) x) * ‖v‖ ≤ 1 * ‖v‖ :=
              mul_le_mul_of_nonneg_right (relDiscBump (c₂ idx) (hρ₂_pos idx)).le_one (norm_nonneg _)
          _ < η_tgt := by linarith
      let g_next := relChartPert (e₂ idx) (c₂ idx) (hρ₂_pos idx) g (fun _ => v)
      obtain ⟨hgn_sm, _, hgn_core⟩ :=
        relChartPert_smooth hV hg_sm (he₂_max idx) (hρ₂_pos idx) (hcb₂_V idx) (hg_src idx) contDiff_const hv_tgt
      have hgn_far_eq : ∀ y ∈ Far idx, g_next y = g y := fun y hy =>
        relChartPert_eq_outside (e₂ idx) (c₂ idx) (hρ₂_pos idx) g (hg_src idx) _ fun hb =>
          hy.2 (Metric.ball_subset_ball (by linarith [hρ₂_pos idx]) hb)
      refine ⟨g_next, hgn_sm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hnot : x ∉ Metric.ball (c₂ idx) (7 * ρ₂ idx / 4) := fun hb =>
          not_lt_of_ge hx (mem_ball_zero_iff.mp (hcb₂_b2 idx (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hρ₂_pos idx]) hb))))
        exact (relChartPert_eq_outside (e₂ idx) (c₂ idx) (hρ₂_pos idx) g (hg_src idx) _ hnot).trans (hg_fix x hx)
      · intro x hx
        have h1 := hηc0_spec v (lt_of_lt_of_le hv_norm ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) x hx
        have h2 := hg_cl x hx
        calc dist (g_next x) (f_imm x) ≤ dist (g_next x) (g x) + dist (g x) (f_imm x) := dist_triangle _ _ _
          _ < ((k + 1 : ℕ) : ℝ) * (ε_eff / (4 * ((L : ℝ) + 1))) + ε_eff / (8 * ((L : ℝ) + 1)) := by push_cast; linarith
      · intro j
        exact hηsrc_spec j v (lt_of_lt_of_le hv_norm ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (Finset.inf'_le η_src (Finset.mem_univ j))))))
      · exact hηimm_spec v (lt_of_lt_of_le hv_norm ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) hv_tgt
      · exact hηloc_spec v (lt_of_lt_of_le hv_norm ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      · exact hηcol_spec v (lt_of_lt_of_le hv_norm ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      · intro j hj x hx y hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hηself_spec j hlt v (lt_of_lt_of_le hv_norm ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (Finset.inf'_le η_self (Finset.mem_univ j))))))) hv_tgt x hx y hy
        · have hjidx : j = idx := Fin.ext heq; subst hjidx
          intro hEq
          have hx_loc : x ∈ U_loc := Metric.closedBall_subset_ball (by linarith [hρ₂_pos idx]) hx
          have hx_src : g_next x ∈ (e₂ idx).source := (hgn_core x (Metric.ball_subset_closedBall hx_loc)).1
          have hy_src : g_next y ∈ (e₂ idx).source := hEq ▸ hx_src
          have hy_Vfar : y ∈ V_far := ⟨⟨hD2V hy.1, fun hcl => hy.2 (Metric.closedBall_subset_ball (by linarith [hρ₂_pos idx]) hcl)⟩,
            show g y ∈ (e₂ idx).source by rwa [← hgn_far_eq y hy]⟩
          have hev_x : (e₂ idx ∘ g_next) =ᶠ[𝓝 x] fun u => e₂ idx (g u) + v :=
            Filter.eventually_of_mem (hUloc_open.mem_nhds hx_loc) fun u hu => (hgn_core u (Metric.ball_subset_closedBall hu)).2
          have hev_y : (e₂ idx ∘ g_next) =ᶠ[𝓝 y] (e₂ idx ∘ g) :=
            Filter.eventually_of_mem ((hV.sdiff Metric.isClosed_closedBall).mem_nhds hy_Vfar.1) fun u hu => by
              change e₂ idx (relChartPert (e₂ idx) (c₂ idx) (hρ₂_pos idx) g (fun _ => v) u) = e₂ idx (g u)
              rw [relChartPert_eq_outside (e₂ idx) (c₂ idx) (hρ₂_pos idx) g (hg_src idx) _ fun hb => hu.2 (Metric.ball_subset_closedBall hb)]
          have htr_e := hv_tr (Fin.last B) x hx_loc y (by simpa [V_s, Fin.snoc_last] using hy_Vfar)
          have htr_e' : IsTransverseAt (e₂ idx ∘ g_next) (e₂ idx ∘ g_next) x y := fun hE => by
            have hE' : e₂ idx (g x) + v = e₂ idx (g y) := by
              change e₂ idx (g_next x) = e₂ idx (g_next y) at hE
              have hx_eq' : e₂ idx (g_next x) = e₂ idx (g x) + v := (hgn_core x (Metric.ball_subset_closedBall hx_loc)).2
              rw [← hx_eq', hE, hgn_far_eq y hy]
            have hspan := htr_e (by simpa [g_s, Fin.snoc_last] using hE')
            rw [hev_x.fderiv_eq, hev_y.fderiv_eq]; simpa [g_s, Fin.snoc_last] using hspan
          exact (isManifoldTransverseAt_iff_chart (hgn_sm.contMDiffAt (hV.mem_nhds (hcb₂_V idx (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos idx]) hx))))
            (hgn_sm.contMDiffAt (hV.mem_nhds (hD2V hy.1))) (he₂_max idx) hx_src hy_src).mpr htr_e' hEq
      · intro j hj b x hx y hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hηsurf_spec (j, b) hlt v (lt_of_lt_of_le hv_norm ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (hηallsurf_le (j, b))))))) hv_tgt x hx y hy
        · have hjidx : j = idx := Fin.ext heq; subst hjidx
          intro hEq
          have hx_loc : x ∈ U_loc := Metric.closedBall_subset_ball (by linarith [hρ₂_pos idx]) hx
          have hx_src : g_next x ∈ (e₂ idx).source := (hgn_core x (Metric.ball_subset_closedBall hx_loc)).1
          have hy_src : surf b y ∈ (e₂ idx).source := hEq ▸ hx_src
          have hev_x : (e₂ idx ∘ g_next) =ᶠ[𝓝 x] fun u => e₂ idx (g u) + v :=
            Filter.eventually_of_mem (hUloc_open.mem_nhds hx_loc) fun u hu => (hgn_core u (Metric.ball_subset_closedBall hu)).2
          have htr_e := hv_tr b.castSucc x hx_loc y (by simpa [V_s, Fin.snoc_castSucc] using hy_src)
          have htr_e' : IsTransverseAt (e₂ idx ∘ g_next) (e₂ idx ∘ surf b) x y := fun hE => by
            have hE' : e₂ idx (g x) + v = e₂ idx (surf b y) := by
              change e₂ idx (g_next x) = e₂ idx (surf b y) at hE
              have hx_eq' : e₂ idx (g_next x) = e₂ idx (g x) + v := (hgn_core x (Metric.ball_subset_closedBall hx_loc)).2
              rw [← hx_eq', hE]
            have hspan := htr_e (by simpa [g_s, Fin.snoc_castSucc] using hE')
            rw [hev_x.fderiv_eq]; simpa [g_s, Fin.snoc_castSucc] using hspan
          exact (isManifoldTransverseAt_iff_chart (hgn_sm.contMDiffAt (hV.mem_nhds (hcb₂_V idx (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos idx]) hx))))
            (hsurf_sm b).contMDiffAt (he₂_max idx) hx_src hy_src).mpr htr_e' hEq
      · intro j hj x hx hmemP
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · have hdist := hηav_spec v (lt_of_lt_of_le hv_norm ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) x
            (mem_iUnion₂.mpr ⟨j, hlt, hx⟩)
          exact hεav_sub (Metric.mem_thickening_iff.mpr ⟨g x, ⟨x, mem_iUnion₂.mpr ⟨j, hlt, hx⟩, rfl⟩, hdist⟩) (Or.inl hmemP)
        · have hjidx : j = idx := Fin.ext heq; subst hjidx
          have hx_loc : x ∈ U_loc := Metric.closedBall_subset_ball (by linarith [hρ₂_pos idx]) hx
          obtain ⟨hx_src, hx_eq⟩ := hgn_core x (Metric.ball_subset_closedBall hx_loc)
          exact hv_pts x hx_loc ⟨g_next x, ⟨hmemP, hx_src⟩, hx_eq⟩
      · intro j hj c x hx t ht hEq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · have hdist := hηav_spec v (lt_of_lt_of_le hv_norm ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) x
            (mem_iUnion₂.mpr ⟨j, hlt, hx⟩)
          exact hεav_sub (Metric.mem_thickening_iff.mpr ⟨g x, ⟨x, mem_iUnion₂.mpr ⟨j, hlt, hx⟩, rfl⟩, hdist⟩)
            (Or.inr (mem_iUnion.mpr ⟨c, t, ht, hEq.symm⟩))
        · have hjidx : j = idx := Fin.ext heq; subst hjidx
          have hx_loc : x ∈ U_loc := Metric.closedBall_subset_ball (by linarith [hρ₂_pos idx]) hx
          obtain ⟨hx_src, hx_eq⟩ := hgn_core x (Metric.ball_subset_closedBall hx_loc)
          have hct_src : t ∈ I_loc c := show curve' c t ∈ (e₂ idx).source from hEq ▸ hx_src
          have hx_eq' : e₂ idx (g_next x) = e₂ idx (g x) + v := hx_eq
          exact hv_curve c x hx_loc t hct_src (by change e₂ idx (g x) + v = e₂ idx (curve' c t); rw [← hx_eq', hEq])
  obtain ⟨g, hg_sm, hg_fix, hg_cl_imm, _, hg_imm, hg_loc, hg_col_inj,
    hg_self, hg_surf, hg_pts, hg_curve⟩ := htr_ind L le_rfl
  -- Combine `C^0` bounds: `dist (g x) (f₀ x) < ε_eff`!
  have hg_cl_eff : ∀ x ∈ D1, dist (g x) (f₀ x) < ε_eff := fun x hx => by
    have h1 := hg_cl_imm x hx
    have h2 := hfimm_cl x hx
    have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hf3 : (L : ℝ) * (ε_eff / (4 * ((L : ℝ) + 1))) ≤ ε_eff / 4 := by
      have : (L : ℝ) * (ε_eff / (4 * ((L : ℝ) + 1))) = ((L : ℝ) / ((L : ℝ) + 1)) * (ε_eff / 4) := by field_simp [hL1.ne']
      rw [this]; nlinarith [(div_le_one hL1).mpr (by linarith : (L : ℝ) ≤ (L : ℝ) + 1), hεeff_pos]
    have hf4 : ε_eff / (8 * ((L : ℝ) + 1)) ≤ ε_eff / 8 :=
      div_le_div_of_nonneg_left hεeff_pos.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) L])
    calc dist (g x) (f₀ x) ≤ dist (g x) (f_imm x) + dist (f_imm x) (f₀ x) := dist_triangle _ _ _
      _ < ε_eff := by linarith
  have hKr1_cov_D2 : ∀ x ∈ Kr1, ∃ j : Fin L, x ∈ D₂ j := fun x hx => by
    rcases mem_iUnion₂.mp (hs₂_cov hx) with ⟨a, has, hxa⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr (hs₂_fin.mem_toFinset.mpr has))
    exact ⟨j, Metric.ball_subset_closedBall hxa⟩
  -- Every self-double point `(x, y)` on `D1` is transverse!
  have hg_self_all : ∀ x ∈ D1, ∀ y ∈ D1, x ≠ y → IsManifoldTransverseAt 4 g g x y := by
    intro x hx y hy hne hEq
    have hfar : 3 * lam < dist x y := by
      by_contra hle; exact hne (hg_loc x hx y hy (not_lt.mp hle) hEq)
    by_cases hx1 : x ∈ Kr1
    · obtain ⟨j, hxj⟩ := hKr1_cov_D2 x hx1
      have hy_far : y ∈ Far j := ⟨hy, fun hb => by
        have h1 : dist x (c₂ j) ≤ lam / 4 := (Metric.mem_closedBall.mp hxj).trans (hρ₂_le j)
        have h2 : dist y (c₂ j) < lam / 2 := lt_of_lt_of_le (Metric.mem_ball.mp hb) (by linarith [hρ₂_le j])
        have htri : dist x y ≤ dist x (c₂ j) + dist (c₂ j) y := dist_triangle _ _ _
        rw [dist_comm (c₂ j) y] at htri; linarith⟩
      exact hg_self j j.2 x hxj y hy_far hEq
    · by_cases hy1 : y ∈ Kr1
      · obtain ⟨j, hyj⟩ := hKr1_cov_D2 y hy1
        have hx_far : x ∈ Far j := ⟨hx, fun hb => by
          have h1 : dist y (c₂ j) ≤ lam / 4 := (Metric.mem_closedBall.mp hyj).trans (hρ₂_le j)
          have h2 : dist x (c₂ j) < lam / 2 := lt_of_lt_of_le (Metric.mem_ball.mp hb) (by linarith [hρ₂_le j])
          have htri : dist x y ≤ dist x (c₂ j) + dist (c₂ j) y := dist_triangle _ _ _
          rw [dist_comm (c₂ j) y] at htri; linarith⟩
        exact isManifoldTransverseAt_symm (hg_self j j.2 y hyj x hx_far) hEq
      · exfalso
        have hxA : x ∈ A_col := ⟨(not_le.mp (by simpa [Kr1, mem_closedBall_zero_iff] using hx1)).le, mem_closedBall_zero_iff.mp hx⟩
        have hyA : y ∈ A_col := ⟨(not_le.mp (by simpa [Kr1, mem_closedBall_zero_iff] using hy1)).le, mem_closedBall_zero_iff.mp hy⟩
        have hxy3 : dist x y ≤ 3 := by
          calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
            _ ≤ 1 + 1 := add_le_add (by simpa [dist_zero_right] using hxA.2) (by simpa [dist_zero_left] using hyA.2)
            _ ≤ 3 := by norm_num
        exact hne (hg_col_inj x hxA y hyA hxy3 hEq)
  -- Finiteness of self-double points on `D1`:
  have hg_fin : {p : Euc 2 × Euc 2 | p.1 ∈ D1 ∧ p.2 ∈ D1 ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite := by
    have hsub : {p : Euc 2 × Euc 2 | p.1 ∈ D1 ∧ p.2 ∈ D1 ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2} ⊆
        (⋃ j : Fin L, {p : Euc 2 × Euc 2 | p.1 ∈ D₂ j ∧ p.2 ∈ Far j ∧ g p.1 = g p.2}) ∪
        (⋃ j : Fin L, (Prod.swap) '' {p : Euc 2 × Euc 2 | p.1 ∈ D₂ j ∧ p.2 ∈ Far j ∧ g p.1 = g p.2}) := by
      rintro ⟨x, y⟩ ⟨hx, hy, hne, hEq⟩
      have hfar : 3 * lam < dist x y := by by_contra hle; exact hne (hg_loc x hx y hy (not_lt.mp hle) hEq)
      by_cases hx1 : x ∈ Kr1
      · obtain ⟨j, hxj⟩ := hKr1_cov_D2 x hx1
        have hy_far : y ∈ Far j := ⟨hy, fun hb => by
          have h1 : dist x (c₂ j) ≤ lam / 4 := (Metric.mem_closedBall.mp hxj).trans (hρ₂_le j)
          have h2 : dist y (c₂ j) < lam / 2 := lt_of_lt_of_le (Metric.mem_ball.mp hb) (by linarith [hρ₂_le j])
          have htri := dist_triangle x (c₂ j) y; rw [dist_comm (c₂ j) y] at htri; linarith⟩
        exact Or.inl (mem_iUnion.mpr ⟨j, hxj, hy_far, hEq⟩)
      · by_cases hy1 : y ∈ Kr1
        · obtain ⟨j, hyj⟩ := hKr1_cov_D2 y hy1
          have hx_far : x ∈ Far j := ⟨hx, fun hb => by
            have h1 : dist y (c₂ j) ≤ lam / 4 := (Metric.mem_closedBall.mp hyj).trans (hρ₂_le j)
            have h2 : dist x (c₂ j) < lam / 2 := lt_of_lt_of_le (Metric.mem_ball.mp hb) (by linarith [hρ₂_le j])
            have htri := dist_triangle x (c₂ j) y; rw [dist_comm (c₂ j) y] at htri; linarith⟩
          exact Or.inr (mem_iUnion.mpr ⟨j, (y, x), ⟨hyj, hx_far, hEq.symm⟩, rfl⟩)
        · exfalso
          have hxA : x ∈ A_col := ⟨(not_le.mp (by simpa [Kr1, mem_closedBall_zero_iff] using hx1)).le, mem_closedBall_zero_iff.mp hx⟩
          have hyA : y ∈ A_col := ⟨(not_le.mp (by simpa [Kr1, mem_closedBall_zero_iff] using hy1)).le, mem_closedBall_zero_iff.mp hy⟩
          have hxy3 : dist x y ≤ 3 := by
            calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
              _ ≤ 1 + 1 := add_le_add (by simpa [dist_zero_right] using hxA.2) (by simpa [dist_zero_left] using hyA.2)
              _ ≤ 3 := by norm_num
          exact hne (hg_col_inj x hxA y hyA hxy3 hEq)
    have hfin_j : ∀ j : Fin L, {p : Euc 2 × Euc 2 | p.1 ∈ D₂ j ∧ p.2 ∈ Far j ∧ g p.1 = g p.2}.Finite := fun j =>
      finite_manifold_transverse_intersections (rfl : 2 + 2 = 4)
        (isCompact_closedBall _ _) hV ((Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos j])).trans (hcb₂_V j)) hg_sm
        (hFar_cpt j) hV (Set.sdiff_subset.trans hD2V) hg_sm (hg_self j j.2)
    exact ((Set.finite_iUnion hfin_j).union (Set.finite_iUnion fun j => (hfin_j j).image _)).subset hsub
  -- Double points strictly inside `OpenD2` (using `bdyCurve = curve' (Fin.last C)`!):
  have hg_dp_open : ∀ x ∈ D1, ∀ y ∈ D1, x ≠ y → g x = g y → ‖x‖ < 1 ∧ ‖y‖ < 1 := by
    have hnot_s1 : ∀ x ∈ D1, ∀ y ∈ D1, x ≠ y → g x = g y → ‖y‖ < 1 := fun x hx y hy hne hEq => by
      by_contra hge
      have hy1 : ‖y‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hy) (not_lt.mp hge)
      have hx1 : x ∈ Kr1 := by
        by_contra hnot
        have hxA : x ∈ A_col := ⟨(not_le.mp (by simpa [Kr1, mem_closedBall_zero_iff] using hnot)).le, mem_closedBall_zero_iff.mp hx⟩
        have hyA : y ∈ A_col := ⟨by linarith [hr₁₂, hr₂, hy1], hy1.le⟩
        have hxy3 : dist x y ≤ 3 := by
          calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
            _ ≤ 1 + 1 := add_le_add (by simpa [dist_zero_right] using hxA.2) (by simpa [dist_zero_left] using hyA.2)
            _ ≤ 3 := by norm_num
        exact hne (hg_col_inj x hxA y hyA hxy3 hEq)
      obtain ⟨j, hxj⟩ := hKr1_cov_D2 x hx1
      -- Express `y = (cos θ, sin θ)` for `θ ∈ [0, 2π]`!
      let zC : ℂ := ⟨y 0, y 1⟩
      have hzC_norm : ‖zC‖ = 1 := by
        have hsq : ‖zC‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have hysq : ‖y‖ ^ 2 = 1 := by rw [hy1]; norm_num
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hysq
          simpa [zC, Real.norm_eq_abs, sq_abs, sq] using hysq
        nlinarith only [hsq, norm_nonneg zC]
      let θ : ℝ := if 0 ≤ Complex.arg zC then Complex.arg zC else Complex.arg zC + 2 * Real.pi
      have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h1 := Complex.neg_pi_lt_arg zC; have h2 := Complex.arg_le_pi zC
        dsimp only [θ]; split_ifs with h0
        · exact ⟨h0, by linarith [Real.pi_pos]⟩
        · exact ⟨by linarith, by linarith [not_le.mp h0]⟩
      have hy_cs : y = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
        have hcos : Real.cos θ = y 0 := by
          have hc := Complex.cos_arg (show zC ≠ 0 by intro h0; rw [h0, norm_zero] at hzC_norm; norm_num at hzC_norm)
          rw [hzC_norm, div_one] at hc
          dsimp only [θ]; split_ifs
          · exact hc
          · rw [Real.cos_add_two_pi]; exact hc
        have hsin : Real.sin θ = y 1 := by
          have hs := Complex.sin_arg zC; rw [hzC_norm, div_one] at hs
          dsimp only [θ]; split_ifs
          · exact hs
          · rw [Real.sin_add_two_pi]; exact hs
        ext i; fin_cases i <;> [exact hcos.symm; exact hsin.symm]
      let t_θ : Euc 1 := WithLp.toLp 2 ![θ]
      have ht_mem : t_θ ∈ K_c' (Fin.last C) := by simpa [K_c', Fin.snoc_last, K_bdy, t_θ] using hθ_Icc
      have hcur_eq : curve' (Fin.last C) t_θ = g y := by
        have h1 : curve' (Fin.last C) t_θ = bdyCurve t_θ := by simp [curve', Fin.snoc_last]
        rw [h1]; change f₀ (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) = g y
        rw [← hy_cs, hg_fix y (by linarith)]
      exact hg_curve j j.2 (Fin.last C) x hxj t_θ ht_mem (hEq.trans hcur_eq.symm)
    exact fun x hx y hy hne hEq => ⟨hnot_s1 y hy x hx hne.symm hEq.symm, hnot_s1 x hx y hy hne hEq⟩
  refine ⟨g, hg_sm, hg_fix, fun x hx => lt_of_lt_of_le (hg_cl_eff x hx) (min_le_left _ _), ?_, ?_,
    hg_imm, hg_self_all, hg_fin, hg_dp_open, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hxK
    exact hεK_sub x hx (lt_of_lt_of_le (hg_cl_eff x hx) ((min_le_right _ _).trans (min_le_right _ _))) hxK
  · exact hε_ctrl g fun x hx => lt_of_lt_of_le (hg_cl_eff x hx) ((min_le_right _ _).trans (min_le_left _ _))
  · intro b x hx y hy
    obtain ⟨j, hxj⟩ := hKr1_cov_D2 x hx
    exact hg_surf j j.2 b x hxj y hy
  · intro x hx
    obtain ⟨j, hxj⟩ := hKr1_cov_D2 x hx
    exact hg_pts j j.2 x hxj
  · intro c x hx t ht
    obtain ⟨j, hxj⟩ := hKr1_cov_D2 x hx
    simpa [K_c', curve', Fin.snoc_castSucc] using hg_curve j j.2 c.castSucc x hxj t (by simpa [K_c', Fin.snoc_castSucc] using ht)

end RelGenericImmersion4D

end Poincare4DModern.Core

