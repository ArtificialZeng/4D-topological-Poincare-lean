import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Connected.Basic

/-!
# The standard 4-dimensional solid torus and Freedman's "lift" and "twist" moves

Freedman 1982, Theorem 7.4 (p. 423, Diagram 7.4) and Addendum B (p. 424): the shrinking homeomorphisms of a
Whitehead-type defining sequence of 4-dimensional solid tori `S¹ × D³` are compositions of a "lift"
("shears in the fourth coordinate") and a "twist" ("places each `T_{i+1}` in a fixed rod … tapered to the
identity near `∂T_i`"); the inclusions `T_{i+1} ⊂ int T_i` are null isotopic because homotopy implies isotopy
for 1-complexes in 4-manifolds. This file sets up the standard model `S¹ × ℝ × ℂ` (fibre `ℝ × ℂ ≅ ℝ³`, the
circle `Real.Angle`), the solid tori `solidTorus r = {‖fibre‖ ≤ r}`, and the two primitive ambient
homeomorphisms used by the unclasping (see `research/git_claude/docs/D7-GEOMETRIC-INPUTS.md`):

* `circleShear ρ`: `(θ, y) ↦ (θ + ρ y, y)`, a rotation of the circle factor by an angle depending on the fibre;
* `fibreTwist a β`: `(θ, y₁, w) ↦ (θ, y₁, e^{i a(θ,y₁) β(‖w‖)} w)`, a rotation of the plane `ℂ` of the fibre by
  an angle depending on `(θ, y₁)` and on `‖w‖`.

Both have explicit inverses (rotate back), fix every point where the angle vanishes, preserve the fibre norm —
hence every solid torus — and `solidTorus r` is connected, so they preserve the connected components of the tori.
Nothing about Whitehead curves is defined or proved here.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function

instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

instance : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))

instance : PathConnectedSpace Real.Angle :=
  inferInstanceAs (PathConnectedSpace (AddCircle (2 * Real.pi)))

/-- The ambient model `S¹ × ℝ × ℂ ≅ S¹ × ℝ³`. -/
abbrev Ambient : Type := Real.Angle × ℝ × ℂ

/-- The solid torus of radius `r`: fibre of (max) norm at most `r`. -/
def solidTorus (r : ℝ) : Set Ambient := {p | ‖p.2‖ ≤ r}

theorem mem_solidTorus {r : ℝ} {p : Ambient} : p ∈ solidTorus r ↔ ‖p.2‖ ≤ r := Iff.rfl

theorem solidTorus_eq_prod (r : ℝ) : solidTorus r = (univ : Set Real.Angle) ×ˢ closedBall (0 : ℝ × ℂ) r := by
  ext p
  simp [solidTorus]

theorem isClosed_solidTorus (r : ℝ) : IsClosed (solidTorus r) :=
  isClosed_le (continuous_snd.norm) continuous_const

theorem isCompact_solidTorus (r : ℝ) : IsCompact (solidTorus r) := by
  rw [solidTorus_eq_prod]
  exact isCompact_univ.prod (isCompact_closedBall _ _)

theorem isConnected_univ_angle : IsConnected (univ : Set Real.Angle) := isConnected_univ

theorem isConnected_solidTorus {r : ℝ} (hr : 0 ≤ r) : IsConnected (solidTorus r) := by
  rw [solidTorus_eq_prod]
  exact isConnected_univ_angle.prod
    ⟨⟨0, mem_closedBall_self hr⟩, (convex_closedBall (0 : ℝ × ℂ) r).isPreconnected⟩

theorem connectedComponentIn_solidTorus {r : ℝ} (hr : 0 ≤ r) {p : Ambient} (hp : p ∈ solidTorus r) :
    connectedComponentIn (solidTorus r) p = solidTorus r :=
  (isConnected_solidTorus hr).isPreconnected.connectedComponentIn hp

/-! ### The circle shear ("lift" in the circle direction) -/

/-- `(θ, y) ↦ (θ + ρ y, y)`: rotate the circle factor by the angle `ρ y`. -/
def circleShear (ρ : ℝ × ℂ → ℝ) (hρ : Continuous ρ) : Ambient ≃ₜ Ambient where
  toFun p := (p.1 + (ρ p.2 : Real.Angle), p.2)
  invFun p := (p.1 - (ρ p.2 : Real.Angle), p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun :=
    (continuous_fst.add (Real.Angle.continuous_coe.comp (hρ.comp continuous_snd))).prodMk continuous_snd
  continuous_invFun :=
    (continuous_fst.sub (Real.Angle.continuous_coe.comp (hρ.comp continuous_snd))).prodMk continuous_snd

theorem circleShear_apply (ρ : ℝ × ℂ → ℝ) (hρ : Continuous ρ) (p : Ambient) :
    circleShear ρ hρ p = (p.1 + (ρ p.2 : Real.Angle), p.2) := rfl

theorem circleShear_snd (ρ : ℝ × ℂ → ℝ) (hρ : Continuous ρ) (p : Ambient) :
    (circleShear ρ hρ p).2 = p.2 := rfl

theorem circleShear_apply_of_eq_zero (ρ : ℝ × ℂ → ℝ) (hρ : Continuous ρ) {p : Ambient}
    (h : ρ p.2 = 0) : circleShear ρ hρ p = p := by
  rw [circleShear_apply, h]
  simp

theorem circleShear_mem_solidTorus_iff (ρ : ℝ × ℂ → ℝ) (hρ : Continuous ρ) {r : ℝ} {p : Ambient} :
    circleShear ρ hρ p ∈ solidTorus r ↔ p ∈ solidTorus r := Iff.rfl

/-! ### The fibre twist ("twist" of the normal plane) -/

/-- The rotation angle of the fibre twist at `p`: `a (θ, y₁) * β ‖w‖`. -/
def twistAngle (a : Real.Angle × ℝ → ℝ) (β : ℝ → ℝ) (p : Ambient) : ℝ := a (p.1, p.2.1) * β ‖p.2.2‖

theorem continuous_twistAngle {a : Real.Angle × ℝ → ℝ} (ha : Continuous a) {β : ℝ → ℝ}
    (hβ : Continuous β) : Continuous (twistAngle a β) :=
  (ha.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
    (hβ.comp (continuous_snd.comp continuous_snd).norm)

/-- Rotating `w` by `e^{i t}` preserves its norm. -/
theorem norm_rotate (t : ℝ) (w : ℂ) : ‖Complex.exp ((t : ℂ) * Complex.I) * w‖ = ‖w‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem norm_rotate_neg (t : ℝ) (w : ℂ) : ‖Complex.exp (-(t : ℂ) * Complex.I) * w‖ = ‖w‖ := by
  rw [← Complex.ofReal_neg]
  exact norm_rotate (-t) w

/-- `(θ, y₁, w) ↦ (θ, y₁, e^{i a(θ,y₁) β(‖w‖)} w)`: rotate the plane of the fibre by an angle depending on the
other coordinates and on `‖w‖` (so that the angle is unchanged by the rotation and the inverse is the rotation
by the opposite angle). -/
def fibreTwist (a : Real.Angle × ℝ → ℝ) (ha : Continuous a) (β : ℝ → ℝ) (hβ : Continuous β) :
    Ambient ≃ₜ Ambient where
  toFun p := (p.1, p.2.1, Complex.exp ((twistAngle a β p : ℂ) * Complex.I) * p.2.2)
  invFun p := (p.1, p.2.1, Complex.exp (-(twistAngle a β p : ℂ) * Complex.I) * p.2.2)
  left_inv p := by
    obtain ⟨θ, y, w⟩ := p
    have hn : twistAngle a β (θ, y, Complex.exp ((twistAngle a β (θ, y, w) : ℂ) * Complex.I) * w) =
        twistAngle a β (θ, y, w) := by
      simp only [twistAngle, norm_rotate]
    simp only [hn, neg_mul, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  right_inv p := by
    obtain ⟨θ, y, w⟩ := p
    have hn : twistAngle a β (θ, y, Complex.exp (-(twistAngle a β (θ, y, w) : ℂ) * Complex.I) * w) =
        twistAngle a β (θ, y, w) := by
      simp only [twistAngle, norm_rotate_neg]
    show (θ, y, Complex.exp ((twistAngle a β (θ, y, Complex.exp (-(twistAngle a β (θ, y, w) : ℂ) *
      Complex.I) * w) : ℂ) * Complex.I) * (Complex.exp (-(twistAngle a β (θ, y, w) : ℂ) * Complex.I) * w))
      = (θ, y, w)
    rw [hn, ← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
  continuous_toFun := by
    refine continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk ?_)
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_twistAngle ha hβ)).mul continuous_const)).mul (continuous_snd.comp continuous_snd)
  continuous_invFun := by
    refine continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk ?_)
    exact (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
      (continuous_twistAngle ha hβ)).neg).mul continuous_const)).mul (continuous_snd.comp continuous_snd)

theorem fibreTwist_apply (a : Real.Angle × ℝ → ℝ) (ha : Continuous a) (β : ℝ → ℝ) (hβ : Continuous β)
    (p : Ambient) :
    fibreTwist a ha β hβ p = (p.1, p.2.1, Complex.exp ((twistAngle a β p : ℂ) * Complex.I) * p.2.2) := rfl

theorem fibreTwist_fst (a : Real.Angle × ℝ → ℝ) (ha : Continuous a) (β : ℝ → ℝ) (hβ : Continuous β)
    (p : Ambient) : (fibreTwist a ha β hβ p).1 = p.1 := rfl

theorem norm_snd_fibreTwist (a : Real.Angle × ℝ → ℝ) (ha : Continuous a) (β : ℝ → ℝ) (hβ : Continuous β)
    (p : Ambient) : ‖(fibreTwist a ha β hβ p).2‖ = ‖p.2‖ := by
  obtain ⟨θ, y, w⟩ := p
  simp only [fibreTwist_apply, Prod.norm_def, norm_rotate]

theorem fibreTwist_apply_of_eq_zero (a : Real.Angle × ℝ → ℝ) (ha : Continuous a) (β : ℝ → ℝ)
    (hβ : Continuous β) {p : Ambient} (h : twistAngle a β p = 0) : fibreTwist a ha β hβ p = p := by
  obtain ⟨θ, y, w⟩ := p
  simp only [fibreTwist_apply, h, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]

theorem fibreTwist_mem_solidTorus_iff (a : Real.Angle × ℝ → ℝ) (ha : Continuous a) (β : ℝ → ℝ)
    (hβ : Continuous β) {r : ℝ} {p : Ambient} :
    fibreTwist a ha β hβ p ∈ solidTorus r ↔ p ∈ solidTorus r := by
  simp only [mem_solidTorus, norm_snd_fibreTwist]

/-- A homeomorphism preserving every solid torus and fixing the complement of `solidTorus r` keeps the points
of `solidTorus r` in their connected component (there is only one). -/
theorem mem_connectedComponentIn_solidTorus {r : ℝ} (hr : 0 ≤ r) {p q : Ambient} (hp : p ∈ solidTorus r)
    (hq : q ∈ solidTorus r) : q ∈ connectedComponentIn (solidTorus r) p := by
  rw [connectedComponentIn_solidTorus hr hp]
  exact hq

end Poincare4D.BingShrinking.Whitehead

end
