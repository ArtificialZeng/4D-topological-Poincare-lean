import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# DS-011 (proposed): the axial slide, model layer

The slide tapers a reparametrisation `f` of the axis into the identity on the transverse radius:

`slideFun f r p = ((1 - c) * f p.1 + c * p.1, p.2)` with `c = min 1 (‖p.2‖ / r)`.

It fixes everything outside `Icc a b ×ˢ closedBall 0 r`, maps the axis `(s,0)` to `(f s, 0)`, and is
a homeomorphism of `ℝ × E3`.  This is a model-level building block for the local-to-global tube
assembly; it makes no manifold or tube claim.
-/

open Set Metric

noncomputable section

namespace DSTubeModel

abbrev E3 := EuclideanSpace ℝ (Fin 3)

abbrev Model := ℝ × E3

/-- The axial slide with taper radius `r`. -/
def slideFun (f : ℝ → ℝ) (r : ℝ) (p : Model) : Model :=
  ((1 - min 1 (‖p.2‖ / r)) * f p.1 + min 1 (‖p.2‖ / r) * p.1, p.2)

/-- The scalar taper. -/
def taper (r t : ℝ) : ℝ := min 1 (t / r)

theorem taper_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) : 0 ≤ taper r t := by
  unfold taper
  positivity

theorem taper_le_one (r t : ℝ) : taper r t ≤ 1 := by
  unfold taper
  exact min_le_left _ _

theorem taper_eq_one {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) : taper r t = 1 := by
  unfold taper
  rw [min_eq_left]
  rw [le_div_iff₀ hr]
  linarith

/-- The one-variable interpolation `(1-c)·f + c·id`. -/
def fiberFun (f : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℝ := (1 - c) * f x + c * x

theorem fiberFun_strictMono {f : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hf : StrictMono f) : StrictMono (fiberFun f c) := by
  intro x y hxy
  by_cases hc : c = 1
  · subst hc
    simpa [fiberFun] using hxy
  · have hc1' : c < 1 := lt_of_le_of_ne hc1 hc
    have h1 : (1 - c) * f x < (1 - c) * f y := by
      have hpos : 0 < 1 - c := by linarith
      exact mul_lt_mul_of_pos_left (hf hxy) hpos
    have h2 : c * x ≤ c * y := mul_le_mul_of_nonneg_left (le_of_lt hxy) hc0
    show (1 - c) * f x + c * x < (1 - c) * f y + c * y
    linarith [h1, h2]

theorem fiberFun_continuous {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    Continuous (fiberFun f c) := by
  unfold fiberFun
  fun_prop

end DSTubeModel
