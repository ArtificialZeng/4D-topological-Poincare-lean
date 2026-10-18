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

namespace DSTubeModel

open Filter

/-- Pointwise lower bound: a convex combination is at least the minimum of its parts. -/
theorem fiberFun_ge_min {f : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) :
    min (f x) x ≤ fiberFun f c x := by
  have h1 : (1 - c) * min (f x) x ≤ (1 - c) * f x :=
    mul_le_mul_of_nonneg_left (min_le_left (f x) x) (by linarith)
  have h2 : c * min (f x) x ≤ c * x :=
    mul_le_mul_of_nonneg_left (min_le_right (f x) x) hc0
  have hsum : (1 - c) * min (f x) x + c * min (f x) x ≤ fiberFun f c x := by
    unfold fiberFun
    linarith
  rwa [show (1 - c) * min (f x) x + c * min (f x) x = min (f x) x by ring] at hsum

/-- Pointwise upper bound: a convex combination is at most the maximum of its parts. -/
theorem fiberFun_le_max {f : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) :
    fiberFun f c x ≤ max (f x) x := by
  have h1 : (1 - c) * f x ≤ (1 - c) * max (f x) x :=
    mul_le_mul_of_nonneg_left (le_max_left (f x) x) (by linarith)
  have h2 : c * x ≤ c * max (f x) x :=
    mul_le_mul_of_nonneg_left (le_max_right (f x) x) hc0
  have hsum : fiberFun f c x ≤ (1 - c) * max (f x) x + c * max (f x) x := by
    unfold fiberFun
    linarith
  rwa [show (1 - c) * max (f x) x + c * max (f x) x = max (f x) x by ring] at hsum

/-- The interpolated map tends to `+∞` (resp. `-∞`) at `+∞` (resp. `-∞`). -/
theorem fiberFun_tendsto_atTop {f : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hftop : Tendsto f atTop atTop) (hbot : Tendsto f atBot atBot) :
    Tendsto (fiberFun f c) atTop atTop ∧ Tendsto (fiberFun f c) atBot atBot := by
  constructor
  · refine (Filter.tendsto_atTop (f := atTop) (m := fiberFun f c)).2 ?_
    intro A
    have h1 : ∀ᶠ x : ℝ in atTop, A ≤ f x := hftop.eventually (eventually_ge_atTop A)
    have h2 : ∀ᶠ x : ℝ in atTop, A ≤ x := eventually_ge_atTop A
    filter_upwards [h1, h2] with x hx1 hx2
    exact le_trans (le_min hx1 hx2) (fiberFun_ge_min hc0 hc1 x)
  · refine (Filter.tendsto_atBot (f := atBot) (m := fiberFun f c)).2 ?_
    intro A
    have h1 : ∀ᶠ x : ℝ in atBot, f x ≤ A := hbot.eventually (eventually_le_atBot A)
    have h2 : ∀ᶠ x : ℝ in atBot, x ≤ A := eventually_le_atBot A
    filter_upwards [h1, h2] with x hx1 hx2
    exact le_trans (fiberFun_le_max hc0 hc1 x) (max_le hx1 hx2)

/-- The interpolated map is surjective when `f` is a real order isomorphism. -/
theorem fiberFun_surjective (f : ℝ ≃o ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Function.Surjective (fiberFun f c) := by
  intro y
  obtain ⟨htop, hbot⟩ := fiberFun_tendsto_atTop hc0 hc1
    (OrderIso.tendsto_atTop f) (OrderIso.tendsto_atBot f)
  obtain ⟨b, hb⟩ : ∃ b, y < fiberFun f c b :=
    (htop.eventually (eventually_gt_atTop y)).exists
  obtain ⟨a, ha⟩ : ∃ a, fiberFun f c a < y :=
    (hbot.eventually (eventually_lt_atBot y)).exists
  have hle : a ≤ b := by
    by_contra h
    push_neg at h
    have hmono : fiberFun f c b ≤ fiberFun f c a :=
      (fiberFun_strictMono hc0 hc1 f.strictMono).monotone (le_of_lt h)
    linarith
  have hcont : Continuous (fiberFun f c) := fiberFun_continuous f.continuous c
  have hmem : y ∈ Set.Icc (fiberFun f c a) (fiberFun f c b) := ⟨le_of_lt ha, le_of_lt hb⟩
  obtain ⟨x, hx⟩ := intermediate_value_univ a b hcont hmem
  exact ⟨x, hx⟩

/-- The interpolated map as a homeomorphism of `ℝ`. -/
noncomputable def fiberHomeo (f : ℝ ≃o ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fiberFun f c) (fiberFun_strictMono hc0 hc1 f.strictMono)
    (fiberFun_surjective f hc0 hc1)).toHomeomorph

theorem fiberHomeo_apply (f : ℝ ≃o ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) :
    fiberHomeo f c hc0 hc1 x = fiberFun f c x := rfl

end DSTubeModel
