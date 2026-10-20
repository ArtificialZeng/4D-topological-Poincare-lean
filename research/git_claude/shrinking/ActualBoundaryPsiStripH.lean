import ActualBoundaryPsiSourceTau

/-!
# E2.7b: the small tube strip in Hopf-annulus coordinates

Same task (CL-ACTUAL-BOUNDARY-PSI), source chart design. On the local arc `z = t/2` (`0 ≤ t ≤ 1`) the page chart is the
library local strip `annulusInclusion (localStrip (t, x))`, whose annulus coordinates are the library base homeomorphism
of `(longitudinal t, x)` (`baseHomeomorph`, the angle map being trivial at zero phase).

* **`baseHomeomorph_strip`**: before the negative bend (always for `s = false`; for `s = true` while
  `x/2 ≤ sigA t`), the base homeomorphism is `(longitudinal t, x) ↦ (sigA t, π/2 + x/2)` with
  `sigA t = gap (1 - 2t)` (`s = false`), `sigA t = gap - t (π + 2 gap)` (`s = true`).
* **`pageChart_local`**: `pageChart (t/2, x) = annulusPage (localStrip (t, x))` for `|x| ≤ ρ`.
* **`pageChart_hopf`**: so there `pageChart (t/2, x) = annulusPage (sigA t, e^{i(π/2 + x/2)})`: the strip crosses the
  Hopf annulus radially, at the meridian angle `π/2 + x/2`.

Not claimed: the source page chart, `Λ_n`, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge
open GeneratorCompressionDisk GeneratorAnnulusCut GeneratorSeifertSurface
open Poincare4D.BoundaryPeriodicLocal

variable (s : Bool)

/-- The Hopf-annulus height of the strip at local time `t`, before the negative bend. -/
def sigA (t : ℝ) : ℝ := if s then gap - t * (Real.pi + 2 * gap) else gap * (1 - 2 * t)

theorem longitudinal_eq (t : unitInterval) :
    longitudinal s t = leftParameter s + (t : ℝ) * (rightParameter s - leftParameter s) := by
  unfold longitudinal
  rw [AffineMap.lineMap_apply_ring']
  ring

theorem localCoordinates_zero (p : ℝ × ℝ) :
    (localCoordinates s (p.1, p.2, 0)).1 = (baseHomeomorph s p).1 ∧
      (localCoordinates s (p.1, p.2, 0)).2.1 = (baseHomeomorph s p).2 := by
  change (angleMap s (liftedBaseHomeomorph s (p.1, p.2, 0))).1 = _ ∧
    (angleMap s (liftedBaseHomeomorph s (p.1, p.2, 0))).2.1 = _
  unfold angleMap
  refine ⟨rfl, ?_⟩
  change (baseHomeomorph s (p.1, p.2)).2 + epsilon s * weight (baseHomeomorph s (p.1, p.2)).1 * 0 = _
  rw [mul_zero, add_zero]

/-- **The base homeomorphism along the strip, before the negative bend.** -/
theorem baseHomeomorph_strip (t : unitInterval) {x : ℝ} (hx : s = true → x / 2 ≤ sigA s t) :
    baseHomeomorph s (longitudinal s t, x) = (sigA s t, Real.pi / 2 + x / 2) := by
  rw [longitudinal_eq]
  cases s
  · change (-(leftParameter false + (t : ℝ) * (rightParameter false - leftParameter false)),
      Real.pi / 2 + x / 2) = _
    unfold sigA leftParameter rightParameter
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Prod.ext ?_ rfl
    dsimp only
    ring
  · have hx' := hx rfl
    unfold sigA at hx'
    simp only [↓reduceIte] at hx'
    change BoundaryPeriodicLocal.negativeBaseMap
      (leftParameter true + (t : ℝ) * (rightParameter true - leftParameter true), x) = _
    unfold BoundaryPeriodicLocal.negativeBaseMap sigA leftParameter rightParameter
    simp only [↓reduceIte]
    rw [BoundaryLocalFlowbox.graph_left (by linarith)]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

/-- The local strip coordinates before the bend. -/
theorem localStrip_coords (t : unitInterval) (x : closedBall (0 : ℝ) (rho s))
    (hx : s = true → (x : ℝ) / 2 ≤ sigA s t) :
    ((localStrip s (rho_protected s) (t, x)).1 : ℝ) = sigA s t ∧
      (localStrip s (rho_protected s) (t, x)).2 = Circle.exp (Real.pi / 2 + (x : ℝ) / 2) := by
  have h := localCoordinates_zero s (longitudinal s t, (x : ℝ))
  rw [baseHomeomorph_strip s t hx] at h
  refine ⟨h.1, ?_⟩
  change Circle.exp (localCoordinates s (longitudinal s t, (x : ℝ), 0)).2.1 = _
  rw [h.2]

theorem mem_closedBall_rho {x : ℝ} (h : |x| ≤ rho s) : x ∈ closedBall (0 : ℝ) (rho s) := by
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact h

/-- **The strip on the local arc is the library local strip.** -/
theorem pageChart_local (t : unitInterval) (x : Strip s) (hx : |(x : ℝ)| ≤ rho s) :
    pageChart s ((((t : ℝ) / 2 : ℝ) : loopCircle), x) =
      annulusPage s (localStrip s (rho_protected s) (t, ⟨(x : ℝ), mem_closedBall_rho s hx⟩)) := by
  apply Subtype.ext
  exact (annulusInclusion_localStrip s (rho_protected s) (t, ⟨(x : ℝ), mem_closedBall_rho s hx⟩)).symm

/-- The annulus point of height `σ` and meridian angle `α`. -/
def hopfPt (y : Icc (-gap) gap) (α : ℝ) : Annulus := (y, Circle.exp α)

/-- **The strip crosses the Hopf annulus radially before the bend.** -/
theorem pageChart_hopf (t : unitInterval) (x : Strip s) (hx : |(x : ℝ)| ≤ rho s)
    (hb : s = true → (x : ℝ) / 2 ≤ sigA s t) :
    ∃ hσ : sigA s t ∈ Icc (-gap) gap,
      pageChart s ((((t : ℝ) / 2 : ℝ) : loopCircle), x) = annulusPage s (hopfPt ⟨sigA s t, hσ⟩ (Real.pi / 2 + (x : ℝ) / 2)) := by
  have hc := localStrip_coords s t ⟨(x : ℝ), mem_closedBall_rho s hx⟩ hb
  have hσ : sigA s t ∈ Icc (-gap) gap := hc.1 ▸ (localStrip s (rho_protected s) (t, ⟨(x : ℝ), mem_closedBall_rho s hx⟩)).1.2
  refine ⟨hσ, ?_⟩
  rw [pageChart_local s t x hx]
  congr 1
  exact Prod.ext (Subtype.ext hc.1) hc.2

end Poincare4D.ActualBoundaryPsi
