import Poincare4D.KinkyPlumbing
import DifferentialGeometry.Topology.Homotopy.DeformationRetract
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
An actual strong deformation of the closed local plumbing crossing onto its
two axes. Clipped radial factors preserve each tube and fix the outer base
coordinate. On both actual signed outer ports only the normal coordinate is
contracted. No deformation retraction or framing assertion is an input.
-/

noncomputable section

namespace Poincare4D.LocalPlumbingRetraction

open Set Metric Topology ContinuousMap unitInterval
open KinkyPlumbing

def coefficient (C a b : ℝ) : ℝ := min 1 (max 0 (C * (a - b) / a))

theorem coefficient_nonneg (C a b : ℝ) : 0 ≤ coefficient C a b :=
  le_min zero_le_one (le_max_left _ _)

theorem coefficient_le_one (C a b : ℝ) : coefficient C a b ≤ 1 := min_le_left _ _

theorem coefficient_eq_zero {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hab : a ≤ b) :
    coefficient C a b = 0 := by
  have h : C * (a - b) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hC (sub_nonpos.mpr hab)) ha
  simp only [coefficient, max_eq_left h, min_eq_right zero_le_one]

theorem coefficient_eq_one {C a b : ℝ} (h : 1 ≤ C * (a - b) / a) :
    coefficient C a b = 1 := min_eq_left (h.trans (le_max_right _ _))

def scaled (C : ℝ) (p : Ambient) : Plane := coefficient C ‖p.1‖ ‖p.2‖ • p.1

theorem norm_scaled_le (C : ℝ) (p : Ambient) : ‖scaled C p‖ ≤ ‖p.1‖ := by
  rw [scaled, norm_smul, Real.norm_eq_abs, abs_of_nonneg (coefficient_nonneg _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (coefficient_le_one _ _ _)

/-- The scalar factor need not be continuous at the origin; its product with
the vanishing coordinate is continuous by the uniform norm bound. -/
theorem continuous_scaled (C : ℝ) : Continuous (scaled C) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.1 = 0
  · apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro q hq
    have hz : scaled C p = 0 := by simp [scaled, hp]
    rw [hz, dist_zero_right]
    calc
      ‖scaled C q‖ ≤ ‖q.1‖ := norm_scaled_le C q
      _ = dist q.1 p.1 := by rw [hp, dist_zero_right]
      _ ≤ dist q p := by change dist q.1 p.1 ≤ max (dist q.1 p.1) (dist q.2 p.2); exact le_max_left _ _
      _ < ε := hq
  · have hdiv : ContinuousAt (fun q : Ambient => C * (‖q.1‖ - ‖q.2‖) / ‖q.1‖) p :=
      (continuousAt_const.mul (continuous_fst.norm.continuousAt.sub
        continuous_snd.norm.continuousAt)).div continuous_fst.norm.continuousAt
          (norm_ne_zero_iff.mpr hp)
    exact (continuousAt_const.min (continuousAt_const.max hdiv)).smul continuous_fst.continuousAt

def retractionAmbient (C : ℝ) (p : Ambient) : Ambient := (scaled C p, scaled C p.swap)

theorem continuous_retractionAmbient (C : ℝ) : Continuous (retractionAmbient C) :=
  (continuous_scaled C).prodMk ((continuous_scaled C).comp continuous_swap)

theorem retraction_axes (C : ℝ) (hC : 0 ≤ C) (p : Ambient) :
    (retractionAmbient C p).1 = 0 ∨ (retractionAmbient C p).2 = 0 := by
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · left
    change coefficient C ‖p.1‖ ‖p.2‖ • p.1 = 0
    rw [coefficient_eq_zero hC (norm_nonneg _) h, zero_smul]
  · right
    change coefficient C ‖p.2‖ ‖p.1‖ • p.2 = 0
    rw [coefficient_eq_zero hC (norm_nonneg _) h, zero_smul]

theorem scaled_axis {C : ℝ} (hC : 1 ≤ C) (z : Plane) : scaled C (z, 0) = z := by
  by_cases hz : z = 0
  · simp [scaled, hz]
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have h : 1 ≤ C * (‖z‖ - ‖(0 : Plane)‖) / ‖z‖ := by simpa [hn] using hC
    change coefficient C ‖z‖ ‖(0 : Plane)‖ • z = z
    rw [coefficient_eq_one h, one_smul]

theorem retraction_fixed_axes {C : ℝ} (hC : 1 ≤ C) (p : Ambient)
    (hp : p.1 = 0 ∨ p.2 = 0) : retractionAmbient C p = p := by
  rcases p with ⟨z, w⟩
  rcases hp with hz | hw
  · change z = 0 at hz
    subst z
    exact Prod.ext (by simp [retractionAmbient, scaled]) (scaled_axis hC w)
  · change w = 0 at hw
    subst w
    exact Prod.ext (scaled_axis hC z) (by simp [retractionAmbient, scaled])

theorem retraction_mem_tube (C : ℝ) {r R : ℝ} {p : Ambient}
    (hp : p ∈ closedTube r R) : retractionAmbient C p ∈ closedTube r R :=
  ⟨(norm_scaled_le C p).trans hp.1, (norm_scaled_le C p.swap).trans hp.2⟩

theorem convex_closedTube (r R : ℝ) : Convex ℝ (closedTube r R) := by
  have heq : closedTube r R = closedBall (0 : Plane) R ×ˢ closedBall (0 : Plane) r := by
    ext p
    simp [closedTube]
  rw [heq]
  exact (convex_closedBall (0 : Plane) R).prod (convex_closedBall (0 : Plane) r)

def homotopyAmbient (C : ℝ) (p : I × Ambient) : Ambient :=
  AffineMap.lineMap p.2 (retractionAmbient C p.2) (p.1 : ℝ)

theorem continuous_homotopyAmbient (C : ℝ) : Continuous (homotopyAmbient C) := by
  unfold homotopyAmbient
  simp only [AffineMap.lineMap_apply_module]
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).smul
      ((continuous_retractionAmbient C).comp continuous_snd))

theorem homotopy_mem_cross (C : ℝ) {r R : ℝ} (t : I) {p : Ambient}
    (hp : p ∈ closedCrossSet r R) : homotopyAmbient C (t, p) ∈ closedCrossSet r R := by
  rcases hp with hp | hp
  · exact Or.inl ((convex_closedTube r R).lineMap_mem hp (retraction_mem_tube C hp) t.2)
  · exact Or.inr ((convex_closedTube R r).lineMap_mem hp (retraction_mem_tube C hp) t.2)

def axisSet (r R : ℝ) : Set (closedCrossSet r R) :=
  {p | (p : Ambient).1 = 0 ∨ (p : Ambient).2 = 0}

theorem ratio_ge_one {r R : ℝ} (hr : 0 ≤ r) (hrr : r < R) : 1 ≤ R / (R - r) :=
  (le_div_iff₀ (sub_pos.mpr hrr)).mpr (by linarith)

/-- The actual strong deformation retract of the closed crossing onto axes. -/
def strongDeformationRetractAxes {r R : ℝ} (hr : 0 ≤ r) (hrr : r < R) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract (axisSet r R) where
  retraction := ⟨fun p => ⟨⟨retractionAmbient (R / (R - r)) p,
      p.2.elim (fun hp => Or.inl (retraction_mem_tube _ hp))
        (fun hp => Or.inr (retraction_mem_tube _ hp))⟩,
      retraction_axes _ (zero_le_one.trans (ratio_ge_one hr hrr)) p⟩,
    (((continuous_retractionAmbient _).comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  homotopy := {
    toHomotopy := {
      toFun := fun p => ⟨homotopyAmbient (R / (R - r)) (p.1, p.2), homotopy_mem_cross _ p.1 p.2.2⟩
      continuous_toFun := ((continuous_homotopyAmbient _).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := by intro p; apply Subtype.ext; exact AffineMap.lineMap_apply_zero _ _
      map_one_left := by intro p; apply Subtype.ext; exact AffineMap.lineMap_apply_one _ _
    }
    prop' := by
      intro t p hp
      apply Subtype.ext
      change AffineMap.lineMap (p : Ambient) (retractionAmbient _ p) (t : ℝ) = p
      rw [retraction_fixed_axes (ratio_ge_one hr hrr) p hp, AffineMap.lineMap_same]
      rfl
  }

theorem coefficient_outer {r R b : ℝ} (hr : 0 ≤ r) (hrr : r < R) (hb : b ≤ r) :
    coefficient (R / (R - r)) R b = 1 := by
  have hR : 0 < R := hr.trans_lt hrr
  have hden : 0 < R - r := sub_pos.mpr hrr
  apply coefficient_eq_one
  have heq : (R / (R - r)) * (R - b) / R = (R - b) / (R - r) := by
    field_simp
  rw [heq]
  exact (le_div_iff₀ hden).mpr (by linarith)

theorem retraction_outer {r R : ℝ} (hr : 0 ≤ r) (hrr : r < R)
    (z w : Plane) (hz : ‖z‖ = R) (hw : ‖w‖ ≤ r) :
    retractionAmbient (R / (R - r)) (z, w) = (z, 0) := by
  apply Prod.ext
  · change coefficient _ ‖z‖ ‖w‖ • z = z
    rw [hz, coefficient_outer hr hrr hw, one_smul]
  · change coefficient _ ‖w‖ ‖z‖ • w = 0
    rw [coefficient_eq_zero (zero_le_one.trans (ratio_ge_one hr hrr)) (norm_nonneg _)
      (by rw [hz]; exact hw.trans hrr.le), zero_smul]

/-- The exact normal contraction on the left physical outer port. -/
theorem homotopy_outer {r R : ℝ} (hr : 0 ≤ r) (hrr : r < R)
    (z w : Plane) (hz : ‖z‖ = R) (hw : ‖w‖ ≤ r) (t : I) :
    homotopyAmbient (R / (R - r)) (t, (z, w)) = (z, (1 - (t : ℝ)) • w) := by
  change AffineMap.lineMap (z, w) (retractionAmbient _ (z, w)) (t : ℝ) = _
  rw [retraction_outer hr hrr z w hz hw]
  ext <;> simp [AffineMap.lineMap_apply_module]
  ring

theorem retraction_signedSwap (C : ℝ) (negative : Bool) (p : Ambient) :
    retractionAmbient C (signedSwap negative p) = signedSwap negative (retractionAmbient C p) := by
  apply Prod.ext
  · change coefficient C ‖planeTwist negative p.2‖ ‖planeTwist negative p.1‖ •
      planeTwist negative p.2 = planeTwist negative (coefficient C ‖p.2‖ ‖p.1‖ • p.2)
    rw [norm_planeTwist, norm_planeTwist]
    exact ((planeTwist negative).map_smul _ _).symm
  · change coefficient C ‖planeTwist negative p.1‖ ‖planeTwist negative p.2‖ •
      planeTwist negative p.1 = planeTwist negative (coefficient C ‖p.1‖ ‖p.2‖ • p.1)
    rw [norm_planeTwist, norm_planeTwist]
    exact ((planeTwist negative).map_smul _ _).symm

/-- The same precise normal contraction in the actual signed right chart. -/
theorem homotopy_signed_outer {r R : ℝ} (hr : 0 ≤ r) (hrr : r < R)
    (negative : Bool) (z w : Plane) (hz : ‖z‖ = R) (hw : ‖w‖ ≤ r) (t : I) :
    homotopyAmbient (R / (R - r)) (t, signedSwap negative (z, w)) =
      signedSwap negative (z, (1 - (t : ℝ)) • w) := by
  have heq : homotopyAmbient (R / (R - r)) (t, signedSwap negative (z, w)) =
      signedSwap negative (homotopyAmbient (R / (R - r)) (t, (z, w))) := by
    simp only [homotopyAmbient, retraction_signedSwap, AffineMap.lineMap_apply_module,
      map_add, map_smul]
  rw [heq, homotopy_outer hr hrr z w hz hw t]

end Poincare4D.LocalPlumbingRetraction
