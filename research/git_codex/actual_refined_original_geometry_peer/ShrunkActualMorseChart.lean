import ActualNativeLevelSpheres

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.RegularMorseSphereLevels
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres

variable {n k : ℕ} {hk : k≤n} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
variable {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}

/-- Shrink the certified radii, retaining the ORIGINAL chart and point.
The resulting closed handle is a newly smaller actual handle; it is not
silently identified with the original closed handle. -/
def shrink (D : MorseChart n k hk c I f) (s : ℝ) (hs : 0<s)
    (hR : s≤D.R) (hS : s≤D.smoothRadius) : MorseChart n k hk c I f where
  p := D.p
  R := s
  smoothRadius := s
  ε := s^2/4
  χ := D.χ
  map_zero := D.map_zero
  radius_pos := hs
  smoothRadius_pos := hs
  epsilon_pos := by positivity
  sqrt_two_epsilon_le_radius := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hs.le,by nlinarith [sq_nonneg s]⟩
  normalForm_on := fun y hy => D.normalForm_on y (hy.trans hR)
  closedBall_subset_source := fun y hy => D.closedBall_subset_source y (hy.trans hR)
  contMDiffOn := D.contMDiffOn.mono (Metric.ball_subset_ball hS)
  symm_contMDiffOn := D.symm_contMDiffOn.mono
    (image_mono (Metric.ball_subset_ball hS))

theorem shrink_same_chart (D : MorseChart n k hk c I f) (s : ℝ) (hs : 0<s)
    (hR : s≤D.R) (hS : s≤D.smoothRadius) :
    (shrink D s hs hR hS).χ=D.χ ∧ (shrink D s hs hR hS).p=D.p := ⟨rfl,rfl⟩

theorem shrink_handleRadius (D : MorseChart n k hk c I f) (s : ℝ) (hs : 0<s)
    (hR : s≤D.R) (hS : s≤D.smoothRadius) :
    handleRadius (shrink D s hs hR hS)=s/4 := by
  simp [handleRadius,shrink]

theorem shrink_handleHeight (D : MorseChart n k hk c I f) (s : ℝ) (hs : 0<s)
    (hR : s≤D.R) (hS : s≤D.smoothRadius) :
    handleHeight (shrink D s hs hR hS)=s^2/16 := by
  simp [handleHeight,shrink]

/-- The positive radius is selected from original geometric radii and the
actual punctured critical-value gap, without a desired level as input. -/
def gapRadius (D : MorseChart n k hk c I f) (δ : ℝ) : ℝ :=
  min D.R (min D.smoothRadius (min 1 δ))/2

theorem gapRadius_bounds (D : MorseChart n k hk c I f) {δ : ℝ} (hδ : 0<δ) :
    0<gapRadius D δ ∧ gapRadius D δ≤D.R ∧ gapRadius D δ≤D.smoothRadius ∧
      gapRadius D δ≤1 ∧ gapRadius D δ≤δ := by
  have hpos : 0<min D.R (min D.smoothRadius (min 1 δ)) :=
    lt_min D.radius_pos (lt_min D.smoothRadius_pos (lt_min zero_lt_one hδ))
  have hhalf := half_le_self hpos.le
  refine ⟨half_pos hpos,hhalf.trans (min_le_left _ _),
    hhalf.trans ((min_le_right _ _).trans (min_le_left _ _)),
    hhalf.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
    hhalf.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

def gapChart (D : MorseChart n k hk c I f) {δ : ℝ} (hδ : 0<δ) :
    MorseChart n k hk c I f :=
  shrink D (gapRadius D δ) (gapRadius_bounds D hδ).1
    (gapRadius_bounds D hδ).2.1 (gapRadius_bounds D hδ).2.2.1

/-- BOTH true sphere heights are inside the two punctured sides of the gap.
This is actual radius arithmetic, not an added sphere-regularity premise. -/
theorem gapChart_sphere_levels (D : MorseChart n k hk c I f) {δ : ℝ} (hδ : 0<δ) :
    c<c+(handleRadius (gapChart D hδ))^2/2 ∧
    c+(handleRadius (gapChart D hδ))^2/2<c+δ ∧
    c-δ<c-handleHeight (gapChart D hδ) ∧ c-handleHeight (gapChart D hδ)<c := by
  have hs := gapRadius_bounds D hδ
  have hsq : (gapRadius D δ)^2≤gapRadius D δ := by nlinarith [sq_nonneg (gapRadius D δ)]
  have hsqpos : 0<(gapRadius D δ)^2 := sq_pos_of_pos hs.1
  simp only [gapChart,shrink_handleRadius,shrink_handleHeight]
  constructor
  · nlinarith
  constructor
  · nlinarith [hs.2.2.2.2]
  constructor <;> nlinarith [hs.2.2.2.2]

theorem gapChart_same_chart (D : MorseChart n k hk c I f) {δ : ℝ} (hδ : 0<δ) :
    (gapChart D hδ).χ=D.χ ∧ (gapChart D hδ).p=D.p := ⟨rfl,rfl⟩

/-- The actual levels stay strictly before the explicit half-gap anchors. -/
theorem gapChart_half_gap (D : MorseChart n k hk c I f) {δ : ℝ} (hδ : 0<δ) :
    c+(handleRadius (gapChart D hδ))^2/2<c+δ/2 ∧
      c-δ/2<c-handleHeight (gapChart D hδ) := by
  have hs := gapRadius_bounds D hδ
  have hsq : (gapRadius D δ)^2≤gapRadius D δ := by nlinarith
  simp only [gapChart,shrink_handleRadius,shrink_handleHeight]
  constructor <;> nlinarith [hs.2.2.2.2]

/-- Values of the genuine reference-defined sphere maps, rather than newly
invented model spheres or assumed memberships. -/
theorem gapChart_actual_sphere_values (D : MorseChart n k hk c I f) {δ : ℝ} (hδ : 0<δ) :
    (∀v, c<f (beltSphereAt (gapChart D hδ) v).val ∧
      f (beltSphereAt (gapChart D hδ) v).val<c+δ) ∧
    ∀u, c-δ<f (attachingSphereAt (gapChart D hδ) u).val ∧
      f (attachingSphereAt (gapChart D hδ) u).val<c := by
  have h := gapChart_sphere_levels D hδ
  constructor
  · intro v
    rw [(beltSphereAt (gapChart D hδ) v).property]
    exact ⟨h.1,h.2.1⟩
  · intro u
    rw [(attachingSphereAt (gapChart D hδ) u).property]
    exact ⟨h.2.2.1,h.2.2.2⟩

end Poincare4D.RegularMorseSphereLevels
