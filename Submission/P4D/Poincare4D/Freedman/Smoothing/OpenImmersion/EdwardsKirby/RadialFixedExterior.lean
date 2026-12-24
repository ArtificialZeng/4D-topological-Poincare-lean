import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.Homeomorph.RadialCompactification
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

noncomputable section

/-!
# Fixed exteriors in the actual radial and Alexander constructions

Edwards--Kirby, printed p.69, first extends the bounded handle map by the
identity to the whole Euclidean space and then uses the full-dimensional
radial expansion. These lemmas retain its fixed attaching-side exterior.
They do not construct the bounded handle map or its relative torus lift.
-/

noncomputable section
set_option autoImplicit false

open Set Metric Topology OpenPartialHomeomorph

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Full radial compactification preserves a fixed set stable under outward
dilations. No corresponding assertion is made for arbitrary fixed sets. -/
theorem radialCompactification_eqOn_of_outward_invariant
    (f : E ≃ₜ E) {C : ℝ} (hf : ∀ x, ‖f x - x‖ ≤ C) {S : Set E}
    (hS : ∀ t : ℝ, 1 ≤ t → MapsTo (fun x : E => t • x) S S)
    (hfix : EqOn f id S) : EqOn (f.radialCompactification hf) id S := by
  intro x hx
  rw [radialCompactification_apply]
  by_cases hx2 : x ∈ ball (0 : E) 2
  · rw [radialCompression.symm.conjugateMap_of_mem f hx2,
      OpenPartialHomeomorph.symm_symm]
    have hm : 0 < min 1 (2 - ‖x‖) :=
      lt_min zero_lt_one (sub_pos.mpr (mem_ball_zero_iff.mp hx2))
    have hinv : 1 ≤ (min 1 (2 - ‖x‖))⁻¹ :=
      (one_le_inv₀ hm).mpr (min_le_left _ _)
    have he : radialCompression.symm x ∈ S := by
      rw [radialCompression_symm_apply]
      exact hS _ hinv hx
    rw [hfix he]
    exact (radialCompression (E := E)).right_inv hx2
  · exact radialCompression.symm.conjugateMap_of_notMem f hx2

/-- The same outward-invariant fixed set survives the actual Alexander
rescaling throughout the unit time interval. -/
theorem rescale_eqOn_of_outward_invariant (f : E ≃ₜ E) {S : Set E}
    (hS : ∀ r : ℝ, 1 ≤ r → MapsTo (fun x : E => r • x) S S)
    (hfix : EqOn f id S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    EqOn (f.rescale t) id S := by
  intro x hx
  by_cases ht0 : t = 0
  · simp [ht0]
  · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hi : 1 ≤ t⁻¹ := (one_le_inv₀ htp).mpr ht.2
    rw [rescale_apply_of_ne_zero _ ht0, hfix (hS _ hi hx)]
    exact smul_inv_smul₀ ht0 x

omit [NormedSpace ℝ E] in
/-- Inverse maps fix any set which is pointwise fixed by the forward map. -/
theorem symm_eqOn_of_eqOn_id (f : E ≃ₜ E) {S : Set E} (hfix : EqOn f id S) :
    EqOn f.symm id S := by
  intro x hx
  exact f.injective ((f.apply_symm_apply x).trans (hfix hx).symm)

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- A coordinate-slab exterior is stable under outward dilations. This
includes both attaching faces and the entire exterior beyond them. -/
theorem mapsTo_coordinate_exterior_smul (i : ι) (a : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    MapsTo (fun x : ι → ℝ => t • x) {x | a ≤ |x i|} {x | a ≤ |x i|} := by
  intro x hx
  change a ≤ |t * x i|
  rw [abs_mul, abs_of_nonneg (zero_le_one.trans ht)]
  exact hx.trans (le_mul_of_one_le_left (abs_nonneg _) ht)

/-- The actual full-dimensional radial compactification fixes the complete
coordinate-slab exterior in both directions. -/
theorem radialCompactification_coordinate_exterior
    (f : (ι → ℝ) ≃ₜ (ι → ℝ)) {C : ℝ} (hf : ∀ x, ‖f x - x‖ ≤ C)
    (i : ι) (a : ℝ) (hfix : EqOn f id {x | a ≤ |x i|}) :
    EqOn (f.radialCompactification hf) id {x | a ≤ |x i|} ∧
    EqOn (f.radialCompactification hf).symm id {x | a ≤ |x i|} := by
  have h := f.radialCompactification_eqOn_of_outward_invariant hf
    (fun _ ht => mapsTo_coordinate_exterior_smul i a ht) hfix
  exact ⟨h, (f.radialCompactification hf).symm_eqOn_of_eqOn_id h⟩

/-- Positive rescaling changes the exact slab threshold by that same scale. -/
theorem rescale_coordinate_exterior (f : (ι → ℝ) ≃ₜ (ι → ℝ))
    (i : ι) (a : ℝ) (hfix : EqOn f id {x | a ≤ |x i|})
    {t : ℝ} (ht : 0 < t) : EqOn (f.rescale t) id {x | t * a ≤ |x i|} := by
  intro x hx
  have he : t * |(t⁻¹ • x) i| = |x i| := by
    change t * |t⁻¹ * x i| = |x i|
    rw [abs_mul, abs_inv, abs_of_pos ht, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have hi : a ≤ |(t⁻¹ • x) i| := by
    have hx' : t * a ≤ |x i| := hx
    nlinarith
  rw [rescale_apply_of_ne_zero _ ht.ne', hfix hi]
  exact smul_inv_smul₀ ht.ne' x

/-- The same inner `2/3` scaling, actual radial compactification and outer
`3/2` scaling used by the accepted extension retain the original slab
threshold, including both fixed sides throughout the Alexander isotopy.
The bounded map fixing that exterior is still a genuine input. -/
theorem scaled_radial_alexander_coordinate_exterior
    (f : (ι → ℝ) ≃ₜ (ι → ℝ)) {C : ℝ} (hf : ∀ x, ‖f x - x‖ ≤ C)
    (i : ι) (a : ℝ) (hfix : EqOn f id {x | a ≤ |x i|}) :
    let g := f.rescale (2 / 3 : ℝ)
    let hb := f.norm_rescale_sub_le hf (2 / 3 : ℝ)
    let G := (g.radialCompactification hb).rescale (3 / 2 : ℝ)
    EqOn G id {x | a ≤ |x i|} ∧ EqOn G.symm id {x | a ≤ |x i|} ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      EqOn (G.rescale t) id {x | a ≤ |x i|} ∧
      EqOn (G.rescale t).symm id {x | a ≤ |x i|} := by
  intro g hb G
  have hg : EqOn g id {x | (2 / 3 : ℝ) * a ≤ |x i|} :=
    f.rescale_coordinate_exterior i a hfix (by norm_num)
  have hk := (g.radialCompactification_coordinate_exterior hb i ((2 / 3 : ℝ) * a) hg).1
  have hG : EqOn G id {x | a ≤ |x i|} := by
    have h := (g.radialCompactification hb).rescale_coordinate_exterior
      i ((2 / 3 : ℝ) * a) hk (by norm_num : (0 : ℝ) < 3 / 2)
    simpa only [show (3 / 2 : ℝ) * ((2 / 3 : ℝ) * a) = a by ring] using h
  refine ⟨hG, G.symm_eqOn_of_eqOn_id hG, ?_⟩
  intro t ht
  have h := G.rescale_eqOn_of_outward_invariant
    (fun _ hr => mapsTo_coordinate_exterior_smul i a hr) hG ht
  exact ⟨h, (G.rescale t).symm_eqOn_of_eqOn_id h⟩

/-- Fixed complete coordinate exteriors force the actual homeomorphism
and its inverse to preserve the closed handle slab. -/
theorem mapsTo_closed_coordinate_slab_of_fixed_exterior
    (f : (ι → ℝ) ≃ₜ (ι → ℝ)) (i : ι) (a : ℝ)
    (hfix : EqOn f id {x | a ≤ |x i|}) :
    MapsTo f {x | |x i| ≤ a} {x | |x i| ≤ a} ∧
    MapsTo f.symm {x | |x i| ≤ a} {x | |x i| ≤ a} := by
  have forward (g : (ι → ℝ) ≃ₜ (ι → ℝ))
      (hg : EqOn g id {x | a ≤ |x i|}) :
      MapsTo g {x | |x i| ≤ a} {x | |x i| ≤ a} := by
    intro x hx
    by_contra hn
    have hh : a ≤ |g x i| := le_of_lt (lt_of_not_ge hn)
    have he : g x = x := g.injective (hg hh)
    apply hn
    change |g x i| ≤ a
    rw [he]
    exact hx
  exact ⟨forward f hfix, forward f.symm (f.symm_eqOn_of_eqOn_id hfix)⟩

end Homeomorph
