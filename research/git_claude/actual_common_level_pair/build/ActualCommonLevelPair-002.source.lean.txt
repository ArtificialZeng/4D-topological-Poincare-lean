import ActualCommonLevelPairTarget

/-!
# CL-W11-ACTUAL-COMMON-LEVEL: CP1 and CP2

Proves `cp1Target` and `cp2Target` of `ActualCommonLevelPairTarget` (frozen at `d2484107c`).

* **CP1** (`cp1Target_holds`). The shrunk charts are `gapChart D₂ (c₃ − c₂)` and `gapChart D₃ (c₃ − c₂)`, from the
  existing `RegularMorseSphereLevels.shrink` API. They have:
  - the same `χ` and `p`;
  - radius `gapRadius D (c₃−c₂) = min D.R (min D.smoothRadius (min 1 (c₃−c₂)))/2`, which never exceeds the old
    radii.

  `gapChart_normal_form` reads the original chart and the real normal form on the smaller ball. `gap_source_levels`
  places the actual source energies strictly inside the gap, on opposite sides of `m = (c₂+c₃)/2`, by the existing
  half-gap arithmetic.
* **CP2** (`cp2Target_holds`). The band runs between the two source energies. Its native, bottom-end and top-end
  regularity comes from the raw `AdjacentGap` through `originalRegularBand`. The existing supplier
  `exists_original_morse_framed_band_transport` produces ONE `B`, which is applied to both literal shrunk charts at
  the same `m`. The tube apply, end and inverse identities are the supplier's own lemmas for that `B`.

`[T2Space P]` is required by the supplier's closed-embedding transport and is an explicit instance argument of
`cp2Target_holds`.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCommonLevelPair
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment DifferentialGeometry.Topology.Morse.CellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open OriginalSmoothSphereTubes CountableMorseSupplier FramedSphereTransport RegularMorseSphereLevels

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The two actual source energies of the shrunk adjacent charts are strictly inside the gap, on opposite sides of
the midpoint. Pure radius arithmetic from `gapChart_sphere_levels` and `gapChart_half_gap`. -/
theorem gap_source_levels {c₂ c₃ : ℝ} (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
    (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g) (hlt : c₂ < c₃) :
    c₂ < c₂+(handleRadius (gapChart D₂ (sub_pos.2 hlt)))^2/2 ∧
      c₂+(handleRadius (gapChart D₂ (sub_pos.2 hlt)))^2/2 < (c₂+c₃)/2 ∧
      (c₂+c₃)/2 < c₃-handleHeight (gapChart D₃ (sub_pos.2 hlt)) ∧
      c₃-handleHeight (gapChart D₃ (sub_pos.2 hlt)) < c₃ := by
  have l₂ := gapChart_sphere_levels D₂ (sub_pos.2 hlt)
  have l₃ := gapChart_sphere_levels D₃ (sub_pos.2 hlt)
  have h₂ := gapChart_half_gap D₂ (sub_pos.2 hlt)
  have h₃ := gapChart_half_gap D₃ (sub_pos.2 hlt)
  refine ⟨l₂.1, by linarith [h₂.1], by linarith [h₃.2], l₃.2.2.2⟩

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The shrunk chart keeps the original map and the real normal form on its smaller ball. -/
theorem gapChart_normal_form {k : ℕ} {hk : k ≤ 5} {c δ : ℝ} (D : MorseChart 5 k hk c fiveModel g) (hδ : 0 < δ)
    (y : MorseModel 5) (hy : morseNorm 5 y ≤ (gapChart D hδ).R) :
    morseNorm 5 y ≤ D.R ∧ (gapChart D hδ).χ y = D.χ y ∧ y ∈ D.χ.source ∧
      g (D.χ y) = morseNormalForm hk c y := by
  have h : morseNorm 5 y ≤ D.R := hy.trans (gapRadius_bounds D hδ).2.1
  exact ⟨h, rfl, D.closedBall_subset_source y h, D.normalForm_on y h⟩

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- **CP1.** -/
theorem cp1Target_holds : cp1Target U g := by
  intro c₂ c₃ D₂ D₃ hlt
  have hδ : 0 < c₃-c₂ := sub_pos.2 hlt
  have b₂ := gapRadius_bounds D₂ hδ
  have b₃ := gapRadius_bounds D₃ hδ
  obtain ⟨l1, l2, l3, l4⟩ := gap_source_levels D₂ D₃ hlt
  refine ⟨gapChart D₂ hδ, gapChart D₃ hδ, c₂+(handleRadius (gapChart D₂ hδ))^2/2,
    c₃-handleHeight (gapChart D₃ hδ), rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ⟨b₂.1, b₂.2.1, b₂.2.2.1, b₂.2.2.2.1, b₂.2.2.2.2⟩, ⟨b₃.1, b₃.2.1, b₃.2.2.1, b₃.2.2.2.1, b₃.2.2.2.2⟩,
    gapChart_normal_form D₂ hδ, gapChart_normal_form D₃ hδ,
    shrink_handleRadius _ _ _ _ _, shrink_handleHeight _ _ _ _ _, ⟨l1, l2, l3, l4⟩, rfl, rfl,
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨l2, l3⟩⟩

variable [T2Space P]

/-- **CP2.** -/
theorem cp2Target_holds (f₀ : P→ℝ) (f₁ : U→ℝ) : cp2Target U g f₀ f₁ := by
  intro A c₂ c₃ D₂ D₃ G D₂' D₃' m
  obtain ⟨l1, l2, l3, l4⟩ := gap_source_levels D₂ D₃ G.lt
  have hs₂ : c₂+(handleRadius D₂')^2/2 ∈ Icc (c₂+(handleRadius D₂')^2/2) (c₃-handleHeight D₃') :=
    ⟨le_rfl, by linarith⟩
  have hs₃ : c₃-handleHeight D₃' ∈ Icc (c₂+(handleRadius D₂')^2/2) (c₃-handleHeight D₃') :=
    ⟨by linarith, le_rfl⟩
  have hm : m ∈ Icc (c₂+(handleRadius D₂')^2/2) (c₃-handleHeight D₃') := ⟨l2.le, l3.le⟩
  have hsub : Icc (c₂+(handleRadius D₂')^2/2) (c₃-handleHeight D₃') ⊆ Ioo c₂ c₃ :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hreg : ∀ x, g x ∈ Icc (c₂+(handleRadius D₂')^2/2) (c₃-handleHeight D₃') →
      ¬IsCriticalPointAt nativeModel g x := fun x hx => G.native x (hsub hx)
  have hB : ∀ x : P, f₀ x ∈ Icc (c₂+(handleRadius D₂')^2/2) (c₃-handleHeight D₃') →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x := fun x hx => G.bottomEnd x (hsub hx)
  have hT : ∀ x : U, f₁ x ∈ Icc (c₂+(handleRadius D₂')^2/2) (c₃-handleHeight D₃') →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x := fun x hx => G.topEnd x (hsub hx)
  have R := originalRegularBand A hreg hB hT
  obtain ⟨B, hbelt, hatt⟩ := exists_original_morse_framed_band_transport A hreg hB hT
  exact ⟨_, _, hs₂, hs₃, hm, rfl, rfl, hsub, hreg, R.bottom, R.top, R, B,
    hbelt _ D₂' hs₂ m hm, hatt _ D₃' hs₃ m hm,
    fun z => ⟨bandBeltTube_apply_val D₂' hs₂ B m hm z, bandBeltTube_ends D₂' hs₂ B m hm z⟩,
    fun y => ⟨_, bandBeltTube_inverse_original_coordinates D₂' hs₂ B m hm y⟩,
    fun z => ⟨bandAttachingTube_apply_val D₃' hs₃ B m hm z, bandAttachingTube_ends D₃' hs₃ B m hm z⟩,
    fun y => ⟨_, bandAttachingTube_inverse_original_coordinates D₃' hs₃ B m hm y⟩⟩

end Poincare4D.ActualCommonLevelPair

#print axioms Poincare4D.ActualCommonLevelPair.cp1Target_holds
#print axioms Poincare4D.ActualCommonLevelPair.cp2Target_holds
