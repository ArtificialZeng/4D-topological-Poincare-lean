import OriginalSourceOrientation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalSignedCornerCoordinates
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualNativeStartData ActualOriginalStationarySourceChart CanonicalSphereArcNormal
open ManifoldRelativeImmersion

/-- The SAME source chart, with only its source model transported by the
identity. This does not choose a new source chart or a new normal sign. -/
def nativeSourceChart
    (c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞) :
    PartialDiffeomorph 𝓘(ℝ,E2) IPlane (CellBoundary 3) ℂ ∞ :=
  (sphereModelChange (N := CellBoundary 3)).toPartialDiffeomorph.trans c

@[simp] theorem nativeSourceChart_apply
    (c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (x : CellBoundary 3) : nativeSourceChart c x = c x := rfl

@[simp] theorem nativeSourceChart_source
    (c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞) :
    (nativeSourceChart c).source = c.source := by
  ext x
  change (x ∈ Set.univ ∧ id x ∈ c.source) ↔ x ∈ c.source
  simp

/-- The original inverse-axis formula supplies both source membership and the
forward clock at every point, including the endpoints. -/
theorem original_source_axis_data (γ : ℝ → CellBoundary 3)
    (c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (hc : ∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ c.target ∧
      c.symm (t:ℂ) = γ ((t+1)/2)) :
    (∀ t ∈ Icc (0:ℝ) 1, γ t ∈ (nativeSourceChart c).source) ∧
    (∀ t ∈ Icc (0:ℝ) 1, nativeSourceChart c (γ t) = ((2*t-1:ℝ):ℂ)) := by
  have he (t : ℝ) : ((2*t-1)+1)/2=t := by ring
  constructor
  · intro t ht
    have hu : 2*t-1 ∈ Icc (-1:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd := hc (2*t-1) hu
    rw [nativeSourceChart_source, ← he t, ← hd.2]
    exact c.map_target hd.1
  · intro t ht
    have hu : 2*t-1 ∈ Icc (-1:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd := hc (2*t-1) hu
    have hformula : c.symm ((2*t-1:ℝ):ℂ) = γ t := by
      simpa only [he] using hd.2
    rw [nativeSourceChart_apply, ← hformula]
    exact c.right_inv hd.1

/-- The unmodified original complex-model chart contributes a strictly
positive endpoint product from its given inverse-axis data alone. -/
theorem original_source_orientation_product_pos (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (hc : ∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ c.target ∧
      c.symm (t:ℂ) = γ ((t+1)/2))
    (hr : ∀ t ∈ Icc (0:ℝ) 1, Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t)) :
    0 < sourceOrientationScalar γ (nativeSourceChart c) 0 *
      sourceOrientationScalar γ (nativeSourceChart c) 1 := by
  obtain ⟨hsource,hclock⟩ := original_source_axis_data γ c hc
  exact sourceOrientationScalar_endpoint_product_pos γ hγ (nativeSourceChart c)
    hsource hclock hr

#print axioms original_source_orientation_product_pos
end Poincare4D.ActualOriginalSignedCornerCoordinates
