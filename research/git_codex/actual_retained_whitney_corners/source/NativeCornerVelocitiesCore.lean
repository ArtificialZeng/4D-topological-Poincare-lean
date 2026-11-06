import NativeCornerVelocitiesLiteral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function
open scoped Manifold ContDiff

namespace Poincare4D.ActualRetainedWhitneyCorners
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel MixedSpace native_mixed_complementary)
open ActualImmersionSelfPairs (tangentTransport)

/-- Nonzero velocities in the two actual complementary derivative ranges
remain independent after the specified equality transport. -/
theorem actual_native_corner_velocities : nativeCornerVelocitiesTarget := by
  intro X _ _ _ S g Γ Δ t h hS hg hΓ hΔ hMix hSphere hDisk
  let A := mfderiv IPlane JFour g (Δ t)
  let B := (tangentTransport h).toContinuousLinearMap.comp
    (mfderiv SphereModel JFour S (Γ t))
  let vSphere := tangentTransport h (mfderiv 𝓘(ℝ,ℝ) JFour (S ∘ Γ) t (1:ℝ))
  let vDisk := mfderiv 𝓘(ℝ,ℝ) JFour (g ∘ Δ) t (1:ℝ)
  have hCompl : IsCompl A.range B.range :=
    native_mixed_complementary g S hg hS ({(Δ t, Γ t)} : Set MixedSpace) hMix
      (Δ t, Γ t) (by simp) h
  have hSphereMem : vSphere ∈ B.range := by
    refine ⟨mfderiv 𝓘(ℝ,ℝ) SphereModel Γ t (1:ℝ), ?_⟩
    have hChain := mfderiv_comp_apply (g := S) (f := Γ) (x := t)
      (hS.mdifferentiableAt (by simp)) (hΓ.mdifferentiableAt (by simp)) (1:ℝ)
    exact congrArg (tangentTransport h) hChain.symm
  have hDiskMem : vDisk ∈ A.range := by
    refine ⟨mfderiv 𝓘(ℝ,ℝ) IPlane Δ t (1:ℝ), ?_⟩
    exact (mfderiv_comp_apply (g := g) (f := Δ) (x := t)
      (hg.mdifferentiableAt (by simp)) (hΔ.mdifferentiableAt (by simp)) (1:ℝ)).symm
  have hSphereNonzero : vSphere ≠ 0 := by
    intro hz
    apply hSphere
    exact (tangentTransport h).injective (by simpa [vSphere] using hz)
  show LinearIndependent ℝ ![vSphere, vDisk]
  refine LinearIndependent.pair_iff.mpr ?_
  intro c d hcd
  have hSpherePart : c • vSphere ∈ B.range := B.range.smul_mem c hSphereMem
  have hNeg : c • vSphere = -(d • vDisk) := eq_neg_iff_add_eq_zero.mpr hcd
  have hDiskPart : c • vSphere ∈ A.range := by
    rw [hNeg]
    exact A.range.neg_mem (A.range.smul_mem d hDiskMem)
  have hZero := Submodule.disjoint_def.mp hCompl.disjoint _ hDiskPart hSpherePart
  have hc : c = 0 := (smul_eq_zero.mp hZero).resolve_right hSphereNonzero
  have hDiskZero : d • vDisk = 0 := by simpa [hc] using hcd
  exact ⟨hc, (smul_eq_zero.mp hDiskZero).resolve_right hDisk⟩

#print axioms actual_native_corner_velocities
end Poincare4D.ActualRetainedWhitneyCorners
