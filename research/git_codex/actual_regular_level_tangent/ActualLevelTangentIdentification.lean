import ActualLevelTangent

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularLevelTangent
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth
open DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
  (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀ p : P, g (bottom (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
  (hrT : ∀ p : U, g (top (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p)

/-- The actual four-dimensional tangent image is EXACTLY the kernel of
native dg in original W, at interior AND physical-boundary points. -/
theorem actualFullLevel_inclusion_range_eq_ker (w : FullLevel U g c) :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    (mfderiv (𝓡∂ 4) nativeModel
      (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) w).range =
      (mfderiv nativeModel 𝓘(ℝ,ℝ) g w.val).ker := by
  let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
  change (mfderiv (𝓡∂ 4) nativeModel
    (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) w).range = _
  let di := mfderiv (𝓡∂ 4) nativeModel
    (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) w
  let dg := mfderiv nativeModel 𝓘(ℝ,ℝ) g w.val
  have hinj : Injective di := actualFullLevel_inclusion_derivative_injective U g hg c hrI hrB hrT w
  have hreal : Module.finrank ℝ (TangentSpace 𝓘(ℝ,ℝ) (g w.val))=1 := by
    change Module.finrank ℝ ℝ=1
    simp
  have hn : dg.toLinearMap≠0 := by
    intro hz
    apply actualFullLevel_native_derivative_ne_zero U g hg c hrI hrB hrT w
    ext v
    exact congrArg (fun L => L v) hz
  have hsurj : Surjective dg := surjective_of_nonzero_of_finrank_eq_one hreal hn
  have hdim : Module.finrank ℝ (TangentSpace (𝓡∂ 4) w)=4 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))=4
    simp
  have hdimW : Module.finrank ℝ (TangentSpace nativeModel w.val)=5 := by
    change Module.finrank ℝ (Euclidean4 × EuclideanSpace ℝ (Fin 1))=5
    simp [Euclidean4]
  have hdimi : Module.finrank ℝ di.range=4 := by
    exact (LinearMap.finrank_range_of_inj (f := di.toLinearMap) hinj).trans hdim
  have hdimk : Module.finrank ℝ dg.ker=4 := by
    have h := dg.toLinearMap.finrank_range_add_finrank_ker
    have htop : dg.toLinearMap.range=⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [htop] at h
    rw [finrank_top,hreal,hdimW] at h
    omega
  exact Submodule.eq_of_le_of_finrank_eq
    (actualFullLevel_inclusion_range_le_ker U g hg c hrI hrB hrT w)
    (hdimi.trans hdimk.symm)

end Poincare4D.ActualRegularLevelTangent
