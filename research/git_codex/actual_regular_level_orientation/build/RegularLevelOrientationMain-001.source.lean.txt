import RegularLevelOrientationCapped
import RegularLevelOrientationNormal
import DifferentialGeometry.Topology.Manifold.AmbientSplitOrientation

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularLevelOrientation
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Manifold

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- O-X: the canonical normal splits the actual native inclusion derivative. -/
theorem actualRegularLevelOrientationTarget_holds : actualRegularLevelOrientationTarget := by
  intro P _ _ _ _ oP U g hg hsub c hrI hrB hrT
  let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
  let _ := actualFullLevel_isManifold U g hg c hrI hrB hrT
  change Nonempty (DifferentialGeometry.ManifoldOrientation (𝓡∂ 4) (FullLevel U g c) 4)
  obtain ⟨oW⟩ := actualCappedOrientationTarget_holds P oP U
  obtain ⟨ν,hν,hnormal⟩ := exists_actual_level_normal U g hg hsub c hrI hrB hrT
  let ι : FullLevel U g c → CappedCylinder (U : Set P) := Subtype.val
  have hι := actualFullLevel_native_inclusion_smooth U g hg c hrI hrB hrT
  have hsplit : ∀ w, Bijective (ambientSplitFrame nativeModel (𝓡∂ 4) ι ν w) := by
    intro w
    let di := mfderiv (𝓡∂ 4) nativeModel ι w
    let dg := mfderiv nativeModel 𝓘(ℝ,ℝ) g w.val
    let L : TangentSpace nativeModel w.val →L[ℝ] ℝ :=
      (NormedSpace.fromTangentSpace (g w.val)).toContinuousLinearMap.comp dg
    let A := ambientSplitFrame nativeModel (𝓡∂ 4) ι ν w
    have hdi : Injective di :=
      ActualRegularLevelTangent.actualFullLevel_inclusion_derivative_injective
        U g hg c hrI hrB hrT w
    have hzero (v : TangentSpace (𝓡∂ 4) w) : L (di v) = 0 := by
      have he := ActualRegularLevelTangent.actualFullLevel_derivative_comp_inclusion
        U g hg c hrI hrB hrT w
      have hv := congrArg (fun B => B v) he
      change dg (di v) = 0 at hv
      change NormedSpace.fromTangentSpace (g w.val) (dg (di v)) = 0
      rw [hv,map_zero]
    have hfirst (v : ℝ × TangentSpace (𝓡∂ 4) w) : L (A v) = v.1 := by
      change L (ν w v.1 + di v.2) = v.1
      rw [map_add,hzero,add_zero]
      exact hnormal w v.1
    have hinj : Injective A := by
      intro u v huv
      have ha : u.1 = v.1 := (hfirst u).symm.trans
        ((congrArg L huv).trans (hfirst v))
      have hb : di u.2 = di v.2 := by
        change ν w u.1 + di u.2 = ν w v.1 + di v.2 at huv
        rw [ha] at huv
        exact add_left_cancel huv
      exact Prod.ext ha (hdi hb)
    have hdim : Module.finrank ℝ (ℝ × TangentSpace (𝓡∂ 4) w) =
        Module.finrank ℝ (TangentSpace nativeModel w.val) := by
      change Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 4)) =
        Module.finrank ℝ (Euclidean4 × EuclideanSpace ℝ (Fin 1))
      simp [Euclidean4]
    exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  let σ : Fin (Module.finrank ℝ ℝ) ⊕ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) ≃
      Fin (Module.finrank ℝ (Euclidean4 × EuclideanSpace ℝ (Fin 1))) := by
    simpa [Euclidean4] using (finSumFinEquiv : Fin 1 ⊕ Fin 4 ≃ Fin 5)
  let oX := ambientSplitSmoothOrientation nativeModel (𝓡∂ 4)
    (Module.finBasis ℝ ℝ) σ ι (hι.of_le (by simp)) ν hν hsplit oW
  obtain ⟨o,_⟩ := exists_manifoldOrientation_eq_of_smoothOrientation (𝓡∂ 4) oX
  exact ⟨by simpa using o⟩
end Poincare4D.ActualRegularLevelOrientation
