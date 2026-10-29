import LocalFamilyNativePositiveCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLocalFamilyNativeOrientation
open Set Function Metric Topology Bundle
open scoped Manifold ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)

/-- Native orientation from the actual physical-positive family, with the
SAME selected half-space atlas and tangent trivializations. -/
theorem localFamilyOrientation_from_native
    (hNative : localFamilyNativePositiveTarget) : localFamilyOrientationTarget := by
  intro M _ _ ι src map h hPhysical
  let := lChartedSpace h
  let := lIsManifold h
  let o : Orientation ℝ E4 (Fin 4) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
  have hpos := hNative M ι src map h hPhysical
  have he : ∀ (p x : M) hx,
      Orientation.map (Fin 4) (DifferentialGeometry.tangentChartEquiv (𝓡∂ 4) M p x hx) o = o := by
    intro p x hx
    exact (Orientation.map_eq_iff_det_pos o _ (by simp)).mpr (hpos p x hx)
  exact ⟨{
    dimension_eq := by simp
    orientation := fun _ => o
    locally_constant := by
      intro p x hx
      let U := (trivializationAt E4 (TangentSpace (𝓡∂ 4)) p).baseSet
      refine ⟨U,(trivializationAt E4 (TangentSpace (𝓡∂ 4)) p).open_baseSet,
        hx,Subset.rfl,?_⟩
      intro y hy
      exact (he p y hy).trans (he p x hx).symm
  }⟩

end Poincare4D.ActualLocalFamilyNativeOrientation
#print axioms Poincare4D.ActualLocalFamilyNativeOrientation.localFamilyOrientation_from_native
