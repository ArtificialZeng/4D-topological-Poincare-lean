import EmbeddedNormalNeighborhoodTarget
import SmoothInverse

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEmbeddedNormalNeighborhood
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion

/-- Restrict an actual coordinate diffeomorphism to an actual open source
room; retain the same functions and their smooth inverses. -/
def restrictCoordinateDiffeomorph
    (P : PartialDiffeomorph ICoord ICoord Ambient Ambient ∞) (V : Set Ambient) :
    PartialDiffeomorph ICoord ICoord Ambient Ambient ∞ := by
  let R := P.toOpenPartialHomeomorph.restr V
  have ht : R.target ⊆ P.target := by
    intro y hy
    have h := P.toOpenPartialHomeomorph.map_source (R.map_target hy).1
    change R (R.symm y) ∈ P.target at h
    rw [R.right_inv hy] at h
    exact h
  exact {
    toPartialEquiv := R.toPartialEquiv
    open_source := R.open_source
    open_target := R.open_target
    contMDiffOn_toFun := P.contMDiffOn.mono (fun _ hx => hx.1)
    contMDiffOn_invFun := P.symm.contMDiffOn.mono ht }

theorem restrictCoordinateDiffeomorph_source
    (P : PartialDiffeomorph ICoord ICoord Ambient Ambient ∞) (V : Set Ambient) :
    (restrictCoordinateDiffeomorph P V).source ⊆ V := fun _ hx => interior_subset hx.2

theorem restrictCoordinateDiffeomorph_apply
    (P : PartialDiffeomorph ICoord ICoord Ambient Ambient ∞) (V : Set Ambient) (x : Ambient) :
    restrictCoordinateDiffeomorph P V x = P x := rfl

/-- Actual global source translation between the product native model and
the coordinate model. This is a source diffeomorphism, not a target chart. -/
def sourceTranslation (p : Ambient) :
    PartialDiffeomorph (IPlane.prod IPlane) ICoord Ambient Ambient ∞ where
  toFun q := q-p
  invFun u := u+p
  source := univ
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun _ _ => mem_univ _
  left_inv' := fun q _ => sub_add_cancel q p
  right_inv' := fun u _ => add_sub_cancel_right u p
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := by
    have h : ContMDiff (IPlane.prod IPlane) ICoord ∞ (fun q : Ambient => q-p) := by
      rw [show IPlane.prod IPlane = ICoord from modelWithCornersSelf_prod.symm]
      rw [chartedSpaceSelf_prod]
      exact (contDiff_id.sub contDiff_const).contMDiff
    exact h.contMDiffOn
  contMDiffOn_invFun := by
    have h : ContMDiff ICoord (IPlane.prod IPlane) ∞ (fun u : Ambient => u+p) := by
      rw [show IPlane.prod IPlane = ICoord from modelWithCornersSelf_prod.symm]
      rw [chartedSpaceSelf_prod]
      exact (contDiff_id.add contDiff_const).contMDiff
    exact h.contMDiffOn

theorem shift_has_native_derivative (p : Ambient) :
    HasMFDerivAt ICoord (IPlane.prod IPlane) (fun u : Ambient => p+u) 0
      (ContinuousLinearMap.id ℝ Ambient) := by
  rw [show IPlane.prod IPlane = ICoord from modelWithCornersSelf_prod.symm]
  rw [chartedSpaceSelf_prod]
  exact ((hasFDerivAt_id (0 : Ambient)).const_add p).hasMFDerivAt

theorem shift_contMDiff (p : Ambient) :
    ContMDiff ICoord (IPlane.prod IPlane) ∞ (fun u : Ambient => p+u) := by
  rw [show IPlane.prod IPlane = ICoord from modelWithCornersSelf_prod.symm]
  rw [chartedSpaceSelf_prod]
  exact (contDiff_const.add contDiff_id).contMDiff

end Poincare4D.ActualEmbeddedNormalNeighborhood
