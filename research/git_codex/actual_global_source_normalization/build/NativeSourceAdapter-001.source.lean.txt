import ActualLocalWitnesses
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualGlobalSourceNormalization
open ManifoldRelativeImmersion

theorem diffeo_product_smooth (f : Diff) :
    ContMDiff (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ f := by
  unfold IPlane
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
  exact f.contMDiff

theorem diffeo_product_rank (f : Diff) (p : Ambient) :
    Injective (mfderiv (IPlane.prod IPlane) (IPlane.prod IPlane) f p) := by
  unfold IPlane
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
  exact (f.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv_injective (mem_univ _)
end Poincare4D.ActualGlobalSourceNormalization
