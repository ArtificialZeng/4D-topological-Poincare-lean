import FootProductNativeCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootProduct
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop

/-- All input inverse/image/compact-domain obligations are PRODUCED here. SAME
original H/chart/foot/center normal determine the actual nonlinear map K. -/
theorem footProductReparamTarget_holds : footProductReparamTarget := by
  intro X _ _ _ _ d S F e N center r coordRadius right E
  obtain ⟨I⟩ := produce_coordinate_inverse E
  obtain ⟨R⟩ := produce_product_target_room E I
  exact ⟨{
    inverse := I
    base := R.base
    base_open := R.base_open
    foot_inside := R.foot_inside
    base_subset := R.base_subset
    radius := R.radius
    radius_pos := R.radius_pos
    radius_lt := R.radius_lt
    target_coverage := R.target_coverage
    K := productChange E I
    K_eq := fun _ => rfl
    K_maps := productChange_maps E I R
    smooth_K := productChange_smooth E I R
    native_smooth_K := product_native_smooth (productChange_smooth E I R)
    local_K := productChange_local E I R
    open_embedding := productChange_open_embedding E I R
    product_identity := productChange_identity E I R
    zero := productChange_zero E I R
    ambient_zero := productChange_ambient_zero E I R
    chart_product := productChange_chart E I R
    reverse_maps := productChange_reverse_maps E I R
    reverse_left := productChange_reverse_left E I R
    reverse_right := productChange_reverse_right E I R
    zero_derivative := productChange_zero_derivative E I R
    native_normal := productChange_native_normal E I R
    native_quotient := productChange_native_quotient E I R }⟩

end Poincare4D.ActualOriginalFootProduct
#print axioms Poincare4D.ActualOriginalFootProduct.footProductReparamTarget_holds
