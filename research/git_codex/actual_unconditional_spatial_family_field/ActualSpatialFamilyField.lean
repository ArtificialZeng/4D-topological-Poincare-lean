import ActualBoundaryLocalFields

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualUnconditionalSpatialFamilyField
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch HCAllStrataCriticalValueContract
open ActualJointGlobalRegularFamily ActualGlobalSpatialFamilyField NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- Genuine native compact normalized spatial family on the SAME actual W.
A, H, the compact joint strip, all three regularities, both boundary local
fields, their joint normalization and the constrained partition are produced
internally from the original F data. No local field, flow or transport
certificate is a hypothesis. This is a field theorem, not a flow or product
structure and not a removal of the original upstream smoothing assumption. -/
theorem exists_actual_spatial_family_field
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c ∈ allCriticalValues F) (η : ℝ) (hη : 0 < η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ a : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ a})
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (htop : ∀ x : U, g (top (U : Set P) x) = f₁ x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η ∧ ∃ A : JointRoundings F c ρ,
      ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (normalizedFamily A) ∧
      (∀ x, normalizedFamily A (x,1) = g x-c-A.b/4) ∧
      IsCompact {z : CappedCylinder (U : Set P) × ℝ |
        |normalizedFamily A z| ≤ 2*(A.b/200) ∧ z.2 ∈ Icc (0 : ℝ) 1} ∧
      Nonempty (SpatialFamilyField U (normalizedFamily A)
        {z | |normalizedFamily A z| ≤ 2*(A.b/200) ∧ z.2 ∈ Icc (0 : ℝ) 1}) :=
  exists_actual_spatial_family_field_of_boundary_inputs F hends c hc η hη hg hsub hbottom htop
    (bottom_local_spatial_field U) (top_local_spatial_field U)

end Poincare4D.ActualUnconditionalSpatialFamilyField
