import ActualNormalizedSpatialField
import NativeEndHorizontalSeed
import LocalSpatialNormalization

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualUnconditionalSpatialFamilyField
open ProperCobordism NativeComparisonTransport ActualGlobalSpatialFamilyField
open NativeEndHorizontalSeed LocalSpatialFieldNormalization

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-- The proved actual original-end seed and joint smooth normalization
supply the existing local consumer. Height tangency is inherited from the
actual seed on the whole original full-W neighborhood. -/
private theorem local_spatial_field_of_actual_seed
    (H : CappedCylinder (U : Set P) × ℝ → ℝ)
    (hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H)
    (z₀ : CappedCylinder (U : Set P) × ℝ)
    (O : Set (CappedCylinder (U : Set P) × ℝ)) (hz₀ : z₀ ∈ O) (hO : IsOpen O)
    (V : (z : CappedCylinder (U : Set P) × ℝ) → TangentSpace nativeModel z.1)
    (hV : ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) nativeModel.tangent ∞
      (fun z => (⟨z.1,V z⟩ : TangentBundle nativeModel _)) O)
    (hr : (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => H (x,z₀.2)) z₀.1 (V z₀) : ℝ) = -1)
    (ht : ∀ z ∈ O, (mfderiv nativeModel 𝓘(ℝ,ℝ)
      (BoundaryCompatibleSeed.height U) z.1 (V z) : ℝ) = 0) :
    LocalSpatialFieldAt U H z₀ := by
  have hnonzero : spatialRate nativeModel H V z₀ ≠ 0 := by
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => H (x,z₀.2)) z₀.1 (V z₀) : ℝ) ≠ 0
    intro hz
    have hbad : (-1 : ℝ) = 0 := hr.symm.trans hz
    norm_num at hbad
  obtain ⟨O',hz',hO',hsub,hW,hWr⟩ :=
    exists_local_normalization nativeModel H hH V O hO hV z₀ hz₀ hnonzero
  refine ⟨O',hz',hO',normalizedField nativeModel H V,hW,hWr,?_⟩
  intro z hz _
  exact normalizedField_height_zero nativeModel H V (BoundaryCompatibleSeed.height U) z
    (ht z (hsub hz))

/-- The original bottom restriction alone supplies the genuine full-W local
joint normalized field. No local-field producer remains an input. -/
theorem bottom_local_spatial_field
    (H : CappedCylinder (U : Set P) × ℝ → ℝ)
    (hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H)
    (s : ℝ) (x : P)
    (hreg : mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ)
      (fun y : P => H (bottom (U : Set P) y,s)) x ≠ 0) :
    LocalSpatialFieldAt U H (bottom (U : Set P) x,s) := by
  obtain ⟨O,hx,hO,V,hV,hr,ht⟩ := exists_bottom_joint_horizontal_seed U H hH s x hreg
  exact local_spatial_field_of_actual_seed U H hH (bottom (U : Set P) x,s) O hx hO V hV hr ht

/-- The original top U supplies the corresponding genuine full-W local
field, with its original atlas and physical height one. -/
theorem top_local_spatial_field
    (H : CappedCylinder (U : Set P) × ℝ → ℝ)
    (hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H)
    (s : ℝ) (x : U)
    (hreg : mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ)
      (fun y : U => H (top (U : Set P) y,s)) x ≠ 0) :
    LocalSpatialFieldAt U H (top (U : Set P) x,s) := by
  obtain ⟨O,hx,hO,V,hV,hr,ht⟩ := exists_top_joint_horizontal_seed U H hH s x hreg
  exact local_spatial_field_of_actual_seed U H hH (top (U : Set P) x,s) O hx hO V hV hr ht

end Poincare4D.ActualUnconditionalSpatialFamilyField
