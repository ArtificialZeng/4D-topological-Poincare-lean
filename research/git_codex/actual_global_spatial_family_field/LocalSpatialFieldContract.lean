import CappedComparisonFamilyField
import FullRegularNormalizedFamily

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualGlobalSpatialFamilyField
open ProperCobordism NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-- The exact local spatial data needed by the EXISTING native constrained
partition. This definition asserts no producer or existence theorem. -/
def LocalSpatialFieldAt (H : CappedCylinder (U : Set P) × ℝ → ℝ)
    (p : CappedCylinder (U : Set P) × ℝ) : Prop :=
  ∃ O : Set (CappedCylinder (U : Set P) × ℝ), p ∈ O ∧ IsOpen O ∧
    ∃ V : (z : CappedCylinder (U : Set P) × ℝ) → TangentSpace nativeModel z.1,
      ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) nativeModel.tangent ∞
        (fun z => (⟨z.1,V z⟩ : TangentBundle nativeModel _)) O ∧
      (∀ z ∈ O, (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => H (x,z.2)) z.1 (V z) : ℝ) = -1) ∧
      ∀ z ∈ O, z.1 ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)) →
        (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) z.1 (V z) : ℝ) = 0

omit [T2Space P] in
/-- Parameter-dependent spatial fields have a genuine smooth zero-time lift.
This uses the actual tangent-bundle product equivalence and does not require
an autonomous spatial field or a collar spatial-constant formula. -/
theorem zero_time_lift_of_spatial_smoothOn
    (O : Set (CappedCylinder (U : Set P) × ℝ))
    (V : (z : CappedCylinder (U : Set P) × ℝ) → TangentSpace nativeModel z.1)
    (hV : ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) nativeModel.tangent ∞
      (fun z => (⟨z.1,V z⟩ : TangentBundle nativeModel _)) O) :
    ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) (nativeModel.prod 𝓘(ℝ,ℝ)).tangent ∞
      (fun z => (⟨z,(V z,0)⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) _)) O := by
  exact (contMDiff_equivTangentBundleProd_symm (I:=nativeModel) (I':=𝓘(ℝ,ℝ))
    (n:=∞)).comp_contMDiffOn
      (hV.prodMk ((Bundle.contMDiff_zeroSection (IB:=𝓘(ℝ,ℝ)) ℝ
        (TangentSpace 𝓘(ℝ,ℝ))).comp contMDiff_snd).contMDiffOn)

omit [T2Space P] in
/-- Adapt the local spatial contract to the exact existing constrained
partition input, including a proved zero time component. -/
theorem LocalSpatialFieldAt.suspension
    {H : CappedCylinder (U : Set P) × ℝ → ℝ}
    {p : CappedCylinder (U : Set P) × ℝ} (h : LocalSpatialFieldAt U H p) :
    ∃ O : Set (CappedCylinder (U : Set P) × ℝ), p ∈ O ∧ IsOpen O ∧
      ∃ Z : (z : CappedCylinder (U : Set P) × ℝ) →
          TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z,
        ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) (nativeModel.prod 𝓘(ℝ,ℝ)).tangent ∞
          (fun z => (⟨z,Z z⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) _)) O ∧
        (∀ z ∈ O, (Z z).2 = 0) ∧
        (∀ z ∈ O, (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => H (x,z.2)) z.1 (Z z).1 : ℝ) = -1) ∧
        ∀ z ∈ O, z.1 ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)) →
          (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) z.1 (Z z).1 : ℝ) = 0 := by
  obtain ⟨O,hp,hO,V,hV,hr,ht⟩ := h
  exact ⟨O,hp,hO,fun z => (V z,0),zero_time_lift_of_spatial_smoothOn U O V hV,
    fun _ _ => rfl,hr,ht⟩

end Poincare4D.ActualGlobalSpatialFamilyField
