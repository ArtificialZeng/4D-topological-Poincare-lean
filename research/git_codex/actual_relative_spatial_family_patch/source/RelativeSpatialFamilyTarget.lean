import ActualSpatialFamilyField
import JointParameterDerivative
import NativeLocalRateCutoff

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRelativeSpatialFamilyPatch
open ProperCobordism NativeComparisonTransport ActualGlobalSpatialFamilyField

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

abbrev SpatialSection :=
  (z : CappedCylinder (U : Set P) × ℝ) → TangentSpace nativeModel z.1

/-- Output only: an actual replacement of the original normalized field,
with a compactly supported modification and genuine neighborhood matching.
The old record is not replaced by a field with a different normalization. -/
structure RelativePatch
    (F : CappedCylinder (U : Set P) × ℝ → ℝ)
    (working K G : Set (CappedCylinder (U : Set P) × ℝ))
    (old : SpatialFamilyField U F working) (localV : SpatialSection U) where
  field : SpatialFamilyField U F working
  cutoff : CappedCylinder (U : Set P) × ℝ → ℝ
  cutoff_smooth : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ cutoff
  cutoff_bounds : ∀ z, cutoff z ∈ Icc 0 1
  cutoff_compact : IsCompact (tsupport cutoff)
  cutoff_support : tsupport cutoff ⊆ G
  room : Set (CappedCylinder (U : Set P) × ℝ)
  room_open : IsOpen room
  room_contains : K ⊆ room
  room_subset : room ⊆ G
  cutoff_one : ∀ z ∈ room, cutoff z = 1
  formula : ∀ z, field.V z = old.V z + cutoff z • (localV z - old.V z)
  agreement : ∀ z ∈ room, field.V z = localV z
  unchanged : ∀ z, z ∉ tsupport cutoff → field.V z = old.V z
  unchanged_off : ∀ z, z ∉ G → field.V z = old.V z
  difference_support : tsupport (fun z => field.V z - old.V z) ⊆ tsupport cutoff
  difference_compact : IsCompact (tsupport (fun z => field.V z - old.V z))
  support : tsupport field.V ⊆ tsupport old.V ∪ tsupport cutoff
  ends_avoid : ∀ z, z.1 ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)) →
    z ∉ tsupport cutoff

/-- Frozen original-record target. The local input is an actual joint smooth
normalized field on an actual interior open set. No cutoff, global replacement,
flow or successful matching certificate is an input. Time is all of real R. -/
def relativeSpatialFamilyTarget : Prop :=
  ∀ (F : CappedCylinder (U : Set P) × ℝ → ℝ)
    (working : Set (CappedCylinder (U : Set P) × ℝ))
    (old : SpatialFamilyField U F working)
    (K G : Set (CappedCylinder (U : Set P) × ℝ)),
    IsCompact K → IsOpen G → K ⊆ G →
    (∀ z ∈ G, nativeModel.IsInteriorPoint z.1) →
    ∀ localV : SpatialSection U,
      ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) nativeModel.tangent ∞
        (fun z => (⟨z.1,localV z⟩ : TangentBundle nativeModel _)) G →
      (∀ z ∈ G,
        (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => F (x,z.2)) z.1 (localV z) : ℝ) = -1) →
      Nonempty (RelativePatch U F working K G old localV)

end Poincare4D.ActualRelativeSpatialFamilyPatch
