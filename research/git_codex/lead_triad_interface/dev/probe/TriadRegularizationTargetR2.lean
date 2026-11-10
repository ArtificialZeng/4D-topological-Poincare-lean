import TriadPresentation

/-! R2 repair fragment, NOT an accepted replacement presentation interface.
Full honest instances are still required. R1 RelativeModification is not used.
Characteristic stages and regular sublevels have different comparison maps. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.CompactTriadInterfaceR2
open ProperCobordism OriginalCountableMorseDecomposition CountableBufferedAttachments
open DifferentialGeometry.Topology
namespace Old := Poincare4D.CompactTriadInterface
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The easy same-point provenance component, independent of relative handles. -/
structure OriginalStageComparisonR2 (R : OriginalRealization U) (K : Set (Old.W U)) where
  index : ℕ
  map : C(K, Old.OriginalStage R index)
  same_point : ∀ x, R.realization
    (colimitInclusion R.inputs R.data.smooth R.data.sublevels R.bottom_baseline
      R.top_baseline index (map x)) = x.val

/-- Retained characteristic sphere data. There is NO independently chosen
incidence or boundary; both are the old canonical pair composite on D and H. -/
structure CanonicalSphereRecordR2 {Z : Old.CompactTriad U}
    (D : Old.RelativeFiltration Z) (H : Old.HandleHomology D) where
  marks : Old.MarkedMiddle D
  classes : Old.RelativeClassLift H

def CanonicalSphereRecordR2.boundary {Z : Old.CompactTriad U}
    {D : Old.RelativeFiltration Z} {H : Old.HandleHomology D}
    (_S : CanonicalSphereRecordR2 D H) := Old.incidence H

/-- Temporary coefficient export for a legacy consumer. The equality is
MANDATORY: choosing another coefficient map does not establish this export. -/
structure CanonicalCoefficientExportR2 {Z : Old.CompactTriad U}
    {D : Old.RelativeFiltration Z} {H : Old.HandleHomology D}
    (S : CanonicalSphereRecordR2 D H) where
  map : (Fin D.three → ℤ) →ₗ[ℤ] (Fin D.two → ℤ)
  canonical : map = S.boundary

/-- PROVISIONAL geometry contract for review, not an instantiated full R2.
The final characteristic triad T is compared to a regular triad Z. Neither
characteristic stage inclusion is equated to a regular sublevel inclusion.
The transport explicitly moves old upper points through regular collars. -/
structure RegularComparisonR2 (R : OriginalRealization U)
    (T Z : Old.CompactTriad U) (D : Old.RelativeFiltration T) where
  function : C(Z.carrier, ℝ)
  smooth : letI := Z.charts; ContMDiff Old.triadModel 𝓘(ℝ,ℝ) ∞ function
  lower : ∀ x ∈ Z.lower, function x = 0
  upper : ∀ x ∈ Z.upper, function x = 1
  side : ∀ x : Z.side, function x.val = ((Z.side_product x).2 : ℝ)
  cuts : Fin 2 → ℝ
  cut_order : 0 < cuts 0 ∧ cuts 0 < cuts 1 ∧ cuts 1 < 1
  final : T.carrier ≃ₜ Z.carrier
  final_lower : ∀ x, x ∈ T.lower ↔ final x ∈ Z.lower
  final_upper : ∀ x, x ∈ T.upper ↔ final x ∈ Z.upper
  final_side : ∀ x, x ∈ T.side ↔ final x ∈ Z.side
  initial : D.initial.carrier ≃ₜ {x : Z.carrier | function x ≤ cuts 0}
  middle : D.afterTwo.carrier ≃ₜ {x : Z.carrier | function x ≤ cuts 1}
  initial_upper : ∀ x, x ∈ D.initial.upper ↔ function (initial x).val = cuts 0
  middle_upper : ∀ x, x ∈ D.afterTwo.upper ↔ function (middle x).val = cuts 1
  initial_transport : C(unitInterval × D.initial.carrier, Z.carrier)
  initial_start : ∀ x, initial_transport (0,x) = (initial x).val
  initial_end : ∀ x, initial_transport (1,x) = final
    (Old.inc D.afterTwo.carrier T.carrier D.threeLayer.inclusion
      (Old.inc D.initial.carrier D.afterTwo.carrier D.twoLayer.inclusion x))
  middle_transport : C(unitInterval × D.afterTwo.carrier, Z.carrier)
  middle_start : ∀ x, middle_transport (0,x) = (middle x).val
  middle_end : ∀ x, middle_transport (1,x) = final
    (Old.inc D.afterTwo.carrier T.carrier D.threeLayer.inclusion x)
  initial_fixed_lower : ∀ t (x : D.initial.carrier), x ∈ D.initial.lower →
    initial_transport (t,x) = (initial x).val
  middle_fixed_lower : ∀ t (x : D.afterTwo.carrier), x ∈ D.afterTwo.lower →
    middle_transport (t,x) = (middle x).val
  original_stage : OriginalStageComparisonR2 R Z.carrier

/-- The frozen PARTIAL deliverable: compact carrier provenance in R's own
finite stage. It constructs no compact triad or relative presentation. -/
def compactStageComparisonTargetR2 : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U)
    (K : Set (Old.W U)), IsCompact K → Nonempty (OriginalStageComparisonR2 R K)

end Poincare4D.CompactTriadInterfaceR2
