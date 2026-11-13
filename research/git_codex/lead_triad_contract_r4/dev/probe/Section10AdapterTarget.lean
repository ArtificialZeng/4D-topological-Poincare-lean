import TriadContractR4Target
import Section10CanonicalR3

/-! L2 missing-field alternative. The legacy consumer types are pinned here.
ADAPTER_GAPS.md inventories the required fields and same-source comparisons.
This module supplies no inhabitant of either legacy export. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR4.Section10Adapter
open CompactTriadInterface OriginalCountableMorseDecomposition

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- The four-field canonical record actually read by Section10CanonicalR3. -/
abbrev OldCanonicalExport (U : Opens P) := Section10SkeletonR3.CanonicalPresentationR3 U

/-- The exact indexed export required by BlueprintR3.Bexport and Xexport. -/
abbrev OldSection10Export {Z : Section10Skeleton.RelTriad U}
    (Q : Section10Skeleton.Relative23 Z) := Section10SkeletonR3.PresentationExportR3 Q

/-- One missing legacy requirement, restricted to the retained corner locus. -/
def LegacyCornerTangent {Z : CompactTriad U} (D : RelativeFiltration Z) : Prop :=
  letI := D.threeLayer.handle_smooth.charts
  letI := Z.charts
  ∀ (j : Fin D.three) (q : Handle 3), q ∈ Corner 3 →
    Injective (mfderiv triadModel triadModel
      (fun r : Handle 3 => D.threeLayer.cells (j,r)) q)

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Every old canonical export entails the all-corner derivative requirement. -/
theorem old_export_requires_corner_tangent (C : OldCanonicalExport U) :
    LegacyCornerTangent C.filtration := by
  intro j q hq
  exact C.filtration.threeLayer.cells_tangent j q

variable {A B X L V : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace L] [TopologicalSpace V]
  [ChartedSpace TriadContractR3.H X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) V]

/-- Necessary ambient/stage portion of an adapter, with the very characteristic
maps fixed. All further fields are enumerated in ADAPTER_GAPS.md. -/
structure SameSourceCarriers (T : OneTriad4 A B X L V) (C : OldCanonicalExport U) where
  initial : A ≃ₜ C.filtration.initial.carrier
  middle : B ≃ₜ C.filtration.afterTwo.carrier
  final : X ≃ₜ C.triad.carrier
  two : Fin T.filtration.two ≃ Fin C.filtration.two
  three : Fin T.filtration.three ≃ Fin C.filtration.three
  initial_inclusion : ∀ x, middle (T.filtration.twoLayer.inclusion x) =
    inc _ _ C.filtration.twoLayer.inclusion (initial x)
  middle_inclusion : ∀ x, final (T.filtration.threeLayer.inclusion x) =
    inc _ _ C.filtration.threeLayer.inclusion (middle x)
  two_attach : ∀ j q, initial (T.filtration.twoLayer.attach (j,q)) =
    (C.filtration.twoLayer.attach (two j,q)).val
  three_attach : ∀ j q, middle (T.filtration.threeLayer.attach (j,q)) =
    (C.filtration.threeLayer.attach (three j,q)).val
  two_cells : ∀ j q, middle (T.filtration.twoLayer.cells (j,q)) =
    C.filtration.twoLayer.cells (two j,q)
  three_cells : ∀ j q, final (T.filtration.threeLayer.cells (j,q)) =
    C.filtration.threeLayer.cells (three j,q)

end Poincare4D.TriadContractR4.Section10Adapter
