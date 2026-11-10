import Section10SkeletonR2
import TriadPresentation
import ThreadingTransport

/-!
R3 conditional canonical supplier adapter ONLY. Original theorem INCOMPLETE.
Imports the frozen canonical incidence/sphere API. Does NOT consume its reviewed
inconsistent RelativeModification/ActualRelativePresentation; that repair belongs
to lead_triad_interface. No compact B/X family or honest instance is constructed.
The temporary legacy export is explicitly indexed by, and tied to, the SAME
canonical filtration, orientations, tubes and incidence, as permitted by review.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10SkeletonR3
open Section10Skeleton OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- Canonical algebra/marks exported by the frozen triad supplier. No claim that
its full relative Morse modification has been repaired or honestly instantiated. -/
structure CanonicalPresentationR3 (U : Opens P) where
  triad : CompactTriadInterface.CompactTriad U
  filtration : CompactTriadInterface.RelativeFiltration triad
  homology : CompactTriadInterface.HandleHomology filtration
  spheres : CompactTriadInterface.RevisedSphereRecord filtration homology

def reindexedIncidenceR3 (C : CanonicalPresentationR3 U) {n m : ℕ}
    (d : Fin n ≃ Fin C.filtration.three) (a : Fin m ≃ Fin C.filtration.two) :
    (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
  LinearMap.pi (fun j =>
    (LinearMap.proj (R := ℤ) (φ := fun _ : Fin C.filtration.two => ℤ) (a j)).comp
      ((CompactTriadInterface.incidence C.homology).comp (LinearMap.pi (fun k =>
        LinearMap.proj (R := ℤ) (φ := fun _ : Fin n => ℤ) (d.symm k)))))

/-- Typed TEMPORARY legacy sphere export, not an independently mutable boundary.
The legacy matrix is constrained by canonical incidence; all sphere/tube maps
are the supplier's very maps. Replacing Q.boundary requires a NEW incidence proof.
This is an adapter, not a replacement compact-triad or relative-Morse contract. -/
structure PresentationExportR3 {Z : RelTriad U} (Q : Relative23 Z) where
  canonical : CanonicalPresentationR3 U
  d : Fin Q.three ≃ Fin canonical.filtration.three
  a : Fin Q.two ≃ Fin canonical.filtration.two
  carrier_eq : Z.carrier = canonical.triad.carrier
  lower_eq : Z.lower = Subtype.val '' canonical.triad.lower
  upper_eq : Z.upper = Subtype.val '' canonical.triad.upper
  side_eq : Z.side = Subtype.val '' canonical.triad.side
  middle_eq : Q.middle = Subtype.val '' canonical.filtration.afterTwo.upper
  ascending_eq : ∀ j s, (Q.ascending j s).val = (canonical.spheres.ascending (a j) s).val.val
  descending_eq : ∀ k s, (Q.descending k s).val = (canonical.spheres.descending (d k) s).val.val
  ascending_tube_eq : ∀ j s z, (Q.ascending_tube j (s,z)).val =
    (canonical.spheres.marks.ascendingTube (a j) (s,z)).val.val
  descending_tube_eq : ∀ k s z, (Q.descending_tube k (s,z)).val =
    (canonical.spheres.marks.descendingTube (d k) (s,z)).val.val
  incidence_eq : Q.boundary = reindexedIncidenceR3 canonical d a

/-- The consumer reads the canonical DEFINITION, never a writable legacy matrix. -/
def PresentationExportR3.boundary {Z : RelTriad U} {Q : Relative23 Z}
    (C : PresentationExportR3 Q) := reindexedIncidenceR3 C.canonical C.d C.a

/-- Same selected closed-tail family used by the blueprint's tail/homology indices. -/
def selectedTailR3 {R : OriginalRealization U} (E : Section10SkeletonR2.ImprovedEndsR2 R)
    (n : ℕ) : Set (W U) := E.raw.tail (E.selected.index n)

/-- Typed H2 consumer. No arbitrary predicate merely named after the supplier.
All B/X sphere presentations carry their canonical incidence binding.
Actual construction, relative-Morse provenance, slab geometry and the canonical
B-to-tail homology comparison remain DESIGN-OPEN supplier obligations. -/
structure BlueprintR3 {R : OriginalRealization U} (E : Section10SkeletonR2.ImprovedEndsR2 R) where
  raw : Blueprint R E.raw
  Bexport : ∀ i, PresentationExportR3 (raw.Bhandles i)
  Xexport : ∀ i, PresentationExportR3 (raw.Xhandles i)
  selectedIndex : ℕ → ℕ
  selected_strict : StrictMono selectedIndex
  index_eq : ∀ i, raw.tailIndex i = E.selected.index (selectedIndex i)

/-- Actual characteristic THREE-HANDLE image from the SAME supplier layer.
There is no trace field to replace by the empty set. -/
def BlueprintR3.BhandleTrace {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} (B : BlueprintR3 E)
    (i : ℕ) (k : Fin (B.raw.Bhandles i).three) : Set (W U) :=
  range (fun q : CompactTriadInterface.Handle 3 =>
    ((B.Bexport i).canonical.filtration.threeLayer.cells ((B.Bexport i).d k,q)).val)

/-- Separate OPEN six-dimensional/exchanged-boundary identification. The
coefficient-only forge cannot change this canonical side while retaining C.
The triad supplier still owes its actual geometric provenance/instance. -/
def ExchangedBoundaryIdentificationTargetR3
    {Z : RelTriad U} {Q : Relative23 Z} {K : Section10SkeletonR2.KFamilyR2 U}
    {i : ℕ} {S : Set (W U)} {F : Section10SkeletonR2.XSystemR2 Q K i S}
    (q : Section10SkeletonR2.SignedIntersectionsR2 F)
    {Zc : RelTriad U} {Qc : Relative23 Zc} (C : PresentationExportR3 Qc)
    (d : Fin Qc.three ≃ Fin Q.three)
    (a : Fin Qc.two ≃ Section10SkeletonR2.AIndexR2 Q K i) : Prop :=
  ∀ (v : Fin Q.three → ℤ) (j : Section10SkeletonR2.AIndexR2 Q K i),
    C.boundary (fun k => v (d k)) (a.symm j) = q.intersectionMap v j

end Poincare4D.Section10SkeletonR3
