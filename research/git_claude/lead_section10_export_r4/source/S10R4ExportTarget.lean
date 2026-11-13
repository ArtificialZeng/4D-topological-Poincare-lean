import TriadContractR4Target
import Section10SkeletonTargetR3

/-!
LEAD-CL-S10-EXPORT-R4. FROZEN statements only. Original theorem INCOMPLETE.

Revised §10 H2 export on the triad contract R4 (`OneTriad4`), with an explicit ambient
realization in the SAME `W U`. It replaces `CanonicalPresentationR3`, whose OLD
`CompactTriad`/`RelativeLayer` records demand a smooth immersive characteristic cell at
every handle corner. Nothing here is proved to exist. No B/X chunk is constructed.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.S10R4
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology TriadContractR4
open CompactTriadInterface (Handle Foot FreeFace zeroDisk)

/-- The five intrinsic spaces of a side-free triad, with the structures R4 uses. -/
structure TriadSpaces where
  A : Type
  B : Type
  X : Type
  L : Type
  V : Type
  topA : TopologicalSpace A
  topB : TopologicalSpace B
  topX : TopologicalSpace X
  topL : TopologicalSpace L
  topV : TopologicalSpace V
  chartsX : ChartedSpace TriadContractR3.H X
  chartsL : ChartedSpace (EuclideanSpace ℝ (Fin 4)) L
  chartsV : ChartedSpace (EuclideanSpace ℝ (Fin 4)) V

attribute [instance] TriadSpaces.topA TriadSpaces.topB TriadSpaces.topX TriadSpaces.topL
  TriadSpaces.topV TriadSpaces.chartsX TriadSpaces.chartsL TriadSpaces.chartsV

section Export
variable {P : Type} [TopologicalSpace P] {U : Opens P}

/-- REVISED canonical export: an R4 triad and its realization in the SAME `W U`.
The realization is a closed embedding of the FINAL space only; the earlier stages are
realized through the triad's own characteristic inclusions, never by separate maps. -/
structure CanonicalPresentationR4 (U : Opens P) where
  spaces : TriadSpaces
  triad : OneTriad4 spaces.A spaces.B spaces.X spaces.L spaces.V
  final : C(spaces.X, W U)
  final_embedding : IsClosedEmbedding final

namespace CanonicalPresentationR4
variable (C : CanonicalPresentationR4 U)

def carrier : Set (W U) := range C.final
def lower : Set (W U) := C.final '' C.triad.faces.lower
def upper : Set (W U) := C.final '' C.triad.faces.upper
/-- Realization of the stage after the two-handles: final ∘ characteristic inclusion. -/
def middleMap : C(C.spaces.B, W U) := C.final.comp C.triad.filtration.threeLayer.inclusion
/-- Realization of the initial collar stage. -/
def initialMap : C(C.spaces.A, W U) := C.middleMap.comp C.triad.filtration.twoLayer.inclusion
/-- The characteristic middle level: outgoing face after the two-handles. -/
def middleUpper : Set (W U) := C.middleMap '' C.triad.filtration.middleFaces.upper
/-- Ambient trace of the characteristic three-cell `k`. No field can replace it. -/
def threeTrace (k : Fin C.triad.filtration.three) : Set (W U) :=
  range (fun q : Handle 3 => C.final (C.triad.filtration.threeLayer.cells (k,q)))
def twoTrace (j : Fin C.triad.filtration.two) : Set (W U) :=
  range (fun q : Handle 2 => C.middleMap (C.triad.filtration.twoLayer.cells (j,q)))
/-- The SAME marked belt tube, in `W U`. -/
def ascendingTube (j : Fin C.triad.filtration.two)
    (z : CompactTriadInterface.Sphere2 × Disk 2) : W U :=
  C.middleMap (C.triad.marks.ascending j z).val
/-- The SAME marked attaching tube, in `W U`. -/
def descendingTube (k : Fin C.triad.filtration.three)
    (z : CompactTriadInterface.Sphere2 × Disk 2) : W U :=
  C.middleMap (C.triad.marks.descending k z).val
end CanonicalPresentationR4

/-- Canonical incidence of the SAME R4 triad, reindexed by the legacy labels. -/
def reindexedIncidenceR4 (C : CanonicalPresentationR4 U) {n m : ℕ}
    (d : Fin n ≃ Fin C.triad.filtration.three) (a : Fin m ≃ Fin C.triad.filtration.two) :
    (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
  LinearMap.pi (fun j =>
    (LinearMap.proj (R := ℤ) (φ := fun _ : Fin C.triad.filtration.two => ℤ) (a j)).comp
      (C.triad.boundary.comp (LinearMap.pi (fun k =>
        LinearMap.proj (R := ℤ) (φ := fun _ : Fin n => ℤ) (d.symm k)))))

end Export

section Blueprint
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- REVISED typed export for one legacy sphere presentation `Q`. Every equation uses
the SAME triad, the SAME realization and the SAME index equivalences. `side_empty`
is the empty-side requirement of the side-free contract. -/
structure PresentationExportR4 {Z : RelTriad U} (Q : Relative23 Z) where
  canonical : CanonicalPresentationR4 U
  d : Fin Q.three ≃ Fin canonical.triad.filtration.three
  a : Fin Q.two ≃ Fin canonical.triad.filtration.two
  carrier_eq : Z.carrier = canonical.carrier
  lower_eq : Z.lower = canonical.lower
  upper_eq : Z.upper = canonical.upper
  side_empty : Z.side = ∅
  middle_eq : Q.middle = canonical.middleUpper
  ascending_eq : ∀ j s, (Q.ascending j s).val = canonical.ascendingTube (a j) (s, zeroDisk 2)
  descending_eq : ∀ k s, (Q.descending k s).val = canonical.descendingTube (d k) (s, zeroDisk 2)
  ascending_tube_eq : ∀ j s z, (Q.ascending_tube j (s,z)).val = canonical.ascendingTube (a j) (s,z)
  descending_tube_eq : ∀ k s z,
    (Q.descending_tube k (s,z)).val = canonical.descendingTube (d k) (s,z)
  incidence_eq : Q.boundary = reindexedIncidenceR4 canonical d a

/-- The consumer reads the canonical DEFINITION, never a writable legacy matrix. -/
def PresentationExportR4.boundary {Z : RelTriad U} {Q : Relative23 Z}
    (C : PresentationExportR4 Q) := reindexedIncidenceR4 C.canonical C.d C.a

/-- OPEN producer obligation 1 (typed adapter with chunk embedding) for one chunk. -/
def chunkExportTarget {Z : RelTriad U} (Q : Relative23 Z) : Prop :=
  Nonempty (PresentationExportR4 Q)

/-- Provenance of one chunk export: it names the chosen realization `R` (a stage of
its exhaustion), the original chunk `z i`, the selected tail used by the blueprint's
homology basis, and the slabs. DESIGN ASSUMPTIONS, to be checked against Diagram 10.6:
the chunk lies in the tail `raw.tailIndex i`, and slabs meet it only in its end faces. -/
structure ChunkProvenanceR4 {R : OriginalRealization U}
    (E : Section10SkeletonR2.ImprovedEndsR2 R) (raw : Blueprint R E.raw) (i : ℕ)
    (C : CanonicalPresentationR4 U) where
  stage : ℕ
  in_stage : C.carrier ⊆ (R.exhaustion stage : Set (W U))
  in_chunk : C.carrier ⊆ (raw.z i).carrier
  in_tail : C.carrier ⊆ E.raw.tail (raw.tailIndex i)
  slab_faces : ∀ s : Fin raw.slabCount,
    (raw.slabs i s).carrier ∩ C.carrier ⊆ C.lower ∪ C.upper

/-- REVISED H2 consumer. `Bexport4`/`Xexport4` replace `BlueprintR3.Bexport`/`Xexport`;
`raw`, `selectedIndex`, `selected_strict`, `index_eq` are the R3 fields unchanged. -/
structure BlueprintR4 {R : OriginalRealization U}
    (E : Section10SkeletonR2.ImprovedEndsR2 R) where
  raw : Blueprint R E.raw
  Bexport4 : ∀ i, PresentationExportR4 (raw.Bhandles i)
  Xexport4 : ∀ i, PresentationExportR4 (raw.Xhandles i)
  Bprovenance : ∀ i, ChunkProvenanceR4 E raw i (Bexport4 i).canonical
  Xprovenance : ∀ i, ChunkProvenanceR4 E raw i (Xexport4 i).canonical
  selectedIndex : ℕ → ℕ
  selected_strict : StrictMono selectedIndex
  index_eq : ∀ i, raw.tailIndex i = E.selected.index (selectedIndex i)

/-- Replacement of `BlueprintR3.BhandleTrace`: the ambient trace of the SAME
characteristic three-cell of B_i. -/
def BlueprintR4.BhandleTrace4 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} (B : BlueprintR4 E)
    (i : ℕ) (k : Fin (B.raw.Bhandles i).three) : Set (W U) :=
  (B.Bexport4 i).canonical.threeTrace ((B.Bexport4 i).d k)

/-- Replacement of `ExchangedBoundaryIdentificationTargetR3`. OPEN. -/
def ExchangedBoundaryIdentificationTargetR4
    {Z : RelTriad U} {Q : Relative23 Z} {K : Section10SkeletonR2.KFamilyR2 U}
    {i : ℕ} {S : Set (W U)} {F : Section10SkeletonR2.XSystemR2 Q K i S}
    (q : Section10SkeletonR2.SignedIntersectionsR2 F)
    {Zc : RelTriad U} {Qc : Relative23 Zc} (C : PresentationExportR4 Qc)
    (d : Fin Qc.three ≃ Fin Q.three)
    (a : Fin Qc.two ≃ Section10SkeletonR2.AIndexR2 Q K i) : Prop :=
  ∀ (v : Fin Q.three → ℤ) (j : Section10SkeletonR2.AIndexR2 Q K i),
    C.boundary (fun k => v (d k)) (a.symm j) = q.intersectionMap v j

/-- OPEN producer obligation 2: provenance of a given chunk export. -/
def chunkProvenanceTarget {R : OriginalRealization U}
    (E : Section10SkeletonR2.ImprovedEndsR2 R) (raw : Blueprint R E.raw) (i : ℕ)
    (C : CanonicalPresentationR4 U) : Prop := Nonempty (ChunkProvenanceR4 E raw i C)

/-- OPEN producer obligation 3: the actual B and X chunks have empty side boundary.
If this fails for Freedman's chunks, a side-boundary extension of R4 is required. -/
def emptySideTarget {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} (raw : Blueprint R E.raw) : Prop :=
  ∀ i, (raw.B i).side = ∅ ∧ (raw.X i).side = ∅

/-- OPEN producer obligation 4: the canonical B-class-to-tail basis comparison. Each
legacy basis vector of the tail's relative third homology is the image, under the map
induced by the SAME realization, of the canonical class lift of the SAME three-handle. -/
def classToTailTarget {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} (B : BlueprintR4 E) : Prop :=
  ∀ i, ∃ (g : C((B.Bexport4 i).canonical.spaces.X, E.raw.tail (B.raw.tailIndex i)))
    (hg : MapsTo g (B.Bexport4 i).canonical.triad.faces.lower
      {x : E.raw.tail (B.raw.tailIndex i) |
        x.val ∈ frontier (E.raw.tail (B.raw.tailIndex i)) ∪
          (E.raw.tail (B.raw.tailIndex i) ∩
            (if B.raw.tailIndex i % 2 = 1 then range (top (U : Set P))
              else range (bottom (U : Set P))))}),
    (∀ x, (g x).val = (B.Bexport4 i).canonical.final x) ∧
    ∀ k, ∃ c : LinearMap.ker (TriadContractR3.incidence (B.Bexport4 i).canonical.triad.homology),
      c.val = Pi.single ((B.Bexport4 i).d k) 1 ∧
      B.raw.homology_basis i k =
        integralRelativeHomologyMap 3 g hg ((B.Bexport4 i).canonical.triad.classes.map c)

/-- OPEN, NECESSARY ONLY: the typed part of H2 on the revised export. The remaining
blueprint meaning (`RemainingGeometryR3.blueprint`, indexed by the OLD `BlueprintR3`)
must be restated on `BlueprintR4` by the skeleton owner. -/
def H2ExportTargetR4 {R : OriginalRealization U}
    (E : Section10SkeletonR2.ImprovedEndsR2 R) : Prop :=
  ∃ B : BlueprintR4 E, emptySideTarget B.raw ∧ classToTailTarget B

end Blueprint
end Poincare4D.S10R4
