import TriadContractR51Target
import H1Target

/-!
# §10 H2 on the sided triad contract R5.1 — FROZEN statements (LEAD-CL-H2-EXPORT-R5)

Definitions and targets ONLY. The original theorem is INCOMPLETE. Nothing here is
proved to exist: no B/X chunk, no blueprint, no export is constructed.
Freedman 1982, §10, pp. 443–447 (text lines 3557–3731). See SPEC.md.

Changes against the blocked R4 export (`S10R4ExportTarget`):
* the triad is the SIDED `OneTriad51` (product side, `product_bottom`);
* chunk identity is stated UP TO the explicit `CollarSlabEquivalence`;
* ambient smoothness is STATED (`SmoothRealizationR5`) and required by the export;
* `classToTailTarget5` is a homology comparison through an enlarged pair;
* `in_tail`, `slab_faces` are separate open Props, not part of `H2TargetR5`;
* the vacuous `in_stage` is replaced by `chunkMorseProvenanceTarget`;
* the blueprint is indexed by `H1Output R`, not by a bare `ImprovedEndsR2 R`.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H2R5
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open CompactTriadInterface (Handle Foot FreeFace zeroDisk Corner5 triadModel)
open TriadContractR51 (OneTriad51)

/-- The five intrinsic spaces of a sided triad, with the structures R5.1 uses.
`L`, `V` parametrize the lower and upper faces: four-manifolds WITH boundary. -/
structure TriadSpaces5 where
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
  chartsX : ChartedSpace Corner5 X
  chartsL : ChartedSpace (EuclideanHalfSpace 4) L
  chartsV : ChartedSpace (EuclideanHalfSpace 4) V

attribute [instance] TriadSpaces5.topA TriadSpaces5.topB TriadSpaces5.topX TriadSpaces5.topL
  TriadSpaces5.topV TriadSpaces5.chartsX TriadSpaces5.chartsL TriadSpaces5.chartsV

/-! ## The canonical presentation and its realization -/
section Export
variable {P : Type} [TopologicalSpace P] {U : Opens P}

/-- Canonical export of one chunk: a sided R5.1 triad and a closed embedding of its
FINAL space into the SAME `W U`. Earlier stages are realized only through the triad's
own characteristic inclusions. The image is a smooth CORE of the chunk, not the chunk:
see `CollarSlabEquivalence`. Smoothness of `final` is `SmoothRealizationR5`. -/
structure CanonicalPresentationR5 (U : Opens P) where
  spaces : TriadSpaces5
  triad : OneTriad51 spaces.A spaces.B spaces.X spaces.L spaces.V
  final : C(spaces.X, W U)
  final_embedding : IsClosedEmbedding final

namespace CanonicalPresentationR5
variable (C : CanonicalPresentationR5 U)

def carrier : Set (W U) := range C.final
def lower : Set (W U) := C.final '' C.triad.faces.lower
def upper : Set (W U) := C.final '' C.triad.faces.upper
def side : Set (W U) := C.final '' C.triad.sides.side
/-- Realization of the stage after the two-handles: final ∘ characteristic inclusion. -/
def middleMap : C(C.spaces.B, W U) := C.final.comp C.triad.filtration.threeLayer.inclusion
/-- Realization of the initial collar stage. -/
def initialMap : C(C.spaces.A, W U) := C.middleMap.comp C.triad.filtration.twoLayer.inclusion
/-- The characteristic middle level: outgoing face after the two-handles. -/
def middleUpper : Set (W U) := C.middleMap '' C.triad.filtration.middleFaces.upper
/-- Ambient trace of the characteristic three-cell `k`. A definition, never a field. -/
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
/-- All characteristic handle cells, in the final space. The collar/slab equivalence
is stationary here. It contains every marked tube (`belt_eq`, `foot_eq`, `seam`). -/
def handleSupport : Set C.spaces.X :=
  (⋃ j, C.triad.twoTrace j) ∪ ⋃ k, C.triad.threeTrace k
/-- Centre of the characteristic two-cell `j`, in the final space. -/
def twoCenter (j : Fin C.triad.filtration.two) : C.spaces.X :=
  C.triad.filtration.threeLayer.inclusion
    (C.triad.filtration.twoLayer.cells (j,(zeroDisk 2, zeroDisk 3)))
/-- Centre of the characteristic three-cell `k`. -/
def threeCenter (k : Fin C.triad.filtration.three) : C.spaces.X :=
  C.triad.filtration.threeLayer.cells (k,(zeroDisk 3, zeroDisk 2))
end CanonicalPresentationR5

/-- EXPLICIT COLLAR/SLAB EQUIVALENCE between the canonical core and a legacy chunk `Z`
(review of triad R5, S1). `push` is an isotopy of closed embeddings inside `Z.carrier`
which starts at the realization `final`, never moves a handle cell, and ends at a
homeomorphism of triads onto `Z`: carrier, lower face, upper face, side and the
prescribed side coordinates (normalized by `product_bottom`) are those of `Z`.
The material `Z.carrier \ range final` swept by `push` is the collar/slab that opens
the face junction into the thin side and rounds the ridges. -/
structure CollarSlabEquivalence (C : CanonicalPresentationR5 U) (Z : RelTriad U) where
  push : C(unitInterval × C.spaces.X, W U)
  push_zero : ∀ x, push (0,x) = C.final x
  push_embedding : ∀ t, IsClosedEmbedding (fun x => push (t,x))
  push_in : ∀ t x, push (t,x) ∈ Z.carrier
  push_fixed : ∀ t x, x ∈ C.handleSupport → push (t,x) = C.final x
  carrier_eq : Z.carrier = range (fun x => push (1,x))
  lower_eq : Z.lower = (fun x => push (1,x)) '' C.triad.faces.lower
  upper_eq : Z.upper = (fun x => push (1,x)) '' C.triad.faces.upper
  side_eq : Z.side = (fun x => push (1,x)) '' C.triad.sides.side
  side_chart_eq : ∀ (x : C.triad.sides.side) (hx : push (1,x.val) ∈ Z.side),
    ((Z.side_chart ⟨push (1,x.val),hx⟩).1.val, (Z.side_chart ⟨push (1,x.val),hx⟩).2) =
      (push (1,(C.triad.sides.product x).1.val), (C.triad.sides.product x).2)

/-- The time-one map of the equivalence: the homeomorphism of triads onto `Z`. -/
def CollarSlabEquivalence.spread {C : CanonicalPresentationR5 U} {Z : RelTriad U}
    (e : CollarSlabEquivalence C Z) (x : C.spaces.X) : W U := e.push (1,x)

/-- One legacy chunk presented on R5.1: the canonical core TOGETHER with its explicit
collar/slab equivalence to the chunk. Topological part of `PresentationExportR5`. -/
structure ChunkPresentationR5 (Z : RelTriad U) where
  canonical : CanonicalPresentationR5 U
  equivalence : CollarSlabEquivalence canonical Z

/-- DELIBERATELY FALSE VARIANT (refuted in `H2R5Sanity`): literal chunk identity,
with no collar/slab equivalence. Freedman's literal `∂⁻` and `∂⁺` meet (lines
3568–3570, 3637–3639); the faces of an R5.1 triad never do. -/
structure LiteralIdentity (C : CanonicalPresentationR5 U) (Z : RelTriad U) : Prop where
  carrier_eq : Z.carrier = C.carrier
  lower_eq : Z.lower = C.lower
  upper_eq : Z.upper = C.upper

/-- Canonical incidence of the SAME R5.1 triad, reindexed by the legacy labels. -/
def reindexedIncidenceR5 (C : CanonicalPresentationR5 U) {n m : ℕ}
    (d : Fin n ≃ Fin C.triad.filtration.three) (a : Fin m ≃ Fin C.triad.filtration.two) :
    (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
  LinearMap.pi (fun j =>
    (LinearMap.proj (R := ℤ) (φ := fun _ : Fin C.triad.filtration.two => ℤ) (a j)).comp
      (C.triad.boundary.comp (LinearMap.pi (fun k =>
        LinearMap.proj (R := ℤ) (φ := fun _ : Fin n => ℤ) (d.symm k)))))

/-- The handles of the SAME triad come from its OWN height: `regular.height` is a
relative Morse function whose critical points are exactly the centres of the
characteristic cells, nondegenerate, of index two between the cuts and of index three
above the second cut. (R5.1 `Regular` only makes the two cuts regular.) This is the
handle structure "soon to be determined" (line 3577), "given" at lines 3663 and 3712;
it is NOT the Morse data of the original realization. -/
structure ChunkMorse (C : CanonicalPresentationR5 U) : Prop where
  critical_exact : ∀ x : C.spaces.X,
    IsCriticalPointAt triadModel (fun y => C.triad.regular.height y) x ↔
      x ∈ range C.twoCenter ∨ x ∈ range C.threeCenter
  nondegenerate : ∀ x : C.spaces.X,
    IsCriticalPointAt triadModel (fun y => C.triad.regular.height y) x →
      IsNondegenerateCriticalPointAt triadModel (fun y => C.triad.regular.height y) x
  two_index : ∀ j,
    sigNeg (chartHessianAt
      (fun y => C.triad.regular.height ((extChartAt triadModel (C.twoCenter j)).symm y))
      (extChartAt triadModel (C.twoCenter j) (C.twoCenter j))) = 2
  three_index : ∀ k,
    sigNeg (chartHessianAt
      (fun y => C.triad.regular.height ((extChartAt triadModel (C.threeCenter k)).symm y))
      (extChartAt triadModel (C.threeCenter k) (C.threeCenter k))) = 3
  two_level : ∀ j, C.triad.regular.cuts 0 < C.triad.regular.height (C.twoCenter j) ∧
    C.triad.regular.height (C.twoCenter j) < C.triad.regular.cuts 1
  three_level : ∀ k, C.triad.regular.cuts 1 < C.triad.regular.height (C.threeCenter k) ∧
    C.triad.regular.height (C.threeCenter k) < 1

end Export

/-! ## The typed export, the blueprint and the open targets -/
section Blueprint
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- STATED ambient smoothness (review of the R4 export, F1): the realization is a
smooth immersion of the manifold with corners `X` into the SAME `W U`, at every point.
With `final_embedding` it is a smooth codimension-zero embedding. It restates the old
`CompactTriad.inclusion_smooth`/`inclusion_tangent` for the final space; it says nothing
about the characteristic cells at handle corners. -/
structure SmoothRealizationR5 (C : CanonicalPresentationR5 U) : Prop where
  final_smooth : ContMDiff triadModel NativeComparisonTransport.nativeModel ∞ C.final
  final_tangent : ∀ x, Injective
    (mfderiv triadModel NativeComparisonTransport.nativeModel C.final x)

/-- Typed export for one legacy sphere presentation `Q` of a legacy chunk `Z`. Every
equation uses the SAME triad, the SAME realization and the SAME index equivalences.
Handles, middle level, marks and incidence are LITERAL; the chunk, its faces and its
side are matched only through `equivalence`. -/
structure PresentationExportR5 {Z : RelTriad U} (Q : Relative23 Z) where
  canonical : CanonicalPresentationR5 U
  smooth : SmoothRealizationR5 canonical
  equivalence : CollarSlabEquivalence canonical Z
  d : Fin Q.three ≃ Fin canonical.triad.filtration.three
  a : Fin Q.two ≃ Fin canonical.triad.filtration.two
  middle_eq : Q.middle = canonical.middleUpper
  ascending_eq : ∀ j s, (Q.ascending j s).val = canonical.ascendingTube (a j) (s, zeroDisk 2)
  descending_eq : ∀ k s, (Q.descending k s).val = canonical.descendingTube (d k) (s, zeroDisk 2)
  ascending_tube_eq : ∀ j s z, (Q.ascending_tube j (s,z)).val = canonical.ascendingTube (a j) (s,z)
  descending_tube_eq : ∀ k s z,
    (Q.descending_tube k (s,z)).val = canonical.descendingTube (d k) (s,z)
  incidence_eq : Q.boundary = reindexedIncidenceR5 canonical d a

/-- The chunk presentation underlying an export. -/
def PresentationExportR5.toChunk {Z : RelTriad U} {Q : Relative23 Z}
    (C : PresentationExportR5 Q) : ChunkPresentationR5 Z := ⟨C.canonical, C.equivalence⟩

/-- The consumer reads the canonical DEFINITION, never a writable legacy matrix. -/
def PresentationExportR5.boundary {Z : RelTriad U} {Q : Relative23 Z}
    (C : PresentationExportR5 Q) := reindexedIncidenceR5 C.canonical C.d C.a

/-- OPEN producer obligation: the typed export of one chunk. -/
def chunkExportTarget5 {Z : RelTriad U} (Q : Relative23 Z) : Prop :=
  Nonempty (PresentationExportR5 Q)

/-- MINIMAL consumer interface (review of the R4 export, F6): everything H3–H6 read
from a blueprint. `BhandleTrace` is a field HERE only; consumers obtain a core from
`BlueprintR5.core`, where it is the derived `BhandleTrace5`. -/
structure BlueprintCore {R : OriginalRealization U}
    (E : Section10SkeletonR2.ImprovedEndsR2 R) where
  raw : Blueprint R E.raw
  BhandleTrace : ∀ i, Fin (raw.Bhandles i).three → Set (W U)
  selectedIndex : ℕ → ℕ
  selected_strict : StrictMono selectedIndex
  index_eq : ∀ i, raw.tailIndex i = E.selected.index (selectedIndex i)

/-- H2 consumer record over the H1 output (review of H1, R1). `Bexport5`/`Xexport5`
replace `BlueprintR3.Bexport`/`Xexport`. Provenance is NOT a field: see the Props below. -/
structure BlueprintR5 {R : OriginalRealization U} (O : H1.H1Output R) where
  raw : Blueprint R O.ends.raw
  Bexport5 : ∀ i, PresentationExportR5 (raw.Bhandles i)
  Xexport5 : ∀ i, PresentationExportR5 (raw.Xhandles i)
  selectedIndex : ℕ → ℕ
  selected_strict : StrictMono selectedIndex
  index_eq : ∀ i, raw.tailIndex i = O.ends.selected.index (selectedIndex i)

/-- Replacement of `BlueprintR3.BhandleTrace`: the ambient trace of the SAME
characteristic three-cell of B_i. Derived, never a field. -/
def BlueprintR5.BhandleTrace5 {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR5 O) (i : ℕ) (k : Fin (B.raw.Bhandles i).three) : Set (W U) :=
  (B.Bexport5 i).canonical.threeTrace ((B.Bexport5 i).d k)

/-- The consumer interface of an R5 blueprint. -/
def BlueprintR5.core {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR5 O) : BlueprintCore O.ends where
  raw := B.raw
  BhandleTrace := B.BhandleTrace5
  selectedIndex := B.selectedIndex
  selected_strict := B.selected_strict
  index_eq := B.index_eq

/-- Replacement of `ExchangedBoundaryIdentificationTargetR3`. OPEN. -/
def ExchangedBoundaryIdentificationTargetR5
    {Z : RelTriad U} {Q : Relative23 Z} {K : Section10SkeletonR2.KFamilyR2 U}
    {i : ℕ} {S : Set (W U)} {F : Section10SkeletonR2.XSystemR2 Q K i S}
    (q : Section10SkeletonR2.SignedIntersectionsR2 F)
    {Zc : RelTriad U} {Qc : Relative23 Zc} (C : PresentationExportR5 Qc)
    (d : Fin Qc.three ≃ Fin Q.three)
    (a : Fin Qc.two ≃ Section10SkeletonR2.AIndexR2 Q K i) : Prop :=
  ∀ (v : Fin Q.three → ℤ) (j : Section10SkeletonR2.AIndexR2 Q K i),
    C.boundary (fun k => v (d k)) (a.symm j) = q.intersectionMap v j

/-- Freedman's `∂⁻` of a tail (lines 3510, 3620–3621): frontier, and the top for odd
index, the bottom for even index. The SAME subspace as in `Blueprint.homology_basis`. -/
abbrev tailLower {R : OriginalRealization U} (E : ImprovedEnds R) (n : ℕ) : Set (E.tail n) :=
  {x : E.tail n | x.val ∈ frontier (E.tail n) ∪
    (E.tail n ∩ (if n % 2 = 1 then range (top (U : Set P)) else range (bottom (U : Set P))))}

/-- OPEN, LOAD-BEARING (Spec 3, lines 3620–3621): the class of each B three-handle
"represents" the legacy basis vector of `H₃(tail, ∂⁻tail)`. HOMOLOGY COMPARISON, not a
map of pairs into the tail: the realization maps `(X, lower)` into an ENLARGED pair
`(T, D) ⊇ (tail, ∂⁻tail)` whose inclusion is bijective on `H₃`, and the two images agree.
`T` absorbs slabs glued away from infinity, `D` the collar of `∂⁻` crossed by the opened
and rounded lower face. `T = tail`, `D = ∂⁻tail` gives back the R4 statement. -/
def classToTailTarget5 {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR5 O) : Prop :=
  ∀ i, ∃ (T D : Set (W U)) (hT : O.ends.raw.tail (B.raw.tailIndex i) ⊆ T)
    (hD : MapsTo (inc (O.ends.raw.tail (B.raw.tailIndex i)) T hT)
      (tailLower O.ends.raw (B.raw.tailIndex i)) {y : T | y.val ∈ D})
    (g : C((B.Bexport5 i).canonical.spaces.X, T))
    (hg : MapsTo g (B.Bexport5 i).canonical.triad.faces.lower {y : T | y.val ∈ D}),
    (∀ x, (g x).val = (B.Bexport5 i).canonical.final x) ∧
    Bijective (integralRelativeHomologyMap 3
      (inc (O.ends.raw.tail (B.raw.tailIndex i)) T hT) hD) ∧
    ∀ k, ∃ c : LinearMap.ker
        (TriadContractR3.incidence (B.Bexport5 i).canonical.triad.homology),
      c.val = Pi.single ((B.Bexport5 i).d k) 1 ∧
      integralRelativeHomologyMap 3 (inc (O.ends.raw.tail (B.raw.tailIndex i)) T hT) hD
          (B.raw.homology_basis i k) =
        integralRelativeHomologyMap 3 g hg ((B.Bexport5 i).canonical.triad.classes.map c)

/-- Provenance from the SAME improved tails of the SAME `R`: every B and X core lies
between two improved frontiers whose indices go to infinity. By `H1Output.provenance`
this is a sandwich between two levels of the SAME `R.function` (`H2R5Lemmas`), which is
all that H1 supplies (review of H1, R4). `low i = 0` (the whole `W U`) is allowed for
finitely many chunks only. The upper bound alone would be automatic by compactness. -/
structure ChunkTailProvenance {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR5 O) where
  low : ℕ → ℕ
  high : ℕ → ℕ
  low_lt : ∀ i, low i < high i
  low_unbounded : ∀ c, ∃ N, ∀ i, N ≤ i → c ≤ low i
  B_between : ∀ i, (B.Bexport5 i).canonical.carrier ⊆
    O.ends.raw.tail (low i) \ interior (O.ends.raw.tail (high i))
  X_between : ∀ i, (B.Xexport5 i).canonical.carrier ⊆
    O.ends.raw.tail (low i) \ interior (O.ends.raw.tail (high i))

/-- OPEN, LOAD-BEARING: real Morse provenance. Replaces the vacuous `in_stage`.
(a) the handles of every B and X triad are those of its own relative Morse height;
(b) the cores march to infinity between improved frontiers of the SAME realization. -/
def chunkMorseProvenanceTarget {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR5 O) : Prop :=
  (∀ i, ChunkMorse (B.Bexport5 i).canonical ∧ ChunkMorse (B.Xexport5 i).canonical) ∧
  Nonempty (ChunkTailProvenance B)

/-- OPEN, SEPARATE, AT RISK (review of the R4 export, F4.2): every core lies in the
tail of its own index. Slab material may leave that tail (lines 3652–3653, 3711–3712).
NOT part of `H2TargetR5`. -/
def inTailTarget5 {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR5 O) : Prop :=
  ∀ i, (B.Bexport5 i).canonical.carrier ⊆ O.ends.raw.tail (B.raw.tailIndex i) ∧
    (B.Xexport5 i).canonical.carrier ⊆ O.ends.raw.tail (B.raw.tailIndex i)

/-- OPEN, SEPARATE, AT RISK (review of the R4 export, F4.3): the legacy slabs meet the
legacy B and X chunks only in their marked boundary (faces and side). The slabs of
Diagram 10.7 are absorbed into `Y⁺ ⊇ B` (lines 3652–3672) and may violate this.
NOT part of `H2TargetR5`. -/
def slabFacesTarget5 {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR5 O) : Prop :=
  ∀ i (s : Fin B.raw.slabCount),
    (B.raw.slabs i s).carrier ∩ (B.raw.B i).carrier ⊆ (B.raw.B i).boundary ∧
    (B.raw.slabs i s).carrier ∩ (B.raw.X i).carrier ⊆ (B.raw.X i).boundary

/-- H2 for one H1 output. OPEN, NECESSARY ONLY: the typed blueprint with the two
load-bearing comparisons. Spec 0, 1, 5 and the slab identities are not stated here. -/
def H2TargetR5At {R : OriginalRealization U} (O : H1.H1Output R) : Prop :=
  ∃ B : BlueprintR5 O, classToTailTarget5 B ∧ chunkMorseProvenanceTarget B

/-- FROZEN H2 statement for the realization `R`: every H1 output has a blueprint. -/
def H2TargetR5 (R : OriginalRealization U) : Prop :=
  ∀ O : H1.H1Output R, H2TargetR5At O

end Blueprint
end Poincare4D.H2R5
