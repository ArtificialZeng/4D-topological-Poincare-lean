import H2R5Target

/-!
# §10 H2 on R5.1, revision 2.1 — FROZEN statements (LEAD-CL-H2-EXPORT-R5, R2.1)

Definitions and targets ONLY. The original theorem is INCOMPLETE. Nothing is proved to
exist. `H2R5Target.lean` is kept unchanged; this file supersedes its export, blueprint
and targets. It reuses `CanonicalPresentationR5`, `CollarSlabEquivalence`,
`SmoothRealizationR5`, `ChunkMorse`, `reindexedIncidenceR5`, `BlueprintCore`, `tailLower`.

Changes (review `lead_review_h2_r5`, R2, R4, R5):
* R2: `middle_eq` is stated at the time-one map of the collar/slab equivalence, so the
  legacy middle level reaches the side of the chunk (`CollarSlabEquivalence.middleLevel`).
* R4 (lead decision, ADOPTED): every legacy slab is carved out of ONE fixed collar of
  `∂W` (`BoundaryCollar`, `CarvedSlab`, `slabConventionR21`); the H1 tails are not moved.
  `inTailTarget5` is replaced by `inTailTarget5R21`: `low i ≤ tailIndex i ≤ high i`.
* R5: `middleLevelRegularTarget`, an open Prop OUTSIDE `H2TargetR21`, relates the
  characteristic middle level to the regular level and the incidence to signed
  intersections there.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H2R5
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology
open CompactTriadInterface (Handle Foot FreeFace zeroDisk)

section Export
variable {P : Type} [TopologicalSpace P] {U : Opens P}

/-- R2. The characteristic middle level carried to the legacy chunk by the time-one map
of the equivalence. It meets the side of the chunk in the image of the middle side. -/
def CollarSlabEquivalence.middleLevel {C : CanonicalPresentationR5 U} {Z : RelTriad U}
    (e : CollarSlabEquivalence C Z) : Set (W U) :=
  (fun x => e.push (1,x)) ''
    (C.triad.filtration.threeLayer.inclusion '' C.triad.filtration.middleFaces.upper)

namespace CanonicalPresentationR5
variable (C : CanonicalPresentationR5 U)

/-- The regular middle level `{height = cuts 1}` of the SAME triad, in `W U`. -/
def regularLevel : Set (W U) :=
  C.final '' {x | C.triad.regular.height x = C.triad.regular.cuts 1}
/-- The regular realization of the characteristic middle face, at time `t` of the
triad's own transport: `t = 0` is the regular level, `t = 1` the characteristic face. -/
def levelTransport (t : unitInterval) (b : C.triad.filtration.middleFaces.upper) : W U :=
  C.final (C.triad.regular.middle_transport (t,b.val))
/-- The SAME marked belt sphere, in the regular level. -/
def regularAscending (j : Fin C.triad.filtration.two) (s : CompactTriadInterface.Sphere2) : W U :=
  C.final (C.triad.regular.middle (C.triad.marks.ascending j (s, zeroDisk 2)).val).val
/-- The SAME marked attaching sphere, in the regular level. -/
def regularDescending (k : Fin C.triad.filtration.three)
    (s : CompactTriadInterface.Sphere2) : W U :=
  C.final (C.triad.regular.middle (C.triad.marks.descending k (s, zeroDisk 2)).val).val
end CanonicalPresentationR5

/-- R5, topological part. What H3 needs from one triad and that neither R5.1 nor the
export states.
* `level_embedding`: the triad's transport is an isotopy of closed embeddings of the
  characteristic middle face, from the regular level to the characteristic level.
* `hits`, `exact_hits`, `transverse`: in the regular level the marked attaching sphere
  `k` and belt sphere `j` meet in finitely many standard transverse points.
* `incidence_eq`: the canonical incidence coefficient is the signed count (Freedman
  lines 3680–3682). CAVEAT: as in `SignedIntersectionsR2`, the signs are labels; their
  agreement with local orientations is not stated here. -/
structure MiddleLevelRegular (C : CanonicalPresentationR5 U) where
  level_embedding : ∀ t, IsClosedEmbedding (C.levelTransport t)
  hits : Fin C.triad.filtration.three → Fin C.triad.filtration.two → Finset (W U)
  exact_hits : ∀ k j, (↑(hits k j) : Set (W U)) =
    range (C.regularDescending k) ∩ range (C.regularAscending j)
  transverse : ∀ k j p, p ∈ hits k j → Nonempty (Section10SkeletonR2.StandardTransversePointR2
    C.regularLevel (range (C.regularAscending j)) (range (C.regularDescending k)) p)
  sign : Fin C.triad.filtration.three → Fin C.triad.filtration.two → W U → ℤ
  sign_unit : ∀ k j p, p ∈ hits k j → sign k j p = 1 ∨ sign k j p = -1
  incidence_eq : ∀ k j, C.triad.boundary (Pi.single k 1) j = ∑ p ∈ hits k j, sign k j p

/-- R4. ONE fixed collar of `∂W = bottom ⊔ top`, of width two (slabs are `M × [0,1]` or
`M × [0,2]`, line 3588). It is data of the blueprint, chosen once. -/
structure BoundaryCollar (U : Opens P) where
  map : C((P ⊕ U) × Set.Icc (0:ℝ) 2, W U)
  embedding : IsEmbedding map
  base_bottom : ∀ p : P, map (Sum.inl p, ⟨0, by norm_num⟩) = bottom (U : Set P) p
  base_top : ∀ u : U, map (Sum.inr u, ⟨0, by norm_num⟩) = top (U : Set P) u

/-- R4. A legacy slab carved out of the fixed collar: `map (base × [lo,hi])`, with its
two faces at the collar heights `lo` and `hi` (in either order) and its side a union of
collar lines (Spec 1: shadings are product lines). -/
structure CarvedSlab (K : BoundaryCollar U) (Z : RelTriad U) where
  base : Set (P ⊕ U)
  lo : Set.Icc (0:ℝ) 2
  hi : Set.Icc (0:ℝ) 2
  lo_lt : lo < hi
  base_compact : IsCompact base
  carrier_eq : Z.carrier = K.map '' (base ×ˢ Set.Icc lo hi)
  faces_eq : (Z.lower = K.map '' (base ×ˢ {lo}) ∧ Z.upper = K.map '' (base ×ˢ {hi})) ∨
    (Z.lower = K.map '' (base ×ˢ {hi}) ∧ Z.upper = K.map '' (base ×ˢ {lo}))
  side_lines : ∀ m a, K.map (m,a) ∈ Z.side → ∀ a' ∈ Set.Icc lo hi, K.map (m,a') ∈ Z.side

end Export

section Blueprint
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Typed export, revision 2.1. As `PresentationExportR5`, except `middle_eq` (R2):
the legacy middle level is the characteristic middle level at the time-one map of the
equivalence. Marks and incidence are unchanged: `push_fixed` covers every marked tube. -/
structure PresentationExportR21 {Z : RelTriad U} (Q : Relative23 Z) where
  canonical : CanonicalPresentationR5 U
  smooth : SmoothRealizationR5 canonical
  equivalence : CollarSlabEquivalence canonical Z
  d : Fin Q.three ≃ Fin canonical.triad.filtration.three
  a : Fin Q.two ≃ Fin canonical.triad.filtration.two
  middle_eq : Q.middle = equivalence.middleLevel
  ascending_eq : ∀ j s, (Q.ascending j s).val = canonical.ascendingTube (a j) (s, zeroDisk 2)
  descending_eq : ∀ k s, (Q.descending k s).val = canonical.descendingTube (d k) (s, zeroDisk 2)
  ascending_tube_eq : ∀ j s z, (Q.ascending_tube j (s,z)).val = canonical.ascendingTube (a j) (s,z)
  descending_tube_eq : ∀ k s z,
    (Q.descending_tube k (s,z)).val = canonical.descendingTube (d k) (s,z)
  incidence_eq : Q.boundary = reindexedIncidenceR5 canonical d a

def PresentationExportR21.toChunk {Z : RelTriad U} {Q : Relative23 Z}
    (C : PresentationExportR21 Q) : ChunkPresentationR5 Z := ⟨C.canonical, C.equivalence⟩

/-- The consumer reads the canonical DEFINITION, never a writable legacy matrix. -/
def PresentationExportR21.boundary {Z : RelTriad U} {Q : Relative23 Z}
    (C : PresentationExportR21 Q) := reindexedIncidenceR5 C.canonical C.d C.a

/-- OPEN producer obligation: the typed export of one chunk. -/
def chunkExportTargetR21 {Z : RelTriad U} (Q : Relative23 Z) : Prop :=
  Nonempty (PresentationExportR21 Q)

/-- H2 consumer record over the H1 output, revision 2.1. -/
structure BlueprintR21 {R : OriginalRealization U} (O : H1.H1Output R) where
  raw : Blueprint R O.ends.raw
  Bexport : ∀ i, PresentationExportR21 (raw.Bhandles i)
  Xexport : ∀ i, PresentationExportR21 (raw.Xhandles i)
  selectedIndex : ℕ → ℕ
  selected_strict : StrictMono selectedIndex
  index_eq : ∀ i, raw.tailIndex i = O.ends.selected.index (selectedIndex i)

/-- The ambient trace of the SAME characteristic three-cell of B_i. Derived. -/
def BlueprintR21.BhandleTrace {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR21 O) (i : ℕ) (k : Fin (B.raw.Bhandles i).three) : Set (W U) :=
  (B.Bexport i).canonical.threeTrace ((B.Bexport i).d k)

/-- The consumer interface of an R2.1 blueprint. -/
def BlueprintR21.core {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR21 O) : BlueprintCore O.ends where
  raw := B.raw
  BhandleTrace := B.BhandleTrace
  selectedIndex := B.selectedIndex
  selected_strict := B.selected_strict
  index_eq := B.index_eq

/-- Replacement of `ExchangedBoundaryIdentificationTargetR3`. OPEN. -/
def ExchangedBoundaryIdentificationTargetR21
    {Z : RelTriad U} {Q : Relative23 Z} {K : Section10SkeletonR2.KFamilyR2 U}
    {i : ℕ} {S : Set (W U)} {F : Section10SkeletonR2.XSystemR2 Q K i S}
    (q : Section10SkeletonR2.SignedIntersectionsR2 F)
    {Zc : RelTriad U} {Qc : Relative23 Zc} (C : PresentationExportR21 Qc)
    (d : Fin Qc.three ≃ Fin Q.three)
    (a : Fin Qc.two ≃ Section10SkeletonR2.AIndexR2 Q K i) : Prop :=
  ∀ (v : Fin Q.three → ℤ) (j : Section10SkeletonR2.AIndexR2 Q K i),
    C.boundary (fun k => v (d k)) (a.symm j) = q.intersectionMap v j

/-- OPEN, LOAD-BEARING (Spec 3, lines 3620–3621). The statement of `classToTailTarget5`
on the R2.1 blueprint: a homology comparison through an enlarged pair. Under the carved
convention `T` absorbs the Diagram 10.7 slab of the core that lies outside the tail. -/
def classToTailTargetR21 {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR21 O) : Prop :=
  ∀ i, ∃ (T D : Set (W U)) (hT : O.ends.raw.tail (B.raw.tailIndex i) ⊆ T)
    (hD : MapsTo (inc (O.ends.raw.tail (B.raw.tailIndex i)) T hT)
      (tailLower O.ends.raw (B.raw.tailIndex i)) {y : T | y.val ∈ D})
    (g : C((B.Bexport i).canonical.spaces.X, T))
    (hg : MapsTo g (B.Bexport i).canonical.triad.faces.lower {y : T | y.val ∈ D}),
    (∀ x, (g x).val = (B.Bexport i).canonical.final x) ∧
    Bijective (integralRelativeHomologyMap 3
      (inc (O.ends.raw.tail (B.raw.tailIndex i)) T hT) hD) ∧
    ∀ k, ∃ c : LinearMap.ker
        (TriadContractR3.incidence (B.Bexport i).canonical.triad.homology),
      c.val = Pi.single ((B.Bexport i).d k) 1 ∧
      integralRelativeHomologyMap 3 (inc (O.ends.raw.tail (B.raw.tailIndex i)) T hT) hD
          (B.raw.homology_basis i k) =
        integralRelativeHomologyMap 3 g hg ((B.Bexport i).canonical.triad.classes.map c)

/-- Provenance from the SAME improved tails of the SAME `R` (as `ChunkTailProvenance`). -/
structure ChunkTailProvenanceR21 {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR21 O) where
  low : ℕ → ℕ
  high : ℕ → ℕ
  low_lt : ∀ i, low i < high i
  low_unbounded : ∀ c, ∃ N, ∀ i, N ≤ i → c ≤ low i
  B_between : ∀ i, (B.Bexport i).canonical.carrier ⊆
    O.ends.raw.tail (low i) \ interior (O.ends.raw.tail (high i))
  X_between : ∀ i, (B.Xexport i).canonical.carrier ⊆
    O.ends.raw.tail (low i) \ interior (O.ends.raw.tail (high i))

/-- OPEN, LOAD-BEARING: real Morse provenance (as `chunkMorseProvenanceTarget`). -/
def chunkMorseProvenanceTargetR21 {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR21 O) : Prop :=
  (∀ i, ChunkMorse (B.Bexport i).canonical ∧ ChunkMorse (B.Xexport i).canonical) ∧
  Nonempty (ChunkTailProvenanceR21 B)

/-- R4. The slab convention for a blueprint: one collar, every legacy slab carved from
it. The legacy slabs are those of Diagram 10.6 only; the slabs of Diagrams 10.7 and
10.8 belong to the B and X cores and are not listed in `raw.slabs`. -/
structure SlabConventionR21 {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR21 O) where
  collar : BoundaryCollar U
  carved : ∀ i (s : Fin B.raw.slabCount), CarvedSlab collar (B.raw.slabs i s)

/-- OPEN, SEPARATE (lead decision R4): the carved-slab convention holds. -/
def slabConventionR21 {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR21 O) : Prop := Nonempty (SlabConventionR21 B)

/-- OPEN, SEPARATE: the legacy (Diagram 10.6) slabs meet the legacy B and X chunks only
in their marked boundary. Under the carved convention the neighbours are pushed off
along the collar, so this is the expected incidence. -/
def slabFacesTargetR21 {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR21 O) : Prop :=
  ∀ i (s : Fin B.raw.slabCount),
    (B.raw.slabs i s).carrier ∩ (B.raw.B i).carrier ⊆ (B.raw.B i).boundary ∧
    (B.raw.slabs i s).carrier ∩ (B.raw.X i).carrier ⊆ (B.raw.X i).boundary

/-- OPEN, SEPARATE. Restated `inTailTarget5` (the literal form is FALSE under the carved
convention: the away-from-infinity slab of `Y⁺` lies outside `W_n`). Some tail
provenance brackets the index of the tail whose `H₃` chunk `i` represents. -/
def inTailTarget5R21 {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR21 O) : Prop :=
  ∃ S : ChunkTailProvenanceR21 B, ∀ i, S.low i ≤ B.raw.tailIndex i ∧ B.raw.tailIndex i ≤ S.high i

/-- OPEN, SEPARATE (review R5; needed by H3, NOT part of `H2TargetR21`): for every B
and X triad the regular middle level is a smooth four-piece of `W U` and carries the
marks transversally with the canonical incidence as signed count. -/
def middleLevelRegularTarget {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR21 O) : Prop :=
  ∀ i,
    (Nonempty (SmoothFourPiece U (B.Bexport i).canonical.regularLevel) ∧
      Nonempty (MiddleLevelRegular (B.Bexport i).canonical)) ∧
    (Nonempty (SmoothFourPiece U (B.Xexport i).canonical.regularLevel) ∧
      Nonempty (MiddleLevelRegular (B.Xexport i).canonical))

/-- H2 for one H1 output, revision 2.1. OPEN, NECESSARY ONLY. Same two load-bearing
comparisons as `H2TargetR5At`; the slab Props and `middleLevelRegularTarget` are outside. -/
def H2TargetR21At {R : OriginalRealization U} (O : H1.H1Output R) : Prop :=
  ∃ B : BlueprintR21 O, classToTailTargetR21 B ∧ chunkMorseProvenanceTargetR21 B

/-- FROZEN H2 statement, revision 2.1: every H1 output has a blueprint. -/
def H2TargetR21 (R : OriginalRealization U) : Prop :=
  ∀ O : H1.H1Output R, H2TargetR21At O

end Blueprint
end Poincare4D.H2R5
