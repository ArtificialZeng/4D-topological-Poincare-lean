import H2R5TargetR21
import H2R5Lemmas

/-!
LEAD-CL-H2-EXPORT-R5, revision 2.1. Elementary consequences of the R2.1 records.
Original theorem INCOMPLETE. No export, chunk or blueprint is constructed.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H2R5
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology
open CompactTriadInterface (Handle Foot FreeFace zeroDisk)

section Export
variable {P : Type} [TopologicalSpace P] {U : Opens P}

namespace CollarSlabEquivalence
variable {C : CanonicalPresentationR5 U} {Z : RelTriad U}

theorem middleLevel_subset (e : CollarSlabEquivalence C Z) : e.middleLevel ⊆ Z.carrier := by
  rintro _ ⟨x,-,rfl⟩; exact e.push_in 1 x

/-- R2: the legacy middle level reaches the side of the CHUNK, along the image of the
characteristic middle side. -/
theorem middleLevel_side (e : CollarSlabEquivalence C Z) (b : C.spaces.B)
    (hu : b ∈ C.triad.filtration.middleFaces.upper) (hs : b ∈ C.triad.sides.middleSide) :
    e.push (1, C.triad.filtration.threeLayer.inclusion b) ∈ e.middleLevel ∩ Z.side := by
  refine ⟨⟨_, ⟨b,hu,rfl⟩, rfl⟩, ?_⟩
  rw [e.side_eq]
  exact ⟨_, C.triad.sides.middle_in_side b hs, rfl⟩

/-- A point of the characteristic middle level that lies in a handle cell is not moved. -/
theorem middleLevel_of_support (e : CollarSlabEquivalence C Z) (b : C.spaces.B)
    (hu : b ∈ C.triad.filtration.middleFaces.upper)
    (hb : C.triad.filtration.threeLayer.inclusion b ∈ C.handleSupport) :
    C.middleMap b ∈ e.middleLevel :=
  ⟨_, ⟨b,hu,rfl⟩, e.push_fixed 1 _ hb⟩

/-- The marked belt tubes lie in the R2.1 middle level, at their LITERAL position. -/
theorem ascendingTube_mem_middleLevel (e : CollarSlabEquivalence C Z)
    (j : Fin C.triad.filtration.two) (z : CompactTriadInterface.Sphere2 × Disk 2) :
    C.ascendingTube j z ∈ e.middleLevel := by
  refine e.middleLevel_of_support _ (C.triad.marks.ascending j z).property ?_
  obtain ⟨s,a⟩ := z
  refine C.twoTrace_support j ⟨(a, CompactTriadInterface.sphereDisk s), ?_⟩
  exact congrArg C.triad.filtration.threeLayer.inclusion (C.triad.marks.belt_eq j s a).symm

/-- The marked attaching tubes lie in the R2.1 middle level, at their LITERAL position. -/
theorem descendingTube_mem_middleLevel (e : CollarSlabEquivalence C Z)
    (k : Fin C.triad.filtration.three) (z : CompactTriadInterface.Sphere2 × Disk 2) :
    C.descendingTube k z ∈ e.middleLevel := by
  refine e.middleLevel_of_support _ (C.triad.marks.descending k z).property ?_
  obtain ⟨s,a⟩ := z
  refine C.threeTrace_support k ⟨(CompactTriadInterface.sphereFoot s a).val, ?_⟩
  change C.triad.filtration.threeLayer.cells _ = C.triad.filtration.threeLayer.inclusion _
  rw [C.triad.marks.foot_eq k s a]
  exact C.triad.filtration.threeLayer.seam (k, CompactTriadInterface.sphereFoot s a)

end CollarSlabEquivalence

/-- For the stationary equivalence the R2.1 middle level is the R5 one. -/
theorem CanonicalPresentationR5.trivial_middleLevel (C : CanonicalPresentationR5 U) :
    C.trivialEquivalence.middleLevel = C.middleUpper := by
  ext w; constructor
  · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩; exact ⟨b,hb,rfl⟩
  · rintro ⟨b,hb,rfl⟩; exact ⟨_,⟨b,hb,rfl⟩,rfl⟩

namespace CanonicalPresentationR5
variable (C : CanonicalPresentationR5 U)

theorem regularAscending_mem (j : Fin C.triad.filtration.two)
    (s : CompactTriadInterface.Sphere2) : C.regularAscending j s ∈ C.regularLevel :=
  ⟨_, (C.triad.regular.middle_upper _).1 (C.triad.marks.ascending j (s, zeroDisk 2)).property, rfl⟩

theorem regularDescending_mem (k : Fin C.triad.filtration.three)
    (s : CompactTriadInterface.Sphere2) : C.regularDescending k s ∈ C.regularLevel :=
  ⟨_, (C.triad.regular.middle_upper _).1 (C.triad.marks.descending k (s, zeroDisk 2)).property, rfl⟩

/-- Time zero of the transport is the regular level. -/
theorem levelTransport_zero (b : C.triad.filtration.middleFaces.upper) :
    C.levelTransport 0 b ∈ C.regularLevel := by
  refine ⟨_, ?_, rfl⟩
  change C.triad.regular.height (C.triad.regular.middle_transport (0,b.val)) = _
  rw [C.triad.regular.middle_start]
  exact (C.triad.regular.middle_upper _).1 b.property

/-- Time one of the transport is the characteristic middle level. -/
theorem levelTransport_one (b : C.triad.filtration.middleFaces.upper) :
    C.levelTransport 1 b = C.middleMap b.val :=
  congrArg C.final (C.triad.regular.middle_end b.val)

end CanonicalPresentationR5

/-- A carved slab lies in the fixed collar. -/
theorem CarvedSlab.carrier_subset {K : BoundaryCollar U} {Z : RelTriad U} (S : CarvedSlab K Z) :
    Z.carrier ⊆ range K.map := by
  rw [S.carrier_eq]; exact image_subset_range _ _

/-- The two faces of a carved slab are disjoint level sets of the collar. -/
theorem CarvedSlab.faces_disjoint {K : BoundaryCollar U} {Z : RelTriad U} (S : CarvedSlab K Z) :
    Disjoint Z.lower Z.upper := by
  have h : Disjoint (K.map '' (S.base ×ˢ {S.lo})) (K.map '' (S.base ×ˢ {S.hi})) := by
    rw [Set.disjoint_image_iff K.embedding.injective, Set.disjoint_left]
    rintro ⟨m,a⟩ ⟨-,ha⟩ ⟨-,ha'⟩
    exact absurd (ha.symm.trans ha') (ne_of_lt S.lo_lt)
  rcases S.faces_eq with ⟨hl,hu⟩ | ⟨hl,hu⟩
  · rw [hl,hu]; exact h
  · rw [hl,hu]; exact h.symm

end Export

/-! ## Blueprint-level consequences -/
section Blueprint
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem export_boundary_eqR21 {Z : RelTriad U} {Q : Relative23 Z}
    (C : PresentationExportR21 Q) : Q.boundary = C.boundary := C.incidence_eq

theorem export_faces_disjointR21 {Z : RelTriad U} {Q : Relative23 Z}
    (C : PresentationExportR21 Q) : Disjoint Z.lower Z.upper := C.equivalence.faces_disjoint

/-- R2 consistency: the legacy spheres, read literally, lie in the legacy middle level
as now stated. (They are points of `Q.middle` by their type; this is the same fact
through the canonical side.) -/
theorem export_ascending_in_middleR21 {Z : RelTriad U} {Q : Relative23 Z}
    (C : PresentationExportR21 Q) (j : Fin Q.two) (s : Sphere2) :
    C.canonical.ascendingTube (C.a j) (s, zeroDisk 2) ∈ C.equivalence.middleLevel :=
  C.equivalence.ascendingTube_mem_middleLevel _ _

/-- R2: the legacy middle level of an R2.1 export meets the side of the chunk wherever
the characteristic middle face meets the middle side. -/
theorem export_middle_sideR21 {Z : RelTriad U} {Q : Relative23 Z}
    (C : PresentationExportR21 Q) (b : C.canonical.spaces.B)
    (hu : b ∈ C.canonical.triad.filtration.middleFaces.upper)
    (hs : b ∈ C.canonical.triad.sides.middleSide) :
    C.equivalence.push (1, C.canonical.triad.filtration.threeLayer.inclusion b) ∈
      Q.middle ∩ Z.side := by
  rw [C.middle_eq]; exact C.equivalence.middleLevel_side b hu hs

variable {R : OriginalRealization U}

theorem characteristic_trace_nonemptyR21 {O : H1.H1Output R} (B : BlueprintR21 O) (i : ℕ)
    (k : Fin (B.raw.Bhandles i).three) : (B.BhandleTrace i k).Nonempty :=
  (B.Bexport i).canonical.threeTrace_nonempty _

theorem core_traceR21 {O : H1.H1Output R} (B : BlueprintR21 O) :
    B.core.BhandleTrace = B.BhandleTrace := rfl

theorem trace_in_chunkR21 {O : H1.H1Output R} (B : BlueprintR21 O) (i : ℕ)
    (k : Fin (B.raw.Bhandles i).three) : B.BhandleTrace i k ⊆ (B.raw.z i).carrier :=
  (((B.Bexport i).equivalence.threeTrace_in _)).trans (B.raw.B_in i)

/-- LEVEL SANDWICH of the SAME `R.function`. -/
theorem ChunkTailProvenanceR21.level_sandwich {O : H1.H1Output R} {B : BlueprintR21 O}
    (S : ChunkTailProvenanceR21 B) (i : ℕ) (hi : 0 < S.low i) :
    (B.Bexport i).canonical.carrier ∪ (B.Xexport i).canonical.carrier ⊆
      {x | R.inputs.level (O.provenance.lo (S.low i)) < R.function x ∧
        R.function x ≤ R.inputs.level (O.provenance.hi (S.high i))} :=
  (union_subset (S.B_between i) (S.X_between i)).trans
    (O.chunk_between hi (hi.trans (S.low_lt i)))

theorem tail_antitone {O : H1.H1Output R} {a b : ℕ} (hab : a ≤ b) :
    O.ends.raw.tail b ⊆ O.ends.raw.tail a := by
  induction hab with
  | refl => exact subset_rfl
  | step _ ih => exact ((O.ends.raw.nested _).trans interior_subset).trans ih

theorem ChunkTailProvenanceR21.eventually_disjoint {O : H1.H1Output R} {B : BlueprintR21 O}
    (S : ChunkTailProvenanceR21 B) (K : Set (W U)) (hK : IsCompact K) :
    ∃ N, ∀ i, N ≤ i → Disjoint K ((B.Bexport i).canonical.carrier ∪
      (B.Xexport i).canonical.carrier) := by
  obtain ⟨n,hn⟩ := O.ends.raw.cofinal K hK
  obtain ⟨N,hN⟩ := S.low_unbounded n
  exact ⟨N, fun i hi => hn.mono_right ((union_subset (S.B_between i) (S.X_between i)).trans
    (sdiff_subset.trans (tail_antitone (hN i hi))))⟩

/-- R4: under the restated Prop every core lies in a tail that CONTAINS its own tail,
and misses the interior of a tail contained in its own tail. -/
theorem inTailTarget5R21.bracket {O : H1.H1Output R} {B : BlueprintR21 O}
    (h : inTailTarget5R21 B) (i : ℕ) :
    ∃ a b, O.ends.raw.tail (B.raw.tailIndex i) ⊆ O.ends.raw.tail a ∧
      O.ends.raw.tail b ⊆ O.ends.raw.tail (B.raw.tailIndex i) ∧
      (B.Bexport i).canonical.carrier ⊆ O.ends.raw.tail a \ interior (O.ends.raw.tail b) := by
  obtain ⟨S,hS⟩ := h
  exact ⟨S.low i, S.high i, tail_antitone (hS i).1, tail_antitone (hS i).2, S.B_between i⟩

/-- The STRONG R4 form implies the R2.1 homology comparison (`T = tail`). -/
theorem classToTailTargetR21_of_literal {O : H1.H1Output R} (B : BlueprintR21 O)
    (h : ∀ i, ∃ (g : C((B.Bexport i).canonical.spaces.X,
        O.ends.raw.tail (B.raw.tailIndex i)))
      (hg : MapsTo g (B.Bexport i).canonical.triad.faces.lower
        (tailLower O.ends.raw (B.raw.tailIndex i))),
      (∀ x, (g x).val = (B.Bexport i).canonical.final x) ∧
      ∀ k, ∃ c : LinearMap.ker
          (TriadContractR3.incidence (B.Bexport i).canonical.triad.homology),
        c.val = Pi.single ((B.Bexport i).d k) 1 ∧
        B.raw.homology_basis i k =
          integralRelativeHomologyMap 3 g hg ((B.Bexport i).canonical.triad.classes.map c)) :
    classToTailTargetR21 B := by
  intro i
  obtain ⟨g,hg,hval,hk⟩ := h i
  have h1 : integralRelativeHomologyMap 3
      (inc (O.ends.raw.tail (B.raw.tailIndex i)) (O.ends.raw.tail (B.raw.tailIndex i))
        subset_rfl)
      (show MapsTo _ (tailLower O.ends.raw (B.raw.tailIndex i))
        (tailLower O.ends.raw (B.raw.tailIndex i)) from fun x hx => hx) = LinearMap.id :=
    integralRelativeHomologyMap_id_of_mapsTo 3 _ _
  refine ⟨O.ends.raw.tail (B.raw.tailIndex i),
    frontier (O.ends.raw.tail (B.raw.tailIndex i)) ∪
      (O.ends.raw.tail (B.raw.tailIndex i) ∩
        (if B.raw.tailIndex i % 2 = 1 then range (top (U : Set P))
          else range (bottom (U : Set P)))),
    subset_rfl, fun x hx => hx, g, hg, hval, ?_, ?_⟩
  · rw [h1]; exact Function.bijective_id
  · intro k
    obtain ⟨c,hc,hb⟩ := hk k
    exact ⟨c, hc, by rw [h1]; exact hb⟩

end Blueprint
end Poincare4D.H2R5
