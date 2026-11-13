import H2R5Target
import H1Assembly

/-!
LEAD-CL-H2-EXPORT-R5. Elementary consequences of the frozen records. Original theorem
INCOMPLETE. No export, chunk or blueprint of Freedman's proof is constructed.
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

namespace CanonicalPresentationR5
variable (C : CanonicalPresentationR5 U)

theorem middleMap_embedding : IsClosedEmbedding C.middleMap :=
  C.final_embedding.comp C.triad.filtration.threeLayer.inclusion_embedding

theorem initialMap_embedding : IsClosedEmbedding C.initialMap :=
  C.middleMap_embedding.comp C.triad.filtration.twoLayer.inclusion_embedding

theorem threeTrace_nonempty (k : Fin C.triad.filtration.three) : (C.threeTrace k).Nonempty :=
  ⟨_, ⟨(zeroDisk 3, zeroDisk 2), rfl⟩⟩

theorem threeTrace_eq (k : Fin C.triad.filtration.three) :
    C.threeTrace k = C.final '' C.triad.threeTrace k := by
  ext w; constructor
  · rintro ⟨q,rfl⟩; exact ⟨_,⟨q,rfl⟩,rfl⟩
  · rintro ⟨_,⟨q,rfl⟩,rfl⟩; exact ⟨q,rfl⟩

theorem twoTrace_eq (j : Fin C.triad.filtration.two) :
    C.twoTrace j = C.final '' C.triad.twoTrace j := by
  ext w; constructor
  · rintro ⟨q,rfl⟩; exact ⟨_,⟨q,rfl⟩,rfl⟩
  · rintro ⟨_,⟨q,rfl⟩,rfl⟩; exact ⟨q,rfl⟩

theorem threeTrace_subset (k : Fin C.triad.filtration.three) : C.threeTrace k ⊆ C.carrier := by
  rintro _ ⟨q,rfl⟩; exact ⟨_, rfl⟩

/-- Every marked belt tube lies in the trace of its two-handle. -/
theorem ascendingTube_mem (j : Fin C.triad.filtration.two)
    (z : CompactTriadInterface.Sphere2 × Disk 2) : C.ascendingTube j z ∈ C.twoTrace j := by
  obtain ⟨s,a⟩ := z
  exact ⟨(a, CompactTriadInterface.sphereDisk s),
    congrArg C.middleMap (C.triad.marks.belt_eq j s a).symm⟩

/-- Every marked attaching tube lies in the trace of its three-handle. -/
theorem descendingTube_mem (k : Fin C.triad.filtration.three)
    (z : CompactTriadInterface.Sphere2 × Disk 2) : C.descendingTube k z ∈ C.threeTrace k := by
  obtain ⟨s,a⟩ := z
  refine ⟨(CompactTriadInterface.sphereFoot s a).val, ?_⟩
  change C.final _ = C.final (C.triad.filtration.threeLayer.inclusion _)
  rw [C.triad.marks.foot_eq k s a]
  exact congrArg C.final
    (C.triad.filtration.threeLayer.seam (k, CompactTriadInterface.sphereFoot s a))

theorem twoTrace_support (j : Fin C.triad.filtration.two) :
    C.triad.twoTrace j ⊆ C.handleSupport :=
  fun _ hx => Or.inl (mem_iUnion.2 ⟨j,hx⟩)

theorem threeTrace_support (k : Fin C.triad.filtration.three) :
    C.triad.threeTrace k ⊆ C.handleSupport :=
  fun _ hx => Or.inr (mem_iUnion.2 ⟨k,hx⟩)

end CanonicalPresentationR5

namespace CollarSlabEquivalence
variable {C : CanonicalPresentationR5 U} {Z : RelTriad U}

/-- The canonical realization is a core of the legacy chunk. -/
theorem core_subset (e : CollarSlabEquivalence C Z) : C.carrier ⊆ Z.carrier := by
  rintro _ ⟨x,rfl⟩; rw [← e.push_zero x]; exact e.push_in 0 x

theorem spread_injective (e : CollarSlabEquivalence C Z) : Injective e.spread := (e.push_embedding 1).injective

/-- CONSEQUENCE (recorded, review of triad R5, S1/S2): the legacy triad must be the
OPENED chunk. Its faces are disjoint, like those of every R5.1 triad. -/
theorem faces_disjoint (e : CollarSlabEquivalence C Z) : Disjoint Z.lower Z.upper := by
  rw [e.lower_eq, e.upper_eq]
  exact (Set.disjoint_image_iff e.spread_injective).2 C.triad.faces.disjoint

/-- The three-handle traces are literal: no stage of the equivalence moves them. -/
theorem threeTrace_fixed (e : CollarSlabEquivalence C Z) (t : unitInterval) (k : Fin C.triad.filtration.three) :
    (fun x => e.push (t,x)) '' C.triad.threeTrace k = C.threeTrace k := by
  rw [C.threeTrace_eq]
  exact Set.image_congr fun x hx => e.push_fixed t x (C.threeTrace_support k hx)

theorem twoTrace_fixed (e : CollarSlabEquivalence C Z) (t : unitInterval) (j : Fin C.triad.filtration.two) :
    (fun x => e.push (t,x)) '' C.triad.twoTrace j = C.twoTrace j := by
  rw [C.twoTrace_eq]
  exact Set.image_congr fun x hx => e.push_fixed t x (C.twoTrace_support j hx)

theorem threeTrace_in (e : CollarSlabEquivalence C Z) (k : Fin C.triad.filtration.three) : C.threeTrace k ⊆ Z.carrier :=
  (C.threeTrace_subset k).trans e.core_subset

end CollarSlabEquivalence

/-- COMPILED REFUTATION of the literal variant for Freedman's literal faces: if the
legacy faces meet (lines 3568–3570), no R5.1 presentation is literally the chunk. -/
theorem literalIdentity_false_of_meet (C : CanonicalPresentationR5 U) (Z : RelTriad U)
    (h : (Z.lower ∩ Z.upper).Nonempty) : ¬ LiteralIdentity C Z := by
  intro L
  have hd : Disjoint Z.lower Z.upper := by
    rw [L.lower_eq, L.upper_eq]
    exact (Set.disjoint_image_iff C.final_embedding.injective).2 C.triad.faces.disjoint
  exact (Set.disjoint_iff_inter_eq_empty.1 hd ▸ h).ne_empty rfl

/-- COMPILED REFUTATION of the literal variant for a proper core: whenever the
realization is not onto the chunk, literal identity fails. -/
theorem literalIdentity_false_of_proper (C : CanonicalPresentationR5 U) (Z : RelTriad U)
    (w : W U) (hw : w ∈ Z.carrier) (hn : w ∉ C.carrier) : ¬ LiteralIdentity C Z :=
  fun L => hn (L.carrier_eq ▸ hw)

/-! ### The image triad and the trivial equivalence -/

/-- The side of the triad and its ambient image, through the SAME realization. -/
def CanonicalPresentationR5.sideHomeo (C : CanonicalPresentationR5 U) :
    C.triad.sides.side ≃ₜ C.side :=
  (C.final_embedding.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]; rfl))

/-- The lower edge of the side and its ambient image. -/
def CanonicalPresentationR5.edgeHomeo (C : CanonicalPresentationR5 U) :
    (C.triad.sides.side ∩ C.triad.faces.lower : Set C.spaces.X) ≃ₜ
      (C.side ∩ C.lower : Set (W U)) :=
  (C.final_embedding.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by
      rw [range_comp, Subtype.range_coe]
      exact Set.image_inter C.final_embedding.injective))

/-- The ambient side chart read off the triad's own normalized side product. -/
def CanonicalPresentationR5.sideChart (C : CanonicalPresentationR5 U) :
    C.side ≃ₜ (C.side ∩ C.lower : Set (W U)) × unitInterval :=
  C.sideHomeo.symm.trans
    (C.triad.sides.product.trans (C.edgeHomeo.prodCongr (Homeomorph.refl _)))

theorem CanonicalPresentationR5.sideChart_apply (C : CanonicalPresentationR5 U)
    (y : C.triad.sides.side) :
    C.sideChart (C.sideHomeo y) =
      (C.edgeHomeo (C.triad.sides.product y).1, (C.triad.sides.product y).2) := by
  simp only [CanonicalPresentationR5.sideChart, Homeomorph.trans_apply,
    Homeomorph.symm_apply_apply]
  rfl

/-- The legacy triad literally carried by a canonical presentation. -/
def CanonicalPresentationR5.imageTriad (C : CanonicalPresentationR5 U) : RelTriad U :=
  haveI : CompactSpace C.spaces.X := C.triad.compact
  { carrier := C.carrier
    lower := C.lower
    upper := C.upper
    side := C.side
    edge := C.side ∩ C.lower
    boundary := C.lower ∪ C.side ∪ C.upper
    compact := isCompact_range C.final.continuous
    lower_compact := C.triad.faces.lower_closed.isCompact.image C.final.continuous
    upper_compact := C.triad.faces.upper_closed.isCompact.image C.final.continuous
    side_compact := C.triad.sides.closed.isCompact.image C.final.continuous
    lower_in := image_subset_range _ _
    upper_in := image_subset_range _ _
    side_in := image_subset_range _ _
    boundary_eq := rfl
    edge_eq := rfl
    side_chart := C.sideChart
    side_lower := by
      intro x
      obtain ⟨y,rfl⟩ := C.sideHomeo.surjective x
      rw [C.sideChart_apply y, ← C.triad.sides.lower y]
      exact C.final_embedding.injective.mem_set_image
    side_upper := by
      intro x
      obtain ⟨y,rfl⟩ := C.sideHomeo.surjective x
      rw [C.sideChart_apply y, ← C.triad.sides.upper y]
      exact C.final_embedding.injective.mem_set_image }

/-- The image triad's side chart is the triad's own normalized side product. -/
theorem CanonicalPresentationR5.imageTriad_side_chart (C : CanonicalPresentationR5 U)
    (x : C.triad.sides.side) (hx : C.final x.val ∈ C.imageTriad.side) :
    ((C.imageTriad.side_chart ⟨C.final x.val,hx⟩).1.val,
      (C.imageTriad.side_chart ⟨C.final x.val,hx⟩).2) =
      (C.final (C.triad.sides.product x).1.val, (C.triad.sides.product x).2) := by
  have h := C.sideChart_apply x
  change ((C.sideChart (C.sideHomeo x)).1.val, (C.sideChart (C.sideHomeo x)).2) = _
  rw [h]
  rfl

/-- Constructor: an isotopy whose time-one map is a given map `f`. -/
def CollarSlabEquivalence.ofEnd (C : CanonicalPresentationR5 U) (Z : RelTriad U)
    (push : C(unitInterval × C.spaces.X, W U)) (f : C.spaces.X → W U)
    (hf : ∀ x, push (1,x) = f x)
    (push_zero : ∀ x, push (0,x) = C.final x)
    (push_embedding : ∀ t, IsClosedEmbedding (fun x => push (t,x)))
    (push_in : ∀ t x, push (t,x) ∈ Z.carrier)
    (push_fixed : ∀ t x, x ∈ C.handleSupport → push (t,x) = C.final x)
    (carrier_eq : Z.carrier = range f)
    (lower_eq : Z.lower = f '' C.triad.faces.lower)
    (upper_eq : Z.upper = f '' C.triad.faces.upper)
    (side_eq : Z.side = f '' C.triad.sides.side)
    (side_chart_eq : ∀ (x : C.triad.sides.side) (hx : f x.val ∈ Z.side),
      ((Z.side_chart ⟨f x.val,hx⟩).1.val, (Z.side_chart ⟨f x.val,hx⟩).2) =
        (f (C.triad.sides.product x).1.val, (C.triad.sides.product x).2)) :
    CollarSlabEquivalence C Z := by
  obtain rfl : f = fun x => push (1,x) := funext fun x => (hf x).symm
  exact ⟨push, push_zero, push_embedding, push_in, push_fixed, carrier_eq, lower_eq,
    upper_eq, side_eq, side_chart_eq⟩

/-- NON-VACUITY: every canonical presentation is collar/slab equivalent to the triad
it literally carries, by the stationary isotopy. -/
def CanonicalPresentationR5.trivialEquivalence (C : CanonicalPresentationR5 U) :
    CollarSlabEquivalence C C.imageTriad where
  push := C.final.comp ⟨Prod.snd, continuous_snd⟩
  push_zero := fun _ => rfl
  push_embedding := fun _ => C.final_embedding
  push_in := fun _ x => mem_range_self x
  push_fixed := fun _ _ _ => rfl
  carrier_eq := rfl
  lower_eq := rfl
  upper_eq := rfl
  side_eq := rfl
  side_chart_eq := C.imageTriad_side_chart

end Export

/-! ## Blueprint-level consequences -/
section Blueprint
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem export_boundary_eqR5 {Z : RelTriad U} {Q : Relative23 Z} (C : PresentationExportR5 Q) :
    Q.boundary = C.boundary := C.incidence_eq

/-- Bite of the export: the legacy chunk has disjoint faces and contains the core. -/
theorem export_faces_disjointR5 {Z : RelTriad U} {Q : Relative23 Z}
    (C : PresentationExportR5 Q) : Disjoint Z.lower Z.upper := C.equivalence.faces_disjoint

theorem chunkExportTarget5_false_of_meet {Z : RelTriad U} (Q : Relative23 Z)
    (h : (Z.lower ∩ Z.upper).Nonempty) : ¬ chunkExportTarget5 Q := by
  rintro ⟨C⟩
  exact (Set.disjoint_iff_inter_eq_empty.1 (export_faces_disjointR5 C) ▸ h).ne_empty rfl

variable {R : OriginalRealization U}

theorem characteristic_trace_nonemptyR5 {O : H1.H1Output R} (B : BlueprintR5 O) (i : ℕ)
    (k : Fin (B.raw.Bhandles i).three) : (B.BhandleTrace5 i k).Nonempty :=
  (B.Bexport5 i).canonical.threeTrace_nonempty _

/-- The core's trace is the derived trace, by definition. -/
theorem core_trace {O : H1.H1Output R} (B : BlueprintR5 O) :
    B.core.BhandleTrace = B.BhandleTrace5 := rfl

/-- The B three-handle traces lie in the LEGACY chunk B_i, hence in z_i. -/
theorem trace_in_chunkR5 {O : H1.H1Output R} (B : BlueprintR5 O) (i : ℕ)
    (k : Fin (B.raw.Bhandles i).three) : B.BhandleTrace5 i k ⊆ (B.raw.z i).carrier :=
  (((B.Bexport5 i).equivalence.threeTrace_in _)).trans (B.raw.B_in i)

/-- Port of `blueprint_selected_tailR3` to the consumer interface. -/
theorem blueprint_selected_tailCore {E : Section10SkeletonR2.ImprovedEndsR2 R}
    (B : BlueprintCore E) (i : ℕ) :
    E.raw.tail (B.raw.tailIndex i) = selectedTailR3 E (B.selectedIndex i) :=
  congrArg E.raw.tail (B.index_eq i)

/-- LEVEL SANDWICH of the SAME `R.function` (review of H1, R1 and R4): the tail
provenance of the cores, read through `H1Output.provenance`. -/
theorem ChunkTailProvenance.level_sandwich {O : H1.H1Output R} {B : BlueprintR5 O}
    (S : ChunkTailProvenance B) (i : ℕ) (hi : 0 < S.low i) :
    (B.Bexport5 i).canonical.carrier ∪ (B.Xexport5 i).canonical.carrier ⊆
      {x | R.inputs.level (O.provenance.lo (S.low i)) < R.function x ∧
        R.function x ≤ R.inputs.level (O.provenance.hi (S.high i))} :=
  (union_subset (S.B_between i) (S.X_between i)).trans
    (O.chunk_between hi (hi.trans (S.low_lt i)))

/-- The cores leave every compact set: local finiteness at infinity. -/
theorem ChunkTailProvenance.eventually_disjoint {O : H1.H1Output R} {B : BlueprintR5 O}
    (S : ChunkTailProvenance B) (K : Set (W U)) (hK : IsCompact K) :
    ∃ N, ∀ i, N ≤ i → Disjoint K ((B.Bexport5 i).canonical.carrier ∪
      (B.Xexport5 i).canonical.carrier) := by
  obtain ⟨n,hn⟩ := O.ends.raw.cofinal K hK
  obtain ⟨N,hN⟩ := S.low_unbounded n
  refine ⟨N, fun i hi => hn.mono_right ?_⟩
  have hanti : ∀ a b, a ≤ b → O.ends.raw.tail b ⊆ O.ends.raw.tail a := by
    intro a b hab
    induction hab with
    | refl => exact subset_rfl
    | step _ ih => exact ((O.ends.raw.nested _).trans interior_subset).trans ih
  exact (union_subset (S.B_between i) (S.X_between i)).trans
    (sdiff_subset.trans (hanti _ _ (hN i hi)))

/-- The STRONG R4 form (a literal map of pairs into the tail) implies the frozen
homology comparison: take `T = tail`, `D = ∂⁻tail`. So the R5 target is weaker. -/
theorem classToTailTarget5_of_literal {O : H1.H1Output R} (B : BlueprintR5 O)
    (h : ∀ i, ∃ (g : C((B.Bexport5 i).canonical.spaces.X,
        O.ends.raw.tail (B.raw.tailIndex i)))
      (hg : MapsTo g (B.Bexport5 i).canonical.triad.faces.lower
        (tailLower O.ends.raw (B.raw.tailIndex i))),
      (∀ x, (g x).val = (B.Bexport5 i).canonical.final x) ∧
      ∀ k, ∃ c : LinearMap.ker
          (TriadContractR3.incidence (B.Bexport5 i).canonical.triad.homology),
        c.val = Pi.single ((B.Bexport5 i).d k) 1 ∧
        B.raw.homology_basis i k =
          integralRelativeHomologyMap 3 g hg ((B.Bexport5 i).canonical.triad.classes.map c)) :
    classToTailTarget5 B := by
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
