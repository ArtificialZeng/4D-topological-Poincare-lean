import H2R5Lemmas
import TriadR51Instances

/-!
LEAD-CL-H2-EXPORT-R5. Sanity only. Original theorem INCOMPLETE.

The no-handle sided product triad `noHandles51` on `([0,1] × S³) × [0,1]`:
* `productChunk`: realized by the identity onto `W ⊤`; inhabits `CanonicalPresentationR5`
  and satisfies `ChunkMorse` (no critical point).
* `slabCore`: the SAME triad realized as the middle half `P × [1/4,3/4]`. It is
  collar/slab equivalent to the legacy triad of `productChunk` (two end slabs
  `P × [0,1/4]`, `P × [3/4,1]` are swept by the isotopy), and it is NOT literally that
  triad: the deliberately false variant `LiteralIdentity` is refuted.
NOT instantiated: `SmoothRealizationR5` (the base `[0,1] × S³` has a boundary, so `W ⊤`
has no capped smooth structure here), `PresentationExportR5`, `BlueprintR5`.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H2R5.Sanity
open Section10Skeleton
open TriadContractR5.Cylinder (P X)
open TriadContractR51.Cylinder (noHandles51)

/-- The spaces of the no-handle sided product triad. -/
def spaces : TriadSpaces5 where
  A := X
  B := X
  X := X
  L := P
  V := P
  topA := inferInstance
  topB := inferInstance
  topX := inferInstance
  topL := inferInstance
  topV := inferInstance
  chartsX := inferInstance
  chartsL := inferInstance
  chartsV := inferInstance

/-- Vertical squeeze: time `s = 0` is `t ↦ 1/4 + t/2`, time `s = 1` is the identity. -/
def squeeze (s t : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (1/4 + (t : ℝ)/2) + s * t, by
    have hs := s.property; have ht := t.property
    constructor
    · nlinarith [hs.1, hs.2, ht.1, ht.2]
    · nlinarith [hs.1, hs.2, ht.1, ht.2]⟩

theorem squeeze_one (t : unitInterval) : squeeze 1 t = t := by
  apply Subtype.ext; simp [squeeze]

theorem squeeze_injective (s : unitInterval) : Injective (squeeze s) := by
  intro t t' h
  have h' := congrArg Subtype.val h
  simp only [squeeze] at h'
  have hs := s.property
  apply Subtype.ext
  nlinarith [hs.1, hs.2]

/-- The isotopy of realizations into `W ⊤`. -/
def push : C(unitInterval × X, W (⊤ : Opens P)) :=
  ⟨fun z => ⟨(z.2.1, squeeze z.1 z.2.2), Or.inr trivial⟩,
    Continuous.subtype_mk (by unfold squeeze; fun_prop) _⟩

theorem push_embedding (s : unitInterval) :
    IsClosedEmbedding (fun x : X => push (s,x)) := by
  have : CompactSpace X := noHandles51.compact
  refine Continuous.isClosedEmbedding (push.continuous.comp (by fun_prop)) ?_
  intro x y h
  have h' : (x.1, squeeze s x.2) = (y.1, squeeze s y.2) := congrArg Subtype.val h
  exact Prod.ext (Prod.mk.inj h').1 (squeeze_injective s (Prod.mk.inj h').2)

/-- The identity realization: `P × [0,1]` is the whole capped cylinder over `⊤`. -/
def fullFinal : C(X, W (⊤ : Opens P)) :=
  ⟨fun z => ⟨z, Or.inr trivial⟩, Continuous.subtype_mk continuous_id _⟩

theorem push_one (x : X) : push (1,x) = fullFinal x :=
  Subtype.ext (Prod.ext rfl (squeeze_one x.2))

theorem fullFinal_embedding : IsClosedEmbedding fullFinal := by
  have : CompactSpace X := noHandles51.compact
  exact fullFinal.continuous.isClosedEmbedding
    (fun x y h => congrArg (fun w : W (⊤ : Opens P) => w.val) h)

/-- The honest no-handle product chunk. -/
def productChunk : CanonicalPresentationR5 (⊤ : Opens P) where
  spaces := spaces
  triad := noHandles51
  final := fullFinal
  final_embedding := fullFinal_embedding

theorem canonicalPresentationR5_nonempty :
    Nonempty (CanonicalPresentationR5 (⊤ : Opens P)) := ⟨productChunk⟩

theorem productChunk_carrier : productChunk.carrier = univ :=
  eq_univ_of_forall fun w => ⟨w.val, Subtype.ext rfl⟩

theorem productChunk_side_nonempty : productChunk.side.Nonempty :=
  TriadContractR51.Cylinder.noHandles51_side_nonempty.image _

theorem handleSupport_empty (C : CanonicalPresentationR5 (⊤ : Opens P))
    (h2 : C.triad.filtration.two = 0) (h3 : C.triad.filtration.three = 0) :
    C.handleSupport = ∅ := by
  ext x
  simp only [CanonicalPresentationR5.handleSupport, mem_union, mem_iUnion, mem_empty_iff_false,
    iff_false, not_or, not_exists]
  exact ⟨fun j => (Fin.elim0 (h2 ▸ j)), fun k => (Fin.elim0 (h3 ▸ k))⟩

/-- The product chunk satisfies the Morse clause: its height has no critical point. -/
theorem productChunk_morse : ChunkMorse productChunk where
  critical_exact := by
    intro x
    constructor
    · intro h
      exfalso
      have hsur := TriadContractR5.ProductTopology.height_submersion (P := P) x
      obtain ⟨v,hv⟩ := hsur (1 : ℝ)
      have h0 : mfderiv CompactTriadInterface.triadModel 𝓘(ℝ,ℝ)
          (TriadContractR5.ProductTopology.height (P := P)) x = 0 := h
      rw [h0] at hv
      exact (zero_ne_one (α := ℝ)) hv
    · rintro (⟨j,-⟩ | ⟨k,-⟩)
      · exact Fin.elim0 j
      · exact Fin.elim0 k
  nondegenerate := by
    intro x h
    exfalso
    have hsur := TriadContractR5.ProductTopology.height_submersion (P := P) x
    obtain ⟨v,hv⟩ := hsur (1 : ℝ)
    have h0 : mfderiv CompactTriadInterface.triadModel 𝓘(ℝ,ℝ)
        (TriadContractR5.ProductTopology.height (P := P)) x = 0 := h
    rw [h0] at hv
    exact (zero_ne_one (α := ℝ)) hv
  two_index := fun j => Fin.elim0 j
  three_index := fun k => Fin.elim0 k
  two_level := fun j => Fin.elim0 j
  three_level := fun k => Fin.elim0 k

/-- The SAME triad realized as the middle half: a proper core of the product chunk. -/
def slabCore : CanonicalPresentationR5 (⊤ : Opens P) where
  spaces := spaces
  triad := noHandles51
  final := ⟨fun x => push (0,x), push.continuous.comp (by fun_prop)⟩
  final_embedding := push_embedding 0

/-- COLLAR/SLAB EQUIVALENCE with a non-stationary isotopy: the core `P × [1/4,3/4]` and
the legacy product chunk, which is the core plus two end slabs. -/
def slabEquivalence : CollarSlabEquivalence slabCore productChunk.imageTriad :=
  CollarSlabEquivalence.ofEnd slabCore productChunk.imageTriad push fullFinal push_one
    (fun _ => rfl) push_embedding
    (fun t x => ⟨(push (t,x)).val, Subtype.ext rfl⟩)
    (fun t x hx => by
      rw [handleSupport_empty slabCore rfl rfl] at hx
      exact hx.elim)
    rfl rfl rfl rfl productChunk.imageTriad_side_chart

theorem collarSlabEquivalence_nonempty :
    Nonempty (CollarSlabEquivalence slabCore productChunk.imageTriad) := ⟨slabEquivalence⟩

/-- The legacy product chunk is presented on R5.1, by a proper core. -/
theorem chunkPresentationR5_nonempty :
    Nonempty (ChunkPresentationR5 productChunk.imageTriad) := ⟨⟨slabCore, slabEquivalence⟩⟩

/-- The core is proper: the bottom of the chunk is not in it. -/
theorem slabCore_proper (p : P) :
    (fullFinal (p,0)) ∈ productChunk.imageTriad.carrier ∧ fullFinal (p,0) ∉ slabCore.carrier := by
  refine ⟨mem_range_self _, ?_⟩
  rintro ⟨x,hx⟩
  have h : (((slabCore.final x).val.2 : unitInterval) : ℝ) = 0 := by rw [hx]; rfl
  have h2 : (((slabCore.final x).val.2 : unitInterval) : ℝ) =
      (1 - ((0 : unitInterval) : ℝ)) * (1/4 + (x.2 : ℝ)/2) + ((0 : unitInterval) : ℝ) * x.2 := rfl
  have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  have ht := x.2.property
  rw [h2, h0] at h
  nlinarith [ht.1]

/-- COMPILED REFUTATION of the deliberately false variant: the SAME core and the SAME
legacy chunk that are collar/slab equivalent are not literally identical. -/
theorem literalIdentity_false (p : P) : ¬ LiteralIdentity slabCore productChunk.imageTriad :=
  literalIdentity_false_of_proper slabCore productChunk.imageTriad (fullFinal (p,0))
    (slabCore_proper p).1 (slabCore_proper p).2

/-- The literal variant as a universal design rule is false. -/
def literalVariant : Prop :=
  ∀ (C : CanonicalPresentationR5 (⊤ : Opens P)) (Z : RelTriad (⊤ : Opens P)),
    CollarSlabEquivalence C Z → LiteralIdentity C Z

theorem literalVariant_false : ¬ literalVariant := fun h =>
  literalIdentity_false TriadContractR5.Cylinder.resident (h _ _ slabEquivalence)

end Poincare4D.H2R5.Sanity
