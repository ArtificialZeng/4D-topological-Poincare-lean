import I4XLocalCoreHomology

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff BigOperators
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

def coreIntoCoreBase {R : OriginalRealization U} {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} (B : Batch R m n b X N)
    (hX : IsClosed X) (i : Fin B.j) :
    C(coreDom (B.sites i).placement (B.sites i).k, coreBase B) :=
  let f := subtractCoreMap (B.sites i) hX
  ⟨fun x => ⟨f x, Or.inr (mem_iUnion.mpr ⟨i, ⟨x.val, x.property, rfl⟩⟩)⟩,
    f.continuous.subtype_mk _⟩

theorem coreIntoCoreBase_maps {R : OriginalRealization U} {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} (B : Batch R m n b X N)
    (hX : IsClosed X) (i : Fin B.j) :
    MapsTo (coreIntoCoreBase B hX i) (coreBoundary (B.sites i).placement (B.sites i).k)
      ({x | x.val ∈ minusBoundary n X} : Set (coreBase B)) := by
  intro x hx
  change x ∈ (subtractCoreMap (B.sites i) hX) ⁻¹' minusBoundary n X
  rw [subtractCoreMap_preimage_minusBoundary n (B.sites i) hX (B.minus_placement i)]
  exact hx

/-- The sum of the original degree-one maps of all embedded core pairs. -/
def corePairDegreeOneSum {R : OriginalRealization U} {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} (B : Batch R m n b X N) (hX : IsClosed X) :
    (∀ i : Fin B.j, integralRelativeHomology 1 (coreBoundary (B.sites i).placement (B.sites i).k)) →ₗ[ℤ]
      integralRelativeHomology 1 ({x | x.val ∈ minusBoundary n X} : Set (coreBase B)) := by
  let f : (∀ i : Fin B.j,
      integralRelativeHomology 1 (coreBoundary (B.sites i).placement (B.sites i).k)) →+
      integralRelativeHomology 1 ({x | x.val ∈ minusBoundary n X} : Set (coreBase B)) :=
    { toFun := fun a => ∑ i, integralRelativeHomologyMap 1 (coreIntoCoreBase B hX i)
        (coreIntoCoreBase_maps B hX i) (a i)
      map_zero' := by simp
      map_add' := by
        intro a c
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib] }
  exact { f with map_smul' := fun k x => map_intCast_smul f ℤ ℤ k x }

/-- Excision of the actual finite union of attached cores, in the needed degree. -/
def CorePairAttachmentExcisionLeaf (R : OriginalRealization U) : Prop :=
  ∀ {m n b : ℕ} {X : Set (W U)} {N : NeatFrontier U X} (B : Batch R m n b X N)
    (hX : IsClosed X), Surjective (corePairDegreeOneSum B hX)

theorem corePairH1Leaf_of_attachment_excision (R : OriginalRealization U)
    (hattach : CorePairAttachmentExcisionLeaf R) : CorePairH1Leaf R := by
  intro m n b X N B hX
  have : ∀ i : Fin B.j,
      Subsingleton (integralRelativeHomology 1 (coreBoundary (B.sites i).placement (B.sites i).k)) :=
    fun i => localCoreH1_subsingleton_of_index n (B.sites i).placement
      (B.minus_placement i) (B.index_two i)
  exact (hattach B hX).subsingleton

end Poincare4D.H1.Handle.I4X
