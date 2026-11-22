import I4XRelativeCompare

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {Z : Type} [TopologicalSpace Z]

theorem excision_of_buffer (k : ℕ) (T A B : Set Z)
    (hcover : interior T ∪ interior B = univ)
    (hsource : isHomotopyEquivInclusion (Subtype.val ⁻¹' A : Set T) (Subtype.val ⁻¹' B))
    (htarget : isHomotopyEquivInclusion A B) :
    Bijective (integralRelativeHomologyMap k (singularSubspaceInclusion T)
      (show MapsTo (singularSubspaceInclusion T) (Subtype.val ⁻¹' A) A from fun _ hx => hx)) := by
  let j := singularSubspaceInclusion T
  let a : MapsTo j (Subtype.val ⁻¹' A) A := fun _ hx => hx
  let b : MapsTo j (Subtype.val ⁻¹' B) B := fun _ hx => hx
  have hnat : (enlargeMap k htarget.subset).comp (integralRelativeHomologyMap k j a) =
      (integralRelativeHomologyMap k j b).comp (enlargeMap k hsource.subset) := by
    unfold enlargeMap
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    rfl
  apply (Bijective.of_comp_iff'
    (enlargeMap_bijective_of_inclusion_homotopyEquiv k htarget) _).mp
  change Bijective ((enlargeMap k htarget.subset).comp (integralRelativeHomologyMap k j a))
  rw [hnat]
  exact (canonical_excision k B T hcover).comp
    (enlargeMap_bijective_of_inclusion_homotopyEquiv k hsource)

theorem homotopyEquiv_restrict_to_host {A B X : Set Z}
    (hA : A ⊆ X) (hB : B ⊆ X) (h : isHomotopyEquivInclusion A B) :
    isHomotopyEquivInclusion (Subtype.val ⁻¹' A : Set X) (Subtype.val ⁻¹' B) := by
  obtain ⟨e, he⟩ := h
  refine ⟨(homeomorphPreimageVal hA).toHomotopyEquiv.trans
    (e.trans (homeomorphPreimageVal hB).symm.toHomotopyEquiv), ?_⟩
  intro x
  apply Subtype.ext
  exact he ((homeomorphPreimageVal hA) x)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- A compact frontier buffer with base deformations respecting both strata. -/
def CollarBuffer (n : ℕ) (X : Set (W U)) : Prop :=
  ∃ D : Set (W U), IsCompact D ∧ D ⊆ X ∧
    frontier X ⊆ interior (compactSide X ∪ D) ∧
    let B := sideSet U (minusSide n) ∪ (compactSide X ∪ D)
    isHomotopyEquivInclusion (frontier X ∪ (X ∩ sideSet U (minusSide n))) (X ∩ B) ∧
    isHomotopyEquivInclusion (ambientBase n X) B

def CollarBufferLeaf (R : OriginalRealization U) : Prop :=
  ∀ (d m n h : ℕ) (X : Set (W U)) (_ : NeatFrontier U X), TailInput R d m n h X →
    CollarBuffer n X

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem minusBoundary_eq_preimage (n : ℕ) {X : Set (W U)} (hX : IsClosed X) :
    minusBoundary n X = (Subtype.val ⁻¹' ambientBase n X : Set X) := by
  ext x
  change x.val ∈ frontier X ∪ (X ∩ sideSet U (minusSide n)) ↔
    x.val ∈ sideSet U (minusSide n) ∪ (interior X)ᶜ
  rw [hX.frontier_eq]
  simp only [mem_union, mem_sdiff, mem_inter_iff, mem_compl_iff, x.property, true_and, or_comm]

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem collarExcision_of_buffer (n : ℕ) {X : Set (W U)} (hX : IsClosed X)
    (hbuf : CollarBuffer n X) :
    Bijective (integralRelativeHomologyMap 2 (singularSubspaceInclusion X)
      (minusBoundary_maps n X)) := by
  obtain ⟨D, _, _, hfront, hsrc, htgt⟩ := hbuf
  let B := sideSet U (minusSide n) ∪ (compactSide X ∪ D)
  let A := frontier X ∪ (X ∩ sideSet U (minusSide n))
  have hcover : interior X ∪ interior B = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    by_cases hxi : x ∈ interior X
    · exact Or.inl hxi
    right
    by_cases hx : x ∈ X
    · apply interior_mono subset_union_right
      exact hfront (hX.frontier_eq.symm ▸ ⟨hx, hxi⟩)
    · apply interior_maximal _ hX.isOpen_compl hx
      exact fun _ hw => Or.inr (Or.inl (fun hi => hw (interior_subset hi)))
  have hBpre : (Subtype.val ⁻¹' (X ∩ B) : Set X) = (Subtype.val ⁻¹' B : Set X) := by
    ext x
    exact and_iff_right x.property
  have hApre : (Subtype.val ⁻¹' A : Set X) =
      (Subtype.val ⁻¹' ambientBase n X : Set X) := minusBoundary_eq_preimage n hX
  have hrestrict := homotopyEquiv_restrict_to_host (X := X)
    (show A ⊆ X from union_subset hX.frontier_subset inter_subset_left)
    (show X ∩ B ⊆ X from inter_subset_left) hsrc
  rw [hApre, hBpre] at hrestrict
  have hm := excision_of_buffer 2 X (ambientBase n X) B hcover hrestrict
    htgt
  have transfer (S : Set X) (hEq : S = (Subtype.val ⁻¹' ambientBase n X : Set X))
      (hs : MapsTo (singularSubspaceInclusion X) S (ambientBase n X)) :
      Bijective (integralRelativeHomologyMap 2 (singularSubspaceInclusion X) hs) := by
    subst S
    exact hm
  exact transfer _ (minusBoundary_eq_preimage n hX) _

theorem collarExcisionLeaf_of_buffer (R : OriginalRealization U)
    (hbuffer : CollarBufferLeaf R) : CollarExcisionLeaf R := by
  intro d m n h X N hin
  exact collarExcision_of_buffer n hin.closed (hbuffer d m n h X N hin)

end Poincare4D.H1.Handle.I4X
