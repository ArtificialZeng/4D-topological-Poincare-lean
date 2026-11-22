import H2FStatementsR3
import I4XCollar

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open H1.Handle (minusSide sideSet)
open H1.Handle.I4X
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}

/-- All-degree version of the accepted I4 collar-buffer excision,
on the original singular pair map. -/
theorem c1_tail_excision_of_buffer_R3 (k n : ℕ) {X : Set (W U)} (hX : IsClosed X)
    (hbuf : CollarBuffer n X) :
    Bijective (integralRelativeHomologyMap k (singularSubspaceInclusion X)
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
  have hm := excision_of_buffer k X (ambientBase n X) B hcover hrestrict htgt
  have transfer (S : Set X) (hEq : S = (Subtype.val ⁻¹' ambientBase n X : Set X))
      (hs : MapsTo (singularSubspaceInclusion X) S (ambientBase n X)) :
      Bijective (integralRelativeHomologyMap k (singularSubspaceInclusion X) hs) := by
    subst S
    exact hm
  exact transfer _ (minusBoundary_eq_preimage n hX) _

theorem c1_tailLower_eq_minusBoundary_R3 (O : AnchoredOutput seed) (n : ℕ) :
    tailLower O.ends.raw n = minusBoundary n (O.ends.raw.tail n) := by
  unfold tailLower minusBoundary minusSide
  split_ifs <;> rfl

/-- Closed-pair excision on the actual positive H1 tail, with no extra
collar hypothesis. The source and target are the literal R3 pairs. -/
theorem c1_tail_excision_R3 (O : AnchoredOutput seed) (k n : ℕ) (hn : 0 < n) :
    ∃ h : MapsTo (singularSubspaceInclusion (O.ends.raw.tail n)) (tailLower O.ends.raw n)
        (ambientBase n (O.ends.raw.tail n)),
      Bijective (integralRelativeHomologyMap k
        (singularSubspaceInclusion (O.ends.raw.tail n)) h) := by
  let X := O.ends.raw.tail n
  have hbuf := collarBuffer_of_frontierPush n (O.ends.raw.closed n)
    (frontierPush_of_compact X (O.neat n hn) (O.ends.raw.frontier_compact n))
  rw [c1_tailLower_eq_minusBoundary_R3]
  exact ⟨minusBoundary_maps n X,c1_tail_excision_of_buffer_R3 k n (O.ends.raw.closed n) hbuf⟩

end Poincare4D.H2F
