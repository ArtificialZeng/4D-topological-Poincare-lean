import H3OriginalSphereArcs
import H3OriginalPhysicalCircle

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)

namespace Poincare4D.H3.OriginalSheetPair

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ}

theorem original_indices_finite :
    Finite (Fin (Bc.raw.Bhandles i).three) ∧ Finite (Fin (Bc.raw.Bhandles i).two) :=
  ⟨inferInstance, inferInstance⟩

theorem original_descending_embedding (B : BSystem T i) (k : Fin (Bc.raw.Bhandles i).three) :
    IsClosedEmbedding (B.d k) := by
  apply (B.d k).continuous.isClosedEmbedding
  intro x y h
  apply ((Bc.raw.Bhandles i).descending_emb k).injective
  apply Subtype.ext
  apply (B.casson.map 1).injective
  rw [← B.d_eq k x, ← B.d_eq k y, h]

theorem original_ascending_embedding (B : BSystem T i) (j : Fin (Bc.raw.Bhandles i).two) :
    IsClosedEmbedding (B.a j) := by
  apply (B.a j).continuous.isClosedEmbedding
  intro x y h
  apply ((Bc.raw.Bhandles i).ascending_emb j).injective
  apply Subtype.ext
  rw [← B.a_eq j x, ← B.a_eq j y, h]

private def descendingFeet (B : BSystem T i) (k : Fin (Bc.raw.Bhandles i).three) :
    Set Sphere2 :=
  ⋃ j, range (fun h : SheetHit B.d B.a k j => h.x)

private def ascendingFeet (B : BSystem T i) (j : Fin (Bc.raw.Bhandles i).two) :
    Set Sphere2 :=
  ⋃ k, range (fun h : SheetHit B.d B.a k j => h.y)

private theorem descendingFeet_finite (B : BSystem T i) (k : Fin (Bc.raw.Bhandles i).three) :
    (descendingFeet B k).Finite := by
  apply finite_iUnion
  intro j
  let := B.signs.finite k j
  exact finite_range _

private theorem ascendingFeet_finite (B : BSystem T i) (j : Fin (Bc.raw.Bhandles i).two) :
    (ascendingFeet B j).Finite := by
  apply finite_iUnion
  intro k
  let := B.signs.finite k j
  exact finite_range _

theorem original_hit_distinct (B : BSystem T i) (k : Fin (Bc.raw.Bhandles i).three)
    (j : Fin (Bc.raw.Bhandles i).two) (first second : SheetHit B.d B.a k j)
    (hne : first ≠ second) :
    first.x ≠ second.x ∧ first.y ≠ second.y ∧ B.d k first.x ≠ B.d k second.x := by
  have hd := original_descending_embedding B k
  have ha := original_ascending_embedding B j
  have hPhysical : B.d k first.x ≠ B.d k second.x := by
    intro h
    have hx := hd.injective h
    have hy := ha.injective (first.equal.symm.trans (h.trans second.equal))
    apply hne
    cases first
    cases second
    cases hx
    cases hy
    rfl
  have hx : first.x ≠ second.x := fun h => hPhysical (congrArg (B.d k) h)
  have hy : first.y ≠ second.y := fun h =>
    hPhysical (first.equal.trans ((congrArg (B.a j) h).trans second.equal.symm))
  exact ⟨hx, hy, hPhysical⟩

theorem bSystemSheetPair_holds : bSystemSheetPairTarget (Bc := Bc) := by
  intro T i B k j first second hne hopp
  obtain ⟨hx, hy, hPhysical⟩ := original_hit_distinct B k j first second hne
  obtain ⟨χd, hdf, hds⟩ := nativeChart_at_endpoints first.x second.x
  obtain ⟨χa, has, haf⟩ := nativeChart_at_endpoints second.y first.y
  refine ⟨χd, χa, hdf, hds, has, haf, ?_⟩
  intro ud vd ua va hud hvd hua hva
  obtain ⟨D, hD⟩ := chartArc_holds χd first.x second.x hdf hds hx
    (descendingFeet B k) (descendingFeet_finite B k) ud vd hud hvd
  obtain ⟨A, hA⟩ := chartArc_holds χa second.y first.y has haf hy.symm
    (ascendingFeet B j) (ascendingFeet_finite B j) ua va hua hva
  let pair : SheetPair B.signs :=
    { k := k
      j := j
      first := first
      second := second
      distinct := hne
      opposite := hopp
      dArc := D.arc
      aArc := A.arc
      d_start := D.start
      d_end := D.finish
      a_start := A.start
      a_end := A.finish
      d_embedded := D.embedded
      a_embedded := A.embedded
      d_clean := by
        intro t h0 h1 j' y he
        exact hD t h0 h1 (mem_iUnion.mpr ⟨j', ⟨⟨D.arc t, y, he⟩, rfl⟩⟩)
      a_clean := by
        intro t h0 h1 k' x he
        exact hA t h0 h1 (mem_iUnion.mpr ⟨k', ⟨⟨x, A.arc t, he.symm⟩, rfl⟩⟩) }
  exact ⟨⟨hx, hy, hPhysical, D, A, pair, rfl, rfl, rfl, rfl,
    physicalCircle_holds pair (original_descending_embedding B k).isEmbedding
      (original_ascending_embedding B j).isEmbedding⟩⟩

end Poincare4D.H3.OriginalSheetPair
