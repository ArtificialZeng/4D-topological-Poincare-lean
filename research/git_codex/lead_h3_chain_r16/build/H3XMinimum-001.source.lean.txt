import H3XProbeMaster

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton
open H2R5 H2R5PortBridge H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B} {T : RawMiddle B.core}

/-- One successor B tower requires two B handle labels and a D row in both
neighboring X blocks. The witnesses are read from the same coverage and matching. -/
theorem active_B_supports_two_X_rows (p : PackageR3 B F) (i : ℕ)
    (j : Fin (p.T.Bconstructed (i+1)).count) :
    Nonempty (Fin (B.core.raw.Bhandles (i+1)).two) ∧
    Nonempty (Fin (B.core.raw.Bhandles (i+1)).three) ∧
    Nonempty (Fin (B.core.raw.Xhandles i).three) ∧
    Nonempty (Fin (B.core.raw.Xhandles (i+1)).three) := by
  let pair := (p.a.bsys (i+1)).cover.pair j
  refine ⟨⟨pair.j⟩, ⟨pair.k⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact (p.N.matching i).symm (.inr (.inr ((p.a.ksrc (i+1)).minusIndex.symm pair.k)))
  · exact (p.N.matching (i+1)).symm (.inr (.inl ((p.a.ksrc (i+1)).plusIndex.symm pair.j)))

/-- The cover's pair consists of distinct ambient hits, not two labels for one point. -/
theorem active_B_has_two_physical_hits (a : H3aCertificateR3 T) (i : ℕ)
    (j : Fin (T.Bconstructed i).count) :
    let b := a.bsys i
    let p := b.cover.pair j
    b.d p.k p.first.x ≠ b.d p.k p.second.x := by
  dsimp only
  let b := a.bsys i
  let p := b.cover.pair j
  change b.d p.k p.first.x ≠ b.d p.k p.second.x
  intro he
  have hd := congrArg (fun x : T.N i 7 => x.val) he
  rw [b.d_eq, b.d_eq] at hd
  have hx : p.first.x = p.second.x :=
    ((B.core.raw.Bhandles i).descending_emb p.k).injective
      (Subtype.ext ((b.casson.map 1).injective hd))
  have ha := congrArg (fun x : T.N i 7 => x.val) (p.first.equal.symm.trans (he.trans p.second.equal))
  rw [b.a_eq, b.a_eq] at ha
  have hy : p.first.y = p.second.y :=
    ((B.core.raw.Bhandles i).ascending_emb p.j).injective (Subtype.ext ha)
  exact p.distinct (by
    cases h₁ : p.first
    cases h₂ : p.second
    rw [SheetHit.mk.injEq]
    exact ⟨by simpa only [h₁, h₂] using hx, by simpa only [h₁, h₂] using hy⟩)

#print axioms active_B_supports_two_X_rows
#print axioms active_B_has_two_physical_hits
end Poincare4D.H3X
