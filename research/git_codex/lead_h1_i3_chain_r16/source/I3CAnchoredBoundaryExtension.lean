import I3CBoundaryImages

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {A : Presentation X}

abbrev AnchoredBoundaryEntry (R : OriginalRealization U) (m b : ℕ)
    {X : Set (W U)} (N : NeatFrontier U X) (A : Presentation X) (i : Fin A.count) :=
  Σ δ : Path (A.mark i).left.val (A.mark i).right.val,
    Σ Δ : (A.ambientMark i).Homotopy δ,
      Σ C : I3A.CollaredDisk R m b X N (A.mark i).side (A.ambientMark i) δ Δ,
        ActualAdmittedCollar C

def AnchoredBoundaryEntry.image {i : Fin A.count}
    (C : AnchoredBoundaryEntry R m b N A i) : Set (W U) :=
  C.2.2.2.diskTwo.seed '' sphere 0 1

def AnchoredCollarBatch.entry (F : AnchoredCollarBatch R m b N A) (i : Fin A.count) :
    AnchoredBoundaryEntry R m b N A i :=
  ⟨F.δ i,F.Δ i,F.raw i,F.admitted i⟩

private def entriesToBatch (D : ∀ i, AnchoredBoundaryEntry R m b N A i) :
    AnchoredCollarBatch R m b N A :=
  ⟨fun i => (D i).1,fun i => (D i).2.1,fun i => (D i).2.2.1,fun i => (D i).2.2.2⟩

def AnchoredCollarBatch.separatedOn (F : AnchoredCollarBatch R m b N A) (J : Finset (Fin A.count)) : Prop :=
  (J : Set (Fin A.count)).Pairwise (fun i j => Disjoint (F.entry i).image (F.entry j).image)

/-- Produce one actual marked collar while avoiding the already separated
old boundary images. The raw anchoring for the new mark is free to change. -/
def AnchoredBoundaryExtensionLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (A : Presentation X),
    OriginalDisks R m b A →
    ∀ (F : AnchoredCollarBatch R m b N A) (J : Finset (Fin A.count)),
      F.separatedOn J → ∀ i ∉ J,
        ∃ D : AnchoredBoundaryEntry R m b N A i,
          ∀ j ∈ J, Disjoint D.image (F.entry j).image

/-- With an empty obstacle family the entry is supplied by the actual
original controlled contractions, including for a nonempty presentation. -/
theorem actual_entry_with_empty_old_family (h : OriginalDisks R m b A) (i : Fin A.count) :
    ∃ D : AnchoredBoundaryEntry R m b N A i,
      ∀ j ∈ (∅ : Finset (Fin A.count)), Disjoint D.image D.image := by
  obtain ⟨F⟩ := original_disks_produce_anchored_collars (N := N) A h
  exact ⟨F.entry i,fun _ hJ => (Finset.notMem_empty _ hJ).elim⟩

theorem disjoint_anchored_boundaries_of_extension (R : OriginalRealization U)
    (hExt : AnchoredBoundaryExtensionLeaf R) : DisjointAnchoredBoundariesLeaf R := by
  classical
  intro m b X N A hA
  obtain ⟨F₀⟩ := original_disks_produce_anchored_collars (N := N) A hA
  have hBatch (J : Finset (Fin A.count)) :
      ∃ F : AnchoredCollarBatch R m b N A, F.separatedOn J := by
    induction J using Finset.induction_on with
    | empty => exact ⟨F₀,fun _ hi => (Finset.notMem_empty _ hi).elim⟩
    | insert i J hi hJ =>
        obtain ⟨F,hF⟩ := hJ
        obtain ⟨D,hD⟩ := hExt m b X N A hA F J hF i hi
        let G := entriesToBatch (Function.update F.entry i D)
        have hNew : (G.entry i).image = D.image := by
          change (Function.update F.entry i D i).image = D.image
          rw [Function.update_self]
        have hOld (j : Fin A.count) (hj : j ∈ J) : (G.entry j).image = (F.entry j).image := by
          change (Function.update F.entry i D j).image = (F.entry j).image
          have hne : j ≠ i := fun h => hi (h ▸ hj)
          rw [Function.update_of_ne hne]
        refine ⟨G,?_⟩
        intro j hj k hk hne
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · have hk' : k ∈ J := (Finset.mem_insert.mp hk).resolve_left hne.symm
          rw [hNew,hOld k hk']
          exact hD k hk'
        · rcases Finset.mem_insert.mp hk with rfl | hk'
          · rw [hOld j hj',hNew]
            exact (hD j hj').symm
          · rw [hOld j hj',hOld k hk']
            exact hF hj' hk' hne
  obtain ⟨F,hF⟩ := hBatch Finset.univ
  exact ⟨F,fun i j hij => hF (Finset.mem_univ i) (Finset.mem_univ j) hij⟩

end Poincare4D.H1.Handle.I3C
