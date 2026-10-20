import ActualOriginalSeparatedEndArcs
import ActualRegularArcTube

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalDisjointEndTubes
open ActualOriginalDisjointEndArcs RegularEmbeddedArcTube

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- The actual range of the closed3box-domain embedding retained by the record. -/
def tubeRange {D : Set M} {p q : M} (T : RegularArcTube D p q) : Set M :=
  range (arcTubeMap 𝓘(ℝ, Euclidean4) T.chart T.radius)

/-- Thicken each SAME actual core arc inside its own separated open region.
The ambient-region enlargement changes only containment proofs; all genuine
charts, radii, maps, exact axes and closed embeddings are preserved. -/
theorem exists_disjoint_tubes_for_same_arc_family [SigmaCompactSpace M]
    {N : ℕ} {D : Set M} {p q : Fin N → M} {γ : Fin N → ℝ → M}
    (hγ : OriginalRegularArcFamily D p q γ)
    (V : Fin N → Set M)
    (hV : ∀ i, IsOpen (V i) ∧ γ i '' Icc (0 : ℝ) 1 ⊆ V i ∧ V i ⊆ D)
    (hVdisj : Pairwise fun i j => Disjoint (V i) (V j)) :
    ∃ T : ∀ i, RegularArcTube D (p i) (q i),
      (∀ i, (T i).center = γ i) ∧
      (∀ i, tubeRange (T i) ⊆ V i) ∧
      Pairwise (fun i j => Disjoint (tubeRange (T i)) (tubeRange (T j))) := by
  classical
  have hsmall (i : Fin N) : ∃ T : RegularArcTube (V i) (p i) (q i), T.center = γ i := by
    apply exists_tube_for_same_regular_arc (hV i).1 (γ i)
      (hγ.smooth i) (hγ.source i) (hγ.target i) _ (hγ.injOn i) (hγ.velocity i)
    intro t ht
    exact (hV i).2.1 ⟨t, ht, rfl⟩
  choose S hS using hsmall
  let T : ∀ i, RegularArcTube D (p i) (q i) := fun i =>
    { center := (S i).center
      smooth := (S i).smooth
      initial := (S i).initial
      terminal := (S i).terminal
      center_mem := fun t ht => (hV i).2.2 ((S i).center_mem t ht)
      center_inj := (S i).center_inj
      center_regular := (S i).center_regular
      chart := (S i).chart
      radius := (S i).radius
      radius_pos := (S i).radius_pos
      axis := (S i).axis
      source := (S i).source
      embedding := (S i).embedding
      image_mem := fun z => (hV i).2.2 ((S i).image_mem z) }
  have hrange (i : Fin N) : tubeRange (T i) ⊆ V i := by
    rintro x ⟨z, rfl⟩
    exact (S i).image_mem z
  refine ⟨T, hS, hrange, ?_⟩
  intro i j hne
  exact (hVdisj hne).mono (hrange i) (hrange j)

end Poincare4D.ActualOriginalDisjointEndTubes
