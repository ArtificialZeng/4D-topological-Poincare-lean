import H1I2NetPairMaps
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Edgewise comparison maps are inverse on path components, including any
stratum in which each edge lies wholly or which it misses wholly. -/
theorem attachment_composite_paths {ι : Type} (X V : Set (W U))
    (E F : ι → Set (W U))
    (f : C((X ∪ ⋃ i, E i : Set (W U)),(X ∪ ⋃ i, F i : Set (W U))))
    (g : C((X ∪ ⋃ i, F i : Set (W U)),(X ∪ ⋃ i, E i : Set (W U))))
    (hfX : ∀ z, z.val ∈ X → (f z).val = z.val)
    (hgX : ∀ z, z.val ∈ X → (g z).val = z.val)
    (hfE : ∀ i z, z.val ∈ E i → (f z).val ∈ F i)
    (hgF : ∀ i z, z.val ∈ F i → (g z).val ∈ E i)
    (hF : ∀ i, IsPathConnected (F i))
    (hFV : ∀ i, F i ⊆ V ∨ Disjoint (F i) V) :
    (∀ y, JoinedIn (X ∪ ⋃ i, F i) (f (g y)).val y.val) ∧
    (∀ y, y.val ∈ V → JoinedIn ((X ∪ ⋃ i, F i) ∩ V) (f (g y)).val y.val) := by
  have hfix (y : (X ∪ ⋃ i, F i : Set (W U))) (hy : y.val ∈ X) :
      (f (g y)).val = y.val := by
    have hg := hgX y hy
    exact (hfX (g y) (by rw [hg]; exact hy)).trans hg
  constructor
  · intro y
    rcases y.property with hy | hy
    · rw [hfix y hy]
      exact ⟨Path.refl _, fun _ => y.property⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact ((hF i).joinedIn _ (hfE i (g y) (hgF i y hi)) _ hi).mono
        (fun _ hw => Or.inr (mem_iUnion.mpr ⟨i,hw⟩))
  · intro y hyV
    rcases y.property with hy | hy
    · rw [hfix y hy]
      exact ⟨Path.refl _, fun _ => ⟨y.property,hyV⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      rcases hFV i with hs | hd
      · exact ((hF i).joinedIn _ (hfE i (g y) (hgF i y hi)) _ hi).mono
          (fun _ hw => ⟨Or.inr (mem_iUnion.mpr ⟨i,hw⟩),hs hw⟩)
      · exact False.elim (Set.disjoint_left.mp hd hi hyV)

theorem endComponents_attachment_maps {ι : Type} (X V : Set (W U))
    (E F : ι → Set (W U))
    (f : C((X ∪ ⋃ i, E i : Set (W U)),(X ∪ ⋃ i, F i : Set (W U))))
    (g : C((X ∪ ⋃ i, F i : Set (W U)),(X ∪ ⋃ i, E i : Set (W U))))
    (hfX : ∀ z, z.val ∈ X → (f z).val = z.val)
    (hgX : ∀ z, z.val ∈ X → (g z).val = z.val)
    (hfE : ∀ i z, z.val ∈ E i → (f z).val ∈ F i)
    (hgF : ∀ i z, z.val ∈ F i → (g z).val ∈ E i)
    (hF : ∀ i, IsPathConnected (F i))
    (hV : ∀ i, (E i ⊆ V ∧ F i ⊆ V) ∨ (Disjoint (E i) V ∧ Disjoint (F i) V))
    (h : EndComponents V (X ∪ ⋃ i, E i)) : EndComponents V (X ∪ ⋃ i, F i) := by
  have hfV : ∀ z, z.val ∈ V → (f z).val ∈ V := by
    intro z hzV
    rcases z.property with hz | hz
    · rw [hfX z hz]; exact hzV
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      rcases hV i with hs | hd
      · exact hs.2 (hfE i z hi)
      · exact False.elim (Set.disjoint_left.mp hd.1 hi hzV)
  have hgV : ∀ z, z.val ∈ V → (g z).val ∈ V := by
    intro z hzV
    rcases z.property with hz | hz
    · rw [hgX z hz]; exact hzV
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      rcases hV i with hs | hd
      · exact hs.1 (hgF i z hi)
      · exact False.elim (Set.disjoint_left.mp hd.2 hi hzV)
  obtain ⟨hpaths,hpathsV⟩ := attachment_composite_paths X V E F f g hfX hgX hfE hgF hF
    (fun i => (hV i).imp And.right And.right)
  apply endComponents_of_pair_maps f f.continuous g g.continuous hfV hgV
  · intro y; exact (hpaths y).joined_subtype
  · intro y
    let k : ((X ∪ ⋃ i, F i) ∩ V : Set (W U)) →
        {w : (X ∪ ⋃ i, F i : Set (W U)) | w.val ∈ V} :=
      fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩
    have hk : Continuous k := (continuous_subtype_val.subtype_mk _).subtype_mk _
    exact ((hpathsV y.val y.property).joined_subtype.map hk)
  · exact h
end Poincare4D.H1.Handle.H1I2
