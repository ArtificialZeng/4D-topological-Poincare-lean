import H1I2GraphReduction
import H1I2NetComparison
import H1I2NetCoreFacts
import H1I2NetComposite
import H1I2NetInvariantMaps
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

/-- The frozen graph replacement leaf, with every topological supplier discharged. -/
theorem graphReplacementLeaf_holds : GraphReplacementLeaf U := by
  classical
  letI : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,by simp⟩)
  intro n X N hX j A S hd hreal hgraph
  let E : Fin j → Set (W U) := fun i => range (A i).path
  let F : Fin j → Set (W U) := fun i => (S i).disk
  let p : Fin j → W U := fun i => (A i).source
  let q : Fin j → W U := fun i => (A i).target
  have hEc : ∀ i, IsCompact (E i) := fun i => request_range_compact (A i)
  have hFc : ∀ i, IsCompact (F i) := fun i => realized_disk_compact (S i)
  have hEp : ∀ i, IsPathConnected (E i) := fun i =>
    isPathConnected_range (A i).path.continuous
  have hFp : ∀ i, IsPathConnected (F i) := fun i =>
    realized_disk_pathConnected (A i) (S i) (hreal i)
  have hdE : Pairwise (fun i k => Disjoint (E i) (E k)) := by
    intro i k hne
    exact (hd hne).mono (A i).in_support (A k).in_support
  have hdF : Pairwise (fun i k => Disjoint (F i) (F k)) := by
    intro i k hne
    exact (hd hne).mono (hreal i).2.2.1 (hreal k).2.2.1
  have hpq : ∀ i, p i ≠ q i := fun i => (A i).distinct
  have hEi : ∀ i, E i ∩ X = {p i,q i} :=
    fun i => request_inter_eq_endpoints hX (A i)
  have hFi : ∀ i, F i ∩ X = {p i,q i} :=
    fun i => realized_disk_inter (A i) (S i) (hreal i)
  have hpE : ∀ i, p i ∈ E i := fun i => ⟨0,(A i).path.source⟩
  have hqE : ∀ i, q i ∈ E i := fun i => ⟨1,(A i).path.target⟩
  have hpF : ∀ i, p i ∈ F i := by
    intro i
    exact ((Set.ext_iff.mp (hFi i) (p i)).mpr (by simp)).1
  have hqF : ∀ i, q i ∈ F i := by
    intro i
    exact ((Set.ext_iff.mp (hFi i) (q i)).mpr (by simp)).1
  obtain ⟨f,hfX,hfE⟩ := comparison_of_attachments X hX E F hEc hdE p q hpq
    hpE hqE hpF hqF hEi hFp
  obtain ⟨g,hgX,hgF⟩ := comparison_of_attachments X hX F E hFc hdF p q hpq
    hpF hqF hpE hqE hFi hEp
  have huniform (s : Side) (i : Fin j) :
      (E i ⊆ sideSet U s ∧ F i ⊆ sideSet U s) ∨
      (Disjoint (E i) (sideSet U s) ∧ Disjoint (F i) (sideSet U s)) := by
    have he : E i ⊆ arcStratum U (A i).placement := (A i).in_stratum
    have hf : F i ⊆ arcStratum U (A i).placement :=
      realized_disk_in_stratum (A i) (S i) (hreal i)
    rcases arcStratum_uniform (U := U) (A i).placement (A i).not_mixed s with hs | hs
    · exact Or.inl ⟨he.trans hs,hf.trans hs⟩
    · exact Or.inr ⟨hs.mono he Subset.rfl,hs.mono hf Subset.rfl⟩
  have hpaths := (attachment_composite_paths X univ E F f g hfX hgX hfE hgF hFp
    (fun _ => Or.inl (subset_univ _))).1
  have hInv : InvUpTo 2 n (X ∪ ⋃ i, E i) := hgraph
  rw [invUpTo_two_iff] at hInv ⊢
  refine ⟨inv1_attachment_map X hX E F hEc f hfX
    (fun y => ⟨g y,(hpaths y).joined_subtype⟩) hInv.1, ?_⟩
  exact ⟨endComponents_attachment_maps X (sideSet U .bottom) E F f g hfX hgX hfE hgF
      hFp (huniform .bottom) hInv.2.1,
    endComponents_attachment_maps X (sideSet U .top) E F f g hfX hgX hfE hgF
      hFp (huniform .top) hInv.2.2⟩

/-- Full frozen transfer leaf, now unconditional. -/
theorem componentTransferLeaf_holds_unconditional : ComponentTransferLeaf U :=
  componentTransferLeaf_of_graphReplacement graphReplacementLeaf_holds

/-- Remaining I2 inputs: the independently assigned arc leaf and finite routing. -/
theorem i2GeometryW_of_arc_network (R : OriginalRealization U)
    (hArc : ArcSiteLeaf U) (hNetwork : NetworkLeaf R) : i2GeometryW R :=
  i2GeometryW_of_arc_network_graph R hArc hNetwork graphReplacementLeaf_holds
end Poincare4D.H1.Handle.H1I2
