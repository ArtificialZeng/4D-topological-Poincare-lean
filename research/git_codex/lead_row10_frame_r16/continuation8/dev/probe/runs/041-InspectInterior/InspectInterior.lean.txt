import R10FSmoothPushR45
import DifferentialGeometry.Topology.Embedding.SliceChart
import DifferentialGeometry.Topology.Manifold.InteriorAtlas

#check @DifferentialGeometry.Manifold.interiorIsManifold
#check @BoundarylessManifold
#check @Metric.lebesgue_number_lemma_of_metric
#check @IsCompact.exists_thickening_subset_open

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Type} [TopologicalSpace W] [ChartedSpace E W] [IsManifold 𝓘(ℝ, E) ∞ W]
    {γ : ℝ → W} (hγ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ) (t : ℝ) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
      (e : OpenPartialHomeomorph W (ℝ × V)),
      γ t ∈ e.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × V) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) ∞ e.symm e.target ∧
      e '' (e.source ∩ Set.range γ) = e.target ∩ Set.univ ×ˢ {(0 : V)} := by
  obtain ⟨e, ht, hto, hinv, hslice⟩ := hγ.exists_contMDiffOn_slice_chart t
  refine ⟨_, inferInstance, inferInstance, inferInstance, e, ht, hto, hinv, ?_⟩
  simpa using hslice
