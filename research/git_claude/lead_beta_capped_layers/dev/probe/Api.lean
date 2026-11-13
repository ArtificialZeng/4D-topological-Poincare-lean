import BetaGeneralAdapter
open Set Metric Topology
abbrev E4 := EuclideanSpace ℝ (Fin 4)
#check @Dense.exists_between
#check @Set.Countable.dense_compl
#check @isPreconnected_sphere
#check (inferInstance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1))
#check @finrank_euclideanSpace_fin
#check @rank_euclideanSpace_fin
#check @Homeomorph.image_symm
#check @Homeomorph.preimage_symm
#check @Disjoint.closure_right
#check @OpenPartialHomeomorph.isOpen_inter_preimage
#check @OpenPartialHomeomorph.continuousOn_symm
#check stereographic' 4 (⟨EuclideanSpace.single 0 1, by simp⟩ : Poincare4D.DiagramSphere)
#check @Topology.IsQuotientMap.lift
#check @IsClosedMap.isQuotientMap
#check @IsProperMap.isClosedMap
#check @Continuous.isClosedMap
#check @OnePoint.isOpenEmbedding_coe
#check @Topology.IsEmbedding.subtypeMap
#check @Topology.IsEmbedding.homeomorphImage
#check @Homeomorph.isCompact_preimage
#check @LocallyFinite.preimage_continuous
#check @Poincare4D.BetaLocalization.cappedLayer_of_marking
#check @Poincare4D.BetaSphereBridge.sphereUniform_holds
#check @Module.lt_rank_of_lt_finrank
example : (1:Cardinal) < Module.rank ℝ E4 := by
  rw [rank_euclideanSpace_fin]; norm_num
