import ReferenceCaps
open Topology
open scoped Manifold ContDiff
#check @PartialDiffeomorph.toOpenPartialHomeomorph
#check @OpenPartialHomeomorph.isOpenEmbedding_restrict
#check @Topology.IsOpenEmbedding.of_comp_iff
#check @PartialDiffeomorph.open_target
#check @PartialDiffeomorph.coe_toOpenPartialHomeomorph_symm
#check @PartialDiffeomorph.symm_toOpenPartialHomeomorph
#check @LinearMap.equivOfDetNeZero
#check @LinearEquiv.toContinuousLinearEquiv
#check @Homeomorph.smulOfNeZero
#check @IsOpen.isOpenEmbedding_subtypeVal
#check @Topology.IsOpenEmbedding.prodMap
#check @Homeomorph.isOpenEmbedding
#check @OpenPartialHomeomorph.symm_source
example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ξ : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞) (x : E) :
  ξ.symm x = ξ.toOpenPartialHomeomorph.symm x := rfl
