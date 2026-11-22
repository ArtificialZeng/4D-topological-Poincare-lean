import H2KMarkSlabBaseGerms

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- In the fixed boundary collar, the literal slab wall and both rims
use one spatial inequality and the closed short depth interval. -/
theorem joint_slab_wall_product_read (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    (h0 : j = .yAway → i = 0 → (designedFit O i).bottomExtra = none)
    {p : P ⊕ U} (hp : p ∈ frontier (baseFor O i j)) (a : WidthTwo) :
    ∃ f : P ⊕ U → ℝ, f p = 0 ∧ mvfderiv 𝓘(ℝ,Euclidean4) f p ≠ 0 ∧
      (∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) ∞ f q) ∧
      ∀ᶠ z in 𝓝 (p,a), (boundaryCollar U).map z ∈ (slabTriad O i j).carrier ↔
        0 ≤ f z.1 ∧ z.2 ≤ shortDepth O i := by
  obtain ⟨f,hf,hdf,hsm,hread⟩ := joint_slab_base_regular_germ O i j h0 hp
  refine ⟨f,hf,hdf,hsm,?_⟩
  have H : Tendsto (Prod.fst : (P ⊕ U) × WidthTwo → P ⊕ U) (𝓝 (p,a)) (𝓝 p) :=
    continuous_fst.continuousAt
  let K := boundaryCollar U
  filter_upwards [H.eventually hread] with z hz
  have ha : collarZero ≤ z.2 := z.2.property.1
  change K.map z ∈ K.map '' (baseFor O i j ×ˢ Icc collarZero (shortDepth O i)) ↔
    0 ≤ f z.1 ∧ z.2 ≤ shortDepth O i
  constructor
  · rintro ⟨q,hq,h⟩
    have he := K.embedding.injective h
    rw [he] at hq
    exact ⟨hz.1 hq.1,hq.2.2⟩
  · exact fun h => ⟨z,⟨hz.2 h.1,ha,h.2⟩,rfl⟩

end Poincare4D.H2K
