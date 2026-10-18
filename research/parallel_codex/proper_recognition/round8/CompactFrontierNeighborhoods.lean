import CappedFrontierManifold
import RegularNeighborhoodConsumer

/-! Consume the constructed regular f,r without changing their neighborhood.
The output packages a genuinely constructed atlas, never an assumed witness. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RegularProperEnds
open Set Function Topology ProperCobordism
open scoped Manifold ContDiff
universe u
variable {P : Type u} [TopologicalSpace P] [ChartedSpace Euclidean4 P]

/-- Conclusions about the actual frontier of D with its existing topology.
This is output data; no consumer below assumes this proposition as input. -/
def CompactFrontierManifold (U : TopologicalSpace.Opens P)
    (D : Set (CappedCylinder (U : Set P))) : Prop :=
  ∃ c : ChartedSpace (EuclideanHalfSpace 4) ↥(frontier D),
    letI := c
    CompactSpace ↥(frontier D) ∧ IsManifold (𝓡∂ 4) ∞ ↥(frontier D) ∧
    (𝓡∂ 4).boundary ↥(frontier D) =
      {x | (ambientInclusion U x.val).2=0} ∪ {x | (ambientInclusion U x.val).2=1} ∧
    ContMDiff (𝓡∂ 4) ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) ∞
      (fun x : ↥(frontier D) => ambientInclusion U x.val) ∧
    (∀ x : ↥(frontier D), Injective (mfderiv (𝓡∂ 4)
      ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ)))
      (fun x : ↥(frontier D) => ambientInclusion U x.val) x)) ∧
    IsClosedEmbedding (fun x : ↥(frontier D) => ambientInclusion U x.val) ∧
    IsProperMap (fun x : ↥(frontier D) => ambientInclusion U x.val)

variable [T2Space P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]

/-- Complete global manifold and inclusion conclusions for any actual compact
regular superlevel with the three derivative conditions. -/
theorem compactFrontierManifold_of_regular
    (U : TopologicalSpace.Opens P) (f : P × ℝ → ℝ)
    (hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ f) (r : ℝ)
    (ha : ∀ z, f z = r → mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) f z ≠ 0)
    (h0 : ∀ x, f (x,0) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,0)) x ≠ 0)
    (h1 : ∀ x, f (x,1) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,1)) x ≠ 0)
    (hD : IsCompact {w | r ≤ f (ambientInclusion U w)}) :
    CompactFrontierManifold U {w | r ≤ f (ambientInclusion U w)} := by
  obtain ⟨hc,he,hp⟩ := cappedFrontier_compact_closedEmbedding U f r hD
  refine ⟨cappedFrontierChartedSpace U f hf r ha h0 h1,hc,
    cappedFrontier_isManifold U f hf r ha h0 h1,?_,
    cappedFrontier_contMDiff_inclusion U f hf r ha h0 h1,
    cappedFrontier_mfderiv_injective U f hf r ha h0 h1,he,hp⟩
  ext x
  exact cappedFrontier_isBoundaryPoint_iff U f hf r ha h0 h1 x

/-- Arbitrary compact K in open O on the SAME W receives an actual compact
regular neighborhood whose literal frontier is a smooth compact four-manifold
with the exact genuine boundary and smooth closed immersion. All regular
values, derivatives and the atlas are constructed conclusions. -/
theorem exists_capped_compact_frontier_neighborhood (U : TopologicalSpace.Opens P)
    {K O : Set (CappedCylinder (U : Set P))}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (f : P × ℝ → ℝ) (r : ℝ),
      ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ f ∧
      HasCompactSupport f ∧
      (∀ t : ℝ, ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ (fun x => f (x,t)) ∧
        HasCompactSupport (fun x => f (x,t))) ∧ r ∈ Ioo (0 : ℝ) 1 ∧
      IsCompact {w | r ≤ f (ambientInclusion U w)} ∧
      K ⊆ interior {w | r ≤ f (ambientInclusion U w)} ∧
      {w | r ≤ f (ambientInclusion U w)} ⊆ O ∧
      interior {w | r ≤ f (ambientInclusion U w)} = {w | r < f (ambientInclusion U w)} ∧
      closure {w | r < f (ambientInclusion U w)} = {w | r ≤ f (ambientInclusion U w)} ∧
      frontier {w | r ≤ f (ambientInclusion U w)} = {w | f (ambientInclusion U w) = r} ∧
      (∀ z, f z = r → mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) f z ≠ 0) ∧
      (∀ x, f (x,0) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,0)) x ≠ 0) ∧
      (∀ x, f (x,1) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,1)) x ≠ 0) ∧
      CompactFrontierManifold U {w | r ≤ f (ambientInclusion U w)} := by
  obtain ⟨f,r,hf,hc,hface,hr,hD,hKi,hDO,hi,hcl,hfr,ha,h0,h1,_,_⟩ :=
    exists_capped_regular_neighborhood_with_face_charts U hK hO hKO
  exact ⟨f,r,hf,hc,hface,hr,hD,hKi,hDO,hi,hcl,hfr,ha,h0,h1,
    compactFrontierManifold_of_regular U f hf r ha h0 h1 hD⟩

end Poincare4D.RegularProperEnds
