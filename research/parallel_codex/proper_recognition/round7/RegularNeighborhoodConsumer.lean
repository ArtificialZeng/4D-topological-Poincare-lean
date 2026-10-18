import CappedFaceCharts

/-! Actual compact regular-neighborhood consumer: no regular-value or chart
witness is an input. Both face-chart witnesses are CONSTRUCTED from the common
Sard level of the existing actual ambient bump function. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RegularProperEnds
open Set Topology ProperCobordism
open scoped Manifold ContDiff ContinuousMap
universe u
variable {P : Type u} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]

/-- Construct the actual compact neighborhood, exact relative frontier and
both adapted ambient smooth face charts. No global frontier atlas or Morse
handle decomposition is asserted by this local-chart formulation. -/
theorem exists_capped_regular_neighborhood_with_face_charts (U : TopologicalSpace.Opens P)
    {K O : Set (CappedCylinder (U : Set P))}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (f : P × ℝ → ℝ) (r : ℝ),
      ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ f ∧
      HasCompactSupport f ∧
      (∀ t : ℝ, ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ (fun x => f (x,t)) ∧
        HasCompactSupport (fun x => f (x,t))) ∧ r ∈ Ioo (0 : ℝ) 1 ∧
      IsCompact {z | r ≤ f (ambientInclusion U z)} ∧
      K ⊆ interior {z | r ≤ f (ambientInclusion U z)} ∧
      {z | r ≤ f (ambientInclusion U z)} ⊆ O ∧
      interior {z | r ≤ f (ambientInclusion U z)} = {z | r < f (ambientInclusion U z)} ∧
      closure {z | r < f (ambientInclusion U z)} = {z | r ≤ f (ambientInclusion U z)} ∧
      frontier {z | r ≤ f (ambientInclusion U z)} = {z | f (ambientInclusion U z) = r} ∧
      (∀ z, f z = r → mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) f z ≠ 0) ∧
      (∀ x, f (x,0) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,0)) x ≠ 0) ∧
      (∀ x, f (x,1) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,1)) x ≠ 0) ∧
      (∀ p : P, f (p,0) = r → ∃ Φ : PartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ)))
      𝓘(ℝ,((ℝ × ℝ) × (Fin (Module.finrank ℝ (Euclidean4 × ℝ) - Module.finrank ℝ (ℝ × ℝ)) → ℝ))) (P × ℝ) ((ℝ × ℝ) × (Fin (Module.finrank ℝ (Euclidean4 × ℝ) - Module.finrank ℝ (ℝ × ℝ)) → ℝ)) ∞,
      (p,0) ∈ Φ.source ∧
      (∀ y ∈ Φ.source, (Φ y).1 = (f y,y.2)) ∧
      (∀ y ∈ Φ.source, y ∈ {y : P × ℝ | y.2 < 1}) ∧
      Φ '' (Φ.source ∩ ambientInclusion U '' frontier {w | r ≤ f (ambientInclusion U w)}) =
        Φ.target ∩ {q | q.1.1 = r ∧ 0 ≤ q.1.2}) ∧
      (∀ p : U, f (p.val,1) = r → ∃ Φ : PartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ)))
      𝓘(ℝ,((ℝ × ℝ) × (Fin (Module.finrank ℝ (Euclidean4 × ℝ) - Module.finrank ℝ (ℝ × ℝ)) → ℝ))) (P × ℝ) ((ℝ × ℝ) × (Fin (Module.finrank ℝ (Euclidean4 × ℝ) - Module.finrank ℝ (ℝ × ℝ)) → ℝ)) ∞,
      (p.val,1) ∈ Φ.source ∧
      (∀ y ∈ Φ.source, (Φ y).1 = (f y,y.2)) ∧
      (∀ y ∈ Φ.source, y ∈ {y : P × ℝ | y.1 ∈ U ∧ 0 < y.2}) ∧
      Φ '' (Φ.source ∩ ambientInclusion U '' frontier {w | r ≤ f (ambientInclusion U w)}) =
        Φ.target ∩ {q | q.1.1 = r ∧ q.1.2 ≤ 1}) := by
  obtain ⟨f,r,hf,hc,_,_,hface,hr,hD,hKi,hDO,_,_,_,ha,h0,h1⟩ :=
    exists_capped_regular_barrier U hK hO hKO
  obtain ⟨hi,hcl,hfr⟩ := capped_regular_frontier_formulas U f hf.continuous r ha h0 h1
  refine ⟨f,r,hf,hc,hface,hr,hD,hKi,hDO,hi,hcl,hfr,ha,h0,h1,?_,?_⟩
  · intro p hp
    exact exists_bottom_frontier_chart U f hf r ha h0 h1 p hp
  · intro p hp
    exact exists_top_frontier_chart U f hf r ha h0 h1 p hp

end Poincare4D.RegularProperEnds
