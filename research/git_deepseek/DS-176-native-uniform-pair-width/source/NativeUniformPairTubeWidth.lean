import NativePairTubeControl

/-!
Actual open thickening of the index-one trajectory families on the original
physical-boundary `CappedCylinder U`. Ports of reference
`EqualIndexPosition.lean:1077–1105,1135–1200`. No reference boundaryless flow
accessor, stage existence certificate, or global all-pairs conclusion is used.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.UniformPairTubeWidth
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


-- Root supplied the already compiled native context only.
-- DeepSeek owns the finite uniform-width mathematical proof below.

/-- The local width predicate `P` of DS176, exactly the per-pair conclusion of
`PairTubeControl.exists_pair_tube` with the two critical-point membership proofs
quantified locally.  It is deliberately not a new geometric certificate. -/
private abbrev PairWidth
    (D : GradientLikeStrip fiveModel g a b crit)
    (F : RelativeGradientFlow D) (ε : ℝ)
    (x : CappedCylinder (U:Set P) × CappedCylinder (U:Set P)) (δ : ℝ) : Prop :=
  ∀ (hq : x.1 ∈ crit) (hq' : x.2 ∈ crit), g x.1 < g x.2 →
    Disjoint
      (F.flow (g x.1+ε-(g x.1+33*ε)) ''
        ((D.chart x.1 hq).χ '' D.rightTube x.1 hq ε δ))
      (F.flow (g x.2-ε-(g x.1+33*ε)) ''
        ((D.chart x.2 hq').χ '' D.leftTube x.2 hq' ε δ)) ∧
    ∀ y ∈ D.leftTube x.2 hq' ε δ,
      ∀ s ∈ Icc 0 (g x.2-ε-(g x.1+33*ε)),
        F.flow s ((D.chart x.2 hq').χ y) ∉ PairTubeControl.halfBalls D

/-- Finite uniformization of a positive small-width condition.  This is the
purely combinatorial induction: the empty set has width `1`, and an insertion
uses the minimum of the old and new positive widths, which is bounded by both. -/
private theorem exists_uniform_width {A : Type} (s : Finset A)
    (Q : A → ℝ → Prop)
    (h : ∀ x ∈ s, ∃ d0, 0 < d0 ∧ ∀ d, 0 < d → d ≤ d0 → Q x d) :
    ∃ d0, 0 < d0 ∧ ∀ d, 0 < d → d ≤ d0 → ∀ x ∈ s, Q x d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨1, one_pos, fun d _ _ x hx => absurd hx (by simp)⟩
  | insert a s ha ih =>
      obtain ⟨d₁, hd₁, h₁⟩ := h a (by simp)
      obtain ⟨d₂, hd₂, h₂⟩ := ih (fun x hx => h x (by simp [hx]))
      refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun d hd hdmin x hx => ?_⟩
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact h₁ d hd (hdmin.trans (min_le_left _ _))
      · exact h₂ d hd (hdmin.trans (min_le_right _ _)) x hx

omit [T2Space P] in
/-- Actual finite uniform common pair-tube width for every ordered selected
pair, capped by the fixed positive `ε`.  The per-pair positive intervals are
supplied by the compiled `exists_pair_tube` producer; no uniform width is
assumed. -/
theorem exists_uniform_pair_tube_width
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    {S : Finset (CappedCylinder (U:Set P))} {ε : ℝ} (hε : 0 < ε)
    (hpair : ∀ x ∈ S ×ˢ S, ∃ d0, 0 < d0 ∧ ∀ d, 0 < d → d ≤ d0 →
      PairWidth D F ε x d) :
    ∃ δ0, 0 < δ0 ∧ δ0 ≤ ε ∧ ∀ x ∈ S ×ˢ S, PairWidth D F ε x δ0 := by
  classical
  obtain ⟨d0, hd0, hd⟩ :=
    exists_uniform_width (S ×ˢ S) (PairWidth D F ε) hpair
  refine ⟨min d0 ε, lt_min hd0 hε, min_le_right _ _, fun x hx => ?_⟩
  exact hd (min d0 ε) (lt_min hd0 hε) (min_le_left _ _) x hx

end Poincare4D.NativeRelativeCriticalSwap.UniformPairTubeWidth
