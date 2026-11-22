import I3UCutChecks

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Every side-to-side path can be represented in the same physical side. -/
def SideRepresentatives (Y : Set (W U)) : Prop :=
  ∀ (s : Side) (p q : SidePart s Y) (γ : Path (intoTail s Y p) (intoTail s Y q)),
    ∃ δ : Path p q, γ.Homotopic (δ.map (intoTail s Y).continuous)

private theorem relative_word_side_representative {Y : Set (W U)} {k : ℕ}
    {A : Fin k → MarkedPath Y}
    (hA : ∀ i, ∃ δ : Path (A i).left (A i).right,
      (A i).path.Homotopic (δ.map (intoTail (A i).side Y).continuous))
    {s : Side} {p q : SidePart s Y} {γ : Path (intoTail s Y p) (intoTail s Y q)}
    (hγ : RelativeWord A s γ) :
    ∃ δ : Path p q, γ.Homotopic (δ.map (intoTail s Y).continuous) := by
  induction hγ with
  | ofSide δ => exact ⟨δ,Path.Homotopic.refl _⟩
  | ofMark i => exact hA i
  | hom _ h iH =>
    obtain ⟨δ,hδ⟩ := iH
    exact ⟨δ,h.symm.trans hδ⟩
  | reverse _ iH =>
    obtain ⟨δ,hδ⟩ := iH
    refine ⟨δ.symm,?_⟩
    rw [← Path.map_symm]
    exact hδ.symm₂
  | concat _ _ ih₁ ih₂ =>
    obtain ⟨δ,hδ⟩ := ih₁
    obtain ⟨η,hη⟩ := ih₂
    refine ⟨δ.trans η,?_⟩
    rw [Path.map_trans]
    exact hδ.hcomp hη

theorem settled_exchange_supplies_side_representatives {Y : Set (W U)} {n : ℕ}
    (h : SettledExchange n Y) : SideRepresentatives Y := by
  obtain ⟨_,A,hA⟩ := h
  have hMark (i : Fin A.count) : ∃ δ : Path (A.mark i).left (A.mark i).right,
      (A.mark i).path.Homotopic (δ.map (intoTail (A.mark i).side Y).continuous) := by
    obtain ⟨δ,hδ⟩ := hA i
    refine ⟨δ,?_⟩
    change (A.mark i).path.Homotopic (δ.map (intoTail (A.mark i).side Y).continuous) at hδ
    exact hδ
  intro s p q γ
  exact relative_word_side_representative hMark (A.spans s p q γ)

end Poincare4D.H1.Handle.I3U
