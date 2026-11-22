import H7SStatementsR2

/-! Verification of the independent review (RevH7SCheck.lean, section Actual).
The conditional obstruction uses the original exchange records. Its geometric
input is an off-side point of the two handle-lower faces. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S

open Section10Skeleton Section10SkeletonR3 Section10H6 ProperCobordism
open OriginalCountableMorseDecomposition Section10RequestBridge

section Actual
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
  {I : WhitneyActionR3 (N.toLegacy X) H M}

theorem firstExchangeOwnership_iff_directed (C₀ : ExchangedChunk I 0) (C₁ : ExchangedChunk I 1) :
    FirstExchangeOwnership C₀ C₁ ↔
      C₀.triad.carrier ∩ C₁.triad.carrier ⊆
        (C₀.triad.upper ∩ C₁.triad.lower) ∪ (C₀.triad.side ∩ C₁.triad.side) := by
  obtain ⟨h₀, h₁⟩ := first_exchange_formulas C₀ C₁
  constructor
  · intro h x ⟨hx₀, hx₁⟩
    by_cases hs : x ∈ C₀.triad.side ∩ C₁.triad.side
    · exact Or.inr hs
    · refine Or.inl (h x (h₀ ▸ hx₀) (h₁ ▸ hx₁) ?_)
      intro hraw; exact hs ⟨C₀.side_eq ▸ hraw.1, C₁.side_eq ▸ hraw.2⟩
  · intro h x hx₀ hx₁ hraw
    have hmem : x ∈ C₀.triad.carrier ∩ C₁.triad.carrier := ⟨h₀.symm ▸ hx₀, h₁.symm ▸ hx₁⟩
    rcases h hmem with hul | hs
    · exact hul
    · exact (hraw ⟨C₀.side_eq ▸ hs.1, C₁.side_eq ▸ hs.2⟩).elim

theorem lower_lower_refutes_ownership_and_faces
    (C₀ : ExchangedChunk I 0) (C₁ : ExchangedChunk I 1)
    {x : W U} (h₀ : x ∈ C₀.triad.lower) (h₁ : x ∈ C₁.triad.lower)
    (hns : x ∉ C₀.triad.side ∩ C₁.triad.side) :
    ¬ FirstExchangeOwnership C₀ C₁ ∧ ¬ FaceIncidence C₀.triad C₁.triad := by
  have hx₀U : x ∉ C₀.triad.upper := Disjoint.notMem_of_mem_left C₀.certificate.ends_disjoint h₀
  have hx₁U : x ∉ C₁.triad.upper := Disjoint.notMem_of_mem_left C₁.certificate.ends_disjoint h₁
  have hxC : x ∈ C₀.triad.carrier ∩ C₁.triad.carrier :=
    ⟨C₀.triad.lower_in h₀, C₁.triad.lower_in h₁⟩
  constructor
  · intro ho
    rcases (firstExchangeOwnership_iff_directed C₀ C₁).mp ho hxC with ⟨hu, _⟩ | hs
    · exact hx₀U hu
    · exact hns hs
  · intro hf
    rcases hf hxC with (⟨hu, _⟩ | ⟨_, hu⟩) | hs
    · exact hx₀U hu
    · exact hx₁U hu
    · exact hns hs

/-- A populated first overlap in the adopted contract is an obstruction to the
old contract on the very same exchanged records. -/
theorem newContract_refutes_old_at_first_overlap (Cc : CertifiedChunks I)
    (h : ExchangedSeamIncidence Cc.system.Z) (x : W U)
    (h₀ : x ∈ (Cc.chunk 0).triad.carrier) (h₁ : x ∈ (Cc.chunk 1).triad.carrier)
    (hns : x ∉ (Cc.chunk 0).triad.side ∩ (Cc.chunk 1).triad.side) :
    ¬ FirstExchangeOwnership (Cc.chunk 0) (Cc.chunk 1) ∧
      ¬ FaceIncidence (Cc.chunk 0).triad (Cc.chunk 1).triad := by
  obtain ⟨_, hl₀, hl₁⟩ := h 0 1 x (by decide) h₀ h₁ hns
  exact lower_lower_refutes_ownership_and_faces (Cc.chunk 0) (Cc.chunk 1) hl₀ hl₁ hns

end Actual

end Poincare4D.H7S
