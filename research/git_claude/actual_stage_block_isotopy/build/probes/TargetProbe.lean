import StageRetainedBoundaryTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageBlockIsotopyNext
open Set Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary

/-- **UNPROVED specification (CL-ACTUAL-STAGE-BLOCK-ISOTOPY).** A given compactly supported isotopy of one ORIGINAL
signed block, fixing its whole physical boundary, extends to an ambient isotopy of the SAME finite `Stage T N`:
- it is the given isotopy on that block;
- every other original block is fixed pointwise;
- it has the same compact support;
- the retained Stage boundary is fixed.

Seam compatibility is NOT an input. NOT claimed: changed `C_j`, Casson moves, framing, 4.3, DET. -/
def stageBlockIsotopyTarget : Prop :=
  ∀ (T : LevelTree) (N d : ℕ) (hd : d ≤ N) (v : Vertex T d)
    (G : ℝ → FiniteKinkPlumbing.Space (T.sign d v) ≃ₜ FiniteKinkPlumbing.Space (T.sign d v))
    (K : Set (FiniteKinkPlumbing.Space (T.sign d v))),
    -- the given ORIGINAL block isotopy: joint forward/inverse continuity, start, stationarity
    Continuous (fun p : ℝ × FiniteKinkPlumbing.Space (T.sign d v) => G p.1 p.2) →
    Continuous (fun p : ℝ × FiniteKinkPlumbing.Space (T.sign d v) => (G p.1).symm p.2) →
    G 0 = Homeomorph.refl (FiniteKinkPlumbing.Space (T.sign d v)) →
    (∀ t : ℝ, 1 ≤ t → G t = G 1) →
    -- the ENTIRE physical block boundary is fixed pointwise at all times
    (∀ (t : ℝ) (p : FiniteKinkPlumbing.Space (T.sign d v)),
      p ∈ FiniteKinkBoundary.boundarySet (T.sign d v) → G t p = p) →
    -- explicit compact support, forward and inverse
    IsCompact K →
    (∀ (t : ℝ) (p : FiniteKinkPlumbing.Space (T.sign d v)), p ∉ K → G t p = p ∧ (G t).symm p = p) →
    ∃ H : ℝ → Stage T N ≃ₜ Stage T N,
      -- (1) joint forward/inverse continuity, start, stationarity
      Continuous (fun p : ℝ × Stage T N => H p.1 p.2) ∧
      Continuous (fun p : ℝ × Stage T N => (H p.1).symm p.2) ∧
      H 0 = Homeomorph.refl (Stage T N) ∧
      (∀ t : ℝ, 1 ≤ t → H t = H 1) ∧
      -- (2) on the selected original block, H IS the given G (forward and inverse)
      (∀ (t : ℝ) (p : FiniteKinkPlumbing.Space (T.sign d v)),
        H t (stageBlock T N d hd v p) = stageBlock T N d hd v (G t p) ∧
        (H t).symm (stageBlock T N d hd v p) = stageBlock T N d hd v ((G t).symm p)) ∧
      -- (3) EVERY other original block is fixed pointwise, whole seams and all normal parameters included
      (∀ (e : ℕ) (he : e ≤ N) (w : Vertex T e),
        (⟨e,w⟩ : InfiniteCorrected.Index T) ≠ ⟨d,v⟩ →
        ∀ (t : ℝ) (q : FiniteKinkPlumbing.Space (T.sign e w)),
          H t (stageBlock T N e he w q) = stageBlock T N e he w q ∧
          (H t).symm (stageBlock T N e he w q) = stageBlock T N e he w q) ∧
      -- (4) the SAME compact support: the image of K, compact, outside which H and its inverse are the identity
      IsCompact (stageBlock T N d hd v '' K) ∧
      (∀ (t : ℝ) (x : Stage T N), x ∉ stageBlock T N d hd v '' K → H t x = x ∧ (H t).symm x = x) ∧
      (∀ t : ℝ, closure {x | H t x ≠ x} ⊆ stageBlock T N d hd v '' K) ∧
      (∀ t : ℝ, closure {x | (H t).symm x ≠ x} ⊆ stageBlock T N d hd v '' K) ∧
      -- (5) the whole original retained Stage boundary is fixed pointwise, forward and inverse
      (∀ (t : ℝ) (x : Stage T N), x ∈ retainedStageBoundary T N → H t x = x ∧ (H t).symm x = x)

end Poincare4D.ActualStageBlockIsotopyNext

#print axioms Poincare4D.ActualStageBlockIsotopyNext.stageBlockIsotopyTarget
