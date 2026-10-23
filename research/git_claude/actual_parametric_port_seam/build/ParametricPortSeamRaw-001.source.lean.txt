import ParametricPortSeamTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualParametricPortSeamNext
open Set Metric Topology
open GlobalSelfPlumbing (Plane normalRadius)

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : parametricPortSeamTarget) :
  -- 1. parent: the actual glued ray on the parent's original cut, along the explicit attaching map
  (∀ (n : ℕ) (sign : Fin n → Bool) (count : Fin n → ℕ) (W R : Fin n → ℝ)
      (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆
        ActualStageSpineRelativeCollapse.originalOpenCoordinates sign k)
      (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)
      (k : Fin n) (a : FiniteKinkPorts.OuterTorus (count k)),
      a ∈ FiniteCorrectedOuterMark.torusBoundary (count k) →
      ∃ b : ActualGlobalPortRay.Cut sign,
        b.val.val = CoreFramedTubeBridge.explicitAttachMap sign count k a ∧
        ∀ t : unitInterval,
          ActualGlobalPortRay.globalRay sign W R hscope hr hRW (b,t) =
            CoreFramedTubeBridge.explicitAttachMap sign count k (radialMark t a)) ∧
  -- 2. child: the original block ray on the child's positive boundary, along the corrected mark
  (∀ (c : ℕ) (sign : Fin c → Bool) (a : FiniteKinkPorts.OuterTorus c),
      a ∈ FiniteCorrectedOuterMark.torusBoundary c →
      ∃ b : ActualReembeddingContract.PositiveBoundary sign,
        b.val = FiniteCorrectedOuterMark.correctedMark sign a ∧
        ∀ t : unitInterval,
          ActualKinkyBlockMappingCylinder.blockRay sign (b,t) =
            FiniteCorrectedOuterMark.correctedMark sign (radialMark t a)) ∧
  -- 3. child: the actual glued ray on the child's original cut, for EVERY admissible child radii
  (∀ (c : ℕ) (sign : Fin c → Bool) (W R : Fin c → ℝ)
      (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆
        ActualStageSpineRelativeCollapse.originalOpenCoordinates sign k)
      (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)
      (a : FiniteKinkPorts.OuterTorus c),
      a ∈ FiniteCorrectedOuterMark.torusBoundary c →
      ∃ b : ActualGlobalPortRay.Cut sign,
        b.val.val = FiniteCorrectedOuterMark.correctedMark sign a ∧
        ∀ t : unitInterval,
          ActualGlobalPortRay.globalRay sign W R hscope hr hRW (b,t) =
            FiniteCorrectedOuterMark.correctedMark sign (radialMark t a)) := h

end Poincare4D.ActualParametricPortSeamNext

#print axioms Poincare4D.ActualParametricPortSeamNext.exactRaw
