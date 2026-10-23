import PositiveSeamReconstructionTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPositiveSeamReconstructionNext
open Set Metric Topology
open GlobalSelfPlumbing (Plane normalRadius)
open ActualParametricPortSeamNext (radialMark)

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : positiveSeamReconstructionTarget) :
  -- 1. parent: a positive-time glued ray hitting the explicit attaching solid torus comes from its rim
  (∀ (n : ℕ) (sign : Fin n → Bool) (count : Fin n → ℕ) (W R : Fin n → ℝ)
      (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆
        ActualStageSpineRelativeCollapse.originalOpenCoordinates sign k)
      (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)
      (k : Fin n) (b : ActualGlobalPortRay.Cut sign) (t : unitInterval) (a : FiniteKinkPorts.OuterTorus (count k)),
      t ≠ 0 →
      ActualGlobalPortRay.globalRay sign W R hscope hr hRW (b,t) =
        CoreFramedTubeBridge.explicitAttachMap sign count k a →
      ∃ c : FiniteKinkPorts.OuterTorus (count k),
        c ∈ FiniteCorrectedOuterMark.torusBoundary (count k) ∧
        b.val.val = CoreFramedTubeBridge.explicitAttachMap sign count k c ∧
        a = radialMark t c) ∧
  -- 2. child: a positive-time original block ray hitting the corrected solid torus comes from its rim
  (∀ (c : ℕ) (sign : Fin c → Bool) (b : ActualReembeddingContract.PositiveBoundary sign) (t : unitInterval)
      (a : FiniteKinkPorts.OuterTorus c),
      t ≠ 0 →
      ActualKinkyBlockMappingCylinder.blockRay sign (b,t) = FiniteCorrectedOuterMark.correctedMark sign a →
      ∃ u : FiniteKinkPorts.OuterTorus c,
        u ∈ FiniteCorrectedOuterMark.torusBoundary c ∧
        b.val = FiniteCorrectedOuterMark.correctedMark sign u ∧
        a = radialMark t u) ∧
  -- 3. child: the same for the actual glued ray, EVERY admissible child radii
  (∀ (c : ℕ) (sign : Fin c → Bool) (W R : Fin c → ℝ)
      (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆
        ActualStageSpineRelativeCollapse.originalOpenCoordinates sign k)
      (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)
      (b : ActualGlobalPortRay.Cut sign) (t : unitInterval) (a : FiniteKinkPorts.OuterTorus c),
      t ≠ 0 →
      ActualGlobalPortRay.globalRay sign W R hscope hr hRW (b,t) = FiniteCorrectedOuterMark.correctedMark sign a →
      ∃ u : FiniteKinkPorts.OuterTorus c,
        u ∈ FiniteCorrectedOuterMark.torusBoundary c ∧
        b.val.val = FiniteCorrectedOuterMark.correctedMark sign u ∧
        a = radialMark t u) ∧
  -- 4. radial clock uniqueness at positive times on the rim
  (∀ (c : ℕ) (u v : FiniteKinkPorts.OuterTorus c) (s t : unitInterval),
      u ∈ FiniteCorrectedOuterMark.torusBoundary c → v ∈ FiniteCorrectedOuterMark.torusBoundary c →
      s ≠ 0 → t ≠ 0 →
      radialMark s u = radialMark t v → s = t ∧ u = v) := h

end Poincare4D.ActualPositiveSeamReconstructionNext

#print axioms Poincare4D.ActualPositiveSeamReconstructionNext.exactRaw
