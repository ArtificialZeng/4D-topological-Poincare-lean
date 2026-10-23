import GlobalPortNegativeTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualGlobalPortNegativeNext
open Set Metric Topology DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane)
open ActualStageSpineRelativeCollapse (originalOpenCoordinates)
open ActualGlobalPortRay (Cut globalProjection globalRealization)

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : globalPortNegativeTarget) :
  ∀ (n : ℕ) (sign : Fin n → Bool) (W R : Fin n → ℝ)
    (hscope : ∀ k, univ ×ˢ closedBall (0 : Plane) (W k) ⊆ originalOpenCoordinates sign k)
    (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k),
    -- 2. every original edge base has an actual Cut lift, and nothing else is in the expanded edge
    Subtype.val '' expandedEdge sign = ActualReembeddingContract.edge sign ∧
    -- 3. projection-edge
    MapsTo (globalProjection sign W R hscope hr hRW) (expandedEdge sign) (expandedCoreEdge sign) ∧
    -- 4. the WHOLE original negative face is the image of the expanded negative cylinder
    globalRealization sign W R hscope hr hRW '' expandedNegativeCylinder sign W R hscope hr hRW =
      ActualReembeddingContract.negativeFace sign := h

end Poincare4D.ActualGlobalPortNegativeNext

#print axioms Poincare4D.ActualGlobalPortNegativeNext.exactRaw
