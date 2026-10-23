import ExteriorPortRaysTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualExteriorPortRaysNext
open Set Metric Topology DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane)
open ActualStageSpineRelativeCollapse (widePositiveChart originalOpenCoordinates)
open ActualKinkyBlockMappingCylinder (blockRay)
open ActualOriginalPortRay (PositiveCoordinates NormalDirection positivePortRay normalPoint)
open PortPositiveRetimingNext (PosTime)
open PortPositiveRetimingProof (toUnit)
open ActualMultiportAnnularNext (exterior)

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : exteriorPortRaysTarget) :
  ∀ (n : ℕ) (sign : Fin n → Bool) (W R : Fin n → ℝ)
    (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)
    (hscope : ∀ k, univ ×ˢ closedBall (0 : Plane) (W k) ⊆ originalOpenCoordinates sign k),
    -- 1. exterior positive old rays avoid ALL original port spines
    (∀ b : ActualReembeddingContract.PositiveBoundary sign, b ∈ exterior sign W R hscope →
      ∀ t : PosTime, blockRay sign (b,toUnit t) ∉ ActualMultiportCoreNDR.allPortSpine sign) ∧
    -- 2. full positive coverage off the port spines
    (∀ x : ActualReembeddingContract.Block sign, x ∉ ActualMultiportCoreNDR.allPortSpine sign →
      (∃ b ∈ exterior sign W R hscope, ∃ t : PosTime, blockRay sign (b,toUnit t) = x) ∨
      (∃ (k : Fin n) (p : PositiveCoordinates),
        positivePortRay sign k (W k) (R k) (hscope k)
          ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) (hr k) p = x)) ∧
    -- 3. exact pointwise exterior/local collision
    (∀ b : ActualReembeddingContract.PositiveBoundary sign, b ∈ exterior sign W R hscope →
      ∀ (s : PosTime) (k : Fin n) (z : loopCircle) (θ : NormalDirection) (u : unitInterval) (t : PosTime),
        blockRay sign (b,toUnit s) =
            positivePortRay sign k (W k) (R k) (hscope k)
              ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) (hr k) (z,(θ,(u,t))) →
          u = 1 ∧ s = t ∧
            b = widePositiveChart sign k (W k) (hscope k)
              (z,normalPoint (W k) (R k) ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) θ 1)) ∧
    -- 4. the original negative edge lies in the exterior
    (∀ b : ActualReembeddingContract.PositiveBoundary sign,
      b.val ∈ ActualReembeddingContract.negativeFace sign → b ∈ exterior sign W R hscope) := h

end Poincare4D.ActualExteriorPortRaysNext

#print axioms Poincare4D.ActualExteriorPortRaysNext.exactRaw
