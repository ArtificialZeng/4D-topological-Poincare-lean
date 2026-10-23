import ClosedNormalSeamTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualClosedNormalSeamNext
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : closedNormalSeamTarget) :
    -- (0) the source is the open base band intersected with the closed normal disk, and is NOT ambient-open
    (IsOpen {p : Ambient | portRadius - GlobalPlumbingSeam.width < ‖p.1‖ ∧
        ‖p.1‖ < portRadius + GlobalPlumbingSeam.width} ∧
      closedSource = {p : Ambient | portRadius - GlobalPlumbingSeam.width < ‖p.1‖ ∧
        ‖p.1‖ < portRadius + GlobalPlumbingSeam.width} ∩ {p | ‖p.2‖ ≤ normalRadius} ∧
      ¬ IsOpen closedSource) ∧
    -- (1) one original kink, both signs and both port sides
    (∀ negative b : Bool,
      Continuous (closedSeamMap negative b) ∧ Injective (closedSeamMap negative b) ∧
      IsOpenEmbedding (closedSeamMap negative b) ∧
      (∀ p : lowPiece,
        closedSeamMap negative b p.1 = localInclusion negative (GlobalPlumbingSeam.tubeMap negative b (lowTube p)) ∧
        KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
            (GlobalPlumbingSeam.tubeMap negative b (lowTube p)) =
          (if b then KinkyPlumbing.signedSwap negative (p.1 : Ambient) else (p.1 : Ambient))) ∧
      (∀ p : highPiece,
        closedSeamMap negative b p.1 = outsideInclusion negative (highOutside b p) ∧
        ((highOutside b p).1 : Plane) = GlobalSelfPlumbing.center b + (p.1 : Ambient).1 ∧
        ((highOutside b p).2 : Plane) = (p.1 : Ambient).2) ∧
      (∀ p : ClosedSource, closedSeamMap negative b p ∈ GlobalPlumbingBoundaryDefs.boundarySet negative ↔
        ‖(p : Ambient).2‖ = normalRadius) ∧
      (∀ p : Torus, ∃ s : ClosedSource, (s : Ambient) = ((p.1 : Plane), (p.2 : Plane)) ∧
        closedSeamMap negative b s = localInclusion negative (localPorts negative (b, p)) ∧
        closedSeamMap negative b s = outsideInclusion negative (outsidePort b p)) ∧
      (∀ s : GlobalPlumbingSeam.Source, ∃ h : (s : Ambient) ∈ closedSource,
        closedSeamMap negative b ⟨s, h⟩ = GlobalPlumbingSeam.seamMap negative b s) ∧
      (∀ s : GlobalPlumbingBoundarySeam.Source, ∃ h : (s : Ambient) ∈ closedSource,
        closedSeamMap negative b ⟨s, h⟩ = GlobalPlumbingBoundarySeam.seamMap negative b s ∧
        closedSeamMap negative b ⟨s, h⟩ =
          (GlobalPlumbingBoundarySeam.boundarySeamMap negative b s : Space negative))) ∧
    -- (2) every actual finite sign and label, through the SAME FiniteKinkGeneratorTubes common quotient
    (∀ (n : ℕ) (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n),
      (∃ L : ClosedSource → FiniteKinkGeneratorTubes.CommonSpace sign, IsOpenEmbedding L ∧
        (∀ p, FiniteKinkGeneratorTubes.oldMap sign (L p) = ⟨a.1, closedSeamMap (sign a.1) a.2 p⟩) ∧
        ∀ p, finiteClosedSeamMap sign a p = FiniteKinkGeneratorTubes.actualMap sign (L p)) ∧
      IsOpenEmbedding (finiteClosedSeamMap sign a) ∧
      (∀ p : lowPiece, finiteClosedSeamMap sign a p.1 =
        FiniteKinkPlumbing.localInclusion sign a.1 (GlobalPlumbingSeam.tubeMap (sign a.1) a.2 (lowTube p))) ∧
      (∀ p : highPiece,
        finiteClosedSeamMap sign a p.1 = FiniteKinkPlumbing.outsideInclusion sign
          (FiniteKinkGeneratorTubes.translatedOutside a.1 (highCorridor a.2 p)) ∧
        ((FiniteKinkGeneratorTubes.translatedOutside a.1 (highCorridor a.2 p)).1 : Plane) =
          FiniteKinkPorts.center a + (p.1 : Ambient).1 ∧
        ((FiniteKinkGeneratorTubes.translatedOutside a.1 (highCorridor a.2 p)).2 : Plane) = (p.1 : Ambient).2) ∧
      (∀ p : ClosedSource, finiteClosedSeamMap sign a p ∈ FiniteKinkBoundary.boundarySet sign ↔
        ‖(p : Ambient).2‖ = normalRadius) ∧
      (∀ p : Torus, ∃ s : ClosedSource, (s : Ambient) = ((p.1 : Plane), (p.2 : Plane)) ∧
        finiteClosedSeamMap sign a s = FiniteKinkPlumbing.localInclusion sign a.1 (localPorts (sign a.1) (a.2, p)) ∧
        finiteClosedSeamMap sign a s = FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outsidePort ⟨a, p⟩))) := h

end Poincare4D.ActualClosedNormalSeamNext

#print axioms Poincare4D.ActualClosedNormalSeamNext.exactRaw
