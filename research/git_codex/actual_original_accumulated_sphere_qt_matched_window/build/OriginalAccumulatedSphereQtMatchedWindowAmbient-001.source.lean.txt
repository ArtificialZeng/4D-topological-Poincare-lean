import OriginalAccumulatedSphereQtMatchedWindowTarget
import OriginalQtCapFingerCurrentMatchedWindowAmbientAux
import AccumulatedSphereSafeArcTarget
import AccumulatedSuppliedMatchTarget
import OriginalRelativeLensGeometryTarget
import NativeWhitneyPipingWholeArcTubeTarget

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (SphereModel)
open CleanArcRealization (axis)
open ActualImmersionSelfPairs (selfPairs tangentTransport)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualNativeWhitneyPipingWholeArcTube (nativeWholeArcTubeRead)
open ManifoldArcRealization (ArcModel ArcParameters arcSplit)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open ActualCollarImmersionBridge (planeCoordinates)
open WholeWhitneyCollar (upper)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)

open ActualOriginalQtCapFingerCurrentMatchedWindow (ambient_window_of_fresh_piping_arc)

/-- Build the actual ambient tube around the same B1 arc, outside the entire cumulative obstacle. -/
theorem cumulative_protected_ambient_on_same_arc
    (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g f : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (βcur : ℂ → X) (Pacc : Set ℂ) (Qt : Set X)
    (p y : ℂ) (t₀ : ℝ) (Fs : Set ℂ) (γ : ℝ → ℂ)
    (hg : Continuous g) (hf : Continuous f) (hS : Continuous S) (hP : IsCompact Pacc)
    (hArc : pipingArcAvoidanceRead D βcur p y t₀ Fs γ)
    (hInterior : ∀ z ∈ complexLens, JFour.IsInteriorPoint (βcur z))
    (hTrace : (βcur ∘ γ) '' Icc (0 : ℝ) 1 ⊆ (g '' Pacc ∪ f '' Pacc)ᶜ)
    (hSphere : Disjoint ((βcur ∘ γ) '' Icc (0 : ℝ) 1) (range S)) :
    let Γ := βcur ∘ γ
    let Bacc := g '' Pacc ∪ f '' Pacc
    let Wacc := Baccᶜ
    let Qstar := Bacc ∪ range S
    let Qsafe := Qstar ∪ Qt
    let Wsafe := Wacc ∩ (range S)ᶜ ∩ Qtᶜ
    IsCompact Qstar ∧ Qstarᶜ = Wacc ∩ (range S)ᶜ ∧ Qsafeᶜ = Wsafe ∧
    Disjoint Qstar (Γ '' Icc (0 : ℝ) 1) ∧
    ∃ (Tarc : PartialDiffeomorph ArcModel JFour ArcParameters X ∞) (rArc : ℝ),
      nativeWholeArcTubeRead Γ Qstar Tarc rArc ∧
      ∃ As : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞,
        let Araw := arcSplit.toPartialDiffeomorph.trans Tarc
        (As : (ℂ × ℂ) → X) = Araw ∧ (As.symm : X → (ℂ × ℂ)) = Araw.symm ∧
        As.source = Araw.source ∩ Araw ⁻¹' Qstarᶜ ∧ As.target = Araw.target ∩ Qstarᶜ ∧
        As.target ⊆ Qstarᶜ ∧ As.target ⊆ Wacc ∩ (range S)ᶜ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ As.source ∧ As (axis t) = Γ t ∧
          Γ t ∈ As.target ∧ As.symm (Γ t) = axis t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (fun s : ℝ => As (axis s)) =ᶠ[𝓝 t] Γ) := by
  intro Γ Bacc Wacc Qstar Qsafe Wsafe
  have hQ : IsCompact Qstar := ((hP.image hg).union (hP.image hf)).union (isCompact_range hS)
  have hQC : Qstarᶜ = Wacc ∩ (range S)ᶜ := by
    exact compl_union Bacc (range S)
  have hSafe : Qsafeᶜ = Wsafe := by
    rw [show Qsafe = Qstar ∪ Qt from rfl, compl_union, hQC]
  have hDisj : Disjoint Qstar (Γ '' Icc (0 : ℝ) 1) := by
    refine disjoint_left.mpr ?_
    intro q hq hqTrace
    rcases hq with hq | hq
    · exact hTrace hqTrace hq
    · exact disjoint_left.mp hSphere hqTrace hq
  obtain ⟨Tarc,rArc,hTube,As,hF,hI,hAS,hAT,hAQ,hAxis,hGerm⟩ :=
    ambient_window_of_fresh_piping_arc X ι S g R E i j D βcur p y t₀ Fs γ
      hArc hInterior Qstar hQ hDisj
  refine ⟨hQ,hQC,hSafe,hDisj,Tarc,rArc,hTube,As,hF,hI,hAS,hAT,hAQ,?_,hAxis,hGerm⟩
  simpa only [hQC] using hAQ

end Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow

#print axioms Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.cumulative_protected_ambient_on_same_arc
