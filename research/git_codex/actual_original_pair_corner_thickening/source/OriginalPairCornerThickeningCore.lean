import OriginalPairCornerThickeningLiteral
import NativeWhitneySquareThickeningCore

noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology

namespace Poincare4D.ActualOriginalPairCornerThickening
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualOriginalSignedPairSquares
open ActualNativeWhitneySquareThickening (nativeWhitneySquareThickeningTarget_holds)

variable {X ι : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem thicken_original_native_corner [T2Space X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i : ι)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ)
    (hSquare : originalNativeCornerSquareAtProperty S g R E i Γ Δ) :
    originalNativeThickenedCornerAtProperty S g R E i Γ Δ := by
  obtain ⟨c₀,c,r,hPoint,hZero,hSub,hTargetSub,hChart,hInv,hr,hTarget,hAxisD,hAxisS,hSheet,
    ε,hε,hα0,hβ0,hα,hβ,hInjα,hInjβ,hVel,hArc,hSm,hInj,hEdges,hRead⟩ := hSquare
  refine ⟨c₀,c,r,hPoint,hZero,hSub,hTargetSub,hChart,hInv,hr,hTarget,hAxisD,hAxisS,hSheet,
    ε,hε,hα0,hβ0,hα,hβ,hInjα,hInjβ,hVel,hArc,hSm,hInj,hEdges,hRead,?_⟩
  exact nativeWhitneySquareThickeningTarget_holds X c
    (fun s => (c (S (Γ s))).2) (fun t => (c (g (Δ t))).1) ε hε hα hβ hVel
    (fun z hz => ⟨(hRead z hz).1,(hRead z hz).2.1⟩)

theorem originalPairCornerThickeningTarget_holds : originalPairCornerThickeningTarget := by
  intro X ι _ _ _ _ S g R E i j hPair
  obtain ⟨Γ,Δ,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinj,hΓsm,hΔsm,hΓreg,hΔreg,hAvoid,
    hInjA,hInjB,hCross,hA,hB,hvA,hvB,e,he,hFirst,hSecond,hRange,hLeft,hRight,
    hLeftSm,hRightSm,hLeftReg,hRightReg,hNull,h0,h1,hLI0,hLI1,hLower,hUpper⟩ := hPair
  exact ⟨Γ,Δ,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinj,hΓsm,hΔsm,hΓreg,hΔreg,hAvoid,
    hInjA,hInjB,hCross,hA,hB,hvA,hvB,e,he,hFirst,hSecond,hRange,hLeft,hRight,
    hLeftSm,hRightSm,hLeftReg,hRightReg,hNull,h0,h1,hLI0,hLI1,
    thicken_original_native_corner S g R E i Γ Δ hLower,
    thicken_original_native_corner S g R E j (fun t => Γ (1-t)) (fun t => Δ (1-t)) hUpper⟩

end Poincare4D.ActualOriginalPairCornerThickening
#print axioms Poincare4D.ActualOriginalPairCornerThickening.thicken_original_native_corner
#print axioms Poincare4D.ActualOriginalPairCornerThickening.originalPairCornerThickeningTarget_holds
