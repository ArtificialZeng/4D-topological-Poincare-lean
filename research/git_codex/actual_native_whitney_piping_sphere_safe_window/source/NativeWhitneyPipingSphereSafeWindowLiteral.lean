import NativeWhitneyPipingSphereSafeWindowTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyPipingSphereSafeWindow
open WholeWhitneyCollar (upper)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualImmersionSelfPairs (selfPairs)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)

open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualOriginalFiniteMixedPlumbing (mixedCell)

open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualNativeWhitneyPipingWholeArcTube (nativeWholeArcTubeRead)
open ManifoldArcRealization (ArcModel ArcParameters arcSplit)
open CleanArcRealization (axis)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualImmersionSelfPairs (doublePointImages)

/-- The same original physical piping arc and its closed cells avoid the whole original sphere. -/
def nativeWhitneyPipingSphereSafeAmbientWindowLiteralTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D)
    (β : ℂ → X) (O : Set ℂ),
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    (∀ t ∈ Icc (0 : ℝ) 1, D.Δ t ∈ ball (0 : ℂ) R) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : ℂ) R,
      g y = g (D.Δ t) → y = D.Δ t) →
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    let cap := g '' closedBall (0 : ℂ) R
    let hits := {z : ℂ × ℂ | z.1 ∈ interior complexLens ∧
      z.2 ∈ closedBall (0 : ℂ) R ∧ β z.1 = g z.2}
    closure O ⊆ interior complexLens → EqOn β d (closure O)ᶜ →
    ContMDiff IPlane JFour ∞ β →
    (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β z)) →
    (∀ z ∈ frontier complexLens, ∀ w ∈ complexLens, β z = β w → z = w) →
    (selfPairs β complexLens).Finite → hits.Finite →
    (∀ z ∈ complexLens, JFour.IsInteriorPoint (β z)) →
    (∀ z ∈ interior complexLens, ∀ y ∈ closedBall (0 : ℂ) R, β z = g y →
      y ∈ ball (0 : ℂ) R ∧
      (∀ y' ∈ closedBall (0 : ℂ) R, g y' = g y → y' = y) ∧
      (∀ z' ∈ complexLens, β z' = β z → z' = z)) →
    Disjoint (β '' interior complexLens) (range S ∩ cap) →
    let x := fun a : addedSource C.m => lowerTwistFitSource C.δ a.val
    ∀ (s : addedSource C.m → CellBoundary 3)
      (h : ∀ a, S (s a) = d (x a))
      (V : addedSource C.m → Set X)
      (P : ∀ a : addedSource C.m, AddedClosedMixedCell C a.val (s a) (h a) (V a)),
    let Q := ⋃ a, mixedCell (P a).plumbing
    (addedSource C.m).Finite →
    Pairwise (fun a a' => Disjoint (mixedCell (P a).plumbing) (mixedCell (P a').plumbing)) →
    Disjoint Q (d '' frontier complexLens ∪ cap) →
    MapsTo β (closure O) Qᶜ →
    (∀ a, complexLens ∩ β ⁻¹' mixedCell (P a).plumbing =
      closedBall (x a) (P a).plumbing.plumbing.radius) →
    ∀ (p y : ℂ) (t₀ : ℝ), (p,y) ∈ hits →
    t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) →
    {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S}.Finite →
    ∃ γ : ℝ → ℂ, pipingArcAvoidanceRead D β p y t₀ (range x) γ ∧
      ∃ P' : ∀ a : addedSource C.m, AddedClosedMixedCell C a.val (s a) (h a) (V a),
        let trace := (β ∘ γ) '' Icc (0 : ℝ) 1
        let Q' := ⋃ a, mixedCell (P' a).plumbing
        IsCompact trace ∧
        (∀ a, (P' a).sphere_room = (P a).sphere_room ∧
          (P' a).plumbing.plumbing.normalForm = (P a).plumbing.plumbing.normalForm ∧
          (P' a).plumbing.plumbing.radius < (P a).plumbing.plumbing.radius ∧
          (P' a).plumbing.neighborhood ⊆ (P a).plumbing.neighborhood ∩ traceᶜ ∧
          mixedCell (P' a).plumbing ⊆ mixedCell (P a).plumbing ∧
          complexLens ∩ β ⁻¹' mixedCell (P' a).plumbing =
            closedBall (x a) (P' a).plumbing.plumbing.radius ∧
          β '' complexLens ∩ mixedCell (P' a).plumbing =
            d '' complexLens ∩ mixedCell (P' a).plumbing) ∧
        Pairwise (fun a a' => Disjoint (mixedCell (P' a).plumbing) (mixedCell (P' a').plumbing)) ∧
        IsCompact Q' ∧ Q' ⊆ Q ∧ Disjoint Q' trace ∧
        Disjoint trace (range S) ∧
        y ∈ ball (0 : ℂ) R ∧ D.Δ t₀ ∈ ball (0 : ℂ) R ∧ y ≠ D.Δ t₀ ∧
        (∀ z ∈ closedBall (0 : ℂ) R, g z = g y → z = y) ∧
        (∀ z ∈ closedBall (0 : ℂ) R, g z = g (D.Δ t₀) → z = D.Δ t₀) ∧
        let Qsafe := Q' ∪ (g '' sphere (0 : ℂ) R ∪
          doublePointImages g (closedBall (0 : ℂ) R)) ∪ range S
        IsCompact Qsafe ∧ Disjoint Qsafe trace ∧
        ∃ (T : PartialDiffeomorph ArcModel JFour ArcParameters X ∞) (r : ℝ),
          nativeWholeArcTubeRead (β ∘ γ) Qsafe T r ∧
          ∃ A : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) JFour (ℂ × ℂ) X ∞,
            let A₀ := arcSplit.toPartialDiffeomorph.trans T
            (A : (ℂ × ℂ) → X) = A₀ ∧
            (A.symm : X → (ℂ × ℂ)) = A₀.symm ∧
            A.source = A₀.source ∩ A₀ ⁻¹' Qsafeᶜ ∧
            A.target = A₀.target ∩ Qsafeᶜ ∧ A.target ⊆ Qsafeᶜ ∧
            (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ A.source ∧
              A (axis t) = β (γ t) ∧ β (γ t) ∈ A.target ∧
              A.symm (β (γ t)) = axis t) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, (fun u : ℝ => A (axis u)) =ᶠ[𝓝 t] (β ∘ γ))


theorem nativeWhitneyPipingSphereSafeAmbientWindow_contract_iff :
    nativeWhitneyPipingSphereSafeAmbientWindowTarget ↔
      nativeWhitneyPipingSphereSafeAmbientWindowLiteralTarget := Iff.rfl

end Poincare4D.ActualNativeWhitneyPipingSphereSafeWindow

#print axioms Poincare4D.ActualNativeWhitneyPipingSphereSafeWindow.nativeWhitneyPipingSphereSafeAmbientWindow_contract_iff
