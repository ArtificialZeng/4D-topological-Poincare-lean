import NativeWhitneyCapFingerSignedDoublesCore
import NativeWhitneyCapFingerSignedDoublesLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualImmersionSelfPairs (tangentTransport selfPairs doublePointImages NativeSelfTransverse)
open ActualNativeChartMixedCoefficient (nativeChartPlaneCoefficient complexSheetMatrix)
open ActualFiniteTripleExclusion (selfTriples)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open CleanArcRealization (axis)
open CoreReembedding

/-- The fully expanded native chart sign and whole-cap transverse consumer. -/
theorem exact_raw_cap_finger_signed_doubles :
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D) (β : ℂ → X) (O : Set ℂ),
    let K := closedBall (0 : ℂ) R
    closure O ⊆ interior complexLens →
    EqOn β (lowerTwistActualDisk D.β C.Ψ C.δ C.m) (closure O)ᶜ →
    ContMDiff IPlane JFour ∞ β → ContMDiff IPlane JFour ∞ g →
    (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β z)) →
    (∀ x ∈ K, Injective (mfderiv IPlane JFour g x)) →
    (∀ x ∈ K, JFour.IsInteriorPoint (g x)) →
    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = g q.2}.Finite →
    ∀ (p y : ℂ) (t₀ : ℝ) (Favoid : Set ℂ) (γ : ℝ → ℂ),
    p ∈ interior complexLens → y ∈ ball (0 : ℂ) R →
    D.Δ t₀ ∈ ball (0 : ℂ) R → y ≠ D.Δ t₀ →
    t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) →
    pipingArcAvoidanceRead D β p y t₀ Favoid γ →
    (∀ z ∈ K, g z = g y → z = y) →
    (∀ z ∈ K, g z = g (D.Δ t₀) → z = D.Δ t₀) →
    (∀ h : g y = β p, IsCompl (mfderiv IPlane JFour β p).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) →
    ∀ (Q : Set X) (A : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞),
    range S ⊆ Q → A.target ⊆ Qᶜ →
    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ A.source ∧ A (axis t) = β (γ t)) →
    ∃ (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
      (B : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞)
      (Rsrc r : ℝ) (hr : 0 < r) (Pmove : Set ℂ) (H : ℝ → ℂ → X),
      (0 : ℂ) ∈ a.target ∧ (0 : ℂ) ∈ b.target ∧
      a.symm 0 = y ∧ b.symm 0 = D.Δ t₀ ∧
      a.source ⊆ ball (0 : ℂ) R ∧ b.source ⊆ ball (0 : ℂ) R ∧
      Disjoint a.source b.source ∧
      Disjoint a.source (g ⁻¹' (β '' frontier complexLens)) ∧
      B.target ⊆ A.target ∧
      (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ B.source ∧ B (axis t) = β (γ t) ∧
        B.symm (β (γ t)) = axis t) ∧
      K ∩ g ⁻¹' B.target ⊆ a.source ∪ b.source ∧
      (∀ x ∈ a.source, CoreReembedding.ActualArcCassonTransport.startAxis (a x) ∈ B.source ∧
        g x = B (CoreReembedding.ActualArcCassonTransport.startAxis (a x))) ∧
      (∀ x ∈ b.source, CoreReembedding.ActualArcCassonTransport.exitAxis (b x) ∈ B.source ∧
        g x = B (CoreReembedding.ActualArcCassonTransport.exitAxis (b x))) ∧
      (∀ z ∈ complexLens, β z ∈ B.target →
        ∃ v : ℂ, (v,0) ∈ B.source ∧ v.re ≤ 1 ∧ β z = B (v,0)) ∧
      0 < Rsrc ∧ 4*r < Rsrc ∧ r < 1 ∧
      closedBall (0 : ℂ) Rsrc ⊆ a.target ∩ b.target ∧
      (∀ s ∈ Icc (0 : ℝ) (1+r^2), ∀ w : ℂ, ‖w‖ ≤ 4*r → ((s : ℂ),w) ∈ B.source) ∧
      Pmove = a.symm '' closedBall (0 : ℂ) (4*r) ∧ IsCompact Pmove ∧ Pmove ⊆ a.source ∧
      ContMDiff (𝓘(ℝ,ℝ).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => H q.1 q.2) ∧
      H 0 = g ∧ (∀ t : ℝ, EqOn (H t) g Pmoveᶜ) ∧
      (∀ (t : ℝ) (x : ℂ), x ∈ K →
        Injective (mfderiv IPlane JFour (H t) x) ∧ JFour.IsInteriorPoint (H t x)) ∧
      (∀ (t : ℝ) (x : ℂ), x ∈ a.source →
        StraightArcCassonMove.move r hr t (a x) ∈ B.source ∧
        H t x = B (StraightArcCassonMove.move r hr t (a x))) ∧
      (∀ x ∈ K, ∀ x' ∈ K, H 1 x = H 1 x' ↔ g x = g x' ∨
        StraightArcWholeMove.crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r x x' ∨
        StraightArcWholeMove.crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r x' x) ∧
      (∀ x ∈ K, ∀ z ∈ complexLens, H 1 x = β z ↔ x ∉ a.source ∧ g x = β z) ∧
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = H 1 q.2} =
        {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = g q.2} \ {(p,y)} ∧
      (∀ t : ℝ, Disjoint ((H t) '' Pmove) Q ∧
        K ∩ (H t) ⁻¹' Q = K ∩ g ⁻¹' Q ∧ ((H t) '' K) ∩ Q = (g '' K) ∩ Q) ∧
      (∀ t : ℝ, ∀ s : CellBoundary 3, ∀ x : ℂ, S s = H t x ↔ S s = g x) ∧
      (∀ (t : ℝ) (x : ℂ), g x ∈ Q → (H t) =ᶠ[𝓝 x] g) ∧
      (∀ (t : ℝ) (x : ℂ), g x ∈ β '' frontier complexLens → (H t) =ᶠ[𝓝 x] g) ∧
      (∀ (t : ℝ) (x : ℂ), x ∈ sphere (0 : ℂ) R → (H t) =ᶠ[𝓝 x] g) ∧
      let uPlus := a.symm (r : ℂ)
      let uMinus := a.symm ((-r : ℝ) : ℂ)
      let vPlus := b.symm ((r : ℂ) * Complex.I)
      let vMinus := b.symm (((-r : ℝ) : ℂ) * Complex.I)
      let qPlus := B (1, (r : ℂ))
      let qMinus := B (1, ((-r : ℝ) : ℂ))
      let newPairs : Set (ℂ × ℂ) := {(uPlus,vPlus), (vPlus,uPlus), (uMinus,vMinus), (vMinus,uMinus)}
      let newImages : Set X := {qPlus, qMinus}
      uPlus ∈ K ∧ uMinus ∈ K ∧ vPlus ∈ K ∧ vMinus ∈ K ∧
      uPlus ≠ uMinus ∧ uPlus ≠ vPlus ∧ uPlus ≠ vMinus ∧
      uMinus ≠ vPlus ∧ uMinus ≠ vMinus ∧ vPlus ≠ vMinus ∧ qPlus ≠ qMinus ∧
      H 1 uPlus = qPlus ∧ H 1 vPlus = qPlus ∧ H 1 uMinus = qMinus ∧ H 1 vMinus = qMinus ∧
      K ∩ (H 1) ⁻¹' {qPlus} = {uPlus,vPlus} ∧
      K ∩ (H 1) ⁻¹' {qMinus} = {uMinus,vMinus} ∧
      {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ (H 1) p.1 = (H 1) p.2} = {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2} ∪ newPairs ∧
      ((H 1) '' (Prod.fst '' {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ (H 1) p.1 = (H 1) p.2})) = (g '' (Prod.fst '' {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2})) ∪ newImages ∧
      Disjoint newPairs ({p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}) ∧
      Disjoint newImages ((g '' (Prod.fst '' {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2})) ∪ (Q ∪ β '' complexLens)) ∧
      {p : ℂ × ℂ × ℂ | p.1 ∈ K ∧ p.2.1 ∈ K ∧ p.2.2 ∈ K ∧
          p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
          (H 1) p.1 = (H 1) p.2.1 ∧ (H 1) p.1 = (H 1) p.2.2} = {p : ℂ × ℂ × ℂ | p.1 ∈ K ∧ p.2.1 ∈ K ∧ p.2.2 ∈ K ∧
          p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
          g p.1 = g p.2.1 ∧ g p.1 = g p.2.2} ∧
      (({p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}).Finite → ({p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ (H 1) p.1 = (H 1) p.2}).Finite) ∧
      (((g '' (Prod.fst '' {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}))).Finite → (((H 1) '' (Prod.fst '' {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ (H 1) p.1 = (H 1) p.2}))).Finite) ∧
      ({p : ℂ × ℂ × ℂ | p.1 ∈ K ∧ p.2.1 ∈ K ∧ p.2.2 ∈ K ∧
          p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
          g p.1 = g p.2.1 ∧ g p.1 = g p.2.2} = ∅ → {p : ℂ × ℂ × ℂ | p.1 ∈ K ∧ p.2.1 ∈ K ∧ p.2.2 ∈ K ∧
          p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
          (H 1) p.1 = (H 1) p.2.1 ∧ (H 1) p.1 = (H 1) p.2.2} = ∅) ∧
      let f := H 1
      let c := B.symm
      qPlus ∈ B.target ∧ qMinus ∈ B.target ∧
      c qPlus = (1, (r : ℂ)) ∧ c qMinus = (1, ((-r : ℝ) : ℂ)) ∧
      (∀ x y : ℂ, (x,y) ∈ newPairs → ∀ h : f x = f y,
        IsCompl (mfderiv IPlane JFour f x).range
          (((tangentTransport h.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).range)) ∧
      let coefficient := fun (x y : ℂ) (h : f x = f y) =>
        ActualIntersectionSign.localSign
          (complexSheetMatrix ((mfderiv JFour ICoord c (f x)).comp (mfderiv IPlane JFour f x)))
          (complexSheetMatrix ((mfderiv JFour ICoord c (f x)).comp
            ((tangentTransport h.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour f y))))
      (∃ (hPlus : f uPlus = f vPlus) (hMinus : f uMinus = f vMinus),
        let sigmaPlus := coefficient uPlus vPlus hPlus
        let sigmaMinus := coefficient uMinus vMinus hMinus
        (sigmaPlus = 1 ∨ sigmaPlus = -1) ∧ sigmaMinus = -sigmaPlus ∧
        coefficient vPlus uPlus hPlus.symm = sigmaPlus ∧
        coefficient vMinus uMinus hMinus.symm = sigmaMinus) ∧
      ((∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∀ h : g x = g y,
          let A := (mfderiv IPlane JFour g x).toLinearMap
          let B := ((tangentTransport h.symm).toContinuousLinearMap.comp
            (mfderiv IPlane JFour g y)).toLinearMap
          Disjoint (LinearMap.range A) (LinearMap.range B) ∧ LinearMap.range A ⊔ LinearMap.range B = ⊤) →
        ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∀ h : f x = f y,
          let A := (mfderiv IPlane JFour f x).toLinearMap
          let B := ((tangentTransport h.symm).toContinuousLinearMap.comp
            (mfderiv IPlane JFour f y)).toLinearMap
          Disjoint (LinearMap.range A) (LinearMap.range B) ∧ LinearMap.range A ⊔ LinearMap.range B = ⊤) := by
  change nativeWhitneyCapFingerSignedDoublesLiteral
  exact nativeWhitneyCapFingerSignedDoublesTarget_eq_literal ▸
    nativeWhitneyCapFingerSignedDoublesTarget_holds

end Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles

#print axioms Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles.exact_raw_cap_finger_signed_doubles
