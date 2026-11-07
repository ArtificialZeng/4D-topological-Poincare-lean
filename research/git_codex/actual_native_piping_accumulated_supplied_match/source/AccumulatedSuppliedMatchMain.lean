import AccumulatedSuppliedMatchCore
import AccumulatedSuppliedMatchLiteral
import OriginalQtProtectedSecondCapFingerTarget
import OriginalQtCapFingerCurrentMatchedWindowMatchAux
import NativePipingSelectedCapRoomsCore
import NativePipingLensHalfPlaneStripCore
import AccumulatedCapExitCore
import NativeCapFingerSurvivorRoomCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualNativePipingAccumulatedSuppliedMatch
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualOriginalQtCapFingerCurrentMatchedWindow (matched_window_of_current_endpoint_reads)
open ActualCollarImmersionBridge (planeCoordinates)
open WholeWhitneyCollar (upper)
open CleanArcRealization (axis)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)
open ActualImmersionSelfPairs (tangentTransport)
open ActualNativePipingSelectedCapRooms (nativePipingSelectedCapRoomsTarget_holds)
open ActualNativePipingLensHalfPlaneStrip (nativePipingLensHalfPlaneStripTarget_holds)
open ActualNativePipingAccumulatedCapExit (nativePipingAccumulatedCapExitTarget_holds)
open ActualNativeCapFingerSurvivorRoom (nativeCapFingerSurvivorRightTangentTarget_holds)

open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)

theorem exact_raw_native_piping_accumulated_supplied_match :
∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
  (E : ι ≃ expandedSphereHits S g R) (i j : ι)
  (D : ProtectedOriginalSignedBoundaryData S g R E i j)
  (C : CorrectedOriginalWhitneyData D) (β₂ f : ℂ → X) (O₂ Pacc : Set ℂ)
  (p y : ℂ) (t₀ : ℝ) (Fs : Set ℂ) (γ : ℝ → ℂ)
  (A₂ : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞) (Qsafe : Set X),
  let K := closedBall (0 : ℂ) R
  let Wacc := (g '' Pacc ∪ f '' Pacc)ᶜ
  let Γ := β₂ ∘ γ
  let yₑ := D.Δ t₀
  closure O₂ ⊆ interior complexLens →
  EqOn β₂ (lowerTwistActualDisk D.β C.Ψ C.δ C.m) (closure O₂)ᶜ →
  ContMDiff IPlane JFour ∞ β₂ →
  (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β₂ z)) →
  ContMDiff IPlane JFour ∞ f → Injective (mfderiv IPlane JFour f y) →
  IsCompact Pacc → β₂ '' frontier complexLens ⊆ Wacc → EqOn f g Paccᶜ →
  {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₂ q.1 = f q.2}.Finite →
  p ∈ interior complexLens → y ∈ ball (0 : ℂ) R → yₑ ∈ ball (0 : ℂ) R →
  t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) →
  (let q := planeCoordinates.symm (upper t₀)
  let cap := g '' closedBall (0 : ℂ) R
  γ 0 = p ∧ γ 1 = q ∧ Injective γ ∧ ContDiff ℝ ∞ γ ∧
  (∀ t : ℝ, deriv γ t ≠ 0) ∧
  (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ interior complexLens) ∧
  deriv (pipingUpperHeight ∘ γ) 1 =
    (planeCoordinates (deriv γ 1)).2 - (1-2*t₀)*(planeCoordinates (deriv γ 1)).1 ∧
  0 < deriv (pipingUpperHeight ∘ γ) 1 ∧
  ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (β₂ ∘ γ) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour (β₂ ∘ γ) t (1 : ℝ) ≠ 0) ∧
  IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 => β₂ (γ t.val)) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ complexLens, β₂ w = β₂ (γ t) → w = γ t) ∧
  β₂ (γ 0) = g y ∧ β₂ (γ 1) = g (D.Δ t₀) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, β₂ (γ t) ∈ cap ↔ t = 0 ∨ t = 1) ∧
  (β₂ ∘ γ) '' Icc (0 : ℝ) 1 ∩ cap = {g y,g (D.Δ t₀)} ∧
  (∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ Fs)) →
  β₂ (γ 0) = f y → β₂ (γ 1) = f yₑ →
  (∀ t ∈ Icc (0 : ℝ) 1, β₂ (γ t) ∈ f '' K ↔ t = 0 ∨ t = 1) →
  K ∩ f ⁻¹' {β₂ (γ 0)} = {y} → K ∩ f ⁻¹' {β₂ (γ 1)} = {yₑ} →
  (f =ᶠ[𝓝 y] g) →
  (∀ h : f y = β₂ p, IsCompl (mfderiv IPlane JFour β₂ p).range
    (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).range)) →
  A₂.target ⊆ Qsafeᶜ →
  (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ A₂.source ∧ A₂ (axis t) = Γ t) →
    ∃ (c : ℝ) (σ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞) (V : Set ℂ)
      (dLens : OpenPartialHomeomorph complexLens {z : ℂ // z.re ≤ 1}),
      c ≠ 0 ∧ ContDiff ℝ ∞ (σ : ℂ → ℂ) ∧
      IsOpen V ∧ V ⊆ σ.source ∧ Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ V ∧
      (∀ t : ℝ, σ (t : ℂ) = γ t) ∧
      ((fun u : ℝ => σ (1 + (u : ℂ) * Complex.I)) =ᶠ[𝓝 0]
        fun u => planeCoordinates.symm (upper (t₀ + c*u))) ∧
      (∀ z ∈ V, σ z ∈ complexLens ↔ z.re ≤ 1) ∧
      dLens.source = Subtype.val ⁻¹' (σ '' V) ∧ dLens.target = Subtype.val ⁻¹' V ∧
      (∀ x ∈ dLens.source, (dLens x).val = σ.symm x.val ∧ σ (dLens x).val = x.val) ∧
      (∀ z ∈ dLens.target, (dLens.symm z).val = σ z.val ∧ σ.symm (dLens.symm z).val = z.val) ∧
      let ψ : ℂ → ℂ := fun z => D.Δ (t₀ + c*z.re) + z.im • (Complex.I * deriv D.Δ t₀)
      let βs := β₂ ∘ σ
      let f₀ := fun z : ℂ => f (y + z)
      let f₁ := f ∘ ψ
      ∃ Ψ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞,
        (0 : ℂ) ∈ Ψ.source ∧ Ψ 0 = yₑ ∧ Ψ.symm yₑ = 0 ∧
        Ψ.target ⊆ D.WD ∩ (ball (0 : ℂ) R ∩ Paccᶜ) ∧ EqOn Ψ ψ Ψ.source ∧
        EqOn (f ∘ ψ) (g ∘ ψ) Ψ.source ∧ ContMDiffOn IPlane JFour ∞ f₁ Ψ.source ∧
        (∀ x ∈ Ψ.target, f₁ (Ψ.symm x) = f x) ∧ f₁ 0 = βs 1 ∧
        f₁ =ᶠ[𝓝 0] (g ∘ ψ) ∧ mfderiv IPlane JFour f₁ 0 = mfderiv IPlane JFour (g ∘ ψ) 0 ∧
        (∀ᶠ u : ℝ in 𝓝 0, f₁ (u : ℂ) = βs (1 + (u : ℂ)*Complex.I)) ∧
        mfderiv IPlane JFour f₁ 0 Complex.I ∉ (mfderiv IPlane JFour βs 1).toLinearMap.range ∧
        ∃ (L : ℂ ≃L[ℝ] ℂ) (M : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞) (δM : ℝ),
          0 < δM ∧ M.target ⊆ A₂.target ∧
          ((fun z : ℂ => M (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] βs) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ M.source ∧ M (axis t) = Γ t ∧
            Γ t ∈ M.target ∧ M.symm (Γ t) = axis t) ∧
          cthickening δM (axis '' Icc (0 : ℝ) 1) ⊆ M.source ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, ∀ w : ℂ,
            max |u| ‖w‖ ≤ δM → ((⟨t,u⟩ : ℂ),w) ∈ M.source) ∧
          (∀ᶠ w : ℂ in 𝓝 0, startAxis w ∈ M.source ∧ M (startAxis w) = f₀ (L w)) ∧
          (∀ᶠ z : ℂ in 𝓝 0, exitAxis z ∈ M.source ∧ M (exitAxis z) = f₁ z) ∧
          ∃ (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
            (Ewin : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞),
            Ewin.source ⊆ M.source ∧ Ewin.target ⊆ M.target ∧ Ewin.target ⊆ Qsafeᶜ ∧
            (Ewin : (ℂ × ℂ) → X) = M ∧ (Ewin.symm : X → (ℂ × ℂ)) = M.symm ∧
            (0 : ℂ) ∈ a.target ∧ (0 : ℂ) ∈ b.target ∧ a.symm 0 = y ∧ b.symm 0 = yₑ ∧
            a.source ⊆ ball (0 : ℂ) R ∧ b.source ⊆ ball (0 : ℂ) R ∧ Disjoint a.source b.source ∧
            Disjoint a.source (f ⁻¹' (β₂ '' frontier complexLens)) ∧
            (∀ x ∈ a.source, a x = L.symm (x - y)) ∧
            (∀ z : ℂ, a.symm z = y + L z) ∧
            (∀ x ∈ b.source, b x = Ψ.symm x) ∧ (∀ z : ℂ, b.symm z = Ψ z) ∧
            (∀ z ∈ interior complexLens, ∀ x ∈ a.source ∩ K, β₂ z = f x → z = p ∧ x = y) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ Ewin.source ∧ Ewin (axis t) = Γ t ∧
              Γ t ∈ Ewin.target ∧ Ewin.symm (Γ t) = axis t) ∧
            K ∩ f ⁻¹' Ewin.target ⊆ a.source ∪ b.source ∧
            (∀ x ∈ a.source, startAxis (a x) ∈ Ewin.source ∧ f x = Ewin (startAxis (a x))) ∧
            (∀ x ∈ b.source, exitAxis (b x) ∈ Ewin.source ∧ f x = Ewin (exitAxis (b x))) ∧
            ((fun z : ℂ => Ewin (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] βs) ∧
            ∀ z ∈ complexLens, β₂ z ∈ Ewin.target →
              z ∈ σ '' V ∧ ∃ v ∈ V, v.re ≤ 1 ∧ σ v = z ∧
                (v,0) ∈ Ewin.source ∧ β₂ z = Ewin (v,0) := by
  change nativePipingAccumulatedSuppliedMatchFullLiteralTarget
  exact nativePipingAccumulatedSuppliedMatch_full_literal_iff.mp
    nativePipingAccumulatedSuppliedMatchTarget_holds

end Poincare4D.ActualNativePipingAccumulatedSuppliedMatch

#print axioms Poincare4D.ActualNativePipingAccumulatedSuppliedMatch.exact_raw_native_piping_accumulated_supplied_match
