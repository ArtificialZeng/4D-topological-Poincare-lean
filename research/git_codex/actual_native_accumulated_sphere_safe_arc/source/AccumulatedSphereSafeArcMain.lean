import AccumulatedSphereSafeArcCore
import AccumulatedSphereSafeArcLiteral
import NativeWhitneyPipingArcFiniteAvoidanceCore
import NativeCapFingerSurvivorRoomCore
import OriginalQtProtectedCapFingerComplementary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology unitInterval

namespace Poincare4D.ActualNativeAccumulatedSphereSafeArc
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open WholeWhitneyCollar (lens lensUpper upper)
open CollarFillingInsertion (lens_frontier_iff)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open ActualNativeWhitneyPipingCellAvoidance
  (pipingArcAvoidanceRead nativeWhitneyPipingArcFiniteAvoidanceTarget_holds)
open ActualOriginalQtProtectedCapFinger (complementary_of_cap_hit_germ)
open ActualNativeCapFingerSurvivorRoom (nativeCapFingerSurvivorRightTangentTarget_holds)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualImmersionSelfPairs (selfPairs tangentTransport)

open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)

theorem exact_raw_native_accumulated_sphere_safe_arc :
∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
  (E : ι ≃ expandedSphereHits S g R) (i j : ι)
  (D : ProtectedOriginalSignedBoundaryData S g R E i j)
  (C : CorrectedOriginalWhitneyData D)
  (β₀ βcur f : ℂ → X) (Ocur Pacc : Set ℂ)
  (Removed : Set (ℂ × ℂ)) (p y : ℂ) (t₀ : ℝ),
  let K := closedBall (0 : ℂ) R
  let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
  let M₀ := {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ β₀ a.1 = g a.2}
  let Mcur := {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ βcur a.1 = f a.2}
  let Z := Prod.fst '' Removed
  let Bacc := g '' Pacc ∪ f '' Pacc
  let Wacc := Baccᶜ
  let Sfeet := {z : ℂ | z ∈ interior complexLens ∧ βcur z ∈ range S}
  let Fs := Z ∪ Sfeet
  closure Ocur ⊆ interior complexLens → EqOn βcur d (closure Ocur)ᶜ →
  ContMDiff IPlane JFour ∞ βcur →
  (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour βcur z)) →
  (∀ z ∈ complexLens, ∀ x ∈ complexLens, βcur z = βcur x ↔ β₀ z = β₀ x) →
  (∀ z ∈ frontier complexLens, ∀ x ∈ complexLens, β₀ z = β₀ x → z = x) →
  (selfPairs β₀ complexLens).Finite → M₀.Finite →
  (∀ z ∈ interior complexLens, ∀ x ∈ K, β₀ z = g x →
    x ∈ ball (0 : ℂ) R ∧
    (∀ x' ∈ K, g x' = g x → x' = x) ∧
    (∀ z' ∈ complexLens, β₀ z' = β₀ z → z' = z)) →
  (∀ z ∈ interior complexLens, ∀ x ∈ K, ∀ h : g x = β₀ z,
    IsCompl (mfderiv IPlane JFour β₀ z).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g x)).range)) →
  {z : ℂ | z ∈ interior complexLens ∧ β₀ z ∈ range S}.Finite →
  Disjoint (β₀ '' interior complexLens) (range S ∩ (g '' K)) →
  (∀ z q, q ∈ g '' K ∪ range S → (βcur z = q ↔ β₀ z = q)) →
  (∀ z, β₀ z ∈ g '' K → βcur =ᶠ[𝓝 z] β₀) →
  IsCompact Pacc → EqOn f g Paccᶜ →
  Removed ⊆ M₀ → Removed.Finite → Mcur = M₀ \ Removed → (p,y) ∈ Mcur →
  complexLens ∩ βcur ⁻¹' Wacc = complexLens \ Z →
  t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) →
  D.Δ t₀ ∈ ball (0 : ℂ) R →
  (∀ x ∈ K, g x = g (D.Δ t₀) → x = D.Δ t₀) →
  y ∈ ball (0 : ℂ) R ∧ y ≠ D.Δ t₀ ∧ y ∉ Pacc ∧ D.Δ t₀ ∉ Pacc ∧
  Z ⊆ interior complexLens ∧
  Sfeet = {z : ℂ | z ∈ interior complexLens ∧ β₀ z ∈ range S} ∧ Fs.Finite ∧
  p ∉ Fs ∧ planeCoordinates.symm (upper t₀) ∉ Fs ∧
  {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ βcur a.1 = g a.2} = M₀ ∧
  g '' K ⊆ f '' K ∪ Bacc ∧
  (∀ q ∈ Wacc, ∀ x : ℂ, f x = q ↔ g x = q) ∧
  (∀ q ∈ Wacc, ∀ x : ℂ, g x = q → f =ᶠ[𝓝 x] g) ∧
  ∃ γ : ℝ → ℂ,
    let Γ := βcur ∘ γ
    (let q := planeCoordinates.symm (upper t₀)
  let cap := g '' closedBall (0 : ℂ) R
  γ 0 = p ∧ γ 1 = q ∧ Injective γ ∧ ContDiff ℝ ∞ γ ∧
  (∀ t : ℝ, deriv γ t ≠ 0) ∧
  (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ interior complexLens) ∧
  deriv (pipingUpperHeight ∘ γ) 1 =
    (planeCoordinates (deriv γ 1)).2 - (1-2*t₀)*(planeCoordinates (deriv γ 1)).1 ∧
  0 < deriv (pipingUpperHeight ∘ γ) 1 ∧
  ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (βcur ∘ γ) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour (βcur ∘ γ) t (1 : ℝ) ≠ 0) ∧
  IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 => βcur (γ t.val)) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ complexLens, βcur w = βcur (γ t) → w = γ t) ∧
  βcur (γ 0) = g y ∧ βcur (γ 1) = g (D.Δ t₀) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, βcur (γ t) ∈ cap ↔ t = 0 ∨ t = 1) ∧
  (βcur ∘ γ) '' Icc (0 : ℝ) 1 ∩ cap = {g y,g (D.Δ t₀)} ∧
  (∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ Fs)) ∧
    Γ '' Icc (0 : ℝ) 1 ⊆ Wacc ∧ Disjoint (Γ '' Icc (0 : ℝ) 1) (range S) ∧
    βcur (γ 0) = f y ∧ βcur (γ 1) = f (D.Δ t₀) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, βcur (γ t) ∈ f '' K ↔ t = 0 ∨ t = 1) ∧
    (Γ '' Icc (0 : ℝ) 1) ∩ (f '' K) = {f y, f (D.Δ t₀)} ∧
    K ∩ f ⁻¹' {βcur (γ 0)} = {y} ∧ K ∩ f ⁻¹' {βcur (γ 1)} = {D.Δ t₀} ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, f x = βcur (γ t) ↔ g x = βcur (γ t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, g x = βcur (γ t) → f =ᶠ[𝓝 x] g) ∧
    (∀ h : f y = βcur p, IsCompl (mfderiv IPlane JFour βcur p).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).range)) := by
  change nativeAccumulatedSphereSafeArcFullLiteralTarget
  exact nativeAccumulatedSphereSafeArc_full_literal_iff.mp nativeAccumulatedSphereSafeArcTarget_holds

end Poincare4D.ActualNativeAccumulatedSphereSafeArc

#print axioms Poincare4D.ActualNativeAccumulatedSphereSafeArc.exact_raw_native_accumulated_sphere_safe_arc
