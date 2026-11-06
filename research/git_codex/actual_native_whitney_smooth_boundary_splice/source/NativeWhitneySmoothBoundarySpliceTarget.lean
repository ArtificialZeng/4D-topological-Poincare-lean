import NativeWhitneySignedBoundaryProtectedRoomTarget
import NativeWhitneySignedEdgePasteTarget
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
set_option autoImplicit false
open Set Function Bundle Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySmoothBoundarySplice
open ActualOpenEdgeWhitney (VFour)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneySignedEdgePaste
  (signedEdgePasteStart signedEdgePasteFinish signedEdgePasteWeight signedEdgeConvex
    signedEdgeCorner signedEdgePaste)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase lowerFrontier upperFrontier)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)

def smoothSignedEdgeWeight (a b t : ℝ) : ℝ :=
  Real.smoothTransition (signedEdgePasteWeight a b t)

/-- Both flat weights use the same cuts as the old affine splice. -/
def smoothSignedEdgePaste (η : ℝ) (c₀ m c₁ : ℝ → VFour) (t : ℝ) : VFour :=
  let a := signedEdgePasteStart η
  let b := signedEdgePasteFinish η
  signedEdgeConvex (smoothSignedEdgeWeight a b (1-t)) (c₁ t)
    (signedEdgeConvex (smoothSignedEdgeWeight a b t) (c₀ t) (m t))

def smoothSpliceFixedRegion (η : ℝ) : Set ℝ :=
  let a := signedEdgePasteStart η
  let b := signedEdgePasteFinish η
  Icc 0 a ∪ Icc b (1-b) ∪ Icc (1-a) 1

def signedSpliceSource (side : Bool) (t : ℝ) : ℂ :=
  planeCoordinates.symm (seamEdgeChart side (t,0))

def signedSpliceHomotopy (η : ℝ) (c₀ m c₁ : ℝ → VFour) (s t : ℝ) : VFour :=
  signedEdgeConvex s (signedEdgePaste η c₀ m c₁ t) (smoothSignedEdgePaste η c₀ m c₁ t)

section Native

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def signedSpliceNative (β : ℂ → X) (side : Bool) (v : ℝ → VFour) (t : ℝ) :
    TangentBundle JFour X :=
  ⟨β (signedSpliceSource side t),v t⟩

def signedSpliceQuotientNonzero (β : ℂ → X) (side : Bool) (t : ℝ) (v : VFour) : Prop :=
  (Submodule.Quotient.mk v : DiskNormalQuotient β (signedSpliceSource side t)) ≠ 0

/-- The original nonvanishing segment certificates, restricted to the cuts
already used by the affine splice. -/
def signedSpliceBlendNonzero (β : ℂ → X) (side : Bool) (η : ℝ)
    (c₀ m c₁ : ℝ → VFour) : Prop :=
  let a := signedEdgePasteStart η
  let b := signedEdgePasteFinish η
  (∀ t ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) 1,
    signedSpliceQuotientNonzero β side t (signedEdgeConvex s (c₀ t) (m t))) ∧
  (∀ t ∈ Icc (1-b) (1-a), ∀ s ∈ Icc (0 : ℝ) 1,
    signedSpliceQuotientNonzero β side t (signedEdgeConvex s (c₁ t) (m t)))

/-- Native smoothness only where the original branch can contribute. Each
statement is an actual germ in the native tangent bundle, not a coordinate-only claim. -/
def signedSpliceBranchGerms (β : ℂ → X) (side : Bool) (η : ℝ)
    (c₀ m c₁ : ℝ → VFour) : Prop :=
  let a := signedEdgePasteStart η
  let b := signedEdgePasteFinish η
  (∀ t ∈ Icc 0 b, ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞ (signedSpliceNative β side c₀) t) ∧
  (∀ t ∈ Icc a (1-a), ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞ (signedSpliceNative β side m) t) ∧
  (∀ t ∈ Icc (1-b) 1, ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞ (signedSpliceNative β side c₁) t)

end Native

def nativeWhitneySmoothEdgeSpliceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (side : Bool) (η : ℝ) (c₀ m c₁ : ℝ → VFour),
    0 < η → η ≤ 1/8 →
    (∀ t ∈ Icc (0 : ℝ) 1, signedSpliceQuotientNonzero β side t (signedEdgePaste η c₀ m c₁ t)) →
    signedSpliceBlendNonzero β side η c₀ m c₁ →
    signedSpliceBranchGerms β side η c₀ m c₁ →
    (∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞
      (signedSpliceNative β side (smoothSignedEdgePaste η c₀ m c₁)) t) ∧
    Icc (47/96 : ℝ) (49/96) ⊆ smoothSpliceFixedRegion η ∧
    (∀ s : ℝ, EqOn (signedSpliceHomotopy η c₀ m c₁ s)
      (signedEdgePaste η c₀ m c₁) (smoothSpliceFixedRegion η)) ∧
    (∀ t, signedSpliceHomotopy η c₀ m c₁ 0 t = signedEdgePaste η c₀ m c₁ t ∧
      signedSpliceHomotopy η c₀ m c₁ 1 t = smoothSignedEdgePaste η c₀ m c₁ t) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      signedSpliceQuotientNonzero β side t (signedSpliceHomotopy η c₀ m c₁ s t)

section Original

variable {X ι : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
  {E : ι ≃ expandedSphereHits S g R} {i j : ι}
  (D : ProtectedOriginalSignedBoundaryData S g R E i j)

def originalSpliceLeft (side : Bool) (t : ℝ) : VFour :=
  D.s₀ • signedEdgeCorner D.G₀ side t

def originalSpliceRight (side : Bool) (t : ℝ) : VFour :=
  D.s₁ • signedEdgeCorner D.G₁ side t

def originalSpliceMiddle (side : Bool) (t : ℝ) : VFour :=
  if side then D.ε • mfderiv TubeModel JFour D.ΦD (D.Δ t,0) (0,Complex.I * D.νD t)
  else (1 : ℝ) • mfderiv TubeModel JFour D.ΦS ((D.eS ∘ D.Γ) t,0)
    (Complex.I * fderiv ℝ (D.eS ∘ D.Γ) t (1 : ℝ),0)

def originalSmoothSplice (side : Bool) : ℝ → VFour :=
  smoothSignedEdgePaste D.η (originalSpliceLeft D side) (originalSpliceMiddle D side) (originalSpliceRight D side)

def originalFrontierSpliceHomotopy
    (v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p)))
    (s : unitInterval) (p : Frontier) : TangentSpace JFour (D.β (frontierBase p)) :=
  signedEdgeConvex s.val (D.lift p) (v p)

end Original

def nativeWhitneySmoothBoundarySpliceTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j),
    (∀ side, signedSpliceBlendNonzero D.β side D.η
      (originalSpliceLeft D side) (originalSpliceMiddle D side) (originalSpliceRight D side)) →
    (∀ side, signedSpliceBranchGerms D.β side D.η
      (originalSpliceLeft D side) (originalSpliceMiddle D side) (originalSpliceRight D side)) →
    ∃ v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p)),
      (∀ t : unitInterval, v (lowerFrontier t) = originalSmoothSplice D false t.val ∧
        v (upperFrontier t) = originalSmoothSplice D true t.val) ∧
      (∀ side, ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞
        (signedSpliceNative D.β side (originalSmoothSplice D side)) t) ∧
      Icc (47/96 : ℝ) (49/96) ⊆ smoothSpliceFixedRegion D.η ∧
      Continuous (fun q : unitInterval × Frontier =>
        (⟨D.β (frontierBase q.2),originalFrontierSpliceHomotopy D v q.1 q.2⟩ :
          TangentBundle JFour X)) ∧
      Continuous (fun q : unitInterval × Frontier =>
        (⟨frontierBase q.2,Submodule.Quotient.mk (originalFrontierSpliceHomotopy D v q.1 q.2)⟩ :
          NormalTotal D.β complexLens)) ∧
      (∀ s p, (Submodule.Quotient.mk (originalFrontierSpliceHomotopy D v s p) :
        DiskNormalQuotient D.β (frontierBase p)) ≠ 0) ∧
      (∀ p, originalFrontierSpliceHomotopy D v 0 p = D.lift p ∧
        originalFrontierSpliceHomotopy D v 1 p = v p) ∧
      ∀ (s t : unitInterval), t.val ∈ smoothSpliceFixedRegion D.η →
        originalFrontierSpliceHomotopy D v s (lowerFrontier t) = D.lift (lowerFrontier t) ∧
        originalFrontierSpliceHomotopy D v s (upperFrontier t) = D.lift (upperFrontier t)

end Poincare4D.ActualNativeWhitneySmoothBoundarySplice
#print axioms Poincare4D.ActualNativeWhitneySmoothBoundarySplice.nativeWhitneySmoothEdgeSpliceTarget
#print axioms Poincare4D.ActualNativeWhitneySmoothBoundarySplice.nativeWhitneySmoothBoundarySpliceTarget
