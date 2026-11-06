import NativeWhitneyEndpointGermCoverTarget
import Mathlib.Topology.Piecewise

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySignedEdgePaste
open ActualOpenEdgeWhitney (VFour)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart seamTime)
open ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)
open ActualNativeWhitneyOriginalPairCollarJets
  (originalJetLower originalJetUpper originalPureLeftEnd)
open ActualNativeWhitneyPureCornerDiskGerm (originalPureCornerOverlap)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm)

/-- The two interior cuts on the left strict overlap. Right cuts are their reflections. -/
def signedEdgePasteStart (η : ℝ) : ℝ :=
  originalJetLower η + (originalPureLeftEnd η - originalJetLower η) / 3

def signedEdgePasteFinish (η : ℝ) : ℝ :=
  originalJetLower η + 2 * (originalPureLeftEnd η - originalJetLower η) / 3

def signedEdgePasteWeight (a b t : ℝ) : ℝ := (t - a) / (b - a)

def signedEdgeConvex (r : ℝ) (v w : VFour) : VFour := (1 - r) • v + r • w

/-- The literal selected corner branch. Reversal only changes its source time. -/
def signedEdgeCorner {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ} {rev : Bool}
    (G : OriginalPairCornerData S g R Γ Δ rev) (side : Bool) (t : ℝ) : VFour :=
  originalNativeCornerColumn G
    (if side then (0,seamTime rev t) else (seamTime rev t,0))

/-- Two reflected transitions with the actual signed corner and central vectors. -/
def signedEdgePaste (η : ℝ) (c₀ m c₁ : ℝ → VFour) (t : ℝ) : VFour :=
  let a := signedEdgePasteStart η
  let b := signedEdgePasteFinish η
  if t ≤ a then c₀ t
  else if t ≤ b then signedEdgeConvex (signedEdgePasteWeight a b t) (c₀ t) (m t)
  else if t ≤ 1 - b then m t
  else if t ≤ 1 - a then signedEdgeConvex (signedEdgePasteWeight a b (1 - t)) (c₁ t) (m t)
  else c₁ t

def nativeWhitneySignedEdgePasteTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ)
    (G₀ : OriginalPairCornerData S g R Γ Δ false)
    (G₁ : OriginalPairCornerData S g R Γ Δ true)
    (β : ℂ → X) (side : Bool) (η σ₀ σm σ₁ : ℝ) (m : ℝ → VFour),
    0 < η → η ≤ 1 / 8 → σ₀ ≠ 0 → σm ≠ 0 → σ₁ ≠ 0 →
    EndpointCornerDiskGerm G₀ β side η → EndpointCornerDiskGerm G₁ β side η →
    let F : ℝ → ℂ := fun t => planeCoordinates.symm (seamEdgeChart side (t,0))
    let B := fun t => (mfderiv IPlane JFour β (F t)).range
    let M := Ioo (originalJetLower η) (originalJetUpper η)
    let c₀ := fun t => σ₀ • signedEdgeCorner G₀ side t
    let c₁ := fun t => σ₁ • signedEdgeCorner G₁ side t
    let w := fun t => σm • m t
    ContinuousOn (fun t => (⟨β (F t),m t⟩ : TangentBundle JFour X)) M →
    (∀ t ∈ M, (B t).mkQ (m t) ≠ 0) →
    (∀ t ∈ originalPureCornerOverlap false η, ∀ r ∈ Icc (0 : ℝ) 1,
      (B t).mkQ (signedEdgeConvex r (c₀ t) (w t)) ≠ 0) →
    (∀ t ∈ originalPureCornerOverlap true η, ∀ r ∈ Icc (0 : ℝ) 1,
      (B t).mkQ (signedEdgeConvex r (c₁ t) (w t)) ≠ 0) →
    let a := signedEdgePasteStart η
    let b := signedEdgePasteFinish η
    let v := signedEdgePaste η c₀ w c₁
    ContinuousOn (fun t => (⟨β (F t),v t⟩ : TangentBundle JFour X)) (Icc 0 1) ∧
    v 0 = σ₀ • originalNativeCornerColumn G₀ (0,0) ∧
    v 1 = σ₁ • originalNativeCornerColumn G₁ (0,0) ∧
    EqOn v c₀ (Icc 0 a) ∧
    EqOn v (fun t => signedEdgeConvex (signedEdgePasteWeight a b t) (c₀ t) (w t)) (Icc a b) ∧
    EqOn v w (Icc b (1-b)) ∧
    EqOn v (fun t => signedEdgeConvex (signedEdgePasteWeight a b (1-t)) (c₁ t) (w t))
      (Icc (1-b) (1-a)) ∧
    EqOn v c₁ (Icc (1-a) 1) ∧
    ∀ t ∈ Icc 0 1, (B t).mkQ (v t) ≠ 0

end Poincare4D.ActualNativeWhitneySignedEdgePaste
#print axioms Poincare4D.ActualNativeWhitneySignedEdgePaste.nativeWhitneySignedEdgePasteTarget
