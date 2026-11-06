import NativeWhitneyOriginalPairCollarGeometry
import NativeWhitneyCompleteEdgeJetTarget
import NativeWhitneyCornerEdgeEqOnTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary loopCircle)
namespace Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open WhitneyBoundaryCircle
open WholeWhitneyCollar (Plane lens diam upper planeModel sourceCornerHomeoZero sourceCornerHomeoOne)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualImmersionSelfPairs (doublePointImages)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData originalPairCornerMap)
open ActualNativeWhitneyCollarPaste (nativeCornerPatch nativeEdgePatch)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime seamScale seamCornerHomeo seamEdgeChart)
open ActualNativeWhitneySmoothInwardGerm (nativeStripInwardField)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand EdgeRegularOn)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyCornerEdgeEqOn (nativeCornerEdgeRead)

def originalJetLower (η : ℝ) : ℝ := 4*η - (η/2)/4

def originalJetUpper (η : ℝ) : ℝ := 1 - 4*η + (η/2)/4

def originalPureLeftEnd (η : ℝ) : ℝ := 4*η - (η/2)/8

def originalPureRightStart (η : ℝ) : ℝ := 1 - 4*η + (η/2)/8

/-- The literal chart, corner germs and derivative read of the chosen edge. -/
structure OriginalPairEdgeJetRead {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) (sheet : Set X)
    (diskSide : Bool) (H₀ H₁ P : Plane → X) (γ ν : ℝ → ℂ) (η δ : ℝ) : Prop where
  normal_smooth : ContDiff ℝ ∞ ν
  normal_ne_zero : ∀ t, ν t ≠ 0
  left_germ : EqOn ν
    (fun t => (seamScale false t)⁻¹ • nativeStripInwardField Φ H₀ diskSide (seamTime false t))
    (ball (4*η) ((η/2)/2))
  right_germ : EqOn ν
    (fun t => (seamScale true t)⁻¹ • nativeStripInwardField Φ H₁ diskSide (seamTime true t))
    (ball (1-4*η) ((η/2)/2))
  target_and_sheet : ∀ p ∈ edgeBand (originalJetLower η) (originalJetUpper η) δ,
    P p ∈ Φ.target ∧ (P p ∈ sheet ↔ p.2 = 0)
  axis_and_jet : ∀ t ∈ Ioo (originalJetLower η) (originalJetUpper η),
    Φ.symm (P (t,0)) = (γ t,0) ∧
    (fderiv ℝ (fun p : Plane => Φ.symm (P p)) (t,0) (0,1)).2 = ν t
  left_pure : EqOn P (nativeCornerEdgeRead H₀ false diskSide)
    (edgeBand (η/2) (originalPureLeftEnd η) δ)
  right_pure : EqOn P (nativeCornerEdgeRead H₁ true diskSide)
    (edgeBand (originalPureRightStart η) (1-η/2) δ)

def nativeWhitneyOriginalPairEdgeJetTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ}
    (G₀ : OriginalPairCornerData S g R Γ Δ false) (G₁ : OriginalPairCornerData S g R Γ Δ true)
    (diskSide : Bool) (η : ℝ),
    0 < η → η ≤ 1/64 → 8*η ≤ G₀.radius → 8*η ≤ G₁.radius →
    ∀ (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) (W : Set ℂ) (U : Set X)
      (ρ l u : ℝ) (d : ℂ → X) (γ : ℝ → ℂ),
    let sheet := if diskSide then g '' closedBall (0 : ℂ) R else range S
    let A := if diskSide then g ∘ Δ else S ∘ Γ
    nativeMiddleArcChartProperty Φ W U sheet ρ l u d γ A →
    l < η/4 → 1-η/4 < u →
    let H₀ := originalPairCornerMap S g Γ Δ false G₀.chart
    let H₁ := originalPairCornerMap S g Γ Δ true G₁.chart
    ∃ (r : ℝ) (P : Plane → X) (ν : ℝ → ℂ),
      0 < r ∧ EdgeRegularOn P A (η/2) (1-η/2) r ∧
      OriginalPairEdgeJetRead Φ sheet diskSide H₀ H₁ P γ ν η r ∧
      ∀ δ, 0 < δ → δ ≤ r → δ ≤ η/8 →
        EqOn (H₀ ∘ (seamCornerHomeo false).symm) (P ∘ seamEdgeChart diskSide)
          (nativeCornerPatch false η ∩ nativeEdgePatch diskSide η δ) ∧
        EqOn (H₁ ∘ (seamCornerHomeo true).symm) (P ∘ seamEdgeChart diskSide)
          (nativeCornerPatch true η ∩ nativeEdgePatch diskSide η δ)

def nativeWhitneyOriginalPairCollarJetsTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι),
    0 < R →
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (∀ z, Injective (mfderiv SphereModel JFour S z)) →
    (∀ z, JFour.IsInteriorPoint (S z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z)) →
    (spherePairs S).Finite → (doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    matchedCircleWithBothThickeningsForPairProperty S g R E i j →
    ∃ (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (e : C(loopCircle,X))
      (c₀ c₁ : PartialDiffeomorph JFour 𝓘(ℝ,E2 × E2) X (E2 × E2) ∞)
      (η : ℝ) (H : Plane → X) (V : Set Plane),
      Γ 0 = (E i).val.1 ∧ Γ 1 = (E j).val.1 ∧
      Δ 0 = (E i).val.2.val ∧ Δ 1 = (E j).val.2.val ∧
      IsClosedEmbedding e ∧ e.Nullhomotopic ∧
      (∀ t : unitInterval, e (firstHalf t) = S (Γ t) ∧ e (secondHalf t) = g (Δ t)) ∧
      0 < η ∧ η ≤ 1/8 ∧
      IsOpen V ∧ frontier lens ⊆ V ∧ IsCompact (closure V) ∧
      ContMDiffOn planeModel JFour ∞ H V ∧
      (∀ z ∈ V, Injective (mfderiv planeModel JFour H z) ∧ JFour.IsInteriorPoint (H z)) ∧
      IsClosedEmbedding (fun z : closure V => H z.val) ∧ IsEmbedding (fun z : V => H z.val) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (diam t) = S (Γ t) ∧ H (upper t) = g (Δ t)) ∧
      let H₀ : Plane → X := fun p => c₀.symm ((c₀ (g (Δ p.2))).1,(c₀ (S (Γ p.1))).2)
      let H₁ : Plane → X := fun p => c₁.symm
        ((c₁ (g (Δ (1-p.2)))).1,(c₁ (S (Γ (1-p.1)))).2)
      EqOn H (H₀ ∘ sourceCornerHomeoZero.symm) (nativeCornerPatch false η) ∧
      EqOn H (H₁ ∘ sourceCornerHomeoOne.symm) (nativeCornerPatch true η) ∧
      ∃ (δ : ℝ) (P Q : Plane → X) (νS νD : ℝ → ℂ) (US UD : Set X)
        (eS : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
        (ΦS ΦD : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
        (WS WD : Set ℂ) (ρS ρD l u : ℝ),
        0 < δ ∧ δ ≤ η/8 ∧ l < η/4 ∧ 1-η/4 < u ∧
        eS.source = {Γ 0}ᶜ ∧ eS.target = univ ∧ Disjoint ΦS.target ΦD.target ∧
        nativeMiddleArcChartProperty ΦS WS US (range S) ρS l u
          (S ∘ eS.symm) (eS ∘ Γ) (S ∘ Γ) ∧
        nativeMiddleArcChartProperty ΦD WD UD (g '' closedBall (0 : ℂ) R) ρD l u
          g Δ (g ∘ Δ) ∧
        EdgeRegularOn P (S ∘ Γ) (η/2) (1-η/2) δ ∧
        EdgeRegularOn Q (g ∘ Δ) (η/2) (1-η/2) δ ∧
        EqOn H (P ∘ seamEdgeChart false) (nativeEdgePatch false η δ) ∧
        EqOn H (Q ∘ seamEdgeChart true) (nativeEdgePatch true η δ) ∧
        OriginalPairEdgeJetRead ΦS (range S) false H₀ H₁ P (eS ∘ Γ) νS η δ ∧
        OriginalPairEdgeJetRead ΦD (g '' closedBall (0 : ℂ) R) true H₀ H₁ Q Δ νD η δ

end Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
#print axioms Poincare4D.ActualNativeWhitneyOriginalPairCollarJets.nativeWhitneyOriginalPairEdgeJetTarget
#print axioms Poincare4D.ActualNativeWhitneyOriginalPairCollarJets.nativeWhitneyOriginalPairCollarJetsTarget
