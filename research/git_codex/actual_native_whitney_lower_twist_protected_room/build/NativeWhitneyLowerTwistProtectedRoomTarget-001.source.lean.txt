import NativeWhitneyAnchoredPairDiskTarget
import NativeWhitneyLowerTwistIsolationTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary loopCircle)
namespace Poincare4D.ActualNativeWhitneyLowerTwistProtectedRoom
open WhitneyBoundaryCircle
open WholeWhitneyCollar (Plane Lens lens diam upper planeModel BoundaryComparison sourceCornerHomeoZero sourceCornerHomeoOne)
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
open ActualNativeWhitneyLensSeamCoordinates (seamTime seamScale seamCornerHomeo seamEdgeChart seamToStrip)
open ActualNativeWhitneySmoothInwardGerm (nativeStripCoords nativeStripInwardField)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand EdgeRegularOn)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyCornerEdgeEqOn (nativeCornerEdgeRead)

open ActualNativeWhitneyOriginalPairCollarJets
  (OriginalPairEdgeJetRead originalJetLower originalJetUpper originalPureLeftEnd originalPureRightStart)
open ActualWhitneyCircle (ClosedDisk)
open ActualRetainedWhitneyLensFilling (retainedWhitneyCircleRead)
open ActualImmersionSelfPairs
open ActualFiniteTripleExclusion (selfTriples)
open ActualCollarImmersionBridge (planeCoordinates)
open OriginalRawGenericWhitneyFilling (IsolatedDoublePointPacket)

open ActualNativeWhitneyOriginalPairEdgeClasses (CleanOriginalEdgeClasses)
open ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)

open ActualNativeWhitneyCornerAxisAnchor (OriginalCornerAxisAnchor)
open ActualNativeWhitneyPureCornerDiskGerm (PureCornerDiskGerm)

open ActualNativeWhitneyMiddleEdgeRooms (sphereDoubleImages)
open ActualNativeWhitneyLowerTwistChart
  (LowerTwistSource LowerTwistModel lowerTwistCenter lowerTwistBox lowerTwistBaseline
    lowerTwistSheetVector lowerTwistRead)
open ActualNativeWhitneyLowerTwistIsolation (LowerTwistIsolationData)

def lowerTwistWholeSheetProtection {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (ΦS ΦD : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) : Prop :=
  Disjoint ΦS.target (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S) ∧
  Disjoint ΦD.target (range S ∪ doublePointImages g (closedBall (0 : ℂ) R) ∪
    g '' sphere (0 : ℂ) R)

/-- The same lower chart, its literal disk/sphere reads, and its protected closed box. -/
def protectedOriginalLowerTwistRoom {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (S : CellBoundary 3 → X) (Γ : ℝ → CellBoundary 3)
    (eS : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
    (β : ℂ → X) (P : Plane → X) (K : Set Plane)
    (η δ : ℝ) (ΦS : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (νS : ℝ → ℂ) (forbidden : Set X) : Prop :=
  let γS := eS ∘ Γ
  let U := ΦS.symm ∘ P
  let F := planeCoordinates.symm ∘ seamEdgeChart false
  ∃ (ε : ℝ) (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞),
    0 < ε ∧ Ψ.source = lowerTwistBox ε ∧ Ψ.target ⊆ ΦS.target ∧
    lowerTwistCenter ∈ Ψ.source ∧
    (∀ q, Ψ q = ΦS (lowerTwistRead U γS νS q)) ∧
    (∀ q ∈ Ψ.source, lowerTwistRead U γS νS q ∈ ΦS.source ∧
      (Ψ q ∈ range S ↔ q.2.1 = 0 ∧ q.2.2 = 0)) ∧
    (∀ t ∈ ball (1/2 : ℝ) ε, ∀ s ∈ ball (0 : ℝ) ε,
      (t,s) ∈ edgeBand (originalJetLower η) (originalJetUpper η) δ ∧
      seamEdgeChart false (t,s) ∈ interior K ∧
      Ψ (lowerTwistBaseline t s) = P (t,s) ∧ P (t,s) = β (F (t,s)) ∧
      Ψ.symm (P (t,s)) = lowerTwistBaseline t s) ∧
    (∀ t ∈ ball (1/2 : ℝ) ε,
      Ψ (lowerTwistBaseline t 0) = S (Γ t) ∧
      mfderiv LowerTwistModel JFour Ψ (lowerTwistBaseline t 0) lowerTwistSheetVector =
        mfderiv TubeModel JFour ΦS (γS t,0) (Complex.I * fderiv ℝ γS t (1 : ℝ),0)) ∧
    LowerTwistIsolationData β ε Ψ ΦS.target forbidden

def nativeWhitneyProtectedAnchoredPairCollarTarget : Prop :=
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
      (G₀ : OriginalPairCornerData S g R Γ Δ false)
      (G₁ : OriginalPairCornerData S g R Γ Δ true)
      (η : ℝ) (H : Plane → X) (V : Set Plane),
      Γ 0 = (E i).val.1 ∧ Γ 1 = (E j).val.1 ∧
      Δ 0 = (E i).val.2.val ∧ Δ 1 = (E j).val.2.val ∧
      Injective Γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, Δ t ∈ ball (0 : ℂ) R) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ q, S q = S (Γ t) → q = Γ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : ℂ) R, g y = g (Δ t) → y = Δ t) ∧
      OriginalCornerAxisAnchor S g R E i G₀.chart ∧
      OriginalCornerAxisAnchor S g R E j G₁.chart ∧
      IsClosedEmbedding e ∧ e.Nullhomotopic ∧
      (∀ t : unitInterval, e (firstHalf t) = S (Γ t) ∧ e (secondHalf t) = g (Δ t)) ∧
      0 < η ∧ η ≤ 1/8 ∧ 8*η ≤ G₀.radius ∧ 8*η ≤ G₁.radius ∧
      IsOpen V ∧ frontier lens ⊆ V ∧ IsCompact (closure V) ∧
      ContMDiffOn planeModel JFour ∞ H V ∧
      (∀ z ∈ V, Injective (mfderiv planeModel JFour H z) ∧ JFour.IsInteriorPoint (H z)) ∧
      IsClosedEmbedding (fun z : closure V => H z.val) ∧ IsEmbedding (fun z : V => H z.val) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (diam t) = S (Γ t) ∧ H (upper t) = g (Δ t)) ∧
      let H₀ := originalPairCornerMap S g Γ Δ false G₀.chart
      let H₁ := originalPairCornerMap S g Γ Δ true G₁.chart
      EqOn H (H₀ ∘ sourceCornerHomeoZero.symm) (nativeCornerPatch false η) ∧
      EqOn H (H₁ ∘ sourceCornerHomeoOne.symm) (nativeCornerPatch true η) ∧
      ∃ (δ : ℝ) (P Q : Plane → X) (νS νD : ℝ → ℂ) (US UD : Set X)
        (eS : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
        (ΦS ΦD : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
        (WS WD : Set ℂ) (ρS ρD l u : ℝ),
        0 < δ ∧ δ ≤ η/8 ∧ l < η/4 ∧ 1-η/4 < u ∧ Ioo l u ⊆ Ioo (0 : ℝ) 1 ∧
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
        OriginalPairEdgeJetRead ΦD (g '' closedBall (0 : ℂ) R) true H₀ H₁ Q Δ νD η δ ∧
        lowerTwistWholeSheetProtection S g R ΦS ΦD

def nativeWhitneyProtectedAnchoredPairDiskTarget : Prop :=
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
      (G₀ : OriginalPairCornerData S g R Γ Δ false)
      (G₁ : OriginalPairCornerData S g R Γ Δ true)
      (η : ℝ) (H : Plane → X) (V : Set Plane),
      Γ 0 = (E i).val.1 ∧ Γ 1 = (E j).val.1 ∧
      Δ 0 = (E i).val.2.val ∧ Δ 1 = (E j).val.2.val ∧
      Injective Γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, Δ t ∈ ball (0 : ℂ) R) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ q, S q = S (Γ t) → q = Γ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : ℂ) R, g y = g (Δ t) → y = Δ t) ∧
      OriginalCornerAxisAnchor S g R E i G₀.chart ∧
      OriginalCornerAxisAnchor S g R E j G₁.chart ∧
      IsClosedEmbedding e ∧ e.Nullhomotopic ∧
      (∀ t : unitInterval, e (firstHalf t) = S (Γ t) ∧ e (secondHalf t) = g (Δ t)) ∧
      0 < η ∧ η ≤ 1/8 ∧ 8*η ≤ G₀.radius ∧ 8*η ≤ G₁.radius ∧
      IsOpen V ∧ frontier lens ⊆ V ∧ IsCompact (closure V) ∧
      ContMDiffOn planeModel JFour ∞ H V ∧
      (∀ z ∈ V, Injective (mfderiv planeModel JFour H z) ∧ JFour.IsInteriorPoint (H z)) ∧
      IsClosedEmbedding (fun z : closure V => H z.val) ∧ IsEmbedding (fun z : V => H z.val) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (diam t) = S (Γ t) ∧ H (upper t) = g (Δ t)) ∧
      let H₀ := originalPairCornerMap S g Γ Δ false G₀.chart
      let H₁ := originalPairCornerMap S g Γ Δ true G₁.chart
      EqOn H (H₀ ∘ sourceCornerHomeoZero.symm) (nativeCornerPatch false η) ∧
      EqOn H (H₁ ∘ sourceCornerHomeoOne.symm) (nativeCornerPatch true η) ∧
      ∃ (δ : ℝ) (P Q : Plane → X) (νS νD : ℝ → ℂ) (US UD : Set X)
        (eS : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
        (ΦS ΦD : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
        (WS WD : Set ℂ) (ρS ρD l u : ℝ),
        0 < δ ∧ δ ≤ η/8 ∧ l < η/4 ∧ 1-η/4 < u ∧ Ioo l u ⊆ Ioo (0 : ℝ) 1 ∧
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
        OriginalPairEdgeJetRead ΦD (g '' closedBall (0 : ℂ) R) true H₀ H₁ Q Δ νD η δ ∧
        lowerTwistWholeSheetProtection S g R ΦS ΦD ∧
          ∃ (χ : Lens ≃ₜ ClosedDisk) (D : C(ClosedDisk,X)) (F F' : C(Lens,X)),
            BoundaryComparison χ ∧
            (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ =
              e (retainedWhitneyCircleRead z)) ∧
            (∀ z : Lens, F z = D (χ z)) ∧ (∀ z : Lens, JFour.IsInteriorPoint (F' z)) ∧
            (∀ z : Lens, z.val ∈ frontier lens → F' z = F z) ∧
            ∃ (d : Plane → X) (W : Set Plane),
              ContMDiff planeModel JFour ∞ d ∧ (∀ z, JFour.IsInteriorPoint (d z)) ∧
              (∀ z ∈ lens, Injective (mfderiv planeModel JFour d z)) ∧
              IsOpen W ∧ frontier lens ⊆ W ∧ W ⊆ V ∧ EqOn d H W ∧
              IsEmbedding (fun z : W => d z.val) ∧
              (∀ t : unitInterval, d (diam t) = e (firstHalf t) ∧ d (upper t) = e (secondHalf t)) ∧
              (∀ t ∈ Icc (0 : ℝ) 1, d (diam t) = S (Γ t) ∧ d (upper t) = g (Δ t)) ∧
              let T : Set ℂ := planeCoordinates ⁻¹' lens
              ∃ (K : Set Plane) (γ : ℂ → X),
                IsCompact K ∧ frontier lens ⊆ interior K ∧ K ⊆ W ∧
                (∀ z ∈ K, γ (planeCoordinates.symm z) = d z ∧ γ (planeCoordinates.symm z) = H z) ∧
                EqOn (γ ∘ planeCoordinates.symm) H (interior K) ∧
                IsClosedEmbedding (fun z : K => γ (planeCoordinates.symm z.val)) ∧
                ContMDiff IPlane JFour ∞ γ ∧ (∀ z, JFour.IsInteriorPoint (γ z)) ∧
                (∀ z ∈ T, Injective (mfderiv IPlane JFour γ z)) ∧ NativeSelfTransverse γ T ∧
                selfTriples γ T = ∅ ∧
                (∀ z ∈ planeCoordinates ⁻¹' frontier lens, ∀ y ∈ T, γ z = γ y → z = y) ∧
                (selfPairs γ T).Finite ∧ ActualPairInvolution γ T ∧ (doublePointImages γ T).Finite ∧
                (selfPairs γ T ⊆
                  (planeCoordinates ⁻¹' interior lens) ×ˢ (planeCoordinates ⁻¹' interior lens)) ∧
                (∀ t : unitInterval, γ (planeCoordinates.symm (diam t)) = e (firstHalf t) ∧
                  γ (planeCoordinates.symm (upper t)) = e (secondHalf t)) ∧
                (∀ t ∈ Icc (0 : ℝ) 1, γ (planeCoordinates.symm (diam t)) = S (Γ t) ∧
                  γ (planeCoordinates.symm (upper t)) = g (Δ t)) ∧
                (∃ P : IsolatedDoublePointPacket γ T, ∀ k : P.representatives,
                  k.val.val.1 ∈ interior T ∧ k.val.val.2 ∈ interior T) ∧
                ∃ J : C(unitInterval × Lens,X),
                  (∀ z : Lens, J (0,z) = F' z ∧ J (1,z) = γ (planeCoordinates.symm z.val)) ∧
                  (∀ p, JFour.IsInteriorPoint (J p)) ∧
                  (∀ t (z : Lens), z.val ∈ frontier lens → J (t,z) = F' z) ∧
                  CleanOriginalEdgeClasses γ P false η ΦS (range S) (S ∘ eS.symm) (eS ∘ Γ) νS ∧
                  CleanOriginalEdgeClasses γ Q true η ΦD (g '' closedBall (0 : ℂ) R) g Δ νD ∧
                  (∀ t ∈ Ioo (originalJetLower η) (originalJetUpper η),
                    (mfderiv IPlane JFour (S ∘ eS.symm) (eS (Γ t))).range =
                      (mfderiv SphereModel JFour S (Γ t)).range) ∧
                  PureCornerDiskGerm G₀ γ P false η ∧ PureCornerDiskGerm G₁ γ P false η ∧
                  PureCornerDiskGerm G₀ γ Q true η ∧ PureCornerDiskGerm G₁ γ Q true η ∧
                  protectedOriginalLowerTwistRoom S Γ eS γ P K η δ ΦS νS
                    (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S)

end Poincare4D.ActualNativeWhitneyLowerTwistProtectedRoom
#print axioms Poincare4D.ActualNativeWhitneyLowerTwistProtectedRoom.nativeWhitneyProtectedAnchoredPairCollarTarget
#print axioms Poincare4D.ActualNativeWhitneyLowerTwistProtectedRoom.nativeWhitneyProtectedAnchoredPairDiskTarget
