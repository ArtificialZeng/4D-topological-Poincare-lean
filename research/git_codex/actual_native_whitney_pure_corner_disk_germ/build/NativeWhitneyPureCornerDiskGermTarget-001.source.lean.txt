import NativeWhitneyOriginalPairEdgeClassesTarget
import NativeWhitneyOriginalCornerColumnTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary loopCircle)
namespace Poincare4D.ActualNativeWhitneyPureCornerDiskGerm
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

/-- The full strict overlap of the selected central edge with its literal pure corner. -/
def originalPureCornerOverlap (rev : Bool) (η : ℝ) : Set ℝ :=
  if rev then Ioo (originalPureRightStart η) (originalJetUpper η)
  else Ioo (originalJetLower η) (originalPureLeftEnd η)

/-- The unchanged native corner representative in the same clean disk quotient. -/
def PureCornerDiskGerm {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ} {rev : Bool}
    (C : OriginalPairCornerData S g R Γ Δ rev) (β : ℂ → X) (P : Plane → X)
    (side : Bool) (η : ℝ) : Prop :=
  ∀ t ∈ originalPureCornerOverlap rev η,
    let z : Plane := (t,0)
    let F : Plane → ℂ := planeCoordinates.symm ∘ seamEdgeChart side
    let H := originalPairCornerMap S g Γ Δ rev C.chart
    let M := nativeStripCoords side ∘ seamToStrip rev
    let τ := seamTime rev t
    let p : Plane := if side then (0,τ) else (τ,0)
    let B := (mfderiv IPlane JFour β (F z)).range
    let v := originalNativeCornerColumn C p
    t ∈ Ioo (originalJetLower η) (originalJetUpper η) ∧
    (if rev then t ∈ Ioo (originalPureRightStart η) (1-η/2)
      else t ∈ Ioo (η/2) (originalPureLeftEnd η)) ∧
    τ ∈ Ioo 0 (8*η) ∧ 0 < seamScale rev t ∧ 0 < (seamScale rev t)⁻¹ ∧
    p ∈ ball (0 : ℝ) C.radius ×ˢ ball (0 : ℝ) C.radius ∧
    M z = p ∧ (seamCornerHomeo rev).symm (seamEdgeChart side z) = p ∧
    P =ᶠ[𝓝 z] H ∘ M ∧ (β ∘ F) =ᶠ[𝓝 z] H ∘ M ∧
    β (F z) = P z ∧ P z = H p ∧
    H p = (if side then g (Δ t) else S (Γ t)) ∧
    Bijective (mfderiv planeModel planeModel M z) ∧
    mfderiv planeModel JFour P z =
      (mfderiv planeModel JFour H p).comp (mfderiv planeModel planeModel M z) ∧
    B = (mfderiv planeModel JFour H p).range ∧ B.mkQ v ≠ 0 ∧
    (if side then v ∉ (mfderiv IPlane JFour g (Δ t)).range
      else B.mkQ v ∈ ((mfderiv SphereModel JFour S (Γ t)).range).map B.mkQ)

def nativeWhitneySelectedPureCornerDiskGermTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ)
    (G₀ : OriginalPairCornerData S g R Γ Δ false)
    (G₁ : OriginalPairCornerData S g R Γ Δ true)
    (β : ℂ → X) (P : Plane → X) (side : Bool) (η δ : ℝ)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (sheet : Set X) (d : ℂ → X) (γ ν : ℝ → ℂ),
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (∀ z, Injective (mfderiv SphereModel JFour S z)) →
    (∀ t ∈ Icc (0 : ℝ) 1, Δ t ∈ ball (0 : ℂ) R) →
    0 < η → η ≤ 1/8 → 8*η ≤ G₀.radius → 8*η ≤ G₁.radius → 0 < δ →
    let H₀ := originalPairCornerMap S g Γ Δ false G₀.chart
    let H₁ := originalPairCornerMap S g Γ Δ true G₁.chart
    OriginalPairEdgeJetRead Φ sheet side H₀ H₁ P γ ν η δ →
    CleanOriginalEdgeClasses β P side η Φ sheet d γ ν →
    PureCornerDiskGerm G₀ β P side η ∧ PureCornerDiskGerm G₁ β P side η

def nativeWhitneyOriginalPureCornerDiskGermTarget : Prop :=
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
                  PureCornerDiskGerm G₀ γ Q true η ∧ PureCornerDiskGerm G₁ γ Q true η

end Poincare4D.ActualNativeWhitneyPureCornerDiskGerm
#print axioms Poincare4D.ActualNativeWhitneyPureCornerDiskGerm.nativeWhitneySelectedPureCornerDiskGermTarget
#print axioms Poincare4D.ActualNativeWhitneyPureCornerDiskGerm.nativeWhitneyOriginalPureCornerDiskGermTarget
