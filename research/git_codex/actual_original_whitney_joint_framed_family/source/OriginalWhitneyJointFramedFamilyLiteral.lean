import OriginalWhitneyJointFramedFamilyTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
namespace Poincare4D.ActualOriginalWhitneyJointFramedFamily
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs sphereDoubleImages)
open ActualImmersionSelfPairs (doublePointImages NativeSelfTransverse tangentTransport selfPairs)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyTwistSphereReadRetained (correctedSphereRead correctedAddedHitGeometry)
open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell correctedMixedDisk)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection
  (Frontier complexLens frontierBase lowerFrontier upperFrontier circleFrontier sameSourceDiskHomeo)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualFiniteTripleExclusion (selfTriples)
open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm)

open ActualNativeWhitneyCapClosedCells (CapClosedCellFamily)
open ActualNativeWhitneyCapPuncturedSource (capPuncturedSource capPuncturedSourceProperty)
open ActualNativeWhitneySmoothBoundarySplice
  (signedSpliceBlendNonzero originalSpliceLeft originalSpliceMiddle originalSpliceRight
    signedSpliceNative originalSmoothSplice smoothSpliceFixedRegion originalFrontierSpliceHomotopy)
open ActualNativeWhitneySmoothSpliceTransport
  (selectedOriginalSmoothSplice correctedSmoothSpliceProperty correctedSpliceDisk correctedSpliceLift)
open ActualNativeWhitneySpliceTerminalTube (CorrectedContinuousFrameTube)
open ActualNativeWhitneyTwistNormalFrame (WhitneyContinuousNormalFrame)
open ActualNativeWhitneyTerminalTubeProtected (terminalTubeFirstRead)
open ActualNativeWhitneyTerminalTubeAfterReplacement (terminalTubeAfterReplacementProperty)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualWhitneyBoundaryFraming (ActualBoundarySection boundaryBase)
open ActualIntegerFramingObstruction (Punctured diskTrivialization integerWinding)

open DifferentialGeometry.Topology (loopCircle)
open Poincare4D.WhitneyBoundaryCircle
open ActualOriginalCleanBoundaryArcs (cleanArcPairProperty)
open WhiskeredWhitney
open ActualOriginalMatchedWhitneyCircle (matchedCircleForPairProperty)
open ActualOriginalPairCornerThickening
  (matchedCircleWithBothThickeningsForPairProperty originalNativeThickenedCornerAtProperty)
open ActualNativeStartData (sphereComplexCoordinates)
open CornerThickeningChart (D4 thickening)
open ActualOriginalResidualGroupLabels (retainedUnitWhiskers selectedResidualWhiskerClause)
open ActualSelectedSphereRelativeSelfCleaning (NativeSphereSelfTransverse)
open ActualOriginalCanonicalBoundaryJet ActualMarkedComparisonPhysicalRoom
open ActualOriginalBoundaryNonlinearAssembly ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark
open ActualOriginalMarkedBoundarySolidTorus ActualOriginalMarkedBoundaryIsolation
open ActualOriginalBoundaryIsolationAssembly ActualOriginalMarkedBoundaryPlacement
open ActualOriginalBoundaryPlacementAssembly ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalSameCapBoundaryFrame
open ActualOriginalSupportedWholeImageSDR ActualSupportedTwoStageSDR
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility ActualRealizedPlumbingCut ActualPlumbingCutPresentation
open ActualOriginalSupportedOverlap ActualSupportedCrossOverlapScaling ActualSupportedInnerEndpointCollars
open ActualOriginalFiniteSupportedKIsotopy ActualSupportedEndpointMatchingWindows
open ActualFootProductIsotopy ActualOriginalSupportedEndpointCollars
open ActualOriginalInteriorSelfPlumbing
open ActualOriginalClosedMixedPairs
open ActualOriginalFiniteMixedPlumbing
open ActualOriginalIsolatedMixedPlumbing (IsolatedMixedPlumbing)
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualThirdCoreTrack ActualPhaseLiftCompression
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalTorusCompactIncidence (unitTorus)
open ManifoldRelativeImmersion (IPlane JFour ICoord)


open ManifoldRelativeImmersion (RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualTruncatedThirdCoreIncidence (betaPt)

open ActualNativeCellCollapse
open ActualNativeNormalLinearization
open ActualCanonicalPatchRebuild
open ActualCanonicalResidualTubes
open ActualOriginalSourceGraph
open ActualOriginalPatchGluing
open ActualOriginalOpenNeighborhood
open ActualOriginalTubeWindows
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)


open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

open ActualOriginalBoundarySelfCleaning
open ActualOriginalFiniteSelfPlumbing
open ActualOriginalOpposingCleanRadius
open ActualOriginalCutOpposingSelfPlumbing
open ActualOriginalCutMixedSource
open ActualOriginalJointPlumbing
open ActualOriginalJointWholeSource
open ActualOriginalJointResidual
open ActualOriginalResidualBoundary
open ActualOriginalResidualNormalTubes
open ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition
open ActualOriginalPlumbingNormalLoop
open ActualOriginalFootProduct ActualOriginalFootCell ActualOriginalAttachingCollar ActualOriginalFiniteCollars ActualOriginalOpenWindows

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

open ActualOriginalSameCapCanonicalRealization
open ActualOriginalAnnularMarkedCollar ActualSameGProtectedAmbientCollar
open ActualOriginalProtectedAmbientCollar ActualProtectedMarkedWholeCut
open ActualOriginalProtectedMarkedWholeCut ActualProtectedRoundMarkedWholeCut ActualSameGMarkedRadialGauge

open ActualSameGProtectedNormalField ActualSameGProtectedAmbientCollar
open ActualSameGGlobalPushOff ActualRoundMarkerPullback ActualOriginalProtectedRoundMarkedWholeCut

open ActualFrameFromThickening ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy ActualDoublePointPlumbing

open ActualOriginalProtectedFieldEuler ActualSameGMixedHitContinuation

open ActualOriginalMixedHitApplication ActualMaskedTwoCapSphere ActualTwoCapCompressionSphere
open ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualExpandedSphereResidualLedger ActualCompressionCapPairing
open ActualFixedSheetTransverseStep


open ActualNativeChartGlobalSignBridge

def originalWhitneyJointFramedPairLiteralTarget : Prop :=
∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let jointClause (ι : Type)
        (_oX : DifferentialGeometry.ManifoldOrientation JFour (ieSet T (T.children 1 w).1) 4)
        (S : CellBoundary 3 → ieSet T (T.children 1 w).1)
        (g : ℂ → ieSet T (T.children 1 w).1) (R : ℝ)
        (E : ι ≃ expandedSphereHits S g R) (i j : ι) : Prop :=
    ∃ (D : ProtectedOriginalSignedBoundaryData S g R E i j)
      (C : CorrectedOriginalWhitneyData D),
      let d := correctedMixedDisk C
      let x := fun q : addedSource C.m => lowerTwistFitSource C.δ q.val
      (∀ t ∈ Icc (0 : ℝ) 1, D.Δ t ∈ ball (0 : ℂ) R) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : ℂ) R,
        g y = g (D.Δ t) → y = D.Δ t) ∧
      correctedSphereRead C ∧ correctedAddedHitGeometry C ∧
      (∀ side : Bool, EndpointCornerDiskGerm D.G₀ D.β side D.η) ∧
      (∀ side : Bool, EndpointCornerDiskGerm D.G₁ D.β side D.η) ∧
      (∀ side : Bool, signedSpliceBlendNonzero D.β side D.η
        (originalSpliceLeft D side) (originalSpliceMiddle D side) (originalSpliceRight D side)) ∧
      ∃ v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p)),
      selectedOriginalSmoothSplice D v ∧ correctedSmoothSpliceProperty C v ∧
      ∃ (s : addedSource C.m → CellBoundary 3) (h : ∀ q, S (s q) = d (x q))
        (V : addedSource C.m → Set (ieSet T (T.children 1 w).1))
        (P : ∀ q : addedSource C.m, AddedClosedMixedCell C q.val (s q) (h q) (V q)),
        let Q := ⋃ q, mixedCell (P q).plumbing
        (addedSource C.m).Finite ∧ Injective (d ∘ x) ∧
        Pairwise (fun q q' => Disjoint (mixedCell (P q).plumbing) (mixedCell (P q').plumbing)) ∧
        IsCompact Q ∧ Disjoint Q (d '' frontier complexLens ∪
          (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S)) ∧
        ∃ (O : Set ℂ) (β : ℂ → (ieSet T (T.children 1 w).1)),
          let feet := (Prod.fst '' selfPairs β complexLens) ∪
            (Prod.snd '' selfPairs β complexLens)
          IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ interior complexLens ∧
          RelativeReplacement d β O ∧ EqOn β d (closure O)ᶜ ∧
          (∀ z ∈ frontier complexLens, β =ᶠ[𝓝 z] d) ∧
          EqOn β D.β (frontier complexLens) ∧
          ContMDiff IPlane JFour ∞ β ∧
          (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β z)) ∧
          (∀ z ∈ complexLens, JFour.IsInteriorPoint (β z)) ∧
          NativeSelfTransverse β complexLens ∧ selfTriples β complexLens = ∅ ∧
          (selfPairs β complexLens).Finite ∧
          (doublePointImages β complexLens).Finite ∧ feet.Finite ∧ feet ⊆ interior complexLens ∧
          (∀ z ∈ frontier complexLens, ∀ y ∈ complexLens, β z = β y → z = y) ∧
          MapsTo β (closure O) Qᶜ ∧
          MapsTo β (closure O)
            (Q ∪ (g '' sphere (0 : ℂ) R ∪ doublePointImages g (closedBall (0 : ℂ) R)))ᶜ ∧
          (∀ z ∈ interior complexLens, β z ∈ g '' closedBall (0 : ℂ) R → z ∈ O) ∧
          (∀ q, complexLens ∩ β ⁻¹' mixedCell (P q).plumbing =
            closedBall (x q) (P q).plumbing.plumbing.radius ∧
            β '' complexLens ∩ mixedCell (P q).plumbing =
              d '' complexLens ∩ mixedCell (P q).plumbing) ∧
          PlaneMixedSurjectiveOn β g (interior complexLens ×ˢ closedBall (0 : ℂ) R) ∧
          (∀ z ∈ interior complexLens, ∀ y ∈ closedBall (0 : ℂ) R, ∀ hg : g y = β z,
            IsCompl (mfderiv IPlane JFour β z).range
              (((tangentTransport hg).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) ∧
          {p : ℂ × ℂ | p.1 ∈ interior complexLens ∧
            p.2 ∈ closedBall (0 : ℂ) R ∧ β p.1 = g p.2}.Finite ∧
          Disjoint (β '' interior complexLens) (g '' sphere (0 : ℂ) R) ∧
          Disjoint (β '' interior complexLens) (doublePointImages g (closedBall (0 : ℂ) R)) ∧
          (∀ z ∈ interior complexLens, ∀ y ∈ closedBall (0 : ℂ) R, β z = g y →
            y ∈ ball (0 : ℂ) R ∧
            (∀ y' ∈ closedBall (0 : ℂ) R, g y' = g y → y' = y) ∧
            (∀ z' ∈ complexLens, β z' = β z → z' = z)) ∧
          {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S}.Finite ∧
          Disjoint (β '' interior complexLens) (range S ∩ (g '' closedBall (0 : ℂ) R)) ∧
          ∃ N : CapClosedCellFamily β g R Q,
            capPuncturedSourceProperty N ∧
            let dₘ := correctedSpliceDisk C
            let e := sameSourceDiskHomeo D.χ
            let p := circleFrontier D.χ D.comparison
            let mark := fun a : Frontier =>
              (⟨frontierBase a,Submodule.Quotient.mk (correctedSpliceLift C v 1 a)⟩ :
                NormalTotal dₘ complexLens)
            ∃ loop : C(Circle,Punctured),
              (∀ u, (loop u).val = (diskTrivialization C.coordinates (mark (p u))).2) ∧
              C.newLoop.Homotopic loop ∧ integerWinding loop = 0 ∧
              ∃ (boundary : ActualBoundarySection dₘ complexLens e)
                (w : ∀ z : complexLens, DiskNormalQuotient dₘ z),
                (∀ u, (⟨boundaryBase e u,boundary.value u⟩ : NormalTotal dₘ complexLens) = mark (p u)) ∧
                Continuous (fun z : complexLens => (⟨z,w z⟩ : NormalTotal dₘ complexLens)) ∧
                (∀ z, w z ≠ 0) ∧ (∀ u, w (boundaryBase e u) = boundary.value u) ∧
                (∀ a : Frontier, (⟨frontierBase a,w (frontierBase a)⟩ :
                  NormalTotal dₘ complexLens) = mark a) ∧
                ∃ (F : WhitneyContinuousNormalFrame C.coordinates w)
                  (Pₜ : CorrectedContinuousFrameTube C w F),
                  (∀ z, F.fiber z 1 = w z) ∧
                  (∀ z, 0 < LinearMap.det (F.complexChange z : ℂ →ₗ[ℝ] ℂ)) ∧
                  (∀ a : Frontier, (⟨frontierBase a,F.fiber (frontierBase a) 1⟩ :
                    NormalTotal dₘ complexLens) = mark a) ∧
                  terminalTubeFirstRead v Pₜ ∧ terminalTubeAfterReplacementProperty v Pₜ β O Q
    let cornerClause (ι : Type) (S : CellBoundary 3 → ieSet T (T.children 1 w).1)
        (g : ℂ → ieSet T (T.children 1 w).1) (R : ℝ)
        (E : ι ≃ expandedSphereHits S g R) (i : ι)
        (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) : Prop :=
      let p := (E i).val.1
      let y : ℂ := (E i).val.2
      let A := S ∘ Γ
      let B := g ∘ Δ
      let κ := DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ p
      ∃ (c₀ c : PartialDiffeomorph JFour 𝓘(ℝ,E2 × E2) (ieSet T (T.children 1 w).1) (E2 × E2) ∞) (r : ℝ),
        S p ∈ c.source ∧ c (S p) = 0 ∧
        c.source ⊆ c₀.source ∧ c.target ⊆ c₀.target ∧
        (c : ieSet T (T.children 1 w).1 → E2 × E2) = c₀ ∧ (c.symm : E2 × E2 → ieSet T (T.children 1 w).1) = c₀.symm ∧
        0 < r ∧ c.target = ball (0 : E2) r ×ˢ ball (0 : E2) r ∧
        (∀ u ∈ ball (0 : E2) r,
          y + sphereComplexCoordinates u ∈ closedBall (0 : ℂ) R ∧
          g (y + sphereComplexCoordinates u) ∈ c.source ∧
          c (g (y + sphereComplexCoordinates u)) = (u,0) ∧
          (u,0) ∈ c.target ∧ c.symm (u,0) = g (y + sphereComplexCoordinates u)) ∧
        (∀ v ∈ ball (0 : E2) r,
          κ p + v ∈ κ.target ∧ S (κ.symm (κ p + v)) ∈ c.source ∧
          c (S (κ.symm (κ p + v))) = (0,v) ∧
          (0,v) ∈ c.target ∧ c.symm (0,v) = S (κ.symm (κ p + v))) ∧
        (∀ x ∈ c.source, (x ∈ range S ↔ (c x).1 = 0) ∧
          (x ∈ g '' closedBall (0 : ℂ) R ↔ (c x).2 = 0)) ∧
        let α : ℝ → E2 := fun s => (c (A s)).2
        let β : ℝ → E2 := fun t => (c (B t)).1
        let H : ℝ × ℝ → ieSet T (T.children 1 w).1 := fun z => c.symm (β z.2, α z.1)
        ∃ ε : ℝ, 0 < ε ∧
          let interval := ball (0:ℝ) ε
          α 0 = 0 ∧ β 0 = 0 ∧
          ContDiffOn ℝ ∞ α interval ∧ ContDiffOn ℝ ∞ β interval ∧
          InjOn α interval ∧ InjOn β interval ∧
          (∀ t ∈ interval, fderiv ℝ α t (1:ℝ) ≠ 0 ∧ fderiv ℝ β t (1:ℝ) ≠ 0) ∧
          (∀ t ∈ interval, A t ∈ c.source ∧ B t ∈ c.source ∧ Δ t ∈ ball (0:ℂ) R ∧
            c (A t) = (0,α t) ∧ c (B t) = (β t,0)) ∧
          ContMDiffOn 𝓘(ℝ,ℝ × ℝ) JFour ∞ H (interval ×ˢ interval) ∧
          InjOn H (interval ×ˢ interval) ∧
          (∀ t ∈ interval, H (t,0) = A t ∧ H (0,t) = B t) ∧
          (∀ z ∈ interval ×ˢ interval,
            H z ∈ c.source ∧ c (H z) = (β z.2,α z.1) ∧
            (H z ∈ range S ↔ z.2 = 0) ∧
            (H z ∈ g '' closedBall (0 : ℂ) R ↔ z.1 = 0)) ∧
          ∀ z ∈ interval ×ˢ interval,
            ∃ P : PartialDiffeomorph 𝓘(ℝ,D4) 𝓘(ℝ,E2 × E2) D4 (E2 × E2) ∞,
              (z,0) ∈ P.source ∧ P.source ⊆ Prod.fst ⁻¹' (interval ×ˢ interval) ∧
              (P : D4 → E2 × E2) = thickening α β z ∧
              (∀ y : ℝ × ℝ, P (y,0) = (β y.2, α y.1)) ∧
              let Ψ := c.trans P.symm
              H z ∈ Ψ.source ∧ Ψ (H z) = (z,0) ∧ (z,0) ∈ Ψ.target ∧ Ψ.symm (z,0) = H z ∧
              (∀ y, (y,0) ∈ P.source →
                H y ∈ Ψ.source ∧ Ψ (H y) = (y,0) ∧ (y,0) ∈ Ψ.target ∧ Ψ.symm (y,0) = H y) ∧
              ∀ x ∈ Ψ.source, (Ψ x).2 = 0 ↔ ∃ y, (y,0) ∈ P.source ∧ x = H y
    let pairClause (corners : Bool) (ι : Type) (S : CellBoundary 3 → ieSet T (T.children 1 w).1)
        (g : ℂ → ieSet T (T.children 1 w).1) (R : ℝ)
        (E : ι ≃ expandedSphereHits S g R) (i j : ι) : Prop :=
      let badSphere : Set (CellBoundary 3) :=
        Prod.fst '' {z : CellBoundary 3 × CellBoundary 3 | z.1 ≠ z.2 ∧ S z.1 = S z.2} ∪
        (fun k : ι => (E k).val.1) '' {k | k ≠ i ∧ k ≠ j}
      let badDisk : Set (closedBall (0:ℂ) R) :=
        Prod.fst '' {z : closedBall (0:ℂ) R × closedBall (0:ℂ) R |
          z.1 ≠ z.2 ∧ g (z.1:ℂ) = g (z.2:ℂ)} ∪
        (fun k : ι => (E k).val.2) '' {k | k ≠ i ∧ k ≠ j}
      ∃ (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ),
        Γ 0 = (E i).val.1 ∧ Γ 1 = (E j).val.1 ∧
        Δ 0 = (E i).val.2.val ∧ Δ 1 = (E j).val.2.val ∧
        Injective Γ ∧ Injective Δ ∧
        ContDiff ℝ ∞ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) ∧
        ContDiff ℝ ∞ Δ ∧
        (∀ t : ℝ, deriv (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
        (∀ t : ℝ, deriv Δ t ≠ 0) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          Γ t ∉ badSphere ∧ Δ t ∈ ball (0:ℂ) R ∧ Δ t ∉ Subtype.val '' badDisk) ∧
        InjOn (S ∘ Γ) (Icc (0:ℝ) 1) ∧ InjOn (g ∘ Δ) (Icc (0:ℝ) 1) ∧
        (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
          S (Γ s) = g (Δ t) ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) ∧
        let A := S ∘ Γ
        let B := g ∘ Δ
        ContMDiff 𝓘(ℝ,ℝ) JFour ∞ A ∧ ContMDiff 𝓘(ℝ,ℝ) JFour ∞ B ∧
        (∀ t ∈ Icc (0:ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour A t (1:ℝ) ≠ 0) ∧
        (∀ t ∈ Icc (0:ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour B t (1:ℝ) ≠ 0) ∧
        ∃ e : C(loopCircle, ieSet T (T.children 1 w).1), IsClosedEmbedding e ∧
          (∀ s : unitInterval, e (firstHalf s) = A (s : ℝ)) ∧
          (∀ s : unitInterval, e (secondHalf s) = B (s : ℝ)) ∧
          Set.range e =
            Set.range (fun s : unitInterval => A (s : ℝ)) ∪
            Set.range (fun s : unitInterval => B (s : ℝ)) ∧
          (∀ t ∈ Icc (0 : ℝ) (1/2), e (t : loopCircle) = A (2*t)) ∧
          (∀ t ∈ Icc (1/2 : ℝ) 1, e (t : loopCircle) = B (2-2*t)) ∧
          ContMDiffOn 𝓘(ℝ,ℝ) JFour ∞
            (fun t : ℝ => e (t : loopCircle)) (Ioo (0 : ℝ) (1/2)) ∧
          ContMDiffOn 𝓘(ℝ,ℝ) JFour ∞
            (fun t : ℝ => e (t : loopCircle)) (Ioo (1/2 : ℝ) 1) ∧
          (∀ t ∈ Ioo (0 : ℝ) (1/2),
            mfderiv 𝓘(ℝ,ℝ) JFour
              (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0) ∧
          (∀ t ∈ Ioo (1/2 : ℝ) 1,
            mfderiv 𝓘(ℝ,ℝ) JFour
              (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0) ∧
          if corners then
            e.Nullhomotopic ∧
            ∃ (h0 : A 0 = B 0) (h1 : A 1 = B 1),
              LinearIndependent ℝ ![
                tangentTransport h0 (mfderiv 𝓘(ℝ,ℝ) JFour A 0 (1:ℝ)),
                mfderiv 𝓘(ℝ,ℝ) JFour B 0 (1:ℝ)] ∧
              LinearIndependent ℝ ![
                tangentTransport h1 (mfderiv 𝓘(ℝ,ℝ) JFour A 1 (1:ℝ)),
                mfderiv 𝓘(ℝ,ℝ) JFour B 1 (1:ℝ)] ∧
              cornerClause ι S g R E i Γ Δ ∧
              cornerClause ι S g R E j (fun t => Γ (1-t)) (fun t => Δ (1-t))
          else e.Nullhomotopic
    ∃ F g : ℂ → ieSet T (T.children 1 w).1,
      (letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let z0 := (originalDiskGluing T w (originalHit T w) : ℂ)
    let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
    let neg := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
    let E := c.toPartialEquiv '' unitTorus
    Continuous F ∧
    (∀ y, F (originalDiskGluing T w y) = truncC3Map T w y) ∧
    range F = range (truncC3Map T w) ∧
    ContMDiff IPlane JFour ∞ g ∧
    (∀ z ∈ (OriginalExpandedDisk T w : Set ℂ), Injective (mfderiv IPlane JFour g z)) ∧
    (∀ z, JFour.IsInteriorPoint (g z)) ∧ Continuous g ∧
    ∃ r : ℝ, 0<r ∧ closedBall z0 r ⊆ ball 0 R ∧
      (g =ᶠ[𝓝 z0] F) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ ball 0 (3*R) ∧
        (∀ z, z∉C → g =ᶠ[𝓝 z] F) ∧
        ∃ H : ContinuousMap (unitInterval × ℂ) (ieSet T (T.children 1 w).1),
          (∀ z, H (0,z)=F z ∧ H (1,z)=g z) ∧
          (∀ t z, z∈closedBall z0 r → H (t,z)=F z) ∧
          (∀ t z, z∉ball 0 (3*R) → H (t,z)=F z) ∧
          (∀ t z, z∈(OriginalExpandedDisk T w : Set ℂ) → (H (t,z)∈E ↔ z=z0)) ∧
          (∀ t, OriginalSingleTorusIncidence c (crossingAngles neg).1
            (-(crossingAngles neg).2)
            (fun y : OriginalExpandedDisk T w => H (t,(y:ℂ)))
            (originalDiskGluing T w (originalHit T w))) ∧
          OriginalSingleTorusIncidence c (crossingAngles neg).1
            (-(crossingAngles neg).2)
            (fun y : OriginalExpandedDisk T w => g (y:ℂ))
            (originalDiskGluing T w (originalHit T w)) ∧
          ∃ ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w),
            (1/8,7/36)∈ψ.source ∧
            ψ (1/8,7/36)=originalDiskGluing T w (originalHit T w) ∧
            (∀ x∈ψ.source, 0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
              (ψ x:ℂ)=originalSourceCollar (T.kinkCount 2 w) neg x) ∧
            0 < sourcePlaneDet
              (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (1,0))
              (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (0,1)) ∧
            (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => g y) ψ
              =ᶠ[𝓝 nativeCrossing] nativeTrack c neg) ∧
            MDifferentiableAt 𝓘(ℝ,E2) JFour
              (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => g y) ψ) nativeCrossing ∧
            NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
              (originalTorusPatch c (crossingAngles neg).1 (-(crossingAngles neg).2))
              (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => g y) ψ) 0 nativeCrossing) ∧
      NativeSelfTransverse g (OriginalExpandedDisk T w : Set ℂ) ∧
      selfTriples g (OriginalExpandedDisk T w : Set ℂ)=∅ ∧
      (selfPairs g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      ActualPairInvolution g (OriginalExpandedDisk T w : Set ℂ) ∧
      (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
      ∃ oX : DifferentialGeometry.ManifoldOrientation JFour (ieSet T (T.children 1 w).1) 4,
      (letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let β := betaPt (T.sign 1 v j)
  ∃ (d0 cap : ℂ → ieSet T v) (a : ℝ),
    0 < a ∧ a < TorusNeighborhood.collarWidth/2 ∧ a < 1 ∧
    ContMDiff IPlane JFour ∞ d0 ∧
    (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d0 z)) ∧
    ContMDiff IPlane JFour ∞ cap ∧
    (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour cap z)) ∧
    (∀ z:ℂ, JFour.IsInteriorPoint (cap z)) ∧
    NativeSelfTransverse cap (closedBall (0:ℂ) 1) ∧
    selfTriples cap (closedBall (0:ℂ) 1)=∅ ∧
    (selfPairs cap (closedBall (0:ℂ) 1)).Finite ∧
    ActualPairInvolution cap (closedBall (0:ℂ) 1) ∧
    (doublePointImages cap (closedBall (0:ℂ) 1)).Finite ∧
    RelativeReplacement d0 cap (ball (0:ℂ) (1-a/2)) ∧
    (∀ z:ℂ, |‖z‖-1|<a/2 →
      d0 z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)) ∧
      cap z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
    InjOn cap (compactSourceCollar (a/4)) ∧
    (∀ z:Circle, fVal T v (cap (z:ℂ)) =
      TorusNeighborhood.innerTorPoint T v j (z,β)) ∧
    (∀ z:ℂ, |‖z‖-1|<a/2 → ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ)) ∧
    (∀ z:ℂ, 1-a≤‖z‖ → ‖z‖≤1 → ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ)) ∧
    Disjoint (cap '' closedBall (0:ℂ) 1)
      (g '' sphere (0:ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w))) ∧
    {z:ℂ | z∈closedBall (0:ℂ) 1 ∧ cap z∈g '' (OriginalExpandedDisk T w : Set ℂ)}.Finite ∧
    {p : ℂ × ℂ | p.1∈closedBall (0:ℂ) 1 ∧ p.2∈(OriginalExpandedDisk T w : Set ℂ) ∧
      cap p.1 = g p.2}.Finite ∧
    PlaneMixedSurjectiveOn cap g (closedBall (0:ℂ) 1 ×ˢ (OriginalExpandedDisk T w : Set ℂ)) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ), ∀ h : g y=cap x,
      IsCompl (mfderiv IPlane JFour cap x).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) ∧
    ActualFixedSheetTransverseStep.NativeMixedSurjectiveOn cap
      (g ∘ (fun p : DifferentialGeometry.Topology.CellBoundary 3 =>
        ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) • CompressionSphere.sxy p))
      (closedBall (0:ℂ) 1 ×ˢ univ) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ x'∈closedBall (0:ℂ) 1,
      ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
        x≠x' → cap x=cap x' → cap x=g y → False)
 ∧
    Disjoint (cap '' closedBall (0:ℂ) 1) (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
      ∀ y'∈(OriginalExpandedDisk T w : Set ℂ), y≠y' → g y=g y' → cap x=g y → False)
 ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
      ∀ _h : cap x=g y, Nonempty (IsolatedMixedPlumbing cap g (closedBall (0:ℂ) 1)
        (OriginalExpandedDisk T w : Set ℂ) x y (cap x))) ∧
    Injective (fun z : {z : ℂ × ℂ // z.1∈closedBall (0:ℂ) 1 ∧
      z.2∈(OriginalExpandedDisk T w : Set ℂ) ∧ cap z.1=g z.2} => cap z.val.1)
 ∧
    ∃ Q : FiniteMixedPlumbingFamily cap g (closedBall (0:ℂ) 1)
      (OriginalExpandedDisk T w : Set ℂ),
      (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
        Nonempty (ClosedMixedPairRecognition (Q.localData p))) ∧
      InteriorSelfPlumbingOn cap (closedBall (0:ℂ) 1) ∧
      BoundarySelfClean cap ∧ FullSelfPlumbingOn cap (closedBall (0:ℂ) 1) ∧
      Nonempty (FiniteSelfPlumbingFamily cap g (closedBall (0:ℂ) 1)
        (OriginalExpandedDisk T w : Set ℂ) Q) ∧
      ∃ r : ℝ, FiniteKinkPorts.outerRadius (T.kinkCount 2 w)<r ∧
        r<(1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w) ∧
        (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
          ‖p.val.2‖<r) ∧ CutBoundaryClean g r (OriginalExpandedDisk T w : Set ℂ) ∧
        Nonempty (FiniteSelfAvoidingAtlas g (closedBall (0:ℂ) r)
          ((cap '' closedBall (0:ℂ) 1)∪
            ⋃ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
              mixedCell (Q.localData p))) ∧
        ∃ Qc : FiniteMixedPlumbingFamily cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
          (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
            Nonempty (ClosedMixedPairRecognition (Qc.localData p))) ∧
          (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
            closedBall p.val.2 (Qc.localData p).plumbing.radius⊆interior (closedBall (0:ℂ) r)) ∧
          {p : ℂ × ℂ | p.1∈closedBall (0:ℂ) 1 ∧
            p.2∈(OriginalExpandedDisk T w : Set ℂ) ∧ cap p.1=g p.2}=
          {p : ℂ × ℂ | p.1∈closedBall (0:ℂ) 1 ∧
            p.2∈closedBall (0:ℂ) r ∧ cap p.1=g p.2} ∧
          ∃ J : JointFinitePlumbing cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
            ∃ Jc : JointFinitePlumbing cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r),
              Jc.mixed=J.mixed ∧ Jc.opposingSelf=J.opposingSelf ∧
              (∀ q, Disjoint (Jc.capSelf.localData q).localData.neighborhood
                (g '' closedBall (0:ℂ) r)) ∧ WholeSourceRecognition Jc ∧ ResidualEmbedded Jc ∧ ResidualSourceBoundary Jc ∧ ResidualModelBoundary Jc ∧
              ∃ D : ResidualTubePair cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r) Jc, AllAnnularOverlaps D ∧ AllOriginalNormalTransitions D ∧ AllOriginalFootLoops D ∧ AllOriginalFootProducts D ∧ AllOriginalFootCells D ∧ AllOriginalAttachingCollars D ∧
              ∃ B : ∀ i,BranchPacket D i,∃ H : SeparatedOriginalCollars D B,∃ _W : FiniteAttachingWindows D B H,∃ L : WindowLocalizedResidualTubes D B H,∃ N : PhysicalOpenNeighborhood D B H L,∃ G : MarkedPatchGluing D B H L N,∃ R : SourceImageRealization D B H L N G,∃ K : OriginalCanonicalTubePair D B H L N G R,∃ _P : CanonicalPatchRebuild D B H L N G R K,AllOriginalNativeLinearizations D B ∧ Nonempty (AllOriginalCrossCollapses D B H L) ∧ AllOriginalKFootIsotopies D B ∧
                ∃ Qiso : ∀ i, OriginalKFootBranch (branchBundle D i (B i)),
                  ∃ A : SupportedKTubePair D B H Qiso,
                    AllOriginalSupportedEndpointCollars D B H Qiso
                      A.aggregate A.capRoom A.opposingRoom ∧
                    ∃ E : ∀ i, OriginalSupportedEndpointCollar D B H Qiso
                        A.aggregate A.capRoom A.opposingRoom i,
                      ∃ M : SupportedEndpointMatchingWindows D B H Qiso
                          A.aggregate A.capRoom A.opposingRoom E (fun i => (E i).eps) (fun i => (E i).eta),
                        Nonempty (SupportedOverlapLocalization D B H Qiso A.aggregate A.capRoom
                          A.opposingRoom E (fun i => (E i).eps) (fun i => (E i).eta) M) ∧
                        ∃ Cx : AllOriginalCrossCollapses D B H L,
                          ∃ Cs : SupportedCrossOverlapScaling D B H L Cx Qiso A.aggregate
                              A.capRoom A.opposingRoom E,
                            Nonempty (SupportedInnerEndpointCollars D B H Qiso A.aggregate
                              A.capRoom A.opposingRoom E (crossEpsBound D B H L Cx)
                              (crossEtaBound D B H L Cx) Cs.matching Cs.localization) ∧
                            Nonempty (SupportedTwoStageSDR 1 r D B H L Cx Qiso A.aggregate
                              A.capRoom A.opposingRoom E Cs) ∧
                            ∃ sdr : SupportedTwoStageSDR 1 r D B H L Cx Qiso A.aggregate
                                A.capRoom A.opposingRoom E Cs,
                              ∃ Pcap : IsolatedDoublePointPacket cap (closedBall (0:ℂ) 1),
                                ∃ Gcap : CompatiblePlumbingData cap (closedBall (0:ℂ) 1) Pcap,
                                  (∀ rmax : ℝ, 0 < rmax →
                                    ∃ (aCut rCut : ℝ) (haCut : CutRadius Gcap aCut),
                                      0 < rCut ∧ rCut < min rmax Gcap.rho ∧
                                      ∃ Rc : RealizedCut Gcap aCut rCut haCut,
                                        Set.range Rc.realization ⊆
                                          ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                            sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho) ∧
                                  (let aOriginal := a
                                   let C : Set ℂ := closedBall (0:ℂ) r
                                   let P := Pcap
                                   let G := Gcap
                                   let U : Set _ := (ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                    sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho)
                                   let c := ieMarkedChart T v hT j
                                   let β : ℂ := (β:ℂ)
                                   let Qmix : FiniteMixedPlumbingFamily cap g disk C := Qc
                                   let a := a/2
                                   ∃ ε > 0, ∃ N : ∀ k : BranchLabel P,
      SourceNormalization (branchChange G k) (originalRoom G) ε,
      ∃ Z : GlobalNormalization G ε N, ∃ G' : CompatiblePlumbingData cap disk P,
      G'.H = finalMap Z ∧ G'.jets.free.H = finalMap Z ∧
      G'.Omega = G.Omega ∩ G.jets.free.Omega ∧
      G'.jets.free.Omega = G.Omega ∩ G.jets.free.Omega ∧
      G'.rho = min G.rho (ε/2) ∧ G'.jets.free.rho = min G.rho (ε/2) ∧
      G'.delta = min G.delta (ε/2) ∧ G'.jets.rooms = G.jets.rooms ∧
      (∀ i, (G'.jets.left i).change = canonicalChange
        (decide (normalDet (G.jets.left i).change < 0))) ∧
      (∀ i, (G'.jets.right i).change = canonicalChange
        (decide (normalDet (G.jets.left i).change < 0))) ∧
      (∀ i, plumbingTransition (G'.jets.left i).change (G'.jets.right i).change =
        KinkyPlumbing.signedSwap (decide (normalDet (G.jets.left i).change < 0))) ∧
      (∀ z ∈ frontier disk, ∀ w : ℂ, G'.H (z,w) = G.H (z,w)) ∧
      (∀ rmax > 0, ∃ (a r : ℝ) (ha : CutRadius G' a),
        0 < r ∧ r < min rmax G'.rho ∧ ∃ Rc : RealizedCut G' a r ha, Set.range Rc.realization ⊆ U) ∧
      (∀ M : MarkedBoundaryFrame cap c β, ∃ D : NormalizedMarkedComparison cap P G' c β M,
        ∀ (u : Circle) (w : ℂ), D.transition u w =
          (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0) (0,w)).2) ∧
      (∀ (S : MarkedBoundarySolidTorus cap c β a)
        (R : MarkedBoundaryRefinement cap g C c β a S),
        ∃ Dov : SameGMarkedOverlap cap g C P G' c β a S R U,
          Nonempty (ActualSameGAnnularJetRoom.SameGAnnularJetRoom cap g C P G' c β a S R U Dov) ∧
          (∃ B : ProtectedAmbientCollar Dov,
            letI : Fintype P.representatives := P.representatives_finite.fintype
            let n := Fintype.card P.representatives
            let κ : P.representatives ≃ Fin n := Fintype.equivFin P.representatives
            let sign : Fin n → Bool := fun k =>
              decide (normalDet (G.jets.left (κ.symm k)).change < 0)
            (∀ rmax : ℝ, 0 < rmax →
              ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut),
                0 < rCut ∧ rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
                ∃ Rc : RealizedCut G' aCut rCut haCut,
                  Nonempty (ProtectedMarkedWholeCutData Dov B n κ sign aCut rCut haCut Rc)) ∧
            ∃ W : SameGMarkedRadialGauge Dov,(∀ rmax : ℝ, 0 < rmax →
              ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut),
                0 < rCut ∧ rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
                ∃ Rc : RealizedCut G' aCut rCut haCut,
                  Nonempty (ProtectedRoundMarkedWholeCutData Dov B W n κ sign aCut rCut haCut Rc)) ∧
            (∀ rmax : ℝ, 0 < rmax →
              ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut) (hrCut : 0 < rCut),
                rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
                ∃ Rc : RealizedCut G' aCut rCut haCut,
                  ∃ Q : ProtectedRoundMarkedWholeCutData Dov B W n κ sign aCut rCut haCut Rc,
                    ∀ (M : MarkedBoundaryFrame cap c β)
                      (D : NormalizedMarkedComparison cap P G' c β M),
                      Nonempty (RoundMarkerPullbackData Q hrCut D)))) ∧
      (letI : Fintype P.representatives := P.representatives_finite.fintype
       let n := Fintype.card P.representatives
       let κ : P.representatives ≃ Fin n := Fintype.equivFin P.representatives
       let sign : Fin n → Bool := fun k =>
         decide (normalDet (G.jets.left (κ.symm k)).change < 0)
       ∀ rmax : ℝ, 0 < rmax →
         ∃ (aCut rCut : ℝ) (haCut : CutRadius G' aCut),
           0 < rCut ∧ rCut < min rmax G'.rho ∧ rCut/2 < aCut ∧
           ∃ Rc : RealizedCut G' aCut rCut haCut,
             Set.range Rc.realization ⊆ U ∧
             Nonempty (UnitWholeOuterMarkData cap P G' aCut rCut haCut n κ sign Rc)) ∧
      (∃ E : SameGGlobalPushOffData G',
        (∀ delta ∈ ball (0 : ℂ) E.epsilon, ∀ u ∈ disk, G'.H (u,delta) ∈ U) ∧
        ∀ (S : MarkedBoundarySolidTorus cap c β a)
          (R : MarkedBoundaryRefinement cap g C c β a S)
          (Dov : SameGMarkedOverlap cap g C P G' c β a S R U)
          (B : ProtectedAmbientCollar Dov) (M : MarkedBoundaryFrame cap c β)
          (D : NormalizedMarkedComparison cap P G' c β M),
          ∃ L : SameGProtectedNormalFieldData Dov B M D E,
            ∀ u ∈ disk, G'.H (u,L.h u) ∈ U) ∧
      (∀ caller : ℝ, 0<caller →
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      IsCompact (tsupport χ) ∧ tsupport χ ⊆ (interior sourceDisk ∩ G'.Omega) \ (protectedSource aOriginal) ∧
      (∀ p : MixedPairs cap g sourceDisk (closedBall (0:ℂ) r), χ =ᶠ[𝓝 p.val.1] fun _ => 1) ∧
      ∃ V : Set ℂ, IsOpen V ∧ (protectedSource aOriginal) ⊆ V ∧ EqOn χ (fun _ => 0) V ∧
      ∃ ε : ℝ, ∃ hε : 0 < ε, ε < min caller G'.rho ∧
      ContMDiffOn (IPlane.prod IPlane) JFour ∞
        (fun p : ℂ × ℂ => maskedParallel G' χ p.2 p.1)
        (univ ×ˢ ball (0 : ℂ) ε) ∧
      ∃ e : ∀ v : ball (0 : ℂ) ε,
        MixedPairs cap g sourceDisk (closedBall (0:ℂ) r) ≃
          MixedPairs (maskedParallel G' χ v.val) g sourceDisk (closedBall (0:ℂ) r),
        ∃ mu : cutIndex cap g r → ℤ,
        (∀ j,mu j=1 ∨ mu j= -1) ∧
        ((let v0 : ball (0 : ℂ) ε := ⟨0, mem_ball_self hε⟩
         ∀ p, (e v0 p).val = p.val) ∧
        Continuous (fun p : ball (0 : ℂ) ε × MixedPairs cap g sourceDisk (closedBall (0:ℂ) r) =>
          (e p.1 p.2).val) ∧
        (∀ (v : ball (0 : ℂ) ε) (p : MixedPairs cap g sourceDisk (closedBall (0:ℂ) r)),
          χ (e v p).val.1 = 1 ∧
          (e v p).val.1 ∈ interior sourceDisk ∧
          (e v p).val.2 ∈ interior (closedBall (0:ℂ) r) ∧
          dist (e v p).val.1 p.val.1 < (Qmix.localData p).plumbing.radius / 2 ∧
          dist (e v p).val.2 p.val.2 < (Qmix.localData p).plumbing.radius / 2 ∧
          maskedParallel G' χ v.val (e v p).val.1 ∈ (Qmix.localData p).neighborhood) ∧
        (∀ (v w : ball (0 : ℂ) ε) (p q : MixedPairs cap g sourceDisk (closedBall (0:ℂ) r)),
          maskedParallel G' χ v.val (e v p).val.1 =
            maskedParallel G' χ w.val (e w q).val.1 → p = q ∧ v = w) ∧
        (∀ v : ball (0 : ℂ) ε,
          ContMDiff IPlane JFour ∞ (maskedParallel G' χ v.val) ∧
          (∀ z ∈ sourceDisk, Injective
            (mfderiv IPlane JFour (maskedParallel G' χ v.val) z)) ∧
          PlaneMixedSurjectiveOn (maskedParallel G' χ v.val) g (sourceDisk ×ˢ (closedBall (0:ℂ) r)) ∧
          maskedParallel G' χ v.val '' sourceDisk ⊆ U ∧
          (∀ z ∈ V, maskedParallel G' χ v.val =ᶠ[𝓝 z] cap) ∧
          ∃ H : C(unitInterval × ℂ, (ieSet T (T.children 1 w).1)),
            (∀ z, H (0,z) = cap z ∧ H (1,z) = maskedParallel G' χ v.val z) ∧
            (∀ t z, H (t,z) = maskedParallel G' χ ((t : ℝ) • v.val) z) ∧
            ∀ t z, z ∈ V → H (t,z) = cap z)) ∧
        (∀ (βCircle : Circle), (βCircle:ℂ)=β →
          ∀ (κ : ℝ), 0<κ → κ<min (aOriginal/2) (TorusNeighborhood.collarWidth/2) →
            κ<1/4 → ∀ (δ : ℝ), 0<δ → δ<Real.pi →
              (∃ a b : ℝ, fixedProfileFacts κ δ a b ∧
      phaseClock δ b (-a)<2*δ ∧ 2*Real.pi-2*δ<phaseClock δ b a ∧
      Continuous (fun q : ball (0:ℂ) ε × CellBoundary 3=>
        maskedTwoCapSphere c G' χ κ βCircle δ a b q.1.val q.2) ∧
      maskedTwoCapSphere c G' χ κ βCircle δ a b 0=
        twoLiftCompressionMap c cap κ βCircle (phaseClock δ b) (radialProfile a b) ∧
      ∀ (v : ℂ),v∈ball (0:ℂ) ε →
        ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour ∞
          (maskedTwoCapSphere c G' χ κ βCircle δ a b v) ∧
        (∀ p : CellBoundary 3,Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour
          (maskedTwoCapSphere c G' χ κ βCircle δ a b v) p)) ∧
        (∀ p : CellBoundary 3,CompressionSphere.sh p≤-b →
          maskedTwoCapSphere c G' χ κ βCircle δ a b v p=
            jointCap c (maskedParallel G' χ v) κ βCircle (δ,CompressionSphere.capCoord p)) ∧
        (∀ p : CellBoundary 3,b≤CompressionSphere.sh p →
          maskedTwoCapSphere c G' χ κ βCircle δ a b v p=
            jointCap c (maskedParallel G' χ (-v)) κ βCircle (-δ,CompressionSphere.capCoord p)) ∧
        (∀ p : CellBoundary 3,|CompressionSphere.sh p|≤a →
          maskedTwoCapSphere c G' χ κ βCircle δ a b v p=
            c ((CompressionSphere.cylDir p:ℂ),(βCircle:ℂ)*phase (phaseClock δ b (CompressionSphere.sh p)))) ∧
        ∃ H : C(unitInterval × CellBoundary 3,(ieSet T (T.children 1 w).1)),
          (∀ p : CellBoundary 3,
            H (0,p)=twoLiftCompressionMap c cap κ βCircle (phaseClock δ b) (radialProfile a b) p ∧
            H (1,p)=maskedTwoCapSphere c G' χ κ βCircle δ a b v p) ∧
          (∀ (t : unitInterval) (p : CellBoundary 3),
            H (t,p)=maskedTwoCapSphere c G' χ κ βCircle δ a b ((t:ℝ) • v) p) ∧
          ∀ (t : unitInterval) (p : CellBoundary 3),|CompressionSphere.sh p|≤a →
            H (t,p)=c ((CompressionSphere.cylDir p:ℂ),
              (βCircle:ℂ)*phase (phaseClock δ b (CompressionSphere.sh p))))) ∧
        ∀ (βCircle : Circle), (βCircle:ℂ)=β →
          ∃ sigma : ℝ, 0<sigma ∧
            ∀ (κ : ℝ), 0<κ → κ<sigma →
              κ<min (aOriginal/2) (TorusNeighborhood.collarWidth/2) → κ<1/4 →
              ∀ (δ : ℝ), 0<δ → δ<Real.pi/4 →
                ∃ a b : ℝ,
                  (fixedProfileFacts κ δ a b ∧
      phaseClock δ b (-a)<2*δ ∧ 2*Real.pi-2*δ<phaseClock δ b a ∧
      Continuous (fun q : ball (0:ℂ) ε × CellBoundary 3=>
        maskedTwoCapSphere c G' χ κ βCircle δ a b q.1.val q.2) ∧
      maskedTwoCapSphere c G' χ κ βCircle δ a b 0=
        twoLiftCompressionMap c cap κ βCircle (phaseClock δ b) (radialProfile a b) ∧
      ∀ (v : ℂ),v∈ball (0:ℂ) ε →
        ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour ∞
          (maskedTwoCapSphere c G' χ κ βCircle δ a b v) ∧
        (∀ p : CellBoundary 3,Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour
          (maskedTwoCapSphere c G' χ κ βCircle δ a b v) p)) ∧
        (∀ p : CellBoundary 3,CompressionSphere.sh p≤-b →
          maskedTwoCapSphere c G' χ κ βCircle δ a b v p=
            jointCap c (maskedParallel G' χ v) κ βCircle (δ,CompressionSphere.capCoord p)) ∧
        (∀ p : CellBoundary 3,b≤CompressionSphere.sh p →
          maskedTwoCapSphere c G' χ κ βCircle δ a b v p=
            jointCap c (maskedParallel G' χ (-v)) κ βCircle (-δ,CompressionSphere.capCoord p)) ∧
        (∀ p : CellBoundary 3,|CompressionSphere.sh p|≤a →
          maskedTwoCapSphere c G' χ κ βCircle δ a b v p=
            c ((CompressionSphere.cylDir p:ℂ),(βCircle:ℂ)*phase (phaseClock δ b (CompressionSphere.sh p)))) ∧
        ∃ H : C(unitInterval × CellBoundary 3,(ieSet T (T.children 1 w).1)),
          (∀ p : CellBoundary 3,
            H (0,p)=twoLiftCompressionMap c cap κ βCircle (phaseClock δ b) (radialProfile a b) p ∧
            H (1,p)=maskedTwoCapSphere c G' χ κ βCircle δ a b v p) ∧
          (∀ (t : unitInterval) (p : CellBoundary 3),
            H (t,p)=maskedTwoCapSphere c G' χ κ βCircle δ a b ((t:ℝ) • v) p) ∧
          ∀ (t : unitInterval) (p : CellBoundary 3),|CompressionSphere.sh p|≤a →
            H (t,p)=c ((CompressionSphere.cylDir p:ℂ),
              (βCircle:ℂ)*phase (phaseClock δ b (CompressionSphere.sh p)))) ∧
                  (let S := fun v : ℂ => ActualMaskedCapSphereFeet.selectedSphere c G' χ κ βCircle δ a b v
        ∃ (eta : ℝ) (_heta : 0<eta) (hε : eta<ε),
          let oldv : ball (0:ℂ) eta → ball (0:ℂ) ε :=
            fun v=>⟨v.val,ball_subset_ball hε.le v.property⟩
          ∃ (qUnit : CellBoundary 3)
            (qLower qUpper : ball (0:ℂ) eta → cutIndex cap g r → CellBoundary 3)
            (E : ∀ v : ball (0:ℂ) eta,
              Option (Sum (cutIndex cap g r) (cutIndex cap g r)) ≃ expandedSphereHits (S v.val) g ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w))),
            |CompressionSphere.sh qUnit|<a ∧ qUnit∉lowerCore κ∪upperCore κ ∧
            (∀ v : ball (0:ℂ) eta,(E v none).val=(qUnit,(originalDiskGluing T w (originalHit T w)))) ∧
            (∀ (v : ball (0:ℂ) eta) (j : cutIndex cap g r),
              qLower v j=(ActualCapCoordHemisphereIdentification.lowerHomeomorph.symm
                ⟨(e (oldv v) j).val.1,(e (oldv v) j).property.1⟩).val ∧
              qUpper v j=(ActualCapCoordHemisphereIdentification.upperHomeomorph.symm
                ⟨(e (ActualMaskedCapSphereFeet.negParameter (oldv v)) j).val.1,
                  (e (ActualMaskedCapSphereFeet.negParameter (oldv v)) j).property.1⟩).val ∧
              (E v (some (Sum.inl j))).val.1=qLower v j ∧
              ((E v (some (Sum.inl j))).val.2:ℂ)=(e (oldv v) j).val.2 ∧
              (E v (some (Sum.inr j))).val.1=qUpper v j ∧
              ((E v (some (Sum.inr j))).val.2:ℂ)=
                (e (ActualMaskedCapSphereFeet.negParameter (oldv v)) j).val.2 ∧
              qLower v j∈lowerCore κ ∧ qUpper v j∈upperCore κ ∧
              Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (qLower v j)) ∧
              Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (qUpper v j))) ∧
            Continuous (fun p : ball (0:ℂ) eta × cutIndex cap g r=>qLower p.1 p.2) ∧
            Continuous (fun p : ball (0:ℂ) eta × cutIndex cap g r=>qUpper p.1 p.2) ∧
            (∀ v : ball (0:ℂ) eta,(univ : Set (expandedSphereHits (S v.val) g ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)))).Finite) ∧
            (∀ v : ball (0:ℂ) eta,v.val≠0 →
              Injective (fun i : Option (Sum (cutIndex cap g r) (cutIndex cap g r))=>
                S v.val (E v i).val.1)) ∧
            ∃ (etaSign : ℝ) (_hetaSign : 0<etaSign) (hSign : etaSign<eta),
              (∀ (v : ball (0:ℂ) etaSign) (j : cutIndex cap g r),
                let vi : ball (0:ℂ) eta :=
                  ⟨v.val,ball_subset_ball hSign.le v.property⟩
                ∃ (hL : S v.val (qLower vi j)=g (e (oldv vi) j).val.2)
                  (hU : S v.val (qUpper vi j)=
                    g (e (ActualMaskedCapSphereFeet.negParameter (oldv vi)) j).val.2),
                  (∀ (u w : EuclideanSpace ℝ (Fin 2)),
                    ActualCompressionCapSign.positiveFrame (qLower vi j) u w →
                    orientedSpherePlaneCoefficient oX (S v.val) g (qLower vi j)
                      (e (oldv vi) j).val.2 hL u w= -mu j) ∧
                  (∀ (u w : EuclideanSpace ℝ (Fin 2)),
                    ActualCompressionCapSign.positiveFrame (qUpper vi j) u w →
                    orientedSpherePlaneCoefficient oX (S v.val) g (qUpper vi j)
                      (e (ActualMaskedCapSphereFeet.negParameter (oldv vi)) j).val.2
                      hU u w=mu j)) ∧
              ∃ sigmaUnit : ℤ, (sigmaUnit=1 ∨ sigmaUnit= -1) ∧
                ∃ finiteJ : Fintype (cutIndex cap g r),
                  letI : Fintype (cutIndex cap g r) := finiteJ
                  ∃ nu : ℝ, 0 < nu ∧ nu < etaSign ∧
                    (∀ v ∈ ball (0:ℂ) nu, ∀ p, JFour.IsInteriorPoint (S v p)) ∧
                    ∀ v : ball (0:ℂ) etaSign,
                      ∃ hUnitHit : S v.val qUnit=g ((originalDiskGluing T w (originalHit T w)):ℂ),
                        NativeMixedSurjectiveOn g (S v.val) {(((originalDiskGluing T w (originalHit T w)):ℂ),qUnit)} ∧
                        (∀ u wFrame : EuclideanSpace ℝ (Fin 2),
                          ActualCompressionCapSign.positiveFrame qUnit u wFrame →
                          orientedSpherePlaneCoefficient oX (S v.val) g qUnit
                            ((originalDiskGluing T w (originalHit T w)):ℂ) hUnitHit u wFrame=sigmaUnit) ∧
                        ∃ (hS : Continuous (S v.val))
                          (hG : Continuous (fun y : closedBall (0:ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) => g y.val)),
                          let vi : ball (0:ℂ) eta :=
                            ⟨v.val,ball_subset_ball hSign.le v.property⟩
                          (let W := retainedUnitWhiskers (⟨S v.val,hS⟩ : C(CellBoundary 3,ieSet T (T.children 1 w).1)) (⟨fun y : closedBall (0:ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) => g y.val,hG⟩ : C(closedBall (0:ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)),ieSet T (T.children 1 w).1)) qUnit (originalDiskGluing T w (originalHit T w)) hUnitHit
  ∃ L : Option (Sum (cutIndex cap g r) (cutIndex cap g r)) → FundamentalGroup (ieSet T (T.children 1 w).1) W.base,
    (∀ i (p : Path W.leftAnchor ((E vi) i).val.1) (q : Path W.rightAnchor ((E vi) i).val.2),
      L i = whiskeredIntersectionLabel W ((E vi) i).property p q) ∧
    L none = 1 ∧
    (∀ k, L (some (Sum.inl k)) = L (some (Sum.inr k))) ∧
    (let sign : Option (Sum (cutIndex cap g r) (cutIndex cap g r)) → ℤ := fun i =>
       Option.casesOn i sigmaUnit (fun s =>
         Sum.casesOn s (fun k => -mu k) (fun k => mu k))
     ∑ i, Finsupp.single (L i) (sign i) =
       Finsupp.single (1 : FundamentalGroup (ieSet T (T.children 1 w).1) W.base) sigmaUnit)) ∧
                          (v.val ∈ ball (0:ℂ) nu → v.val ≠ 0 →
                            let Rrepair := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
                            let yRepair : closedBall (0:ℂ) Rrepair := originalDiskGluing T w (originalHit T w)
                            let SRef : C(CellBoundary 3,(ieSet T (T.children 1 w).1)) := ⟨S v.val,hS⟩
                            let Eold := E vi
                            let f : C(closedBall (0:ℂ) Rrepair,(ieSet T (T.children 1 w).1)) := ⟨fun y => g y.val,hG⟩
                            ∃ S' : C(CellBoundary 3,(ieSet T (T.children 1 w).1)), ContMDiff SphereModel JFour ∞ S' ∧
                              (∀ p, Injective (mfderiv SphereModel JFour S' p)) ∧
                              (∀ p, JFour.IsInteriorPoint (S' p)) ∧ (∀ p q : CellBoundary 3, p ≠ q → S' p = S' q → Surjective
                                ((show (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
                                    EuclideanSpace ℝ (Fin 4) from
                                  mfderiv (SphereModel.prod SphereModel) JFour (S' ∘ Prod.fst) (p,q)) -
                                 (show (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
                                    EuclideanSpace ℝ (Fin 4) from
                                  mfderiv (SphereModel.prod SphereModel) JFour (S' ∘ Prod.snd) (p,q)))) ∧
                              ({pq : CellBoundary 3 × CellBoundary 3 | pq.1 ≠ pq.2 ∧ S' pq.1 = S' pq.2}).Finite ∧
                              ∃ H : C(unitInterval × CellBoundary 3,(ieSet T (T.children 1 w).1)),
                                (∀ p, H (0,p) = SRef p ∧ H (1,p) = S' p) ∧
                                ∃ V : Set (CellBoundary 3), IsOpen V ∧
                                  (∀ i, (Eold i).val.1 ∈ V) ∧ qUnit ∈ V ∧
                                  (∀ t p, p ∈ V → H (t,p) = SRef p) ∧
                                  (∀ t p, JFour.IsInteriorPoint (H (t,p))) ∧
                                  (∀ t p (y : closedBall (0:ℂ) Rrepair), H (t,p) = g (y:ℂ) ↔
                                    ∃ i, (p,y) = (Eold i).val) ∧
                                  ∃ E' : Option (Sum (cutIndex cap g r) (cutIndex cap g r)) ≃ expandedSphereHits S' g Rrepair,
                                    (∀ i, (E' i).val = (Eold i).val) ∧
                                    (E' none).val = (qUnit,yRepair) ∧
                                    (∀ i, S' (E' i).val.1 = SRef (Eold i).val.1) ∧
                                    Injective (fun i => S' (E' i).val.1) ∧
                                    (∀ p ∈ V, S' =ᶠ[𝓝 p] SRef) ∧
                                    (∀ p ∈ V, mfderiv SphereModel JFour S' p = mfderiv SphereModel JFour SRef p) ∧
                                    (∀ (i : Option (Sum (cutIndex cap g r) (cutIndex cap g r))) (u wFrame : EuclideanSpace ℝ (Fin 2)),
                                      orientedSpherePlaneCoefficient oX S' g (E' i).val.1
                                        (E' i).val.2 (E' i).property u wFrame =
                                      orientedSpherePlaneCoefficient oX SRef g (Eold i).val.1
                                        (Eold i).val.2 (Eold i).property u wFrame) ∧
                                    (∀ i j : Option (Sum (cutIndex cap g r) (cutIndex cap g r)), i ≠ j →
                                        let badSphere : Set (CellBoundary 3) :=
                                          Prod.fst '' {z : CellBoundary 3 × CellBoundary 3 | z.1 ≠ z.2 ∧ S' z.1 = S' z.2} ∪
                                          (fun k : Option (Sum (cutIndex cap g r) (cutIndex cap g r)) => (E' k).val.1) '' {k | k ≠ i ∧ k ≠ j}
                                        let badDisk : Set (closedBall (0:ℂ) Rrepair) :=
                                          Prod.fst '' {z : closedBall (0:ℂ) Rrepair × closedBall (0:ℂ) Rrepair |
                                            z.1 ≠ z.2 ∧ g (z.1:ℂ) = g (z.2:ℂ)} ∪
                                          (fun k : Option (Sum (cutIndex cap g r) (cutIndex cap g r)) => (E' k).val.2) '' {k | k ≠ i ∧ k ≠ j}
                                        ∃ (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ),
                                          Γ 0 = (E' i).val.1 ∧ Γ 1 = (E' j).val.1 ∧
                                          Δ 0 = (E' i).val.2.val ∧ Δ 1 = (E' j).val.2.val ∧
                                          Injective Γ ∧ Injective Δ ∧
                                          ContDiff ℝ ∞ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) ∧
                                          ContDiff ℝ ∞ Δ ∧
                                          (∀ t : ℝ, deriv (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
                                          (∀ t : ℝ, deriv Δ t ≠ 0) ∧
                                          (∀ t ∈ Icc (0:ℝ) 1,
                                            Γ t ∉ badSphere ∧ Δ t ∈ ball (0:ℂ) Rrepair ∧ Δ t ∉ Subtype.val '' badDisk) ∧
                                          InjOn (S' ∘ Γ) (Icc (0:ℝ) 1) ∧ InjOn (g ∘ Δ) (Icc (0:ℝ) 1) ∧
                                          ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
                                            S' (Γ s) = g (Δ t) ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) ∧
                                    ∃ hu' : S' qUnit = g (yRepair:ℂ),
                                      NativeMixedSurjectiveOn g S' {((yRepair:ℂ),qUnit)} ∧
                                      (let Wnew := retainedUnitWhiskers S' f qUnit yRepair hu'
                                       ∃ Lnew : Option (Sum (cutIndex cap g r) (cutIndex cap g r)) → FundamentalGroup (ieSet T (T.children 1 w).1) Wnew.base,
                                         (∀ i (p : Path Wnew.leftAnchor (E' i).val.1) (q : Path Wnew.rightAnchor (E' i).val.2),
                                           Lnew i = whiskeredIntersectionLabel Wnew (E' i).property p q) ∧
                                         Lnew none = 1 ∧
                                         (∀ k, Lnew (some (Sum.inl k)) = Lnew (some (Sum.inr k))) ∧
                                         (let sign : Option (Sum (cutIndex cap g r) (cutIndex cap g r)) → ℤ := fun i =>
                                            Option.casesOn i sigmaUnit (fun s =>
                                              Sum.casesOn s (fun k => -mu k) (fun k => mu k))
                                          ∑ i, Finsupp.single (Lnew i) (sign i) =
                                            Finsupp.single (1 : FundamentalGroup (ieSet T (T.children 1 w).1) Wnew.base) sigmaUnit)) ∧
                                      (∀ L : Option (Sum (cutIndex cap g r) (cutIndex cap g r)) → FundamentalGroup (ieSet T (T.children 1 w).1) (f yRepair),
                                        (∀ i (p : Path qUnit (Eold i).val.1) (q : Path yRepair (Eold i).val.2),
                                          L i = whiskeredIntersectionLabel (retainedUnitWhiskers SRef f qUnit yRepair hUnitHit)
                                            (Eold i).property p q) →
                                        ∀ i (p : Path qUnit (E' i).val.1) (q : Path yRepair (E' i).val.2),
                                          L i = whiskeredIntersectionLabel (retainedUnitWhiskers S' f qUnit yRepair hu')
                                            (E' i).property p q) ∧
                                      (∀ L : Option (Sum (cutIndex cap g r) (cutIndex cap g r)) → FundamentalGroup (ieSet T (T.children 1 w).1) (f yRepair),
                                        (∀ i (p : Path qUnit (Eold i).val.1) (q : Path yRepair (Eold i).val.2),
                                          L i = whiskeredIntersectionLabel (retainedUnitWhiskers SRef f qUnit yRepair hUnitHit)
                                            (Eold i).property p q) →
                                        ∀ i j : Option (Sum (cutIndex cap g r) (cutIndex cap g r)),
                                          i ≠ j → L i = L j →
                                            pairClause false _ S' g Rrepair E' i j) ∧
                                      ∀ L : Option (Sum (cutIndex cap g r) (cutIndex cap g r)) → FundamentalGroup (ieSet T (T.children 1 w).1) (f yRepair),
                                        (∀ i (p : Path qUnit (Eold i).val.1) (q : Path yRepair (Eold i).val.2),
                                          L i = whiskeredIntersectionLabel (retainedUnitWhiskers SRef f qUnit yRepair hUnitHit)
                                            (Eold i).property p q) →
                                        ∀ k : cutIndex cap g r, L (some (Sum.inl k)) = L (some (Sum.inr k)) →
                                          pairClause true _ S' g Rrepair E' (some (Sum.inl k)) (some (Sum.inr k)) ∧
                                          jointClause _ oX S' g Rrepair E' (some (Sum.inl k)) (some (Sum.inr k)))))) ∧
                                  Nonempty (MarkedBoundaryFrame cap (ieMarkedChart T v hT j) (β:ℂ)) ∧
                                  Nonempty (MarkedBoundarySolidTorus cap (ieMarkedChart T v hT j) (β:ℂ) (a/2)) ∧
                                  (∀ S : MarkedBoundarySolidTorus cap (ieMarkedChart T v hT j) (β:ℂ) (a/2),
                                    Nonempty (MarkedBoundaryRefinement cap g (closedBall (0:ℂ) r)
                                      (ieMarkedChart T v hT j) (β:ℂ) (a/2) S)) ∧
                                  ∀ (S : MarkedBoundarySolidTorus cap (ieMarkedChart T v hT j) (β:ℂ) (a/2))
                                    (R : MarkedBoundaryRefinement cap g (closedBall (0:ℂ) r)
                                      (ieMarkedChart T v hT j) (β:ℂ) (a/2) S),
                                    Nonempty (PlacedMarkedBoundary cap g (closedBall (0:ℂ) r)
                                      (ieMarkedChart T v hT j) (β:ℂ) (a/2) S R
                                      (ActualSupportedOpenUnionHomotopy.supportedOpenUnion D B H Qiso A.aggregate
                                        sdr.zeroFamily.capRoom.U sdr.zeroFamily.opposingRoom.U sdr.zeroFamily.rho))) ∧
      (
        letI := lChartedSpace (ieFamily T (T.children 1 w).1);
          letI := lIsManifold (ieFamily T (T.children 1 w).1);
              let v := (T.children 1 w).1;
              let j := (T.children 1 w).2;
              let c := ieMarkedChart T v hT j;
              let neg := T.sign 1 v j;
              let β := betaPt neg;
              ∃ ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w),
                (1/8,7/36)∈ψ.source ∧
                ψ (1/8,7/36)=originalDiskGluing T w (originalHit T w) ∧
                (∀ x∈ψ.source,0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
                  (ψ x:ℂ)=originalSourceCollar (T.kinkCount 2 w) neg x) ∧
                0<sourcePlaneDet
                  (fderiv ℝ (fun x=>(ψ x:ℂ)) (1/8,7/36) (1,0))
                  (fderiv ℝ (fun x=>(ψ x:ℂ)) (1/8,7/36) (0,1)) ∧
                (diskChartedC3 T w (fun y : OriginalExpandedDisk T w=>g (y:ℂ)) ψ
                  =ᶠ[𝓝 nativeCrossing] nativeTrack c neg) ∧
                MDifferentiableAt 𝓘(ℝ,E2) JFour
                  (diskChartedC3 T w (fun y : OriginalExpandedDisk T w=>g (y:ℂ)) ψ) nativeCrossing ∧
                NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
                  (originalTorusPatch c (crossingAngles neg).1 β)
                  (diskChartedC3 T w (fun y : OriginalExpandedDisk T w=>g (y:ℂ)) ψ)
                  0 nativeCrossing ∧
                OriginalSingleTorusIncidence c (crossingAngles neg).1 β
                  (fun y : OriginalExpandedDisk T w=>g (y:ℂ))
                  (originalDiskGluing T w (originalHit T w)) ∧
                (
                  letI := lChartedSpace (ieFamily T (T.children 1 w).1);
                    letI := lIsManifold (ieFamily T (T.children 1 w).1);
                    let v := (T.children 1 w).1;
                    let j := (T.children 1 w).2;
                    let c := ieMarkedChart T v hT j;
                    let β := betaPt (T.sign 1 v j);
                    let y0 : OriginalExpandedDisk T w := originalDiskGluing T w (originalHit T w);
                    ∃ σ : ℝ,0<σ ∧
                      ∀ (ε δ a b : ℝ) (_hε : 0<ε)
                        (_hεR : ε<TorusNeighborhood.collarWidth/2) (_hεσ : ε<σ) (_hsmall : ε<1/4)
                        (_hδ : 0<δ) (_hδπ : δ<Real.pi/4)
                        (_hP : fixedProfileFacts ε δ a b)
                        (_hleft : phaseClock δ b (-a)<2*δ)
                        (_hright : 2*Real.pi-2*δ<phaseClock δ b a)
                        (dl du : ℂ → ieSet T v)
                        (_hdl : ContMDiff IPlane JFour ∞ dl) (_hdu : ContMDiff IPlane JFour ∞ du)
                        (_hrl : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour dl z))
                        (_hru : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour du z))
                        (_hcl : ∀ z : ℂ,|‖z‖-1|<ε → dl z=c (z,(β:ℂ)))
                        (_hcu : ∀ z : ℂ,|‖z‖-1|<ε → du z=c (z,(β:ℂ))),
                        let S := twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b);
                        ContMDiff SphereModel JFour ∞ S ∧
                        (∀ p : CellBoundary 3,Injective (mfderiv SphereModel JFour S p)) ∧
                        (∀ q : CellBoundary 3,|CompressionSphere.sh q|≤a →
                          S q=c ((CompressionSphere.cylDir q:ℂ),(β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh q)))) ∧
                        ∃ p : CellBoundary 3,|CompressionSphere.sh p|<a ∧
                          p∉lowerCore ε∪upperCore ε ∧ S p=g (y0:ℂ) ∧
                          (∀ (q : CellBoundary 3) (y : OriginalExpandedDisk T w),
                            (S q=g (y:ℂ) ∧ q∉lowerCore ε∪upperCore ε ↔ q=p ∧ y=y0)) ∧
                          NativeSheetTransverse SphereModel 𝓘(ℝ,E2) S
                            (diskChartedC3 T w (fun y : OriginalExpandedDisk T w=>g (y:ℂ)) ψ)
                            p nativeCrossing ∧
                          NativeMixedSurjectiveOn g S {((y0:ℂ),p)}
                )
      )

theorem originalWhitneyJointFramedPair_contract_iff :
    originalWhitneyJointFramedPairTarget ↔ originalWhitneyJointFramedPairLiteralTarget := by
  unfold originalWhitneyJointFramedPairTarget originalWhitneyJointFramedPairLiteralTarget
    OriginalWhitneyJointFramedReady NormalizedRealizedWithJointFramedLedger
    protectedJointFramedSphereFamilyProperty selectedJointFramedSphereProperty
    repairedSphereAtWithJointFramedProperty jointFramedPairOutput cleanArcPairProperty matchedCircleForPairProperty matchedCircleWithBothThickeningsForPairProperty originalNativeThickenedCornerAtProperty
    NativeSphereSelfTransverse selectedResidualWhiskerClause
  -- Unfold clause-owned equation-compiler auxiliaries without naming a generated matcher.
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    let owner := ``selectedResidualWhiskerClause
    return [← goal.deltaTarget (fun n => owner.isPrefixOf n && n != owner)]
  rfl

end Poincare4D.ActualOriginalWhitneyJointFramedFamily
#print axioms Poincare4D.ActualOriginalWhitneyJointFramedFamily.originalWhitneyJointFramedPair_contract_iff
