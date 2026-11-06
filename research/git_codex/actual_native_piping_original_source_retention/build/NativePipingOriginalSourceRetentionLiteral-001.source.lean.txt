import NativePipingOriginalSourceRetentionTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySignedSmoothSpliceFromPair
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs)
open ActualImmersionSelfPairs (doublePointImages)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualWholeWhitneyBoundarySection
  (Frontier complexLens frontierBase lowerFrontier upperFrontier)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm)
open ActualNativeWhitneySmoothBoundarySplice
  (signedSpliceBlendNonzero signedSpliceNative originalSpliceLeft originalSpliceMiddle
    originalSpliceRight originalSmoothSplice smoothSpliceFixedRegion originalFrontierSpliceHomotopy)

theorem nativeWhitneySignedSmoothSpliceFromPairSourceRetainedTarget_literal :
    nativeWhitneySignedSmoothSpliceFromPairSourceRetainedTarget ↔
  (∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι) (μ : ℤ),
    0 < R → ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (∀ z, Injective (mfderiv SphereModel JFour S z)) → (∀ z, JFour.IsInteriorPoint (S z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z)) →
    (spherePairs S).Finite → (doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    matchedCircleWithBothThickeningsForPairProperty S g R E i j →
    (μ = 1 ∨ μ = -1) →
    (∀ v w, positiveFrame (E i).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2 (E i).property v w = -μ) →
    (∀ v w, positiveFrame (E j).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E j).val.1 (E j).val.2 (E j).property v w = μ) →
    ∃ D : ProtectedOriginalSignedBoundaryData S g R E i j,
      (∀ t ∈ Icc (0 : ℝ) 1, D.Δ t ∈ ball (0 : ℂ) R) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : ℂ) R,
        g y = g (D.Δ t) → y = D.Δ t) ∧
      (∀ side : Bool, EndpointCornerDiskGerm D.G₀ D.β side D.η) ∧
      (∀ side : Bool, EndpointCornerDiskGerm D.G₁ D.β side D.η) ∧
      (∀ side : Bool, signedSpliceBlendNonzero D.β side D.η
        (originalSpliceLeft D side) (originalSpliceMiddle D side) (originalSpliceRight D side)) ∧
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
          originalFrontierSpliceHomotopy D v s (upperFrontier t) = D.lift (upperFrontier t)) := Iff.rfl

end Poincare4D.ActualNativeWhitneySignedSmoothSpliceFromPair
#print axioms Poincare4D.ActualNativeWhitneySignedSmoothSpliceFromPair.nativeWhitneySignedSmoothSpliceFromPairSourceRetainedTarget_literal

namespace Poincare4D.ActualNativeWhitneyFramedReplacementFromPair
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
open ActualNativeWhitneyTerminalTubeProtected (terminalTubeFirstRead correctedFrameTubeRestriction)
open ActualNativeWhitneyTerminalTubeAfterReplacement (terminalTubeAfterReplacementProperty)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualWhitneyBoundaryFraming (ActualBoundarySection boundaryBase)
open ActualIntegerFramingObstruction (Punctured diskTrivialization integerWinding)

theorem nativeWhitneyFramedReplacementFromPairSourceRetainedTarget_literal : nativeWhitneyFramedReplacementFromPairSourceRetainedTarget ↔
(  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι) (μ : ℤ),
    0 < R → ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (∀ z, Injective (mfderiv SphereModel JFour S z)) → (∀ z, JFour.IsInteriorPoint (S z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z)) →
    (spherePairs S).Finite → (doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    matchedCircleWithBothThickeningsForPairProperty S g R E i j →
    (μ = 1 ∨ μ = -1) →
    (∀ v w, positiveFrame (E i).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2 (E i).property v w = -μ) →
    (∀ v w, positiveFrame (E j).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E j).val.1 (E j).val.2 (E j).property v w = μ) →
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
      ((∀ t : unitInterval, v (lowerFrontier t) = originalSmoothSplice D false t.val ∧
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
          originalFrontierSpliceHomotopy D v s (upperFrontier t) = D.lift (upperFrontier t)) ∧ correctedSmoothSpliceProperty C v ∧
      ∃ (s : addedSource C.m → CellBoundary 3) (h : ∀ q, S (s q) = d (x q))
        (V : addedSource C.m → Set X)
        (P : ∀ q : addedSource C.m, AddedClosedMixedCell C q.val (s q) (h q) (V q)),
        let Q := ⋃ q, mixedCell (P q).plumbing
        (addedSource C.m).Finite ∧ Injective (d ∘ x) ∧
        Pairwise (fun q q' => Disjoint (mixedCell (P q).plumbing) (mixedCell (P q').plumbing)) ∧
        IsCompact Q ∧ Disjoint Q (d '' frontier complexLens ∪
          (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S)) ∧
        ∃ (O : Set ℂ) (β : ℂ → X),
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
                  terminalTubeFirstRead v Pₜ ∧ (let d := correctedSpliceDisk C
                    let K := Q ∪ (d '' closure O ∪ β '' closure O)
                    ∃ P' : CorrectedContinuousFrameTube C w F,
                      correctedFrameTubeRestriction Pₜ P' K ∧
                      Disjoint (closure P'.W) (closure O) ∧
                      (∀ z ∈ closure P'.W, β =ᶠ[𝓝 z] d) ∧
                      (∀ z ∈ closure P'.W, P'.T.map (P'.H (z,0)) = β z) ∧
                      Disjoint ((P'.T.map ∘ P'.H) '' (closure P'.W ×ˢ closedBall (0 : ℂ) P'.radius))
                        (β '' (complexLens \ P'.U)) ∧
                      (∀ z : complexLens, (z : ℂ) ∈ closure P'.W →
                        ∃ h : (mfderiv IPlane JFour d z).range = (mfderiv IPlane JFour β z).range,
                          ∀ a : ℂ,
                            (Submodule.Quotient.mk (mfderiv IPlane JFour
                              (fun u : ℂ => P'.T.map (P'.H ((z : ℂ),u))) 0 a) : DiskNormalQuotient β z) =
                            Submodule.quotEquivOfEq _ _ h (F.fiber z a)) ∧
                      ∀ p : Frontier,
                        (⟨frontierBase p,Submodule.Quotient.mk
                          (mfderiv IPlane JFour (fun a : ℂ => P'.T.map (P'.H (↑(frontierBase p),a))) 0 (1 : ℂ))⟩ :
                          NormalTotal β complexLens) =
                        ⟨frontierBase p,Submodule.Quotient.mk (correctedSpliceLift C v 1 p)⟩)) := Iff.rfl

end Poincare4D.ActualNativeWhitneyFramedReplacementFromPair
#print axioms Poincare4D.ActualNativeWhitneyFramedReplacementFromPair.nativeWhitneyFramedReplacementFromPairSourceRetainedTarget_literal
