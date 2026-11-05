import ResidualGroupClauseTarget
import OriginalCommonUnitFamilyTarget
import OriginalRetainedUnitMain
import NativeSpherePositiveFrameMain
import NativeSphereCoefficientGermMain
import MaskedResidualGlobalSignsMain
import OriginalIncomingOrientationMain
import ExpandedSphereResidualMain
import OriginalMaskedSphereMain
import OriginalTwoCapUnitNativeMain
import OriginalMixedHitApplicationMain
import MaskedTwoCapSphereMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalResidualGroupLabels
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

open ActualOriginalMaskedSphereApplication ActualExpandedSphereResidualLedger
open ActualCompressionCapPairing (lowerCore upperCore)
open ActualFixedSheetTransverseStep (SphereModel NativeMixedSurjectiveOn)

open ActualOriginalExpandedSphereLedgerApplication ActualNativeChartGlobalSignBridge
def centralResidualLabelProperty (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) : Prop :=
  ∀ (β : Circle) (κ δ a b : ℝ),
      0<κ → κ<TorusNeighborhood.collarWidth/2 → κ<1/4 →
      0<δ → δ<Real.pi/4 → fixedProfileFacts κ δ a b →
      (∀ z : ℂ, |‖z‖-1|<κ → cap z=c (z,(β:ℂ))) →
      ∀ (S0 : C(CellBoundary 3,X)),
        (∀ p, S0 p=twoLiftCompressionMap c cap κ β (phaseClock δ b) (radialProfile a b) p) →
        ∀ x : ActualCapCoordHemisphereIdentification.disk, ‖x.val‖≤1-κ/2 →
          let qL := (ActualCapCoordHemisphereIdentification.lowerHomeomorph.symm x).val
          let qU := (ActualCapCoordHemisphereIdentification.upperHomeomorph.symm x).val
          ∀ (R : ℝ), 0<R → ∀ (f : C(closedBall (0:ℂ) R,X))
            (y : closedBall (0:ℂ) R), cap x.val=f y →
            ∃ (hL : S0 qL=f y) (hU : S0 qU=f y),
              ∀ (W : WhiskeredWhitney.SheetWhiskers S0 f)
                (pL : Path W.leftAnchor qL) (pU : Path W.leftAnchor qU)
                (q : Path W.rightAnchor y),
                WhiskeredWhitney.whiskeredIntersectionLabel W hL pL q =
                  WhiskeredWhitney.whiskeredIntersectionLabel W hU pU q


def selectedGroupLabelProperty (cap g : ℂ → X)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (χ : ℂ → ℝ) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (r R κ : ℝ) (β : Circle) (δ a b etaOld : ℝ)
    (e : ∀ v : ball (0:ℂ) etaOld, cutIndex cap g r ≃
      MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r))
    (y0 : closedBall (0:ℂ) R)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (mu : cutIndex cap g r → ℤ) : Prop :=
        let S := fun v : ℂ => ActualMaskedCapSphereFeet.selectedSphere c G χ κ β δ a b v
        ∃ (eta : ℝ) (_heta : 0<eta) (hetaOld : eta<etaOld),
          let oldv : ball (0:ℂ) eta → ball (0:ℂ) etaOld :=
            fun v=>⟨v.val,ball_subset_ball hetaOld.le v.property⟩
          ∃ (qUnit : CellBoundary 3)
            (qLower qUpper : ball (0:ℂ) eta → cutIndex cap g r → CellBoundary 3)
            (E : ∀ v : ball (0:ℂ) eta,
              Option (Sum (cutIndex cap g r) (cutIndex cap g r)) ≃ expandedSphereHits (S v.val) g R),
            |CompressionSphere.sh qUnit|<a ∧ qUnit∉lowerCore κ∪upperCore κ ∧
            (∀ v : ball (0:ℂ) eta,(E v none).val=(qUnit,y0)) ∧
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
            (∀ v : ball (0:ℂ) eta,(univ : Set (expandedSphereHits (S v.val) g R)).Finite) ∧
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
                  ∀ v : ball (0:ℂ) etaSign,
                    ∃ hUnitHit : S v.val qUnit=g (y0:ℂ),
                      NativeMixedSurjectiveOn g (S v.val) {((y0:ℂ),qUnit)} ∧
                      (∀ u w : EuclideanSpace ℝ (Fin 2),
                        ActualCompressionCapSign.positiveFrame qUnit u w →
                        orientedSpherePlaneCoefficient oX (S v.val) g qUnit
                          (y0:ℂ) hUnitHit u w=sigmaUnit) ∧
                      ∃ (hS : Continuous (S v.val))
                        (hG : Continuous (fun y : closedBall (0:ℂ) R => g y.val)),
                        let vi : ball (0:ℂ) eta :=
                          ⟨v.val,ball_subset_ball hSign.le v.property⟩
                        selectedResidualWhiskerClause ⟨S v.val,hS⟩
                          ⟨fun y : closedBall (0:ℂ) R => g y.val,hG⟩
                          (E vi) qUnit y0 hUnitHit mu sigmaUnit


def protectedGroupLabelSphereFamilyProperty (cap g : ℂ → X) (r R : ℝ)
    (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P)
    (Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r))
    (aOriginal : ℝ) (U : Set X) (y0 : closedBall (0:ℂ) R)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (βMark : ℂ)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4) : Prop :=
  ∀ caller : ℝ, 0<caller →
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      IsCompact (tsupport χ) ∧ tsupport χ ⊆ (interior sourceDisk ∩ G.Omega) \ (protectedSource aOriginal) ∧
      (∀ p : MixedPairs cap g sourceDisk (closedBall (0:ℂ) r), χ =ᶠ[𝓝 p.val.1] fun _ => 1) ∧
      ∃ V : Set ℂ, IsOpen V ∧ (protectedSource aOriginal) ⊆ V ∧ EqOn χ (fun _ => 0) V ∧
      ∃ ε : ℝ, ∃ hε : 0 < ε, ε < min caller G.rho ∧
      ContMDiffOn (IPlane.prod IPlane) JFour ∞
        (fun p : ℂ × ℂ => maskedParallel G χ p.2 p.1)
        (univ ×ˢ ball (0 : ℂ) ε) ∧
      ∃ e : ∀ v : ball (0 : ℂ) ε,
        MixedPairs cap g sourceDisk (closedBall (0:ℂ) r) ≃
          MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r),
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
          dist (e v p).val.1 p.val.1 < (Q.localData p).plumbing.radius / 2 ∧
          dist (e v p).val.2 p.val.2 < (Q.localData p).plumbing.radius / 2 ∧
          maskedParallel G χ v.val (e v p).val.1 ∈ (Q.localData p).neighborhood) ∧
        (∀ (v w : ball (0 : ℂ) ε) (p q : MixedPairs cap g sourceDisk (closedBall (0:ℂ) r)),
          maskedParallel G χ v.val (e v p).val.1 =
            maskedParallel G χ w.val (e w q).val.1 → p = q ∧ v = w) ∧
        (∀ v : ball (0 : ℂ) ε,
          ContMDiff IPlane JFour ∞ (maskedParallel G χ v.val) ∧
          (∀ z ∈ sourceDisk, Injective
            (mfderiv IPlane JFour (maskedParallel G χ v.val) z)) ∧
          PlaneMixedSurjectiveOn (maskedParallel G χ v.val) g (sourceDisk ×ˢ (closedBall (0:ℂ) r)) ∧
          maskedParallel G χ v.val '' sourceDisk ⊆ U ∧
          (∀ z ∈ V, maskedParallel G χ v.val =ᶠ[𝓝 z] cap) ∧
          ∃ H : C(unitInterval × ℂ, X),
            (∀ z, H (0,z) = cap z ∧ H (1,z) = maskedParallel G χ v.val z) ∧
            (∀ t z, H (t,z) = maskedParallel G χ ((t : ℝ) • v.val) z) ∧
            ∀ t z, z ∈ V → H (t,z) = cap z)) ∧
        (∀ (βCircle : Circle), (βCircle:ℂ)=βMark →
          ∀ (κ : ℝ), 0<κ → κ<min (aOriginal/2) (TorusNeighborhood.collarWidth/2) →
            κ<1/4 → ∀ (δ : ℝ), 0<δ → δ<Real.pi →
              selectedMaskedSphereProperty cap P G χ c κ βCircle δ ε) ∧
        ∀ (βCircle : Circle), (βCircle:ℂ)=βMark →
          ∃ sigma : ℝ, 0<sigma ∧
            ∀ (κ : ℝ), 0<κ → κ<sigma →
              κ<min (aOriginal/2) (TorusNeighborhood.collarWidth/2) → κ<1/4 →
              ∀ (δ : ℝ), 0<δ → δ<Real.pi/4 →
                ∃ a b : ℝ,
                  fixedSelectedSphereProperty cap P G χ c κ βCircle δ ε a b ∧
                  selectedGroupLabelProperty cap g P G χ c r R κ βCircle δ a b ε e y0 oX mu


end Poincare4D.ActualOriginalResidualGroupLabels
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.selectedGroupLabelProperty
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.protectedGroupLabelSphereFamilyProperty
