import OriginalNativeBoundaryDataCore
import HalfDiskClearingTransportMain
import OriginalWholeBoundaryChartMain
import FiniteWhitneyCancellation
import OriginalCleanColumnsPackage
import OriginalSignedCornerTarget
import LocalCircularBandCore
import MovingCornerSignMain
import OriginalMovingCleanColumnsMain
import OriginalThreeCoordinateDomainsMain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualFixedClearedSourceControl
open ActualNativeStartData ActualNativeRoundPositionProducer ActualRoundMixedTransport
open ActualNativeDualClearingNext
open ManifoldArcRealization.FiniteFamilyDiskClearing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualImmersionSelfPairs SameRichCollarGenericDisk
open ActualCollarImmersionBridge NormalTubeParallelTransversality ActualWhitneyCircle CleanSphereArcs
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualOriginalSingleDiskClearing
open CoreNormalImmersionAtlas.DifferentialNormalComplement

open ActualClearingNormalDataPushforward ActualClearedBoundaryImageGerm

open ActualSameClearingNormalBoundary ActualNativeWholeBoundaryChart ActualRoundLensImageTransport

open ActualOriginalClearedBoundaryChart ActualClearedStationaryOpenGerm
open ActualHalfDiskInteriorFrontier ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open CleanArcRealization WhitneyBoundaryRealization

/-- Fixed original disk and SAME supplied clearing. Family BoundaryAgreement
and interior avoidance are geometric inputs; no chart or BoundaryData success
is assumed and the cleared map is never selected again. -/
def fixedClearedSourceControlTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (gammaL gammaR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A gammaL gammaR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set WholeWhitneyCollar.Plane) (B : ProtectedGenericDisk W.collar F N),
    RichBoundaryGeometry W →
    ∀ (f g : C(CleanSphereArcs.SphereTwo,X)),
    (∀ u, f u = normalSlice O T a (cellBoundary3Sphere.symm u)) →
    (∀ u, g u = normalSlice Q S b (cellBoundary3Sphere.symm u)) →
    SphereSheetArcConclusion f g (A.arcs.leftExtension 0) (A.arcs.leftExtension 1)
      A.arcs.pair →
    ActualSphereCoorientationIndex.actualCoorientedArcIndex O T Q S a gammaL 0 +
      ActualSphereCoorientationIndex.actualCoorientedArcIndex O T Q S a gammaL 1 = 0 →
    ∀ (α : ℂ → WholeWhitneyCollar.Plane),
    EqOn α ActualRoundLensSource.roundLensFormula (Metric.closedBall (0:ℂ) 1) →
    ∀ (cleared : C(CellBoundary 3,X)),
    BoundaryAgreement (originalSphereMap O T a) cleared
      (fun _ : Unit => roundDiskMap B.beta α) →
    Disjoint (range cleared) (roundDiskMap B.beta α '' ball (0:ℂ) 1) →
    ∃ Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞,
      (planeCoordinates ⁻¹' frontier lens) ×ˢ ({0} : Set ℂ) ⊆ Φ.source ∧
      (∀ z ∈ planeCoordinates ⁻¹' lens, Φ (z,0) = B.beta z) ∧
          IsClosedMap cleared ∧
          ContMDiff IPlane JFour ∞ (globalHalfDiskMap B.beta) ∧
          (∀ z ∈ upperHalfDisk,
            Injective (mfderiv IPlane JFour (globalHalfDiskMap B.beta) z)) ∧
          Disjoint (range cleared) (globalHalfDiskMap B.beta '' interior upperHalfDisk) ∧
          (∀ x y, y ∈ globalHalfDiskMap B.beta '' frontier upperHalfDisk →
            (cleared x = y ↔ originalSphereMap O T a x = y)) ∧
          (∀ x, originalSphereMap O T a x ∈ globalHalfDiskMap B.beta '' frontier upperHalfDisk →
            cleared =ᶠ[𝓝 x] originalSphereMap O T a) ∧
          ∃ c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞,
          ∃ J : Set ℝ, IsOpen J ∧ Icc (-1:ℝ) 1 ⊆ J ∧
            (∀ t ∈ J, (t:ℂ) ∈ c.target) ∧
            (∀ t ∈ J, cleared (c.symm (t:ℂ)) =
              globalHalfDiskMap B.beta (WhitneyBoundaryRealization.UpperArc.circle t)) ∧
            (∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ c.target ∧
              (∀ x : CellBoundary 3,
                cleared x = globalHalfDiskMap B.beta (WhitneyBoundaryRealization.UpperArc.circle t) ↔
                  x = c.symm (t:ℂ)) ∧
              cleared =ᶠ[𝓝 (c.symm (t:ℂ))] originalSphereMap O T a) ∧
            (∀ t ∈ Ioo (-1:ℝ) 1, globalHalfDiskMap B.beta (t:ℂ) ∉ range cleared) ∧
            (∀ t ∈ Icc (-1:ℝ) 1,
              LinearIndependent ℝ
                (![mfderiv IPlane JFour
                    (globalHalfDiskMap B.beta ∘ UpperArc.radial) (t:ℂ) (1:ℂ),
                   mfderiv IPlane JFour
                    (globalHalfDiskMap B.beta ∘ UpperArc.radial) (t:ℂ) Complex.I,
                   mfderiv IPlane JFour (cleared ∘ c.symm) (t:ℂ) Complex.I] :
                  Fin 3 → TangentSpace JFour
                    ((globalHalfDiskMap B.beta ∘ UpperArc.radial) (t:ℂ)))) ∧
            (∀ t ∈ Icc (-1:ℝ) 1, c.symm (t:ℂ) = gammaL ((t+1)/2)) ∧
            ∃ cM : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞,
              (∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ cM.target ∧
                cM.symm (t:ℂ) = gammaR ((t+1)/2)) ∧
              let δc := Φ.symm ∘ globalHalfDiskMap B.beta
              let χc := Φ.symm ∘ originalSphereMap Q S b ∘ cM.symm
              let σc := Φ.symm ∘ cleared ∘ c.symm
              ∃ R : ℂ ≃L[ℝ] ℂ,
                (R = ContinuousLinearEquiv.refl ℝ ℂ ∨ R = Complex.conjCLE) ∧
                (∀ t : ℝ, R (t:ℂ) = (t:ℂ)) ∧
                (∀ t ∈ Icc (-1:ℝ) 1, LinearIndependent ℝ (boundaryColumns δc (χc ∘ R) t)) ∧
                0 < volumeCovector (boundaryColumns δc (χc ∘ R) (-1))
                  (fderiv ℝ σc (-1:ℂ) Complex.I) ∧
                0 < volumeCovector (boundaryColumns δc (χc ∘ R) 1)
                  (fderiv ℝ σc (1:ℂ) Complex.I) ∧
                ∃ Er : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞,
                  (Er : ℂ → ℂ) = UpperArc.radial ∧
                  (∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ Er.source) ∧
                ∃ Fm Fs : FourSpace → FourSpace,
                  ContDiff ℝ ∞ Fm ∧ ContDiff ℝ ∞ Fs ∧
                ∃ Om Os : Set FourSpace,
                  IsOpen Om ∧ IsOpen Os ∧ movingZero ⊆ Om ∧ movingZero ⊆ Os ∧
                  (∀ z : ℂ, (z,0) ∈ Om → Fm (z,0) = δc z) ∧
                  (∀ z : ℂ, (z,0) ∈ Os → Fs (z,0) = δc (UpperArc.radial z)) ∧
                  (∀ p ∈ Om, p.2.im = 0 → Fm p = movingBoundaryMap δc (χc ∘ R) p) ∧
                  (∀ p ∈ Os, p.2.re = 0 → Fs p = stationaryBoundaryMap δc σc p) ∧
                  (Fm =ᶠ[𝓝 (boundaryAxis (-1))] Fs ∘ inverseBoundary Er) ∧
                  (Fm =ᶠ[𝓝 (boundaryAxis 1)] Fs ∘ inverseBoundary Er) ∧
                  (∀ t ∈ Icc (-1:ℝ) 1,
                    IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ Fm (boundaryAxis t)) ∧
                  (∀ t ∈ Icc (-1:ℝ) 1,
                    IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ Fs (boundaryAxis t)) ∧
                  ∃ b' : OpenPartialHomeomorph (CellBoundary 3) ℂ,
                    b' = cM.toOpenPartialHomeomorph.trans
                      R.symm.toHomeomorph.toOpenPartialHomeomorph ∧
                    (∀ z : ℂ, b'.symm z = cM.symm (R z)) ∧
                  ∃ D : CoreReembedding.FiniteWhitneyCancellation.BoundaryData
                    (range cleared) (originalSphereMap Q S b),
                    (∀ z : CoreReembedding.BoundaryWhitneyMove.Base D.η,
                      D.disk z = globalHalfDiskMap B.beta z.val) ∧
                    (∀ y, D.patch y = b'.symm (⟨y.val 0,y.val 2⟩ : ℂ)) ∧
                    range D.patch ⊆ cM.source ∧
                    ∀ P : Set (CellBoundary 3), IsOpen P →
                      (∀ u ∈ Icc (0:ℝ) 1, gammaR u∈P) →
                      ∃ Dp : CoreReembedding.FiniteWhitneyCancellation.BoundaryData
                        (range cleared) (originalSphereMap Q S b),
                        (∀ z : CoreReembedding.BoundaryWhitneyMove.Base Dp.η,
                          Dp.disk z = globalHalfDiskMap B.beta z.val) ∧
                        (∀ y, Dp.patch y = b'.symm (⟨y.val 0,y.val 2⟩ : ℂ)) ∧
                        range Dp.patch ⊆ cM.source ∧ range Dp.patch ⊆ P

end Poincare4D.ActualFixedClearedSourceControl
