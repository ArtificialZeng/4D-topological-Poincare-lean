import OriginalQtProtectedSecondCapFingerTarget
import OriginalProtectedFingerWitnessTransferCore
import OriginalQtCapFingerFreshArcTarget
import NativeWhitneyPipingWholeArcTubeTarget
import OriginalRelativeLensGeometryTarget
import OriginalQtCapFingerPuncturedRoomTarget
import OriginalQtCapFingerFullWitnessTarget
import OriginalQtProtectedCapFingerTarget
import OriginalQtSafeMatchedWindowTarget
import NativeWhitneyCapFingerSignedDoublesTarget
import ManifoldArcWholeMove
import CompactChartAmbientTarget
import ManifoldArcEuclideanCoordinates
import OriginalImmersionCapPairTarget
import OriginalMarkedTorusSphereTarget
import NativeWhitneySelectedCapFingerTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtProtectedSecondCapFinger
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualThirdCoreTrack (nativeCrossing)
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (SphereModel)
open CleanArcRealization (axis)
open ActualImmersionSelfPairs (selfPairs tangentTransport doublePointImages NativeSelfTransverse)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualNativeChartMixedCoefficient (nativeChartPlaneCoefficient complexSheetMatrix)
open ActualFiniteTripleExclusion (selfTriples)
open CoreReembedding

open ManifoldArcRealization (ArcModel ArcParameters arcSplit)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open ActualNativeWhitneyPipingWholeArcTube (nativeWholeArcTubeRead)
open ActualCollarImmersionBridge (planeCoordinates)
open WholeWhitneyCollar (upper)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)


/-- Transfer the complete same-F witness through the actual second family, keeping every old chart comparison. -/
theorem second_finger_same_F_witness :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let K := closedBall (0 : ℂ) R
    let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
    ∀ (F g f : ℂ → ieSet T v), OriginalImmersionWitness T hT w F f →
    (∀ ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w),
      (1/8,7/36) ∈ ψ.source →
      ψ (1/8,7/36) = originalDiskGluing T w (originalHit T w) →
      diskChartedC3 T w (fun y : OriginalExpandedDisk T w => f y) ψ
        =ᶠ[𝓝 nativeCrossing] diskChartedC3 T w (fun y : OriginalExpandedDisk T w => g y) ψ) →
    ∀ (G : ℝ → ℂ → ieSet T v) (Pmove : Set ℂ),
      IsCompact Pmove → Pmove ⊆ ball (0 : ℂ) R →
      ContMDiff (𝓘(ℝ,ℝ).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => G q.1 q.2) →
      G 0 = f → (∀ t : ℝ, EqOn (G t) f Pmoveᶜ) →
      (∀ (t : ℝ) (x : ℂ), x ∈ K →
        Injective (mfderiv IPlane JFour (G t) x) ∧ JFour.IsInteriorPoint (G t x)) →
      (∀ t : ℝ, Disjoint ((G t) '' Pmove) Qt) →
      OriginalImmersionWitness T hT w F (G 1) ∧
      ∀ ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w),
        (1/8,7/36) ∈ ψ.source →
        ψ (1/8,7/36) = originalDiskGluing T w (originalHit T w) →
        diskChartedC3 T w (fun y : OriginalExpandedDisk T w => G 1 y) ψ
          =ᶠ[𝓝 nativeCrossing] diskChartedC3 T w (fun y : OriginalExpandedDisk T w => g y) ψ := by
  intro T hT w
  let v := (T.children 1 w).1
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  dsimp only
  intro F g f hOld hCharts G Pmove hCompact hBall hSmooth hZero hFixed hRank hSafe
  obtain ⟨hFull,hGerm⟩ :=
    ActualOriginalProtectedFingerWitnessTransfer.originalProtectedFingerWitnessTransferTarget_holds
      T hT w F f hOld G Pmove hCompact hBall hSmooth hZero hFixed hRank hSafe
  exact ⟨hFull,fun ψ hSource hCenter =>
    (hGerm ψ hSource hCenter).trans (hCharts ψ hSource hCenter)⟩

/-- Sphere/Qt full-source protection and actual source rim/frontier germs through the second family. -/
theorem second_finger_original_protected_reads
    (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (S : CellBoundary 3 → X) (g f : ℂ → X) (H : ℝ → ℂ → X)
    (K Pmove : Set ℂ) (Q Qt : Set X) (R : ℝ) (β : ℂ → X)
    (a : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
    (hSphereOld : ∀ s : CellBoundary 3, ∀ x : ℂ, S s = f x ↔ S s = g x)
    (hQtOld : K ∩ f ⁻¹' Qt = K ∩ g ⁻¹' Qt ∧ (f '' K) ∩ Qt = (g '' K) ∩ Qt)
    (hQtGermOld : ∀ x : ℂ, g x ∈ Qt → f =ᶠ[𝓝 x] g)
    (hSphereQ : range S ⊆ Q) (hQtQ : Qt ⊆ Q)
    (hRead : ∀ (t : ℝ) (x : ℂ) (q : X), q ∈ Q → (H t x = q ↔ f x = q))
    (hGerm : ∀ (t : ℝ) (x : ℂ), f x ∈ Q → (H t) =ᶠ[𝓝 x] f)
    (hCompact : IsCompact Pmove) (hSource : Pmove ⊆ a.source)
    (hBall : a.source ⊆ ball (0 : ℂ) R)
    (hFront : Disjoint a.source (f ⁻¹' (β '' frontier complexLens)))
    (hFixed : ∀ t : ℝ, EqOn (H t) f Pmoveᶜ) :
    (∀ (t : ℝ) (s : CellBoundary 3) (x : ℂ), S s = H t x ↔ S s = g x) ∧
    (∀ t : ℝ, K ∩ (H t) ⁻¹' Qt = K ∩ g ⁻¹' Qt ∧
      ((H t) '' K) ∩ Qt = (g '' K) ∩ Qt) ∧
    (∀ (t : ℝ) (x : ℂ), g x ∈ Qt → (H t) =ᶠ[𝓝 x] g) ∧
    (∀ (t : ℝ) (x : ℂ), f x ∈ β '' frontier complexLens → (H t) =ᶠ[𝓝 x] f) ∧
    (∀ (t : ℝ) (x : ℂ), x ∈ sphere (0 : ℂ) R → (H t) =ᶠ[𝓝 x] f) := by
  have hQtMembership (t : ℝ) (x : ℂ) : H t x ∈ Qt ↔ f x ∈ Qt := by
    constructor
    · intro hx
      have he := (hRead t x (H t x) (hQtQ hx)).mp rfl
      rwa [he]
    · intro hx
      have he := (hRead t x (f x) (hQtQ hx)).mpr rfl
      rwa [he]
  have hOffGerm (t : ℝ) (x : ℂ) (hx : x ∉ Pmove) : H t =ᶠ[𝓝 x] f := by
    filter_upwards [hCompact.isClosed.isOpen_compl.mem_nhds hx] with z hz
    exact hFixed t hz
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t s x
    exact (eq_comm.trans ((hRead t x (S s) (hSphereQ ⟨s,rfl⟩)).trans eq_comm)).trans
      (hSphereOld s x)
  · intro t
    constructor
    · apply Eq.trans _ hQtOld.1
      ext x
      exact and_congr Iff.rfl (hQtMembership t x)
    · apply Eq.trans _ hQtOld.2
      ext q
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,hQ⟩
        exact ⟨⟨x,hx,(hRead t x (H t x) (hQtQ hQ)).mp rfl⟩,hQ⟩
      · rintro ⟨⟨x,hx,rfl⟩,hQ⟩
        exact ⟨⟨x,hx,(hRead t x (f x) (hQtQ hQ)).mpr rfl⟩,hQ⟩
  · intro t x hx
    have hf : f x ∈ Q := by rw [(hQtGermOld x hx).eq_of_nhds]; exact hQtQ hx
    exact (hGerm t x hf).trans (hQtGermOld x hx)
  · intro t x hx
    apply hOffGerm t x
    intro hm
    exact disjoint_left.mp hFront (hSource hm) hx
  · intro t x hx
    apply hOffGerm t x
    intro hm
    have hb := mem_ball_zero_iff.mp (hBall (hSource hm))
    exact (ne_of_lt hb) (mem_sphere_zero_iff_norm.mp hx)

end Poincare4D.ActualOriginalQtProtectedSecondCapFinger

#print axioms Poincare4D.ActualOriginalQtProtectedSecondCapFinger.second_finger_same_F_witness
#print axioms Poincare4D.ActualOriginalQtProtectedSecondCapFinger.second_finger_original_protected_reads
