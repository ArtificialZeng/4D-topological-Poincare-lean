import OriginalQtSafeMatchedWindowTarget
import OriginalRelativeLensDetourCore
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

namespace Poincare4D.ActualOriginalQtSafeMatchedWindow
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (SphereModel)
open CleanArcRealization (axis)

/-- Restrict the actual postcomposed original chart around the same moved closed arc. -/
theorem originalQtSafeMatchedWindowTarget_holds : originalQtSafeMatchedWindowTarget := by
  classical
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let K := closedBall (0 : ℂ) R
  let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
  let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
  dsimp only
  intro F g hWitness S s₀ β γ Q A hQC hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
  obtain ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,a,b,δ,ha,hab,hb,hδ,hEnd,hRoom,hRoomC,hRoomD,
      P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
      hConjugate,hPhysicalC,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal,Csrc,B,hCDef,hC,hCInt,
      hB,hBS,hB0,hBOn,hBOff,hBOutside,hBFibre,hBGerm,hBEnds,hBArc,hBQt⟩ :=
    ActualOriginalRelativeLensDetour.originalRelativeLensDetourTarget_holds
      T hT w F g hWitness S s₀ β γ Q A hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
  refine ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,a,b,δ,ha,hab,hb,hδ,hEnd,hRoom,hRoomC,hRoomD,
    P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
    hConjugate,hPhysicalC,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal,Csrc,B,hCDef,hC,hCInt,
    hB,hBS,hB0,hBOn,hBOff,hBOutside,hBFibre,hBGerm,hBEnds,hBArc,hBQt,?_⟩
  have hQtC : IsCompact Qt := by
    change IsCompact ((ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2).toPartialEquiv '' unitTorus)
    rw [← hqRange]
    exact isCompact_range hq.continuous
  let hOpen : IsOpen (Q ∪ Qt)ᶜ := (hQC.union hQtC).isClosed.isOpen_compl
  let A₁ := A.trans (H 1).toPartialDiffeomorph
  let AQt := ManifoldArcRealization.manifoldAmbientWindow A₁ (Q ∪ Qt)ᶜ hOpen
  have hSource : A₁.source = A.source := by
    change A.source ∩ A ⁻¹' univ = A.source
    simp
  have hRead (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : A₁ (axis s) = B 1 (γ s) := by
    change H 1 (A (axis s)) = B 1 (γ s)
    rw [(hAxis s hs).2]
    exact (hBArc 1 s hs).symm
  have hAvoid (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : B 1 (γ s) ∈ (Q ∪ Qt)ᶜ := by
    have hOldQ : β (γ s) ∉ Q := by
      rw [← (hAxis s hs).2]
      exact hASafe (A.map_source (hAxis s hs).1)
    rintro (hy | hy)
    · have he := (hBFibre 1 (γ s) (B 1 (γ s)) (Or.inl (Or.inr hy))).1 rfl
      exact hOldQ (he.symm ▸ hy)
    · exact hBQt s hs hy
  refine ⟨hQtC,hOpen,AQt,rfl,hSource,rfl,rfl,?_,?_,inter_subset_right,?_⟩
  · intro x
    rfl
  · intro y
    rfl
  · intro s hs
    have hSrc : axis s ∈ AQt.source := by
      refine ⟨?_,?_⟩
      · rw [hSource]
        exact (hAxis s hs).1
      · change A₁ (axis s) ∈ (Q ∪ Qt)ᶜ
        rw [hRead s hs]
        exact hAvoid s hs
    have hReadQt : AQt (axis s) = B 1 (γ s) := hRead s hs
    refine ⟨hSrc,hReadQt,?_,?_⟩
    · rw [← hReadQt]
      exact AQt.map_source hSrc
    · rw [← hReadQt]
      exact AQt.left_inv hSrc

end Poincare4D.ActualOriginalQtSafeMatchedWindow

#print axioms Poincare4D.ActualOriginalQtSafeMatchedWindow.originalQtSafeMatchedWindowTarget_holds
